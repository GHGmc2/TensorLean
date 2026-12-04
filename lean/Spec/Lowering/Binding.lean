module

public import Lean.Data.Json
public import PtxSem.Semantics.Launch
public import Spec.Attribute

@[expose] public section

/-!
# Bindings

A binding says which PTX variable each source variable is, in one compiled kernel (a library's
kernel, built with its flags, for one architecture), with the variable's type in the source. For
Liger's `_softmax_multi_block_backward_kernel` on sm90 (its signature from the compile's `.json`):

```
"dy_ptr"     ↦ param "_softmax_multi_block_backward_kernel_param_0" 0 (pointer (float bf16))
"dy_stride"  ↦ param "_softmax_multi_block_backward_kernel_param_1" 0 (int w32 true)
"BLOCK_SIZE" ↦ compileTime 1024
```

A CUDA kernel taking a struct (`Flash_fwd_params params`) has one `.param` for it, its fields at
byte offsets: `"params.q_row_stride" ↦ param "flash_fwd_kernel_param_0" 80 (int w64 true)`.

A name binding says which source kernel each PTX entry is: a Triton kernel is its one entry
(`_softmax_multi_block_backward_kernel`), each template instance of a CUDA kernel is an entry of
its own (`flash::flash_fwd_kernel` is `_ZN5flash16flash_fwd_kernel…`).

Both are read from the compile's files next to its PTX: the name binding from `x.json`, the
binding from `x.binding.json`.
-/

namespace Spec.Lowering
open PtxSem.Semantics
open Spec.Numerics (FloatFormat)

/-- A source variable's type, as the source writes it. -/
inductive SrcType where
  /-- `bf16`, `half`, `float`, `double`, `__nv_fp8_e4m3`: its format -/
  | float (floatFormat : FloatFormat)
  /-- `int32_t`, `uint64_t`: `intWidth` wide, `signed` or not -/
  | int (intWidth : Width) (signed : Bool)
  | bool
  /-- `*bf16`, `half **` -/
  | pointer (targetType : SrcType)
  deriving DecidableEq

/-- What a source variable is of a TMA descriptor (PtxSem's `TensorMap`): its base address
(`ptr_A`), its stride of dimension `k + 1` in elements of `elementBytes` bytes (`dA[0]`, the
descriptor holding bytes), or its extent along dimension `k` in elements (the driver's `globalDim[k]`,
the shape of the tensor the host builds the map of: `shape_A`). -/
inductive TensorMapField where
  | base
  | stride (k : ℕ) (elementBytes : ℕ)
  | dim (k : ℕ)

/-- The PTX variable a source variable is. -/
inductive PtxVar where
  /-- the bytes from `byteOffset` of the kernel's `.param` named `ptxName`; the source variable has
  type `srcType` -/
  | param (ptxName : String) (byteOffset : ℕ) (srcType : SrcType)
  /-- a field of the TMA descriptor at `byteOffset` of the `.param` named `ptxName`, where the host
  put the source variable (CUTLASS's `tma_load_a` holds `ptr_A` and `dA`); the source variable has
  type `srcType` -/
  | tensorMap (ptxName : String) (byteOffset : ℕ) (field : TensorMapField) (srcType : SrcType)
  /-- no PTX variable: the value is fixed when the kernel is compiled (a template's argument, a
  pointer compiled out as 0) -/
  | compileTime (value : ℤ)
  /-- no PTX variable: a real fixed when the kernel is compiled (a Triton `constexpr` float, `eps`) -/
  | compileTimeReal (value : ℚ)
  /-- no PTX variable: a name fixed when the kernel is compiled (a Triton `constexpr` string,
  `reduction = "mean"`) -/
  | compileTimeString (name : String)
  /-- a special register the launch fixes for every thread: the grid's extent (`%nctaid.x`, the
  source's `gridDim.x`) or a CTA's (`%ntid.x`, `blockDim.x`) -/
  | sreg (reg : SReg)

/-- The PTX variable of each source variable, by its source name. -/
abbrev Binding := (srcName : String) → Option PtxVar

/-- The source's variables of the launch itself, in every kernel's binding: CUDA's `gridDim`, `blockDim` and the
cluster's extent `clusterDim` (`%cluster_nctaid`) (a Triton kernel's `tl.num_programs(axis)` is `gridDim` too), and the grid's identifier
`gridid` (`%gridid`, one a launch: DeepGEMM's grid-tagged barriers). -/
def launchVars : List (String × PtxVar) :=
  [("gridDim.x", .sreg .nctaidX), ("gridDim.y", .sreg .nctaidY), ("gridDim.z", .sreg .nctaidZ),
   ("blockDim.x", .sreg .ntidX), ("blockDim.y", .sreg .ntidY), ("blockDim.z", .sreg .ntidZ),
   ("clusterDim.x", .sreg .clusterNctaidX), ("clusterDim.y", .sreg .clusterNctaidY), ("clusterDim.z", .sreg .clusterNctaidZ),
   ("gridid", .sreg .gridid)]

/-- The bytes of one value of a source type: a float's format's bits (`1 + ebits + mbits`) or an
integer's width, in whole bytes; none for a pointer, a `bool` or a float narrower than a byte. -/
def SrcType.bytes? : SrcType → Option ℕ
  | .float format =>
    let bits := 1 + format.ebits + format.mbits
    if bits % 8 = 0 then some (bits / 8) else none
  | .int width _ => some width.bytes
  | _ => none

/-- The element type of each pointer among `vars` (a pointer argument or a TMA map's base), names
fixed when the kernel is compiled: `Out.dtype` of `Out : *bf16` is `"bf16"` (Triton's
`Out.dtype.element_ty`), `Out.elementBytes` is `2` (C's `sizeof(cd_dtype_t)`, a TMA box's
elements of a swizzle's bytes: `kSwizzleCDMode / tensor_map_cd.elementBytes`). -/
def dtypeVars (vars : List (String × PtxVar)) : List (String × PtxVar) :=
  vars.flatMap fun
    | (srcName, .param _ _ (.pointer target)) | (srcName, .tensorMap _ _ .base (.pointer target)) =>
      (match target with
        | .float format => [(srcName ++ ".dtype", .compileTimeString format.name)]
        | _ => []) ++
      (target.bytes?.map fun bytes => (srcName ++ ".elementBytes", .compileTime bytes)).toList
    | _ => []

/-- The source kernel of each PTX entry, by the entry's name. -/
abbrev NameBinding := (ptxName : String) → Option SrcKernel

/-! ## Reading

A compiled kernel's binding, from the `.binding.json` next to its PTX: a Triton kernel's
`<hash>.binding.json` (`compiled/tools/binding.py`), or a CUDA file's `<file>.binding.json` with
one entry per kernel under `kernels` (`compiled/tools/cuda_binding.py`):

```
{"kernel": "_softmax_multi_block_backward_kernel",
 "vars": {"dy_ptr": {"param": "_softmax_multi_block_backward_kernel_param_0", "byteOffset": 0,
                     "srcType": {"pointer": {"float": "bf16"}}},
          "BLOCK_SIZE": {"compileTime": 1024}}, …}
```

A compiled kernel's name binding, from the `x.json` next to its PTX: a Triton kernel's `kernel`,
the source kernel of its one entry, or each of a CUDA file's `kernels`, by its demangled name:

```
{"kernel": "_softmax_multi_block_backward_kernel", …}
{"kernels": [{"name": "_ZN5flash16flash_fwd_kernel…",
              "demangled": "void flash::flash_fwd_kernel<…>(Flash_fwd_params)"}, …]}
```
-/

open Lean (Json)

/-- `"f16"`, `"bf16"`, `"f32"`, `"f64"`, `"e4m3"` (`e4m3fn`), `"e5m2"`. -/
def FloatFormat.ofJson : Json → Except String FloatFormat
  | .str "f16" => pure .fp16
  | .str "bf16" => pure .bf16
  | .str "f32" => pure .fp32
  | .str "f64" => pure .fp64
  | .str "e4m3" => pure .e4m3fn
  | .str "e5m2" => pure .e5m2
  | json => throw s!"not a float format: {json}"

/-- `8`, `16`, `32`, `64`. -/
def Width.ofJson (json : Json) : Except String Width := do
  match ← json.getNat? with
  | 8 => pure .w8
  | 16 => pure .w16
  | 32 => pure .w32
  | 64 => pure .w64
  | bits => throw s!"not a width: {bits}"

/-- `{"pointer": {"float": "bf16"}}`, `{"int": {"width": 32, "signed": true}}`, `"bool"`. -/
partial def SrcType.ofJson (json : Json) : Except String SrcType :=
  if json == .str "bool" then pure .bool
  else if let .ok target := json.getObjVal? "pointer" then return .pointer (← SrcType.ofJson target)
  else if let .ok format := json.getObjVal? "float" then return .float (← FloatFormat.ofJson format)
  else if let .ok intJson := json.getObjVal? "int" then do
    let width ← Width.ofJson (← intJson.getObjVal? "width")
    let signed ← (← intJson.getObjVal? "signed").getBool?
    return .int width signed
  else throw s!"not a source type: {json}"

/-- `"base"`, `{"stride": k, "elementBytes": b}`, or `{"dim": k}`. -/
def TensorMapField.ofJson (json : Json) : Except String TensorMapField :=
  if json == .str "base" then pure .base
  else if let .ok k := json.getObjVal? "dim" then return .dim (← k.getNat?)
  else do
    let stride ← json.getObjVal? "stride"
    return .stride (← stride.getNat?) (← (← json.getObjVal? "elementBytes").getNat?)

/-- `{"param": …, "byteOffset": …, "srcType": …}`, `{"compileTime": …}`, `{"compileTimeReal": 1e-06}`, or
`{"tensorMap": {"param": …, "byteOffset": …}, "field": …, "srcType": …}`. -/
def PtxVar.ofJson (json : Json) : Except String PtxVar :=
  if let .ok value := json.getObjVal? "compileTime" then return .compileTime (← value.getInt?)
  else if let .ok (.num value) := json.getObjVal? "compileTimeReal" then
    return .compileTimeReal (value.mantissa / 10 ^ value.exponent)
  else if let .ok (.str name) := json.getObjVal? "compileTimeString" then
    return .compileTimeString name
  else if let .ok map := json.getObjVal? "tensorMap" then do
    let ptxName ← (← map.getObjVal? "param").getStr?
    let byteOffset ← (← map.getObjVal? "byteOffset").getNat?
    let field ← TensorMapField.ofJson (← json.getObjVal? "field")
    let srcType ← SrcType.ofJson (← json.getObjVal? "srcType")
    return .tensorMap ptxName byteOffset field srcType
  else do
    let ptxName ← (← json.getObjVal? "param").getStr?
    let byteOffset ← (← json.getObjVal? "byteOffset").getNat?
    let srcType ← SrcType.ofJson (← json.getObjVal? "srcType")
    return .param ptxName byteOffset srcType

/-- The binding of one kernel's entry: its `vars`, each source name's PTX variable. -/
def Binding.ofJson (json : Json) : Except String Binding := do
  let .obj vars ← json.getObjVal? "vars" | throw "`vars` is not an object"
  let pairs ← vars.toList.mapM fun (srcName, ptxVar) => return (srcName, ← PtxVar.ofJson ptxVar)
  return fun srcName => (pairs ++ dtypeVars pairs ++ launchVars).lookup srcName

/-- The binding of `kernel` in a `.binding.json`: the file's one kernel (a Triton `<hash>`), or the
one of that name among its `kernels` (a CUDA file, one entry per kernel). -/
def Binding.ofFile (json : Json) (kernel : Option String := none) : Except String Binding := do
  let .ok (.arr kernels) := json.getObjVal? "kernels" | Binding.ofJson json
  let some name := kernel | throw "a file of several kernels: name one"
  let some entry := kernels.find? (·.getObjValAs? String "kernel" == .ok name)
    | throw s!"no kernel {name}"
  Binding.ofJson entry

/-- The binding of `kernel` in the file at `path`. -/
def readBinding (path : System.FilePath) (kernel : Option String := none) : IO Binding := do
  let json ← IO.ofExcept (Json.parse (← IO.FS.readFile path))
  IO.ofExcept (Binding.ofFile json kernel)

/-- The source names `kernel`'s binding in a `.binding.json` binds (its `vars`), as `Binding.ofFile` finds
its entry. -/
def Binding.namesOfFile (json : Json) (kernel : Option String := none) : Except String (List String) := do
  let entry ← match json.getObjVal? "kernels", kernel with
    | .ok (.arr kernels), some name => match kernels.find? (·.getObjValAs? String "kernel" == .ok name) with
      | some e => pure e
      | none => throw s!"no kernel {name}"
    | .ok (.arr _), none => throw "a file of several kernels: name one"
    | _, _ => pure json
  let .obj vars ← entry.getObjVal? "vars" | throw "`vars` is not an object"
  pure (vars.toList.map (·.1))

/-- The source names `kernel`'s binding in the file at `path` binds. -/
def readBindingNames (path : System.FilePath) (kernel : Option String := none) : IO (List String) := do
  let json ← IO.ofExcept (Json.parse (← IO.FS.readFile path))
  IO.ofExcept (Binding.namesOfFile json kernel)

/-- The kernels that launch a kernel class, `Operator`: CUTLASS's `cutlass::device_kernel<Operator>`,
and FA3's architecture guards `flash::enable_sm90<Operator>`, a class deriving from it. -/
def kernelWrappers : List String :=
  ["cutlass::device_kernel", "cutlass::Kernel", "cutlass::Kernel2", "flash::enable_sm90",
   "flash::enable_sm80_to_sm89"]

/-- The source kernel's name in a demangled entry: `flash::flash_fwd_kernel` in
`void flash::flash_fwd_kernel<Flash_fwd_kernel_traits<…>, …>(Flash_fwd_params)`, an anonymous
namespace left out; for a wrapper, the class it launches: `flash::FlashAttnFwdSm90` in
`void cutlass::device_kernel<flash::enable_sm90<flash::FlashAttnFwdSm90<…> > >(…)`. -/
partial def srcKernelName (demangled : String) : String :=
  let demangled := demangled.replace "(anonymous namespace)::" ""
  let signature := if demangled.startsWith "void " then demangled.drop 5 else demangled
  let name := (signature.takeWhile (fun c => c != '<' && c != '(' && c != ',' && c != '>')).toString
  let name := name.trimAscii.toString
  if kernelWrappers.contains name then srcKernelName (signature.drop (name.length + 1)).toString
  else name

/-- The names of a mangled nested name, `<length><identifier>` each or `S_` (the first name
substituted), up to its template arguments (`I`) or its end (`E`), and what follows. -/
partial def nestedNames (first : Option String) (names : Array String) :
    List Char → Option (Array String × List Char)
  | 'S' :: '_' :: rest => do nestedNames first (names.push (← first)) rest
  | chars@(c :: _) =>
    if !c.isDigit then some (names, chars) else
    let digits := chars.takeWhile Char.isDigit
    let length := String.toNat! (String.ofList digits)
    let rest := chars.drop digits.length
    if rest.length < length then none
    else nestedNames first (names.push (String.ofList (rest.take length))) (rest.drop length)
  | [] => some (names, [])

/-- The source kernel's name in an entry `c++filt` could not demangle (CUTLASS's longest): the
nested name it begins with, `TGV::gqa::gqa_device` of `_ZN3TGV3gqa10gqa_deviceI…`, or for a
wrapper of CUTLASS's the class it launches, `cutlass::gemm::kernel::GemmUniversal` of
`_ZN7cutlass13device_kernelINS_4gemm6kernel13GemmUniversalI…`. -/
def mangledKernelName? (mangled : String) : Option String := do
  let 'N' :: chars := (mangled.drop 2).toString.toList | none
  let (names, rest) ← nestedNames none #[] chars
  let name := "::".intercalate names.toList
  if kernelWrappers.contains name then
    let 'I' :: 'N' :: chars := rest | none
    let (operator, _) ← nestedNames names[0]? #[] chars
    return "::".intercalate operator.toList
  return name

/-- A compiled file's path under its benchmark's `src/`: `csrc/flash_attn/src/flash_fwd_kernel.cu`
of `benchmarks/CUDA/flash_attention_2/src/csrc/flash_attn/src/flash_fwd_kernel.cu`. -/
def srcFile (path : String) : Option String :=
  let parts := path.splitOn "/"
  match (List.range parts.length).find? fun i =>
      parts[i]! == "src" && 3 ≤ i && parts[i - 3]!.endsWith "benchmarks" with
  | some i => some ("/".intercalate (parts.drop (i + 1)))
  | none => none

/-- `{"kernel": …, "file": …}` (Triton: its PTX's one entry, whatever its name, `_matmul_NNN_…` of
`_matmul` by its `repr`; a kernel class's method by the `qualname` its binding `bindingJson` gives,
`FusedQKVRMSNormKernel.kernel`), `{"kernels": [{"name": …, "demangled": …}, …], "file": …}` (CUDA),
or `{"class": …, "kernels": [name, …]}` (CuTe). -/
def NameBinding.ofJson (json : Json) (bindingJson : Json := .null) : Except String NameBinding := do
  let file := (json.getObjValAs? String "file").toOption.bind srcFile
  if let .ok srcName := json.getObjValAs? String "class" then
    let .ok (.arr kernels) := json.getObjVal? "kernels" | throw "`kernels` is not an array"
    let ptxNames ← kernels.toList.mapM (·.getStr?)
    let perKernel : List (String × String) := match bindingJson.getObjVal? "kernels" with
      | .ok (.arr bs) => bs.toList.filterMap fun (b : Json) => do
        let k ← (b.getObjValAs? String "kernel").toOption
        let c ← (b.getObjValAs? String "class").toOption
        some (k, c)
      | _ => []
    return fun ptxName =>
      if ptxNames.contains ptxName then some { srcName := (perKernel.lookup ptxName).getD srcName, file } else none
  if let .ok (.arr kernels) := json.getObjVal? "kernels" then
    let pairs ← kernels.toList.mapM fun entry => do
      let demangled ← entry.getObjValAs? String "demangled"
      let srcName := if demangled.startsWith "_Z" then (mangledKernelName? demangled).getD demangled
        else srcKernelName demangled
      return (← entry.getObjValAs? String "name", { srcName, file : SrcKernel })
    return fun ptxName => pairs.lookup ptxName
  else
    let srcName := (bindingJson.getObjValAs? String "qualname").toOption.getD
      (← json.getObjValAs? String "kernel")
    return fun _ => some { srcName, file }

/-- The name binding in the file at `path`, with the binding at `bindingPath`. -/
def readNameBinding (path bindingPath : System.FilePath) : IO NameBinding := do
  let json ← IO.ofExcept (Json.parse (← IO.FS.readFile path))
  let bindingJson ← IO.ofExcept (Json.parse (← IO.FS.readFile bindingPath))
  IO.ofExcept (NameBinding.ofJson json bindingJson)

end Spec.Lowering
