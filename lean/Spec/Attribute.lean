module

public import Lean

@[expose] public section

/-!
# `@[kernel "…"]`

`@[kernel "flash::flash_fwd_kernel"]` on a spec names the source kernel it is the spec of. A name
that several kernels of the benchmark have names the file the kernel is compiled from too, its
path under the benchmark's `src/` (a Triton kernel's own file, a CUDA kernel's `.cu`), or the
directory of the files it is compiled from (a class in a header that several `.cu` include):

```
@[kernel "flash::flash_fwd_kernel"]
def flash_fwd_kernel_spec : KernelSpec In Out := …

@[kernel "kernel" in "kernels/gemm/bf16_h100/bf16_h100.cu"]
def kernel_spec : KernelSpec In Out := …

@[kernel "fmha_reference_kernel" in "examples/77_blackwell_fmha/"]
def fmha_reference_kernel_spec : KernelSpec In Out := …
```
-/

namespace Spec
open Lean

/-- A source kernel: its name in the source, and the file it is compiled from (or their directory,
ending in `/`), when the name alone is not enough. -/
structure SrcKernel where
  srcName : String
  file    : Option String := none
  deriving Inhabited, BEq

instance : ToString SrcKernel where
  toString srcKernel := match srcKernel.file with
    | some file => s!"{srcKernel.srcName.quote} in {file.quote}"
    | none => srcKernel.srcName.quote

syntax (name := kernel) "kernel " str (" in " str)? : attr

/-- The source kernel of each spec marked `@[kernel "…"]`. -/
initialize kernelAttr : ParametricAttribute SrcKernel ←
  registerParametricAttribute {
    name := `kernel
    descr := "the source kernel a spec is the spec of"
    getParam := fun _ stx => match stx with
      | `(attr| kernel $srcName:str $[in $file:str]?) =>
        pure { srcName := srcName.getString, file := file.map (·.getString) }
      | _ => throwError "expected `@[kernel \"name\"]` or `@[kernel \"name\" in \"file\"]`" }

/-- Whether a kernel compiled from `file` is one marked with `marked`: its file, or a file in its
directory. -/
def SrcKernel.compiledFrom (marked : SrcKernel) (file : Option String) : Bool :=
  match marked.file, file with
  | none, _ => true
  | some markedFile, some file =>
    file == markedFile || (markedFile.endsWith "/" && file.startsWith markedFile)
  | some _, none => false

/-- The specs marked with `srcKernel`, a source kernel as its compile names it, with its file:
those marked with its name, and with no file, its file, or its file's directory. -/
def specsOfKernel (env : Environment) (srcKernel : SrcKernel) : Array Name :=
  (Array.range env.header.moduleNames.size).flatMap fun moduleIdx =>
    (kernelAttr.ext.getModuleEntries env moduleIdx).filterMap fun (specName, marked) =>
      if marked.srcName == srcKernel.srcName && marked.compiledFrom srcKernel.file
      then some specName else none

end Spec
