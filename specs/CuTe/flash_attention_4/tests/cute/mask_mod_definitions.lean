import Spec

/-!
# `flash_attention_4/tests/cute/mask_mod_definitions.py`

The tests' `mask_mod` functions, which a kernel compiles in: `call_mask_mod(mask_mod: cutlass.Constexpr, …)`
(`src/flash_attn/cute/mask.py:24`) inlines the callable into the PTX, so it has no value in memory. A compiled
instance's binding names the one it compiled (`compileTimeString`, the test's `mask_name`), and the lowering takes the
definition of that name here for the spec's parameter (`compute_block_sparsity`'s `mask_mod`).
-/

namespace CuTe.flash_attention_4.tests.cute.mask_mod_definitions

/-- `cute_mini_causal_mask` (`:98`–`:109`): `m_idx % 128 >= n_idx % 128`, the query's and the key's positions
in their 128-blocks. -/
def mini_causal {B H Lq Lk : ℕ} : Fin B → Fin H → Fin Lq → Fin Lk → Bool :=
  fun _ _ m n => decide (n.val % 128 ≤ m.val % 128)

end CuTe.flash_attention_4.tests.cute.mask_mod_definitions
