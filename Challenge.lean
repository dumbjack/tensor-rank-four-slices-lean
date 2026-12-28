module

public import Mathlib

/-!
# Generic Complex CP Rank of 4 × m × m Tensors (arXiv:0805.3777)

Upstream: https://github.com/google-deepmind/formal-conjectures/blob/da9f6a1dcda4660d6cc8ef39a3e896ea1f84fd6b/FormalConjectures/Arxiv/0805.3777/TensorRank.lean

Namespace canonicalized from `Arxiv.«0805.3777»` to `Arxiv.Arxiv0805_3777` for
Palomar / `leanexport` canonical Lean identifier compatibility; the theorem
statement and `IsGenericRank` are otherwise verbatim from upstream.
-/

@[expose] public section

namespace Arxiv.Arxiv0805_3777

/-- The space of complex tensors of a fixed format, topologised as the finite-dimensional complex
vector space that it is. -/
noncomputable scoped instance instTopologicalSpaceHolor {ds : List ℕ} :
    TopologicalSpace (Holor ℂ ds) :=
  inferInstanceAs <| TopologicalSpace (HolorIndex ds → ℂ)

/--
`IsGenericRank ds r` says that `r` is the generic rank of a complex tensor of format `ds`: the
set of complex tensors of format `ds` with CP rank equal to `r` contains a dense open set.
-/
def IsGenericRank (ds : List ℕ) (r : ℕ) : Prop :=
  ∃ U : Set (Holor ℂ ds), IsOpen U ∧ Dense U ∧ ∀ T ∈ U, T.cprank = r

/-- The generic rank of a $4 \times m \times m$ tensor is $\lceil 4m^2 / (2m + 2) \rceil$
[Fri12, (5.7)]. This is the case $(4, m, m)$ of `isGenericRank_of_le_critical`, settled in
[AOP09]; see [BFZ24, Section 4.5]. -/
theorem isGenericRank_four {m : ℕ} (hm : 3 ≤ m) :
    IsGenericRank [4, m, m] (4 * m ^ 2 ⌈/⌉ (2 * m + 2)) := by
  sorry

end Arxiv.Arxiv0805_3777
