import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Field.Basic

/-!
# Core Definitions for $k$-Sunflowers and Polynomial-Slice Testers

This file defines:
* Monochromatic and rainbow $k$-tuples,
* Vector $k$-sunflowers in $(\mathrm{Fin}\ D)^n$ and set $k$-sunflowers in $2^{[N]}$,
* $k$-diagonal functions and coordinatewise sunflower testers,
* Polynomial-slice decompositions of arbitrary dimension profile `d : Fin k → ℕ` over any field `K`.
-/

namespace Sunflower

/-- A $k$-tuple `a : Fin k → α` is monochromatic if all entries coincide. -/
def IsMonochromatic {k : ℕ} {α : Type*} (a : Fin k → α) : Prop :=
  ∀ i j : Fin k, a i = a j

/-- A $k$-tuple `a : Fin k → α` is rainbow if its entries are pairwise distinct. -/
def IsRainbow {k : ℕ} {α : Type*} (a : Fin k → α) : Prop :=
  Function.Injective a

/-- A tuple of $k$ vectors in `Fin n → Fin D` is a vector $k$-sunflower if the vectors are
pairwise distinct and in every coordinate their entries are either all equal or pairwise distinct. -/
def IsVectorSunflower {k D n : ℕ} (x : Fin k → Fin n → Fin D) : Prop :=
  Function.Injective x ∧
    ∀ r : Fin n, IsMonochromatic (fun i => x i r) ∨ IsRainbow (fun i => x i r)

/-- A family `V` of vectors in `Fin n → Fin D` is $k$-sunflower-free if it contains no vector
$k$-sunflower. -/
def IsVectorSunflowerFree {D n : ℕ} (k : ℕ) (V : Finset (Fin n → Fin D)) : Prop :=
  ∀ x : Fin k → Fin n → Fin D, (∀ i, x i ∈ V) → ¬ IsVectorSunflower x

/-- A tuple of $k$ sets `F : Fin k → Finset (Fin N)` is a set $k$-sunflower if they are pairwise
distinct and all pairwise intersections coincide with a common core `C`. -/
def IsSetSunflower {k N : ℕ} (F : Fin k → Finset (Fin N)) : Prop :=
  Function.Injective F ∧ ∃ C : Finset (Fin N), ∀ i j : Fin k, i ≠ j → F i ∩ F j = C

/-- A family `ℱ` of subsets of `Fin N` is $k$-sunflower-free if it contains no set $k$-sunflower. -/
def IsSetSunflowerFree {N : ℕ} (k : ℕ) (ℱ : Finset (Finset (Fin N))) : Prop :=
  ∀ F : Fin k → Finset (Fin N), (∀ i, F i ∈ ℱ) → ¬ IsSetSunflower F

/-- A function `f : (Fin k → U) → K` is $k$-diagonal on `V` if on `V^k` it is nonzero precisely
on monochromatic tuples. -/
def IsKDiagonalOn {k : ℕ} {U K : Type*} [Zero K] (V : Finset U) (f : (Fin k → U) → K) : Prop :=
  ∀ x : Fin k → U, (∀ i, x i ∈ V) → (f x ≠ 0 ↔ IsMonochromatic x)

/-- A function `T : (Fin k → Fin n → Fin D) → K` is a sunflower tester if it is nonzero precisely
when every coordinate tuple is monochromatic or rainbow. -/
def IsSunflowerTester {k D n : ℕ} {K : Type*} [Zero K]
    (T : (Fin k → Fin n → Fin D) → K) : Prop :=
  ∀ x : Fin k → Fin n → Fin D,
    T x ≠ 0 ↔ ∀ r : Fin n, IsMonochromatic (fun i => x i r) ∨ IsRainbow (fun i => x i r)

/-- A function `q : (Fin k → α) → K` vanishes on all non-monochromatic, non-rainbow tuples. -/
def VanishesOffSunflower {k : ℕ} {α K : Type*} [Zero K] (q : (Fin k → α) → K) : Prop :=
  ∀ a : Fin k → α, ¬ IsMonochromatic a → ¬ IsRainbow a → q a = 0

/-- Given a valuation `val : α → K` (typically `Nat.cast : Fin D → K`), a function
`q : (Fin k → α) → K` admits a polynomial-slice decomposition of profile `d : Fin k → ℕ` if
`q a = ∑ i, ∑ j : Fin (d i), (val (a i)) ^ (j : ℕ) * F i j a`, where each `F i j` does not
depend on coordinate `i`. -/
def HasPolySliceDecomp {k : ℕ} {α K : Type*} [Semiring K]
    (val : α → K) (q : (Fin k → α) → K) (d : Fin k → ℕ) : Prop :=
  ∃ F : ∀ i : Fin k, Fin (d i) → (Fin k → α) → K,
    (∀ (i : Fin k) (j : Fin (d i)) (a b : Fin k → α),
      (∀ l, l ≠ i → a l = b l) → F i j a = F i j b) ∧
    (∀ a : Fin k → α,
      q a = ∑ i : Fin k, ∑ j : Fin (d i), (val (a i)) ^ (j : ℕ) * F i j a)

lemma isSunflowerTester_isKDiagonalOn {k D n : ℕ} {K : Type*} [Zero K]
    {V : Finset (Fin n → Fin D)} (hV : IsVectorSunflowerFree k V)
    {T : (Fin k → Fin n → Fin D) → K} (hT : IsSunflowerTester T) :
    IsKDiagonalOn V T := by
  intro x hx
  constructor
  · intro hne
    have hcoord := (hT x).mp hne
    have hnotinj : ¬ Function.Injective x := fun hinj => hV x hx ⟨hinj, hcoord⟩
    unfold Function.Injective at hnotinj
    push Not at hnotinj
    rcases hnotinj with ⟨i₀, j₀, hEq, hne_ij⟩
    intro i j
    funext r
    rcases hcoord r with hmono | hrain
    · exact hmono i j
    · exfalso
      have : x i₀ r = x j₀ r := congrFun hEq r
      exact hne_ij (hrain this)
  · intro hmono
    refine (hT x).mpr (fun r => Or.inl ?_)
    intro i j
    exact congrFun (hmono i j) r

end Sunflower
