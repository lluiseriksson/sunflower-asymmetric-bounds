import Sunflower.Defs
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Asymmetric Multi-Space Slice-Rank Lemma

We formalize the common-space / multi-space dimension-counting bound:
if `f : (Fin (k + 1) → U) → K` is `(k + 1)`-diagonal on a finite set `V ⊆ U` and admits a
decomposition in which the `i`-th slice (`i : Fin k`, acting on coordinate `i.succ`) has its
single-variable factor in a finite-dimensional subspace `P i` of `U → K`, then
`|V| ≤ ∑ i, Module.finrank K (P i)`.
-/

namespace Sunflower

open scoped BigOperators

section MultiSpaceRank

variable {K : Type*} [Field K] {U : Type*} [Fintype U]

/-- Common-space slice-rank bound (single subspace `P` shared across coordinates `1, ..., k`). -/
theorem card_le_finrank_common {k : ℕ}
    (V : Finset U) (f : (Fin (k + 1) → U) → K)
    (hf : IsKDiagonalOn V f)
    (P : Submodule K (U → K))
    (m : ℕ) (p : Fin m → U → K) (hp : ∀ j, p j ∈ P)
    (G : Fin k → Fin m → (Fin (k + 1) → U) → K)
    (hGindep : ∀ (i : Fin k) (j : Fin m) (x y : Fin (k + 1) → U),
      (∀ l, l ≠ i.succ → x l = y l) → G i j x = G i j y)
    (hdecomp : ∀ x : Fin (k + 1) → U,
      f x = ∑ i : Fin k, ∑ j : Fin m, p j (x i.succ) * G i j x) :
    V.card ≤ Module.finrank K P := by
  by_contra hlt
  push Not at hlt
  -- Let b be a basis of P indexed by Fin (Module.finrank K P)
  let b := Module.finBasis K P
  -- Consider the linear evaluation map φ : (V → K) →ₗ[K] (Fin (Module.finrank K P) → K)
  -- sending h ↦ (r ↦ ∑ x : V, h x * (b r).1 x.1).
  let φ : (V → K) →ₗ[K] (Fin (Module.finrank K P) → K) :=
    { toFun := fun h r => ∑ x : V, h x * (b r).1 x.1
      map_add' := fun h₁ h₂ => by
        funext r
        simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun c h => by
        funext r
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        congr 1; ext x; ring }
  have hfin_dom : Module.finrank K (V → K) = V.card := by
    rw [Module.finrank_pi, Fintype.card_coe]
  have hfin_cod : Module.finrank K (Fin (Module.finrank K P) → K) = Module.finrank K P := by
    rw [Module.finrank_pi, Fintype.card_fin]
  have hlt' : Module.finrank K (Fin (Module.finrank K P) → K) < Module.finrank K (V → K) := by
    rw [hfin_dom, hfin_cod]; exact hlt
  have hker_ne : LinearMap.ker φ ≠ ⊥ := by
    intro hbot
    have hinj : Function.Injective φ := LinearMap.ker_eq_bot.mp hbot
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    omega
  obtain ⟨h, hh_ker, hh_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  have hzero_basis : ∀ r : Fin (Module.finrank K P), ∑ x : V, h x * (b r).1 x.1 = 0 := by
    intro r
    have := LinearMap.mem_ker.mp hh_ker
    exact congrFun this r
  have hzero : ∀ g : P, ∑ x : V, h x * g.1 x.1 = 0 := by
    intro g
    have hg : g = ∑ r : Fin (Module.finrank K P), (b.repr g r) • b r := (b.sum_repr g).symm
    have hg_val : ∀ x : V, g.1 x.1 = ∑ r : Fin (Module.finrank K P), b.repr g r * (b r).1 x.1 := by
      intro x
      have h1 := congrFun (congrArg Subtype.val hg) x.1
      simpa only [AddSubmonoidClass.coe_finsetSum, Finset.sum_apply, SetLike.val_smul,
        Pi.smul_apply, smul_eq_mul] using h1
    simp_rw [hg_val, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero (fun r _ => ?_)
    have : (∑ x : V, h x * (b.repr g r * (b r).1 x.1)) =
        b.repr g r * ∑ x : V, h x * (b r).1 x.1 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun x _ => by ring)
    rw [this, hzero_basis r, mul_zero]
  have hex_a : ∃ a : V, h a ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hh_ne (funext hall)
  obtain ⟨a, ha_ne⟩ := hex_a
  -- Consider S = ∑ y : Fin k → V, f (Fin.cons a.1 (fun i => (y i).1)) * ∏ i, h (y i).
  let S : K := ∑ y : Fin k → V,
    f (Fin.cons a.1 (fun i => (y i).1)) * ∏ i : Fin k, h (y i)
  -- First, S = 0 by substituting the decomposition of f.
  have hS_zero : S = 0 := by
    have h1 : S = ∑ i : Fin k, ∑ j : Fin m, ∑ y : Fin k → V,
        (p j (y i).1 * G i j (Fin.cons a.1 (fun l => (y l).1))) * ∏ l : Fin k, h (y l) := by
      dsimp only [S]
      simp_rw [hdecomp, Fin.cons_succ, Finset.sum_mul]
      rw [Finset.sum_comm]
      congr 1; ext i
      rw [Finset.sum_comm]
    rw [h1]
    refine Finset.sum_eq_zero (fun i _ => Finset.sum_eq_zero (fun j _ => ?_))
    -- Separate the sum over `y : Fin k → V` into `y i` and the remaining coordinates `y'`.
    -- Equiv between `(Fin k → V)` and `V × ({l : Fin k // l ≠ i} → V)`.
    let e : (Fin k → V) ≃ V × ({l : Fin k // l ≠ i} → V) :=
      { toFun := fun y => (y i, fun l => y l.1)
        invFun := fun z l => if hl : l = i then z.1 else z.2 ⟨l, hl⟩
        left_inv := fun y => by
          funext l; by_cases hl : l = i
          · subst hl; simp
          · simp [hl]
        right_inv := fun ⟨v, rest⟩ => by
          ext
          · simp
          · rename_i l
            simp [l.2] }
    rw [← Equiv.sum_comp e.symm]
    rw [Fintype.sum_prod_type_right]
    refine Finset.sum_eq_zero (fun rest _ => ?_)
    -- Fix a reference value `a` at coordinate `i` to factor G i j out of the sum over v : V.
    let y0 : Fin k → V := e.symm (a, rest)
    have hG_const : ∀ v : V,
        G i j (Fin.cons a.1 (fun l => (e.symm (v, rest) l).1)) =
        G i j (Fin.cons a.1 (fun l => (y0 l).1)) := by
      intro v
      apply hGindep i j
      intro l
      refine Fin.cases ?_ ?_ l
      · intro _; simp
      · intro r hl
        have hri : r ≠ i := fun h => hl (congrArg Fin.succ h)
        simp [e, y0, hri]
    have hprod_split : ∀ v : V,
        (∏ l : Fin k, h (e.symm (v, rest) l)) =
        h v * ∏ l : Fin k, (if l = i then (1 : K) else h (y0 l)) := by
      intro v
      rw [← Finset.mul_prod_erase Finset.univ (fun l => h (e.symm (v, rest) l)) (Finset.mem_univ i)]
      have hhi : e.symm (v, rest) i = v := by simp [e]
      rw [hhi]
      congr 1
      rw [← Finset.mul_prod_erase Finset.univ (fun l => if l = i then (1 : K) else h (y0 l))
        (Finset.mem_univ i)]
      simp only [ite_true, one_mul]
      refine Finset.prod_congr rfl (fun l hl => ?_)
      have hli : l ≠ i := (Finset.mem_erase.mp hl).1
      simp [e, y0, hli]
    have hfactor : ∀ v : V,
        (p j (e.symm (v, rest) i).1 *
          G i j (Fin.cons a.1 (fun l => (e.symm (v, rest) l).1))) *
          (∏ l : Fin k, h (e.symm (v, rest) l)) =
        (h v * p j v.1) *
          (G i j (Fin.cons a.1 (fun l => (y0 l).1)) *
            ∏ l : Fin k, (if l = i then (1 : K) else h (y0 l))) := by
      intro v
      have hvi : e.symm (v, rest) i = v := by simp [e]
      rw [hvi, hG_const v, hprod_split v]
      ring
    simp_rw [hfactor, ← Finset.sum_mul]
    have hsum0 : ∑ v : V, h v * p j v.1 = 0 := hzero ⟨p j, hp j⟩
    rw [hsum0, zero_mul]
  -- Second, S = f (fun _ => a.1) * h a ^ k ≠ 0 since f is (k+1)-diagonal on V.
  have hS_ne : S ≠ 0 := by
    let yconst : Fin k → V := fun _ => a
    have hsingle : S = f (Fin.cons a.1 (fun i => (yconst i).1)) * ∏ i : Fin k, h (yconst i) := by
      dsimp only [S]
      refine Finset.sum_eq_single yconst ?_ ?_
      · intro y _ hyne
        have hnotmono : ¬ IsMonochromatic (Fin.cons a.1 (fun i => (y i).1)) := by
          intro hmono
          apply hyne
          funext i
          apply Subtype.ext
          have := hmono i.succ 0
          simpa using this
        have hmem : ∀ l : Fin (k + 1), (Fin.cons a.1 (fun i => (y i).1) : Fin (k + 1) → U) l ∈ V := by
          intro l
          induction l using Fin.cases with
          | zero => simp [a.2]
          | succ i => simp [(y i).2]
        have hf0 : f (Fin.cons a.1 (fun i => (y i).1)) = 0 := by
          by_contra hne
          exact hnotmono ((hf _ hmem).mp hne)
        rw [hf0, zero_mul]
      · intro hnot; exact (hnot (Finset.mem_univ _)).elim
    rw [hsingle]
    have hcons_eq : Fin.cons a.1 (fun i : Fin k => (yconst i).1) = (fun _ => a.1) := by
      funext l; refine Fin.cases rfl (fun _ => rfl) l
    rw [hcons_eq]
    have hf_ne : f (fun _ => a.1) ≠ 0 := by
      refine (hf _ (fun _ => a.2)).mpr (fun _ _ => rfl)
    have hprod_ne : (∏ _i : Fin k, h a) ≠ 0 := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      exact pow_ne_zero k ha_ne
    exact mul_ne_zero hf_ne hprod_ne
  exact hS_ne hS_zero

/-- Asymmetric multi-space slice-rank bound: if each slice `i : Fin k` has its single-variable
factors in a subspace `P i`, then `|V| ≤ ∑ i, finrank (P i)`. -/
theorem card_le_sum_finrank {k : ℕ}
    (V : Finset U) (f : (Fin (k + 1) → U) → K)
    (hf : IsKDiagonalOn V f)
    (P : Fin k → Submodule K (U → K))
    (m : Fin k → ℕ)
    (p : ∀ i : Fin k, Fin (m i) → U → K)
    (hp : ∀ i j, p i j ∈ P i)
    (G : ∀ i : Fin k, Fin (m i) → (Fin (k + 1) → U) → K)
    (hGindep : ∀ (i : Fin k) (j : Fin (m i)) (x y : Fin (k + 1) → U),
      (∀ l, l ≠ i.succ → x l = y l) → G i j x = G i j y)
    (hdecomp : ∀ x : Fin (k + 1) → U,
      f x = ∑ i : Fin k, ∑ j : Fin (m i), p i j (x i.succ) * G i j x) :
    V.card ≤ ∑ i : Fin k, Module.finrank K (P i) := by
  let Psup : Submodule K (U → K) := ⨆ i : Fin k, P i
  -- Pack all `(i, j)` pairs into a single finite index `Fin M`.
  let idx := Σ i : Fin k, Fin (m i)
  let e : Fin (Fintype.card idx) ≃ idx := (Fintype.equivFin idx).symm
  let pAll : Fin (Fintype.card idx) → U → K := fun t => p (e t).1 (e t).2
  let GAll : Fin k → Fin (Fintype.card idx) → (Fin (k + 1) → U) → K :=
    fun i t x => if h : (e t).1 = i then G i (h ▸ (e t).2) x else 0
  have hpAll : ∀ t, pAll t ∈ Psup := by
    intro t
    exact Submodule.mem_iSup_of_mem (e t).1 (hp (e t).1 (e t).2)
  have hGAll_indep : ∀ (i : Fin k) (t : Fin (Fintype.card idx)) (x y : Fin (k + 1) → U),
      (∀ l, l ≠ i.succ → x l = y l) → GAll i t x = GAll i t y := by
    intro i t x y hxy
    dsimp only [GAll]
    split_ifs with h
    · exact hGindep i (h ▸ (e t).2) x y hxy
    · rfl
  have hdecompAll : ∀ x : Fin (k + 1) → U,
      f x = ∑ i : Fin k, ∑ t : Fin (Fintype.card idx), pAll t (x i.succ) * GAll i t x := by
    intro x
    rw [hdecomp x]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    symm
    rw [Equiv.sum_comp e (fun z => p z.1 z.2 (x i.succ) * (if h : z.1 = i then G i (h ▸ z.2) x else 0))]
    rw [Fintype.sum_sigma]
    rw [Finset.sum_eq_single i]
    · refine Finset.sum_congr rfl (fun j _ => ?_)
      simp
    · intro i' _ hi'
      refine Finset.sum_eq_zero (fun j _ => ?_)
      simp [hi']
    · intro hnot; exact (hnot (Finset.mem_univ _)).elim
  have hle_sup := card_le_finrank_common V f hf Psup (Fintype.card idx) pAll hpAll GAll
    hGAll_indep hdecompAll
  have hsup_le : Module.finrank K Psup ≤ ∑ i : Fin k, Module.finrank K (P i) := by
    have hgen : ∀ s : Finset (Fin k),
        Module.finrank K ↥(s.sup P) ≤ ∑ i ∈ s, Module.finrank K (P i) := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        simp only [Finset.sum_empty]
        exact le_of_eq (finrank_bot K (U → K))
      | @insert a s ha ih =>
        rw [Finset.sup_insert, Finset.sum_insert ha]
        have hadd := Submodule.finrank_sup_add_finrank_inf_eq (P a) (s.sup P)
        omega
    have hEq : Psup = Finset.univ.sup P := by
      dsimp only [Psup]
      exact (Finset.sup_univ_eq_iSup P).symm
    have htrans : ∀ Q : Submodule K (U → K), Q = Finset.univ.sup P →
        Module.finrank K Q ≤ ∑ i : Fin k, Module.finrank K (P i) := by
      rintro Q rfl; exact hgen Finset.univ
    exact htrans Psup hEq
  exact hle_sup.trans hsup_le

end MultiSpaceRank

end Sunflower
