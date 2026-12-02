import Sunflower.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Powerset
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Data.Nat.Choose.Sum

/-!
# Random Block Transfer Theorems: 1-of-`D` and Pointed `0`-or-`1`-of-`(D - 1)`

We prove two quantitative reductions from vector $k$-sunflower bounds to set $k$-sunflower bounds
using purely finite double counting over `Equiv.Perm (Fin N)` (zero measure theory):
1. **Theorem 2A (`transfer_one_of_D`)**: Constant-prefactor 1-of-$D$ block transfer:
   $$|\mathcal{F}| \le K (1 + \rho^{-1}) \bigl(1 + \rho^{1/(D - 1)}\bigr)^N.$$
2. **Theorem 2B (`transfer_zero_or_one`)**: Our sharpened **pointed $0$-or-$1$-of-$(D - 1)$
   block transfer**, exploiting the fact that $\emptyset$ acts as a sunflower wildcard inside
   each block of size $D - 1$, boosting the exponent by an unconditional factor of $D / (D - 1)$:
   $$|\mathcal{F}| \le K (N + 1) \bigl(\rho^{-1} + \rho^{-1 - \frac{D}{(D - 1)^2}}\bigr)
     \bigl(1 + \rho^{\frac{D}{(D - 1)^2}}\bigr)^N.$$
-/

namespace Sunflower

open scoped BigOperators

section PermDoubleCount

/-- Helper: any two `s`-element subsets of `Fin N` are mapped to each other by a permutation
of `Fin N`. -/
lemma exists_perm_map_eq {N s : ℕ} {A B : Finset (Fin N)}
    (hA : A.card = s) (hB : B.card = s) :
    ∃ σ : Equiv.Perm (Fin N), A.map σ.toEmbedding = B := by
  have hAc : (Finset.univ \ A).card = N - s := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hA]
  have hBc : (Finset.univ \ B).card = N - s := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hB]
  let e1 : {x : Fin N // x ∈ A} ≃ {x : Fin N // x ∈ B} :=
    Fintype.equivOfCardEq (by simp [hA, hB])
  let e2 : {x : Fin N // x ∉ A} ≃ {x : Fin N // x ∉ B} :=
    Fintype.equivOfCardEq (by
      have h1 : Fintype.card {x : Fin N // x ∉ A} = (Finset.univ \ A).card := by
        rw [← Fintype.card_coe]; apply Fintype.card_congr
        exact { toFun := fun ⟨x, hx⟩ => ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩⟩
                invFun := fun ⟨x, hx⟩ => ⟨x, (Finset.mem_sdiff.mp hx).2⟩
                left_inv := fun _ => rfl
                right_inv := fun _ => rfl }
      have h2 : Fintype.card {x : Fin N // x ∉ B} = (Finset.univ \ B).card := by
        rw [← Fintype.card_coe]; apply Fintype.card_congr
        exact { toFun := fun ⟨x, hx⟩ => ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩⟩
                invFun := fun ⟨x, hx⟩ => ⟨x, (Finset.mem_sdiff.mp hx).2⟩
                left_inv := fun _ => rfl
                right_inv := fun _ => rfl }
      rw [h1, h2, hAc, hBc])
  let σ : Equiv.Perm (Fin N) :=
    (Equiv.sumCompl (fun x : Fin N => x ∈ A)).symm.trans
      ((Equiv.sumCongr e1 e2).trans (Equiv.sumCompl (fun x : Fin N => x ∈ B)))
  refine ⟨σ, ?_⟩
  ext y
  simp only [Finset.mem_map, Equiv.coe_toEmbedding]
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hσx : σ x = (e1 ⟨x, hx⟩).1 := by
      dsimp only [σ]
      simp [Equiv.sumCompl_symm_apply_of_pos hx]
    rw [hσx]
    exact (e1 ⟨x, hx⟩).2
  · intro hy
    let x := (e1.symm ⟨y, hy⟩)
    refine ⟨x.1, x.2, ?_⟩
    dsimp only [σ]
    simp [Equiv.sumCompl_symm_apply_of_pos x.2, x]

/-- Pure finite double-counting over `Equiv.Perm (Fin N)`:
if `ℱs` and `𝒢₀` are families of `s`-element subsets of `Fin N` and
`|(ℱs ∩ 𝒢₀.image (·.map σ))| ≤ M` for every permutation `σ : Equiv.Perm (Fin N)`, then
`|ℱs| * |𝒢₀| ≤ N.choose s * M`. -/
theorem double_count_perm_family {N s : ℕ} {M : ℝ}
    (ℱs 𝒢₀ : Finset (Finset (Fin N)))
    (hℱ : ∀ F ∈ ℱs, F.card = s)
    (h𝒢 : ∀ G ∈ 𝒢₀, G.card = s)
    (hbound : ∀ σ : Equiv.Perm (Fin N),
      ((ℱs ∩ 𝒢₀.image (fun G => G.map σ.toEmbedding)).card : ℝ) ≤ M) :
    (ℱs.card : ℝ) * (𝒢₀.card : ℝ) ≤ (Nat.choose N s : ℝ) * M := by
  let P := Equiv.Perm (Fin N)
  -- For any two s-element sets F, G, let c F G = |{σ : Equiv.Perm (Fin N) | G.map σ = F}|
  let c : Finset (Fin N) → Finset (Fin N) → ℕ := fun F G =>
    (Finset.univ.filter (fun σ : Equiv.Perm (Fin N) => G.map σ.toEmbedding = F)).card
  have hc_eq : ∀ F₁ F₂ G₁ G₂ : Finset (Fin N),
      F₁.card = s → F₂.card = s → G₁.card = s → G₂.card = s →
      c F₁ G₁ = c F₂ G₂ := by
    intro F₁ F₂ G₁ G₂ hF₁ hF₂ hG₁ hG₂
    obtain ⟨τF, hτF⟩ := exists_perm_map_eq hF₁ hF₂
    obtain ⟨τG, hτG⟩ := exists_perm_map_eq hG₁ hG₂
    dsimp only [c]
    refine Finset.card_bij (fun (σ : Equiv.Perm (Fin N)) _ => τF * σ * τG⁻¹) ?_ ?_ ?_
    · intro σ hσ
      have hmap : G₁.map σ.toEmbedding = F₁ := (Finset.mem_filter.mp hσ).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      ext y
      simp only [Finset.mem_map, Equiv.coe_toEmbedding]
      constructor
      · rintro ⟨x, hx, rfl⟩
        rw [← hτG] at hx
        rcases Finset.mem_map.mp hx with ⟨z, hz, rfl⟩
        simp only [Equiv.coe_toEmbedding]
        have hval : (τF * σ * τG⁻¹) (τG z) = τF (σ z) := by
          simp only [Equiv.Perm.mul_apply, Equiv.Perm.inv_def, Equiv.symm_apply_apply]
        rw [hval, ← hτF]
        exact Finset.mem_map.mpr ⟨σ z, hmap ▸ Finset.mem_map.mpr ⟨z, hz, rfl⟩, rfl⟩
      · intro hy
        rw [← hτF] at hy
        rcases Finset.mem_map.mp hy with ⟨w, hw, rfl⟩
        rw [← hmap] at hw
        rcases Finset.mem_map.mp hw with ⟨z, hz, rfl⟩
        refine ⟨τG z, hτG ▸ Finset.mem_map.mpr ⟨z, hz, rfl⟩, ?_⟩
        simp only [Equiv.coe_toEmbedding, Equiv.Perm.mul_apply, Equiv.Perm.inv_def,
          Equiv.symm_apply_apply]
    · intro σ₁ _ σ₂ _ hEq
      have h1 := mul_right_cancel hEq
      exact mul_left_cancel h1
    · intro σ' hσ'
      refine ⟨τF⁻¹ * σ' * τG, ?_, by group⟩
      have hmap' : G₂.map σ'.toEmbedding = F₂ := (Finset.mem_filter.mp hσ').2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      ext y
      simp only [Finset.mem_map, Equiv.coe_toEmbedding]
      constructor
      · rintro ⟨z, hz, rfl⟩
        have hz2 : τG z ∈ G₂ := hτG ▸ Finset.mem_map.mpr ⟨z, hz, rfl⟩
        have hw : σ' (τG z) ∈ F₂ := hmap' ▸ Finset.mem_map.mpr ⟨τG z, hz2, rfl⟩
        rw [← hτF] at hw
        rcases Finset.mem_map.mp hw with ⟨u, hu, huEq⟩
        simp only [Equiv.coe_toEmbedding] at huEq
        have hval : (τF⁻¹ * σ' * τG) z = u := by
          rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ← huEq]
          exact τF.symm_apply_apply u
        exact hval ▸ hu
      · intro hy
        have hy2 : τF y ∈ F₂ := hτF ▸ Finset.mem_map.mpr ⟨y, hy, rfl⟩
        rw [← hmap'] at hy2
        rcases Finset.mem_map.mp hy2 with ⟨w, hw, hwEq⟩
        rw [← hτG] at hw
        rcases Finset.mem_map.mp hw with ⟨z, hz, rfl⟩
        simp only [Equiv.coe_toEmbedding] at hwEq
        refine ⟨z, hz, ?_⟩
        rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hwEq]
        exact τF.symm_apply_apply y
  -- For any fixed G of size s, ∑ F ∈ powersetCard s univ, c F G = |P|
  have hc_mul_choose : ∀ F G : Finset (Fin N), F.card = s → G.card = s →
      c F G * Nat.choose N s = Fintype.card P := by
    intro F G hF hG
    let S := (Finset.univ : Finset (Fin N)).powersetCard s
    have hScard : S.card = Nat.choose N s := by
      rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    have hsum : ∑ F' ∈ S, c F' G = Fintype.card P := by
      have hpart := Finset.card_eq_sum_card_fiberwise
        (f := fun σ : P => G.map σ.toEmbedding) (s := (Finset.univ : Finset P)) (t := S)
        (fun σ _ => Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by rw [Finset.card_map, hG]⟩)
      rw [Finset.card_univ] at hpart
      exact hpart.symm
    have hconst : ∑ F' ∈ S, c F' G = S.card * c F G := by
      rw [← smul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_congr rfl (fun F' hF' => ?_)
      exact hc_eq F' F G G (Finset.mem_powersetCard.mp hF').2 hF hG hG
    rw [hconst, hScard, mul_comm] at hsum
    exact hsum
  -- Double count ∑ σ : P, (ℱs ∩ 𝒢₀.image (·.map σ)).card = ∑ F ∈ ℱs, ∑ G ∈ 𝒢₀, c F G
  have hdouble : (∑ σ : Equiv.Perm (Fin N), (ℱs ∩ 𝒢₀.image (fun G => G.map σ.toEmbedding)).card) =
      ∑ F ∈ ℱs, ∑ G ∈ 𝒢₀, c F G := by
    have hlhs : ∀ σ : Equiv.Perm (Fin N), (ℱs ∩ 𝒢₀.image (fun G => G.map σ.toEmbedding)).card =
        ∑ F ∈ ℱs, ∑ G ∈ 𝒢₀, if G.map σ.toEmbedding = F then 1 else 0 := by
      intro σ
      have h1 : (ℱs ∩ 𝒢₀.image (fun G => G.map σ.toEmbedding)).card =
          ∑ F ∈ ℱs, if F ∈ 𝒢₀.image (fun G => G.map σ.toEmbedding) then 1 else 0 := by
        rw [Finset.sum_boole, Nat.cast_id]
        congr 1
      rw [h1]
      refine Finset.sum_congr rfl (fun F _ => ?_)
      by_cases hmem : F ∈ 𝒢₀.image (fun G => G.map σ.toEmbedding)
      · rw [if_pos hmem]
        rcases Finset.mem_image.mp hmem with ⟨G0, hG0, hG0eq⟩
        rw [Finset.sum_eq_single G0]
        · simp [hG0eq]
        · intro G _ hGne
          have hne : G.map σ.toEmbedding ≠ F := by
            intro hEq
            apply hGne
            have hinj : Function.Injective (fun H : Finset (Fin N) => H.map σ.toEmbedding) := by
              intro H₁ H₂ hH
              ext x
              have := Finset.ext_iff.mp hH (σ x)
              simpa using this
            exact hinj (hEq.trans hG0eq.symm)
          simp [hne]
        · intro hnot; exact (hnot hG0).elim
      · rw [if_neg hmem]
        symm
        refine Finset.sum_eq_zero (fun G hG => ?_)
        have hne : G.map σ.toEmbedding ≠ F := fun hEq =>
          hmem (Finset.mem_image.mpr ⟨G, hG, hEq⟩)
        simp [hne]
    simp_rw [hlhs]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun F _ => ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun G _ => ?_)
    dsimp only [c, P]
    simp
  -- Multiply by Nat.choose N s and bound by Fintype.card P * M!
  have hP_pos : (0 : ℝ) < (Fintype.card P : ℝ) := by
    have : 0 < Fintype.card P := Fintype.card_pos
    exact_mod_cast this
  have hsum_eq : (∑ F ∈ ℱs, ∑ G ∈ 𝒢₀, c F G) * Nat.choose N s =
      ℱs.card * 𝒢₀.card * Fintype.card P := by
    rw [Finset.sum_mul]
    have hinner : ∀ F ∈ ℱs, (∑ G ∈ 𝒢₀, c F G) * Nat.choose N s = 𝒢₀.card * Fintype.card P := by
      intro F hF
      rw [Finset.sum_mul]
      calc ∑ G ∈ 𝒢₀, c F G * Nat.choose N s
          = ∑ _G ∈ 𝒢₀, Fintype.card P := Finset.sum_congr rfl (fun G hG =>
              hc_mul_choose F G (hℱ F hF) (h𝒢 G hG))
        _ = 𝒢₀.card * Fintype.card P := by simp
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul, mul_assoc]
  have hineq : ((∑ σ : P, (ℱs ∩ 𝒢₀.image (fun G => G.map σ.toEmbedding)).card : ℕ) : ℝ) ≤
      (Fintype.card P : ℝ) * M := by
    push_cast
    calc ∑ σ : P, ((ℱs ∩ 𝒢₀.image (fun G => G.map σ.toEmbedding)).card : ℝ)
        ≤ ∑ _σ : P, M := Finset.sum_le_sum (fun σ _ => hbound σ)
      _ = (Fintype.card P : ℝ) * M := by simp
  have hreal_eq : (ℱs.card : ℝ) * (𝒢₀.card : ℝ) * (Fintype.card P : ℝ) =
      ((∑ σ : P, (ℱs ∩ 𝒢₀.image (fun G => G.map σ.toEmbedding)).card : ℕ) : ℝ) *
        (Nat.choose N s : ℝ) := by
    rw [hdouble]
    exact_mod_cast hsum_eq.symm
  have hmul_le : (ℱs.card : ℝ) * (𝒢₀.card : ℝ) * (Fintype.card P : ℝ) ≤
      (Nat.choose N s : ℝ) * M * (Fintype.card P : ℝ) := by
    rw [hreal_eq]
    have hch_nn : (0 : ℝ) ≤ (Nat.choose N s : ℝ) := Nat.cast_nonneg _
    nlinarith
  exact le_of_mul_le_mul_right hmul_le hP_pos

end PermDoubleCount

section OneOfDTransfer

/-- **Theorem 2A (Constant-Prefactor 1-of-`D` Random Block Transfer)**:
Suppose `D ≥ 2`, `K ≥ 0`, `0 < ρ < 1`, and every `k`-sunflower-free vector family
`V ⊆ [D]^t` satisfies `|V| ≤ K * (D * ρ) ^ t` (for all `t ≥ 0`).
Then every `k`-sunflower-free set family `ℱ ⊆ 2^{[N]}` satisfies
$$|\mathcal{F}| \le K (1 + \rho^{-1}) \bigl(1 + \rho^{1/(D - 1)}\bigr)^N.$$ -/
theorem transfer_one_of_D {k D N : ℕ} (hk : 2 ≤ k) (hD : 2 ≤ D)
    {K ρ : ℝ} (hK : 0 ≤ K) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hvec : ∀ (t : ℕ) (V : Finset (Fin t → Fin D)),
      IsVectorSunflowerFree k V → (V.card : ℝ) ≤ K * ((D : ℝ) * ρ) ^ t)
    (ℱ : Finset (Finset (Fin N))) (hℱ : IsSetSunflowerFree k ℱ) :
    (ℱ.card : ℝ) ≤ K * (1 + ρ⁻¹) * (1 + ρ ^ ((1 : ℝ) / ((D - 1 : ℕ) : ℝ))) ^ N := by
  have hDpos : (0 : ℝ) < (D : ℝ) := by positivity
  have hD1pos : (0 : ℝ) < ((D - 1 : ℕ) : ℝ) := by
    have : 0 < D - 1 := by omega
    exact_mod_cast this
  -- Bound each size layer ℱ_s = {F ∈ ℱ | F.card = s}
  have hlayer : ∀ s ∈ Finset.range (N + 1),
      ((ℱ.filter (fun F => F.card = s)).card : ℝ) ≤
      (Nat.choose N s : ℝ) * (K * ρ ^ (min s ((N - s) / (D - 1)))) := by
    intro s hs
    have hsN : s ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
    let t := min s ((N - s) / (D - 1))
    have ht_le_s : t ≤ s := min_le_left _ _
    have ht_le_div : t ≤ (N - s) / (D - 1) := min_le_right _ _
    have hDt_add : D * t + (s - t) ≤ N := by
      have h1 : t * (D - 1) ≤ N - s := (Nat.le_div_iff_mul_le (by omega : 0 < D - 1)).mp ht_le_div
      have h2 : D * t = t * (D - 1) + t := by
        have hD1 : D = (D - 1) + 1 := by omega
        conv_lhs => rw [hD1]
        ring
      omega
    -- Canonical embedding φ : (Fin t → Fin D) → Finset (Fin N)
    -- Block i (i : Fin t) uses elements {D*i + j | j : Fin D}, and R₀ uses {D*t, ..., D*t + (s-t) - 1}.
    let R₀ : Finset (Fin N) :=
      Finset.univ.filter (fun x : Fin N => D * t ≤ x.val ∧ x.val < D * t + (s - t))
    let φ : (Fin t → Fin D) → Finset (Fin N) := fun v =>
      R₀ ∪ Finset.univ.image (fun i : Fin t => (⟨D * i.val + (v i).val, by
        have hi : i.val + 1 ≤ t := i.isLt
        have hvi : (v i).val < D := (v i).isLt
        have : D * i.val + (v i).val < D * (i.val + 1) := by nlinarith
        have : D * (i.val + 1) ≤ D * t := Nat.mul_le_mul_left D hi
        omega⟩ : Fin N))
    have hφ_inj : Function.Injective φ := by
      intro v₁ v₂ hEq
      funext i
      have hmem : (⟨D * i.val + (v₁ i).val, by
          have hi : i.val + 1 ≤ t := i.isLt
          have hvi : (v₁ i).val < D := (v₁ i).isLt
          have : D * i.val + (v₁ i).val < D * (i.val + 1) := by nlinarith
          have : D * (i.val + 1) ≤ D * t := Nat.mul_le_mul_left D hi
          omega⟩ : Fin N) ∈ φ v₁ :=
        Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)
      rw [hEq] at hmem
      rcases Finset.mem_union.mp hmem with hR | hI
      · have hge := (Finset.mem_filter.mp hR).2.1
        dsimp at hge
        have hi : i.val + 1 ≤ t := i.isLt
        have hvi : (v₁ i).val < D := (v₁ i).isLt
        have : D * i.val + (v₁ i).val < D * (i.val + 1) := by nlinarith
        have : D * (i.val + 1) ≤ D * t := Nat.mul_le_mul_left D hi
        omega
      · rcases Finset.mem_image.mp hI with ⟨j, _, hjEq⟩
        have hvalEq : D * j.val + (v₂ j).val = D * i.val + (v₁ i).val := congrArg Fin.val hjEq
        have hdiv : (D * j.val + (v₂ j).val) / D = j.val := by
          rw [Nat.mul_add_div (by omega : 0 < D), Nat.div_eq_of_lt (v₂ j).isLt, add_zero]
        have hdiv' : (D * i.val + (v₁ i).val) / D = i.val := by
          rw [Nat.mul_add_div (by omega : 0 < D), Nat.div_eq_of_lt (v₁ i).isLt, add_zero]
        have hji : j = i := Fin.ext (by rw [← hdiv, hvalEq, hdiv'])
        subst hji
        exact Fin.ext (by omega)
    have hR₀_card : R₀.card = s - t := by
      have himg : R₀.image Fin.val = Finset.Ico (D * t) (D * t + (s - t)) := by
        ext x; simp only [R₀, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_Ico]
        constructor
        · rintro ⟨y, hy, rfl⟩; exact hy
        · intro hx; exact ⟨⟨x, by omega⟩, hx, rfl⟩
      rw [← Finset.card_image_of_injective _ Fin.val_injective, himg, Nat.card_Ico]; omega
    have hφ_card : ∀ v : Fin t → Fin D, (φ v).card = s := by
      intro v
      dsimp only [φ]
      have hdisj : Disjoint R₀ (Finset.univ.image (fun i : Fin t =>
          (⟨D * i.val + (v i).val, by
            have hi : i.val + 1 ≤ t := i.isLt
            have hvi : (v i).val < D := (v i).isLt
            have : D * i.val + (v i).val < D * (i.val + 1) := by nlinarith
            have : D * (i.val + 1) ≤ D * t := Nat.mul_le_mul_left D hi
            omega⟩ : Fin N))) := by
        rw [Finset.disjoint_left]
        intro x hxR hxI
        have hge := (Finset.mem_filter.mp hxR).2.1
        rcases Finset.mem_image.mp hxI with ⟨i, _, rfl⟩
        dsimp at hge
        have hi : i.val + 1 ≤ t := i.isLt
        have hvi : (v i).val < D := (v i).isLt
        have : D * i.val + (v i).val < D * (i.val + 1) := by nlinarith
        have : D * (i.val + 1) ≤ D * t := Nat.mul_le_mul_left D hi
        omega
      have hinj_i : Function.Injective (fun i : Fin t =>
          (⟨D * i.val + (v i).val, by
            have hi : i.val + 1 ≤ t := i.isLt
            have hvi : (v i).val < D := (v i).isLt
            have : D * i.val + (v i).val < D * (i.val + 1) := by nlinarith
            have : D * (i.val + 1) ≤ D * t := Nat.mul_le_mul_left D hi
            omega⟩ : Fin N)) := by
        intro i j hEq
        have hvalEq : D * i.val + (v i).val = D * j.val + (v j).val := congrArg Fin.val hEq
        have hdiv : (D * i.val + (v i).val) / D = i.val := by
          rw [Nat.mul_add_div (by omega : 0 < D), Nat.div_eq_of_lt (v i).isLt, add_zero]
        have hdiv' : (D * j.val + (v j).val) / D = j.val := by
          rw [Nat.mul_add_div (by omega : 0 < D), Nat.div_eq_of_lt (v j).isLt, add_zero]
        exact Fin.ext (by rw [← hdiv, hvalEq, hdiv'])
      rw [Finset.card_union_of_disjoint hdisj, hR₀_card,
        Finset.card_image_of_injective _ hinj_i, Finset.card_univ, Fintype.card_fin]
      omega
    -- Sunflower preservation: if x : Fin k → Fin t → Fin D is a vector sunflower,
    -- then a ↦ (φ (x a)).map σ is a set sunflower!
    have hsf_pres : ∀ (σ : Equiv.Perm (Fin N)) (x : Fin k → Fin t → Fin D),
        IsVectorSunflower x → IsSetSunflower (fun a => (φ (x a)).map σ.toEmbedding) := by
      intro σ x ⟨hinj, hcoord⟩
      refine ⟨?_, ?_⟩
      · intro a b hEq
        have hφEq : φ (x a) = φ (x b) := by
          ext z
          have := Finset.ext_iff.mp hEq (σ z)
          simpa using this
        exact hinj (hφ_inj hφEq)
      · open Classical in
        -- Common core C = (R₀ ∪ {D*i + x 0 i | coordinate i is monochromatic}).map σ
        let core0 : Finset (Fin N) := R₀ ∪
          (Finset.univ.filter (fun i : Fin t => IsMonochromatic (fun a => x a i))).image
            (fun i => (⟨D * i.val + (x ⟨0, by omega⟩ i).val, by
              have hi : i.val + 1 ≤ t := i.isLt
              have hvi : (x ⟨0, by omega⟩ i).val < D := (x ⟨0, by omega⟩ i).isLt
              have : D * i.val + (x ⟨0, by omega⟩ i).val < D * (i.val + 1) := by nlinarith
              have : D * (i.val + 1) ≤ D * t := Nat.mul_le_mul_left D hi
              omega⟩ : Fin N))
        refine ⟨core0.map σ.toEmbedding, fun a b hab => ?_⟩
        rw [← Finset.map_inter]
        congr 1
        ext z
        simp only [Finset.mem_inter, φ, core0, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
          true_and]
        constructor
        · rintro ⟨hzR | ⟨i, rfl⟩, hzR' | ⟨j, hjEq⟩⟩
          · exact Or.inl hzR
          · exact Or.inl hzR
          · exact Or.inl hzR'
          · have hvalEq : D * j.val + (x b j).val = D * i.val + (x a i).val := congrArg Fin.val hjEq
            have hdiv : (D * j.val + (x b j).val) / D = j.val := by
              rw [Nat.mul_add_div (by omega : 0 < D), Nat.div_eq_of_lt (x b j).isLt, add_zero]
            have hdiv' : (D * i.val + (x a i).val) / D = i.val := by
              rw [Nat.mul_add_div (by omega : 0 < D), Nat.div_eq_of_lt (x a i).isLt, add_zero]
            have hji : j = i := Fin.ext (by rw [← hdiv, hvalEq, hdiv'])
            subst hji
            have hxEq : x a j = x b j := Fin.ext (by omega)
            rcases hcoord j with hmono | hrain
            · have h0a : x ⟨0, by omega⟩ j = x a j := hmono ⟨0, by omega⟩ a
              refine Or.inr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hmono⟩, ?_⟩
              exact Fin.ext (by dsimp; rw [h0a])
            · exact (hab (hrain hxEq)).elim
        · rintro (hzR | ⟨i, hiF, rfl⟩)
          · exact ⟨Or.inl hzR, Or.inl hzR⟩
          · have hmono : IsMonochromatic (fun a => x a i) := (Finset.mem_filter.mp hiF).2
            have ha0 : x a i = x ⟨0, by omega⟩ i := hmono a ⟨0, by omega⟩
            have hb0 : x b i = x ⟨0, by omega⟩ i := hmono b ⟨0, by omega⟩
            refine ⟨Or.inr ⟨i, Fin.ext (by dsimp; rw [ha0])⟩,
              Or.inr ⟨i, Fin.ext (by dsimp; rw [hb0])⟩⟩
    let ℱs := ℱ.filter (fun F => F.card = s)
    let 𝒢₀ : Finset (Finset (Fin N)) := Finset.univ.image φ
    have h𝒢₀_card : 𝒢₀.card = D ^ t := by
      rw [Finset.card_image_of_injective _ hφ_inj, Finset.card_univ, Fintype.card_fun,
        Fintype.card_fin, Fintype.card_fin]
    have hper_σ : ∀ σ : Equiv.Perm (Fin N),
        ((ℱs ∩ 𝒢₀.image (fun G => G.map σ.toEmbedding)).card : ℝ) ≤ K * ((D : ℝ) * ρ) ^ t := by
      intro σ
      let V : Finset (Fin t → Fin D) :=
        Finset.univ.filter (fun v => (φ v).map σ.toEmbedding ∈ ℱs)
      have hV_free : IsVectorSunflowerFree k V := by
        intro x hx hsf
        have hmem : ∀ a : Fin k, (φ (x a)).map σ.toEmbedding ∈ ℱ := fun a =>
          (Finset.mem_filter.mp (Finset.mem_filter.mp (hx a)).2).1
        exact hℱ _ hmem (hsf_pres σ x hsf)
      have hcard_eq' : V.card = (ℱs ∩ 𝒢₀.image (fun G => G.map σ.toEmbedding)).card := by
        refine Finset.card_bij (fun v _ => (φ v).map σ.toEmbedding) ?_ ?_ ?_
        · intro v hv
          refine Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hv).2, ?_⟩
          exact Finset.mem_image.mpr ⟨φ v, Finset.mem_image.mpr ⟨v, Finset.mem_univ v, rfl⟩, rfl⟩
        · intro v₁ _ v₂ _ hEq
          have hφEq : φ v₁ = φ v₂ := by
            ext z; have := Finset.ext_iff.mp hEq (σ z); simpa using this
          exact hφ_inj hφEq
        · intro F hF
          rcases Finset.mem_inter.mp hF with ⟨hF1, hF2⟩
          rcases Finset.mem_image.mp hF2 with ⟨G, hG, rfl⟩
          rcases Finset.mem_image.mp hG with ⟨v, _, rfl⟩
          exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hF1⟩, rfl⟩
      rw [← hcard_eq']
      exact hvec t V hV_free
    have hdc := double_count_perm_family ℱs 𝒢₀
      (fun F hF => (Finset.mem_filter.mp hF).2)
      (fun G hG => by rcases Finset.mem_image.mp hG with ⟨v, _, rfl⟩; exact hφ_card v)
      hper_σ
    rw [h𝒢₀_card] at hdc
    have hDt_pos : (0 : ℝ) < (D : ℝ) ^ t := pow_pos hDpos t
    have hmul : (ℱs.card : ℝ) * (D : ℝ) ^ t ≤
        ((Nat.choose N s : ℝ) * (K * ρ ^ t)) * (D : ℝ) ^ t := by
      calc (ℱs.card : ℝ) * (D : ℝ) ^ t
          = (ℱs.card : ℝ) * ((D ^ t : ℕ) : ℝ) := by push_cast; rfl
        _ ≤ (Nat.choose N s : ℝ) * (K * ((D : ℝ) * ρ) ^ t) := hdc
        _ = ((Nat.choose N s : ℝ) * (K * ρ ^ t)) * (D : ℝ) ^ t := by rw [mul_pow]; ring
    exact le_of_mul_le_mul_right hmul hDt_pos
  -- Bound ρ ^ (min s ((N - s) / (D - 1))) ≤ ρ ^ s + ρ⁻¹ * (ρ ^ (1/(D-1))) ^ (N - s)
  have hmin_le : ∀ s ∈ Finset.range (N + 1),
      ρ ^ (min s ((N - s) / (D - 1))) ≤
        ρ ^ s + ρ⁻¹ * (ρ ^ ((1 : ℝ) / ((D - 1 : ℕ) : ℝ))) ^ (N - s) := by
    intro s hs
    have hsN : s ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
    have h1 : 0 ≤ ρ ^ s := pow_nonneg hρ0.le s
    have h2 : 0 ≤ ρ⁻¹ * (ρ ^ ((1 : ℝ) / ((D - 1 : ℕ) : ℝ))) ^ (N - s) := by positivity
    by_cases hle : s ≤ (N - s) / (D - 1)
    · rw [min_eq_left hle]; linarith
    · rw [min_eq_right (le_of_not_ge hle)]
      have hdiv_ge : ((N - s : ℕ) : ℝ) / ((D - 1 : ℕ) : ℝ) - 1 ≤ (((N - s) / (D - 1) : ℕ) : ℝ) := by
        have hlt : N - s < ((N - s) / (D - 1) + 1) * (D - 1) := by
          have := Nat.lt_div_mul_add (a := N - s) (b := D - 1) (by omega)
          nlinarith
        have hltR : ((N - s : ℕ) : ℝ) < ((((N - s) / (D - 1) : ℕ) : ℝ) + 1) * ((D - 1 : ℕ) : ℝ) := by
          exact_mod_cast hlt
        have hdiv : ((N - s : ℕ) : ℝ) / ((D - 1 : ℕ) : ℝ) < (((N - s) / (D - 1) : ℕ) : ℝ) + 1 :=
          (div_lt_iff₀ hD1pos).mpr hltR
        linarith
      have hpow_le : ρ ^ ((N - s) / (D - 1)) ≤
          ρ⁻¹ * (ρ ^ ((1 : ℝ) / ((D - 1 : ℕ) : ℝ))) ^ (N - s) := by
        rw [← Real.rpow_natCast ρ ((N - s) / (D - 1))]
        have hrhs : ρ⁻¹ * (ρ ^ ((1 : ℝ) / ((D - 1 : ℕ) : ℝ))) ^ (N - s) =
            ρ ^ (((N - s : ℕ) : ℝ) / ((D - 1 : ℕ) : ℝ) - 1) := by
          rw [← Real.rpow_natCast (ρ ^ ((1 : ℝ) / ((D - 1 : ℕ) : ℝ))),
            ← Real.rpow_mul hρ0.le, ← Real.rpow_neg_one ρ, ← Real.rpow_add hρ0]
          congr 1; ring
        rw [hrhs]
        exact Real.rpow_le_rpow_of_exponent_ge hρ0 hρ1.le hdiv_ge
      linarith
  -- Sum over s = 0..N using the binomial theorem (add_pow)!
  have hℱ_part : ℱ.card = ∑ s ∈ Finset.range (N + 1), (ℱ.filter (fun F => F.card = s)).card := by
    have := Finset.card_eq_sum_card_fiberwise (f := Finset.card) (s := ℱ)
      (t := Finset.range (N + 1)) (fun F _ => by
        refine Finset.mem_range.mpr (Nat.lt_succ_of_le ?_)
        exact (Finset.card_le_univ F).trans (by simp))
    exact this
  have hsum : (ℱ.card : ℝ) ≤
      K * (1 + ρ) ^ N + K * ρ⁻¹ * (1 + ρ ^ ((1 : ℝ) / ((D - 1 : ℕ) : ℝ))) ^ N := by
    rw [hℱ_part]
    push_cast
    calc ∑ s ∈ Finset.range (N + 1), ((ℱ.filter (fun F => F.card = s)).card : ℝ)
        ≤ ∑ s ∈ Finset.range (N + 1),
            (Nat.choose N s : ℝ) * (K * (ρ ^ s + ρ⁻¹ * (ρ ^ ((1 : ℝ) / ((D - 1 : ℕ) : ℝ))) ^ (N - s))) := by
          refine Finset.sum_le_sum (fun s hs => (hlayer s hs).trans ?_)
          have hch : (0 : ℝ) ≤ (Nat.choose N s : ℝ) := Nat.cast_nonneg _
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hmin_le s hs) hK) hch
      _ = K * (∑ s ∈ Finset.range (N + 1), (ρ ^ s) * (1 : ℝ) ^ (N - s) * (Nat.choose N s : ℝ)) +
          K * ρ⁻¹ * (∑ s ∈ Finset.range (N + 1),
            (1 : ℝ) ^ s * (ρ ^ ((1 : ℝ) / ((D - 1 : ℕ) : ℝ))) ^ (N - s) * (Nat.choose N s : ℝ)) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl (fun s _ => by ring)
      _ = K * (ρ + 1) ^ N + K * ρ⁻¹ * (1 + ρ ^ ((1 : ℝ) / ((D - 1 : ℕ) : ℝ))) ^ N := by
          rw [← add_pow ρ 1 N, ← add_pow 1 (ρ ^ ((1 : ℝ) / ((D - 1 : ℕ) : ℝ))) N]
      _ = K * (1 + ρ) ^ N + K * ρ⁻¹ * (1 + ρ ^ ((1 : ℝ) / ((D - 1 : ℕ) : ℝ))) ^ N := by ring
  -- Since D ≥ 2, 1/(D-1) ≤ 1 and ρ < 1 ⇒ ρ ≤ ρ^(1/(D-1)) ⇒ (1 + ρ)^N ≤ (1 + ρ^(1/(D-1)))^N
  have hρ_le : ρ ≤ ρ ^ ((1 : ℝ) / ((D - 1 : ℕ) : ℝ)) := by
    have hexp : (1 : ℝ) / ((D - 1 : ℕ) : ℝ) ≤ 1 := by
      rw [div_le_one hD1pos]
      have : 1 ≤ D - 1 := by omega
      exact_mod_cast this
    conv_lhs => rw [← Real.rpow_one ρ]
    exact Real.rpow_le_rpow_of_exponent_ge hρ0 hρ1.le hexp
  have hpow_le : (1 + ρ) ^ N ≤ (1 + ρ ^ ((1 : ℝ) / ((D - 1 : ℕ) : ℝ))) ^ N :=
    pow_le_pow_left₀ (by linarith) (by linarith) N
  calc (ℱ.card : ℝ)
      ≤ K * (1 + ρ) ^ N + K * ρ⁻¹ * (1 + ρ ^ ((1 : ℝ) / ((D - 1 : ℕ) : ℝ))) ^ N := hsum
    _ ≤ K * (1 + ρ ^ ((1 : ℝ) / ((D - 1 : ℕ) : ℝ))) ^ N +
        K * ρ⁻¹ * (1 + ρ ^ ((1 : ℝ) / ((D - 1 : ℕ) : ℝ))) ^ N := by nlinarith
    _ = K * (1 + ρ⁻¹) * (1 + ρ ^ ((1 : ℝ) / ((D - 1 : ℕ) : ℝ))) ^ N := by ring

end OneOfDTransfer

section PointedZeroOrOneTransfer

/-- Binomial mode lower bound: for any `m : ℕ` and `D ≥ 2`, letting `r = (m * (D - 1) + (D - 1)) / D`,
we have `r ≤ m` and `(m + 1) * (m.choose r * (D - 1) ^ r) ≥ D ^ m`. -/
lemma binomial_mode_lower_bound {m D : ℕ} (hD : 2 ≤ D) :
    let r := (m * (D - 1) + (D - 1)) / D
    r ≤ m ∧ D ^ m ≤ (m + 1) * (Nat.choose m r * (D - 1) ^ r) := by
  intro r
  have hD1 : D - 1 + 1 = D := by omega
  have hr_le : r ≤ m := by
    dsimp only [r]
    have hlt : m * (D - 1) + (D - 1) < (m + 1) * D := by nlinarith
    exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul (by omega : 0 < D)).mpr hlt)
  refine ⟨hr_le, ?_⟩
  let term : ℕ → ℕ := fun j => Nat.choose m j * (D - 1) ^ j
  have hadj : ∀ j, j < m → (j + 1) * term (j + 1) = (m - j) * (D - 1) * term j := by
    intro j hj
    dsimp only [term]
    have hch := Nat.choose_succ_right_eq m j
    rw [pow_succ]
    calc (j + 1) * (Nat.choose m (j + 1) * ((D - 1) ^ j * (D - 1)))
        = (Nat.choose m (j + 1) * (j + 1)) * ((D - 1) ^ j * (D - 1)) := by ring
      _ = (Nat.choose m j * (m - j)) * ((D - 1) ^ j * (D - 1)) := by rw [hch]
      _ = (m - j) * (D - 1) * (Nat.choose m j * (D - 1) ^ j) := by ring
  have hinc : ∀ j, j < r → term j ≤ term (j + 1) := by
    intro j hj
    have hjm : j < m := lt_of_lt_of_le hj hr_le
    have hmul : (j + 1) * D ≤ m * (D - 1) + (D - 1) :=
      (Nat.le_div_iff_mul_le (by omega : 0 < D)).mp hj
    have hcoef : j + 1 ≤ (m - j) * (D - 1) := by
      have h1 : (m - j) * (D - 1) + j * (D - 1) = m * (D - 1) := by
        rw [← add_mul, Nat.sub_add_cancel hjm.le]
      nlinarith
    have hEq := hadj j hjm
    have hle : (j + 1) * term j ≤ (j + 1) * term (j + 1) := by
      rw [hEq]
      exact Nat.mul_le_mul_right (term j) hcoef
    exact Nat.le_of_mul_le_mul_left hle (Nat.succ_pos j)
  have hdec : ∀ j, r ≤ j → j < m → term (j + 1) ≤ term j := by
    intro j hjr hjm
    have hlt : m * (D - 1) + (D - 1) < (r + 1) * D := by
      have hdiv := Nat.lt_div_mul_add (a := m * (D - 1) + (D - 1)) (b := D) (by omega : 0 < D)
      have hrew : (r + 1) * D = (m * (D - 1) + (D - 1)) / D * D + D := by dsimp only [r]; ring
      omega
    have hlt2 : m * (D - 1) + (D - 1) < (j + 1) * D :=
      lt_of_lt_of_le hlt (Nat.mul_le_mul_right D (Nat.succ_le_succ hjr))
    have hcoef : (m - j) * (D - 1) ≤ j + 1 := by
      have h1 : (m - j) * (D - 1) + j * (D - 1) = m * (D - 1) := by
        rw [← add_mul, Nat.sub_add_cancel hjm.le]
      nlinarith
    have hEq := hadj j hjm
    have hle : (j + 1) * term (j + 1) ≤ (j + 1) * term j := by
      rw [hEq]
      exact Nat.mul_le_mul_right (term j) hcoef
    exact Nat.le_of_mul_le_mul_left hle (Nat.succ_pos j)
  have hmax : ∀ j ∈ Finset.range (m + 1), term j ≤ term r := by
    intro j hj
    have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    by_cases hle : j ≤ r
    · have hup : ∀ d, j + d ≤ r → term j ≤ term (j + d) := by
        intro d
        induction d with
        | zero => intro _; exact le_rfl
        | succ d ih =>
          intro hd
          exact (ih (by omega)).trans (hinc (j + d) (by omega))
      have := hup (r - j) (by omega)
      rwa [Nat.add_sub_of_le hle] at this
    · push Not at hle
      have hdn : ∀ d, r + d ≤ m → term (r + d) ≤ term r := by
        intro d
        induction d with
        | zero => intro _; exact le_rfl
        | succ d ih =>
          intro hd
          exact (hdec (r + d) (by omega) (by omega)).trans (ih (by omega))
      have := hdn (j - r) (by omega)
      rwa [Nat.add_sub_of_le hle.le] at this
  have hbin : D ^ m = ∑ j ∈ Finset.range (m + 1), term j := by
    conv_lhs => rw [← hD1, add_pow]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    dsimp only [term]
    simp only [Nat.cast_id, one_pow, one_mul, mul_comm]
  rw [hbin]
  calc ∑ j ∈ Finset.range (m + 1), term j
      ≤ ∑ _j ∈ Finset.range (m + 1), term r := Finset.sum_le_sum hmax
    _ = (m + 1) * term r := by simp

/-- **Theorem 2B (Pointed `0`-or-`1`-of-`(D - 1)` Random Block Transfer)**:
Suppose `D ≥ 3`, `K ≥ 0`, `0 < ρ < 1`, and every `k`-sunflower-free vector family
`V ⊆ [D]^m` satisfies `|V| ≤ K * (D * ρ) ^ m` (for all `m ≥ 0`).
Then every `k`-sunflower-free set family `ℱ ⊆ 2^{[N]}` satisfies
$$|\mathcal{F}| \le K (N + 1) \bigl(\rho^{-1} + \rho^{-1 - \frac{D}{(D - 1)^2}}\bigr)
  \bigl(1 + \rho^{\frac{D}{(D - 1)^2}}\bigr)^N.$$
Compared with Theorem 2A, the exponent of $\rho$ is boosted unconditionally by a factor of
$D / (D - 1)$. -/
theorem transfer_zero_or_one {k D N : ℕ} (hk : 2 ≤ k) (hD : 3 ≤ D)
    {K ρ : ℝ} (hK : 0 ≤ K) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hvec : ∀ (m : ℕ) (V : Finset (Fin m → Fin D)),
      IsVectorSunflowerFree k V → (V.card : ℝ) ≤ K * ((D : ℝ) * ρ) ^ m)
    (ℱ : Finset (Finset (Fin N))) (hℱ : IsSetSunflowerFree k ℱ) :
    (ℱ.card : ℝ) ≤
      K * ((N + 1 : ℕ) : ℝ) *
        (ρ ^ (-(1 : ℝ) - (D : ℝ) / ((D - 1 : ℕ) : ℝ)) +
          ρ ^ (-(1 : ℝ))) *
        (1 + ρ ^ ((D : ℝ) / ((D - 1 : ℕ) : ℝ) ^ 2)) ^ N := by
  -- Note: even sharper prefactor! Wait: check exponent of ρ at s ≤ crossover vs s > crossover!
  -- Let m(s) = min (D * (s - 1) / (D - 1)) (D * (N - s) / (D - 1)^2) (with m(0) = 0).
  -- At s = 0: |ℱ_0| ≤ 1 ≤ K*(N+1)... wait: what if K < 1? At m = 0, V_k(D, 0) ≤ K * 1, so |ℱ_0| ≤ K ALWAYS!
  have hDpos : (0 : ℝ) < (D : ℝ) := by positivity
  have hD1pos : (0 : ℝ) < ((D - 1 : ℕ) : ℝ) := by
    have : 0 < D - 1 := by omega
    exact_mod_cast this
  -- Layer bound for each s ∈ 0..N
  let mOf : ℕ → ℕ := fun s =>
    if s = 0 then 0 else min (D * (s - 1) / (D - 1)) (D * (N - s) / ((D - 1) * (D - 1)))
  have hlayer : ∀ s ∈ Finset.range (N + 1),
      ((ℱ.filter (fun F => F.card = s)).card : ℝ) ≤
      (Nat.choose N s : ℝ) * (K * ((mOf s + 1 : ℕ) : ℝ) * ρ ^ (mOf s)) := by
    intro s hs
    have hsN : s ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
    let m := mOf s
    let r := (m * (D - 1) + (D - 1)) / D
    have hmode := binomial_mode_lower_bound (m := m) (D := D) (by omega)
    have hr_le_m : r ≤ m := hmode.1
    have hmode_bd : D ^ m ≤ (m + 1) * (Nat.choose m r * (D - 1) ^ r) := hmode.2
    have hD1eq : D - 1 + 1 = D := by omega
    have hD1sq_pos : 0 < (D - 1) * (D - 1) := by
      have : 2 ≤ D - 1 := by omega
      nlinarith
    have hr_le_s : r ≤ s := by
      by_cases hs0 : s = 0
      · subst hs0
        have hm0 : m = 0 := by simp [m, mOf]
        dsimp only [r]; rw [hm0]; simp [Nat.div_eq_of_lt (by omega : D - 1 < D)]
      · have hm_le : m ≤ D * (s - 1) / (D - 1) := by
          dsimp only [m, mOf]; rw [if_neg hs0]; exact min_le_left _ _
        have h1 : m * (D - 1) ≤ D * (s - 1) :=
          (Nat.le_div_iff_mul_le (by omega : 0 < D - 1)).mp hm_le
        have hlt : m * (D - 1) + (D - 1) < (s + 1) * D := by
          have hs1 : s - 1 + 1 = s := by omega
          have h2 : D * (s - 1) + D = s * D := by
            calc D * (s - 1) + D = D * (s - 1 + 1) := by ring
              _ = D * s := by rw [hs1]
              _ = s * D := mul_comm D s
          have h3 : (s + 1) * D = s * D + D := by ring
          omega
        exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul (by omega : 0 < D)).mpr hlt)
    have hpack : m * (D - 1) + (s - r) ≤ N := by
      by_cases hs0 : s = 0
      · subst hs0
        have hm0 : m = 0 := by simp [m, mOf]
        rw [hm0, zero_mul, zero_add, Nat.zero_sub]; exact Nat.zero_le N
      · have hm_le : m ≤ D * (N - s) / ((D - 1) * (D - 1)) := by
          dsimp only [m, mOf]; rw [if_neg hs0]; exact min_le_right _ _
        have h1 : m * ((D - 1) * (D - 1)) ≤ D * (N - s) :=
          (Nat.le_div_iff_mul_le hD1sq_pos).mp hm_le
        have hr_ge : m * (D - 1) ≤ r * D := by
          have hdiv := Nat.lt_div_mul_add (a := m * (D - 1) + (D - 1)) (b := D) (by omega : 0 < D)
          change m * (D - 1) + (D - 1) < r * D + D at hdiv
          omega
        have hmulD : D * (m * (D - 1) + (s - r)) ≤ D * N := by
          have hsr : D * (s - r) + D * r = D * s := by
            rw [← mul_add, Nat.sub_add_cancel hr_le_s]
          have hNs : D * (N - s) + D * s = D * N := by
            rw [← mul_add, Nat.sub_add_cancel hsN]
          have hmD : D * (m * (D - 1)) = m * ((D - 1) * (D - 1)) + m * (D - 1) := by
            calc D * (m * (D - 1)) = ((D - 1) + 1) * (m * (D - 1)) := by rw [hD1eq]
              _ = m * ((D - 1) * (D - 1)) + m * (D - 1) := by ring
          have hr_ge' : m * (D - 1) ≤ D * r := by rw [mul_comm D r]; exact hr_ge
          have hcalc : D * (m * (D - 1) + (s - r)) + D * r ≤ D * N + D * r := by
            calc D * (m * (D - 1) + (s - r)) + D * r
                = D * (m * (D - 1)) + (D * (s - r) + D * r) := by ring
              _ = m * ((D - 1) * (D - 1)) + m * (D - 1) + D * s := by rw [hmD, hsr]
              _ ≤ D * (N - s) + D * r + D * s := by omega
              _ = D * N + D * r := by omega
          omega
        exact Nat.le_of_mul_le_mul_left hmulD (by omega : 0 < D)
    -- Canonical pointed 0-or-1 map ψ : (Fin m → Fin D) → Finset (Fin N):
    -- Block i (i : Fin m) has size (D - 1): elements {(D-1)*i + j | j < D - 1}.
    -- State 0 chooses ∅ in block i; state j + 1 chooses element (D-1)*i + j in block i!
    -- Common root R₀ has size s - r: elements {m*(D-1), ..., m*(D-1) + (s-r) - 1}.
    let R₀ : Finset (Fin N) :=
      Finset.univ.filter (fun x : Fin N => m * (D - 1) ≤ x.val ∧ x.val < m * (D - 1) + (s - r))
    let blkElem : ∀ (i : Fin m) (v : Fin D), 0 < v.val → Fin N := fun i v hv =>
      ⟨(D - 1) * i.val + (v.val - 1), by
        have hi : i.val + 1 ≤ m := i.isLt
        have hv' : v.val - 1 < D - 1 := by omega
        have : (D - 1) * i.val + (v.val - 1) < (D - 1) * (i.val + 1) := by nlinarith
        have : (D - 1) * (i.val + 1) ≤ (D - 1) * m := Nat.mul_le_mul_left (D - 1) hi
        nlinarith⟩
    let ψ : (Fin m → Fin D) → Finset (Fin N) := fun v =>
      R₀ ∪ (Finset.univ.filter (fun i : Fin m => 0 < (v i).val)).attach.image
        (fun p => blkElem p.1 (v p.1) (by have h := p.2; rw [Finset.mem_filter] at h; exact h.2))
    have hblk_div : ∀ (i : Fin m) (v : Fin D) (hv : 0 < v.val),
        (blkElem i v hv).val / (D - 1) = i.val ∧
        (blkElem i v hv).val % (D - 1) = v.val - 1 ∧
        (blkElem i v hv).val < m * (D - 1) := by
      intro i v hv
      have hD1 : 0 < D - 1 := by omega
      have hv' : v.val - 1 < D - 1 := by omega
      refine ⟨?_, ?_, ?_⟩
      · dsimp only [blkElem]
        rw [Nat.mul_add_div hD1, Nat.div_eq_of_lt hv', add_zero]
      · dsimp only [blkElem]
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hv']
      · dsimp only [blkElem]
        have hi : i.val + 1 ≤ m := i.isLt
        have : (D - 1) * i.val + (v.val - 1) < (D - 1) * (i.val + 1) := by nlinarith
        have : (D - 1) * (i.val + 1) ≤ (D - 1) * m := Nat.mul_le_mul_left (D - 1) hi
        nlinarith
    have hψ_inj : Function.Injective ψ := by
      intro v₁ v₂ hEq
      funext i
      by_cases h1 : 0 < (v₁ i).val
      · have hmem : blkElem i (v₁ i) h1 ∈ ψ v₁ :=
          Finset.mem_union_right _ (Finset.mem_image.mpr
            ⟨⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, h1⟩⟩, Finset.mem_attach _ _, rfl⟩)
        rw [hEq] at hmem
        rcases Finset.mem_union.mp hmem with hR | hI
        · have hge := (Finset.mem_filter.mp hR).2.1
          have hlt := (hblk_div i (v₁ i) h1).2.2
          omega
        · rcases Finset.mem_image.mp hI with ⟨⟨j, hj⟩, _, hjEq⟩
          have hjpos : 0 < (v₂ j).val := (Finset.mem_filter.mp hj).2
          have hdi := (hblk_div i (v₁ i) h1)
          have hdj := (hblk_div j (v₂ j) hjpos)
          have hvalEq : (blkElem j (v₂ j) hjpos).val = (blkElem i (v₁ i) h1).val := congrArg Fin.val hjEq
          have hji : j = i := Fin.ext (by rw [← hdj.1, hvalEq, hdi.1])
          subst hji
          have hmodEq : (v₂ j).val - 1 = (v₁ j).val - 1 := by rw [← hdj.2.1, hvalEq, hdi.2.1]
          exact Fin.ext (by omega)
      · by_cases h2 : 0 < (v₂ i).val
        · have hmem : blkElem i (v₂ i) h2 ∈ ψ v₂ :=
            Finset.mem_union_right _ (Finset.mem_image.mpr
              ⟨⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, h2⟩⟩, Finset.mem_attach _ _, rfl⟩)
          rw [← hEq] at hmem
          rcases Finset.mem_union.mp hmem with hR | hI
          · have hge := (Finset.mem_filter.mp hR).2.1
            have hlt := (hblk_div i (v₂ i) h2).2.2
            omega
          · rcases Finset.mem_image.mp hI with ⟨⟨j, hj⟩, _, hjEq⟩
            have hjpos : 0 < (v₁ j).val := (Finset.mem_filter.mp hj).2
            have hdi := (hblk_div i (v₂ i) h2)
            have hdj := (hblk_div j (v₁ j) hjpos)
            have hvalEq : (blkElem j (v₁ j) hjpos).val = (blkElem i (v₂ i) h2).val := congrArg Fin.val hjEq
            have hji : j = i := Fin.ext (by rw [← hdj.1, hvalEq, hdi.1])
            subst hji
            omega
        · exact Fin.ext (by omega)
    -- Subset of vectors having exact weight r (i.e. r nonzero coordinates)
    let W_r : Finset (Fin m → Fin D) :=
      Finset.univ.filter (fun v => (Finset.univ.filter (fun i : Fin m => 0 < (v i).val)).card = r)
    have hR₀_card : R₀.card = s - r := by
      have himg : R₀.image Fin.val = Finset.Ico (m * (D - 1)) (m * (D - 1) + (s - r)) := by
        ext x; simp only [R₀, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_Ico]
        constructor
        · rintro ⟨y, hy, rfl⟩; exact hy
        · intro hx; exact ⟨⟨x, by omega⟩, hx, rfl⟩
      rw [← Finset.card_image_of_injective _ Fin.val_injective, himg, Nat.card_Ico]; omega
    have hψ_card : ∀ v ∈ W_r, (ψ v).card = s := by
      intro v hv
      have hwt : (Finset.univ.filter (fun i : Fin m => 0 < (v i).val)).card = r :=
        (Finset.mem_filter.mp hv).2
      dsimp only [ψ]
      rw [Finset.card_union_of_disjoint, hR₀_card, Finset.card_image_of_injective,
        Finset.card_attach, hwt]
      · omega
      · intro ⟨i, hi⟩ ⟨j, hj⟩ hEq
        have hi' : 0 < (v i).val := by rw [Finset.mem_filter] at hi; exact hi.2
        have hj' : 0 < (v j).val := by rw [Finset.mem_filter] at hj; exact hj.2
        have hdi := hblk_div i (v i) hi'
        have hdj := hblk_div j (v j) hj'
        have hvalEq : (blkElem i (v i) hi').val = (blkElem j (v j) hj').val := congrArg Fin.val hEq
        exact Subtype.ext (Fin.ext (by rw [← hdi.1, hvalEq, hdj.1]))
      · rw [Finset.disjoint_left]
        intro x hxR hxI
        have hge := (Finset.mem_filter.mp hxR).2.1
        rcases Finset.mem_image.mp hxI with ⟨⟨i, hi⟩, _, rfl⟩
        have hi' : 0 < (v i).val := by rw [Finset.mem_filter] at hi; exact hi.2
        have hlt := (hblk_div i (v i) hi').2.2
        dsimp only at hge
        omega
    -- Cardinality of W_r = m.choose r * (D - 1)^r!
    have hWr_card : W_r.card = Nat.choose m r * (D - 1) ^ r := by
      -- Fiber over support S = {i : Fin m | 0 < (v i).val} ∈ powersetCard r univ
      let supp : (Fin m → Fin D) → Finset (Fin m) :=
        fun v => Finset.univ.filter (fun i : Fin m => 0 < (v i).val)
      have hpart := Finset.card_eq_sum_card_fiberwise (f := supp) (s := W_r)
        (t := (Finset.univ : Finset (Fin m)).powersetCard r)
        (fun v hv => Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp hv).2⟩)
      rw [hpart]
      have hfiber : ∀ S ∈ (Finset.univ : Finset (Fin m)).powersetCard r,
          (W_r.filter (fun v => supp v = S)).card = (D - 1) ^ r := by
        intro S hS
        have hScard : S.card = r := (Finset.mem_powersetCard.mp hS).2
        -- Bijection with (S → Fin (D - 1))
        have hbij : (W_r.filter (fun v => supp v = S)).card =
            Fintype.card (S → Fin (D - 1)) := by
          rw [← Finset.card_univ]
          refine Finset.card_bij (fun v hv i =>
              ⟨(v i.1).val - 1, by
                have hsupp : supp v = S := (Finset.mem_filter.mp hv).2
                have hi : i.1 ∈ supp v := hsupp.symm ▸ i.2
                have hpos : 0 < (v i.1).val := (Finset.mem_filter.mp hi).2
                omega⟩) ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro v₁ hv₁ v₂ hv₂ hEq
            have hs1 : supp v₁ = S := (Finset.mem_filter.mp hv₁).2
            have hs2 : supp v₂ = S := (Finset.mem_filter.mp hv₂).2
            funext i
            by_cases hiS : i ∈ S
            · have hp1 : 0 < (v₁ i).val := by
                have h : i ∈ supp v₁ := hs1.symm ▸ hiS
                dsimp only [supp] at h; rw [Finset.mem_filter] at h; exact h.2
              have hp2 : 0 < (v₂ i).val := by
                have h : i ∈ supp v₂ := hs2.symm ▸ hiS
                dsimp only [supp] at h; rw [Finset.mem_filter] at h; exact h.2
              have hval := congrArg Fin.val (congrFun hEq ⟨i, hiS⟩)
              dsimp at hval
              exact Fin.ext (by omega)
            · have hp1 : ¬ (0 < (v₁ i).val) := fun h =>
                hiS (hs1 ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
              have hp2 : ¬ (0 < (v₂ i).val) := fun h =>
                hiS (hs2 ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
              exact Fin.ext (by omega)
          · intro f _
            let v : Fin m → Fin D := fun i =>
              if hi : i ∈ S then ⟨(f ⟨i, hi⟩).val + 1, by omega⟩ else ⟨0, by omega⟩
            have hsupp_v : supp v = S := by
              ext i; simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and, v]
              by_cases hi : i ∈ S <;> simp [hi]
            refine ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ v,
              by change (supp v).card = r; rw [hsupp_v, hScard]⟩, hsupp_v⟩, ?_⟩
            funext ⟨i, hi⟩
            ext; simp [v, hi]
        rw [hbij, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, hScard]
      rw [Finset.sum_congr rfl hfiber, Finset.sum_const, Finset.card_powersetCard,
        Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    -- Sunflower preservation for ψ: any vector k-sunflower in [D]^m maps to a set k-sunflower!
    have hsf_pres : ∀ (σ : Equiv.Perm (Fin N)) (x : Fin k → Fin m → Fin D),
        IsVectorSunflower x → IsSetSunflower (fun a => (ψ (x a)).map σ.toEmbedding) := by
      intro σ x ⟨hinj, hcoord⟩
      refine ⟨?_, ?_⟩
      · intro a b hEq
        have hψEq : ψ (x a) = ψ (x b) := by
          ext z; have := Finset.ext_iff.mp hEq (σ z); simpa using this
        exact hinj (hψ_inj hψEq)
      · open Classical in
        -- Common core C = (R₀ ∪ {blkElem i (x 0 i) | coordinate i is monochromatic AND x 0 i > 0}).map σ
        let core0 : Finset (Fin N) := R₀ ∪
          (Finset.univ.filter (fun i : Fin m =>
            IsMonochromatic (fun a => x a i) ∧ 0 < (x ⟨0, by omega⟩ i).val)).attach.image
            (fun p => blkElem p.1 (x ⟨0, by omega⟩ p.1)
              (by have h := p.2; rw [Finset.mem_filter] at h; exact h.2.2))
        refine ⟨core0.map σ.toEmbedding, fun a b hab => ?_⟩
        rw [← Finset.map_inter]
        congr 1
        ext z
        simp only [Finset.mem_inter, ψ, core0, Finset.mem_union, Finset.mem_image, Finset.mem_attach,
          true_and, Subtype.exists, Finset.mem_filter, Finset.mem_univ]
        constructor
        · rintro ⟨hzR | ⟨i, hi, rfl⟩, hzR' | ⟨j, hj, hjEq⟩⟩
          · exact Or.inl hzR
          · exact Or.inl hzR
          · exact Or.inl hzR'
          · have hdi := hblk_div i (x a i) hi
            have hdj := hblk_div j (x b j) hj
            have hvalEq : (blkElem j (x b j) hj).val = (blkElem i (x a i) hi).val := congrArg Fin.val hjEq
            have hji : j = i := Fin.ext (by rw [← hdj.1, hvalEq, hdi.1])
            subst hji
            have hmodEq : (x b j).val - 1 = (x a j).val - 1 := by rw [← hdj.2.1, hvalEq, hdi.2.1]
            have hxEq : x a j = x b j := Fin.ext (by omega)
            rcases hcoord j with hmono | hrain
            · have h0a : x ⟨0, by omega⟩ j = x a j := hmono ⟨0, by omega⟩ a
              have hpos0 : 0 < (x ⟨0, by omega⟩ j).val := by rw [h0a]; exact hi
              refine Or.inr ⟨j, ⟨hmono, hpos0⟩, ?_⟩
              exact Fin.ext (by dsimp [blkElem]; rw [h0a])
            · exact (hab (hrain hxEq)).elim
        · rintro (hzR | ⟨i, ⟨hmono, hpos0⟩, rfl⟩)
          · exact ⟨Or.inl hzR, Or.inl hzR⟩
          · have ha0 : x a i = x ⟨0, by omega⟩ i := hmono a ⟨0, by omega⟩
            have hb0 : x b i = x ⟨0, by omega⟩ i := hmono b ⟨0, by omega⟩
            have hpos_a : 0 < (x a i).val := by rw [ha0]; exact hpos0
            have hpos_b : 0 < (x b i).val := by rw [hb0]; exact hpos0
            refine ⟨Or.inr ⟨i, hpos_a, Fin.ext (by dsimp [blkElem]; rw [ha0])⟩,
              Or.inr ⟨i, hpos_b, Fin.ext (by dsimp [blkElem]; rw [hb0])⟩⟩
    -- Apply double_count_perm_family to ℱs and 𝒢₀ = W_r.image ψ!
    let ℱs := ℱ.filter (fun F => F.card = s)
    let 𝒢₀ : Finset (Finset (Fin N)) := W_r.image ψ
    have h𝒢₀_card : 𝒢₀.card = Nat.choose m r * (D - 1) ^ r := by
      rw [Finset.card_image_of_injective _ hψ_inj, hWr_card]
    have hper_σ : ∀ σ : Equiv.Perm (Fin N),
        ((ℱs ∩ 𝒢₀.image (fun G => G.map σ.toEmbedding)).card : ℝ) ≤ K * ((D : ℝ) * ρ) ^ m := by
      intro σ
      let V : Finset (Fin m → Fin D) :=
        W_r.filter (fun v => (ψ v).map σ.toEmbedding ∈ ℱs)
      have hV_free : IsVectorSunflowerFree k V := by
        intro x hx hsf
        have hmem : ∀ a : Fin k, (ψ (x a)).map σ.toEmbedding ∈ ℱ := fun a =>
          (Finset.mem_filter.mp (Finset.mem_filter.mp (hx a)).2).1
        exact hℱ _ hmem (hsf_pres σ x hsf)
      have hcard_eq : V.card = (ℱs ∩ 𝒢₀.image (fun G => G.map σ.toEmbedding)).card := by
        refine Finset.card_bij (fun v _ => (ψ v).map σ.toEmbedding) ?_ ?_ ?_
        · intro v hv
          rcases Finset.mem_filter.mp hv with ⟨hvW, hvF⟩
          exact Finset.mem_inter.mpr ⟨hvF, Finset.mem_image.mpr ⟨ψ v, Finset.mem_image_of_mem ψ hvW, rfl⟩⟩
        · intro v₁ _ v₂ _ hEq
          have hψEq : ψ v₁ = ψ v₂ := by
            ext z; have := Finset.ext_iff.mp hEq (σ z); simpa using this
          exact hψ_inj hψEq
        · intro F hF
          rcases Finset.mem_inter.mp hF with ⟨hF1, hF2⟩
          rcases Finset.mem_image.mp hF2 with ⟨G, hG, rfl⟩
          rcases Finset.mem_image.mp hG with ⟨v, hvW, rfl⟩
          exact ⟨v, Finset.mem_filter.mpr ⟨hvW, hF1⟩, rfl⟩
      rw [← hcard_eq]
      exact hvec m V hV_free
    have hdc := double_count_perm_family ℱs 𝒢₀
      (fun F hF => (Finset.mem_filter.mp hF).2)
      (fun G hG => by rcases Finset.mem_image.mp hG with ⟨v, hvW, rfl⟩; exact hψ_card v hvW)
      hper_σ
    rw [h𝒢₀_card] at hdc
    -- Multiply by (m + 1) and use D^m ≤ (m + 1) * (m.choose r * (D - 1)^r)
    have hDm_pos : (0 : ℝ) < (D : ℝ) ^ m := pow_pos hDpos m
    have hmodeR : (D : ℝ) ^ m ≤ ((m + 1 : ℕ) : ℝ) * ((Nat.choose m r * (D - 1) ^ r : ℕ) : ℝ) := by
      exact_mod_cast hmode_bd
    have hmul : (ℱs.card : ℝ) * (D : ℝ) ^ m ≤
        ((Nat.choose N s : ℝ) * (K * ((m + 1 : ℕ) : ℝ) * ρ ^ m)) * (D : ℝ) ^ m := by
      calc (ℱs.card : ℝ) * (D : ℝ) ^ m
          ≤ (ℱs.card : ℝ) * (((m + 1 : ℕ) : ℝ) * ((Nat.choose m r * (D - 1) ^ r : ℕ) : ℝ)) := by
            gcongr
        _ = ((m + 1 : ℕ) : ℝ) * ((ℱs.card : ℝ) * ((Nat.choose m r * (D - 1) ^ r : ℕ) : ℝ)) := by ring
        _ ≤ ((m + 1 : ℕ) : ℝ) * ((Nat.choose N s : ℝ) * (K * ((D : ℝ) * ρ) ^ m)) := by gcongr
        _ = ((Nat.choose N s : ℝ) * (K * ((m + 1 : ℕ) : ℝ) * ρ ^ m)) * (D : ℝ) ^ m := by
            rw [mul_pow]; ring
    exact le_of_mul_le_mul_right hmul hDm_pos
  -- Bound mOf s + 1 ≤ N + 1
  have hD1sq_pos_nat : 0 < (D - 1) * (D - 1) := by
    have : 2 ≤ D - 1 := by omega
    nlinarith
  have hm_le_N : ∀ s ∈ Finset.range (N + 1), mOf s ≤ N := by
    intro s hs
    have hsN : s ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
    dsimp only [mOf]
    split_ifs with hs0
    · omega
    · refine (min_le_right _ _).trans ?_
      have hD1_ge2 : 2 ≤ D - 1 := by omega
      have hDle : D ≤ (D - 1) * (D - 1) := by
        have hD1eq : D - 1 + 1 = D := by omega
        nlinarith
      have h1 : D * (N - s) ≤ ((D - 1) * (D - 1)) * N := by
        calc D * (N - s) ≤ ((D - 1) * (D - 1)) * (N - s) := Nat.mul_le_mul_right _ hDle
          _ ≤ ((D - 1) * (D - 1)) * N := Nat.mul_le_mul_left _ (Nat.sub_le N s)
      exact Nat.div_le_of_le_mul h1
  -- Bound ρ ^ (mOf s) ≤ ρ ^ (-1 - D/(D-1)) * (ρ^(D/(D-1)))^s + ρ⁻¹ * (ρ^(D/(D-1)^2))^(N - s)
  have hexp_le : ∀ s ∈ Finset.range (N + 1),
      ρ ^ (mOf s) ≤
        ρ ^ (-(1 : ℝ) - (D : ℝ) / ((D - 1 : ℕ) : ℝ)) *
          (ρ ^ ((D : ℝ) / ((D - 1 : ℕ) : ℝ))) ^ s +
        ρ ^ (-(1 : ℝ)) *
          (ρ ^ ((D : ℝ) / ((D - 1 : ℕ) : ℝ) ^ 2)) ^ (N - s) := by
    intro s hs
    have hsN : s ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
    have hnn1 : 0 ≤ ρ ^ (-(1 : ℝ) - (D : ℝ) / ((D - 1 : ℕ) : ℝ)) *
        (ρ ^ ((D : ℝ) / ((D - 1 : ℕ) : ℝ))) ^ s := by positivity
    have hnn2 : 0 ≤ ρ ^ (-(1 : ℝ)) * (ρ ^ ((D : ℝ) / ((D - 1 : ℕ) : ℝ) ^ 2)) ^ (N - s) := by positivity
    by_cases hs0 : s = 0
    · subst hs0
      have hm0 : mOf 0 = 0 := by simp [mOf]
      rw [hm0, pow_zero, pow_zero, mul_one]
      have h1_le : (1 : ℝ) ≤ ρ ^ (-(1 : ℝ) - (D : ℝ) / ((D - 1 : ℕ) : ℝ)) := by
        conv_lhs => rw [← Real.rpow_zero ρ]
        refine Real.rpow_le_rpow_of_exponent_ge hρ0 hρ1.le ?_
        have : (0 : ℝ) ≤ (D : ℝ) / ((D - 1 : ℕ) : ℝ) := by positivity
        linarith
      linarith
    · dsimp only [mOf]; rw [if_neg hs0]
      by_cases hmin : D * (s - 1) / (D - 1) ≤ D * (N - s) / ((D - 1) * (D - 1))
      · rw [min_eq_left hmin]
        have hdiv_ge : (D : ℝ) / ((D - 1 : ℕ) : ℝ) * (s : ℝ) - 1 - (D : ℝ) / ((D - 1 : ℕ) : ℝ) ≤
            ((D * (s - 1) / (D - 1) : ℕ) : ℝ) := by
          have hlt : D * (s - 1) < (D * (s - 1) / (D - 1) + 1) * (D - 1) := by
            have := Nat.lt_div_mul_add (a := D * (s - 1)) (b := D - 1) (by omega)
            nlinarith
          have hltR : (D : ℝ) * ((s - 1 : ℕ) : ℝ) <
              (((D * (s - 1) / (D - 1) : ℕ) : ℝ) + 1) * ((D - 1 : ℕ) : ℝ) := by exact_mod_cast hlt
          have hs1R : ((s - 1 : ℕ) : ℝ) = (s : ℝ) - 1 := by
            simpa using Nat.cast_sub (R := ℝ) (show 1 ≤ s by omega)
          rw [hs1R] at hltR
          have hdiv := (div_lt_iff₀ hD1pos).mpr hltR
          have hrew : (D : ℝ) * ((s : ℝ) - 1) / ((D - 1 : ℕ) : ℝ) =
              (D : ℝ) / ((D - 1 : ℕ) : ℝ) * (s : ℝ) - (D : ℝ) / ((D - 1 : ℕ) : ℝ) := by ring
          linarith
        have hpow_le : ρ ^ (D * (s - 1) / (D - 1)) ≤
            ρ ^ (-(1 : ℝ) - (D : ℝ) / ((D - 1 : ℕ) : ℝ)) *
              (ρ ^ ((D : ℝ) / ((D - 1 : ℕ) : ℝ))) ^ s := by
          rw [← Real.rpow_natCast ρ]
          have hrhs : ρ ^ (-(1 : ℝ) - (D : ℝ) / ((D - 1 : ℕ) : ℝ)) *
              (ρ ^ ((D : ℝ) / ((D - 1 : ℕ) : ℝ))) ^ s =
              ρ ^ ((D : ℝ) / ((D - 1 : ℕ) : ℝ) * (s : ℝ) - 1 - (D : ℝ) / ((D - 1 : ℕ) : ℝ)) := by
            rw [← Real.rpow_natCast (ρ ^ ((D : ℝ) / ((D - 1 : ℕ) : ℝ))),
              ← Real.rpow_mul hρ0.le, ← Real.rpow_add hρ0]
            congr 1; ring
          rw [hrhs]
          exact Real.rpow_le_rpow_of_exponent_ge hρ0 hρ1.le hdiv_ge
        linarith
      · rw [min_eq_right (le_of_not_ge hmin)]
        have hD1sq_pos : (0 : ℝ) < ((D - 1 : ℕ) : ℝ) ^ 2 := sq_pos_of_pos hD1pos
        have hdiv_ge : (D : ℝ) / ((D - 1 : ℕ) : ℝ) ^ 2 * ((N - s : ℕ) : ℝ) - 1 ≤
            ((D * (N - s) / ((D - 1) * (D - 1)) : ℕ) : ℝ) := by
          have hlt : D * (N - s) <
              (D * (N - s) / ((D - 1) * (D - 1)) + 1) * ((D - 1) * (D - 1)) := by
            have := Nat.lt_div_mul_add (a := D * (N - s)) (b := (D - 1) * (D - 1)) hD1sq_pos_nat
            linarith
          have hltR : (D : ℝ) * ((N - s : ℕ) : ℝ) <
              (((D * (N - s) / ((D - 1) * (D - 1)) : ℕ) : ℝ) + 1) * ((D - 1 : ℕ) : ℝ) ^ 2 := by
            have hsq : (((D - 1) * (D - 1) : ℕ) : ℝ) = ((D - 1 : ℕ) : ℝ) ^ 2 := by push_cast; ring
            rw [← hsq]; exact_mod_cast hlt
          have hdiv := (div_lt_iff₀ hD1sq_pos).mpr hltR
          have hrew : (D : ℝ) * ((N - s : ℕ) : ℝ) / ((D - 1 : ℕ) : ℝ) ^ 2 =
              (D : ℝ) / ((D - 1 : ℕ) : ℝ) ^ 2 * ((N - s : ℕ) : ℝ) := by ring
          linarith
        have hpow_le : ρ ^ (D * (N - s) / ((D - 1) * (D - 1))) ≤
            ρ ^ (-(1 : ℝ)) * (ρ ^ ((D : ℝ) / ((D - 1 : ℕ) : ℝ) ^ 2)) ^ (N - s) := by
          rw [← Real.rpow_natCast ρ]
          have hrhs : ρ ^ (-(1 : ℝ)) * (ρ ^ ((D : ℝ) / ((D - 1 : ℕ) : ℝ) ^ 2)) ^ (N - s) =
              ρ ^ ((D : ℝ) / ((D - 1 : ℕ) : ℝ) ^ 2 * ((N - s : ℕ) : ℝ) - 1) := by
            rw [← Real.rpow_natCast (ρ ^ ((D : ℝ) / ((D - 1 : ℕ) : ℝ) ^ 2)),
              ← Real.rpow_mul hρ0.le, ← Real.rpow_add hρ0]
            congr 1; ring
          rw [hrhs]
          exact Real.rpow_le_rpow_of_exponent_ge hρ0 hρ1.le hdiv_ge
        linarith
  -- Sum over s = 0..N using the binomial theorem!
  have hℱ_part : ℱ.card = ∑ s ∈ Finset.range (N + 1), (ℱ.filter (fun F => F.card = s)).card := by
    exact Finset.card_eq_sum_card_fiberwise (f := Finset.card) (s := ℱ)
      (t := Finset.range (N + 1)) (fun F _ => Finset.mem_range.mpr (Nat.lt_succ_of_le
        ((Finset.card_le_univ F).trans (by simp))))
  let c1 : ℝ := ρ ^ (-(1 : ℝ) - (D : ℝ) / ((D - 1 : ℕ) : ℝ))
  let c2 : ℝ := ρ ^ (-(1 : ℝ))
  let r1 : ℝ := ρ ^ ((D : ℝ) / ((D - 1 : ℕ) : ℝ))
  let r2 : ℝ := ρ ^ ((D : ℝ) / ((D - 1 : ℕ) : ℝ) ^ 2)
  have hsum : (ℱ.card : ℝ) ≤
      K * ((N + 1 : ℕ) : ℝ) * (c1 * (1 + r1) ^ N + c2 * (1 + r2) ^ N) := by
    rw [hℱ_part, Nat.cast_sum]
    calc ∑ s ∈ Finset.range (N + 1), ((ℱ.filter (fun F => F.card = s)).card : ℝ)
        ≤ ∑ s ∈ Finset.range (N + 1),
            (Nat.choose N s : ℝ) * (K * ((N + 1 : ℕ) : ℝ) * (c1 * r1 ^ s + c2 * r2 ^ (N - s))) := by
          refine Finset.sum_le_sum (fun s hs => (hlayer s hs).trans ?_)
          have hm1 : ((mOf s + 1 : ℕ) : ℝ) ≤ ((N + 1 : ℕ) : ℝ) :=
            Nat.cast_le.mpr (Nat.succ_le_succ (hm_le_N s hs))
          have hch : (0 : ℝ) ≤ (Nat.choose N s : ℝ) := Nat.cast_nonneg _
          have hρm_nn : (0 : ℝ) ≤ ρ ^ (mOf s) := pow_nonneg hρ0.le _
          have h1 : K * ((mOf s + 1 : ℕ) : ℝ) * ρ ^ (mOf s) ≤
              K * ((N + 1 : ℕ) : ℝ) * ρ ^ (mOf s) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm1 hK) hρm_nn
          have h2 : K * ((N + 1 : ℕ) : ℝ) * ρ ^ (mOf s) ≤
              K * ((N + 1 : ℕ) : ℝ) * (c1 * r1 ^ s + c2 * r2 ^ (N - s)) :=
            mul_le_mul_of_nonneg_left (hexp_le s hs) (by positivity)
          exact mul_le_mul_of_nonneg_left (h1.trans h2) hch
      _ = K * ((N + 1 : ℕ) : ℝ) *
            (c1 * (∑ s ∈ Finset.range (N + 1), r1 ^ s * (1 : ℝ) ^ (N - s) * (Nat.choose N s : ℝ)) +
             c2 * (∑ s ∈ Finset.range (N + 1), (1 : ℝ) ^ s * r2 ^ (N - s) * (Nat.choose N s : ℝ))) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
          refine Finset.sum_congr rfl (fun s _ => by ring)
      _ = K * ((N + 1 : ℕ) : ℝ) * (c1 * (r1 + 1) ^ N + c2 * (1 + r2) ^ N) := by
          rw [← add_pow r1 1 N, ← add_pow 1 r2 N]
      _ = K * ((N + 1 : ℕ) : ℝ) * (c1 * (1 + r1) ^ N + c2 * (1 + r2) ^ N) := by ring
  -- Since D ≥ 3, D/(D-1)^2 ≤ D/(D-1) and ρ < 1 ⇒ r1 ≤ r2 ⇒ (1 + r1)^N ≤ (1 + r2)^N
  have hr1_le_r2 : r1 ≤ r2 := by
    refine Real.rpow_le_rpow_of_exponent_ge hρ0 hρ1.le ?_
    have hD1_ge1 : (1 : ℝ) ≤ ((D - 1 : ℕ) : ℝ) := by
      have : 1 ≤ D - 1 := by omega
      exact_mod_cast this
    rw [div_le_div_iff₀ (sq_pos_of_pos hD1pos) hD1pos]
    have hsq : ((D - 1 : ℕ) : ℝ) ≤ ((D - 1 : ℕ) : ℝ) ^ 2 := by nlinarith
    exact mul_le_mul_of_nonneg_left hsq hDpos.le
  have hpow_le : (1 + r1) ^ N ≤ (1 + r2) ^ N :=
    pow_le_pow_left₀ (by dsimp only [r1]; positivity) (by linarith) N
  calc (ℱ.card : ℝ)
      ≤ K * ((N + 1 : ℕ) : ℝ) * (c1 * (1 + r1) ^ N + c2 * (1 + r2) ^ N) := hsum
    _ ≤ K * ((N + 1 : ℕ) : ℝ) * (c1 * (1 + r2) ^ N + c2 * (1 + r2) ^ N) := by
        have hKN : 0 ≤ K * ((N + 1 : ℕ) : ℝ) := by positivity
        have hc1 : 0 ≤ c1 := by dsimp only [c1]; positivity
        exact mul_le_mul_of_nonneg_left (by gcongr) hKN
    _ = K * ((N + 1 : ℕ) : ℝ) * (c1 + c2) * (1 + r2) ^ N := by ring

end PointedZeroOrOneTransfer

end Sunflower
