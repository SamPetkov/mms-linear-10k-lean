module

public import MMS10k.QuarticMomentsAndWeakMMS

@[expose] public section

/-!
# Module 4: Johnson Down-Up Contraction (Lemma 6), Cantelli/Walk Bounds (Lemma 7), and 3-Layer Abel Summation

Formalizes:
- Finite-sum Cauchy–Schwarz (`finset_sum_mul_sq_le`, `finset_sq_sum_le_card_mul_sum_sq`).
- Lemma 6: 7-line elementary Johnson Down-Up contraction
  `‖D_{k → s} f‖_s^2 ≤ (s (m - k)) / (k (m - s)) · ‖f‖_k^2` via exact finite-sum Up-Down
  cancellation, and centered Expander Mixing on Johnson spaces.
- Lemma 7: Cantelli degree bound (`cantelli_deg_bound`), exact monotonicity `v_YU(n, k) > v_YU(n + 1, k)`
  for `k ≥ 2, n ≥ 10k`, uniform `k ≥ 80` variance bound
  `v_YU(n, k) ≤ 5531 / 25000`, and Down-Up threshold tail bound (`downUp_tail_bound`) via Law of
  Total Variance + Cantelli + Expander Mixing.
- 3-Layer Abel summation closure (`abel_three_layer_closure`).
-/

open scoped BigOperators

namespace MMS10k

/-! ## Section 1: Finite-Sum Cauchy–Schwarz & Binomial Helpers -/

/-- Finite-sum Cauchy–Schwarz inequality. -/
lemma finset_sum_mul_sq_le {β : Type*} (s : Finset β) (f g : β → ℝ) :
    (∑ i ∈ s, f i * g i) ^ 2 ≤ (∑ i ∈ s, (f i) ^ 2) * (∑ i ∈ s, (g i) ^ 2) := by
  by_cases hg : ∑ i ∈ s, (g i) ^ 2 = 0
  · have hzero : ∀ i ∈ s, g i = 0 := fun i hi => by
      have hle : (g i) ^ 2 ≤ ∑ j ∈ s, (g j) ^ 2 :=
        Finset.single_le_sum (fun j _ => sq_nonneg (g j)) hi
      exact sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _))
    have hfg : ∑ i ∈ s, f i * g i = 0 :=
      Finset.sum_eq_zero (fun i hi => by simp [hzero i hi])
    rw [hg, hfg]; simp
  · have hg_pos : 0 < ∑ i ∈ s, (g i) ^ 2 :=
      lt_of_le_of_ne (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (Ne.symm hg)
    let A : ℝ := ∑ i ∈ s, (f i) ^ 2
    let B : ℝ := ∑ i ∈ s, (g i) ^ 2
    let C : ℝ := ∑ i ∈ s, f i * g i
    let t : ℝ := C / B
    have hnn : 0 ≤ ∑ i ∈ s, (f i - t * g i) ^ 2 :=
      Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    have hexp : ∑ i ∈ s, (f i - t * g i) ^ 2 = A - 2 * t * C + t ^ 2 * B := by
      have hpt : ∀ i ∈ s, (f i - t * g i) ^ 2 = (f i) ^ 2 - (2 * t) * (f i * g i) + t ^ 2 * (g i) ^ 2 :=
        fun _ _ => by ring
      rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum]
    have hBne : B ≠ 0 := ne_of_gt hg_pos
    have hsimp : A - 2 * t * C + t ^ 2 * B = (A * B - C ^ 2) / B := by
      simp only [t]; field_simp [hBne]; ring
    rw [hexp, hsimp] at hnn
    have hnum : 0 ≤ A * B - C ^ 2 := by
      have := mul_nonneg hnn (le_of_lt hg_pos)
      rwa [div_mul_cancel₀ _ hBne] at this
    linarith

/-- Corollary: `(∑_{i ∈ s} f_i)^2 ≤ |s| · ∑_{i ∈ s} f_i^2`. -/
lemma finset_sq_sum_le_card_mul_sum_sq {β : Type*} (s : Finset β) (f : β → ℝ) :
    (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, (f i) ^ 2 := by
  have h := finset_sum_mul_sq_le s f (fun _ => (1 : ℝ))
  simp only [mul_one, one_pow, Finset.sum_const, nsmul_eq_mul] at h
  linarith

private lemma sum_div_const {ι : Type*} (s : Finset ι) (f : ι → ℝ) (c : ℝ) :
    (∑ i ∈ s, f i) / c = ∑ i ∈ s, f i / c := by
  simp only [div_eq_mul_inv, Finset.sum_mul]

/-- Binomial product identity `C(m, k) * C(k, s) = C(m, s) * C(m - s, k - s)` for `s ≤ k ≤ m`,
proved directly by double-counting chains `S ⊆ U ⊆ V`. -/
lemma choose_mul_choose_eq {α : Type*} [DecidableEq α]
    (V : Finset α) {k s : ℕ} (hsk : s ≤ k) (_hkm : k ≤ V.card) :
    (Nat.choose V.card k : ℝ) * (Nat.choose k s : ℝ) =
      (Nat.choose V.card s : ℝ) * (Nat.choose (V.card - s) (k - s) : ℝ) := by
  have hnat : Nat.choose V.card k * Nat.choose k s =
      Nat.choose V.card s * Nat.choose (V.card - s) (k - s) := by
    let P := ((V.powersetCard s) ×ˢ (V.powersetCard k)).filter (fun p => p.1 ⊆ p.2)
    have hL : P.card = Nat.choose V.card s * Nat.choose (V.card - s) (k - s) := by
      rw [Finset.card_filter, Finset.sum_product]
      have hinner : ∀ S ∈ V.powersetCard s,
          (∑ U ∈ V.powersetCard k, if S ⊆ U then 1 else 0) = Nat.choose (V.card - s) (k - s) := by
        intro S hS
        have hS' := Finset.mem_powersetCard.mp hS
        rw [← Finset.card_filter, card_powersetCard_filter_subset hS'.1 k, hS'.2]
        simp [hsk]
      rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul, Finset.card_powersetCard]
    have hR : P.card = Nat.choose V.card k * Nat.choose k s := by
      rw [Finset.card_filter, Finset.sum_product_right]
      have hinner : ∀ U ∈ V.powersetCard k,
          (∑ S ∈ V.powersetCard s, if S ⊆ U then 1 else 0) = Nat.choose k s := by
        intro U hU
        have hU' := Finset.mem_powersetCard.mp hU
        rw [← Finset.card_filter]
        have hflt : (V.powersetCard s).filter (fun S => S ⊆ U) = U.powersetCard s := by
          ext S
          simp only [Finset.mem_filter, Finset.mem_powersetCard]
          exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨h.1.trans hU'.1, h.2⟩, h.1⟩⟩
        rw [hflt, Finset.card_powersetCard, hU'.2]
      rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul, Finset.card_powersetCard]
    omega
  exact_mod_cast hnat

/-! ## Section 2: Lemma 6 (Johnson Down-Up Contraction & Expander Mixing) -/

/-- Uniform inner product on `V.powersetCard r`. -/
noncomputable def innerJ {α : Type*} [DecidableEq α]
    (V : Finset α) (r : ℕ) (f g : Finset α → ℝ) : ℝ :=
  (∑ R ∈ V.powersetCard r, f R * g R) / (Nat.choose V.card r : ℝ)

/-- Uniform `L^2` squared norm on `V.powersetCard r`. -/
noncomputable def normSqJ {α : Type*} [DecidableEq α]
    (V : Finset α) (r : ℕ) (f : Finset α → ℝ) : ℝ :=
  innerJ V r f f

/-- Johnson down-averaging operator `D_{k → s}` on `V`. -/
noncomputable def downOp {α : Type*} [DecidableEq α]
    (V : Finset α) (k s : ℕ) (f : Finset α → ℝ) (S : Finset α) : ℝ :=
  (∑ U ∈ (V.powersetCard k).filter (fun U => S ⊆ U), f U) /
    (Nat.choose (V.card - s) (k - s) : ℝ)

/-- Johnson up-averaging operator `U_{s → k}`. -/
noncomputable def upOp {α : Type*} [DecidableEq α]
    (s k : ℕ) (h : Finset α → ℝ) (U : Finset α) : ℝ :=
  (∑ S ∈ U.powersetCard s, h S) / (Nat.choose k s : ℝ)

lemma normSqJ_nonneg {α : Type*} [DecidableEq α] (V : Finset α) (r : ℕ) (f : Finset α → ℝ) :
    0 ≤ normSqJ V r f := by
  unfold normSqJ innerJ
  exact div_nonneg (Finset.sum_nonneg (fun _ _ => mul_self_nonneg _)) (Nat.cast_nonneg _)

/-- **Lemma 6(1a) (Adjointness):** `⟨D_{k → s} f, h⟩_s = ⟨f, U_{s → k} h⟩_k`. -/
lemma downOp_upOp_adjoint {α : Type*} [DecidableEq α]
    (V : Finset α) {k s : ℕ} (hsk : s ≤ k) (hkm : k ≤ V.card)
    (f h : Finset α → ℝ) :
    innerJ V s (downOp V k s f) h = innerJ V k f (upOp s k h) := by
  unfold innerJ downOp upOp
  have h1 : (0 : ℝ) < (Nat.choose V.card k : ℝ) := by exact_mod_cast Nat.choose_pos hkm
  have h2 : (0 : ℝ) < (Nat.choose k s : ℝ) := by exact_mod_cast Nat.choose_pos hsk
  have h3 : (0 : ℝ) < (Nat.choose V.card s : ℝ) := by exact_mod_cast Nat.choose_pos (le_trans hsk hkm)
  have h4 : (0 : ℝ) < (Nat.choose (V.card - s) (k - s) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : k - s ≤ V.card - s)
  have hbin := choose_mul_choose_eq V hsk hkm
  have hL : (∑ S ∈ V.powersetCard s,
      ((∑ U ∈ (V.powersetCard k).filter (fun U => S ⊆ U), f U) /
        (Nat.choose (V.card - s) (k - s) : ℝ)) * h S) / (Nat.choose V.card s : ℝ) =
      (∑ S ∈ V.powersetCard s, ∑ U ∈ V.powersetCard k, if S ⊆ U then f U * h S else 0) /
        ((Nat.choose V.card s : ℝ) * (Nat.choose (V.card - s) (k - s) : ℝ)) := by
    have hpt : ∀ S ∈ V.powersetCard s,
        ((∑ U ∈ (V.powersetCard k).filter (fun U => S ⊆ U), f U) /
          (Nat.choose (V.card - s) (k - s) : ℝ)) * h S =
        (∑ U ∈ V.powersetCard k, if S ⊆ U then f U * h S else 0) /
          (Nat.choose (V.card - s) (k - s) : ℝ) := by
      intro S _
      rw [div_mul_eq_mul_div, Finset.sum_mul, Finset.sum_filter]
    rw [Finset.sum_congr rfl hpt, ← sum_div_const, div_div, mul_comm]
  have hR : (∑ U ∈ V.powersetCard k,
      f U * ((∑ S ∈ U.powersetCard s, h S) / (Nat.choose k s : ℝ))) /
      (Nat.choose V.card k : ℝ) =
      (∑ U ∈ V.powersetCard k, ∑ S ∈ V.powersetCard s, if S ⊆ U then f U * h S else 0) /
        ((Nat.choose V.card k : ℝ) * (Nat.choose k s : ℝ)) := by
    have hpt : ∀ U ∈ V.powersetCard k,
        f U * ((∑ S ∈ U.powersetCard s, h S) / (Nat.choose k s : ℝ)) =
        (∑ S ∈ V.powersetCard s, if S ⊆ U then f U * h S else 0) / (Nat.choose k s : ℝ) := by
      intro U hU
      have hUV : U ⊆ V := (Finset.mem_powersetCard.mp hU).1
      rw [mul_div_assoc', Finset.mul_sum]
      congr 1
      rw [← Finset.sum_filter]
      have hflt : (V.powersetCard s).filter (fun S => S ⊆ U) = U.powersetCard s := by
        ext S
        simp only [Finset.mem_filter, Finset.mem_powersetCard]
        exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨h.1.trans hUV, h.2⟩, h.1⟩⟩
      rw [hflt]
    rw [Finset.sum_congr rfl hpt, ← sum_div_const, div_div, mul_comm]
  rw [hL, hR, Finset.sum_comm, hbin]

/-- **Lemma 6(1b):** `D_{k → s}` preserves constants on `V.powersetCard s`. -/
lemma downOp_const {α : Type*} [DecidableEq α]
    (V : Finset α) {k s : ℕ} (hsk : s ≤ k) (hkm : k ≤ V.card)
    (c : ℝ) {S : Finset α} (hS : S ∈ V.powersetCard s) :
    downOp V k s (fun _ => c) S = c := by
  have hS' := Finset.mem_powersetCard.mp hS
  unfold downOp
  rw [Finset.sum_const, nsmul_eq_mul, card_powersetCard_filter_subset hS'.1 k, hS'.2]
  simp only [hsk, ↓reduceIte]
  have hpos : (0 : ℝ) < (Nat.choose (V.card - s) (k - s) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : k - s ≤ V.card - s)
  field_simp [ne_of_gt hpos]

/-- **Lemma 6(1c):** `D_{k → s}` preserves the mean-zero condition. -/
lemma downOp_mean_zero {α : Type*} [DecidableEq α]
    (V : Finset α) {k s : ℕ} (hsk : s ≤ k) (hkm : k ≤ V.card)
    (f : Finset α → ℝ) (hf : ∑ U ∈ V.powersetCard k, f U = 0) :
    ∑ S ∈ V.powersetCard s, downOp V k s f S = 0 := by
  have hadj := downOp_upOp_adjoint V hsk hkm f (fun _ => (1 : ℝ))
  unfold innerJ upOp at hadj
  have hup1 : ∀ U ∈ V.powersetCard k,
      (∑ _S ∈ U.powersetCard s, (1 : ℝ)) / (Nat.choose k s : ℝ) = 1 := by
    intro U hU
    have hUc : U.card = k := (Finset.mem_powersetCard.mp hU).2
    rw [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_powersetCard, hUc]
    have hpos : (0 : ℝ) < (Nat.choose k s : ℝ) := by exact_mod_cast Nat.choose_pos hsk
    exact div_self (ne_of_gt hpos)
  have hR : ∑ U ∈ V.powersetCard k, f U * ((∑ _S ∈ U.powersetCard s, (1 : ℝ)) / (Nat.choose k s : ℝ)) = 0 := by
    rw [Finset.sum_congr rfl (fun U hU => by rw [hup1 U hU, mul_one])]
    exact hf
  rw [hR, zero_div] at hadj
  simp only [mul_one] at hadj
  have hCs : (0 : ℝ) < (Nat.choose V.card s : ℝ) := by exact_mod_cast Nat.choose_pos (le_trans hsk hkm)
  exact (div_eq_zero_iff.mp hadj).resolve_right (ne_of_gt hCs)

/-- Counting intermediate `(k - 1)`-subsets `S ⊆ R ⊆ U` via the bijection `a ↦ U.erase a` on `U \ S`. -/
private lemma card_mid_subsets {α : Type*} [DecidableEq α]
    {V S U : Finset α} {k s : ℕ} (hsk : s + 1 ≤ k)
    (hS : S ∈ V.powersetCard s) (hU : U ∈ V.powersetCard k) (hSU : S ⊆ U) :
    (((V.powersetCard (k - 1)).filter (fun R => S ⊆ R)).filter (fun R => R ⊆ U)).card = k - s := by
  have hS' := Finset.mem_powersetCard.mp hS
  have hU' := Finset.mem_powersetCard.mp hU
  have hUS : (U \ S).card = k - s := by
    rw [Finset.card_sdiff_of_subset hSU, hU'.2, hS'.2]
  rw [← hUS]
  symm
  refine Finset.card_bij (fun a _ => U.erase a) ?_ ?_ ?_
  · intro a ha
    rw [Finset.mem_sdiff] at ha
    simp only [Finset.mem_filter, Finset.mem_powersetCard]
    refine ⟨⟨⟨(Finset.erase_subset a U).trans hU'.1, ?_⟩, ?_⟩, Finset.erase_subset a U⟩
    · rw [Finset.card_erase_of_mem ha.1, hU'.2]
    · intro x hx
      exact Finset.mem_erase.mpr ⟨fun hxa => ha.2 (hxa ▸ hx), hSU hx⟩
  · intro a₁ ha₁ a₂ ha₂ hEq
    have h1 := (Finset.mem_sdiff.mp ha₁).1
    have h2 := (Finset.mem_sdiff.mp ha₂).1
    by_contra hne
    have hmem : a₁ ∈ U.erase a₂ := Finset.mem_erase.mpr ⟨hne, h1⟩
    rw [← hEq] at hmem
    exact (Finset.mem_erase.mp hmem).1 rfl
  · intro R hR
    simp only [Finset.mem_filter, Finset.mem_powersetCard] at hR
    rcases hR with ⟨⟨⟨_, hRcard⟩, hSR⟩, hRU⟩
    have hcard_diff : (U \ R).card = 1 := by
      rw [Finset.card_sdiff_of_subset hRU, hU'.2, hRcard]; omega
    obtain ⟨a, ha_eq⟩ := Finset.card_eq_one.mp hcard_diff
    have ha_mem : a ∈ U \ R := by rw [ha_eq]; exact Finset.mem_singleton_self a
    have haU : a ∈ U := (Finset.mem_sdiff.mp ha_mem).1
    have haR : a ∉ R := (Finset.mem_sdiff.mp ha_mem).2
    refine ⟨a, Finset.mem_sdiff.mpr ⟨haU, fun haS => haR (hSR haS)⟩, ?_⟩
    ext x
    simp only [Finset.mem_erase]
    constructor
    · rintro ⟨hxa, hxU⟩
      by_contra hxR
      have hx_diff : x ∈ U \ R := Finset.mem_sdiff.mpr ⟨hxU, hxR⟩
      rw [ha_eq, Finset.mem_singleton] at hx_diff
      exact hxa hx_diff
    · intro hxR
      exact ⟨fun hxa => haR (hxa ▸ hxR), hRU hxR⟩

/-- **Lemma 6(2a) (Exact 1-step Up-Down norm identity):**
For `2 ≤ r ≤ |V|` and any `h : Finset α → ℝ`,
`r (m - r + 1) ‖U_{r-1 → r} h‖_r^2 = (r - 1) (m - r + 2) ‖D_{r-1 → r-2} h‖_{r-2}^2 + (m - 2r + 2) ‖h‖_{r-1}^2`. -/
lemma up_down_normSq_identity {α : Type*} [DecidableEq α]
    (V : Finset α) {r : ℕ} (hr2 : 2 ≤ r) (hrm : r ≤ V.card) (h : Finset α → ℝ) :
    (r : ℝ) * ((V.card : ℝ) - r + 1) * normSqJ V r (upOp (r - 1) r h) =
      ((r : ℝ) - 1) * ((V.card : ℝ) - r + 2) * normSqJ V (r - 2) (downOp V (r - 1) (r - 2) h) +
      ((V.card : ℝ) - 2 * r + 2) * normSqJ V (r - 1) h := by
  let m := V.card
  -- Expand unnormalized up sum
  have hUp_sum : ∑ U ∈ V.powersetCard r, (∑ S ∈ U.powersetCard (r - 1), h S) ^ 2 =
      ∑ S₁ ∈ V.powersetCard (r - 1), ∑ S₂ ∈ V.powersetCard (r - 1),
        (((V.powersetCard r).filter (fun U => S₁ ⊆ U ∧ S₂ ⊆ U)).card : ℝ) * (h S₁ * h S₂) := by
    have h1 : ∀ U ∈ V.powersetCard r, (∑ S ∈ U.powersetCard (r - 1), h S) ^ 2 =
        ∑ S₁ ∈ V.powersetCard (r - 1), ∑ S₂ ∈ V.powersetCard (r - 1),
          if S₁ ⊆ U ∧ S₂ ⊆ U then h S₁ * h S₂ else 0 := by
      intro U hU
      have hUV : U ⊆ V := (Finset.mem_powersetCard.mp hU).1
      have hsubU : U.powersetCard (r - 1) ⊆ V.powersetCard (r - 1) := Finset.powersetCard_mono hUV
      rw [sq, Finset.sum_mul_sum]
      rw [← Finset.sum_subset hsubU (fun S₁ hS₁ hnot => Finset.sum_eq_zero (fun S₂ _ => by
        have hnot_sub : ¬ S₁ ⊆ U := fun hS1U => hnot (Finset.mem_powersetCard.mpr ⟨hS1U, (Finset.mem_powersetCard.mp hS₁).2⟩)
        simp [hnot_sub]))]
      refine Finset.sum_congr rfl (fun S₁ hS₁ => ?_)
      have hS1U : S₁ ⊆ U := (Finset.mem_powersetCard.mp hS₁).1
      rw [← Finset.sum_subset hsubU (fun S₂ hS₂ hnot => by
        have hnot_sub : ¬ S₂ ⊆ U := fun hS2U => hnot (Finset.mem_powersetCard.mpr ⟨hS2U, (Finset.mem_powersetCard.mp hS₂).2⟩)
        simp [hnot_sub])]
      refine Finset.sum_congr rfl (fun S₂ hS₂ => ?_)
      have hS2U : S₂ ⊆ U := (Finset.mem_powersetCard.mp hS₂).1
      simp [hS1U, hS2U]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun S₁ _ => ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun S₂ _ => ?_)
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  -- Expand unnormalized down sum
  have hDown_sum : ∑ W ∈ V.powersetCard (r - 2),
      (∑ S ∈ (V.powersetCard (r - 1)).filter (fun S => W ⊆ S), h S) ^ 2 =
      ∑ S₁ ∈ V.powersetCard (r - 1), ∑ S₂ ∈ V.powersetCard (r - 1),
        (((V.powersetCard (r - 2)).filter (fun W => W ⊆ S₁ ∧ W ⊆ S₂)).card : ℝ) * (h S₁ * h S₂) := by
    have h1 : ∀ W ∈ V.powersetCard (r - 2),
        (∑ S ∈ (V.powersetCard (r - 1)).filter (fun S => W ⊆ S), h S) ^ 2 =
        ∑ S₁ ∈ V.powersetCard (r - 1), ∑ S₂ ∈ V.powersetCard (r - 1),
          if W ⊆ S₁ ∧ W ⊆ S₂ then h S₁ * h S₂ else 0 := by
      intro W _
      rw [sq, Finset.sum_mul_sum]
      have hsubW : (V.powersetCard (r - 1)).filter (fun S => W ⊆ S) ⊆ V.powersetCard (r - 1) :=
        Finset.filter_subset _ _
      rw [← Finset.sum_subset hsubW (fun S₁ hS₁ hnot => Finset.sum_eq_zero (fun S₂ _ => by
        have : ¬ W ⊆ S₁ := fun hw => hnot (Finset.mem_filter.mpr ⟨hS₁, hw⟩)
        simp [this]))]
      refine Finset.sum_congr rfl (fun S₁ hS₁ => ?_)
      have hWS1 : W ⊆ S₁ := (Finset.mem_filter.mp hS₁).2
      rw [← Finset.sum_subset hsubW (fun S₂ hS₂ hnot => by
        have : ¬ W ⊆ S₂ := fun hw => hnot (Finset.mem_filter.mpr ⟨hS₂, hw⟩)
        simp [this])]
      refine Finset.sum_congr rfl (fun S₂ hS₂ => ?_)
      have hWS2 : W ⊆ S₂ := (Finset.mem_filter.mp hS₂).2
      simp [hWS1, hWS2]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun S₁ _ => ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun S₂ _ => ?_)
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  -- Pointwise off-diagonal cancellation!
  have hpt_diff : ∀ S₁ ∈ V.powersetCard (r - 1), ∀ S₂ ∈ V.powersetCard (r - 1),
      (((V.powersetCard r).filter (fun U => S₁ ⊆ U ∧ S₂ ⊆ U)).card : ℝ) -
      (((V.powersetCard (r - 2)).filter (fun W => W ⊆ S₁ ∧ W ⊆ S₂)).card : ℝ) =
      if S₁ = S₂ then ((m : ℝ) - 2 * r + 2) else 0 := by
    intro S₁ hS₁ S₂ hS₂
    have h1 := Finset.mem_powersetCard.mp hS₁
    have h2 := Finset.mem_powersetCard.mp hS₂
    by_cases heq : S₁ = S₂
    · subst heq
      simp only [and_self, ↓reduceIte]
      have hU_c : ((V.powersetCard r).filter (fun U => S₁ ⊆ U)).card = m - r + 1 := by
        rw [card_powersetCard_filter_subset h1.1 r, h1.2]
        have hle : r - 1 ≤ r := by omega
        have hsub : r - (r - 1) = 1 := by omega
        have hsub2 : V.card - (r - 1) = m - r + 1 := by omega
        simp only [hle, ↓reduceIte, hsub, Nat.choose_one_right, hsub2]
      have hW_c : ((V.powersetCard (r - 2)).filter (fun W => W ⊆ S₁)).card = r - 1 := by
        have hflt : (V.powersetCard (r - 2)).filter (fun W => W ⊆ S₁) = S₁.powersetCard (r - 2) := by
          ext W
          simp only [Finset.mem_filter, Finset.mem_powersetCard]
          exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨h.1.trans h1.1, h.2⟩, h.1⟩⟩
        rw [hflt, Finset.card_powersetCard, h1.2]
        have hsub : r - 1 = (r - 2) + 1 := by omega
        rw [hsub, Nat.choose_succ_self_right]
      rw [hU_c, hW_c]
      have hm1 : ((m - r + 1 : ℕ) : ℝ) = (m : ℝ) - r + 1 := by
        rw [Nat.cast_add, Nat.cast_sub hrm, Nat.cast_one]
      have hr1 : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]
      rw [hm1, hr1]; ring
    · simp only [heq, ↓reduceIte]
      have hU_eq : (V.powersetCard r).filter (fun U => S₁ ⊆ U ∧ S₂ ⊆ U) =
          (V.powersetCard r).filter (fun U => S₁ ∪ S₂ ⊆ U) :=
        Finset.filter_congr (fun _ _ => Finset.union_subset_iff.symm)
      have hW_eq : (V.powersetCard (r - 2)).filter (fun W => W ⊆ S₁ ∧ W ⊆ S₂) =
          (S₁ ∩ S₂).powersetCard (r - 2) := by
        ext W
        simp only [Finset.mem_filter, Finset.mem_powersetCard]
        exact ⟨fun h => ⟨Finset.subset_inter h.2.1 h.2.2, h.1.2⟩,
          fun h => ⟨⟨h.1.trans (Finset.inter_subset_left.trans h1.1), h.2⟩,
            h.1.trans Finset.inter_subset_left, h.1.trans Finset.inter_subset_right⟩⟩
      rw [hU_eq, hW_eq, card_powersetCard_filter_subset (Finset.union_subset h1.1 h2.1) r,
        Finset.card_powersetCard]
      have huni_gt : r - 1 < (S₁ ∪ S₂).card := by
        have hge : r - 1 ≤ (S₁ ∪ S₂).card := h1.2 ▸ Finset.card_le_card Finset.subset_union_left
        by_contra hle
        have hcard_eq : (S₁ ∪ S₂).card = S₁.card := by omega
        have hS1_eq : S₁ = S₁ ∪ S₂ := Finset.eq_of_subset_of_card_le Finset.subset_union_left (by omega)
        have hS2_sub : S₂ ⊆ S₁ := hS1_eq ▸ Finset.subset_union_right
        exact heq (Finset.eq_of_subset_of_card_le hS2_sub (by omega)).symm
      have hcard_id := Finset.card_union_add_card_inter S₁ S₂
      by_cases huni_r : (S₁ ∪ S₂).card = r
      · have hinter : (S₁ ∩ S₂).card = r - 2 := by omega
        rw [huni_r, hinter]
        simp
      · have hgt : r < (S₁ ∪ S₂).card := by omega
        have hinter_lt : (S₁ ∩ S₂).card < r - 2 := by omega
        have hnotle : ¬ (S₁ ∪ S₂).card ≤ r := by omega
        simp only [hnotle, ↓reduceIte, Nat.choose_eq_zero_of_lt hinter_lt, Nat.cast_zero, sub_self]
  -- Subtract the two unnormalized sums
  have hunnorm : (∑ U ∈ V.powersetCard r, (∑ S ∈ U.powersetCard (r - 1), h S) ^ 2) -
      (∑ W ∈ V.powersetCard (r - 2),
        (∑ S ∈ (V.powersetCard (r - 1)).filter (fun S => W ⊆ S), h S) ^ 2) =
      ((m : ℝ) - 2 * r + 2) * ∑ S ∈ V.powersetCard (r - 1), (h S) ^ 2 := by
    rw [hUp_sum, hDown_sum, ← Finset.sum_sub_distrib]
    have hinner : ∀ S₁ ∈ V.powersetCard (r - 1),
        (∑ S₂ ∈ V.powersetCard (r - 1),
          (((V.powersetCard r).filter (fun U => S₁ ⊆ U ∧ S₂ ⊆ U)).card : ℝ) * (h S₁ * h S₂)) -
        (∑ S₂ ∈ V.powersetCard (r - 1),
          (((V.powersetCard (r - 2)).filter (fun W => W ⊆ S₁ ∧ W ⊆ S₂)).card : ℝ) * (h S₁ * h S₂)) =
        ((m : ℝ) - 2 * r + 2) * (h S₁) ^ 2 := by
      intro S₁ hS₁
      rw [← Finset.sum_sub_distrib]
      have hpt : ∀ S₂ ∈ V.powersetCard (r - 1),
          (((V.powersetCard r).filter (fun U => S₁ ⊆ U ∧ S₂ ⊆ U)).card : ℝ) * (h S₁ * h S₂) -
          (((V.powersetCard (r - 2)).filter (fun W => W ⊆ S₁ ∧ W ⊆ S₂)).card : ℝ) * (h S₁ * h S₂) =
          if S₁ = S₂ then ((m : ℝ) - 2 * r + 2) * (h S₁) ^ 2 else 0 := by
        intro S₂ hS₂
        have hsub : _ = _ := hpt_diff S₁ hS₁ S₂ hS₂
        calc _ = ((((V.powersetCard r).filter (fun U => S₁ ⊆ U ∧ S₂ ⊆ U)).card : ℝ) -
                  (((V.powersetCard (r - 2)).filter (fun W => W ⊆ S₁ ∧ W ⊆ S₂)).card : ℝ)) *
                  (h S₁ * h S₂) := by ring
          _ = (if S₁ = S₂ then ((m : ℝ) - 2 * r + 2) else 0) * (h S₁ * h S₂) := by rw [hsub]
          _ = if S₁ = S₂ then ((m : ℝ) - 2 * r + 2) * (h S₁) ^ 2 else 0 := by
                split_ifs with h <;> [subst h; skip] <;> ring
      rw [Finset.sum_congr rfl hpt, Finset.sum_ite_eq, ite_eq_left hS₁]
    rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum]
  -- Normalize by C(m, r - 1)
  unfold normSqJ innerJ upOp downOp
  have hm_eq : V.card = m := rfl
  have hrm' : r ≤ m := hrm
  have hCr : (0 : ℝ) < (Nat.choose m r : ℝ) := by exact_mod_cast Nat.choose_pos hrm'
  have hCr1 : (0 : ℝ) < (Nat.choose m (r - 1) : ℝ) := by exact_mod_cast Nat.choose_pos (by omega : r - 1 ≤ m)
  have hCr2 : (0 : ℝ) < (Nat.choose m (r - 2) : ℝ) := by exact_mod_cast Nat.choose_pos (by omega : r - 2 ≤ m)
  have hch_r : Nat.choose r (r - 1) = r := by
    obtain ⟨r', hr'⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
    rw [hr', Nat.add_sub_cancel]
    exact Nat.choose_succ_self_right r'
  have hch_d : Nat.choose (m - (r - 2)) (r - 1 - (r - 2)) = m - r + 2 := by
    have h1 : r - 1 - (r - 2) = 1 := by omega
    have h2 : m - (r - 2) = m - r + 2 := by omega
    rw [h1, Nat.choose_one_right, h2]
  have hstep1 : ((m : ℝ) - r + 1) * (Nat.choose m (r - 1) : ℝ) = (r : ℝ) * (Nat.choose m r : ℝ) := by
    have h1 := choose_mul_choose_eq V (k := r) (s := r - 1) (by omega) hrm
    rw [hm_eq] at h1
    have hsub1 : m - (r - 1) = m - r + 1 := by omega
    have hsub2 : r - (r - 1) = 1 := by omega
    rw [hch_r, hsub1, hsub2, Nat.choose_one_right] at h1
    have hcast : ((m - r + 1 : ℕ) : ℝ) = (m : ℝ) - r + 1 := by
      rw [Nat.cast_add, Nat.cast_sub hrm', Nat.cast_one]
    rw [hcast] at h1
    linarith
  have hstep2 : ((m : ℝ) - r + 2) * (Nat.choose m (r - 2) : ℝ) =
      ((r : ℝ) - 1) * (Nat.choose m (r - 1) : ℝ) := by
    have h1 := choose_mul_choose_eq V (k := r - 1) (s := r - 2) (by omega) (by omega)
    rw [hm_eq] at h1
    have hch1 : Nat.choose (r - 1) (r - 2) = r - 1 := by
      obtain ⟨r', hr'⟩ : ∃ r', r - 1 = r' + 1 := ⟨r - 2, by omega⟩
      rw [hr', show r - 2 = r' by omega]
      exact Nat.choose_succ_self_right r'
    rw [hch1, hch_d] at h1
    have hcast1 : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]
    have hcast2 : ((m - r + 2 : ℕ) : ℝ) = (m : ℝ) - r + 2 := by
      rw [Nat.cast_add, Nat.cast_sub hrm']; norm_num
    rw [hcast1, hcast2] at h1
    linarith
  have hsq1 : ∀ U ∈ V.powersetCard r,
      ((∑ S ∈ U.powersetCard (r - 1), h S) / (Nat.choose r (r - 1) : ℝ)) *
      ((∑ S ∈ U.powersetCard (r - 1), h S) / (Nat.choose r (r - 1) : ℝ)) =
      (∑ S ∈ U.powersetCard (r - 1), h S) ^ 2 / (r : ℝ) ^ 2 := by
    intro U _; rw [hch_r, div_mul_div_comm, ← sq, ← sq]
  have hsq2 : ∀ W ∈ V.powersetCard (r - 2),
      ((∑ S ∈ (V.powersetCard (r - 1)).filter (fun S => W ⊆ S), h S) /
        (Nat.choose (m - (r - 2)) (r - 1 - (r - 2)) : ℝ)) *
      ((∑ S ∈ (V.powersetCard (r - 1)).filter (fun S => W ⊆ S), h S) /
        (Nat.choose (m - (r - 2)) (r - 1 - (r - 2)) : ℝ)) =
      (∑ S ∈ (V.powersetCard (r - 1)).filter (fun S => W ⊆ S), h S) ^ 2 / ((m : ℝ) - r + 2) ^ 2 := by
    intro W _
    rw [hch_d]
    have hcast : ((m - r + 2 : ℕ) : ℝ) = (m : ℝ) - r + 2 := by
      rw [Nat.cast_add, Nat.cast_sub hrm']; norm_num
    rw [hcast, div_mul_div_comm, ← sq, ← sq]
  have hsq3 : ∑ S ∈ V.powersetCard (r - 1), h S * h S = ∑ S ∈ V.powersetCard (r - 1), (h S) ^ 2 :=
    Finset.sum_congr rfl (fun _ _ => (sq _).symm)
  simp only [hm_eq]
  rw [Finset.sum_congr rfl hsq1, Finset.sum_congr rfl hsq2, hsq3, ← sum_div_const, ← sum_div_const]
  have hr_ne : (r : ℝ) ≠ 0 := by exact_mod_cast (by omega : r ≠ 0)
  have hmr2_ne : (m : ℝ) - r + 2 ≠ 0 := by
    have : (r : ℝ) ≤ (m : ℝ) := by exact_mod_cast hrm
    linarith
  have hCr_ne : (Nat.choose m r : ℝ) ≠ 0 := ne_of_gt hCr
  have hCr1_ne : (Nat.choose m (r - 1) : ℝ) ≠ 0 := ne_of_gt hCr1
  have hCr2_ne : (Nat.choose m (r - 2) : ℝ) ≠ 0 := ne_of_gt hCr2
  have hLHS : (r : ℝ) * ((m : ℝ) - r + 1) *
      ((∑ U ∈ V.powersetCard r, (∑ S ∈ U.powersetCard (r - 1), h S) ^ 2) / (r : ℝ) ^ 2 /
        (Nat.choose m r : ℝ)) =
      (∑ U ∈ V.powersetCard r, (∑ S ∈ U.powersetCard (r - 1), h S) ^ 2) / (Nat.choose m (r - 1) : ℝ) := by
    field_simp [hr_ne, hCr_ne, hCr1_ne]
    calc (((m : ℝ) - r + 1) * ∑ x ∈ V.powersetCard r, (∑ S ∈ x.powersetCard (r - 1), h S) ^ 2) *
          (Nat.choose m (r - 1) : ℝ)
        = (((m : ℝ) - r + 1) * (Nat.choose m (r - 1) : ℝ)) *
          ∑ x ∈ V.powersetCard r, (∑ S ∈ x.powersetCard (r - 1), h S) ^ 2 := by ring
      _ = ((r : ℝ) * (Nat.choose m r : ℝ)) *
          ∑ x ∈ V.powersetCard r, (∑ S ∈ x.powersetCard (r - 1), h S) ^ 2 := by rw [hstep1]
      _ = ((r : ℝ) * ∑ x ∈ V.powersetCard r, (∑ S ∈ x.powersetCard (r - 1), h S) ^ 2) *
          (Nat.choose m r : ℝ) := by ring
  have hRHS1 : ((r : ℝ) - 1) * ((m : ℝ) - r + 2) *
      ((∑ W ∈ V.powersetCard (r - 2),
        (∑ S ∈ (V.powersetCard (r - 1)).filter (fun S => W ⊆ S), h S) ^ 2) /
          ((m : ℝ) - r + 2) ^ 2 / (Nat.choose m (r - 2) : ℝ)) =
      (∑ W ∈ V.powersetCard (r - 2),
        (∑ S ∈ (V.powersetCard (r - 1)).filter (fun S => W ⊆ S), h S) ^ 2) /
          (Nat.choose m (r - 1) : ℝ) := by
    field_simp [hmr2_ne, hCr2_ne, hCr1_ne]
    calc (((r : ℝ) - 1) * ∑ x ∈ V.powersetCard (r - 2),
          (∑ S ∈ (V.powersetCard (r - 1)).filter (fun S => x ⊆ S), h S) ^ 2) *
          (Nat.choose m (r - 1) : ℝ)
        = (((r : ℝ) - 1) * (Nat.choose m (r - 1) : ℝ)) *
          ∑ x ∈ V.powersetCard (r - 2),
            (∑ S ∈ (V.powersetCard (r - 1)).filter (fun S => x ⊆ S), h S) ^ 2 := by ring
      _ = (((m : ℝ) - r + 2) * (Nat.choose m (r - 2) : ℝ)) *
          ∑ x ∈ V.powersetCard (r - 2),
            (∑ S ∈ (V.powersetCard (r - 1)).filter (fun S => x ⊆ S), h S) ^ 2 := by rw [← hstep2]
      _ = (((m : ℝ) - r + 2) * ∑ x ∈ V.powersetCard (r - 2),
          (∑ S ∈ (V.powersetCard (r - 1)).filter (fun S => x ⊆ S), h S) ^ 2) *
          (Nat.choose m (r - 2) : ℝ) := by ring
  rw [hLHS, hRHS1]
  have hdiv : ((∑ U ∈ V.powersetCard r, (∑ S ∈ U.powersetCard (r - 1), h S) ^ 2) -
      (∑ W ∈ V.powersetCard (r - 2),
        (∑ S ∈ (V.powersetCard (r - 1)).filter (fun S => W ⊆ S), h S) ^ 2)) /
      (Nat.choose m (r - 1) : ℝ) =
      ((m : ℝ) - 2 * r + 2) * ((∑ S ∈ V.powersetCard (r - 1), (h S) ^ 2) / (Nat.choose m (r - 1) : ℝ)) := by
    rw [hunnorm, mul_div_assoc]
  rw [sub_div] at hdiv
  linarith

/-- **Lemma 6(2b) (1-step contraction by induction on `r`):**
For `1 ≤ r ≤ |V|` and mean-zero `g` on `V.powersetCard r`,
`‖D_{r → r-1} g‖_{r-1}^2 ≤ ((r - 1)(m - r)) / (r (m - r + 1)) · ‖g‖_r^2`. -/
theorem downOp_contraction_one_step {α : Type*} [DecidableEq α]
    (V : Finset α) :
    ∀ r : ℕ, 1 ≤ r → r ≤ V.card →
      ∀ g : Finset α → ℝ, ∑ U ∈ V.powersetCard r, g U = 0 →
        normSqJ V (r - 1) (downOp V r (r - 1) g) ≤
          (((r : ℝ) - 1) * ((V.card : ℝ) - r)) / ((r : ℝ) * ((V.card : ℝ) - r + 1)) *
            normSqJ V r g := by
  intro r
  induction r with
  | zero => intro h; omega
  | succ r' ih =>
    intro _ hrm g hg0
    by_cases hr0 : r' = 0
    · subst hr0
      simp only [Nat.zero_add, Nat.sub_self, Nat.cast_one, sub_self, zero_mul, zero_div]
      have h0 : normSqJ V 0 (downOp V 1 0 g) = 0 := by
        unfold normSqJ innerJ downOp
        simp [Finset.powersetCard_zero, hg0]
      linarith
    · have hr'1 : 1 ≤ r' := by omega
      have hrm' : r' ≤ V.card := by omega
      let h : Finset α → ℝ := downOp V (r' + 1) r' g
      have hh0 : ∑ S ∈ V.powersetCard r', h S = 0 :=
        downOp_mean_zero V (k := r' + 1) (s := r') (by omega) hrm g hg0
      have hIH := ih hr'1 hrm' h hh0
      have hid := up_down_normSq_identity V (r := r' + 1) (by omega) hrm h
      simp only [Nat.add_sub_cancel] at hid
      have hsub2 : r' + 1 - 2 = r' - 1 := by omega
      rw [hsub2] at hid
      have hmR : ((r' + 1 : ℕ) : ℝ) ≤ (V.card : ℝ) := by exact_mod_cast hrm
      have hr'R : (1 : ℝ) ≤ (r' : ℝ) := by exact_mod_cast hr'1
      have hcoeff_nn : 0 ≤ (((r' + 1 : ℕ) : ℝ) - 1) * ((V.card : ℝ) - ((r' + 1 : ℕ) : ℝ) + 2) := by
        push_cast at hmR ⊢; nlinarith
      have hden_pos : 0 < ((r' + 1 : ℕ) : ℝ) * ((V.card : ℝ) - ((r' + 1 : ℕ) : ℝ) + 1) := by
        push_cast at hmR ⊢; nlinarith
      have hU_bd : normSqJ V (r' + 1) (upOp r' (r' + 1) h) ≤
          ((((r' + 1 : ℕ) : ℝ) - 1) * ((V.card : ℝ) - ((r' + 1 : ℕ) : ℝ))) /
            (((r' + 1 : ℕ) : ℝ) * ((V.card : ℝ) - ((r' + 1 : ℕ) : ℝ) + 1)) * normSqJ V r' h := by
        rw [div_mul_eq_mul_div, le_div_iff₀' hden_pos]
        have hstep := mul_le_mul_of_nonneg_left hIH hcoeff_nn
        have hr'ne : (r' : ℝ) ≠ 0 := by linarith
        have hmr'ne : (V.card : ℝ) - (r' : ℝ) + 1 ≠ 0 := by push_cast at hmR; linarith
        have halg : (((r' + 1 : ℕ) : ℝ) - 1) * ((V.card : ℝ) - ((r' + 1 : ℕ) : ℝ) + 2) *
            ((((r' : ℝ) - 1) * ((V.card : ℝ) - (r' : ℝ))) /
              ((r' : ℝ) * ((V.card : ℝ) - (r' : ℝ) + 1))) +
            ((V.card : ℝ) - 2 * ((r' + 1 : ℕ) : ℝ) + 2) =
            (((r' + 1 : ℕ) : ℝ) - 1) * ((V.card : ℝ) - ((r' + 1 : ℕ) : ℝ)) := by
          push_cast
          field_simp [hr'ne, hmr'ne]
          ring
        have hcomb : ((r' + 1 : ℕ) : ℝ) * ((V.card : ℝ) - ((r' + 1 : ℕ) : ℝ) + 1) *
            normSqJ V (r' + 1) (upOp r' (r' + 1) h) ≤
            ((((r' + 1 : ℕ) : ℝ) - 1) * ((V.card : ℝ) - ((r' + 1 : ℕ) : ℝ) + 2) *
              ((((r' : ℝ) - 1) * ((V.card : ℝ) - (r' : ℝ))) /
                ((r' : ℝ) * ((V.card : ℝ) - (r' : ℝ) + 1))) +
              ((V.card : ℝ) - 2 * ((r' + 1 : ℕ) : ℝ) + 2)) * normSqJ V r' h := by
          linarith
        rw [halg] at hcomb
        linarith
      -- Adjointness + Cauchy–Schwarz: ‖h‖^4 = ⟨h, D g⟩^2 = ⟨U h, g⟩^2 ≤ ‖U h‖^2 ‖g‖^2
      have hcs : (normSqJ V r' h) ^ 2 ≤ normSqJ V (r' + 1) (upOp r' (r' + 1) h) * normSqJ V (r' + 1) g := by
        have hadj : normSqJ V r' h = innerJ V (r' + 1) g (upOp r' (r' + 1) h) := by
          change innerJ V r' (downOp V (r' + 1) r' g) h = _
          exact downOp_upOp_adjoint V (by omega) hrm g h
        rw [hadj]
        unfold normSqJ innerJ
        have hcs_sum := finset_sum_mul_sq_le (V.powersetCard (r' + 1)) g (upOp r' (r' + 1) h)
        have hsq1 : ∑ R ∈ V.powersetCard (r' + 1), g R * g R =
            ∑ R ∈ V.powersetCard (r' + 1), (g R) ^ 2 := Finset.sum_congr rfl (fun _ _ => (sq _).symm)
        have hsq2 : ∑ R ∈ V.powersetCard (r' + 1), upOp r' (r' + 1) h R * upOp r' (r' + 1) h R =
            ∑ R ∈ V.powersetCard (r' + 1), (upOp r' (r' + 1) h R) ^ 2 :=
          Finset.sum_congr rfl (fun _ _ => (sq _).symm)
        rw [hsq1, hsq2, div_pow, div_mul_div_comm, ← sq]
        have hcomm : (∑ R ∈ V.powersetCard (r' + 1), (upOp r' (r' + 1) h R) ^ 2) *
            (∑ R ∈ V.powersetCard (r' + 1), (g R) ^ 2) =
            (∑ R ∈ V.powersetCard (r' + 1), (g R) ^ 2) *
            (∑ R ∈ V.powersetCard (r' + 1), (upOp r' (r' + 1) h R) ^ 2) := mul_comm _ _
        rw [hcomm]
        exact div_le_div_of_nonneg_right hcs_sum (sq_nonneg _)
      have hcomb : (normSqJ V r' h) ^ 2 ≤
          ((((r' + 1 : ℕ) : ℝ) - 1) * ((V.card : ℝ) - ((r' + 1 : ℕ) : ℝ))) /
            (((r' + 1 : ℕ) : ℝ) * ((V.card : ℝ) - ((r' + 1 : ℕ) : ℝ) + 1)) *
            normSqJ V r' h * normSqJ V (r' + 1) g :=
        le_trans hcs (mul_le_mul_of_nonneg_right hU_bd (normSqJ_nonneg V (r' + 1) g))
      change normSqJ V r' h ≤ _
      by_cases hh_zero : normSqJ V r' h = 0
      · rw [hh_zero]
        have hnum_nn : 0 ≤ (((r' + 1 : ℕ) : ℝ) - 1) * ((V.card : ℝ) - ((r' + 1 : ℕ) : ℝ)) := by
          push_cast at hmR ⊢; nlinarith
        exact mul_nonneg (div_nonneg hnum_nn (le_of_lt hden_pos)) (normSqJ_nonneg V (r' + 1) g)
      · have hh_pos : 0 < normSqJ V r' h :=
          lt_of_le_of_ne (normSqJ_nonneg V r' h) (Ne.symm hh_zero)
        have hrew : (normSqJ V r' h) * (normSqJ V r' h) ≤
            (((((r' + 1 : ℕ) : ℝ) - 1) * ((V.card : ℝ) - ((r' + 1 : ℕ) : ℝ))) /
              (((r' + 1 : ℕ) : ℝ) * ((V.card : ℝ) - ((r' + 1 : ℕ) : ℝ) + 1)) *
              normSqJ V (r' + 1) g) * (normSqJ V r' h) := by
          nlinarith
        exact le_of_mul_le_mul_right hrew hh_pos

/-- **Lemma 6(2) (Multi-step Johnson Down-Up Contraction):**
For `1 ≤ s ≤ k ≤ |V|` and mean-zero `f` on `V.powersetCard k`,
`‖D_{k → s} f‖_s^2 ≤ (s (m - k)) / (k (m - s)) · ‖f‖_k^2`. -/
theorem downOp_contraction {α : Type*} [DecidableEq α]
    (V : Finset α) {k s : ℕ} (hs : 1 ≤ s) (hsk : s ≤ k) (hkm : k ≤ V.card)
    (f : Finset α → ℝ) (hf0 : ∑ U ∈ V.powersetCard k, f U = 0) :
    normSqJ V s (downOp V k s f) ≤
      ((s : ℝ) * ((V.card : ℝ) - k)) / ((k : ℝ) * ((V.card : ℝ) - s)) * normSqJ V k f := by
  induction k generalizing f with
  | zero => omega
  | succ k' ih =>
    by_cases heq : s = k' + 1
    · rw [← heq] at hkm hf0 ⊢
      have hself : ∀ S ∈ V.powersetCard s, downOp V s s f S = f S := by
        intro S hS
        unfold downOp
        have hflt : (V.powersetCard s).filter (fun U => S ⊆ U) = {S} := by
          ext U
          simp only [Finset.mem_filter, Finset.mem_singleton, Finset.mem_powersetCard]
          have hS' := Finset.mem_powersetCard.mp hS
          constructor
          · rintro ⟨⟨_, hUc⟩, hSU⟩
            exact (Finset.eq_of_subset_of_card_le hSU (by omega)).symm
          · rintro rfl
            exact ⟨hS', Finset.Subset.refl _⟩
        rw [hflt, Finset.sum_singleton, Nat.sub_self, Nat.choose_zero_right, Nat.cast_one, div_one]
      have hnorm_eq : normSqJ V s (downOp V s s f) = normSqJ V s f := by
        unfold normSqJ innerJ
        congr 1
        refine Finset.sum_congr rfl (fun S hS => by rw [hself S hS])
      rw [hnorm_eq]
      by_cases hsm : s = V.card
      · subst hsm
        have h0 : normSqJ V V.card f = 0 := by
          unfold normSqJ innerJ
          have hpc : V.powersetCard V.card = {V} := Finset.powersetCard_self V
          rw [hpc] at hf0 ⊢
          simp only [Finset.sum_singleton] at hf0 ⊢
          simp [hf0]
        rw [h0, mul_zero]
      · have hden_ne : (s : ℝ) * ((V.card : ℝ) - s) ≠ 0 := by
          have : (s : ℝ) < (V.card : ℝ) := by exact_mod_cast (by omega : s < V.card)
          have : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
          nlinarith
        rw [div_self hden_ne, one_mul]
    · have hsk' : s ≤ k' := by omega
      let g : Finset α → ℝ := downOp V (k' + 1) k' f
      have hg0 : ∑ R ∈ V.powersetCard k', g R = 0 :=
        downOp_mean_zero V (by omega) hkm f hf0
      have hstep1 := downOp_contraction_one_step V (k' + 1) (by omega) hkm f hf0
      simp only [Nat.add_sub_cancel] at hstep1
      have hIH := ih hsk' (by omega) g hg0
      -- Show downOp V k' s g agrees with downOp V (k' + 1) s f on V.powersetCard s
      have hcomp_eq : normSqJ V s (downOp V (k' + 1) s f) = normSqJ V s (downOp V k' s g) := by
        unfold normSqJ innerJ
        congr 1
        refine Finset.sum_congr rfl (fun S hS => ?_)
        have hS' := Finset.mem_powersetCard.mp hS
        have hpt : downOp V k' s g S = downOp V (k' + 1) s f S := by
          unfold g downOp
          have hswap : ∑ R ∈ (V.powersetCard k').filter (fun R => S ⊆ R),
              (∑ U ∈ (V.powersetCard (k' + 1)).filter (fun U => R ⊆ U), f U) =
              ∑ U ∈ (V.powersetCard (k' + 1)).filter (fun U => S ⊆ U),
                ((k' + 1 - s : ℕ) : ℝ) * f U := by
            have h1 : ∀ R ∈ (V.powersetCard k').filter (fun R => S ⊆ R),
                ∑ U ∈ (V.powersetCard (k' + 1)).filter (fun U => R ⊆ U), f U =
                ∑ U ∈ (V.powersetCard (k' + 1)).filter (fun U => S ⊆ U),
                  if R ⊆ U then f U else 0 := by
              intro R hR
              have hSR : S ⊆ R := (Finset.mem_filter.mp hR).2
              rw [← Finset.sum_filter]
              congr 1; ext U; simp only [Finset.mem_filter]
              exact ⟨fun ⟨hU, hRU⟩ => ⟨⟨hU, hSR.trans hRU⟩, hRU⟩,
                fun ⟨⟨hU, _⟩, hRU⟩ => ⟨hU, hRU⟩⟩
            rw [Finset.sum_congr rfl h1, Finset.sum_comm]
            refine Finset.sum_congr rfl (fun U hU => ?_)
            have hU' := Finset.mem_filter.mp hU
            rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
            have hcm := card_mid_subsets (k := k' + 1) (s := s) (by omega) hS hU'.1 hU'.2
            simp only [Nat.add_sub_cancel] at hcm
            rw [hcm]
          rw [← sum_div_const, hswap, ← Finset.mul_sum, div_div]
          have hch1 : Nat.choose (V.card - k') (k' + 1 - k') = V.card - k' := by
            simp
          rw [hch1]
          have hbin_step : (Nat.choose (V.card - s) (k' - s) : ℝ) * ((V.card - k' : ℕ) : ℝ) =
              ((k' + 1 - s : ℕ) : ℝ) * (Nat.choose (V.card - s) (k' + 1 - s) : ℝ) := by
            have h1 := choose_mul_choose_eq (V \ S) (k := k' + 1 - s) (s := k' - s) (by omega)
              (by rw [Finset.card_sdiff_of_subset hS'.1, hS'.2]; omega)
            rw [Finset.card_sdiff_of_subset hS'.1, hS'.2] at h1
            have hchA : Nat.choose (k' + 1 - s) (k' - s) = k' + 1 - s := by
              have : k' + 1 - s = (k' - s) + 1 := by omega
              rw [this]
              exact Nat.choose_succ_self_right (k' - s)
            have hchB : Nat.choose (V.card - s - (k' - s)) (k' + 1 - s - (k' - s)) = V.card - k' := by
              have ha : k' + 1 - s - (k' - s) = 1 := by omega
              have hb : V.card - s - (k' - s) = V.card - k' := by omega
              rw [ha, hb, Nat.choose_one_right]
            rw [hchA, hchB] at h1
            linarith
          have hks_pos : (0 : ℝ) < ((k' + 1 - s : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k' + 1 - s)
          rw [mul_comm ((V.card - k' : ℕ) : ℝ), hbin_step, mul_div_mul_left _ _ (ne_of_gt hks_pos)]
        rw [hpt]
      rw [hcomp_eq]
      have hfac_nn : 0 ≤ ((s : ℝ) * ((V.card : ℝ) - k')) / ((k' : ℝ) * ((V.card : ℝ) - s)) := by
        have : (k' : ℝ) ≤ (V.card : ℝ) := by exact_mod_cast (by omega : k' ≤ V.card)
        have : (s : ℝ) < (V.card : ℝ) := by exact_mod_cast (by omega : s < V.card)
        have : (1 : ℝ) ≤ (k' : ℝ) := by exact_mod_cast (by omega : 1 ≤ k')
        have : (0 : ℝ) ≤ (V.card : ℝ) - k' := by linarith
        have : (0 : ℝ) < (V.card : ℝ) - s := by linarith
        positivity
      have htele : ((s : ℝ) * ((V.card : ℝ) - k')) / ((k' : ℝ) * ((V.card : ℝ) - s)) *
          ((((k' + 1 : ℕ) : ℝ) - 1) * ((V.card : ℝ) - ((k' + 1 : ℕ) : ℝ)) /
            (((k' + 1 : ℕ) : ℝ) * ((V.card : ℝ) - ((k' + 1 : ℕ) : ℝ) + 1))) =
          ((s : ℝ) * ((V.card : ℝ) - ((k' + 1 : ℕ) : ℝ))) /
            (((k' + 1 : ℕ) : ℝ) * ((V.card : ℝ) - s)) := by
        have hk'ne : (k' : ℝ) ≠ 0 := by exact_mod_cast (by omega : k' ≠ 0)
        have hk'1ne : ((k' + 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : k' + 1 ≠ 0)
        have hms_ne : (V.card : ℝ) - s ≠ 0 := by
          have : (s : ℝ) < (V.card : ℝ) := by exact_mod_cast (by omega : s < V.card)
          linarith
        have hmk'_pos : (0 : ℝ) < (V.card : ℝ) - k' := by
          have : (k' : ℝ) < (V.card : ℝ) := by exact_mod_cast (by omega : k' < V.card)
          linarith
        have hmk'_ne : (V.card : ℝ) - k' ≠ 0 := ne_of_gt hmk'_pos
        push_cast
        have hmk'_ne' : (V.card : ℝ) - ((k' : ℝ) + 1) + 1 ≠ 0 := by linarith
        field_simp [hk'ne, hk'1ne, hms_ne, hmk'_ne, hmk'_ne']
        ring
      calc normSqJ V s (downOp V k' s g)
          ≤ ((s : ℝ) * ((V.card : ℝ) - k')) / ((k' : ℝ) * ((V.card : ℝ) - s)) * normSqJ V k' g := hIH
        _ ≤ ((s : ℝ) * ((V.card : ℝ) - k')) / ((k' : ℝ) * ((V.card : ℝ) - s)) *
              ((((k' + 1 : ℕ) : ℝ) - 1) * ((V.card : ℝ) - ((k' + 1 : ℕ) : ℝ)) /
                (((k' + 1 : ℕ) : ℝ) * ((V.card : ℝ) - ((k' + 1 : ℕ) : ℝ) + 1)) *
                normSqJ V (k' + 1) f) := mul_le_mul_of_nonneg_left hstep1 hfac_nn
        _ = ((s : ℝ) * ((V.card : ℝ) - ((k' + 1 : ℕ) : ℝ))) /
              (((k' + 1 : ℕ) : ℝ) * ((V.card : ℝ) - s)) * normSqJ V (k' + 1) f := by
            rw [← mul_assoc, htele]

/-- Indicator function `1_A` on `Finset α`. -/
def indSet {α : Type*} [DecidableEq α] (A : Finset (Finset α)) (U : Finset α) : ℝ :=
  if U ∈ A then 1 else 0

/-- **Lemma 6(3) (Centered Expander Mixing on Johnson spaces):**
For any `A, B ⊆ V.powersetCard k` and `1 ≤ s ≤ k ≤ |V|`,
`⟨1_A, U_{s → k} D_{k → s} 1_B⟩_k ≤ μ(A) μ(B) + (s (m - k)) / (k (m - s)) · √(μ(A) μ(B))`. -/
theorem expander_mixing_downUp {α : Type*} [DecidableEq α]
    (V : Finset α) {k s : ℕ} (hs : 1 ≤ s) (hsk : s ≤ k) (hkm : k ≤ V.card)
    {A B : Finset (Finset α)} (hA : A ⊆ V.powersetCard k) (hB : B ⊆ V.powersetCard k) :
    let μA : ℝ := (A.card : ℝ) / (Nat.choose V.card k : ℝ)
    let μB : ℝ := (B.card : ℝ) / (Nat.choose V.card k : ℝ)
    innerJ V k (indSet A) (upOp s k (downOp V k s (indSet B))) ≤
      μA * μB + ((s : ℝ) * ((V.card : ℝ) - k)) / ((k : ℝ) * ((V.card : ℝ) - s)) *
        Real.sqrt (μA * μB) := by
  intro μA μB
  have hCk_pos : (0 : ℝ) < (Nat.choose V.card k : ℝ) := by exact_mod_cast Nat.choose_pos hkm
  have hCs_pos : (0 : ℝ) < (Nat.choose V.card s : ℝ) := by
    exact_mod_cast Nat.choose_pos (le_trans hsk hkm)
  have hCk_ne : (Nat.choose V.card k : ℝ) ≠ 0 := ne_of_gt hCk_pos
  have hCs_ne : (Nat.choose V.card s : ℝ) ≠ 0 := ne_of_gt hCs_pos
  -- Rewrite via adjointness: ⟨1_A, U D 1_B⟩_k = ⟨D 1_A, D 1_B⟩_s
  rw [← downOp_upOp_adjoint V hsk hkm (indSet A) (downOp V k s (indSet B))]
  -- Center indicators: f = 1_A - μA, g = 1_B - μB
  let f : Finset α → ℝ := fun U => indSet A U - μA
  let g : Finset α → ℝ := fun U => indSet B U - μB
  have hsum_ind : ∀ (X : Finset (Finset α)), X ⊆ V.powersetCard k →
      ∑ U ∈ V.powersetCard k, indSet X U = (X.card : ℝ) := fun X hX => by
    unfold indSet
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hflt : (V.powersetCard k).filter (fun U => U ∈ X) = X := by
      ext U; simp only [Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hX h, h⟩⟩
    rw [hflt]
  have hf0 : ∑ U ∈ V.powersetCard k, f U = 0 := by
    simp only [f, Finset.sum_sub_distrib, hsum_ind A hA, Finset.sum_const, nsmul_eq_mul,
      Finset.card_powersetCard, μA]
    field_simp [hCk_ne]; ring
  have hg0 : ∑ U ∈ V.powersetCard k, g U = 0 := by
    simp only [g, Finset.sum_sub_distrib, hsum_ind B hB, Finset.sum_const, nsmul_eq_mul,
      Finset.card_powersetCard, μB]
    field_simp [hCk_ne]; ring
  have hDf0 : ∑ S ∈ V.powersetCard s, downOp V k s f S = 0 := downOp_mean_zero V hsk hkm f hf0
  have hDg0 : ∑ S ∈ V.powersetCard s, downOp V k s g S = 0 := downOp_mean_zero V hsk hkm g hg0
  have hDA : ∀ S ∈ V.powersetCard s, downOp V k s (indSet A) S = downOp V k s f S + μA := by
    intro S hS
    have hconst := downOp_const V hsk hkm μA hS
    unfold downOp at hconst ⊢
    have hsub : ∑ U ∈ (V.powersetCard k).filter (fun U => S ⊆ U), f U =
        (∑ U ∈ (V.powersetCard k).filter (fun U => S ⊆ U), indSet A U) -
        (∑ _U ∈ (V.powersetCard k).filter (fun U => S ⊆ U), μA) := by
      simp only [f, Finset.sum_sub_distrib]
    rw [hsub, sub_div, hconst]; ring
  have hDB : ∀ S ∈ V.powersetCard s, downOp V k s (indSet B) S = downOp V k s g S + μB := by
    intro S hS
    have hconst := downOp_const V hsk hkm μB hS
    unfold downOp at hconst ⊢
    have hsub : ∑ U ∈ (V.powersetCard k).filter (fun U => S ⊆ U), g U =
        (∑ U ∈ (V.powersetCard k).filter (fun U => S ⊆ U), indSet B U) -
        (∑ _U ∈ (V.powersetCard k).filter (fun U => S ⊆ U), μB) := by
      simp only [g, Finset.sum_sub_distrib]
    rw [hsub, sub_div, hconst]; ring
  -- Expand ⟨D 1_A, D 1_B⟩_s = μA μB + ⟨D f, D g⟩_s
  have hsplit : innerJ V s (downOp V k s (indSet A)) (downOp V k s (indSet B)) =
      μA * μB + innerJ V s (downOp V k s f) (downOp V k s g) := by
    unfold innerJ
    have hpt : ∀ S ∈ V.powersetCard s,
        downOp V k s (indSet A) S * downOp V k s (indSet B) S =
        downOp V k s f S * downOp V k s g S + μB * downOp V k s f S +
        μA * downOp V k s g S + μA * μB := fun S hS => by
      rw [hDA S hS, hDB S hS]; ring
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hDf0, hDg0,
      mul_zero, mul_zero, add_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
      Finset.card_powersetCard, add_div, mul_div_cancel_left₀ _ hCs_ne]
    ring
  rw [hsplit]
  -- Bound ‖f‖^2 ≤ μA and ‖g‖^2 ≤ μB
  have hnorm_le : ∀ (X : Finset (Finset α)), X ⊆ V.powersetCard k →
      normSqJ V k (fun U => indSet X U - (X.card : ℝ) / (Nat.choose V.card k : ℝ)) ≤
      (X.card : ℝ) / (Nat.choose V.card k : ℝ) := by
    intro X hX
    let μX : ℝ := (X.card : ℝ) / (Nat.choose V.card k : ℝ)
    unfold normSqJ innerJ
    have hpt : ∀ U ∈ V.powersetCard k,
        (indSet X U - μX) * (indSet X U - μX) = indSet X U - 2 * μX * indSet X U + μX ^ 2 := by
      intro U _
      unfold indSet; split_ifs <;> ring
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, hsum_ind X hX, Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard]
    have hval : ((X.card : ℝ) - 2 * μX * (X.card : ℝ) + (Nat.choose V.card k : ℝ) * μX ^ 2) /
        (Nat.choose V.card k : ℝ) = μX - μX ^ 2 := by
      simp only [μX]; field_simp [hCk_ne]; ring
    rw [hval]
    linarith [sq_nonneg μX]
  have hf_norm : normSqJ V k f ≤ μA := hnorm_le A hA
  have hg_norm : normSqJ V k g ≤ μB := hnorm_le B hB
  -- Cauchy–Schwarz on ⟨D f, D g⟩_s + contraction
  have hDf_bd := downOp_contraction V hs hsk hkm f hf0
  have hDg_bd := downOp_contraction V hs hsk hkm g hg0
  let lam1 : ℝ := ((s : ℝ) * ((V.card : ℝ) - k)) / ((k : ℝ) * ((V.card : ℝ) - s))
  have hlam1_nn : 0 ≤ lam1 := by
    unfold lam1
    have : (k : ℝ) ≤ (V.card : ℝ) := by exact_mod_cast hkm
    have : (s : ℝ) ≤ (k : ℝ) := by exact_mod_cast hsk
    have : (0 : ℝ) ≤ (V.card : ℝ) - k := by linarith
    have : (0 : ℝ) ≤ (V.card : ℝ) - s := by linarith
    positivity
  have hDf_le : normSqJ V s (downOp V k s f) ≤ lam1 * μA :=
    le_trans hDf_bd (mul_le_mul_of_nonneg_left hf_norm hlam1_nn)
  have hDg_le : normSqJ V s (downOp V k s g) ≤ lam1 * μB :=
    le_trans hDg_bd (mul_le_mul_of_nonneg_left hg_norm hlam1_nn)
  have hcs_s : (innerJ V s (downOp V k s f) (downOp V k s g)) ^ 2 ≤
      normSqJ V s (downOp V k s f) * normSqJ V s (downOp V k s g) := by
    unfold normSqJ innerJ
    have h1 := finset_sum_mul_sq_le (V.powersetCard s) (downOp V k s f) (downOp V k s g)
    have hsq1 : ∑ R ∈ V.powersetCard s, downOp V k s f R * downOp V k s f R =
        ∑ R ∈ V.powersetCard s, (downOp V k s f R) ^ 2 := Finset.sum_congr rfl (fun _ _ => (sq _).symm)
    have hsq2 : ∑ R ∈ V.powersetCard s, downOp V k s g R * downOp V k s g R =
        ∑ R ∈ V.powersetCard s, (downOp V k s g R) ^ 2 := Finset.sum_congr rfl (fun _ _ => (sq _).symm)
    rw [hsq1, hsq2, div_pow, div_mul_div_comm, ← sq]
    exact div_le_div_of_nonneg_right h1 (sq_nonneg _)
  have hprod_le : normSqJ V s (downOp V k s f) * normSqJ V s (downOp V k s g) ≤
      (lam1 * Real.sqrt (μA * μB)) ^ 2 := by
    have hμAB_nn : 0 ≤ μA * μB := mul_nonneg (div_nonneg (Nat.cast_nonneg _) (le_of_lt hCk_pos))
      (div_nonneg (Nat.cast_nonneg _) (le_of_lt hCk_pos))
    have hsq_rt : (lam1 * Real.sqrt (μA * μB)) ^ 2 = (lam1 * μA) * (lam1 * μB) := by
      rw [mul_pow, Real.sq_sqrt hμAB_nn]; ring
    rw [hsq_rt]
    exact mul_le_mul hDf_le hDg_le (normSqJ_nonneg V s _)
      (mul_nonneg hlam1_nn (div_nonneg (Nat.cast_nonneg _) (le_of_lt hCk_pos)))
  have hinner_le : innerJ V s (downOp V k s f) (downOp V k s g) ≤ lam1 * Real.sqrt (μA * μB) := by
    have hrhs_nn : 0 ≤ lam1 * Real.sqrt (μA * μB) := mul_nonneg hlam1_nn (Real.sqrt_nonneg _)
    nlinarith [le_trans hcs_s hprod_le, sq_nonneg (innerJ V s (downOp V k s f) (downOp V k s g) - lam1 * Real.sqrt (μA * μB))]
  linarith

/-! ## Section 3: Lemma 7 (Cantelli Degree Bound, `vYU` Monotonicity, & Down-Up Tail Bound) -/

/-- Upper bound `v_YU(n, k)` on `Var(Y_U)` with `E = 56 / 25`. -/
noncomputable def vYU (n k : ℕ) : ℝ :=
  (((k : ℝ) - 1) * ((n : ℝ) - 2 * k)) / (((n : ℝ) - k - 1) * ((n : ℝ) - k - 2)) * (56 / 25)

/-- **Strict Monotonicity of `v_YU`:**
`v_YU(n, k)` is strictly decreasing in `n` for all `k ≥ 2` and `n ≥ 10k`. -/
theorem vYU_strictAnti_n {n k : ℕ} (hk : 2 ≤ k) (hn : 10 * k ≤ n) :
    vYU (n + 1) k < vYU n k := by
  have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hnR : 10 * (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hd1 : 0 < ((n : ℝ) - k - 1) * ((n : ℝ) - k - 2) := by
    have : 0 < (n : ℝ) - k - 1 := by linarith
    have : 0 < (n : ℝ) - k - 2 := by linarith
    positivity
  have hd2 : 0 < (((n + 1 : ℕ) : ℝ) - k - 1) * (((n + 1 : ℕ) : ℝ) - k - 2) := by
    push_cast
    have : 0 < (n : ℝ) + 1 - k - 1 := by linarith
    have : 0 < (n : ℝ) + 1 - k - 2 := by linarith
    positivity
  unfold vYU
  apply mul_lt_mul_of_pos_right _ (by norm_num : (0 : ℝ) < 56 / 25)
  rw [div_lt_div_iff₀ hd2 hd1]
  set w : ℝ := (k : ℝ) - 2
  set d : ℝ := (n : ℝ) - 10 * (k : ℝ)
  have hw : 0 ≤ w := by linarith
  have hd : 0 ≤ d := by linarith
  have hk_eq : (k : ℝ) = w + 2 := by ring
  have hn_eq : (n : ℝ) = 10 * (w + 2) + d := by ring
  have hdiff :
      (((k : ℝ) - 1) * ((n : ℝ) - 2 * k)) *
        ((((n + 1 : ℕ) : ℝ) - k - 1) * (((n + 1 : ℕ) : ℝ) - k - 2)) -
      (((k : ℝ) - 1) * (((n + 1 : ℕ) : ℝ) - 2 * k)) *
        (((n : ℝ) - k - 1) * ((n : ℝ) - k - 2)) =
      63 * w ^ 3 + 16 * w ^ 2 * d + 326 * w ^ 2 + w * d ^ 2 + 49 * w * d + 535 * w +
        d ^ 2 + 33 * d + 272 := by
    push_cast; rw [hn_eq, hk_eq]; ring
  have hpos : 0 < 63 * w ^ 3 + 16 * w ^ 2 * d + 326 * w ^ 2 + w * d ^ 2 + 49 * w * d + 535 * w +
      d ^ 2 + 33 * d + 272 := by positivity
  linarith

/-- Non-strict monotonicity of `v_YU(n, k)` in `n ≥ 10k` for `k ≥ 2`. -/
lemma vYU_anti_n {n₁ n₂ k : ℕ} (hk : 2 ≤ k) (hn₁ : 10 * k ≤ n₁) (hle : n₁ ≤ n₂) :
    vYU n₂ k ≤ vYU n₁ k := by
  induction hle with
  | refl => exact le_refl _
  | @step n hge ih =>
      exact le_trans (le_of_lt (vYU_strictAnti_n hk (le_trans hn₁ hge))) ih

/-- Uniform variance upper bound for Regime A (`k ≥ 80`, `n ≥ 10k`):
`v_YU(n, k) ≤ 5531 / 25000`. -/
theorem vYU_le_5531_of_k_ge_80 {n k : ℕ} (hk : 80 ≤ k) (hn : 10 * k ≤ n) :
    vYU n k ≤ 5531 / 25000 := by
  have hmono : vYU n k ≤ vYU (10 * k) k := vYU_anti_n (by omega) (le_refl _) hn
  suffices h : vYU (10 * k) k ≤ 5531 / 25000 from le_trans hmono h
  have hkR : (80 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hden : 0 < (((10 * k : ℕ) : ℝ) - k - 1) * (((10 * k : ℕ) : ℝ) - k - 2) := by
    push_cast
    have : 0 < 10 * (k : ℝ) - k - 1 := by linarith
    have : 0 < 10 * (k : ℝ) - k - 2 := by linarith
    positivity
  unfold vYU
  rw [div_mul_eq_mul_div, div_le_iff₀ hden]
  set w : ℝ := (k : ℝ) - 80
  have hw : 0 ≤ w := by linarith
  have hk_eq : (k : ℝ) = w + 80 := by ring
  have hdiff :
      (5531 / 25000 : ℝ) * ((((10 * k : ℕ) : ℝ) - k - 1) * (((10 * k : ℕ) : ℝ) - k - 2)) -
      (((k : ℝ) - 1) * (((10 * k : ℕ) : ℝ) - 2 * k)) * (56 / 25) =
      (1 / 25000 : ℝ) * (11 * w ^ 2 + 300423 * w + 23974502) := by
    push_cast; rw [hk_eq]; ring
  have hpos : 0 ≤ (1 / 25000 : ℝ) * (11 * w ^ 2 + 300423 * w + 23974502) := by positivity
  linarith

/-- **Lemma 7(1) (Cantelli Degree Bound):**
In the heavy-positive regime (`|V| = n - 1`, `∑_{i ∈ V} x_i = -1`, `∑_{i ∈ V} x_i^2 ≤ 56 / 25`),
for every `U ∈ V.powersetCard k` with `∑_{i ∈ U} x_i < M := α (n - k - 1)/(k - 1) - 1`,
`deg_{B_-}(U) ≤ (vYU n k / (vYU n k + (1 - α)^2)) · C(n - k - 1, k - 1)`. -/
theorem cantelli_deg_bound {α : Type*} [DecidableEq α]
    {n k : ℕ} (hk : 2 ≤ k) (hn : 10 * k ≤ n)
    {V : Finset α} (hVcard : V.card = n - 1) (x : α → ℝ)
    (hVsum : ∑ i ∈ V, x i = -1) (hVsq : ∑ i ∈ V, (x i) ^ 2 ≤ 56 / 25)
    {al : ℝ} (hal1 : al < 1)
    {U : Finset α} (hU : U ∈ V.powersetCard k)
    (hSU : ∑ i ∈ U, x i < al * (((n : ℝ) - k - 1) / ((k : ℝ) - 1)) - 1) :
    let B_minus := (V.powersetCard (k - 1)).filter (fun T => 1 + ∑ i ∈ T, x i < 0)
    ((B_minus.filter (fun T => Disjoint T U)).card : ℝ) ≤
      (vYU n k / (vYU n k + (1 - al) ^ 2)) * (Nat.choose (n - k - 1) (k - 1) : ℝ) := by
  intro B_minus
  have hU' := Finset.mem_powersetCard.mp hU
  let W := V \ U
  have hWcard : W.card = n - k - 1 := by
    rw [Finset.card_sdiff_of_subset hU'.1, hVcard, hU'.2]; omega
  have hWsum : ∑ i ∈ W, x i = -1 - ∑ i ∈ U, x i := by
    have := Finset.sum_sdiff hU'.1 (f := x)
    linarith
  have hWsq : ∑ i ∈ W, (x i) ^ 2 ≤ 56 / 25 :=
    le_trans (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset (fun _ _ _ => sq_nonneg _)) hVsq
  let Ω := W.powersetCard (k - 1)
  have hΩcard : Ω.card = Nat.choose (n - k - 1) (k - 1) := by
    rw [Finset.card_powersetCard, hWcard]
  have hCpos_nat : 0 < Nat.choose (n - k - 1) (k - 1) := Nat.choose_pos (by omega)
  have hΩne : Ω.Nonempty := Finset.card_pos.mp (by rw [hΩcard]; exact hCpos_nat)
  have hCpos : (0 : ℝ) < (Nat.choose (n - k - 1) (k - 1) : ℝ) := by exact_mod_cast hCpos_nat
  have hWcardR : (W.card : ℝ) = (n : ℝ) - k - 1 := by
    rw [hWcard, Nat.cast_sub (by omega : 1 ≤ n - k), Nat.cast_sub (by omega : k ≤ n), Nat.cast_one]
  have hk1R : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
  have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hnR : 10 * (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  let Y : Finset α → ℝ := fun T => ∑ i ∈ T, x i
  have hmean : (∑ T ∈ Ω, Y T) / (Ω.card : ℝ) =
      (((k : ℝ) - 1) / ((n : ℝ) - k - 1)) * (-1 - ∑ i ∈ U, x i) := by
    have hm1 := subsetSum_moment_1 W (k - 1) (by omega) x
    rw [hΩcard]
    change (∑ T ∈ W.powersetCard (k - 1), ∑ i ∈ T, x i) / (Nat.choose (n - k - 1) (k - 1) : ℝ) = _
    rw [hm1, hWcard, hWsum, hk1R]
    have hcast : ((n - k - 1 : ℕ) : ℝ) = (n : ℝ) - k - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ n - k), Nat.cast_sub (by omega : k ≤ n), Nat.cast_one]
    rw [hcast]
    field_simp [ne_of_gt hCpos]
  have hμ_lb : 1 - al ≤ (∑ T ∈ Ω, Y T) / (Ω.card : ℝ) - (-1) := by
    rw [hmean]
    have hnk1 : 0 < (n : ℝ) - k - 1 := by linarith
    have hk1 : 0 < (k : ℝ) - 1 := by linarith
    have h1 : -al < (((k : ℝ) - 1) / ((n : ℝ) - k - 1)) * (-1 - ∑ i ∈ U, x i) := by
      have hmul := mul_lt_mul_of_pos_left hSU (div_pos hk1 hnk1)
      have hrew : ((k : ℝ) - 1) / ((n : ℝ) - k - 1) *
          (al * (((n : ℝ) - k - 1) / ((k : ℝ) - 1)) - 1) =
          al - ((k : ℝ) - 1) / ((n : ℝ) - k - 1) := by
        field_simp [ne_of_gt hnk1, ne_of_gt hk1]
      rw [hrew] at hmul
      linarith
    linarith
  have hvar_ub : (∑ T ∈ Ω, (Y T - (∑ T' ∈ Ω, Y T') / (Ω.card : ℝ)) ^ 2) / (Ω.card : ℝ) ≤ vYU n k := by
    have hv := subsetSum_variance_le W (k - 1) (by omega) (by omega) x
    dsimp only at hv
    have hμ_match : (((k - 1 : ℕ) : ℝ) / (W.card : ℝ)) * ∑ i ∈ W, x i =
        (∑ T' ∈ Ω, Y T') / (Ω.card : ℝ) := by
      rw [hmean, hWcardR, hk1R, hWsum]
    rw [hμ_match] at hv
    have hdiv : (∑ T ∈ Ω, (Y T - (∑ T' ∈ Ω, Y T') / (Ω.card : ℝ)) ^ 2) / (Ω.card : ℝ) ≤
        m2Coeff (n - k - 1) (k - 1) * ∑ i ∈ W, (x i) ^ 2 := by
      have hΩpos : (0 : ℝ) < (Ω.card : ℝ) := by rw [hΩcard]; exact hCpos
      rw [div_le_iff₀ hΩpos]
      conv_rhs => rw [hΩcard]
      rw [hWcard] at hv
      linarith
    have hm2_eq : m2Coeff (n - k - 1) (k - 1) * (56 / 25) = vYU n k := by
      unfold m2Coeff vYU
      have hcast : ((n - k - 1 : ℕ) : ℝ) = (n : ℝ) - k - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ n - k), Nat.cast_sub (by omega : k ≤ n), Nat.cast_one]
      rw [hcast, hk1R]
      have hsub : ((n : ℝ) - k - 1) - 1 = (n : ℝ) - k - 2 := by ring
      rw [hsub]
      have h1 : (n : ℝ) - k - 1 ≠ 0 := by linarith
      have h2 : (n : ℝ) - k - 2 ≠ 0 := by linarith
      field_simp [h1, h2]
      ring
    have hm2_nn : 0 ≤ m2Coeff (n - k - 1) (k - 1) := by
      unfold m2Coeff
      have hcast : ((n - k - 1 : ℕ) : ℝ) = (n : ℝ) - k - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ n - k), Nat.cast_sub (by omega : k ≤ n), Nat.cast_one]
      rw [hcast, hk1R]
      have hsub : ((n : ℝ) - k - 1) - 1 = (n : ℝ) - k - 2 := by ring
      rw [hsub]
      have : 0 < (n : ℝ) - k - 1 := by linarith
      have : 0 < (n : ℝ) - k - 2 := by linarith
      have : 0 ≤ (n : ℝ) - k - 1 - ((k : ℝ) - 1) := by linarith
      have : 0 < (k : ℝ) - 1 := by linarith
      positivity
    exact le_trans hdiv (by rw [← hm2_eq]; exact mul_le_mul_of_nonneg_left hWsq hm2_nn)
  have hcant := cantelli_lt_bound hΩne Y (-1) (1 - al) (vYU n k) (by linarith) hμ_lb hvar_ub
  -- Identify B_minus.filter (Disjoint · U) with Ω.filter (Y · < -1)
  have hflt_eq : B_minus.filter (fun T => Disjoint T U) = Ω.filter (fun T => Y T < -1) := by
    ext T
    simp only [B_minus, Ω, W, Y, Finset.mem_filter, Finset.mem_powersetCard]
    constructor
    · rintro ⟨⟨⟨hTV, hTc⟩, hsum⟩, hdisj⟩
      refine ⟨⟨?_, hTc⟩, by linarith⟩
      intro a ha
      exact Finset.mem_sdiff.mpr ⟨hTV ha, Finset.disjoint_left.mp hdisj ha⟩
    · rintro ⟨⟨hTW, hTc⟩, hsum⟩
      refine ⟨⟨⟨hTW.trans Finset.sdiff_subset, hTc⟩, by linarith⟩, ?_⟩
      rw [Finset.disjoint_left]
      intro a ha
      exact (Finset.mem_sdiff.mp (hTW ha)).2
  rw [hflt_eq]
  rw [hΩcard, div_le_iff₀ hCpos] at hcant
  exact hcant

/-- **Lemma 7(2a):** If `k * (56 / 25) < M^2`, then `A(M) = ∅`. -/
lemma tail_empty_of_kE_lt_sq {α : Type*} [DecidableEq α]
    {V : Finset α} {k : ℕ} (x : α → ℝ) (hVsq : ∑ i ∈ V, (x i) ^ 2 ≤ 56 / 25)
    {M : ℝ} (hM : 0 < M) (hkE : (k : ℝ) * (56 / 25) < M ^ 2) :
    ((V.powersetCard k).filter (fun U => M ≤ ∑ i ∈ U, x i)).card = 0 := by
  apply Finset.card_eq_zero.mpr
  rw [Finset.filter_eq_empty_iff]
  intro U hU hMU
  have hU' := Finset.mem_powersetCard.mp hU
  have hcs := finset_sq_sum_le_card_mul_sum_sq U x
  rw [hU'.2] at hcs
  have hUsq : ∑ i ∈ U, (x i) ^ 2 ≤ 56 / 25 :=
    le_trans (Finset.sum_le_sum_of_subset_of_nonneg hU'.1 (fun _ _ _ => sq_nonneg _)) hVsq
  have hMsq : M ^ 2 ≤ (∑ i ∈ U, x i) ^ 2 := by nlinarith
  have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  nlinarith

/-- **Lemma 7(2b) (Down-Up Threshold Tail Bound):**
In the heavy-positive regime (`|V| = m = n - 1`, `∑_{i ∈ V} x_i = -1`, `∑_{i ∈ V} x_i^2 ≤ 56 / 25`),
for any `1 ≤ s ≤ k - 1`, `M > 0`, assuming `μ_min > 0`, `p_stay > k / (n - k)`,
and `μ(G_+) < k / (n - k)`:
`|A(M)| ≤ (λ_1 / (p_stay - k / (n - k)))^2 · |G_+|`. -/
theorem downUp_tail_bound {α : Type*} [DecidableEq α]
    {n k s : ℕ} (hk : 2 ≤ k) (hn : 10 * k ≤ n) (hs1 : 1 ≤ s) (hsk : s ≤ k - 1)
    {V : Finset α} (hVcard : V.card = n - 1) (x : α → ℝ)
    (hVsum : ∑ i ∈ V, x i = -1) (hVsq : ∑ i ∈ V, (x i) ^ 2 ≤ 56 / 25)
    {M : ℝ} (_hM : 0 < M) :
    let m : ℝ := (n : ℝ) - 1
    let G_plus := (V.powersetCard k).filter (fun U => 0 ≤ ∑ i ∈ U, x i)
    let A_M := G_plus.filter (fun U => M ≤ ∑ i ∈ U, x i)
    let mu_min : ℝ := ((m - k) / (m - s)) * ((s : ℝ) / k) * M - ((k : ℝ) - s) / (m - s)
    let b1 : ℝ := ((m - k) / (m - s)) ^ 2 * ((s : ℝ) * ((k : ℝ) - s)) / ((k : ℝ) * ((k : ℝ) - 1))
    let b2 : ℝ := (((k : ℝ) - s) * (m - k)) / ((m - s) * (m - s - 1))
    let v_up : ℝ := max b2 (b1 + (1 - (s : ℝ) / k) * b2) * (56 / 25)
    let p_stay : ℝ := mu_min ^ 2 / (mu_min ^ 2 + v_up)
    let lam1 : ℝ := ((s : ℝ) * (m - k)) / ((k : ℝ) * (m - s))
    0 < mu_min →
    (k : ℝ) / ((n : ℝ) - k) < p_stay →
    (G_plus.card : ℝ) / (Nat.choose (n - 1) k : ℝ) < (k : ℝ) / ((n : ℝ) - k) →
    (A_M.card : ℝ) ≤ (lam1 / (p_stay - (k : ℝ) / ((n : ℝ) - k))) ^ 2 * (G_plus.card : ℝ) := by
  intro m G_plus A_M mu_min b1 b2 v_up p_stay lam1 hmu_pos hp_gt hmuG_lt
  by_cases hA_empty : A_M.card = 0
  · rw [hA_empty, Nat.cast_zero]
    exact mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
  have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hnR : 10 * (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hs1R : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs1
  have hskR : (s : ℝ) ≤ (k : ℝ) - 1 := by
    have := (Nat.cast_le (α := ℝ)).mpr hsk
    rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one] at this; exact this
  have hVcardR : (V.card : ℝ) = m := by
    rw [hVcard, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  have hms_pos : 0 < m - s := by simp only [m]; linarith
  have hms1_pos : 0 < m - s - 1 := by simp only [m]; linarith
  have hmk_pos : 0 < m - k := by simp only [m]; linarith
  have hks_pos : 0 < (k : ℝ) - s := by linarith
  have hk1_pos : 0 < (k : ℝ) - 1 := by linarith
  have hCk_pos : (0 : ℝ) < (Nat.choose (n - 1) k : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : k ≤ n - 1)
  have hA_sub_G : A_M ⊆ G_plus := Finset.filter_subset _ _
  have hG_sub_V : G_plus ⊆ V.powersetCard k := Finset.filter_subset _ _
  have hA_sub_V : A_M ⊆ V.powersetCard k := hA_sub_G.trans hG_sub_V
  -- Step 1: For every U ∈ A_M, show (U_{s → k} D_{k → s} 1_{G_+})(U) ≥ p_stay
  have hstay : ∀ U ∈ A_M, p_stay ≤ upOp s k (downOp V k s (indSet G_plus)) U := by
    intro U hU
    have hUG : U ∈ G_plus := (Finset.mem_filter.mp hU).1
    have hSUM : M ≤ ∑ i ∈ U, x i := (Finset.mem_filter.mp hU).2
    have hUpc : U ∈ V.powersetCard k := (Finset.mem_filter.mp hUG).1
    have hU' := Finset.mem_powersetCard.mp hUpc
    let Ω_U := (U.powersetCard s).sigma (fun S => (V \ S).powersetCard (k - s))
    have hCks_pos : (0 : ℝ) < (Nat.choose k s : ℝ) := by exact_mod_cast Nat.choose_pos (by omega : s ≤ k)
    have hCms_pos : (0 : ℝ) < (Nat.choose (n - 1 - s) (k - s) : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega : k - s ≤ n - 1 - s)
    have hΩcard : Ω_U.card = Nat.choose k s * Nat.choose (n - 1 - s) (k - s) := by
      rw [Finset.card_sigma]
      have hinner : ∀ S ∈ U.powersetCard s, ((V \ S).powersetCard (k - s)).card =
          Nat.choose (n - 1 - s) (k - s) := by
        intro S hS
        have hS' := Finset.mem_powersetCard.mp hS
        rw [Finset.card_powersetCard, Finset.card_sdiff_of_subset (hS'.1.trans hU'.1), hVcard, hS'.2]
      rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul, Finset.card_powersetCard, hU'.2]
    have hΩpos : 0 < Ω_U.card := by
      rw [hΩcard]; exact Nat.mul_pos (Nat.choose_pos (by omega)) (Nat.choose_pos (by omega))
    have hΩne : Ω_U.Nonempty := Finset.card_pos.mp hΩpos
    let Z : (S : Finset α) × Finset α → ℝ := fun p => (∑ i ∈ p.1, x i) + (∑ i ∈ p.2, x i)
    -- Conditional mean μ_S for fixed S ∈ U.powersetCard s
    let μS : Finset α → ℝ := fun S => ((m - k) / (m - s)) * (∑ i ∈ S, x i) - ((k : ℝ) - s) / (m - s)
    have hcond_mean : ∀ S ∈ U.powersetCard s,
        ∑ W' ∈ (V \ S).powersetCard (k - s), Z ⟨S, W'⟩ =
          (Nat.choose (n - 1 - s) (k - s) : ℝ) * μS S := by
      intro S hS
      have hS' := Finset.mem_powersetCard.mp hS
      have hSV : S ⊆ V := hS'.1.trans hU'.1
      have hVScard : (V \ S).card = n - 1 - s := by
        rw [Finset.card_sdiff_of_subset hSV, hVcard, hS'.2]
      have hVSsum : ∑ i ∈ V \ S, x i = -1 - ∑ i ∈ S, x i := by
        have := Finset.sum_sdiff hSV (f := x); linarith
      simp only [Z, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
        Finset.card_powersetCard, hVScard]
      rw [subsetSum_moment_1 (V \ S) (k - s) (by omega) x, hVScard, hVSsum]
      have hcast1 : ((n - 1 - s : ℕ) : ℝ) = m - s := by
        rw [Nat.cast_sub (by omega : s ≤ n - 1), Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
      have hcast2 : ((k - s : ℕ) : ℝ) = (k : ℝ) - s := by
        rw [Nat.cast_sub (by omega : s ≤ k)]
      rw [hcast1, hcast2]
      simp only [μS]
      field_simp [ne_of_gt hms_pos]
      ring
    -- Total mean μ_U = ((m - k)/(m - s)) * (s / k) * S_U - (k - s)/(m - s) ≥ mu_min
    let μU : ℝ := ((m - k) / (m - s)) * ((s : ℝ) / k) * (∑ i ∈ U, x i) - ((k : ℝ) - s) / (m - s)
    have hmean_U : (∑ p ∈ Ω_U, Z p) / (Ω_U.card : ℝ) = μU := by
      rw [Finset.sum_sigma, Finset.sum_congr rfl hcond_mean, ← Finset.mul_sum, hΩcard, Nat.cast_mul]
      have hsum_μS : ∑ S ∈ U.powersetCard s, μS S = (Nat.choose k s : ℝ) * μU := by
        simp only [μS, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul,
          Finset.card_powersetCard, hU'.2]
        rw [subsetSum_moment_1 U s (by omega) x, hU'.2]
        simp only [μU]; ring
      rw [hsum_μS]
      field_simp [ne_of_gt hCks_pos, ne_of_gt hCms_pos]
    have hμU_ge : mu_min ≤ μU := by
      simp only [mu_min, μU]
      have hfac : 0 ≤ ((m - k) / (m - s)) * ((s : ℝ) / k) := by positivity
      nlinarith
    have hμU_pos : 0 < (∑ p ∈ Ω_U, Z p) / (Ω_U.card : ℝ) := by rw [hmean_U]; linarith
    -- Law of Total Variance on Ω_U
    have hLTV : ∑ p ∈ Ω_U, (Z p - μU) ^ 2 =
        (∑ S ∈ U.powersetCard s, ∑ W' ∈ (V \ S).powersetCard (k - s), (Z ⟨S, W'⟩ - μS S) ^ 2) +
        (Nat.choose (n - 1 - s) (k - s) : ℝ) * ∑ S ∈ U.powersetCard s, (μS S - μU) ^ 2 := by
      rw [Finset.sum_sigma, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun S hS => ?_)
      have hS' := Finset.mem_powersetCard.mp hS
      have hVScard : (V \ S).card = n - 1 - s := by
        rw [Finset.card_sdiff_of_subset (hS'.1.trans hU'.1), hVcard, hS'.2]
      have hpt : ∀ W' ∈ (V \ S).powersetCard (k - s),
          (Z ⟨S, W'⟩ - μU) ^ 2 = (Z ⟨S, W'⟩ - μS S) ^ 2 +
            2 * (μS S - μU) * (Z ⟨S, W'⟩ - μS S) + (μS S - μU) ^ 2 := fun _ _ => by ring
      rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum, Finset.sum_sub_distrib, hcond_mean S hS, Finset.sum_const, nsmul_eq_mul,
        Finset.card_powersetCard, hVScard, sub_self, mul_zero, add_zero, Finset.sum_const,
        nsmul_eq_mul, Finset.card_powersetCard, hVScard]
    -- Bound within-S variance (first term) and between-S variance (second term)
    let EU : ℝ := ∑ i ∈ U, (x i) ^ 2
    have hEU_nn : 0 ≤ EU := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    have hEU_le : EU ≤ 56 / 25 :=
      le_trans (Finset.sum_le_sum_of_subset_of_nonneg hU'.1 (fun _ _ _ => sq_nonneg _)) hVsq
    have hterm2 : ∑ S ∈ U.powersetCard s, (μS S - μU) ^ 2 ≤ (Nat.choose k s : ℝ) * (b1 * EU) := by
      have hpt : ∀ S ∈ U.powersetCard s, (μS S - μU) ^ 2 =
          ((m - k) / (m - s)) ^ 2 * (∑ i ∈ S, x i - ((s : ℝ) / (k : ℝ)) * ∑ i ∈ U, x i) ^ 2 := by
        intro S _; simp only [μS, μU]; ring
      rw [Finset.sum_congr rfl hpt, ← Finset.mul_sum]
      have hvU := subsetSum_variance_le U s (by omega) (by omega) x
      dsimp only at hvU
      rw [hU'.2] at hvU
      have hm2_eq : ((m - k) / (m - s)) ^ 2 * m2Coeff k s = b1 := by
        unfold m2Coeff b1; ring
      calc ((m - k) / (m - s)) ^ 2 * ∑ S ∈ U.powersetCard s, (∑ i ∈ S, x i - ((s : ℝ) / (k : ℝ)) * ∑ i ∈ U, x i) ^ 2
          ≤ ((m - k) / (m - s)) ^ 2 * ((Nat.choose k s : ℝ) * m2Coeff k s * EU) :=
            mul_le_mul_of_nonneg_left hvU (sq_nonneg _)
        _ = (Nat.choose k s : ℝ) * (b1 * EU) := by rw [← hm2_eq]; ring
    have hterm1 : ∑ S ∈ U.powersetCard s, ∑ W' ∈ (V \ S).powersetCard (k - s), (Z ⟨S, W'⟩ - μS S) ^ 2 ≤
        (Nat.choose (n - 1 - s) (k - s) : ℝ) * (Nat.choose k s : ℝ) * (b2 * (56 / 25 - ((s : ℝ) / k) * EU)) := by
      have hinner : ∀ S ∈ U.powersetCard s,
          ∑ W' ∈ (V \ S).powersetCard (k - s), (Z ⟨S, W'⟩ - μS S) ^ 2 ≤
            (Nat.choose (n - 1 - s) (k - s) : ℝ) * b2 * (56 / 25 - ∑ i ∈ S, (x i) ^ 2) := by
        intro S hS
        have hS' := Finset.mem_powersetCard.mp hS
        have hSV : S ⊆ V := hS'.1.trans hU'.1
        have hVScard : (V \ S).card = n - 1 - s := by
          rw [Finset.card_sdiff_of_subset hSV, hVcard, hS'.2]
        have hVSsum : ∑ i ∈ V \ S, x i = -1 - ∑ i ∈ S, x i := by
          have := Finset.sum_sdiff hSV (f := x); linarith
        have hVSsq : ∑ i ∈ V \ S, (x i) ^ 2 ≤ 56 / 25 - ∑ i ∈ S, (x i) ^ 2 := by
          have := Finset.sum_sdiff hSV (f := fun i => (x i) ^ 2); linarith
        have hcast1 : ((n - 1 - s : ℕ) : ℝ) = m - s := by
          rw [Nat.cast_sub (by omega : s ≤ n - 1), Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
        have hcast2 : ((k - s : ℕ) : ℝ) = (k : ℝ) - s := by
          rw [Nat.cast_sub (by omega : s ≤ k)]
        have hpt : ∀ W' ∈ (V \ S).powersetCard (k - s),
            (Z ⟨S, W'⟩ - μS S) ^ 2 =
            (∑ i ∈ W', x i - (((k - s : ℕ) : ℝ) / ((n - 1 - s : ℕ) : ℝ)) * ∑ i ∈ V \ S, x i) ^ 2 := by
          intro W' _
          rw [hVSsum, hcast1, hcast2]
          simp only [Z, μS]
          have hdif : (∑ i ∈ S, x i) + (∑ i ∈ W', x i) -
              ((m - k) / (m - s) * (∑ i ∈ S, x i) - ((k : ℝ) - s) / (m - s)) =
              (∑ i ∈ W', x i) - ((k : ℝ) - s) / (m - s) * (-1 - ∑ i ∈ S, x i) := by
            field_simp [ne_of_gt hms_pos]; ring
          rw [hdif]
        rw [Finset.sum_congr rfl hpt]
        have hvVS := subsetSum_variance_le (V \ S) (k - s) (by omega) (by omega) x
        dsimp only at hvVS
        rw [hVScard] at hvVS
        have hm2_eq : m2Coeff (n - 1 - s) (k - s) = b2 := by
          unfold m2Coeff b2
          rw [hcast1, hcast2]
          have h1 : m - s ≠ 0 := ne_of_gt hms_pos
          have h2 : m - s - 1 ≠ 0 := ne_of_gt hms1_pos
          field_simp [h1, h2]; ring
        rw [hm2_eq] at hvVS
        have hb2_nn : 0 ≤ b2 := by unfold b2; positivity
        exact le_trans hvVS (mul_le_mul_of_nonneg_left hVSsq (mul_nonneg (le_of_lt hCms_pos) hb2_nn))
      calc ∑ S ∈ U.powersetCard s, ∑ W' ∈ (V \ S).powersetCard (k - s), (Z ⟨S, W'⟩ - μS S) ^ 2
          ≤ ∑ S ∈ U.powersetCard s,
              (Nat.choose (n - 1 - s) (k - s) : ℝ) * b2 * (56 / 25 - ∑ i ∈ S, (x i) ^ 2) :=
            Finset.sum_le_sum hinner
        _ = (Nat.choose (n - 1 - s) (k - s) : ℝ) * b2 *
              ((Nat.choose k s : ℝ) * (56 / 25) - ((s : ℝ) / k) * (Nat.choose k s : ℝ) * EU) := by
            rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
              Finset.card_powersetCard, hU'.2, subsetSum_moment_1 U s (by omega) (fun i => (x i) ^ 2),
              hU'.2]
        _ = (Nat.choose (n - 1 - s) (k - s) : ℝ) * (Nat.choose k s : ℝ) *
              (b2 * (56 / 25 - ((s : ℝ) / k) * EU)) := by ring
    -- Combine into variance upper bound v_U ≤ v_up
    have hvar_ub : (∑ p ∈ Ω_U, (Z p - (∑ p' ∈ Ω_U, Z p') / (Ω_U.card : ℝ)) ^ 2) / (Ω_U.card : ℝ) ≤ v_up := by
      rw [hmean_U, hLTV, hΩcard, Nat.cast_mul, div_le_iff₀ (mul_pos hCks_pos hCms_pos)]
      have haff : b1 * EU + b2 * (56 / 25 - ((s : ℝ) / k) * EU) ≤ v_up := by
        simp only [v_up]
        set t : ℝ := EU / (56 / 25)
        have ht0 : 0 ≤ t := div_nonneg hEU_nn (by norm_num)
        have ht1 : t ≤ 1 := (div_le_one (by norm_num)).mpr hEU_le
        have hEU_eq : EU = t * (56 / 25) := by simp only [t]; ring
        have hrew : b1 * EU + b2 * (56 / 25 - ((s : ℝ) / k) * EU) =
            ((1 - t) * b2 + t * (b1 + (1 - (s : ℝ) / k) * b2)) * (56 / 25) := by
          rw [hEU_eq]; ring
        rw [hrew]
        have hm1 : b2 ≤ max b2 (b1 + (1 - (s : ℝ) / k) * b2) := le_max_left _ _
        have hm2 : b1 + (1 - (s : ℝ) / k) * b2 ≤ max b2 (b1 + (1 - (s : ℝ) / k) * b2) := le_max_right _ _
        have h1t : 0 ≤ 1 - t := by linarith
        have hbound : (1 - t) * b2 + t * (b1 + (1 - (s : ℝ) / k) * b2) ≤
            (1 - t) * max b2 (b1 + (1 - (s : ℝ) / k) * b2) +
            t * max b2 (b1 + (1 - (s : ℝ) / k) * b2) :=
          add_le_add (mul_le_mul_of_nonneg_left hm1 h1t) (mul_le_mul_of_nonneg_left hm2 ht0)
        have hbound2 : (1 - t) * b2 + t * (b1 + (1 - (s : ℝ) / k) * b2) ≤
            max b2 (b1 + (1 - (s : ℝ) / k) * b2) := by linarith
        exact mul_le_mul_of_nonneg_right hbound2 (by norm_num)
      have htot : (∑ S ∈ U.powersetCard s, ∑ W' ∈ (V \ S).powersetCard (k - s), (Z ⟨S, W'⟩ - μS S) ^ 2) +
          (Nat.choose (n - 1 - s) (k - s) : ℝ) * ∑ S ∈ U.powersetCard s, (μS S - μU) ^ 2 ≤
          (Nat.choose k s : ℝ) * (Nat.choose (n - 1 - s) (k - s) : ℝ) *
            (b1 * EU + b2 * (56 / 25 - ((s : ℝ) / k) * EU)) := by
        have h2 := mul_le_mul_of_nonneg_left hterm2 (le_of_lt hCms_pos)
        linarith
      calc _ ≤ (Nat.choose k s : ℝ) * (Nat.choose (n - 1 - s) (k - s) : ℝ) *
              (b1 * EU + b2 * (56 / 25 - ((s : ℝ) / k) * EU)) := htot
        _ ≤ (Nat.choose k s : ℝ) * (Nat.choose (n - 1 - s) (k - s) : ℝ) * v_up :=
            mul_le_mul_of_nonneg_left haff (mul_nonneg (le_of_lt hCks_pos) (le_of_lt hCms_pos))
        _ = v_up * ((Nat.choose k s : ℝ) * (Nat.choose (n - 1 - s) (k - s) : ℝ)) := mul_comm _ _
    -- Apply Cantelli on Ω_U
    have hcant := cantelli_nonneg hΩne Z hμU_pos
    dsimp only at hcant
    have hv_nn : 0 ≤ (∑ p ∈ Ω_U, (Z p - (∑ p' ∈ Ω_U, Z p') / (Ω_U.card : ℝ)) ^ 2) / (Ω_U.card : ℝ) :=
      div_nonneg (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (Nat.cast_nonneg _)
    have hp_le : p_stay ≤ ((Ω_U.filter (fun p => 0 ≤ Z p)).card : ℝ) / (Ω_U.card : ℝ) := by
      have hμ_ge' : mu_min ≤ (∑ p ∈ Ω_U, Z p) / (Ω_U.card : ℝ) := by rw [hmean_U]; exact hμU_ge
      have hmono := cantelli_lower_mono hmu_pos hμ_ge' hv_nn hvar_ub
      exact le_trans hmono hcant
    -- Identify ((Ω_U.filter (0 ≤ Z)).card : ℝ) / Ω_U.card with (U_{s → k} D_{k → s} 1_{G_+})(U)
    have hident : ((Ω_U.filter (fun p => 0 ≤ Z p)).card : ℝ) / (Ω_U.card : ℝ) =
        upOp s k (downOp V k s (indSet G_plus)) U := by
      unfold upOp downOp
      rw [hVcard, ← sum_div_const, div_div, hΩcard, Nat.cast_mul, mul_comm (Nat.choose k s : ℝ)]
      congr 1
      have hcard_eq : (Ω_U.filter (fun p => 0 ≤ Z p)).card =
          ∑ S ∈ U.powersetCard s,
            (((V.powersetCard k).filter (fun U' => S ⊆ U')).filter (fun U' => U' ∈ G_plus)).card := by
        rw [Finset.card_filter, Finset.sum_sigma]
        refine Finset.sum_congr rfl (fun S hS => ?_)
        have hS' := Finset.mem_powersetCard.mp hS
        have hSV : S ⊆ V := hS'.1.trans hU'.1
        rw [← Finset.card_filter]
        refine Finset.card_bij (fun W' _ => S ∪ W') ?_ ?_ ?_
        · intro W' hW'
          simp only [Finset.mem_filter, Finset.mem_powersetCard, G_plus, Z] at hW' ⊢
          rcases hW' with ⟨⟨hW'sub, hW'card⟩, hZnn⟩
          have hdisj : Disjoint S W' := by
            rw [Finset.disjoint_right]; intro a ha; exact (Finset.mem_sdiff.mp (hW'sub ha)).2
          have hSUsub : S ∪ W' ⊆ V := Finset.union_subset hSV (hW'sub.trans Finset.sdiff_subset)
          have hSUcard : (S ∪ W').card = k := by
            rw [Finset.card_union_of_disjoint hdisj, hS'.2, hW'card]; omega
          have hSUsum : 0 ≤ ∑ i ∈ S ∪ W', x i := by
            rw [Finset.sum_union hdisj]; exact hZnn
          exact ⟨⟨⟨hSUsub, hSUcard⟩, Finset.subset_union_left⟩, ⟨⟨hSUsub, hSUcard⟩, hSUsum⟩⟩
        · intro W₁ hW₁ W₂ hW₂ hEq
          have h1 : Disjoint S W₁ := by
            rw [Finset.disjoint_right]; intro a ha
            exact (Finset.mem_sdiff.mp ((Finset.mem_powersetCard.mp (Finset.mem_filter.mp hW₁).1).1 ha)).2
          have h2 : Disjoint S W₂ := by
            rw [Finset.disjoint_right]; intro a ha
            exact (Finset.mem_sdiff.mp ((Finset.mem_powersetCard.mp (Finset.mem_filter.mp hW₂).1).1 ha)).2
          rw [← Finset.union_sdiff_cancel_left h1, ← Finset.union_sdiff_cancel_left h2, hEq]
        · intro U' hU'
          simp only [Finset.mem_filter, Finset.mem_powersetCard, G_plus] at hU'
          rcases hU' with ⟨⟨⟨hU'V, hU'c⟩, hSU'⟩, ⟨_, hU'sum⟩⟩
          refine ⟨U' \ S, ?_, Finset.union_sdiff_of_subset hSU'⟩
          simp only [Finset.mem_filter, Finset.mem_powersetCard, Z]
          refine ⟨⟨Finset.sdiff_subset_sdiff hU'V (Finset.Subset.refl S), ?_⟩, ?_⟩
          · rw [Finset.card_sdiff_of_subset hSU', hU'c, hS'.2]
          · have hsplit := Finset.sum_sdiff hSU' (f := x)
            linarith
      have hsum_ind : ∑ S ∈ U.powersetCard s,
          ∑ U' ∈ (V.powersetCard k).filter (fun U' => S ⊆ U'), indSet G_plus U' =
          ∑ S ∈ U.powersetCard s,
            ((((V.powersetCard k).filter (fun U' => S ⊆ U')).filter (fun U' => U' ∈ G_plus)).card : ℝ) := by
        refine Finset.sum_congr rfl (fun S _ => ?_)
        unfold indSet
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [hsum_ind, ← Nat.cast_sum, hcard_eq]
    rw [← hident]
    exact hp_le
  -- Step 2: Average over U ∈ V.powersetCard k and apply Expander Mixing (Lemma 6(3))
  let μA : ℝ := (A_M.card : ℝ) / (Nat.choose (n - 1) k : ℝ)
  let μG : ℝ := (G_plus.card : ℝ) / (Nat.choose (n - 1) k : ℝ)
  have hμA_pos : 0 < μA := div_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hA_empty)) hCk_pos
  have hG_pos_nat : 0 < G_plus.card :=
    lt_of_lt_of_le (Nat.pos_of_ne_zero hA_empty) (Finset.card_le_card hA_sub_G)
  have hμG_pos : 0 < μG := div_pos (Nat.cast_pos.mpr hG_pos_nat) hCk_pos
  have hlo : μA * p_stay ≤ innerJ V k (indSet A_M) (upOp s k (downOp V k s (indSet G_plus))) := by
    unfold innerJ
    rw [hVcard]
    simp only [μA]
    rw [div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ (le_of_lt hCk_pos)
    have hsum_A : (A_M.card : ℝ) * p_stay = ∑ _U ∈ A_M, p_stay := by
      rw [Finset.sum_const, nsmul_eq_mul]
    rw [hsum_A]
    have hle1 : ∑ _U ∈ A_M, p_stay ≤ ∑ U ∈ A_M, upOp s k (downOp V k s (indSet G_plus)) U :=
      Finset.sum_le_sum hstay
    have heq2 : ∑ U ∈ A_M, upOp s k (downOp V k s (indSet G_plus)) U =
        ∑ U ∈ V.powersetCard k, indSet A_M U * upOp s k (downOp V k s (indSet G_plus)) U := by
      rw [← Finset.sum_subset hA_sub_V (fun U _ hnot => by simp [indSet, hnot])]
      refine Finset.sum_congr rfl (fun U hU => by simp [indSet, hU])
    rw [heq2] at hle1
    exact hle1
  have hem := expander_mixing_downUp V hs1 (by omega) (by rw [hVcard]; omega) hA_sub_V hG_sub_V
  dsimp only at hem
  rw [hVcard] at hem
  have hlam_eq : ((s : ℝ) * (((n - 1 : ℕ) : ℝ) - k)) / ((k : ℝ) * (((n - 1 : ℕ) : ℝ) - s)) = lam1 := by
    have hcast : ((n - 1 : ℕ) : ℝ) = m := by rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    rw [hcast]
  rw [hlam_eq] at hem
  have hcomb : μA * p_stay ≤ μA * μG + lam1 * Real.sqrt (μA * μG) := le_trans hlo hem
  have hgap_pos : 0 < p_stay - (k : ℝ) / ((n : ℝ) - k) := by linarith
  have hgap_le : μA * (p_stay - (k : ℝ) / ((n : ℝ) - k)) ≤ lam1 * Real.sqrt (μA * μG) := by
    have hmu_prod : μA * μG ≤ μA * ((k : ℝ) / ((n : ℝ) - k)) :=
      mul_le_mul_of_nonneg_left (le_of_lt hmuG_lt) (le_of_lt hμA_pos)
    linarith
  have hsq : (μA * (p_stay - (k : ℝ) / ((n : ℝ) - k))) ^ 2 ≤ (lam1 * Real.sqrt (μA * μG)) ^ 2 := by
    have h1 : 0 ≤ μA * (p_stay - (k : ℝ) / ((n : ℝ) - k)) := mul_nonneg (le_of_lt hμA_pos) (le_of_lt hgap_pos)
    rw [sq, sq]
    exact mul_le_mul hgap_le hgap_le h1 (le_trans h1 hgap_le)
  rw [mul_pow, mul_pow, Real.sq_sqrt (mul_nonneg (le_of_lt hμA_pos) (le_of_lt hμG_pos))] at hsq
  have hμ_ratio : μA ≤ (lam1 / (p_stay - (k : ℝ) / ((n : ℝ) - k))) ^ 2 * μG := by
    have hden_pos : 0 < (p_stay - (k : ℝ) / ((n : ℝ) - k)) ^ 2 := sq_pos_of_pos hgap_pos
    rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ hden_pos]
    have hrew : μA * (μA * (p_stay - (k : ℝ) / ((n : ℝ) - k)) ^ 2) ≤
        μA * (lam1 ^ 2 * μG) := by linarith
    exact le_of_mul_le_mul_left hrew hμA_pos
  simp only [μA, μG] at hμ_ratio
  have hmul := mul_le_mul_of_nonneg_right hμ_ratio (le_of_lt hCk_pos)
  rwa [div_mul_cancel₀ _ (ne_of_gt hCk_pos), mul_div_assoc', div_mul_cancel₀ _ (ne_of_gt hCk_pos)] at hmul

/-! ## Section 4: 3-Layer Abel Double-Counting Closure -/

/-- **3-Layer Abel Summation Closure:**
In the heavy-positive regime (`|V| = n - 1`, `∑_{i ∈ V} x_i = -1`, `y i0 = 1`),
given monotonic degree bounds `0 ≤ d1 ≤ d2 ≤ d3 ≤ 1`, tail bounds `|A(Mj)| ≤ ej · |G_+|`,
a Weak MMS lower bound `c0_lb ≤ c0(n - k, k)`, and `d1 + (d2 - d1)*e1 + (d3 - d2)*e2 + (1 - d3)*e3 < c0_lb`,
concludes `|B_-| ≤ |G_+|`. -/
theorem abel_three_layer_closure {α : Type*} [DecidableEq α]
    {n k : ℕ} (hk : 2 ≤ k) (hn : 10 * k ≤ n)
    {V : Finset α} (hVcard : V.card = n - 1) (x : α → ℝ)
    (hVsum : ∑ i ∈ V, x i = -1)
    {M1 M2 M3 d1 d2 d3 e1 e2 e3 c0_lb : ℝ}
    (hM12 : M1 ≤ M2) (hM23 : M2 ≤ M3)
    (hd12 : d1 ≤ d2) (hd23 : d2 ≤ d3) (hd31 : d3 ≤ 1)
    (hc0_pos : 0 < c0_lb)
    (hc0_le : c0_lb ≤ c0 (n - k) k)
    (hdeg1 : ∀ U ∈ (V.powersetCard k).filter (fun U => 0 ≤ ∑ i ∈ U, x i),
      ∑ i ∈ U, x i < M1 →
      (((V.powersetCard (k - 1)).filter (fun T => 1 + ∑ i ∈ T, x i < 0)).filter
        (fun T => Disjoint T U)).card ≤ d1 * (Nat.choose (n - k - 1) (k - 1) : ℝ))
    (hdeg2 : ∀ U ∈ (V.powersetCard k).filter (fun U => 0 ≤ ∑ i ∈ U, x i),
      ∑ i ∈ U, x i < M2 →
      (((V.powersetCard (k - 1)).filter (fun T => 1 + ∑ i ∈ T, x i < 0)).filter
        (fun T => Disjoint T U)).card ≤ d2 * (Nat.choose (n - k - 1) (k - 1) : ℝ))
    (hdeg3 : ∀ U ∈ (V.powersetCard k).filter (fun U => 0 ≤ ∑ i ∈ U, x i),
      ∑ i ∈ U, x i < M3 →
      (((V.powersetCard (k - 1)).filter (fun T => 1 + ∑ i ∈ T, x i < 0)).filter
        (fun T => Disjoint T U)).card ≤ d3 * (Nat.choose (n - k - 1) (k - 1) : ℝ))
    (htail1 : ((((V.powersetCard k).filter (fun U => 0 ≤ ∑ i ∈ U, x i)).filter
        (fun U => M1 ≤ ∑ i ∈ U, x i)).card : ℝ) ≤
      e1 * (((V.powersetCard k).filter (fun U => 0 ≤ ∑ i ∈ U, x i)).card : ℝ))
    (htail2 : ((((V.powersetCard k).filter (fun U => 0 ≤ ∑ i ∈ U, x i)).filter
        (fun U => M2 ≤ ∑ i ∈ U, x i)).card : ℝ) ≤
      e2 * (((V.powersetCard k).filter (fun U => 0 ≤ ∑ i ∈ U, x i)).card : ℝ))
    (htail3 : ((((V.powersetCard k).filter (fun U => 0 ≤ ∑ i ∈ U, x i)).filter
        (fun U => M3 ≤ ∑ i ∈ U, x i)).card : ℝ) ≤
      e3 * (((V.powersetCard k).filter (fun U => 0 ≤ ∑ i ∈ U, x i)).card : ℝ))
    (hmargin : d1 + (d2 - d1) * e1 + (d3 - d2) * e2 + (1 - d3) * e3 < c0_lb) :
    ((V.powersetCard (k - 1)).filter (fun T => 1 + ∑ i ∈ T, x i < 0)).card ≤
    ((V.powersetCard k).filter (fun U => 0 ≤ ∑ i ∈ U, x i)).card := by
  let B_minus := (V.powersetCard (k - 1)).filter (fun T => 1 + ∑ i ∈ T, x i < 0)
  let G_plus := (V.powersetCard k).filter (fun U => 0 ≤ ∑ i ∈ U, x i)
  change B_minus.card ≤ G_plus.card
  by_cases hB0 : B_minus.card = 0
  · omega
  let P := (B_minus ×ˢ G_plus).filter (fun p => Disjoint p.1 p.2)
  let C : ℝ := (Nat.choose (n - k - 1) (k - 1) : ℝ)
  have hC_pos : 0 < C := by
    change (0 : ℝ) < (Nat.choose (n - k - 1) (k - 1) : ℝ)
    exact_mod_cast Nat.choose_pos (by omega : k - 1 ≤ n - k - 1)
  -- Lower bound on |P| via Weak MMS (Lemma 4)
  have hP_lo : c0_lb * (B_minus.card : ℝ) * C ≤ (P.card : ℝ) := by
    rw [disjoint_pairs_card_eq_sum_left, Nat.cast_sum]
    have hrow : ∀ T ∈ B_minus, c0_lb * C ≤ ((G_plus.filter (fun U => Disjoint T U)).card : ℝ) := by
      intro T hT
      have hT' := Finset.mem_filter.mp hT
      have hTpc := Finset.mem_powersetCard.mp hT'.1
      let W := V \ T
      have hWcard : W.card = n - k := by
        rw [Finset.card_sdiff_of_subset hTpc.1, hVcard, hTpc.2]; omega
      have hWsum : 0 ≤ ∑ i ∈ W, x i := by
        have hsplit := Finset.sum_sdiff hTpc.1 (f := x)
        linarith [hT'.2]
      have hwm := weak_mms_finset W k (by omega) (by omega) x hWsum
      rw [hWcard] at hwm
      have hsub : ((W.powersetCard k).filter (fun U => 0 ≤ ∑ i ∈ U, x i)) ⊆
          G_plus.filter (fun U => Disjoint T U) := by
        intro U hU
        simp only [G_plus, W, Finset.mem_filter, Finset.mem_powersetCard] at hU ⊢
        rcases hU with ⟨⟨hUsub, hUcard⟩, hUsum⟩
        refine ⟨⟨⟨hUsub.trans Finset.sdiff_subset, hUcard⟩, hUsum⟩, ?_⟩
        rw [Finset.disjoint_right]
        intro a haU haT
        exact (Finset.mem_sdiff.mp (hUsub haU)).2 haT
      have hcard_le : (nonnegSubsetCountOn W k x : ℝ) ≤
          ((G_plus.filter (fun U => Disjoint T U)).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
      exact le_trans (mul_le_mul_of_nonneg_right hc0_le (le_of_lt hC_pos)) (le_trans hwm hcard_le)
    calc c0_lb * (B_minus.card : ℝ) * C
        = ∑ _T ∈ B_minus, (c0_lb * C) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ ∑ T ∈ B_minus, ((G_plus.filter (fun U => Disjoint T U)).card : ℝ) :=
          Finset.sum_le_sum hrow
  -- Upper bound on |P| via 3-layer Abel summation
  let A1 := G_plus.filter (fun U => M1 ≤ ∑ i ∈ U, x i)
  let A2 := G_plus.filter (fun U => M2 ≤ ∑ i ∈ U, x i)
  let A3 := G_plus.filter (fun U => M3 ≤ ∑ i ∈ U, x i)
  have hP_hi : (P.card : ℝ) ≤
      (d1 + (d2 - d1) * e1 + (d3 - d2) * e2 + (1 - d3) * e3) * (G_plus.card : ℝ) * C := by
    rw [disjoint_pairs_card_eq_sum_right, Nat.cast_sum]
    have hpt : ∀ U ∈ G_plus, ((B_minus.filter (fun T => Disjoint T U)).card : ℝ) ≤
        (d1 + (if U ∈ A1 then d2 - d1 else 0) + (if U ∈ A2 then d3 - d2 else 0) +
          (if U ∈ A3 then 1 - d3 else 0)) * C := by
      intro U hU
      by_cases h1 : ∑ i ∈ U, x i < M1
      · have hn1 : U ∉ A1 := by simp only [A1, Finset.mem_filter]; intro ⟨_, h⟩; linarith
        have hn2 : U ∉ A2 := by simp only [A2, Finset.mem_filter]; intro ⟨_, h⟩; linarith
        have hn3 : U ∉ A3 := by simp only [A3, Finset.mem_filter]; intro ⟨_, h⟩; linarith
        simp only [hn1, hn2, hn3, ↓reduceIte, add_zero]
        exact hdeg1 U hU h1
      · push Not at h1
        have hm1 : U ∈ A1 := Finset.mem_filter.mpr ⟨hU, h1⟩
        by_cases h2 : ∑ i ∈ U, x i < M2
        · have hn2 : U ∉ A2 := by simp only [A2, Finset.mem_filter]; intro ⟨_, h⟩; linarith
          have hn3 : U ∉ A3 := by simp only [A3, Finset.mem_filter]; intro ⟨_, h⟩; linarith
          simp only [hm1, hn2, hn3, ↓reduceIte, add_zero]
          have hrew : d1 + (d2 - d1) = d2 := by ring
          rw [hrew]; exact hdeg2 U hU h2
        · push Not at h2
          have hm2 : U ∈ A2 := Finset.mem_filter.mpr ⟨hU, h2⟩
          by_cases h3 : ∑ i ∈ U, x i < M3
          · have hn3 : U ∉ A3 := by simp only [A3, Finset.mem_filter]; intro ⟨_, h⟩; linarith
            simp only [hm1, hm2, hn3, ↓reduceIte, add_zero]
            have hrew : d1 + (d2 - d1) + (d3 - d2) = d3 := by ring
            rw [hrew]; exact hdeg3 U hU h3
          · push Not at h3
            have hm3 : U ∈ A3 := Finset.mem_filter.mpr ⟨hU, h3⟩
            simp only [hm1, hm2, hm3, ↓reduceIte]
            have hrew : d1 + (d2 - d1) + (d3 - d2) + (1 - d3) = 1 := by ring
            rw [hrew, one_mul]
            have htriv := card_disjoint_sub_le_choose
              (V := V) (k := k) (B := B_minus) (Finset.filter_subset _ _)
              (Finset.mem_filter.mp hU).1
            have heq : V.card - k = n - k - 1 := by omega
            rw [heq] at htriv
            change _ ≤ (Nat.choose (n - k - 1) (k - 1) : ℝ)
            exact_mod_cast htriv
    have hsum_ite_sub : ∀ (A : Finset (Finset α)) (c : ℝ), A ⊆ G_plus →
        ∑ U ∈ G_plus, (if U ∈ A then c else 0) = (A.card : ℝ) * c := fun A c hAG => by
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
      have hflt : G_plus.filter (fun U => U ∈ A) = A := by
        ext U; simp only [Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hAG h, h⟩⟩
      rw [hflt]
    calc ∑ U ∈ G_plus, ((B_minus.filter (fun T => Disjoint T U)).card : ℝ)
        ≤ ∑ U ∈ G_plus, (d1 + (if U ∈ A1 then d2 - d1 else 0) +
            (if U ∈ A2 then d3 - d2 else 0) + (if U ∈ A3 then 1 - d3 else 0)) * C :=
          Finset.sum_le_sum hpt
      _ = (d1 * (G_plus.card : ℝ) + (d2 - d1) * (A1.card : ℝ) +
            (d3 - d2) * (A2.card : ℝ) + (1 - d3) * (A3.card : ℝ)) * C := by
          rw [← Finset.sum_mul]
          congr 1
          simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
            hsum_ite_sub A1 (d2 - d1) (Finset.filter_subset _ _),
            hsum_ite_sub A2 (d3 - d2) (Finset.filter_subset _ _),
            hsum_ite_sub A3 (1 - d3) (Finset.filter_subset _ _)]
          ring
      _ ≤ (d1 + (d2 - d1) * e1 + (d3 - d2) * e2 + (1 - d3) * e3) * (G_plus.card : ℝ) * C := by
          apply mul_le_mul_of_nonneg_right _ (le_of_lt hC_pos)
          have h1 : 0 ≤ d2 - d1 := by linarith
          have h2 : 0 ≤ d3 - d2 := by linarith
          have h3 : 0 ≤ 1 - d3 := by linarith
          nlinarith
  have hcomb : c0_lb * (B_minus.card : ℝ) * C ≤
      (d1 + (d2 - d1) * e1 + (d3 - d2) * e2 + (1 - d3) * e3) * (G_plus.card : ℝ) * C :=
    le_trans hP_lo hP_hi
  have hcancel : c0_lb * (B_minus.card : ℝ) ≤
      (d1 + (d2 - d1) * e1 + (d3 - d2) * e2 + (1 - d3) * e3) * (G_plus.card : ℝ) :=
    le_of_mul_le_mul_right hcomb hC_pos
  have hreal : (B_minus.card : ℝ) ≤ (G_plus.card : ℝ) := by
    have hG_nn : (0 : ℝ) ≤ (G_plus.card : ℝ) := Nat.cast_nonneg _
    nlinarith
  exact_mod_cast hreal

end MMS10k
