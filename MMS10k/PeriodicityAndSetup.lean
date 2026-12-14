module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card
public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Module 1: Setup, Elementary Reductions, and Chowdhury Periodicity (Lemma 1)

Defines the non-negative `k`-subset sum counter `nonnegSubsetCountOn` and the MMS assertion
`MMSProp n k`, proves WLOG reductions (zero-sum shift, positive scaling, zero-norm case,
`k = 1` base case), the splitting identity at a distinguished element, reusable double-counting
identities for disjoint pairs, and Chowdhury's periodicity reduction
`MMSProp (n - k) k → MMSProp n k`, reducing all `n ≥ 10k` to the strip `10k ≤ n ≤ 11k - 1`.
-/

open scoped BigOperators

namespace MMS10k

/-- Number of `k`-element subsets `S ⊆ s` whose weight sum `∑ i ∈ S, x i` is non-negative. -/
noncomputable def nonnegSubsetCountOn {α : Type*} [DecidableEq α]
    (s : Finset α) (k : ℕ) (x : α → ℝ) : ℕ :=
  ((s.powersetCard k).filter (fun S => 0 ≤ ∑ i ∈ S, x i)).card

/-- The Manickam–Miklós–Singhi property for parameters `(n, k)`. -/
def MMSProp (n k : ℕ) : Prop :=
  ∀ (x : Fin n → ℝ), 0 ≤ ∑ i, x i →
    Nat.choose (n - 1) (k - 1) ≤ nonnegSubsetCountOn Finset.univ k x

lemma nonnegSubsetCountOn_congr {α : Type*} [DecidableEq α]
    {s : Finset α} {k : ℕ} {x y : α → ℝ} (hxy : ∀ i ∈ s, x i = y i) :
    nonnegSubsetCountOn s k x = nonnegSubsetCountOn s k y := by
  unfold nonnegSubsetCountOn
  congr 1
  apply Finset.filter_congr
  intro S hS
  have hSub : S ⊆ s := (Finset.mem_powersetCard.mp hS).1
  have hsum : ∑ i ∈ S, x i = ∑ i ∈ S, y i :=
    Finset.sum_congr rfl (fun i hi => hxy i (hSub hi))
  rw [hsum]

lemma nonnegSubsetCountOn_map_equiv {α β : Type*} [DecidableEq α] [DecidableEq β]
    (e : α ≃ β) (s : Finset α) (k : ℕ) (x : α → ℝ) :
    nonnegSubsetCountOn (s.map e.toEmbedding) k (x ∘ e.symm) = nonnegSubsetCountOn s k x := by
  unfold nonnegSubsetCountOn
  refine Finset.card_bij (fun S _ => S.map e.symm.toEmbedding) ?_ ?_ ?_
  · intro S hS
    simp only [Finset.mem_filter, Finset.mem_powersetCard] at hS ⊢
    rcases hS with ⟨⟨hSsub, hScard⟩, hSsum⟩
    refine ⟨⟨?_, by simpa using hScard⟩, ?_⟩
    · intro a ha
      rw [Finset.mem_map] at ha
      rcases ha with ⟨b, hbS, rfl⟩
      have hb : b ∈ s.map e.toEmbedding := hSsub hbS
      rw [Finset.mem_map] at hb
      rcases hb with ⟨a', ha's, rfl⟩
      simpa using ha's
    · rw [Finset.sum_map]
      simpa [Function.comp] using hSsum
  · intro S₁ _ S₂ _ hEq
    ext b
    have := congrArg (fun T => e.symm b ∈ T) hEq
    simpa [Finset.mem_map] using this
  · intro T hT
    simp only [Finset.mem_filter, Finset.mem_powersetCard] at hT
    rcases hT with ⟨⟨hTsub, hTcard⟩, hTsum⟩
    refine ⟨T.map e.toEmbedding, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_powersetCard]
      refine ⟨⟨Finset.map_subset_map.mpr hTsub, by simpa using hTcard⟩, ?_⟩
      rw [Finset.sum_map]
      simpa [Function.comp] using hTsum
    · ext a
      simp

/-- Transfer `MMSProp n k` from `Fin n` to any `n`-element `Finset α`. -/
lemma mmsProp_finset {α : Type*} [DecidableEq α] {n k : ℕ}
    (hMMS : MMSProp n k) {s : Finset α} (hs : s.card = n) (x : α → ℝ)
    (hsum : 0 ≤ ∑ i ∈ s, x i) :
    Nat.choose (n - 1) (k - 1) ≤ nonnegSubsetCountOn s k x := by
  let e : s ≃ Fin n := s.equivFinOfCardEq hs
  let y : Fin n → ℝ := fun j => x (e.symm j).1
  have hsum_y : 0 ≤ ∑ j : Fin n, y j := by
    have h1 : ∑ j : Fin n, y j = ∑ a : s, x a.1 :=
      Fintype.sum_equiv e.symm y (fun a => x a.1) (fun _ => rfl)
    rw [h1, Finset.sum_coe_sort]
    exact hsum
  have hcount : nonnegSubsetCountOn Finset.univ k y = nonnegSubsetCountOn s k x := by
    unfold nonnegSubsetCountOn
    refine Finset.card_bij (fun S _ => S.image (fun j => (e.symm j).1)) ?_ ?_ ?_
    · intro S hS
      simp only [Finset.mem_filter, Finset.mem_powersetCard] at hS ⊢
      rcases hS with ⟨⟨_, hScard⟩, hSsum⟩
      have hinj : Set.InjOn (fun j : Fin n => (e.symm j).1) (S : Set (Fin n)) := by
        intro j₁ _ j₂ _ hEq
        exact e.symm.injective (Subtype.ext hEq)
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · intro a ha
        rw [Finset.mem_image] at ha
        rcases ha with ⟨j, _, rfl⟩
        exact (e.symm j).2
      · rw [Finset.card_image_of_injOn hinj, hScard]
      · rw [Finset.sum_image (fun j₁ h₁ j₂ h₂ hEq => hinj h₁ h₂ hEq)]
        exact hSsum
    · intro S₁ _ S₂ _ hEq
      ext j
      have := congrArg (fun T => (e.symm j).1 ∈ T) hEq
      simp only [Finset.mem_image] at this
      constructor
      · intro hj
        have hmem : ∃ j' ∈ S₂, (e.symm j').1 = (e.symm j).1 := this.mp ⟨j, hj, rfl⟩
        rcases hmem with ⟨j', hj', hjeq⟩
        have : j' = j := e.symm.injective (Subtype.ext hjeq)
        rwa [← this]
      · intro hj
        have hmem : ∃ j' ∈ S₁, (e.symm j').1 = (e.symm j).1 := this.mpr ⟨j, hj, rfl⟩
        rcases hmem with ⟨j', hj', hjeq⟩
        have : j' = j := e.symm.injective (Subtype.ext hjeq)
        rwa [← this]
    · intro T hT
      simp only [Finset.mem_filter, Finset.mem_powersetCard] at hT
      rcases hT with ⟨⟨hTsub, hTcard⟩, hTsum⟩
      let S : Finset (Fin n) := T.attach.image (fun a => e ⟨a.1, hTsub a.2⟩)
      have hinjA : Set.InjOn (fun a : {a // a ∈ T} => e ⟨a.1, hTsub a.2⟩) (T.attach : Set _) := by
        intro a₁ _ a₂ _ hEq
        have := e.injective hEq
        exact Subtype.ext (congrArg (fun z : {a // a ∈ s} => z.1) this)
      have hImg : S.image (fun j => (e.symm j).1) = T := by
        ext a
        simp only [S, Finset.mem_image, Finset.mem_attach, true_and]
        constructor
        · rintro ⟨j, ⟨⟨a', ha'⟩, rfl⟩, rfl⟩
          simpa using ha'
        · intro ha
          refine ⟨e ⟨a, hTsub ha⟩, ⟨⟨a, ha⟩, rfl⟩, ?_⟩
          simp
      refine ⟨S, ?_, hImg⟩
      simp only [Finset.mem_filter, Finset.mem_powersetCard]
      have hScard : S.card = k := by
        rw [Finset.card_image_of_injOn hinjA, Finset.card_attach, hTcard]
      have hinjS : Set.InjOn (fun j : Fin n => (e.symm j).1) (S : Set (Fin n)) := by
        intro j₁ _ j₂ _ hEq
        exact e.symm.injective (Subtype.ext hEq)
      refine ⟨⟨Finset.subset_univ _, hScard⟩, ?_⟩
      have hsumEq : ∑ j ∈ S, y j = ∑ a ∈ T, x a := by
        rw [← hImg, Finset.sum_image (fun j₁ h₁ j₂ h₂ hEq => hinjS h₁ h₂ hEq)]
      rw [hsumEq]
      exact hTsum
  rw [← hcount]
  exact hMMS y hsum_y

/-- Base case `k = 1` on any nonempty `Finset α`. -/
lemma mms_k_one_finset {α : Type*} [DecidableEq α] {s : Finset α}
    (hs : s.Nonempty) (x : α → ℝ) (hsum : 0 ≤ ∑ i ∈ s, x i) :
    1 ≤ nonnegSubsetCountOn s 1 x := by
  have hex : ∃ i ∈ s, 0 ≤ x i := by
    by_contra h
    push Not at h
    have hlt : ∑ i ∈ s, x i < 0 := by
      have := Finset.sum_lt_sum_of_nonempty hs (f := x) (g := fun _ => (0 : ℝ)) h
      simpa using this
    linarith
  rcases hex with ⟨i0, hi0s, hi0⟩
  have hmem : ({i0} : Finset α) ∈ (s.powersetCard 1).filter (fun S => 0 ≤ ∑ i ∈ S, x i) := by
    simp [Finset.mem_powersetCard, Finset.singleton_subset_iff, hi0s, hi0]
  exact Finset.one_le_card.mpr ⟨{i0}, hmem⟩

/-- Base case `k = 1` on `Fin n` for all `n ≥ 1`. -/
theorem mms_k_one (n : ℕ) (hn : 1 ≤ n) : MMSProp n 1 := by
  intro x hsum
  simp only [Nat.sub_self, Nat.choose_zero_right]
  have hs : (Finset.univ : Finset (Fin n)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp (by omega))
  exact mms_k_one_finset hs x hsum

/-- Shifting all weights down by `c ≥ 0` can only decrease `nonnegSubsetCountOn`. -/
lemma nonnegSubsetCountOn_shift_le {α : Type*} [DecidableEq α]
    (s : Finset α) (k : ℕ) (x : α → ℝ) {c : ℝ} (hc : 0 ≤ c) :
    nonnegSubsetCountOn s k (fun i => x i - c) ≤ nonnegSubsetCountOn s k x := by
  unfold nonnegSubsetCountOn
  apply Finset.card_le_card
  intro S hS
  simp only [Finset.mem_filter, Finset.mem_powersetCard] at hS ⊢
  rcases hS with ⟨⟨hSsub, hScard⟩, hSsum⟩
  refine ⟨⟨hSsub, hScard⟩, ?_⟩
  have hsub : ∑ i ∈ S, (x i - c) = (∑ i ∈ S, x i) - (S.card : ℝ) * c := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  have hkc : 0 ≤ (S.card : ℝ) * c := mul_nonneg (Nat.cast_nonneg _) hc
  linarith

/-- Positive scaling preserves `nonnegSubsetCountOn`. -/
lemma nonnegSubsetCountOn_scale {α : Type*} [DecidableEq α]
    (s : Finset α) (k : ℕ) (x : α → ℝ) {c : ℝ} (hc : 0 < c) :
    nonnegSubsetCountOn s k (fun i => c * x i) = nonnegSubsetCountOn s k x := by
  unfold nonnegSubsetCountOn
  congr 1
  apply Finset.filter_congr
  intro S _
  rw [← Finset.mul_sum]
  exact mul_nonneg_iff_of_pos_left hc

/-- If `∑ i ∈ s, (x i)^2 = 0`, all `k`-subsets have sum `0`, so the count is `C(s.card, k)`. -/
lemma nonnegSubsetCountOn_of_zero_sq {α : Type*} [DecidableEq α]
    (s : Finset α) (k : ℕ) (x : α → ℝ) (hsq : ∑ i ∈ s, (x i) ^ 2 = 0) :
    nonnegSubsetCountOn s k x = Nat.choose s.card k := by
  have hzero : ∀ i ∈ s, x i = 0 := by
    intro i hi
    have hle : (x i) ^ 2 ≤ ∑ j ∈ s, (x j) ^ 2 :=
      Finset.single_le_sum (fun j _ => sq_nonneg (x j)) hi
    have hsq0 : (x i) ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
    exact sq_eq_zero_iff.mp hsq0
  unfold nonnegSubsetCountOn
  have hfilt : (s.powersetCard k).filter (fun S => 0 ≤ ∑ i ∈ S, x i) = s.powersetCard k := by
    apply Finset.filter_true_of_mem
    intro S hS
    have hSub : S ⊆ s := (Finset.mem_powersetCard.mp hS).1
    have hsum0 : ∑ i ∈ S, x i = 0 := Finset.sum_eq_zero (fun i hi => hzero i (hSub hi))
    linarith
  rw [hfilt, Finset.card_powersetCard]

/-- Elementary binomial inequality `C(n - 1, k - 1) ≤ C(n, k)` for `1 ≤ k`. -/
lemma choose_pred_le_choose {n k : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    Nat.choose (n - 1) (k - 1) ≤ Nat.choose n k := by
  obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  simp only [Nat.succ_sub_one]
  rw [Nat.choose_succ_succ]
  exact Nat.le_add_right _ _

/-- Zero-sum reduction on any nonempty `Finset α`. -/
lemma mms_reduce_zero_sum_finset {α : Type*} [DecidableEq α] {s : Finset α} {k : ℕ}
    (hs : 1 ≤ s.card)
    (h : ∀ y : α → ℝ, ∑ i ∈ s, y i = 0 → Nat.choose (s.card - 1) (k - 1) ≤ nonnegSubsetCountOn s k y) :
    ∀ x : α → ℝ, 0 ≤ ∑ i ∈ s, x i → Nat.choose (s.card - 1) (k - 1) ≤ nonnegSubsetCountOn s k x := by
  intro x hsum
  let c : ℝ := (∑ i ∈ s, x i) / (s.card : ℝ)
  have hcard_pos : (0 : ℝ) < (s.card : ℝ) := by exact_mod_cast (by omega : 0 < s.card)
  have hc : 0 ≤ c := div_nonneg hsum (le_of_lt hcard_pos)
  let y : α → ℝ := fun i => x i - c
  have hy_sum : ∑ i ∈ s, y i = 0 := by
    simp only [y, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, c]
    have hne : (s.card : ℝ) ≠ 0 := ne_of_gt hcard_pos
    field_simp [hne]
    ring
  exact le_trans (h y hy_sum) (nonnegSubsetCountOn_shift_le s k x hc)

/-- Full WLOG reduction for `MMSProp n k`: assume `∑ x = 0` and `∑ x^2 = 1`. -/
lemma mms_reduce_normalized {n k : ℕ} (hk : 1 ≤ k) (hn : k ≤ n)
    (h : ∀ y : Fin n → ℝ, ∑ i, y i = 0 → ∑ i, (y i) ^ 2 = 1 →
      Nat.choose (n - 1) (k - 1) ≤ nonnegSubsetCountOn Finset.univ k y) :
    MMSProp n k := by
  have hn1 : 1 ≤ n := by omega
  have hcard : (Finset.univ : Finset (Fin n)).card = n := Finset.card_fin n
  intro x hsum
  have h0 := mms_reduce_zero_sum_finset (s := (Finset.univ : Finset (Fin n))) (k := k)
    (by rw [hcard]; exact hn1) (fun y hy => by
      rw [hcard]
      by_cases hsq : ∑ i : Fin n, (y i) ^ 2 = 0
      · rw [nonnegSubsetCountOn_of_zero_sq Finset.univ k y hsq, hcard]
        exact choose_pred_le_choose hk hn1
      · have hsq_nonneg : 0 ≤ ∑ i : Fin n, (y i) ^ 2 :=
          Finset.sum_nonneg (fun i _ => sq_nonneg (y i))
        have hsq_pos : 0 < ∑ i : Fin n, (y i) ^ 2 := lt_of_le_of_ne hsq_nonneg (Ne.symm hsq)
        let r : ℝ := Real.sqrt (∑ i : Fin n, (y i) ^ 2)
        have hr_pos : 0 < r := Real.sqrt_pos.mpr hsq_pos
        let z : Fin n → ℝ := fun i => (1 / r) * y i
        have hz_sum : ∑ i : Fin n, z i = 0 := by
          simp only [z, ← Finset.mul_sum, hy, mul_zero]
        have hz_sq : ∑ i : Fin n, (z i) ^ 2 = 1 := by
          have h1 : ∑ i : Fin n, (z i) ^ 2 = (1 / r) ^ 2 * ∑ i : Fin n, (y i) ^ 2 := by
            simp only [z, mul_pow, ← Finset.mul_sum]
          rw [h1]
          have hr_sq : r ^ 2 = ∑ i : Fin n, (y i) ^ 2 := Real.sq_sqrt (le_of_lt hsq_pos)
          have hr_ne : r ≠ 0 := ne_of_gt hr_pos
          rw [← hr_sq]
          field_simp [hr_ne]
        have hcount_eq : nonnegSubsetCountOn Finset.univ k z = nonnegSubsetCountOn Finset.univ k y :=
          nonnegSubsetCountOn_scale Finset.univ k y (one_div_pos.mpr hr_pos)
        rw [← hcount_eq]
        exact h z hz_sum hz_sq) x hsum
  rw [hcard] at h0
  exact h0

/-- Splitting `nonnegSubsetCountOn s k x` at a distinguished element `i0 ∈ s`:
`N_k(x) + |B_-| = C(|s| - 1, k - 1) + |G_+|`. -/
theorem nonnegSubsetCountOn_split_at {α : Type*} [DecidableEq α]
    {s : Finset α} {k : ℕ} (hk : 1 ≤ k) {i0 : α} (hi0 : i0 ∈ s) (x : α → ℝ) :
    let V := s.erase i0
    let B_minus := (V.powersetCard (k - 1)).filter (fun T => x i0 + ∑ i ∈ T, x i < 0)
    let G_plus := (V.powersetCard k).filter (fun U => 0 ≤ ∑ i ∈ U, x i)
    nonnegSubsetCountOn s k x + B_minus.card = Nat.choose (s.card - 1) (k - 1) + G_plus.card := by
  intro V B_minus G_plus
  let All := (s.powersetCard k).filter (fun S => 0 ≤ ∑ i ∈ S, x i)
  let S_in := All.filter (fun S => i0 ∈ S)
  let S_out := All.filter (fun S => i0 ∉ S)
  have hpart : S_in.card + S_out.card = All.card :=
    Finset.card_filter_add_card_filter_not (p := fun S => i0 ∈ S)
  have hS_out : S_out = G_plus := by
    ext U
    simp only [S_out, All, G_plus, V, Finset.mem_filter, Finset.mem_powersetCard]
    constructor
    · rintro ⟨⟨⟨hUsub, hUcard⟩, hUsum⟩, hi0U⟩
      exact ⟨⟨Finset.subset_erase.mpr ⟨hUsub, hi0U⟩, hUcard⟩, hUsum⟩
    · rintro ⟨⟨hUsub, hUcard⟩, hUsum⟩
      rw [Finset.subset_erase] at hUsub
      exact ⟨⟨⟨hUsub.1, hUcard⟩, hUsum⟩, hUsub.2⟩
  let B_plus := (V.powersetCard (k - 1)).filter (fun T => 0 ≤ x i0 + ∑ i ∈ T, x i)
  have hS_in : S_in.card = B_plus.card := by
    refine Finset.card_bij (fun S _ => S.erase i0) ?_ ?_ ?_
    · intro S hS
      simp only [S_in, All, B_plus, V, Finset.mem_filter, Finset.mem_powersetCard] at hS ⊢
      rcases hS with ⟨⟨⟨hSsub, hScard⟩, hSsum⟩, hi0S⟩
      refine ⟨⟨Finset.erase_subset_erase i0 hSsub, ?_⟩, ?_⟩
      · rw [Finset.card_erase_of_mem hi0S, hScard]
      · rwa [Finset.add_sum_erase S x hi0S]
    · intro S₁ hS₁ S₂ hS₂ hEq
      have hi1 : i0 ∈ S₁ := (Finset.mem_filter.mp hS₁).2
      have hi2 : i0 ∈ S₂ := (Finset.mem_filter.mp hS₂).2
      rw [← Finset.insert_erase hi1, ← Finset.insert_erase hi2, hEq]
    · intro T hT
      simp only [B_plus, V, Finset.mem_filter, Finset.mem_powersetCard] at hT
      rcases hT with ⟨⟨hTsub, hTcard⟩, hTsum⟩
      rw [Finset.subset_erase] at hTsub
      refine ⟨insert i0 T, ?_, Finset.erase_insert hTsub.2⟩
      simp only [S_in, All, Finset.mem_filter, Finset.mem_powersetCard]
      refine ⟨⟨⟨Finset.insert_subset_iff.mpr ⟨hi0, hTsub.1⟩, ?_⟩, ?_⟩, Finset.mem_insert_self i0 T⟩
      · rw [Finset.card_insert_of_notMem hTsub.2, hTcard]
        omega
      · rwa [Finset.sum_insert hTsub.2]
  have hB_part : B_plus.card + B_minus.card = (V.powersetCard (k - 1)).card := by
    have h1 := Finset.card_filter_add_card_filter_not
      (s := V.powersetCard (k - 1)) (p := fun T => 0 ≤ x i0 + ∑ i ∈ T, x i)
    have h2 : (V.powersetCard (k - 1)).filter (fun T => ¬ 0 ≤ x i0 + ∑ i ∈ T, x i) = B_minus := by
      apply Finset.filter_congr
      intro T _
      exact not_le
    rw [h2] at h1
    exact h1
  have hVcard : (V.powersetCard (k - 1)).card = Nat.choose (s.card - 1) (k - 1) := by
    rw [Finset.card_powersetCard, Finset.card_erase_of_mem hi0]
  have hS_out_card : S_out.card = G_plus.card := congrArg Finset.card hS_out
  change All.card + B_minus.card = Nat.choose (s.card - 1) (k - 1) + G_plus.card
  omega

lemma mms_of_bMinus_le_gPlus {α : Type*} [DecidableEq α]
    {s : Finset α} {k : ℕ} (hk : 1 ≤ k) {i0 : α} (hi0 : i0 ∈ s) (x : α → ℝ)
    (hBG : ((s.erase i0).powersetCard (k - 1) |>.filter (fun T => x i0 + ∑ i ∈ T, x i < 0)).card ≤
           ((s.erase i0).powersetCard k |>.filter (fun U => 0 ≤ ∑ i ∈ U, x i)).card) :
    Nat.choose (s.card - 1) (k - 1) ≤ nonnegSubsetCountOn s k x := by
  have hsplit := nonnegSubsetCountOn_split_at hk hi0 x
  dsimp only at hsplit
  omega

/-- Double counting disjoint pairs `(T, U) ∈ B ×ˢ G`: row sum over `T ∈ B`. -/
lemma disjoint_pairs_card_eq_sum_left {α : Type*} [DecidableEq α]
    (B G : Finset (Finset α)) :
    ((B ×ˢ G).filter (fun p => Disjoint p.1 p.2)).card =
      ∑ T ∈ B, (G.filter (fun U => Disjoint T U)).card := by
  rw [Finset.card_filter, Finset.sum_product]
  refine Finset.sum_congr rfl (fun T _ => ?_)
  rw [Finset.card_filter]

/-- Double counting disjoint pairs `(T, U) ∈ B ×ˢ G`: column sum over `U ∈ G`. -/
lemma disjoint_pairs_card_eq_sum_right {α : Type*} [DecidableEq α]
    (B G : Finset (Finset α)) :
    ((B ×ˢ G).filter (fun p => Disjoint p.1 p.2)).card =
      ∑ U ∈ G, (B.filter (fun T => Disjoint T U)).card := by
  rw [Finset.card_filter, Finset.sum_product_right]
  refine Finset.sum_congr rfl (fun U _ => ?_)
  rw [Finset.card_filter]

/-- Every `U ∈ V.powersetCard k` has at most `C(|V| - k, k - 1)` disjoint `(k - 1)`-subsets in `B`. -/
lemma card_disjoint_sub_le_choose {α : Type*} [DecidableEq α]
    {V : Finset α} {k : ℕ} {B : Finset (Finset α)} (hB : B ⊆ V.powersetCard (k - 1))
    {U : Finset α} (hU : U ∈ V.powersetCard k) :
    (B.filter (fun T => Disjoint T U)).card ≤ Nat.choose (V.card - k) (k - 1) := by
  have hUsub : U ⊆ V := (Finset.mem_powersetCard.mp hU).1
  have hUcard : U.card = k := (Finset.mem_powersetCard.mp hU).2
  have hsub : B.filter (fun T => Disjoint T U) ⊆ (V \ U).powersetCard (k - 1) := by
    intro T hT
    rw [Finset.mem_filter] at hT
    have hTV := Finset.mem_powersetCard.mp (hB hT.1)
    rw [Finset.mem_powersetCard]
    refine ⟨?_, hTV.2⟩
    intro a ha
    rw [Finset.mem_sdiff]
    exact ⟨hTV.1 ha, Finset.disjoint_left.mp hT.2 ha⟩
  calc (B.filter (fun T => Disjoint T U)).card
      ≤ ((V \ U).powersetCard (k - 1)).card := Finset.card_le_card hsub
    _ = Nat.choose (V \ U).card (k - 1) := Finset.card_powersetCard _ _
    _ = Nat.choose (V.card - k) (k - 1) := by rw [Finset.card_sdiff_of_subset hUsub, hUcard]

/-- **Lemma 1 (Chowdhury Periodicity Reduction):**
For all integers `k ≥ 1` and `n ≥ 2k`, `MMSProp (n - k) k → MMSProp n k`. -/
theorem mms_periodicity {n k : ℕ} (hk : 1 ≤ k) (hn : 2 * k ≤ n)
    (hprev : MMSProp (n - k) k) : MMSProp n k := by
  have hcard : (Finset.univ : Finset (Fin n)).card = n := Finset.card_fin n
  intro x hsum
  have hred := mms_reduce_zero_sum_finset (s := (Finset.univ : Finset (Fin n))) (k := k)
    (by rw [hcard]; omega) (fun y hy => by
      rw [hcard]
      let i0 : Fin n := ⟨0, by omega⟩
      have hi0 : i0 ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ i0
      have hsub_goal := mms_of_bMinus_le_gPlus hk hi0 y
      rw [hcard] at hsub_goal
      apply hsub_goal
      let V : Finset (Fin n) := Finset.univ.erase i0
      let B_minus := (V.powersetCard (k - 1)).filter (fun T => y i0 + ∑ i ∈ T, y i < 0)
      let G_plus := (V.powersetCard k).filter (fun U => 0 ≤ ∑ i ∈ U, y i)
      change B_minus.card ≤ G_plus.card
      let P := (B_minus ×ˢ G_plus).filter (fun p => Disjoint p.1 p.2)
      have hVcard : V.card = n - 1 := by
        rw [Finset.card_erase_of_mem hi0, hcard]
      -- Lower bound on |P| via MMSProp (n - k) k on V \ T for each T ∈ B_minus
      have hP_lo : B_minus.card * Nat.choose (n - k - 1) (k - 1) ≤ P.card := by
        rw [disjoint_pairs_card_eq_sum_left]
        calc B_minus.card * Nat.choose (n - k - 1) (k - 1)
            = ∑ _T ∈ B_minus, Nat.choose (n - k - 1) (k - 1) := by
                rw [Finset.sum_const, smul_eq_mul]
          _ ≤ ∑ T ∈ B_minus, (G_plus.filter (fun U => Disjoint T U)).card := by
                apply Finset.sum_le_sum
                intro T hT
                have hT' := Finset.mem_filter.mp hT
                have hTpc := Finset.mem_powersetCard.mp hT'.1
                let W := V \ T
                have hWcard : W.card = n - k := by
                  rw [Finset.card_sdiff_of_subset hTpc.1, hVcard, hTpc.2]
                  omega
                have hWsum : 0 ≤ ∑ i ∈ W, y i := by
                  have hVsum : ∑ i ∈ V, y i = - y i0 := by
                    have hadd := Finset.add_sum_erase Finset.univ y hi0
                    linarith
                  have hsplit : ∑ i ∈ W, y i + ∑ i ∈ T, y i = ∑ i ∈ V, y i :=
                    Finset.sum_sdiff hTpc.1
                  linarith [hT'.2]
                have hmmsW := mmsProp_finset hprev hWcard y hWsum
                have hsubW : ((W.powersetCard k).filter (fun U => 0 ≤ ∑ i ∈ U, y i)) ⊆
                    G_plus.filter (fun U => Disjoint T U) := by
                  intro U hU
                  simp only [G_plus, W, Finset.mem_filter, Finset.mem_powersetCard] at hU ⊢
                  rcases hU with ⟨⟨hUsub, hUcard⟩, hUsum⟩
                  refine ⟨⟨⟨hUsub.trans Finset.sdiff_subset, hUcard⟩, hUsum⟩, ?_⟩
                  rw [Finset.disjoint_right]
                  intro a haU haT
                  exact (Finset.mem_sdiff.mp (hUsub haU)).2 haT
                exact le_trans hmmsW (Finset.card_le_card hsubW)
      -- Upper bound on |P| via C(n - k - 1, k - 1) per U ∈ G_plus
      have hP_hi : P.card ≤ G_plus.card * Nat.choose (n - k - 1) (k - 1) := by
        rw [disjoint_pairs_card_eq_sum_right]
        calc ∑ U ∈ G_plus, (B_minus.filter (fun T => Disjoint T U)).card
            ≤ ∑ _U ∈ G_plus, Nat.choose (n - k - 1) (k - 1) := by
                apply Finset.sum_le_sum
                intro U hU
                have hle := card_disjoint_sub_le_choose
                  (V := V) (k := k) (B := B_minus) (Finset.filter_subset _ _)
                  (Finset.mem_filter.mp hU).1
                have heq : V.card - k = n - k - 1 := by omega
                rwa [heq] at hle
          _ = G_plus.card * Nat.choose (n - k - 1) (k - 1) := by
                rw [Finset.sum_const, smul_eq_mul]
      have hchoose_pos : 0 < Nat.choose (n - k - 1) (k - 1) :=
        Nat.choose_pos (by omega)
      exact Nat.le_of_mul_le_mul_right (le_trans hP_lo hP_hi) hchoose_pos) x hsum
  rw [hcard] at hred
  exact hred

/-- Induction on `n` reducing `MMSProp n k` for all `n ≥ 10k` to the strip `10k ≤ n ≤ 11k - 1`. -/
theorem mms_of_strip {k : ℕ} (hk : 1 ≤ k)
    (hstrip : ∀ n, 10 * k ≤ n → n ≤ 11 * k - 1 → MMSProp n k) :
    ∀ n, 10 * k ≤ n → MMSProp n k := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    by_cases hle : n ≤ 11 * k - 1
    · exact hstrip n hn hle
    · have hprev_ge : 10 * k ≤ n - k := by omega
      have hprev_lt : n - k < n := by omega
      have hprev : MMSProp (n - k) k := ih (n - k) hprev_lt hprev_ge
      exact mms_periodicity hk (by omega) hprev

end MMS10k
