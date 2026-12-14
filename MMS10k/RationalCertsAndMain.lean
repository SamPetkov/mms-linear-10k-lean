module

public import MMS10k.MomentEnvelopeAndEnergy
public import MMS10k.JohnsonAndAbelCounting

@[expose] public section

/-!
# Module 5: Pure-Kernel Rational Certificates and Main Theorem (`manickam_miklos_singhi_ten_k`)

Implements the pure-kernel rational certificate suite with the fail-closed fuel base case
`| _, 0 => false` in `checkRangeLoop`, proves soundness homomorphisms
`Q.toReal` bridging the pure-kernel `decide` certificates into `ℝ`, closes both Regime A (`k ≥ 80`)
and Regime B (`2 ≤ k ≤ 79`) on the strip `10k ≤ n ≤ 11k - 1` via `abel_three_layer_closure`, and
proves the unconditional, zero-external-hypothesis theorems:
- `manickam_miklos_singhi_ten_k` (canonical `Fin n` statement),
- `manickam_miklos_singhi_ten_k_fintype` (general `Fintype α` statement).
-/

open scoped BigOperators

namespace MMS10k

/-! ## Section 1: Pure-Kernel Exact Rational Arithmetic `Q` and `Q.toReal` Bridge -/

structure Q where
  num : Int
  den : Nat
  den_pos : den > 0 := by decide
deriving Repr

def Q.norm (q : Q) : Q :=
  let g := Int.gcd q.num q.den
  if hg : g > 0 then
    { num := q.num / (g : Int)
      den := q.den / g
      den_pos := by
        have h1 : g ∣ q.den := Nat.gcd_dvd_right q.num.natAbs q.den
        have h2 : q.den > 0 := q.den_pos
        exact Nat.div_pos (Nat.le_of_dvd h2 h1) hg }
  else q

def Q.mkNorm (num : Int) (den : Nat) (h : den > 0 := by decide) : Q :=
  Q.norm { num := num, den := den, den_pos := h }

def Q.add (a b : Q) : Q :=
  Q.norm { num := a.num * b.den + b.num * a.den
           den := a.den * b.den
           den_pos := Nat.mul_pos a.den_pos b.den_pos }

def Q.sub (a b : Q) : Q :=
  Q.norm { num := a.num * b.den - b.num * a.den
           den := a.den * b.den
           den_pos := Nat.mul_pos a.den_pos b.den_pos }

def Q.mul (a b : Q) : Q :=
  Q.norm { num := a.num * b.num
           den := a.den * b.den
           den_pos := Nat.mul_pos a.den_pos b.den_pos }

def Q.divPos (a b : Q) (hb : b.num > 0) : Q :=
  Q.norm { num := a.num * (b.den : Int)
           den := a.den * b.num.toNat
           den_pos := by
             have h1 : b.num.toNat > 0 := by omega
             exact Nat.mul_pos a.den_pos h1 }

def Q.divSafe (a b : Q) : Q :=
  if h : b.num > 0 then Q.divPos a b h else { num := 0, den := 1 }

def Q.lt (a b : Q) : Bool :=
  decide (a.num * (b.den : Int) < b.num * (a.den : Int))

def Q.le (a b : Q) : Bool :=
  decide (a.num * (b.den : Int) ≤ b.num * (a.den : Int))

def Q.eq (a b : Q) : Bool :=
  decide (a.num * (b.den : Int) == b.num * (a.den : Int))

def Q.max (a b : Q) : Q := if Q.le a b then b else a
def Q.min (a b : Q) : Q := if Q.le a b then a else b
def Q.sq (a : Q) : Q := Q.mul a a
def Q.ofNat (n : Nat) : Q := { num := (n : Int), den := 1 }

/-- Embedding `Q → ℝ`. -/
noncomputable def Q.toReal (q : Q) : ℝ := (q.num : ℝ) / (q.den : ℝ)

lemma Q.den_pos_real (q : Q) : (0 : ℝ) < (q.den : ℝ) := Nat.cast_pos.mpr q.den_pos

lemma Q.toReal_norm (q : Q) : (Q.norm q).toReal = q.toReal := by
  unfold Q.norm
  dsimp only
  split_ifs with hg
  · unfold Q.toReal
    dsimp only
    set g := Int.gcd q.num q.den
    have hdvd_n : (g : Int) ∣ q.num := Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_left q.num.natAbs q.den)
    have hdvd_d : g ∣ q.den := Nat.gcd_dvd_right q.num.natAbs q.den
    have hnum_eq : (q.num / (g : Int)) * (g : Int) = q.num := Int.ediv_mul_cancel hdvd_n
    have hden_eq : (q.den / g) * g = q.den := Nat.div_mul_cancel hdvd_d
    have hnumR : ((q.num / (g : Int) : Int) : ℝ) * (g : ℝ) = (q.num : ℝ) := by
      exact_mod_cast hnum_eq
    have hdenR : ((q.den / g : Nat) : ℝ) * (g : ℝ) = (q.den : ℝ) := by
      exact_mod_cast hden_eq
    have hg_ne : (g : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hg)
    have hqden_ne : (q.den : ℝ) ≠ 0 := ne_of_gt (Q.den_pos_real q)
    have hd_ne : ((q.den / g : Nat) : ℝ) ≠ 0 := by
      intro h0; rw [h0, zero_mul] at hdenR; exact hqden_ne hdenR.symm
    rw [div_eq_div_iff hd_ne hqden_ne]
    calc ((q.num / (g : Int) : Int) : ℝ) * (q.den : ℝ)
        = ((q.num / (g : Int) : Int) : ℝ) * (((q.den / g : Nat) : ℝ) * (g : ℝ)) := by rw [hdenR]
      _ = (((q.num / (g : Int) : Int) : ℝ) * (g : ℝ)) * ((q.den / g : Nat) : ℝ) := by ring
      _ = (q.num : ℝ) * ((q.den / g : Nat) : ℝ) := by rw [hnumR]
  · rfl

lemma Q.toReal_mkNorm (num : Int) (den : Nat) (h : den > 0) :
    (Q.mkNorm num den h).toReal = (num : ℝ) / (den : ℝ) := by
  unfold Q.mkNorm
  rw [Q.toReal_norm]
  rfl

lemma Q.toReal_ofNat (n : Nat) : (Q.ofNat n).toReal = (n : ℝ) := by
  unfold Q.ofNat Q.toReal; simp

lemma Q.toReal_add (a b : Q) : (Q.add a b).toReal = a.toReal + b.toReal := by
  unfold Q.add
  rw [Q.toReal_norm]
  unfold Q.toReal
  dsimp only
  have ha : (a.den : ℝ) ≠ 0 := ne_of_gt (Q.den_pos_real a)
  have hb : (b.den : ℝ) ≠ 0 := ne_of_gt (Q.den_pos_real b)
  push_cast
  field_simp [ha, hb]

lemma Q.toReal_sub (a b : Q) : (Q.sub a b).toReal = a.toReal - b.toReal := by
  unfold Q.sub
  rw [Q.toReal_norm]
  unfold Q.toReal
  dsimp only
  have ha : (a.den : ℝ) ≠ 0 := ne_of_gt (Q.den_pos_real a)
  have hb : (b.den : ℝ) ≠ 0 := ne_of_gt (Q.den_pos_real b)
  push_cast
  field_simp [ha, hb]

lemma Q.toReal_mul (a b : Q) : (Q.mul a b).toReal = a.toReal * b.toReal := by
  unfold Q.mul
  rw [Q.toReal_norm]
  unfold Q.toReal
  dsimp only
  have ha : (a.den : ℝ) ≠ 0 := ne_of_gt (Q.den_pos_real a)
  have hb : (b.den : ℝ) ≠ 0 := ne_of_gt (Q.den_pos_real b)
  push_cast
  field_simp [ha, hb]

lemma Q.toReal_sq (a : Q) : (Q.sq a).toReal = (a.toReal) ^ 2 := by
  unfold Q.sq; rw [Q.toReal_mul]; ring

lemma Q.toReal_divPos (a b : Q) (hb : b.num > 0) :
    (Q.divPos a b hb).toReal = a.toReal / b.toReal := by
  unfold Q.divPos
  rw [Q.toReal_norm]
  unfold Q.toReal
  dsimp only
  have ha : (a.den : ℝ) ≠ 0 := ne_of_gt (Q.den_pos_real a)
  have hbd : (b.den : ℝ) ≠ 0 := ne_of_gt (Q.den_pos_real b)
  have hbn : (b.num : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (ne_of_gt hb)
  have htoNat : ((b.num.toNat : Nat) : ℝ) = (b.num : ℝ) := by
    have : ((b.num.toNat : Nat) : Int) = b.num := Int.toNat_of_nonneg (le_of_lt hb)
    exact_mod_cast this
  push_cast
  rw [htoNat]
  field_simp [ha, hbd, hbn]

lemma Q.num_pos_of_toReal_pos {b : Q} (hb : 0 < b.toReal) : b.num > 0 := by
  unfold Q.toReal at hb
  have hbd : (0 : ℝ) < (b.den : ℝ) := Q.den_pos_real b
  have hbn : (0 : ℝ) < (b.num : ℝ) := (div_pos_iff_of_pos_right hbd).mp hb
  exact_mod_cast hbn

lemma Q.toReal_divSafe (a b : Q) (hb : 0 < b.toReal) :
    (Q.divSafe a b).toReal = a.toReal / b.toReal := by
  unfold Q.divSafe
  have hbn : b.num > 0 := Q.num_pos_of_toReal_pos hb
  simp only [hbn, ↓reduceDIte]
  exact Q.toReal_divPos a b hbn

lemma Q.toReal_lt_iff (a b : Q) : Q.lt a b = true ↔ a.toReal < b.toReal := by
  unfold Q.lt Q.toReal
  rw [decide_eq_true_iff, div_lt_div_iff₀ (Q.den_pos_real a) (Q.den_pos_real b)]
  constructor
  · intro h; exact_mod_cast h
  · intro h; exact_mod_cast h

lemma Q.toReal_le_iff (a b : Q) : Q.le a b = true ↔ a.toReal ≤ b.toReal := by
  unfold Q.le Q.toReal
  rw [decide_eq_true_iff, div_le_div_iff₀ (Q.den_pos_real a) (Q.den_pos_real b)]
  constructor
  · intro h; exact_mod_cast h
  · intro h; exact_mod_cast h

lemma Q.toReal_max (a b : Q) : (Q.max a b).toReal = Max.max a.toReal b.toReal := by
  unfold Q.max
  by_cases h : Q.le a b = true
  · simp only [h, ↓reduceIte]
    exact (max_eq_right ((Q.toReal_le_iff a b).mp h)).symm
  · simp only [h, Bool.false_eq_true, ↓reduceIte]
    have hgt : b.toReal < a.toReal := lt_of_not_ge (fun hle => h ((Q.toReal_le_iff a b).mpr hle))
    exact (max_eq_left (le_of_lt hgt)).symm

lemma Q.toReal_min (a b : Q) : (Q.min a b).toReal = Min.min a.toReal b.toReal := by
  unfold Q.min
  by_cases h : Q.le a b = true
  · simp only [h, ↓reduceIte]
    exact (min_eq_left ((Q.toReal_le_iff a b).mp h)).symm
  · simp only [h, Bool.false_eq_true, ↓reduceIte]
    have hgt : b.toReal < a.toReal := lt_of_not_ge (fun hle => h ((Q.toReal_le_iff a b).mpr hle))
    exact (min_eq_right (le_of_lt hgt)).symm

/-! ## Section 2: Pure-Kernel `decide` Rational Certificates -/

def checkSOS (a M b1 b0 A sh rem : Q) : Bool :=
  let c3_ok := Q.eq (Q.sub (Q.ofNat 2) a) (Q.mul (Q.ofNat 2) b1)
  let c2_ok := Q.eq (Q.sub (Q.ofNat 1) (Q.mul (Q.ofNat 2) a))
                    (Q.add (Q.add (Q.sq b1) (Q.mul (Q.ofNat 2) b0)) A)
  let c1_ok := Q.eq (Q.sub (Q.ofNat 0) a)
                    (Q.add (Q.mul (Q.mul (Q.ofNat 2) b1) b0) (Q.mul (Q.mul (Q.ofNat 2) A) sh))
  let c0_ok := Q.eq M (Q.add (Q.add (Q.sq b0) (Q.mul A (Q.sq sh))) rem)
  let pos_ok := Q.lt (Q.ofNat 0) a && Q.lt (Q.ofNat 0) A && Q.lt (Q.ofNat 0) rem
  c3_ok && c2_ok && c1_ok && c0_ok && pos_ok

theorem sos_P2_verified :
    checkSOS (Q.mkNorm 2 1) (Q.mkNorm 97 20)
             (Q.mkNorm 0 1) (Q.mkNorm (-93) 50)
             (Q.mkNorm 18 25) (Q.mkNorm (-25) 18) (Q.mkNorm 17 11250) = true := by
  decide

theorem sos_P173_verified :
    checkSOS (Q.mkNorm 173 100) (Q.mkNorm 1543 500)
             (Q.mkNorm 27 200) (Q.mkNorm (-38) 25)
             (Q.mkNorm 22471 40000) (Q.mkNorm (-26392) 22471) (Q.mkNorm 7533 11235500) = true := by
  decide

theorem sos_P85_verified :
    checkSOS (Q.mkNorm 8 5) (Q.mkNorm 2431 1000)
             (Q.mkNorm 1 5) (Q.mkNorm (-34) 25)
             (Q.mkNorm 12 25) (Q.mkNorm (-11) 10) (Q.mkNorm 3 5000) = true := by
  decide

/-- Single-layer uniform rational computation for Regime A (`k ≥ 80`). -/
def layerK80 (al et : Q) : Q × Q × Bool :=
  let E := Q.mkNorm 56 25
  let vMax := Q.mkNorm 5531 25000
  let rLo := Q.mkNorm 799 80
  let rHi := Q.mkNorm 11 1
  let kRatio := Q.mkNorm 80 79
  let invK := Q.mkNorm 1 80
  let inv2K := Q.mkNorm 1 160
  let muG := Q.mkNorm 1 9
  let one := Q.ofNat 1
  let oma := Q.sub one al
  let dMax := Q.divSafe vMax (Q.add vMax (Q.sq oma))
  let mLow := Q.sub (Q.mul (Q.ofNat 9) al) one
  let rhoLo := Q.sub et inv2K
  let rhoHi := Q.add et inv2K
  let fLo := Q.divSafe (Q.sub rLo one) (Q.sub rLo rhoLo)
  let fHi := Q.divSafe (Q.sub rHi one) (Q.sub rHi rhoHi)
  let gHi := Q.divSafe (Q.sub one rhoLo) (Q.sub rLo rhoLo)
  let muLow := Q.sub (Q.mul (Q.mul fLo rhoLo) mLow) gHi
  let b1 := Q.mul (Q.mul (Q.mul (Q.sq fHi) rhoHi) (Q.sub one rhoHi)) kRatio
  let b2 := Q.mul gHi (Q.divSafe (Q.sub rHi one) (Q.sub (Q.sub rHi rhoHi) invK))
  let vHi := Q.mul (Q.max b2 (Q.add b1 (Q.mul b2 (Q.sub one rhoLo)))) E
  let pLow := Q.divSafe (Q.sq muLow) (Q.add (Q.sq muLow) vHi)
  let lamHi := Q.mul rhoHi fHi
  let epsHi := Q.sq (Q.divSafe lamHi (Q.sub pLow muG))
  let ok := Q.lt (Q.ofNat 0) muLow && Q.lt muG pLow && Q.lt epsHi one
  (dMax, epsHi, ok)

def checkUniformK80 : Bool :=
  let c0Low := Q.mkNorm 571 1000
  let one := Q.ofNat 1
  let (d1, e1, ok1) := layerK80 (Q.mkNorm 2 5) (Q.mkNorm 19 50)
  let (d2, e2, ok2) := layerK80 (Q.mkNorm 11 20) (Q.mkNorm 1 4)
  let (d3, e3, ok3) := layerK80 (Q.mkNorm 7 10) (Q.mkNorm 9 50)
  let rhs := Q.add d1 (Q.add (Q.mul (Q.sub d2 d1) e1)
                       (Q.add (Q.mul (Q.sub d3 d2) e2)
                              (Q.mul (Q.sub one d3) e3)))
  ok1 && ok2 && ok3 && Q.le d1 d2 && Q.le d2 d3 && Q.le d3 one && Q.lt rhs c0Low

theorem uniform_step3_k_ge_80_verified : checkUniformK80 = true := by
  decide

/-- Per-`k` uniform rational Weak MMS lower bound `c0(10k - 1, k)` for `k ≥ 2`. -/
def c0LoQ (k : Nat) : Q :=
  let cStar := Q.mkNorm 45 97
  let mw := 10 * k - 1
  let c0N : Int := ((mw - k : Nat) : Int) * ((mw - 2 : Nat) : Int) * ((mw - 3 : Nat) : Int)
  let c0D : Nat := (mw - 1) * (3 * k * k + mw * mw + 3 - 3 * k * mw - 2 * mw)
  Q.mul cStar (Q.mkNorm c0N (if c0D > 0 then c0D else 1) (by split <;> omega))

/-- Per-`k` uniform rational variance upper bound `v_YU(10k, k)` for `k ≥ 2`. -/
def vHiYUQ (k : Nat) (hk : k ≥ 2) : Q :=
  let E := Q.mkNorm 56 25
  Q.mul (Q.mkNorm (((k - 1) * (8 * k) : Nat) : Int)
                  ((9 * k - 1) * (9 * k - 2))
                  (by have : 9 * k - 1 > 0 := by omega
                      have : 9 * k - 2 > 0 := by omega
                      exact Nat.mul_pos ‹_› ‹_›)) E

/-- Single-layer per-`k` uniform rational computation for Regime B (`2 ≤ k ≤ 79`). -/
def evalLayerK (k : Nat) (hk : k ≥ 2) (alNum alDen etNum etDen : Nat)
    (h1 : alDen > 0) (_h2 : etDen > 0) : Q × Q × Bool :=
  let E := Q.mkNorm 56 25
  let vHiYU := vHiYUQ k hk
  let muG := Q.mkNorm 1 9
  let one := Q.ofNat 1
  let al := Q.mkNorm (alNum : Int) alDen h1
  let oma := Q.sub one al
  let d := Q.divSafe vHiYU (Q.add vHiYU (Q.sq oma))
  let mLo := Q.sub (Q.mul al (Q.mkNorm ((9 * k - 1 : Nat) : Int) (k - 1) (by omega))) one
  if Q.lt (Q.mul (Q.ofNat k) E) (Q.sq mLo) then
    (d, Q.ofNat 0, Q.lt (Q.ofNat 0) mLo)
  else
    let sRaw := (2 * etNum * k + etDen) / (2 * etDen)
    let s := if sRaw < 1 then 1 else if sRaw ≥ k then k - 1 else sRaw
    let fLo := Q.mkNorm ((9 * k - 1 : Nat) : Int)
      (if 10 * k - 1 > s then 10 * k - 1 - s else 1) (by split <;> omega)
    let fHi := Q.mkNorm ((10 * k - 2 : Nat) : Int)
      (if 11 * k - 2 > s then 11 * k - 2 - s else 1) (by split <;> omega)
    let gHi := Q.mkNorm ((k - s : Nat) : Int)
      (if 10 * k - 1 > s then 10 * k - 1 - s else 1) (by split <;> omega)
    let sk := Q.mkNorm (s : Int) k (by omega)
    let muLo := Q.sub (Q.mul (Q.mul fLo sk) mLo) gHi
    let b1 := Q.mul (Q.sq fHi) (Q.mkNorm ((s * (k - s) : Nat) : Int) (k * (k - 1))
                               (by have : k > 0 := by omega
                                   have : k - 1 > 0 := by omega
                                   exact Nat.mul_pos ‹_› ‹_›))
    let b2 := Q.mul gHi (Q.mkNorm ((10 * k - 2 : Nat) : Int)
      (if 11 * k - 3 > s then 11 * k - 3 - s else 1) (by split <;> omega))
    let vUp := Q.mul (Q.max b2 (Q.add b1 (Q.mul b2 (Q.sub one sk)))) E
    let pLo := Q.divSafe (Q.sq muLo) (Q.add (Q.sq muLo) vUp)
    let lamHi := Q.mul sk fHi
    let eps := Q.min one (Q.sq (Q.divSafe lamHi (Q.sub pLo muG)))
    (d, eps, Q.lt (Q.ofNat 0) mLo && Q.lt (Q.ofNat 0) muLo && Q.lt muG pLo)

def checkUniformForK (k : Nat) : Bool :=
  if hk : k ≥ 2 then
    let c0Lo := c0LoQ k
    let one := Q.ofNat 1
    let (d1, e1, ok1) := evalLayerK k hk 2 5 19 50 (by decide) (by decide)
    let (d2, e2, ok2) := evalLayerK k hk 11 20 1 4 (by decide) (by decide)
    let (d3, e3, ok3) := evalLayerK k hk 7 10 9 50 (by decide) (by decide)
    let rhs := Q.add d1 (Q.add (Q.mul (Q.sub d2 d1) e1)
                         (Q.add (Q.mul (Q.sub d3 d2) e2)
                                (Q.mul (Q.sub one d3) e3)))
    ok1 && ok2 && ok3 && Q.le d1 d2 && Q.le d2 d3 && Q.le d3 one && Q.lt rhs c0Lo
  else false

/-- Fail-closed fuel-safe range checker (`| _, 0 => false`). -/
def checkRangeLoop (kHi : Nat) : Nat → Nat → Bool
  | _, 0 => false
  | k, fuel' + 1 =>
      if k > kHi then true
      else if checkUniformForK k then checkRangeLoop kHi (k + 1) fuel'
      else false

def checkRangeUniformK (kLo kHi : Nat) : Bool :=
  checkRangeLoop kHi kLo (kHi - kLo + 2)

theorem step3_k_2_to_21_verified  : checkRangeUniformK 2 21 = true := by decide
theorem step3_k_22_to_41_verified : checkRangeUniformK 22 41 = true := by decide
theorem step3_k_42_to_61_verified : checkRangeUniformK 42 61 = true := by decide
theorem step3_k_62_to_79_verified : checkRangeUniformK 62 79 = true := by decide

lemma checkRangeLoop_spec {kHi : Nat} :
    ∀ (fuel k : Nat), checkRangeLoop kHi k fuel = true →
      ∀ j, k ≤ j → j ≤ kHi → checkUniformForK j = true := by
  intro fuel
  induction fuel with
  | zero => intro k h; simp [checkRangeLoop] at h
  | succ fuel' ih =>
    intro k h j hkj hjkHi
    unfold checkRangeLoop at h
    split_ifs at h with hgt hchk
    · omega
    · by_cases heq : j = k
      · subst heq; exact hchk
      · exact ih (k + 1) h j (by omega) hjkHi

theorem step3_all_k_2_to_79 (k : Nat) (hk2 : 2 ≤ k) (hk79 : k ≤ 79) :
    checkUniformForK k = true := by
  by_cases h1 : k ≤ 21
  · exact checkRangeLoop_spec _ _ step3_k_2_to_21_verified k hk2 h1
  · by_cases h2 : k ≤ 41
    · exact checkRangeLoop_spec _ _ step3_k_22_to_41_verified k (by omega) h2
    · by_cases h3 : k ≤ 61
      · exact checkRangeLoop_spec _ _ step3_k_42_to_61_verified k (by omega) h3
      · exact checkRangeLoop_spec _ _ step3_k_62_to_79_verified k (by omega) hk79

/-! ## Section 3: Soundness of Regime A (`k ≥ 80`) and Regime B (`2 ≤ k ≤ 79`) -/

/-- Immediate escape when `μ(G_+) ≥ k / (n - k)`: then `|G_+| ≥ C(n - 1, k - 1) ≥ |B_-|`. -/
lemma bMinus_le_gPlus_of_large_muG {α : Type*} [DecidableEq α]
    {n k : ℕ} (hk : 2 ≤ k) (hn : 10 * k ≤ n)
    {V : Finset α} (hVcard : V.card = n - 1) (x : α → ℝ)
    (hlarge : (k : ℝ) / ((n : ℝ) - k) ≤
      (((V.powersetCard k).filter (fun U => 0 ≤ ∑ i ∈ U, x i)).card : ℝ) /
        (Nat.choose (n - 1) k : ℝ)) :
    ((V.powersetCard (k - 1)).filter (fun T => 1 + ∑ i ∈ T, x i < 0)).card ≤
    ((V.powersetCard k).filter (fun U => 0 ≤ ∑ i ∈ U, x i)).card := by
  have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hnR : 10 * (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hCk_pos : (0 : ℝ) < (Nat.choose (n - 1) k : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : k ≤ n - 1)
  have hstep := choose_pred_mul_eq (n := n) (k := k) (by omega) (by omega)
  have hnk_pos : (0 : ℝ) < (n : ℝ) - k := by linarith
  have hch_eq : (Nat.choose (n - 1) (k - 1) : ℝ) =
      ((k : ℝ) / ((n : ℝ) - k)) * (Nat.choose (n - 1) k : ℝ) := by
    rw [div_mul_eq_mul_div, eq_div_iff (ne_of_gt hnk_pos)]; linarith
  have hG_ge : (Nat.choose (n - 1) (k - 1) : ℝ) ≤
      (((V.powersetCard k).filter (fun U => 0 ≤ ∑ i ∈ U, x i)).card : ℝ) := by
    rw [hch_eq]
    have hmul := mul_le_mul_of_nonneg_right hlarge (le_of_lt hCk_pos)
    rwa [div_mul_cancel₀ _ (ne_of_gt hCk_pos)] at hmul
  have hG_nat : Nat.choose (n - 1) (k - 1) ≤
      ((V.powersetCard k).filter (fun U => 0 ≤ ∑ i ∈ U, x i)).card := by exact_mod_cast hG_ge
  have hB_le : ((V.powersetCard (k - 1)).filter (fun T => 1 + ∑ i ∈ T, x i < 0)).card ≤
      Nat.choose (n - 1) (k - 1) := by
    calc _ ≤ (V.powersetCard (k - 1)).card := Finset.card_le_card (Finset.filter_subset _ _)
      _ = Nat.choose (n - 1) (k - 1) := by rw [Finset.card_powersetCard, hVcard]
  exact le_trans hB_le hG_nat

/-- Helper translating the rational `layerK80` evaluation to `ℝ`, isolated from `Finset`/`linarith` contexts. -/
private lemma layerK80_toReal
    (alNum alDen etNum etDen : Nat) (h1 : alDen > 0) (h2 : etDen > 0)
    (het_lo : 0 < (etNum : ℝ) / (etDen : ℝ) - 1 / 160)
    (het_hi : (etNum : ℝ) / (etDen : ℝ) + 1 / 160 < 1 / 2)
    (hok : (layerK80 (Q.mkNorm (alNum : Int) alDen h1) (Q.mkNorm (etNum : Int) etDen h2)).2.2 = true) :
    let al : ℝ := (alNum : ℝ) / (alDen : ℝ)
    let et : ℝ := (etNum : ℝ) / (etDen : ℝ)
    let rhoLo : ℝ := et - 1 / 160
    let rhoHi : ℝ := et + 1 / 160
    let rLo : ℝ := 799 / 80
    let rHi : ℝ := 11
    let fLo : ℝ := (rLo - 1) / (rLo - rhoLo)
    let fHi : ℝ := (rHi - 1) / (rHi - rhoHi)
    let gHi : ℝ := (1 - rhoLo) / (rLo - rhoLo)
    let mLow : ℝ := 9 * al - 1
    let muLow : ℝ := fLo * rhoLo * mLow - gHi
    let b1Q : ℝ := fHi ^ 2 * rhoHi * (1 - rhoHi) * (80 / 79)
    let b2Q : ℝ := gHi * ((rHi - 1) / (rHi - rhoHi - 1 / 80))
    let vHi : ℝ := max b2Q (b1Q + b2Q * (1 - rhoLo)) * (56 / 25)
    let pLow : ℝ := muLow ^ 2 / (muLow ^ 2 + vHi)
    let lamHi : ℝ := rhoHi * fHi
    let epsHi : ℝ := (lamHi / (pLow - 1 / 9)) ^ 2
    let dMax : ℝ := (5531 / 25000 : ℝ) / ((5531 / 25000 : ℝ) + (1 - al) ^ 2)
    let res := layerK80 (Q.mkNorm (alNum : Int) alDen h1) (Q.mkNorm (etNum : Int) etDen h2)
    (0 < muLow) ∧ ((1 / 9 : ℝ) < pLow) ∧ (res.1.toReal = dMax) ∧ (res.2.1.toReal = epsHi) := by
  intro al et rhoLo rhoHi rLo rHi fLo fHi gHi mLow muLow b1Q b2Q vHi pLow lamHi epsHi dMax res
  let alQ := Q.mkNorm (alNum : Int) alDen h1
  let etQ := Q.mkNorm (etNum : Int) etDen h2
  have halQ : alQ.toReal = al := by simp only [alQ, al, Q.toReal_mkNorm]; push_cast; rfl
  have hetQ : etQ.toReal = et := by simp only [etQ, et, Q.toReal_mkNorm]; push_cast; rfl
  have hd_den : 0 < (5531 / 25000 : ℝ) + (1 - al) ^ 2 := by positivity
  have hrhoLo_pos : 0 < rhoLo := het_lo
  have hrhoHi_lt : rhoHi < 1 / 2 := het_hi
  have hrho_lo_hi : rhoLo < rhoHi := by simp only [rhoLo, rhoHi]; linarith only []
  have hrLo_sub : 0 < rLo - rhoLo := by simp only [rLo]; linarith only [hrho_lo_hi, hrhoHi_lt]
  have hrHi_sub : 0 < rHi - rhoHi := by simp only [rHi]; linarith only [hrhoHi_lt]
  have hrHi_sub2 : 0 < rHi - rhoHi - 1 / 80 := by simp only [rHi]; linarith only [hrhoHi_lt]
  have h1_rhoLo : 0 < 1 - rhoLo := by linarith only [hrho_lo_hi, hrhoHi_lt]
  have hb2Q_pos : 0 < b2Q := by
    have hrHi1 : 0 < rHi - 1 := by simp only [rHi]; norm_num
    have hgHi_pos : 0 < gHi := div_pos h1_rhoLo hrLo_sub
    exact mul_pos hgHi_pos (div_pos hrHi1 hrHi_sub2)
  have hvHi_pos : 0 < vHi := by
    have : 0 < max b2Q (b1Q + b2Q * (1 - rhoLo)) := lt_of_lt_of_le hb2Q_pos (le_max_left _ _)
    simp only [vHi]; positivity
  let rhoLoQ := Q.sub etQ (Q.mkNorm 1 160)
  let rhoHiQ := Q.add etQ (Q.mkNorm 1 160)
  let rLoQ := Q.mkNorm 799 80
  let rHiQ := Q.mkNorm 11 1
  let fLoQ := Q.divSafe (Q.sub rLoQ (Q.ofNat 1)) (Q.sub rLoQ rhoLoQ)
  let fHiQ := Q.divSafe (Q.sub rHiQ (Q.ofNat 1)) (Q.sub rHiQ rhoHiQ)
  let gHiQ := Q.divSafe (Q.sub (Q.ofNat 1) rhoLoQ) (Q.sub rLoQ rhoLoQ)
  let mLowQ := Q.sub (Q.mul (Q.ofNat 9) alQ) (Q.ofNat 1)
  let muLowQ := Q.sub (Q.mul (Q.mul fLoQ rhoLoQ) mLowQ) gHiQ
  let b1QQ := Q.mul (Q.mul (Q.mul (Q.sq fHiQ) rhoHiQ) (Q.sub (Q.ofNat 1) rhoHiQ)) (Q.mkNorm 80 79)
  let b2QQ := Q.mul gHiQ (Q.divSafe (Q.sub rHiQ (Q.ofNat 1)) (Q.sub (Q.sub rHiQ rhoHiQ) (Q.mkNorm 1 80)))
  let vHiQ := Q.mul (Q.max b2QQ (Q.add b1QQ (Q.mul b2QQ (Q.sub (Q.ofNat 1) rhoLoQ)))) (Q.mkNorm 56 25)
  let pLowQ := Q.divSafe (Q.sq muLowQ) (Q.add (Q.sq muLowQ) vHiQ)
  let lamHiQ := Q.mul rhoHiQ fHiQ
  let epsHiQ := Q.sq (Q.divSafe lamHiQ (Q.sub pLowQ (Q.mkNorm 1 9)))
  let dMaxQ := Q.divSafe (Q.mkNorm 5531 25000) (Q.add (Q.mkNorm 5531 25000) (Q.sq (Q.sub (Q.ofNat 1) alQ)))
  have hres_def : res = (dMaxQ, epsHiQ, Q.lt (Q.ofNat 0) muLowQ && Q.lt (Q.mkNorm 1 9) pLowQ && Q.lt epsHiQ (Q.ofNat 1)) := rfl
  have hrhoLoQ : rhoLoQ.toReal = rhoLo := by
    simp only [rhoLoQ, rhoLo, Q.toReal_sub, hetQ, Q.toReal_mkNorm]; push_cast; ring
  have hrhoHiQ : rhoHiQ.toReal = rhoHi := by
    simp only [rhoHiQ, rhoHi, Q.toReal_add, hetQ, Q.toReal_mkNorm]; push_cast; ring
  have hrLoQ : rLoQ.toReal = rLo := by
    simp only [rLoQ, rLo, Q.toReal_mkNorm]; push_cast; ring
  have hrHiQ : rHiQ.toReal = rHi := by
    simp only [rHiQ, rHi, Q.toReal_mkNorm]; push_cast; ring
  have hfLoQ : fLoQ.toReal = fLo := by
    have hd : 0 < (Q.sub rLoQ rhoLoQ).toReal := by rw [Q.toReal_sub, hrLoQ, hrhoLoQ]; exact hrLo_sub
    simp only [fLoQ, fLo, Q.toReal_divSafe _ _ hd, Q.toReal_sub, hrLoQ, hrhoLoQ, Q.toReal_ofNat]; push_cast; rfl
  have hfHiQ : fHiQ.toReal = fHi := by
    have hd : 0 < (Q.sub rHiQ rhoHiQ).toReal := by rw [Q.toReal_sub, hrHiQ, hrhoHiQ]; exact hrHi_sub
    simp only [fHiQ, fHi, Q.toReal_divSafe _ _ hd, Q.toReal_sub, hrHiQ, hrhoHiQ, Q.toReal_ofNat]; push_cast; rfl
  have hgHiQ : gHiQ.toReal = gHi := by
    have hd : 0 < (Q.sub rLoQ rhoLoQ).toReal := by rw [Q.toReal_sub, hrLoQ, hrhoLoQ]; exact hrLo_sub
    simp only [gHiQ, gHi, Q.toReal_divSafe _ _ hd, Q.toReal_sub, hrLoQ, hrhoLoQ, Q.toReal_ofNat]; push_cast; rfl
  have hmLowQ : mLowQ.toReal = mLow := by
    simp only [mLowQ, mLow, Q.toReal_sub, Q.toReal_mul, Q.toReal_ofNat, halQ]; push_cast; rfl
  have hmuLowQ : muLowQ.toReal = muLow := by
    simp only [muLowQ, muLow, Q.toReal_sub, Q.toReal_mul, hfLoQ, hrhoLoQ, hmLowQ, hgHiQ]
  have hb1QQ : b1QQ.toReal = b1Q := by
    simp only [b1QQ, b1Q, Q.toReal_mul, Q.toReal_sq, Q.toReal_sub, Q.toReal_ofNat, Q.toReal_mkNorm, hfHiQ, hrhoHiQ]
    push_cast; rfl
  have hb2QQ : b2QQ.toReal = b2Q := by
    have hd : 0 < (Q.sub (Q.sub rHiQ rhoHiQ) (Q.mkNorm 1 80)).toReal := by
      simp only [Q.toReal_sub, hrHiQ, hrhoHiQ, Q.toReal_mkNorm]; push_cast; exact hrHi_sub2
    simp only [b2QQ, b2Q, Q.toReal_mul, Q.toReal_divSafe _ _ hd, Q.toReal_sub, Q.toReal_ofNat, Q.toReal_mkNorm,
      hgHiQ, hrHiQ, hrhoHiQ]
    push_cast; rfl
  have hvHiQ : vHiQ.toReal = vHi := by
    simp only [vHiQ, vHi, Q.toReal_mul, Q.toReal_max, Q.toReal_add, Q.toReal_sub, Q.toReal_ofNat, Q.toReal_mkNorm,
      hb1QQ, hb2QQ, hrhoLoQ]
    push_cast; rfl
  have hpLowQ : pLowQ.toReal = pLow := by
    have hd : 0 < (Q.add (Q.sq muLowQ) vHiQ).toReal := by
      rw [Q.toReal_add, Q.toReal_sq, hmuLowQ, hvHiQ]; positivity
    simp only [pLowQ, pLow, Q.toReal_divSafe _ _ hd, Q.toReal_add, Q.toReal_sq, hmuLowQ, hvHiQ]
  have hok_split : Q.lt (Q.ofNat 0) muLowQ = true ∧ Q.lt (Q.mkNorm 1 9) pLowQ = true := by
    change res.2.2 = true at hok
    rw [hres_def] at hok
    simp only [Bool.and_eq_true] at hok
    exact ⟨hok.1.1, hok.1.2⟩
  have hmuLow_pos : 0 < muLow := by
    have h := (Q.toReal_lt_iff _ _).mp hok_split.1
    rw [Q.toReal_ofNat, hmuLowQ] at h; push_cast at h; exact h
  have hpLow_gt : (1 / 9 : ℝ) < pLow := by
    have h := (Q.toReal_lt_iff _ _).mp hok_split.2
    rw [Q.toReal_mkNorm, hpLowQ] at h; push_cast at h; exact h
  have hdMax_eq : res.1.toReal = dMax := by
    rw [hres_def]
    dsimp only [dMaxQ, dMax]
    have hden : 0 < (Q.add (Q.mkNorm 5531 25000) (Q.sq (Q.sub (Q.ofNat 1) alQ))).toReal := by
      simp only [Q.toReal_add, Q.toReal_sq, Q.toReal_sub, Q.toReal_ofNat, Q.toReal_mkNorm, halQ]
      push_cast; exact hd_den
    rw [Q.toReal_divSafe _ _ hden]
    simp only [Q.toReal_add, Q.toReal_sq, Q.toReal_sub, Q.toReal_ofNat, Q.toReal_mkNorm, halQ]
    push_cast; rfl
  have hepsHi_eq : res.2.1.toReal = epsHi := by
    rw [hres_def]
    dsimp only [epsHiQ, epsHi]
    have hgap : 0 < (Q.sub pLowQ (Q.mkNorm 1 9)).toReal := by
      rw [Q.toReal_sub, hpLowQ, Q.toReal_mkNorm]; push_cast; linarith
    rw [Q.toReal_sq, Q.toReal_divSafe _ _ hgap, Q.toReal_sub, hpLowQ, Q.toReal_mkNorm]
    simp only [lamHiQ, lamHi, Q.toReal_mul, hrhoHiQ, hfHiQ]
    push_cast; rfl
  exact ⟨hmuLow_pos, hpLow_gt, hdMax_eq, hepsHi_eq⟩

/-- Pure-real Down-Up monotonicity helper for Regime A (`k ≥ 80`), keeping `layerK80_sound` small and fast. -/
private lemma layerK80_tail_bound_real {α : Type*} [DecidableEq α]
    {n k s : ℕ} (hk : 80 ≤ k) (hn1 : 10 * k ≤ n) (hn2 : n ≤ 11 * k - 1)
    (hs1 : 1 ≤ s) (hsk : s ≤ k - 1)
    {V : Finset α} (hVcard : V.card = n - 1) (x : α → ℝ)
    (hVsum : ∑ i ∈ V, x i = -1) (hVsq : ∑ i ∈ V, (x i) ^ 2 ≤ 56 / 25)
    (hmuG_lt : (((V.powersetCard k).filter (fun U => 0 ≤ ∑ i ∈ U, x i)).card : ℝ) /
        (Nat.choose (n - 1) k : ℝ) < (k : ℝ) / ((n : ℝ) - k))
    {al et : ℝ} (hal0 : 0 < al) (hmlo : 0 < 9 * al - 1)
    (het_lo : 0 < et - 1 / 160) (het_hi : et + 1 / 160 < 1 / 2)
    (hy_lo : et - 1 / 160 ≤ (s : ℝ) / k) (hy_hi : (s : ℝ) / k ≤ et + 1 / 160)
    (hmuLow_pos :
      0 < (799 / 80 - 1) / (799 / 80 - (et - 1 / 160)) * (et - 1 / 160) * (9 * al - 1) -
          (1 - (et - 1 / 160)) / (799 / 80 - (et - 1 / 160)))
    (hpLow_gt :
      (1 / 9 : ℝ) <
        ((799 / 80 - 1) / (799 / 80 - (et - 1 / 160)) * (et - 1 / 160) * (9 * al - 1) -
          (1 - (et - 1 / 160)) / (799 / 80 - (et - 1 / 160))) ^ 2 /
        (((799 / 80 - 1) / (799 / 80 - (et - 1 / 160)) * (et - 1 / 160) * (9 * al - 1) -
          (1 - (et - 1 / 160)) / (799 / 80 - (et - 1 / 160))) ^ 2 +
          max ((1 - (et - 1 / 160)) / (799 / 80 - (et - 1 / 160)) *
                ((11 - 1) / (11 - (et + 1 / 160) - 1 / 80)))
              (((11 - 1) / (11 - (et + 1 / 160))) ^ 2 * (et + 1 / 160) * (1 - (et + 1 / 160)) * (80 / 79) +
               (1 - (et - 1 / 160)) / (799 / 80 - (et - 1 / 160)) *
                ((11 - 1) / (11 - (et + 1 / 160) - 1 / 80)) * (1 - (et - 1 / 160))) * (56 / 25))) :
    let M : ℝ := al * (((n : ℝ) - k - 1) / ((k : ℝ) - 1)) - 1
    let G_plus := (V.powersetCard k).filter (fun U => 0 ≤ ∑ i ∈ U, x i)
    let rhoLo : ℝ := et - 1 / 160
    let rhoHi : ℝ := et + 1 / 160
    let rLo : ℝ := 799 / 80
    let rHi : ℝ := 11
    let fLo : ℝ := (rLo - 1) / (rLo - rhoLo)
    let fHi : ℝ := (rHi - 1) / (rHi - rhoHi)
    let gHi : ℝ := (1 - rhoLo) / (rLo - rhoLo)
    let mLow : ℝ := 9 * al - 1
    let muLow : ℝ := fLo * rhoLo * mLow - gHi
    let b1Q : ℝ := fHi ^ 2 * rhoHi * (1 - rhoHi) * (80 / 79)
    let b2Q : ℝ := gHi * ((rHi - 1) / (rHi - rhoHi - 1 / 80))
    let vHi : ℝ := max b2Q (b1Q + b2Q * (1 - rhoLo)) * (56 / 25)
    let pLow : ℝ := muLow ^ 2 / (muLow ^ 2 + vHi)
    let lamHi : ℝ := rhoHi * fHi
    let epsHi : ℝ := (lamHi / (pLow - 1 / 9)) ^ 2
    (((G_plus.filter (fun U => M ≤ ∑ i ∈ U, x i)).card : ℝ) ≤ epsHi * (G_plus.card : ℝ)) := by
  intro M G_plus rhoLo rhoHi rLo rHi fLo fHi gHi mLow muLow b1Q b2Q vHi pLow lamHi epsHi
  change 0 < muLow at hmuLow_pos
  change (1 / 9 : ℝ) < pLow at hpLow_gt
  have hkR : (80 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hn1R : 10 * (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hn2R : (n : ℝ) ≤ 11 * (k : ℝ) - 1 := by
    have h := (Nat.cast_le (α := ℝ)).mpr hn2
    rw [Nat.cast_sub (by omega : 1 ≤ 11 * k)] at h; push_cast at h; linarith only [h]
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith only [hkR]
  have hs_lt_k : (s : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : s < k)
  have hrhoLo_pos : 0 < rhoLo := het_lo
  have hrhoHi_lt : rhoHi < 1 / 2 := het_hi
  have hrho_lo_hi : rhoLo < rhoHi := by simp only [rhoLo, rhoHi]; linarith only []
  have hrLo_sub : 0 < rLo - rhoLo := by simp only [rLo]; linarith only [hrho_lo_hi, hrhoHi_lt]
  have hrHi_sub : 0 < rHi - rhoHi := by simp only [rHi]; linarith only [hrhoHi_lt]
  have hrHi_sub2 : 0 < rHi - rhoHi - 1 / 80 := by simp only [rHi]; linarith only [hrhoHi_lt]
  have h1_rhoLo : 0 < 1 - rhoLo := by linarith only [hrho_lo_hi, hrhoHi_lt]
  set m : ℝ := (n : ℝ) - 1
  set x_r : ℝ := m / k
  set y_r : ℝ := (s : ℝ) / k
  change rhoLo ≤ y_r at hy_lo
  change y_r ≤ rhoHi at hy_hi
  have hy_lt_half : y_r < 1 / 2 := lt_of_le_of_lt hy_hi hrhoHi_lt
  have hx_lo : rLo ≤ x_r := by
    simp only [rLo, x_r, m]
    rw [div_le_div_iff₀ (by norm_num) hk_pos]; linarith only [hkR, hn1R]
  have hx_hi : x_r ≤ rHi := by
    simp only [rHi, x_r, m]
    rw [div_le_iff₀ hk_pos]; linarith only [hn2R]
  have hx_gt1 : 0 < x_r - 1 := by
    have hx_lo' : (799 / 80 : ℝ) ≤ x_r := hx_lo
    linarith only [hx_lo']
  have hM_ge : mLow ≤ M := by
    simp only [mLow, M]
    have hk1 : 0 < (k : ℝ) - 1 := by linarith only [hkR]
    have h9 : 9 ≤ ((n : ℝ) - k - 1) / ((k : ℝ) - 1) := by
      rw [le_div_iff₀ hk1]; linarith only [hkR, hn1R]
    have hmul := mul_le_mul_of_nonneg_left h9 (le_of_lt hal0)
    linarith only [hmul]
  have hM_pos : 0 < M := lt_of_lt_of_le hmlo hM_ge
  have hms_pos : 0 < m - s := by simp only [m]; linarith only [hkR, hn1R, hs_lt_k]
  have hmk_pos : 0 < m - k := by simp only [m]; linarith only [hkR, hn1R]
  have hms1_pos : 0 < m - s - 1 := by simp only [m]; linarith only [hkR, hn1R, hs_lt_k]
  have hxy_pos : 0 < x_r - y_r := by
    have : x_r - y_r = (m - s) / k := by simp only [x_r, y_r]; ring
    rw [this]; exact div_pos hms_pos hk_pos
  have hf_eq : (m - k) / (m - s) = (x_r - 1) / (x_r - y_r) := by
    simp only [x_r, y_r]
    field_simp [ne_of_gt hk_pos, ne_of_gt hms_pos]
  have hg_eq : ((k : ℝ) - s) / (m - s) = (1 - y_r) / (x_r - y_r) := by
    simp only [x_r, y_r]
    field_simp [ne_of_gt hk_pos, ne_of_gt hms_pos]
  have hf_lo : fLo ≤ (m - k) / (m - s) := by
    rw [hf_eq]; simp only [fLo]
    rw [div_le_div_iff₀ hrLo_sub hxy_pos]
    have hid : (x_r - 1) * (rLo - rhoLo) - (rLo - 1) * (x_r - y_r) =
        (x_r - rLo) * (1 - rhoLo) + (rLo - 1) * (y_r - rhoLo) := by ring
    have h1' : 0 ≤ (x_r - rLo) * (1 - rhoLo) := mul_nonneg (sub_nonneg.mpr hx_lo) (le_of_lt h1_rhoLo)
    have h2' : 0 ≤ (rLo - 1) * (y_r - rhoLo) :=
      mul_nonneg (by simp only [rLo]; norm_num) (sub_nonneg.mpr hy_lo)
    linarith only [hid, h1', h2']
  have hf_hi : (m - k) / (m - s) ≤ fHi := by
    rw [hf_eq]; simp only [fHi]
    rw [div_le_div_iff₀ hxy_pos hrHi_sub]
    have hid : (rHi - 1) * (x_r - y_r) - (x_r - 1) * (rHi - rhoHi) =
        (rHi - x_r) * (1 - y_r) + (x_r - 1) * (rhoHi - y_r) := by ring
    have h1' : 0 ≤ (rHi - x_r) * (1 - y_r) :=
      mul_nonneg (sub_nonneg.mpr hx_hi) (by linarith only [hy_lt_half])
    have h2' : 0 ≤ (x_r - 1) * (rhoHi - y_r) :=
      mul_nonneg (le_of_lt hx_gt1) (sub_nonneg.mpr hy_hi)
    linarith only [hid, h1', h2']
  have hg_hi : ((k : ℝ) - s) / (m - s) ≤ gHi := by
    rw [hg_eq]; simp only [gHi]
    rw [div_le_div_iff₀ hxy_pos hrLo_sub]
    have hid : (1 - rhoLo) * (x_r - y_r) - (1 - y_r) * (rLo - rhoLo) =
        (x_r - rLo) * (1 - rhoLo) + (rLo - 1) * (y_r - rhoLo) := by ring
    have h1' : 0 ≤ (x_r - rLo) * (1 - rhoLo) := mul_nonneg (sub_nonneg.mpr hx_lo) (le_of_lt h1_rhoLo)
    have h2' : 0 ≤ (rLo - 1) * (y_r - rhoLo) :=
      mul_nonneg (by simp only [rLo]; norm_num) (sub_nonneg.mpr hy_lo)
    linarith only [hid, h1', h2']
  set mu_min : ℝ := ((m - k) / (m - s)) * ((s : ℝ) / k) * M - ((k : ℝ) - s) / (m - s)
  set b1 : ℝ := ((m - k) / (m - s)) ^ 2 * ((s : ℝ) * ((k : ℝ) - s)) / ((k : ℝ) * ((k : ℝ) - 1))
  set b2 : ℝ := (((k : ℝ) - s) * (m - k)) / ((m - s) * (m - s - 1))
  set v_up : ℝ := max b2 (b1 + (1 - (s : ℝ) / k) * b2) * (56 / 25)
  set p_stay : ℝ := mu_min ^ 2 / (mu_min ^ 2 + v_up)
  set lam1 : ℝ := ((s : ℝ) * (m - k)) / ((k : ℝ) * (m - s))
  have hmu_ge : muLow ≤ mu_min := by
    simp only [muLow, mu_min]
    have hfLo_nn : 0 ≤ fLo := div_nonneg (by simp only [rLo]; norm_num) (le_of_lt hrLo_sub)
    have h1' : fLo * rhoLo ≤ ((m - k) / (m - s)) * y_r :=
      mul_le_mul hf_lo hy_lo (le_of_lt hrhoLo_pos) (le_trans hfLo_nn hf_lo)
    have h2' : fLo * rhoLo * mLow ≤ ((m - k) / (m - s)) * y_r * M :=
      mul_le_mul h1' hM_ge (le_of_lt hmlo)
        (mul_nonneg (le_trans hfLo_nn hf_lo) (le_trans (le_of_lt hrhoLo_pos) hy_lo))
    exact sub_le_sub h2' hg_hi
  have hb1_le : b1 ≤ b1Q := by
    have hk1_pos : 0 < (k : ℝ) - 1 := by linarith only [hkR]
    have hb1_rew : b1 = ((m - k) / (m - s)) ^ 2 * (y_r * (1 - y_r)) * ((k : ℝ) / ((k : ℝ) - 1)) := by
      simp only [b1, y_r]
      field_simp [ne_of_gt hk_pos, ne_of_gt hk1_pos]
    rw [hb1_rew]
    simp only [b1Q]
    have hf_nn : 0 ≤ (m - k) / (m - s) := div_nonneg (le_of_lt hmk_pos) (le_of_lt hms_pos)
    have hfsq : ((m - k) / (m - s)) ^ 2 ≤ fHi ^ 2 := by
      rw [sq, sq]; exact mul_le_mul hf_hi hf_hi hf_nn (le_trans hf_nn hf_hi)
    have hy_prod : y_r * (1 - y_r) ≤ rhoHi * (1 - rhoHi) := by
      have hid : rhoHi * (1 - rhoHi) - y_r * (1 - y_r) = (rhoHi - y_r) * (1 - rhoHi - y_r) := by ring
      have hprod_nn : 0 ≤ (rhoHi - y_r) * (1 - rhoHi - y_r) :=
        mul_nonneg (sub_nonneg.mpr hy_hi) (by linarith only [hrhoHi_lt, hy_lt_half])
      linarith only [hid, hprod_nn]
    have hk_rat : (k : ℝ) / ((k : ℝ) - 1) ≤ 80 / 79 := by
      rw [div_le_div_iff₀ hk1_pos (by norm_num)]; linarith only [hkR]
    have hy_nn : 0 ≤ y_r * (1 - y_r) :=
      mul_nonneg (le_trans (le_of_lt hrhoLo_pos) hy_lo) (by linarith only [hy_lt_half])
    have h12 : ((m - k) / (m - s)) ^ 2 * (y_r * (1 - y_r)) ≤ fHi ^ 2 * (rhoHi * (1 - rhoHi)) :=
      mul_le_mul hfsq hy_prod hy_nn (sq_nonneg _)
    have h123 := mul_le_mul h12 hk_rat (div_nonneg (le_of_lt hk_pos) (le_of_lt hk1_pos))
      (mul_nonneg (sq_nonneg _) (mul_nonneg (by linarith only [hrhoLo_pos, hrho_lo_hi]) (by linarith only [hrhoHi_lt])))
    linarith only [h123]
  have hb2_le : b2 ≤ b2Q := by
    have hb2_rew : b2 = (((k : ℝ) - s) / (m - s)) * ((x_r - 1) / (x_r - y_r - 1 / k)) := by
      simp only [b2, x_r, y_r]
      field_simp [ne_of_gt hk_pos, ne_of_gt hms_pos, ne_of_gt hms1_pos]
    rw [hb2_rew]
    simp only [b2Q]
    have hden_act : 0 < x_r - y_r - 1 / k := by
      have hrew : x_r - y_r - 1 / k = (m - s - 1) / k := by simp only [x_r, y_r]; ring
      rw [hrew]; exact div_pos hms1_pos hk_pos
    have hfac2 : (x_r - 1) / (x_r - y_r - 1 / k) ≤ (rHi - 1) / (rHi - rhoHi - 1 / 80) := by
      rw [div_le_div_iff₀ hden_act hrHi_sub2]
      have hid : (rHi - 1) * (x_r - y_r - 1 / k) - (x_r - 1) * (rHi - rhoHi - 1 / 80) =
          (rHi - x_r) * (1 - y_r - 1 / k) + (x_r - 1) * ((rhoHi - y_r) + (1 / 80 - 1 / k)) := by ring
      have h1k : 1 / (k : ℝ) ≤ 1 / 80 := by
        rw [div_le_div_iff₀ hk_pos (by norm_num)]; linarith only [hkR]
      have h1' : 0 ≤ (rHi - x_r) * (1 - y_r - 1 / k) :=
        mul_nonneg (sub_nonneg.mpr hx_hi) (by linarith only [hy_lt_half, h1k])
      have h2' : 0 ≤ (x_r - 1) * ((rhoHi - y_r) + (1 / 80 - 1 / k)) :=
        mul_nonneg (le_of_lt hx_gt1) (by linarith only [hy_hi, h1k])
      linarith only [hid, h1', h2']
    have hg_nn : 0 ≤ ((k : ℝ) - s) / (m - s) := div_nonneg (by linarith only [hs_lt_k]) (le_of_lt hms_pos)
    have hfac2_nn : 0 ≤ (x_r - 1) / (x_r - y_r - 1 / k) := div_nonneg (le_of_lt hx_gt1) (le_of_lt hden_act)
    exact mul_le_mul hg_hi hfac2 hfac2_nn (le_trans hg_nn hg_hi)
  have hb2_nn : 0 ≤ b2 := by
    simp only [b2]
    have : 0 < (k : ℝ) - s := by linarith only [hs_lt_k]
    positivity
  have hv_le : v_up ≤ vHi := by
    simp only [v_up, vHi]
    apply mul_le_mul_of_nonneg_right _ (by norm_num)
    have h2 : b1 + (1 - y_r) * b2 ≤ b1Q + b2Q * (1 - rhoLo) := by
      have hprod : (1 - y_r) * b2 ≤ (1 - rhoLo) * b2Q :=
        mul_le_mul (by linarith only [hy_lo]) hb2_le hb2_nn (le_of_lt h1_rhoLo)
      linarith only [hb1_le, hprod]
    exact max_le_max hb2_le h2
  have hv_nn : 0 ≤ v_up := mul_nonneg (le_trans hb2_nn (le_max_left _ _)) (by norm_num)
  have hp_ge : pLow ≤ p_stay := cantelli_lower_mono hmuLow_pos hmu_ge hv_nn hv_le
  have hkn_le : (k : ℝ) / ((n : ℝ) - k) ≤ 1 / 9 := by
    rw [div_le_div_iff₀ (by linarith only [hkR, hn1R]) (by norm_num)]; linarith only [hn1R]
  have hp_gt : (k : ℝ) / ((n : ℝ) - k) < p_stay := lt_of_le_of_lt hkn_le (lt_of_lt_of_le hpLow_gt hp_ge)
  have htail := downUp_tail_bound (by omega) hn1 hs1 hsk hVcard x hVsum hVsq hM_pos
    (lt_of_lt_of_le hmuLow_pos hmu_ge) hp_gt hmuG_lt
  have hlam_le : lam1 ≤ lamHi := by
    have hrew : lam1 = y_r * ((m - k) / (m - s)) := by simp only [lam1, y_r]; rw [div_mul_div_comm]
    rw [hrew]; simp only [lamHi]
    have hf_nn : 0 ≤ (m - k) / (m - s) := div_nonneg (le_of_lt hmk_pos) (le_of_lt hms_pos)
    exact mul_le_mul hy_hi hf_hi hf_nn (by linarith only [hrhoLo_pos, hrho_lo_hi])
  have hlam_nn : 0 ≤ lam1 := by
    have hrew : lam1 = y_r * ((m - k) / (m - s)) := by simp only [lam1, y_r]; rw [div_mul_div_comm]
    rw [hrew]
    exact mul_nonneg (le_trans (le_of_lt hrhoLo_pos) hy_lo) (div_nonneg (le_of_lt hmk_pos) (le_of_lt hms_pos))
  have hgap1 : 0 < pLow - 1 / 9 := sub_pos.mpr hpLow_gt
  have hgap2 : 0 < p_stay - (k : ℝ) / ((n : ℝ) - k) := sub_pos.mpr hp_gt
  have hrat_le : lam1 / (p_stay - (k : ℝ) / ((n : ℝ) - k)) ≤ lamHi / (pLow - 1 / 9) := by
    rw [div_le_div_iff₀ hgap2 hgap1]
    exact mul_le_mul hlam_le (sub_le_sub hp_ge hkn_le) (le_of_lt hgap1) (le_trans hlam_nn hlam_le)
  have hsq_le : (lam1 / (p_stay - (k : ℝ) / ((n : ℝ) - k))) ^ 2 ≤ epsHi := by
    simp only [epsHi]
    have h1 : 0 ≤ lam1 / (p_stay - (k : ℝ) / ((n : ℝ) - k)) := div_nonneg hlam_nn (le_of_lt hgap2)
    rw [sq, sq]
    exact mul_le_mul hrat_le hrat_le h1 (le_trans h1 hrat_le)
  exact le_trans htail (mul_le_mul_of_nonneg_right hsq_le (Nat.cast_nonneg _))

/-- Soundness of a single Regime A (`k ≥ 80`) layer. -/
lemma layerK80_sound {α : Type*} [DecidableEq α]
    {n k : ℕ} (hk : 80 ≤ k) (hn1 : 10 * k ≤ n) (hn2 : n ≤ 11 * k - 1)
    {V : Finset α} (hVcard : V.card = n - 1) (x : α → ℝ)
    (hVsum : ∑ i ∈ V, x i = -1) (hVsq : ∑ i ∈ V, (x i) ^ 2 ≤ 56 / 25)
    (hmuG_lt : (((V.powersetCard k).filter (fun U => 0 ≤ ∑ i ∈ U, x i)).card : ℝ) /
        (Nat.choose (n - 1) k : ℝ) < (k : ℝ) / ((n : ℝ) - k))
    (alNum alDen etNum etDen : Nat) (h1 : alDen > 0) (h2 : etDen > 0)
    (hal0 : 0 < (alNum : ℝ) / (alDen : ℝ)) (hal1 : (alNum : ℝ) / (alDen : ℝ) < 1)
    (hmlo : 0 < 9 * ((alNum : ℝ) / (alDen : ℝ)) - 1)
    (het_lo : 0 < (etNum : ℝ) / (etDen : ℝ) - 1 / 160)
    (het_hi : (etNum : ℝ) / (etDen : ℝ) + 1 / 160 < 1 / 2)
    (hok : (layerK80 (Q.mkNorm (alNum : Int) alDen h1) (Q.mkNorm (etNum : Int) etDen h2)).2.2 = true) :
    let al : ℝ := (alNum : ℝ) / (alDen : ℝ)
    let M : ℝ := al * (((n : ℝ) - k - 1) / ((k : ℝ) - 1)) - 1
    let res := layerK80 (Q.mkNorm (alNum : Int) alDen h1) (Q.mkNorm (etNum : Int) etDen h2)
    let G_plus := (V.powersetCard k).filter (fun U => 0 ≤ ∑ i ∈ U, x i)
    let B_minus := (V.powersetCard (k - 1)).filter (fun T => 1 + ∑ i ∈ T, x i < 0)
    (∀ U ∈ G_plus, ∑ i ∈ U, x i < M →
      ((B_minus.filter (fun T => Disjoint T U)).card : ℝ) ≤
        res.1.toReal * (Nat.choose (n - k - 1) (k - 1) : ℝ)) ∧
    (((G_plus.filter (fun U => M ≤ ∑ i ∈ U, x i)).card : ℝ) ≤ res.2.1.toReal * (G_plus.card : ℝ)) := by
  intro al M res G_plus B_minus
  have hkR : (80 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hn1R : 10 * (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  rcases layerK80_toReal alNum alDen etNum etDen h1 h2 het_lo het_hi hok with
    ⟨hmuLow_pos, hpLow_gt, hdMax_eq, hepsHi_eq⟩
  -- Part 1: Degree bound
  constructor
  · intro U hU hSU
    rw [hdMax_eq]
    have hdeg := cantelli_deg_bound (by omega) hn1 hVcard x hVsum hVsq hal1
      (Finset.mem_filter.mp hU).1 hSU
    dsimp only at hdeg
    have hv_le : vYU n k ≤ 5531 / 25000 := vYU_le_5531_of_k_ge_80 hk hn1
    have hv_nn : 0 ≤ vYU n k := by
      unfold vYU
      have : 0 < (k : ℝ) - 1 := by linarith only [hkR]
      have : 0 < (n : ℝ) - 2 * k := by linarith only [hkR, hn1R]
      have : 0 < (n : ℝ) - k - 1 := by linarith only [hkR, hn1R]
      have : 0 < (n : ℝ) - k - 2 := by linarith only [hkR, hn1R]
      positivity
    have hd_mono : vYU n k / (vYU n k + (1 - al) ^ 2) ≤
        (5531 / 25000 : ℝ) / ((5531 / 25000 : ℝ) + (1 - al) ^ 2) :=
      cantelli_upper_mono hv_nn hv_le (show (0 : ℝ) < 1 - al by simp only [al]; linarith only [hal1]) (le_refl _)
    exact le_trans hdeg (mul_le_mul_of_nonneg_right hd_mono (Nat.cast_nonneg _))
  -- Part 2: Tail bound
  · rw [hepsHi_eq]
    let s : ℕ := (2 * etNum * k + etDen) / (2 * etDen)
    have hdiv_lo : 2 * etDen * s ≤ 2 * etNum * k + etDen := Nat.mul_div_le _ _
    have hdiv_hi : 2 * etNum * k + etDen < 2 * etDen * (s + 1) := by
      have hmod := Nat.mod_lt (2 * etNum * k + etDen) (by omega : 0 < 2 * etDen)
      have hdm := Nat.div_add_mod (2 * etNum * k + etDen) (2 * etDen)
      change 2 * etNum * k + etDen < 2 * etDen * ((2 * etNum * k + etDen) / (2 * etDen) + 1)
      rw [Nat.mul_add, mul_one]; omega
    have hetDen_pos : (0 : ℝ) < (etDen : ℝ) := by exact_mod_cast h2
    have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith only [hkR]
    have hinv : 1 / (2 * (k : ℝ)) ≤ 1 / 160 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hkR]
    have hy_lo : (etNum : ℝ) / (etDen : ℝ) - 1 / 160 ≤ (s : ℝ) / k := by
      have h1' : (2 * etNum * k + etDen : ℝ) < 2 * (etDen : ℝ) * ((s : ℝ) + 1) := by exact_mod_cast hdiv_hi
      have h2' : (etNum : ℝ) / (etDen : ℝ) - 1 / (2 * (k : ℝ)) < (s : ℝ) / k := by
        rw [div_sub_div _ _ (ne_of_gt hetDen_pos) (by positivity), div_lt_div_iff₀ (by positivity) (by positivity)]
        have hsub : 2 * (etNum : ℝ) * (k : ℝ) - (etDen : ℝ) < 2 * (etDen : ℝ) * (s : ℝ) := by linarith only [h1']
        have hm := mul_lt_mul_of_pos_right hsub hk_pos
        linarith only [hm]
      linarith only [hinv, h2']
    have hy_hi : (s : ℝ) / k ≤ (etNum : ℝ) / (etDen : ℝ) + 1 / 160 := by
      have h1' : 2 * (etDen : ℝ) * (s : ℝ) ≤ (2 * etNum * k + etDen : ℝ) := by exact_mod_cast hdiv_lo
      have h2' : (s : ℝ) / k ≤ (etNum : ℝ) / (etDen : ℝ) + 1 / (2 * (k : ℝ)) := by
        rw [div_add_div _ _ (ne_of_gt hetDen_pos) (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
        have hm := mul_le_mul_of_nonneg_right h1' (le_of_lt hk_pos)
        linarith only [hm]
      linarith only [hinv, h2']
    have hs1 : 1 ≤ s := by
      have : (0 : ℝ) < (s : ℝ) / k := lt_of_lt_of_le het_lo hy_lo
      have : (0 : ℝ) < (s : ℝ) := (div_pos_iff_of_pos_right hk_pos).mp this
      have : 0 < s := by exact_mod_cast this
      omega
    have hsk : s ≤ k - 1 := by
      have : (s : ℝ) / k < 1 / 2 := lt_of_le_of_lt hy_hi het_hi
      have : (s : ℝ) < (k : ℝ) := by
        have := (div_lt_iff₀ hk_pos).mp this
        linarith only [this, hk_pos]
      have : s < k := by exact_mod_cast this
      omega
    exact layerK80_tail_bound_real hk hn1 hn2 hs1 hsk hVcard x hVsum hVsq hmuG_lt
      hal0 hmlo het_lo het_hi hy_lo hy_hi hmuLow_pos hpLow_gt

/-- **Regime A Closure (`k ≥ 80`, `10k ≤ n ≤ 11k - 1`):**
In the heavy-positive regime, `|B_-| ≤ |G_+|`. -/
theorem mms_heavy_strip_k_ge_80 {α : Type*} [DecidableEq α]
    {n k : ℕ} (hk : 80 ≤ k) (hn1 : 10 * k ≤ n) (hn2 : n ≤ 11 * k - 1)
    {V : Finset α} (hVcard : V.card = n - 1) (x : α → ℝ)
    (hVsum : ∑ i ∈ V, x i = -1) (hVsq : ∑ i ∈ V, (x i) ^ 2 ≤ 56 / 25) :
    ((V.powersetCard (k - 1)).filter (fun T => 1 + ∑ i ∈ T, x i < 0)).card ≤
    ((V.powersetCard k).filter (fun U => 0 ≤ ∑ i ∈ U, x i)).card := by
  by_cases hmuG : (k : ℝ) / ((n : ℝ) - k) ≤
      (((V.powersetCard k).filter (fun U => 0 ≤ ∑ i ∈ U, x i)).card : ℝ) /
        (Nat.choose (n - 1) k : ℝ)
  · exact bMinus_le_gPlus_of_large_muG (by omega) hn1 hVcard x hmuG
  · push Not at hmuG
    have hcert := uniform_step3_k_ge_80_verified
    unfold checkUniformK80 at hcert
    simp only [Bool.and_eq_true] at hcert
    rcases hcert with ⟨⟨⟨⟨⟨⟨hok1, hok2⟩, hok3⟩, hd12⟩, hd23⟩, hd31⟩, hlt⟩
    have hL1 := layerK80_sound hk hn1 hn2 hVcard x hVsum hVsq hmuG 2 5 19 50 (by decide) (by decide)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hok1
    have hL2 := layerK80_sound hk hn1 hn2 hVcard x hVsum hVsq hmuG 11 20 1 4 (by decide) (by decide)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hok2
    have hL3 := layerK80_sound hk hn1 hn2 hVcard x hVsum hVsq hmuG 7 10 9 50 (by decide) (by decide)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hok3
    dsimp only at hL1 hL2 hL3
    have hmargin :
        (layerK80 (Q.mkNorm 2 5) (Q.mkNorm 19 50)).1.toReal +
        ((layerK80 (Q.mkNorm 11 20) (Q.mkNorm 1 4)).1.toReal -
          (layerK80 (Q.mkNorm 2 5) (Q.mkNorm 19 50)).1.toReal) *
          (layerK80 (Q.mkNorm 2 5) (Q.mkNorm 19 50)).2.1.toReal +
        ((layerK80 (Q.mkNorm 7 10) (Q.mkNorm 9 50)).1.toReal -
          (layerK80 (Q.mkNorm 11 20) (Q.mkNorm 1 4)).1.toReal) *
          (layerK80 (Q.mkNorm 11 20) (Q.mkNorm 1 4)).2.1.toReal +
        (1 - (layerK80 (Q.mkNorm 7 10) (Q.mkNorm 9 50)).1.toReal) *
          (layerK80 (Q.mkNorm 7 10) (Q.mkNorm 9 50)).2.1.toReal < 571 / 1000 := by
      have h := (Q.toReal_lt_iff _ _).mp hlt
      simp only [Q.toReal_add, Q.toReal_sub, Q.toReal_mul, Q.toReal_ofNat, Q.toReal_mkNorm] at h
      push_cast at h
      linarith
    have hratio_pos : (0 : ℝ) < ((n : ℝ) - k - 1) / ((k : ℝ) - 1) := by
      have hkR : (80 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have hn1R : 10 * (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
      exact div_pos (by linarith) (by linarith)
    exact abel_three_layer_closure (by omega) hn1 hVcard x hVsum
      (M1 := (2 : ℝ) / 5 * (((n : ℝ) - k - 1) / ((k : ℝ) - 1)) - 1)
      (M2 := (11 : ℝ) / 20 * (((n : ℝ) - k - 1) / ((k : ℝ) - 1)) - 1)
      (M3 := (7 : ℝ) / 10 * (((n : ℝ) - k - 1) / ((k : ℝ) - 1)) - 1)
      (by nlinarith) (by nlinarith)
      ((Q.toReal_le_iff _ _).mp hd12)
      ((Q.toReal_le_iff _ _).mp hd23)
      (by simpa [Q.toReal_ofNat] using (Q.toReal_le_iff _ _).mp hd31)
      (by norm_num)
      (c0_ge_571_of_k_ge_80 hk hn1 hn2)
      (by simpa using hL1.1) (by simpa using hL2.1) (by simpa using hL3.1)
      (by simpa using hL1.2) (by simpa using hL2.2) (by simpa using hL3.2)
      hmargin

/-- `c0LoQ k` matches `c0 (10 * k - 1) k` exactly in `ℝ` for all `k ≥ 2` (verifying zero `ℕ` underflow). -/
lemma c0LoQ_toReal {k : ℕ} (hk : 2 ≤ k) : (c0LoQ k).toReal = c0 (10 * k - 1) k := by
  unfold c0LoQ c0
  dsimp only
  have h1 : 3 * k * (10 * k - 1) + 2 * (10 * k - 1) <
      3 * k * k + (10 * k - 1) * (10 * k - 1) + 3 := by
    have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hmw : ((10 * k - 1 : ℕ) : ℝ) = 10 * (k : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ 10 * k)]; push_cast; ring
    have hreal : (3 * k * (10 * k - 1) + 2 * (10 * k - 1) : ℝ) <
        (3 * k * k + (10 * k - 1) * (10 * k - 1) + 3 : ℝ) := by
      have : ((3 * k * k + (10 * k - 1) * (10 * k - 1) + 3 : ℝ)) -
          (3 * k * (10 * k - 1) + 2 * (10 * k - 1)) = 73 * (k : ℝ) ^ 2 - 37 * k + 6 := by ring
      nlinarith
    have hnat_l : ((3 * k * (10 * k - 1) + 2 * (10 * k - 1) : ℕ) : ℝ) =
        3 * (k : ℝ) * (10 * (k : ℝ) - 1) + 2 * (10 * (k : ℝ) - 1) := by
      push_cast; rw [hmw]
    have hnat_r : ((3 * k * k + (10 * k - 1) * (10 * k - 1) + 3 : ℕ) : ℝ) =
        3 * (k : ℝ) * (k : ℝ) + (10 * (k : ℝ) - 1) * (10 * (k : ℝ) - 1) + 3 := by
      push_cast; rw [hmw]
    exact_mod_cast (by rw [hnat_l, hnat_r]; exact hreal :
      ((3 * k * (10 * k - 1) + 2 * (10 * k - 1) : ℕ) : ℝ) <
        ((3 * k * k + (10 * k - 1) * (10 * k - 1) + 3 : ℕ) : ℝ))
  have hc0D_pos : (10 * k - 1 - 1) * (3 * k * k + (10 * k - 1) * (10 * k - 1) + 3 -
      3 * k * (10 * k - 1) - 2 * (10 * k - 1)) > 0 :=
    Nat.mul_pos (by omega) (by omega)
  rw [Q.toReal_mul, Q.toReal_mkNorm, Q.toReal_mkNorm]
  simp only [hc0D_pos, ↓reduceIte]
  have hmw : ((10 * k - 1 : ℕ) : ℝ) = 10 * (k : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ 10 * k)]; push_cast; ring
  have hsub1 : ((10 * k - 1 - k : ℕ) : ℝ) = ((10 * k - 1 : ℕ) : ℝ) - (k : ℝ) :=
    Nat.cast_sub (by omega)
  have hsub2 : ((10 * k - 1 - 2 : ℕ) : ℝ) = ((10 * k - 1 : ℕ) : ℝ) - 2 := by
    rw [Nat.cast_sub (by omega)]; norm_num
  have hsub3 : ((10 * k - 1 - 3 : ℕ) : ℝ) = ((10 * k - 1 : ℕ) : ℝ) - 3 := by
    rw [Nat.cast_sub (by omega)]; norm_num
  have hsub4 : ((10 * k - 1 - 1 : ℕ) : ℝ) = ((10 * k - 1 : ℕ) : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]; norm_num
  have hsub5 : ((3 * k * k + (10 * k - 1) * (10 * k - 1) + 3 - 3 * k * (10 * k - 1) - 2 * (10 * k - 1) : ℕ) : ℝ) =
      ((10 * k - 1 : ℕ) : ℝ) ^ 2 - 3 * (k : ℝ) * ((10 * k - 1 : ℕ) : ℝ) + 3 * (k : ℝ) ^ 2 -
        2 * ((10 * k - 1 : ℕ) : ℝ) + 3 := by
    have hle1 : 3 * k * (10 * k - 1) ≤ 3 * k * k + (10 * k - 1) * (10 * k - 1) + 3 := by omega
    have hle2 : 2 * (10 * k - 1) ≤ 3 * k * k + (10 * k - 1) * (10 * k - 1) + 3 - 3 * k * (10 * k - 1) := by omega
    rw [Nat.cast_sub hle2, Nat.cast_sub hle1]
    push_cast
    ring
  push_cast
  rw [hsub1, hsub2, hsub3, hsub4, hsub5]
  ring

/-- `vHiYUQ k hk` matches `vYU (10 * k) k` exactly in `ℝ` for all `k ≥ 2`. -/
lemma vHiYUQ_toReal {k : ℕ} (hk : 2 ≤ k) : (vHiYUQ k hk).toReal = vYU (10 * k) k := by
  unfold vHiYUQ vYU
  rw [Q.toReal_mul, Q.toReal_mkNorm, Q.toReal_mkNorm]
  have h1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  have h2 : ((9 * k - 1 : ℕ) : ℝ) = 9 * (k : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; push_cast; ring
  have h3 : ((9 * k - 2 : ℕ) : ℝ) = 9 * (k : ℝ) - 2 := by rw [Nat.cast_sub (by omega)]; push_cast; ring
  push_cast
  rw [h1, h2, h3]
  ring

/-- Pure-real Down-Up monotonicity helper for `evalLayerK_sound`, isolated from `Q` terms. -/
private lemma evalLayerK_walk_bound_real {α : Type*} [DecidableEq α]
    {n k s : ℕ} (hk : 2 ≤ k) (hn1 : 10 * k ≤ n) (hn2 : n ≤ 11 * k - 1)
    (hs1 : 1 ≤ s) (hsk : s ≤ k - 1)
    {V : Finset α} (hVcard : V.card = n - 1) (x : α → ℝ)
    (hVsum : ∑ i ∈ V, x i = -1) (hVsq : ∑ i ∈ V, (x i) ^ 2 ≤ 56 / 25)
    (hmuG_lt : (((V.powersetCard k).filter (fun U => 0 ≤ ∑ i ∈ U, x i)).card : ℝ) /
        (Nat.choose (n - 1) k : ℝ) < (k : ℝ) / ((n : ℝ) - k))
    {mLo M fLoR fHiR gHiR muLoR b1R b2R vUpR pLoR : ℝ}
    (hmLo_pos : 0 < mLo) (hM_ge : mLo ≤ M)
    (hfLo : fLoR = (9 * (k : ℝ) - 1) / (10 * (k : ℝ) - 1 - s))
    (hfHi : fHiR = (10 * (k : ℝ) - 2) / (11 * (k : ℝ) - 2 - s))
    (hgHi : gHiR = ((k : ℝ) - s) / (10 * (k : ℝ) - 1 - s))
    (hmuLo : muLoR = fLoR * ((s : ℝ) / k) * mLo - gHiR)
    (hmuLo_pos : 0 < muLoR)
    (hb1 : b1R = fHiR ^ 2 * ((s : ℝ) * ((k : ℝ) - s)) / ((k : ℝ) * ((k : ℝ) - 1)))
    (hb2 : b2R = gHiR * ((10 * (k : ℝ) - 2) / (11 * (k : ℝ) - 3 - s)))
    (hvUp : vUpR = max b2R (b1R + b2R * (1 - (s : ℝ) / k)) * (56 / 25))
    (hpLo : pLoR = muLoR ^ 2 / (muLoR ^ 2 + vUpR))
    (hpLo_gt : (1 / 9 : ℝ) < pLoR) :
    let G_plus := (V.powersetCard k).filter (fun U => 0 ≤ ∑ i ∈ U, x i)
    (((G_plus.filter (fun U => M ≤ ∑ i ∈ U, x i)).card : ℝ) ≤
      min 1 ((((s : ℝ) / k * fHiR) / (pLoR - 1 / 9)) ^ 2) * (G_plus.card : ℝ)) := by
  intro G_plus
  have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hn1R : 10 * (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hn2R : (n : ℝ) ≤ 11 * (k : ℝ) - 1 := by
    have h := (Nat.cast_le (α := ℝ)).mpr hn2
    rw [Nat.cast_sub (by omega : 1 ≤ 11 * k)] at h; push_cast at h; linarith
  have hsR_le : (s : ℝ) ≤ (k : ℝ) - 1 := by
    have := (Nat.cast_le (α := ℝ)).mpr hsk
    rw [Nat.cast_sub (by omega), Nat.cast_one] at this; exact this
  have hs1R : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs1
  have hM_pos : 0 < M := lt_of_lt_of_le hmLo_pos hM_ge
  set m : ℝ := (n : ℝ) - 1
  have hm_lo : 10 * (k : ℝ) - 1 ≤ m := by simp only [m]; linarith
  have hm_hi : m ≤ 11 * (k : ℝ) - 2 := by simp only [m]; linarith
  have hms_pos : 0 < m - s := by linarith
  have hms1_pos : 0 < m - s - 1 := by linarith
  have hf_lo : fLoR ≤ (m - k) / (m - s) := by
    rw [hfLo, div_le_div_iff₀ (by linarith) hms_pos]
    have hid : (m - k) * (10 * (k : ℝ) - 1 - s) - (9 * (k : ℝ) - 1) * (m - s) =
        (m - (10 * (k : ℝ) - 1)) * ((k : ℝ) - s) := by ring
    have hprod : 0 ≤ (m - (10 * (k : ℝ) - 1)) * ((k : ℝ) - s) := mul_nonneg (by linarith) (by linarith)
    linarith
  have hf_hi : (m - k) / (m - s) ≤ fHiR := by
    rw [hfHi, div_le_div_iff₀ hms_pos (by linarith)]
    have hid : (10 * (k : ℝ) - 2) * (m - s) - (m - k) * (11 * (k : ℝ) - 2 - s) =
        ((11 * (k : ℝ) - 2) - m) * ((k : ℝ) - s) := by ring
    have hprod : 0 ≤ ((11 * (k : ℝ) - 2) - m) * ((k : ℝ) - s) := mul_nonneg (by linarith) (by linarith)
    linarith
  have hg_hi : ((k : ℝ) - s) / (m - s) ≤ gHiR := by
    rw [hgHi]
    exact div_le_div_of_nonneg_left (by linarith) (by linarith) (by linarith)
  have hb2_fac : (m - k) / (m - s - 1) ≤ (10 * (k : ℝ) - 2) / (11 * (k : ℝ) - 3 - s) := by
    rw [div_le_div_iff₀ hms1_pos (by linarith)]
    have hid : (10 * (k : ℝ) - 2) * (m - s - 1) - (m - k) * (11 * (k : ℝ) - 3 - s) =
        ((11 * (k : ℝ) - 2) - m) * ((k : ℝ) - 1 - s) := by ring
    have hprod : 0 ≤ ((11 * (k : ℝ) - 2) - m) * ((k : ℝ) - 1 - s) := mul_nonneg (by linarith) (by linarith)
    linarith
  set mu_min : ℝ := ((m - k) / (m - s)) * ((s : ℝ) / k) * M - ((k : ℝ) - s) / (m - s)
  set b1 : ℝ := ((m - k) / (m - s)) ^ 2 * ((s : ℝ) * ((k : ℝ) - s)) / ((k : ℝ) * ((k : ℝ) - 1))
  set b2 : ℝ := (((k : ℝ) - s) * (m - k)) / ((m - s) * (m - s - 1))
  set v_up : ℝ := max b2 (b1 + (1 - (s : ℝ) / k) * b2) * (56 / 25)
  set p_stay : ℝ := mu_min ^ 2 / (mu_min ^ 2 + v_up)
  set lam1 : ℝ := ((s : ℝ) * (m - k)) / ((k : ℝ) * (m - s))
  have hmu_ge : muLoR ≤ mu_min := by
    rw [hmuLo]
    have hfLo_nn : 0 ≤ fLoR := by rw [hfLo]; exact div_nonneg (by linarith) (by linarith)
    have h1' : fLoR * ((s : ℝ) / k) ≤ ((m - k) / (m - s)) * ((s : ℝ) / k) :=
      mul_le_mul_of_nonneg_right hf_lo (by positivity)
    have h2' : fLoR * ((s : ℝ) / k) * mLo ≤ ((m - k) / (m - s)) * ((s : ℝ) / k) * M :=
      mul_le_mul h1' hM_ge (le_of_lt hmLo_pos) (mul_nonneg (le_trans hfLo_nn hf_lo) (by positivity))
    simp only [mu_min]; linarith
  have hb1_le : b1 ≤ b1R := by
    rw [hb1]; simp only [b1]
    have hf_nn : 0 ≤ (m - k) / (m - s) := div_nonneg (by linarith only [hm_lo, hkR]) (le_of_lt hms_pos)
    have hfsq : ((m - k) / (m - s)) ^ 2 ≤ fHiR ^ 2 := by
      rw [sq, sq]; exact mul_le_mul hf_hi hf_hi hf_nn (le_trans hf_nn hf_hi)
    have hnum_nn : 0 ≤ (s : ℝ) * ((k : ℝ) - s) :=
      mul_nonneg (by linarith only [hs1R]) (by linarith only [hsR_le])
    have hden_nn : 0 ≤ (k : ℝ) * ((k : ℝ) - 1) :=
      mul_nonneg (by linarith only [hkR]) (by linarith only [hkR])
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hfsq hnum_nn) hden_nn
  have hb2_le : b2 ≤ b2R := by
    rw [hb2]
    have hb2_rew : b2 = (((k : ℝ) - s) / (m - s)) * ((m - k) / (m - s - 1)) := by
      simp only [b2]; rw [div_mul_div_comm]
    rw [hb2_rew]
    have hg_nn : 0 ≤ ((k : ℝ) - s) / (m - s) := div_nonneg (by linarith only [hsR_le]) (le_of_lt hms_pos)
    have hf2_nn : 0 ≤ (m - k) / (m - s - 1) := div_nonneg (by linarith only [hm_lo, hkR]) (le_of_lt hms1_pos)
    exact mul_le_mul hg_hi hb2_fac hf2_nn (le_trans hg_nn hg_hi)
  have hb2_nn : 0 ≤ b2 := by
    simp only [b2]
    have : 0 < (k : ℝ) - s := by linarith only [hsR_le]
    have : 0 < m - k := by linarith only [hm_lo, hkR]
    positivity
  have hv_le : v_up ≤ vUpR := by
    rw [hvUp]; simp only [v_up]
    apply mul_le_mul_of_nonneg_right _ (by norm_num)
    have h1sk : 0 ≤ 1 - (s : ℝ) / k := by
      have : (s : ℝ) / k ≤ 1 := (div_le_one (by linarith only [hkR])).mpr (by linarith only [hsR_le])
      linarith only [this]
    have h2 : b1 + (1 - (s : ℝ) / k) * b2 ≤ b1R + b2R * (1 - (s : ℝ) / k) := by
      have hprod := mul_le_mul_of_nonneg_left hb2_le h1sk
      linarith only [hb1_le, hprod]
    exact max_le_max hb2_le h2
  have hv_nn : 0 ≤ v_up := mul_nonneg (le_trans hb2_nn (le_max_left _ _)) (by norm_num)
  have hp_ge : pLoR ≤ p_stay := by
    rw [hpLo]
    exact cantelli_lower_mono hmuLo_pos hmu_ge hv_nn hv_le
  have hkn_le : (k : ℝ) / ((n : ℝ) - k) ≤ 1 / 9 := by
    rw [div_le_div_iff₀ (by linarith only [hkR, hn1R]) (by norm_num)]; linarith only [hn1R]
  have hp_gt : (k : ℝ) / ((n : ℝ) - k) < p_stay := lt_of_le_of_lt hkn_le (lt_of_lt_of_le hpLo_gt hp_ge)
  have htail := downUp_tail_bound hk hn1 hs1 hsk hVcard x hVsum hVsq hM_pos
    (lt_of_lt_of_le hmuLo_pos hmu_ge) hp_gt hmuG_lt
  rw [min_mul_of_nonneg _ _ (Nat.cast_nonneg _)]
  apply le_min
  · rw [one_mul]
    exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
  · have hlam_le : lam1 ≤ (s : ℝ) / k * fHiR := by
      have hrew : lam1 = (s : ℝ) / k * ((m - k) / (m - s)) := by simp only [lam1]; rw [div_mul_div_comm]
      rw [hrew]
      exact mul_le_mul_of_nonneg_left hf_hi (by positivity)
    have hlam_nn : 0 ≤ lam1 := by
      simp only [lam1]
      have : 0 < m - k := by linarith only [hm_lo, hkR]
      positivity
    have hgap1 : 0 < pLoR - 1 / 9 := sub_pos.mpr hpLo_gt
    have hgap2 : 0 < p_stay - (k : ℝ) / ((n : ℝ) - k) := sub_pos.mpr hp_gt
    have hrat_le : lam1 / (p_stay - (k : ℝ) / ((n : ℝ) - k)) ≤
        ((s : ℝ) / k * fHiR) / (pLoR - 1 / 9) := by
      rw [div_le_div_iff₀ hgap2 hgap1]
      exact mul_le_mul hlam_le (sub_le_sub hp_ge hkn_le) (le_of_lt hgap1) (le_trans hlam_nn hlam_le)
    have hsq_le : (lam1 / (p_stay - (k : ℝ) / ((n : ℝ) - k))) ^ 2 ≤
        (((s : ℝ) / k * fHiR) / (pLoR - 1 / 9)) ^ 2 := by
      have h1 : 0 ≤ lam1 / (p_stay - (k : ℝ) / ((n : ℝ) - k)) := div_nonneg hlam_nn (le_of_lt hgap2)
      rw [sq, sq]
      exact mul_le_mul hrat_le hrat_le h1 (le_trans h1 hrat_le)
    exact le_trans htail (mul_le_mul_of_nonneg_right hsq_le (Nat.cast_nonneg _))

/-- Soundness of a single Regime B (`2 ≤ k ≤ 79`) per-`k` uniform layer. -/
lemma evalLayerK_sound {α : Type*} [DecidableEq α]
    {n k : ℕ} (hk : 2 ≤ k) (hn1 : 10 * k ≤ n) (hn2 : n ≤ 11 * k - 1)
    {V : Finset α} (hVcard : V.card = n - 1) (x : α → ℝ)
    (hVsum : ∑ i ∈ V, x i = -1) (hVsq : ∑ i ∈ V, (x i) ^ 2 ≤ 56 / 25)
    (hmuG_lt : (((V.powersetCard k).filter (fun U => 0 ≤ ∑ i ∈ U, x i)).card : ℝ) /
        (Nat.choose (n - 1) k : ℝ) < (k : ℝ) / ((n : ℝ) - k))
    (alNum alDen etNum etDen : Nat) (h1 : alDen > 0) (h2 : etDen > 0)
    (hal0 : 0 < (alNum : ℝ) / (alDen : ℝ)) (hal1 : (alNum : ℝ) / (alDen : ℝ) < 1)
    (hok : (evalLayerK k hk alNum alDen etNum etDen h1 h2).2.2 = true) :
    let al : ℝ := (alNum : ℝ) / (alDen : ℝ)
    let M : ℝ := al * (((n : ℝ) - k - 1) / ((k : ℝ) - 1)) - 1
    let res := evalLayerK k hk alNum alDen etNum etDen h1 h2
    let G_plus := (V.powersetCard k).filter (fun U => 0 ≤ ∑ i ∈ U, x i)
    let B_minus := (V.powersetCard (k - 1)).filter (fun T => 1 + ∑ i ∈ T, x i < 0)
    (∀ U ∈ G_plus, ∑ i ∈ U, x i < M →
      ((B_minus.filter (fun T => Disjoint T U)).card : ℝ) ≤
        res.1.toReal * (Nat.choose (n - k - 1) (k - 1) : ℝ)) ∧
    (((G_plus.filter (fun U => M ≤ ∑ i ∈ U, x i)).card : ℝ) ≤ res.2.1.toReal * (G_plus.card : ℝ)) := by
  intro al M res G_plus B_minus
  have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hn1R : 10 * (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hn2R : (n : ℝ) ≤ 11 * (k : ℝ) - 1 := by
    have h := (Nat.cast_le (α := ℝ)).mpr hn2
    rw [Nat.cast_sub (by omega : 1 ≤ 11 * k)] at h; push_cast at h; linarith
  have hv_mono : vYU n k ≤ vYU (10 * k) k := vYU_anti_n hk (le_refl _) hn1
  have hv_nn : 0 ≤ vYU n k := by
    unfold vYU
    have : 0 < (k : ℝ) - 1 := by linarith
    have : 0 < (n : ℝ) - 2 * k := by linarith
    have : 0 < (n : ℝ) - k - 1 := by linarith
    have : 0 < (n : ℝ) - k - 2 := by linarith
    positivity
  have hvHi_nn : 0 ≤ vYU (10 * k) k := le_trans hv_nn hv_mono
  have hd_den : 0 < vYU (10 * k) k + (1 - al) ^ 2 := by
    have : 0 < (1 - al) ^ 2 := sq_pos_of_pos (by linarith)
    linarith
  set mLo : ℝ := al * ((9 * (k : ℝ) - 1) / ((k : ℝ) - 1)) - 1
  have hM_ge : mLo ≤ M := by
    simp only [mLo, M]
    have hk1 : 0 < (k : ℝ) - 1 := by linarith
    have hfrac : (9 * (k : ℝ) - 1) / ((k : ℝ) - 1) ≤ ((n : ℝ) - k - 1) / ((k : ℝ) - 1) :=
      div_le_div_of_nonneg_right (by linarith) (le_of_lt hk1)
    nlinarith
  -- Evaluate Q expressions for d and mLo
  let alQ := Q.mkNorm (alNum : Int) alDen h1
  let dQ := Q.divSafe (vHiYUQ k hk) (Q.add (vHiYUQ k hk) (Q.sq (Q.sub (Q.ofNat 1) alQ)))
  let mLoQ := Q.sub (Q.mul alQ (Q.mkNorm ((9 * k - 1 : Nat) : Int) (k - 1) (by omega))) (Q.ofNat 1)
  have halQ : alQ.toReal = al := by simp only [alQ, al, Q.toReal_mkNorm]; push_cast; rfl
  have hdQ_eq : dQ.toReal = vYU (10 * k) k / (vYU (10 * k) k + (1 - al) ^ 2) := by
    simp only [dQ]
    have hden_q : 0 < (Q.add (vHiYUQ k hk) (Q.sq (Q.sub (Q.ofNat 1) alQ))).toReal := by
      rw [Q.toReal_add, Q.toReal_sq, Q.toReal_sub, Q.toReal_ofNat, Nat.cast_one, halQ, vHiYUQ_toReal hk]
      exact hd_den
    rw [Q.toReal_divSafe _ _ hden_q, Q.toReal_add, Q.toReal_sq, Q.toReal_sub, Q.toReal_ofNat, Nat.cast_one,
      halQ, vHiYUQ_toReal hk]
  have hmLoQ_eq : mLoQ.toReal = mLo := by
    simp only [mLoQ, mLo]
    rw [Q.toReal_sub, Q.toReal_mul, halQ, Q.toReal_mkNorm, Q.toReal_ofNat, Nat.cast_one]
    have h1' : ((9 * k - 1 : ℕ) : ℝ) = 9 * (k : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    have h2' : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    push_cast; rw [h1', h2']
  have hdeg_common : ∀ U ∈ G_plus, ∑ i ∈ U, x i < M →
      ((B_minus.filter (fun T => Disjoint T U)).card : ℝ) ≤
        dQ.toReal * (Nat.choose (n - k - 1) (k - 1) : ℝ) := by
    intro U hU hSU
    rw [hdQ_eq]
    have hdeg := cantelli_deg_bound hk hn1 hVcard x hVsum hVsq hal1
      (Finset.mem_filter.mp hU).1 hSU
    dsimp only at hdeg
    have hd_mono := cantelli_upper_mono hv_nn hv_mono
      (show (0 : ℝ) < 1 - al by simp only [al]; linarith) (le_refl _)
    exact le_trans hdeg (mul_le_mul_of_nonneg_right hd_mono (Nat.cast_nonneg _))
  -- Split on the branch inside evalLayerK: k * E < mLo^2 vs walk bound
  by_cases hbranch : Q.lt (Q.mul (Q.ofNat k) (Q.mkNorm 56 25)) (Q.sq mLoQ) = true
  · have hres_eq : res = (dQ, Q.ofNat 0, Q.lt (Q.ofNat 0) mLoQ) := by
      simp only [res, evalLayerK, dQ, mLoQ, alQ, hbranch, ↓reduceIte]
    change res.2.2 = true at hok
    rw [hres_eq] at hok ⊢
    dsimp only at hok ⊢
    refine ⟨hdeg_common, ?_⟩
    rw [Q.toReal_ofNat, Nat.cast_zero, zero_mul]
    have hmLo_pos : 0 < mLo := by
      have := (Q.toReal_lt_iff _ _).mp hok
      rwa [Q.toReal_ofNat, Nat.cast_zero, hmLoQ_eq] at this
    have hkE_lt : (k : ℝ) * (56 / 25) < mLo ^ 2 := by
      have := (Q.toReal_lt_iff _ _).mp hbranch
      rw [Q.toReal_mul, Q.toReal_ofNat, Q.toReal_mkNorm, Q.toReal_sq, hmLoQ_eq] at this
      push_cast at this; exact this
    have hkE_ltM : (k : ℝ) * (56 / 25) < M ^ 2 :=
      lt_of_lt_of_le hkE_lt (by rw [sq, sq]; exact mul_le_mul hM_ge hM_ge (le_of_lt hmLo_pos) (le_trans (le_of_lt hmLo_pos) hM_ge))
    have hempty := tail_empty_of_kE_lt_sq (V := V) (k := k) x hVsq (lt_of_lt_of_le hmLo_pos hM_ge) hkE_ltM
    have hsub : G_plus.filter (fun U => M ≤ ∑ i ∈ U, x i) ⊆
        (V.powersetCard k).filter (fun U => M ≤ ∑ i ∈ U, x i) :=
      Finset.filter_subset_filter _ (Finset.filter_subset _ _)
    have hzero : (G_plus.filter (fun U => M ≤ ∑ i ∈ U, x i)).card = 0 :=
      Nat.eq_zero_of_le_zero (hempty ▸ Finset.card_le_card hsub)
    rw [hzero, Nat.cast_zero]
  · -- Walk branch
    let sRaw : ℕ := (2 * etNum * k + etDen) / (2 * etDen)
    let s : ℕ := if sRaw < 1 then 1 else if sRaw ≥ k then k - 1 else sRaw
    have hs1 : 1 ≤ s := by
      simp only [s]; split_ifs <;> omega
    have hsk : s ≤ k - 1 := by
      simp only [s]; split_ifs <;> omega
    have hgt1 : 10 * k - 1 > s := by omega
    have hgt2 : 11 * k - 2 > s := by omega
    have hgt3 : 11 * k - 3 > s := by omega
    let fLoQ := Q.mkNorm ((9 * k - 1 : Nat) : Int)
      (if 10 * k - 1 > s then 10 * k - 1 - s else 1) (by split <;> omega)
    let fHiQ := Q.mkNorm ((10 * k - 2 : Nat) : Int)
      (if 11 * k - 2 > s then 11 * k - 2 - s else 1) (by split <;> omega)
    let gHiQ := Q.mkNorm ((k - s : Nat) : Int)
      (if 10 * k - 1 > s then 10 * k - 1 - s else 1) (by split <;> omega)
    let skQ := Q.mkNorm (s : Int) k (by omega)
    let muLoQ := Q.sub (Q.mul (Q.mul fLoQ skQ) mLoQ) gHiQ
    let b1Q := Q.mul (Q.sq fHiQ) (Q.mkNorm ((s * (k - s) : Nat) : Int) (k * (k - 1))
      (Nat.mul_pos (by omega) (by omega)))
    let b2Q := Q.mul gHiQ (Q.mkNorm ((10 * k - 2 : Nat) : Int)
      (if 11 * k - 3 > s then 11 * k - 3 - s else 1) (by split <;> omega))
    let vUpQ := Q.mul (Q.max b2Q (Q.add b1Q (Q.mul b2Q (Q.sub (Q.ofNat 1) skQ)))) (Q.mkNorm 56 25)
    let pLoQ := Q.divSafe (Q.sq muLoQ) (Q.add (Q.sq muLoQ) vUpQ)
    let lamHiQ := Q.mul skQ fHiQ
    let epsQ := Q.min (Q.ofNat 1) (Q.sq (Q.divSafe lamHiQ (Q.sub pLoQ (Q.mkNorm 1 9))))
    have hres_eq : res = (dQ, epsQ, Q.lt (Q.ofNat 0) mLoQ && Q.lt (Q.ofNat 0) muLoQ && Q.lt (Q.mkNorm 1 9) pLoQ) := by
      simp only [res, evalLayerK, dQ, epsQ, lamHiQ, pLoQ, vUpQ, b2Q, b1Q, muLoQ, skQ, gHiQ, fHiQ, fLoQ,
        mLoQ, alQ, s, sRaw, hbranch, Bool.false_eq_true, ↓reduceIte]
    change res.2.2 = true at hok
    rw [hres_eq] at hok ⊢
    dsimp only at hok ⊢
    refine ⟨hdeg_common, ?_⟩
    simp only [Bool.and_eq_true] at hok
    rcases hok with ⟨⟨hmLo_ok, hmuLo_ok⟩, hpLo_ok⟩
    have hmLo_pos : 0 < mLo := by
      have := (Q.toReal_lt_iff _ _).mp hmLo_ok
      rwa [Q.toReal_ofNat, Nat.cast_zero, hmLoQ_eq] at this
    have hM_pos : 0 < M := lt_of_lt_of_le hmLo_pos hM_ge
    -- Evaluate Q.toReal on fLoQ, fHiQ, gHiQ, skQ, b1Q, b2Q, vUpQ, muLoQ, pLoQ, epsQ
    have hfLoQ : fLoQ.toReal = (9 * (k : ℝ) - 1) / (10 * (k : ℝ) - 1 - s) := by
      simp only [fLoQ, hgt1, ↓reduceIte, Q.toReal_mkNorm]
      have h1' : ((9 * k - 1 : ℕ) : ℝ) = 9 * (k : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; push_cast; ring
      have h2' : ((10 * k - 1 - s : ℕ) : ℝ) = 10 * (k : ℝ) - 1 - s := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
      push_cast; rw [h1', h2']
    have hfHiQ : fHiQ.toReal = (10 * (k : ℝ) - 2) / (11 * (k : ℝ) - 2 - s) := by
      simp only [fHiQ, hgt2, ↓reduceIte, Q.toReal_mkNorm]
      have h1' : ((10 * k - 2 : ℕ) : ℝ) = 10 * (k : ℝ) - 2 := by rw [Nat.cast_sub (by omega)]; push_cast; ring
      have h2' : ((11 * k - 2 - s : ℕ) : ℝ) = 11 * (k : ℝ) - 2 - s := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
      push_cast; rw [h1', h2']
    have hgHiQ : gHiQ.toReal = ((k : ℝ) - s) / (10 * (k : ℝ) - 1 - s) := by
      simp only [gHiQ, hgt1, ↓reduceIte, Q.toReal_mkNorm]
      have h1' : ((k - s : ℕ) : ℝ) = (k : ℝ) - s := Nat.cast_sub (by omega)
      have h2' : ((10 * k - 1 - s : ℕ) : ℝ) = 10 * (k : ℝ) - 1 - s := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
      push_cast; rw [h1', h2']
    have hskQ : skQ.toReal = (s : ℝ) / k := by simp only [skQ, Q.toReal_mkNorm]; push_cast; rfl
    have hmuLoQ : muLoQ.toReal = fLoQ.toReal * ((s : ℝ) / k) * mLo - gHiQ.toReal := by
      simp only [muLoQ, Q.toReal_sub, Q.toReal_mul, hskQ, hmLoQ_eq]
    have hmuLo_pos : 0 < muLoQ.toReal := by
      have := (Q.toReal_lt_iff _ _).mp hmuLo_ok
      rwa [Q.toReal_ofNat, Nat.cast_zero] at this
    have hb1Q_eq : b1Q.toReal = fHiQ.toReal ^ 2 * ((s : ℝ) * ((k : ℝ) - s)) / ((k : ℝ) * ((k : ℝ) - 1)) := by
      simp only [b1Q, Q.toReal_mul, Q.toReal_sq, Q.toReal_mkNorm]
      have h1' : ((k - s : ℕ) : ℝ) = (k : ℝ) - s := Nat.cast_sub (by omega)
      have h2' : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
      push_cast; rw [h1', h2']; ring
    have hb2Q_eq : b2Q.toReal = gHiQ.toReal * ((10 * (k : ℝ) - 2) / (11 * (k : ℝ) - 3 - s)) := by
      simp only [b2Q, hgt3, ↓reduceIte, Q.toReal_mul, Q.toReal_mkNorm]
      have h1' : ((10 * k - 2 : ℕ) : ℝ) = 10 * (k : ℝ) - 2 := by rw [Nat.cast_sub (by omega)]; push_cast; ring
      have h2' : ((11 * k - 3 - s : ℕ) : ℝ) = 11 * (k : ℝ) - 3 - s := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
      push_cast; rw [h1', h2']
    have hvUpQ_eq : vUpQ.toReal = max b2Q.toReal (b1Q.toReal + b2Q.toReal * (1 - (s : ℝ) / k)) * (56 / 25) := by
      simp only [vUpQ, Q.toReal_mul, Q.toReal_max, Q.toReal_add, Q.toReal_sub, Q.toReal_ofNat,
        Q.toReal_mkNorm, hskQ]
      push_cast; rfl
    have hsR_le : (s : ℝ) ≤ (k : ℝ) - 1 := by
      have := (Nat.cast_le (α := ℝ)).mpr hsk
      rw [Nat.cast_sub (by omega), Nat.cast_one] at this; exact this
    have hs1R : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs1
    have hb2Q_pos : 0 < b2Q.toReal := by
      rw [hb2Q_eq, hgHiQ]
      have : 0 < (k : ℝ) - s := by linarith
      have : 0 < 10 * (k : ℝ) - 1 - s := by linarith
      have : 0 < 10 * (k : ℝ) - 2 := by linarith
      have : 0 < 11 * (k : ℝ) - 3 - s := by linarith
      positivity
    have hvUpQ_pos : 0 < vUpQ.toReal := by
      rw [hvUpQ_eq]
      have : 0 < max b2Q.toReal (b1Q.toReal + b2Q.toReal * (1 - (s : ℝ) / k)) :=
        lt_of_lt_of_le hb2Q_pos (le_max_left _ _)
      positivity
    have hpLoQ_eq : pLoQ.toReal = muLoQ.toReal ^ 2 / (muLoQ.toReal ^ 2 + vUpQ.toReal) := by
      simp only [pLoQ]
      have hden : 0 < (Q.add (Q.sq muLoQ) vUpQ).toReal := by
        rw [Q.toReal_add, Q.toReal_sq]; positivity
      rw [Q.toReal_divSafe _ _ hden, Q.toReal_add, Q.toReal_sq]
    have hpLo_gt : (1 / 9 : ℝ) < pLoQ.toReal := by
      have := (Q.toReal_lt_iff _ _).mp hpLo_ok
      rw [Q.toReal_mkNorm] at this; push_cast at this; exact this
    have hepsQ_eq : epsQ.toReal = min 1 ((((s : ℝ) / k * fHiQ.toReal) / (pLoQ.toReal - 1 / 9)) ^ 2) := by
      simp only [epsQ, lamHiQ]
      have hgap : 0 < (Q.sub pLoQ (Q.mkNorm 1 9)).toReal := by
        rw [Q.toReal_sub, Q.toReal_mkNorm]; push_cast; linarith
      rw [Q.toReal_min, Q.toReal_ofNat, Q.toReal_sq, Q.toReal_divSafe _ _ hgap,
        Q.toReal_mul, hskQ, Q.toReal_sub, Q.toReal_mkNorm (1 : Int) 9]
      push_cast; rfl
    rw [hepsQ_eq]
    exact evalLayerK_walk_bound_real hk hn1 hn2 hs1 hsk hVcard x hVsum hVsq hmuG_lt
      hmLo_pos hM_ge hfLoQ hfHiQ hgHiQ hmuLoQ hmuLo_pos hb1Q_eq hb2Q_eq hvUpQ_eq hpLoQ_eq hpLo_gt

/-- **Regime B Closure (`2 ≤ k ≤ 79`, `10k ≤ n ≤ 11k - 1`):**
In the heavy-positive regime, `|B_-| ≤ |G_+|`. -/
theorem mms_heavy_strip_k_le_79 {α : Type*} [DecidableEq α]
    {n k : ℕ} (hk2 : 2 ≤ k) (hk79 : k ≤ 79) (hn1 : 10 * k ≤ n) (hn2 : n ≤ 11 * k - 1)
    {V : Finset α} (hVcard : V.card = n - 1) (x : α → ℝ)
    (hVsum : ∑ i ∈ V, x i = -1) (hVsq : ∑ i ∈ V, (x i) ^ 2 ≤ 56 / 25) :
    ((V.powersetCard (k - 1)).filter (fun T => 1 + ∑ i ∈ T, x i < 0)).card ≤
    ((V.powersetCard k).filter (fun U => 0 ≤ ∑ i ∈ U, x i)).card := by
  by_cases hmuG : (k : ℝ) / ((n : ℝ) - k) ≤
      (((V.powersetCard k).filter (fun U => 0 ≤ ∑ i ∈ U, x i)).card : ℝ) /
        (Nat.choose (n - 1) k : ℝ)
  · exact bMinus_le_gPlus_of_large_muG hk2 hn1 hVcard x hmuG
  · push Not at hmuG
    have hcert := step3_all_k_2_to_79 k hk2 hk79
    unfold checkUniformForK at hcert
    simp only [hk2, ↓reduceDIte, Bool.and_eq_true] at hcert
    rcases hcert with ⟨⟨⟨⟨⟨⟨hok1, hok2⟩, hok3⟩, hd12⟩, hd23⟩, hd31⟩, hlt⟩
    have hL1 := evalLayerK_sound hk2 hn1 hn2 hVcard x hVsum hVsq hmuG 2 5 19 50 (by decide) (by decide)
      (by norm_num) (by norm_num) hok1
    have hL2 := evalLayerK_sound hk2 hn1 hn2 hVcard x hVsum hVsq hmuG 11 20 1 4 (by decide) (by decide)
      (by norm_num) (by norm_num) hok2
    have hL3 := evalLayerK_sound hk2 hn1 hn2 hVcard x hVsum hVsq hmuG 7 10 9 50 (by decide) (by decide)
      (by norm_num) (by norm_num) hok3
    dsimp only at hL1 hL2 hL3
    have hmargin :
        (evalLayerK k hk2 2 5 19 50 (by decide) (by decide)).1.toReal +
        ((evalLayerK k hk2 11 20 1 4 (by decide) (by decide)).1.toReal -
          (evalLayerK k hk2 2 5 19 50 (by decide) (by decide)).1.toReal) *
          (evalLayerK k hk2 2 5 19 50 (by decide) (by decide)).2.1.toReal +
        ((evalLayerK k hk2 7 10 9 50 (by decide) (by decide)).1.toReal -
          (evalLayerK k hk2 11 20 1 4 (by decide) (by decide)).1.toReal) *
          (evalLayerK k hk2 11 20 1 4 (by decide) (by decide)).2.1.toReal +
        (1 - (evalLayerK k hk2 7 10 9 50 (by decide) (by decide)).1.toReal) *
          (evalLayerK k hk2 7 10 9 50 (by decide) (by decide)).2.1.toReal <
        c0 (10 * k - 1) k := by
      have h := (Q.toReal_lt_iff _ _).mp hlt
      simp only [Q.toReal_add, Q.toReal_sub, Q.toReal_mul, Q.toReal_ofNat, Nat.cast_one] at h
      rw [c0LoQ_toReal hk2] at h
      linarith
    have hratio_pos : (0 : ℝ) < ((n : ℝ) - k - 1) / ((k : ℝ) - 1) := by
      have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
      have hn1R : 10 * (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
      exact div_pos (by linarith) (by linarith)
    exact abel_three_layer_closure hk2 hn1 hVcard x hVsum
      (M1 := (2 : ℝ) / 5 * (((n : ℝ) - k - 1) / ((k : ℝ) - 1)) - 1)
      (M2 := (11 : ℝ) / 20 * (((n : ℝ) - k - 1) / ((k : ℝ) - 1)) - 1)
      (M3 := (7 : ℝ) / 10 * (((n : ℝ) - k - 1) / ((k : ℝ) - 1)) - 1)
      (by nlinarith) (by nlinarith)
      ((Q.toReal_le_iff _ _).mp hd12)
      ((Q.toReal_le_iff _ _).mp hd23)
      (by simpa [Q.toReal_ofNat] using (Q.toReal_le_iff _ _).mp hd31)
      (c0_pos_and_lt_one (by omega) (by omega)).1
      (c0_anti_m hk2 (by omega) (by omega))
      (by simpa using hL1.1) (by simpa using hL2.1) (by simpa using hL3.1)
      (by simpa using hL1.2) (by simpa using hL2.2) (by simpa using hL3.2)
      hmargin

/-! ## Section 4: Strip Theorem and Main Unconditional Theorems -/

/-- Complete strip theorem: `MMSProp n k` holds for all `k ≥ 2` and `10k ≤ n ≤ 11k - 1`. -/
theorem mms_strip_10k_11k {n k : ℕ} (hk : 2 ≤ k) (hn1 : 10 * k ≤ n) (hn2 : n ≤ 11 * k - 1) :
    MMSProp n k := by
  apply mms_reduce_normalized (by omega) (by omega)
  intro x hsum0 hsq1
  rcases heavy_positive_or_mms hk hn1 hn2 x hsum0 hsq1 with hdone | ⟨i0, y, hcnt, hy0, hVsum, hVsq⟩
  · exact hdone
  · rw [← hcnt]
    have hcard : (Finset.univ : Finset (Fin n)).card = n := Finset.card_fin n
    have hsub := mms_of_bMinus_le_gPlus (s := (Finset.univ : Finset (Fin n))) (k := k)
      (by omega) (Finset.mem_univ i0) y
    rw [hcard] at hsub
    apply hsub
    have hVcard : (Finset.univ.erase i0 : Finset (Fin n)).card = n - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i0), hcard]
    simp only [hy0]
    by_cases hk80 : 80 ≤ k
    · exact mms_heavy_strip_k_ge_80 hk80 hn1 hn2 hVcard y hVsum hVsq
    · exact mms_heavy_strip_k_le_79 hk (by omega) hn1 hn2 hVcard y hVsum hVsq

/-- **Main Theorem (Manickam–Miklós–Singhi Conjecture for All `k ≥ 1` and `n ≥ 10k`):**
Unconditional, zero-external-hypothesis proof on `Fin n`. -/
theorem manickam_miklos_singhi_ten_k (n k : ℕ) (hk : 1 ≤ k) (hn : 10 * k ≤ n)
    (x : Fin n → ℝ) (hsum : 0 ≤ ∑ i, x i) :
    Nat.choose (n - 1) (k - 1) ≤
      (((Finset.univ : Finset (Fin n)).powersetCard k).filter (fun S => 0 ≤ ∑ i ∈ S, x i)).card := by
  by_cases hk1 : k = 1
  · subst hk1
    exact mms_k_one n (by omega) x hsum
  · have hk2 : 2 ≤ k := by omega
    exact mms_of_strip hk (fun m hm1 hm2 => mms_strip_10k_11k hk2 hm1 hm2) n hn x hsum

/-- **General `Fintype α` Version of the Manickam–Miklós–Singhi Conjecture for `n ≥ 10k`:**
Unconditional, zero-external-hypothesis proof for any finite type `α`. -/
theorem manickam_miklos_singhi_ten_k_fintype {α : Type*} [Fintype α] [DecidableEq α]
    (k : ℕ) (hk : 1 ≤ k) (hn : 10 * k ≤ Fintype.card α)
    (x : α → ℝ) (hsum : 0 ≤ ∑ i, x i) :
    Nat.choose (Fintype.card α - 1) (k - 1) ≤
      (((Finset.univ : Finset α).powersetCard k).filter (fun S => 0 ≤ ∑ i ∈ S, x i)).card := by
  have hmms : MMSProp (Fintype.card α) k :=
    fun y hy => manickam_miklos_singhi_ten_k (Fintype.card α) k hk hn y hy
  exact mmsProp_finset hmms Finset.card_univ x hsum

end MMS10k
