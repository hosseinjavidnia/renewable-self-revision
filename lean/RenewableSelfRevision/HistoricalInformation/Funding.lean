import RenewableSelfRevision.HistoricalInformation.Circuit
import RenewableSelfRevision.HistoricalInformation.Onset

noncomputable section
namespace RenewableSelfRevision.HistoricalInformation
open Real Set Filter Topology
open scoped Classical
variable {e f b c g p q : ℝ} {n : ℕ}

theorem dominate {u v h x y : ℕ → ℝ} (h₀ : u 0 ≤ v 0)
    (hu : ∀ i, u (i+1) = u i + h i - x i) (hv : ∀ i, v (i+1) = v i + h i - y i)
    (hc : ∀ i, y i ≤ x i) (n : ℕ) : u n ≤ v n := by
  induction n with
  | zero => exact h₀
  | succ n ih => linarith [hu n,hv n,hc n]

theorem minimum :
    f < e + min 0 (n*b) ↔ ∀ i : ℕ,i ≤ n → f < e+i*b := by
  constructor
  · intro h i hi
    have hh : (i:ℝ) ≤ n := by exact_mod_cast hi
    refine h.trans_le (add_le_add_left ?_ _)
    rcases le_total b 0 with hb | hb
    · exact min_le_of_right_le (mul_le_mul_of_nonpos_right hh hb)
    · exact min_le_of_left_le (by positivity)
  · intro h
    simpa [add_min] using lt_min (h 0 (Nat.zero_le _)) (h n le_rfl)

def funded (e f c g : ℝ) (n : ℕ) :=
  f+c < e + min 0 (((n-1:ℕ):ℝ)*(g-c)) ∧ f < e + min 0 (n*(g-c))

theorem funding (hn : 0 < n) :
    funded e f c g n ↔ (∀ i : ℕ,i < n → f < e+i*(g-c)-c) ∧
      (∀ i : ℕ,i ≤ n → f < e+i*(g-c)) := by
  simp only [funded,minimum,lt_sub_iff_add_lt]
  exact and_congr_left' (forall_congr' (fun i => imp_congr (by omega) Iff.rfl))

theorem all_paid (hc : 0 ≤ c) :
    (∀ n,0 < n → funded e f c g n) ↔ f+c < e ∧ c ≤ g := by
  constructor
  · intro h
    have hf := ((funding (by decide : 0 < 1)).mp (h 1 one_pos)).1 0 one_pos
    simp only [Nat.cast_zero,zero_mul,add_zero] at hf
    refine ⟨by linarith,?_⟩
    by_contra! h'
    obtain ⟨n,hn⟩ := exists_nat_gt ((e-f)/(c-g))
    rw [div_lt_iff₀ (by linarith : 0 < c-g)] at hn
    have hh := ((funding (Nat.succ_pos n)).mp (h _ (Nat.succ_pos n))).2 n (by omega)
    linarith
  · rintro ⟨hf,hg⟩ n hn
    rw [funding hn]
    constructor <;>intro i _ <;>
      linarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) i) (sub_nonneg.mpr hg)]

def live (e f c g p : ℝ) (n : ℕ) := if funded e f c g n then p^n else 0

theorem comparison (hp : 0 ≤ p) (hq : 0 ≤ q) (hn : 0 < n) :
    p^n < q^n ↔ p < q := by
  exact ⟨fun h => lt_of_not_ge (fun he => h.not_ge (pow_le_pow_left₀ hq he n)),
    fun h => pow_lt_pow_left₀ h hp hn.ne'⟩

theorem cheaper (hn : 0 < n) (hp : 0 ≤ p) (hb : b ≤ c) :
    live e f c g p n ≤ live e f b g p n := by
  have hh (h : funded e f c g n) : funded e f b g n := by
    obtain ⟨ha,hc⟩ := (funding hn).mp h
    rw [funding hn]
    constructor
    · intro i hi
      linarith [ha i hi,mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (α:=ℝ) i)]
    · intro i hi
      linarith [hc i hi,mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (α:=ℝ) i)]
  unfold live
  by_cases h : funded e f c g n
  · rw [if_pos h,if_pos (hh h)]
  rw [if_neg h];split <;>positivity

theorem perfect (hc : 0 ≤ c) :
    (∀ n, 0 < n → live e f c g p n = 1) ↔ p=1 ∧ f+c < e ∧ c ≤ g := by
  constructor
  · intro h
    have hh (n) (hn : 0 < n) : funded e f c g n := by
      by_contra hg
      simpa [live,hg] using h n hn
    have hp := h 1 one_pos
    rw [live,if_pos (hh _ one_pos),pow_one] at hp
    exact ⟨hp,(all_paid hc).mp hh⟩
  · rintro ⟨rfl,h⟩ n hn
    simp [live,(all_paid hc).mpr h n hn]

theorem chance (p : ℝ) : 1/2*p+1/2*(1-p)=1/2 := by ring

end RenewableSelfRevision.HistoricalInformation
