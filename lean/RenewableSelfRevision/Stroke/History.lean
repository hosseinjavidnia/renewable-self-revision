import RenewableSelfRevision.Stroke.Uniqueness

/-! Interpretation in terms of actual inherited reserves and replacement counts. -/
noncomputable section
namespace RenewableSelfRevision.Stroke
open Filter Finset Topology Markov Markov.Law Real Perron Perron.Block
open scoped Classical
variable {B : ℕ} (ρ : Coupling) (s : ℝ) (i : Fin (B+1)) (a : Bool × Bool)
open Reserve
variable (w : List (Bool × Bool))

def paid := funded B ((B:ℝ)-i.val) (w.map (fun x => sign x.1))
def productLaw := (w.map (joint ρ)).prod
def replacements := (w.filter Prod.snd).length

theorem affordable : allowed i a.1 ↔ sign a.1 ≤ (B:ℝ)-i.val := by
  have ht : (i.val:ℝ) ≤ B := by exact_mod_cast Nat.lt_succ_iff.mp i.isLt
  obtain ⟨b,j⟩ := a
  cases b
  · simp [allowed,sign]; linarith
  · simp [allowed,sign]
    rw [le_sub_iff_add_le,add_comm (1:ℝ)]
    exact_mod_cast (show i.val < B ↔ i.val+1 ≤ B by omega)

theorem carry (h : allowed i a.1) :
    min (B:ℝ) (B-i.val-sign a.1) = B-(advance i a.1).val := by
  obtain ⟨b,j⟩ := a
  cases b
  · simp only [sign,advance,Bool.false_eq_true,if_false]
    by_cases hz : i.val = 0
    · simp [hz]
    · rw [Nat.cast_sub (by omega : 1 ≤ i.val),Nat.cast_one]
      have ht : (1:ℝ) ≤ i.val := by exact_mod_cast (show 1 ≤ i.val by omega)
      rw [min_eq_right (by linarith)]; ring
  · have hs : i.val < B := h rfl
    simp only [sign,advance,if_true,min_eq_right (show i.val+1 ≤ B from hs),Nat.cast_succ]
    rw [min_eq_right (by linarith [Nat.cast_nonneg (α:=ℝ) i.val])]; ring

theorem paid_step :
    paid i (a::w) ↔ allowed i a.1 ∧ paid (advance i a.1) w := by
  unfold paid
  rw [List.map_cons,funded,← affordable]
  have ht : (i.val:ℝ) ≤ B := by exact_mod_cast Nat.lt_succ_iff.mp i.isLt
  rw [and_iff_right (sub_nonneg.mpr ht),and_iff_right (sub_le_self _ (Nat.cast_nonneg _))]
  exact and_congr_right (fun ha => by rw [carry i a ha])

theorem raw_weight :
    (device ρ B).weight i w = if paid i w then productLaw ρ w else 0 := by
  induction w generalizing i with
  | nil =>
    have ht : (i.val:ℝ) ≤ B := by exact_mod_cast Nat.lt_succ_iff.mp i.isLt
    have hh : paid i [] := ⟨sub_nonneg.mpr ht,sub_le_self _ (Nat.cast_nonneg _)⟩
    simp [Block.weight,hh,productLaw]
  | cons x w ih =>
    rw [Block.weight,ih]
    simp only [device,chance,paid_step,productLaw,List.map_cons,List.prod_cons]
    split_ifs <;> first | rfl | simp_all

theorem count :
    (device ρ B).eigen.law.accumulated mark i w = 2*replacements w - (w.length:ℝ) := by
  induction w generalizing i with
  | nil => simp [accumulated,replacements]
  | cons x w ih =>
    rw [accumulated,ih]
    obtain ⟨b,j⟩ := x
    cases j <;> simp [mark,sign,replacements] <;> ring

def accepted (_ : ℝ) (ε : ℝ) (i : Fin (B+1)) (w : List (Bool × Bool)) :=
  paid i w ∧ |2*replacements w - (w.length:ℝ)| ≤ ε*w.length

def unscaled (ρ : Coupling) (B : ℕ) (_ : Fin (B+1)) := productLaw ρ

theorem raw_mass (ε : ℝ) (n : ℕ) :
    Upper.mass (unscaled ρ B) i (accepted 0 ε i) n =
      Upper.mass (device ρ B).weight i (band (device ρ B) mark 0 ε i) n := by
  refine sum_congr rfl fun v _ => ?_
  rw [raw_weight,band,count,accepted,unscaled]
  split_ifs <;> first | rfl | tauto

theorem raw_rate (hB : 0 < B) :
    Upper.gammaSup (unscaled ρ B) accepted i 0 = rate ρ B ∧
    Upper.gammaInf (unscaled ρ B) accepted i 0 = rate ρ B := by
  have he (ε : ℝ) : Upper.historyRate (unscaled ρ B) accepted i 0 ε =
      Upper.historyRate (device ρ B).weight (band (device ρ B) mark) i 0 ε := by
    funext n
    rw [Upper.historyRate,Upper.historyRate,raw_mass]
  simpa only [Upper.gammaSup,Upper.gammaInf,Upper.timeSup,Upper.timeInf,he] using physical_rate ρ i hB

theorem raw_limit (start : ∀ B : ℕ, Fin (B+1)) :
    (∀ B : ℕ, 0 < B → Upper.gammaSup (unscaled ρ B) accepted (start B) 0 = rate ρ B ∧
      Upper.gammaInf (unscaled ρ B) accepted (start B) 0 = rate ρ B) ∧
    Tendsto (fun B : ℕ => (B:ℝ)^2 * (-rate ρ B)) atTop (𝓝 (Multiplier.K (ρ.val^2)/2)) := by
  refine ⟨fun B hB => raw_rate ρ (start B) hB,?_⟩
  simpa only [mul_neg,neg_div,neg_neg] using (interpolation ρ).neg

end RenewableSelfRevision.Stroke
