import RenewableSelfRevision.Exchange.Budget
import RenewableSelfRevision.Exchange.Update

noncomputable section
namespace RenewableSelfRevision.Exchange
open Filter Topology Set Real Finset
open scoped Classical
open RenewableSelfRevision.Learning RenewableSelfRevision.Commit

def completion (l q : ℝ) := cover 0.001 l 1 10 0 * q

theorem physical_gap {l a : ℝ} (hl : 0 ≤ l) (hu : l ≤ 1/5) (ha : 0 ≤ a) :
    completion a 0.95 < 0.95 ∧ 0.9588 < completion l 0.96 := by
  have he := (covered (m:=0.001) (by norm_num) hl (by linarith)).1
  have hh : cover 0.001 a 1 10 0 < 1 :=
    (factor_mem (by positivity) ha (by norm_num) (by norm_num)).2
  unfold completion
  constructor <;> linarith

theorem strict_example (e : Bool) (i : Fin 4) :
    atGuard 10 5 1 e e ∧ atGuard 10 5 2 e e ∧
    completion 0.1 0.95 < 0.95 ∧ 0.9588 < completion 0.2 0.96 ∧
    (1 + margins 45 (residual 10 5 2 true) 0)⁻¹ = 47/51 ∧
    47/51 < (0.922:ℝ) ∧ (4:ℝ)/47 ≤ margins 45 (residual 10 5 2 e) i := by
  obtain ⟨hl,hu⟩ := physical_gap (l:=0.2) (a:=0.1) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨(routing (by decide) (by decide) _ _).mpr rfl,
    (routing (by decide) (by decide) _ _).mpr rfl,hl,hu,?_,by norm_num,?_⟩
  · norm_num [margins,residual]
  · cases e <;> by_cases hi : i=0 <;> norm_num [margins,residual,hi]

theorem projected_witness {g : V} (e : Bool) (hg : sign e * g true < 0)
    {l a : ℝ} (hl : 0 ≤ l) (hu : l ≤ 1/5) (ha : 0 ≤ a) :
    let x := pair 0 (start e)
    let α := 0.01 / |g true|
    let d := P ((-α) • g)
    0 < α ∧ target (cover 0.001 a 1 10) id e x < 0.95 ∧
      0.9588 < target (cover 0.001 l 1 10) id e (x+d) := by
  intro x α d
  obtain ⟨hα,hx,hb,hc,_⟩ := interior_step e hg
  have hd : (x+d) false = 0 := by simp [d,x]
  unfold target
  simp only [id,hd]
  rw [show chance e (x true) = 0.95 from hb,show chance e ((x+d) true) = 0.96 from hc]
  exact ⟨hα,physical_gap hl hu ha⟩

/-- All seven real parameters including both charged latencies may vary jointly. -/
def region : Set (Fin 7 → ℝ) :=
  {z | (∀ i, 0 < z i) ∧ z 5 < 1 ∧ z 6 < 1 ∧
    cover (z 0) (z 3) (z 1) (z 2) 0 * z 5 < 0.95 ∧
    0.9588 < cover (z 0) (z 4) (z 1) (z 2) 0 * z 6}

theorem robust : IsOpen region ∧ ![0.001,1,10,0.1,0.2,0.95,0.96] ∈ region := by
  constructor
  · have hh : IsOpen {z : Fin 7 → ℝ | ∀ i, 0 < z i} := by
      rw [setOf_forall]
      exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_apply i)
    have hg (i j : Fin 7) : Continuous (fun z : Fin 7 → ℝ =>
        cover (z 0) (z i) (z 1) (z 2) 0 * z j) := by
      unfold cover factor; fun_prop
    unfold region
    refine hh.inter ((isOpen_lt (continuous_apply 5) continuous_const).inter
      ((isOpen_lt (continuous_apply 6) continuous_const).inter
        ((isOpen_lt (hg 3 5) continuous_const).inter (isOpen_lt continuous_const (hg 4 6)))))
  · refine ⟨?_, by change (0.95:ℝ) < 1;norm_num,by change (0.96:ℝ) < 1;norm_num,physical_gap (l:=0.2) (a:=0.1)
      (by norm_num) (by norm_num) (by norm_num)⟩
    intro i; fin_cases i <;> norm_num

theorem strict_gate {v fl : Rows} {base up ub lb : ℝ}
    (hb : base < 0.95) (hu : 0.9588 < up) (hv : ∀ i, (4:ℝ)/47 ≤ v i)
    (hB : ub ≤ base+0.004) (hU : up-0.004 ≤ lb)
    (hf : ∀ i, mean up v i - 0.004 ≤ fl i) (paid : Unit → Prop) (hp : paid ()) :
    gate paid (fun _ => lb) ub (fun _ => fl) () ∧
      chooseBundle (gate paid (fun _ => lb) ub (fun _ => fl)) (fun _ => lb) [()] = some () := by
  have hh : gate paid (fun _ => lb) ub (fun _ => fl) () := by
    refine ⟨hp,by dsimp;linarith,?_⟩
    intro i
    refine le_trans ?_ (hf i)
    unfold mean
    linarith [mul_le_mul hu.le (add_le_add_right (hv i) (1:ℝ)) (by norm_num) (by linarith)]
  exact ⟨hh,by simp [chooseBundle,hh]⟩

theorem funded_gate {K C : ℕ} (hc : C ≤ K) (e : Bool) {l a : ℝ}
    (hl : 0 ≤ l) (hu : l ≤ 1/5) (ha : 0 ≤ a)
    {ub lb : ℝ} {fl : Rows}
    (hB : ub ≤ completion a 0.95+0.004) (hU : completion l 0.96-0.004 ≤ lb)
    (hf : ∀ i, mean (completion l 0.96) (margins (capacity K)
      (residual (due K) (reserve K) C e)) i - 0.004 ≤ fl i)
    (paid : Unit → Prop) (hp : paid ()) :
    atGuard (due K) (reserve K) C e e ∧ gate paid (fun _ => lb) ub (fun _ => fl) () := by
  obtain ⟨h₀,h₁⟩ := physical_gap hl hu ha
  have hv (i : Fin 4) : (4:ℝ)/47 ≤ margins (capacity K)
      (residual (due K) (reserve K) C e) i :=
    le_trans (by norm_num : (4:ℝ)/47 ≤ 0.1)
      ((all_margins hc e i).1.le.trans (all_margins hc e i).2.1)
  exact ⟨(all_guards hc e e).1.mpr rfl,(strict_gate h₀ h₁ hv hB hU hf paid hp).1⟩

theorem finite_width {b δ : ℝ} (hb : b < 0.002) (hd : 0 < δ) (hu : δ ≤ 1) :
    ∀ᶠ n : ℕ in atTop, 2*(radius δ n + b) < 0.004 := by
  filter_upwards [(radius_tends hd hu).eventually (gt_mem_nhds
    (show 0 < 0.002-b by linarith))] with n hn
  change radius δ n < 0.002-b at hn
  linarith

end RenewableSelfRevision.Exchange

