import RenewableSelfRevision.JointLearning.Mark
import RenewableSelfRevision.JointLearning.Episode
import RenewableSelfRevision.Formation.Open
import RenewableSelfRevision.Commit.Gate

noncomputable section
namespace RenewableSelfRevision.JointLearning
open Filter Topology Set Real Finset
open scoped Classical
open RenewableSelfRevision.Learning RenewableSelfRevision.Commit RenewableSelfRevision.Predictor MeasureTheory ProbabilityTheory

theorem concrete {p C U M N w : ℝ} (hp : 0.995 < p) (hp1 : p ≤ 1)
    (hc : 0.999^2 * Formation.race 50 ≤ C)
    (hu : U ∈ Set.Icc (0:ℝ) 1) (hm : M ≤ 1) (hn : N ≤ 1)
    (hc1 : C ≤ 1) (hw : 0.995 ≤ w) :
    let H := Formation.race 5
    let L := Formation.race 3
    stable p H L C U N M w ∧ 0.8 < combo p H L C U w ∧
    ∀ F : Four, (∀ i, -1 + (1+0.85)*combo p H L C U w ≤ F i) →
      ∀ i, 0.48 < F i := by
  have hh := Formation.wins hp hp1 hc hu hm hn hc1 hw rfl rfl
  exact ⟨(le_max_left ..).trans_lt hh,(le_max_right ..).trans_lt hh,
    fun _ hf => Formation.floors hh _ hf⟩

open Act

theorem chosen {H L C U N M w p e a : ℝ} {S : Act → ℝ}
    {B : Act → Four} {paid : Act → Prop}
    (hc : paid combined)
    (hs : S combined ≥ combo p H L C U w - e)
    (hr : S replace ≤ promote p H L C U + e)
    (hh : S hold ≤ a) (ha : a ≤ promote p H L N M + e)
    (hf : ∀ i, -1 + (1+0.85)*combo p H L C U w - e ≤ B combined i)
    (hg : max (promote p H L C U) (promote p H L N M) + 2*e < combo p H L C U w)
    (hv : 0.8 < combo p H L C U w) (he : e ≤ 0.48)
    [DecidablePred (gate paid S a B)] :
    chooseBundle (gate paid S a B) S Trial.menu = some combined := by
  have hg1 := le_max_left (promote p H L C U) (promote p H L N M)
  have hg2 := le_max_right (promote p H L C U) (promote p H L N M)
  have ok : gate paid S a B combined := ⟨hc,by linarith,fun i => by linarith [hf i]⟩
  have hi : combined ∈ Trial.menu := by simp [Trial.menu]
  have h := chosen_spec (gate paid S a B) S Trial.menu
  cases hj : chooseBundle (gate paid S a B) S Trial.menu with
  | none => rw [hj] at h;exact (h _ hi ok).elim
  | some j =>
    rw [hj] at h
    have hu := h.2.2 combined hi ok
    cases j
    · exfalso;linarith
    · exfalso;linarith
    rfl

theorem cap_error {α δ p n : ℝ} (ha : 0 < α) (ha' : α ≤ 1)
    (hp : 0 < p) (hp' : p ≤ 1) (hd : 0 < δ)
    (hn : 32/(3*δ^2)*(log (2/α)+log (1/p)) ≤ n) :
    exp (-(n*δ^2/8)) < 0.4 := by
  have hh : log 2 ≤ log (2/α) :=
    log_le_log (by norm_num) ((le_div_iff₀ ha).mpr (by linarith))
  have hl := log_nonneg ((one_le_div hp).mpr hp')
  rw [←mul_div_right_comm,div_le_iff₀ (by positivity)] at hn
  have he : (exp (-(n*δ^2/8)))^3 ≤ (1/2:ℝ)^4 := by
    rw [←exp_nat_mul,one_div,←exp_log (show (0:ℝ)<2 by norm_num),←exp_neg,←exp_nat_mul]
    exact exp_le_exp.mpr (by norm_num;linarith)
  by_contra! h
  have ht := pow_le_pow_left₀ (by norm_num) h 3
  linarith

theorem blind {A B C D p z : ℝ} (ha : A ∈ Set.Icc 0 1) (hb : B ∈ Set.Ico 0 0.001)
    (hc : C ∈ Set.Ico 0 0.001) (hd : D ∈ Set.Icc 0 1)
    (hp : p ∈ Set.Icc 0 1) (hz : z ≤ 1) :
    z * mix p (A+B) (C+D) / 2 < 0.501 := by
  rw [div_lt_iff₀ (by norm_num : (0:ℝ)<2)]
  exact (delayed_mix (add_nonneg ha.1 hb.1) (add_nonneg hc.1 hd.1) hp hz).trans_lt
    (max_lt (by linarith [ha.2,hb.2]) (by linarith [hc.2,hd.2]))

theorem paid_policy {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {potential omitted delay complete : Set Ω} {H miss : ℝ}
    (hm : 0.999 < H)
    (hp : Formation.race 50*Formation.race 5*H ≤ μ.real potential)
    (hbad : μ.real omitted ≤ 0.03) (ht : μ.real delay ≤ miss/2) (he : miss ≤ 0.4)
    (hs : potential ⊆ complete ∪ omitted ∪ delay) :
    0.58 < μ.real complete := by
  have hi := (measureReal_mono (μ:=μ) hs).trans ((measureReal_union_le ..).trans
    (add_le_add_right (measureReal_union_le ..) _))
  have hr := mul_le_mul Formation.paired.1.le hm.le (by norm_num) (by linarith [Formation.paired.1])
  linarith

theorem service_gap {A B X Y e : ℝ} (hx : 0.58 < X) (hy : Y < 0.501)
    (ha : |A-X| ≤ e) (hb : |B-Y| ≤ e) (he : e < 0.0395) : B < A := by
  linarith [(abs_le.mp ha).1,(abs_le.mp hb).2]

end RenewableSelfRevision.JointLearning

