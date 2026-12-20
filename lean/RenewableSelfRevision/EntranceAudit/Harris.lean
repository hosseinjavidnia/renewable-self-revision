import RenewableSelfRevision.EntranceAudit.Attempt
noncomputable section
namespace RenewableSelfRevision.EntranceAudit
open HistoricalDynamics MeasureTheory Set Filter Topology
open scoped ENNReal Classical

open Window
namespace Process
variable {Y Ω : Type*} [MetricSpace Y] [MeasurableSpace Y] [MeasurableSpace Ω]
    (P : Process Y Ω) 
variable [PolishSpace Y] [BorelSpace Y] {B D U : Set Y}

variable {d p : ℝ} {x : Y} {A : Set Ω}

theorem later_success (hc : (P.view x).compatible (P.law x))
    (hu : IsClosed U) (hd : 0 ≤ d) (ha : P.Readable d A)
    (hr : ∀ᵐ w ∂P.law x, Returns P.Z U w)
    (hp : 0 < p) (h1 : p ≤ 1) (hg : ∀ y ∈ U, ENNReal.ofReal p ≤ P.law y A)
    (j : ℕ) :
    ∀ᵐ w ∂P.law x, ∃ n : ℕ, w ∈ P.observe (sequence P.Z U d (j+n)) A := by
  let V := P.quiet U d A j
  let q := fun n => (P.law x).real (V n)
  have he (n : ℕ) : q (n+1) ≤ q n * (1-p) :=
    P.contraction hc (P.all_down hu x d (j+n)) (P.earlier x hu hd ha j n)
      (hr.mono fun _ hr => all_finite hr _ _) hp.le
      (fun _ hf => hg _ (P.all_reached hu hf)) ha
  have h0 : q 0 = 1 := by simp [q,V,quiet]
  have hl := (conditionalWindows hp h1 h0 (fun _ => measureReal_nonneg) he).2.1
  have hh : (P.law x).real (⋂ n, V n) ≤ 0 :=
    ge_of_tendsto hl (Eventually.of_forall fun i => measureReal_mono (iInter_subset V i))
  have hz := (measureReal_eq_zero_iff (measure_ne_top _ _)).mp (le_antisymm hh measureReal_nonneg)
  rw [ae_iff]
  refine measure_mono_null (fun w h => ?_) hz
  apply mem_iInter.mpr
  intro n
  induction n with
  | zero => exact mem_univ _
  | succ n ih => exact ⟨ih,fun hn => h ⟨n,hn⟩⟩

omit [PolishSpace Y] [BorelSpace Y] in
theorem separated (hu : IsClosed U) (hd : 0 < d) {w : Ω} (hr : Returns P.Z U w) (n : ℕ) :
    (sequence P.Z U d n w).toReal + d < (sequence P.Z U d (n+1) w).toReal := by
  have hh := ENNReal.toReal_mono (all_finite hr d (n+1)) (P.ordered (d:=d) hu n w)
  rw [plus,ENNReal.toReal_add (all_finite hr _ _) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (by positivity)] at hh
  linarith

omit [PolishSpace Y] [BorelSpace Y] in
theorem unbounded (hu : IsClosed U) (hd : 0 < d) {w : Ω} (hr : Returns P.Z U w) (n : ℕ) :
    n*d ≤ (sequence P.Z U d n w).toReal := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    linarith [P.separated hu hd hr n]

def recurrent (U : Set Y) (A : Set Ω) (w : Ω) :=
  ∀ t : ℝ, ∃ s, 0 ≤ s ∧ t < s ∧ P.Z w s ∈ U ∧ P.next w s ∈ A

theorem harris {π : Measure Y} [IsFiniteMeasure π] (hc : (P.view x).compatible (P.law x))
    (hu : MeasurableSet U) (hm : 0 < π U) (hd : 0 < d) (ha : P.Readable d A)
    (hr : ∀ C ⊆ U, IsCompact C → 0 < π C → ∀ᵐ w ∂P.law x, Returns P.Z C w)
    (hp : 0 < p) (h1 : p ≤ 1) (hg : ∀ y ∈ U, ENNReal.ofReal p ≤ P.law y A) :
    ∀ᵐ w ∂P.law x, P.recurrent U A w := by
  obtain ⟨b,hb,hb'⟩ := exists_between hm
  obtain ⟨C,hc',hk,hm'⟩ := compactProjection (μ:=π) id continuous_id hu
    (b:=b) (by rwa [image_id])
  rw [image_id] at hm'
  have hv := hr C hc' hk (hb.trans_le hm')
  have hg' := P.later_success hc hk.isClosed hd.le ha hv hp h1
    (fun y hy => hg y (hc' hy))
  filter_upwards [hv,ae_all_iff.mpr hg'] with w hw he
  intro t
  obtain ⟨j,hj⟩ := exists_nat_gt (t/d)
  obtain ⟨n,hn⟩ := he j
  have ht := (div_lt_iff₀ hd).mp hj
  have hl : t < (j+n:ℕ)*d := ht.trans_le
    (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_add_right j n) hd.le)
  exact ⟨_, ENNReal.toReal_nonneg, hl.trans_le (P.unbounded hk.isClosed hd hw _),
    hc' (P.all_reached hk.isClosed hn.1),hn.2⟩

end Process
end RenewableSelfRevision.EntranceAudit
