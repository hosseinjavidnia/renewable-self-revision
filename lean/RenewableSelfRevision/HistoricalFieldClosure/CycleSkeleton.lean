import RenewableSelfRevision.HistoricalFieldClosure.CycleMinor

/-! Discharge the skeleton package on the W05 process itself. -/
noncomputable section
namespace RenewableSelfRevision.HistoricalFieldClosure
open MeasureTheory ProbabilityTheory Filter Set Topology Real
open scoped ENNReal
open HistoricalFieldAudit
open scoped NNReal
namespace Cycle
variable {ι : Type*} [Fintype ι]
variable (m : ι → Mode) (c : Fin 6 → ι → ℝ)
    (G : Gate (Unit × (ι → ℝ))) {r : ℝ} (hr : 0 < r)

def eval (t : ℝ) (f : E ι → ℝ) (x : E ι) := ∫ y, f y ∂P m c G hr t x

theorem semigroup {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (x : E ι) {f : E ι → ℝ}
    (hi : Integrable f (P m c G hr (s+t) x)) :
    eval m c G hr (s+t) f x = eval m c G hr s (eval m c G hr t f) x := by
  unfold eval
  unfold P at hi ⊢
  rw [add_comm s t,Channels.compose _ _ _ _ _ hs ht] at hi ⊢
  exact Kernel.integral_comp hi

theorem test {f : E ι → ℝ} (hf : Test f) (s : ℝ) : Test (eval m c G hr s f) :=
  ⟨(hf.1.stronglyMeasurable.integral_kernel (κ:=P m c G hr s)).measurable,
    fun _ => hf.bounds _⟩

def K (a B : ℝ) := B^2/a^2 + (∑ i, (m i).σ^2)/a

variable [Nonempty ι]
theorem skeleton (hG : ∀ z, G.read z ≤ 1) (hg : ∀ z, 0 < G.read z)
    {a B : ℝ} (ha : 0 < a) (hm : ∀ i, a ≤ (m i).a)
    (hb : 0 ≤ B) (hc : ∀ phase, ∑ i, c phase i ^ 2 ≤ B^2) :
    ∃ S : Skeleton (E ι), S.V = V ∧ S.K = K m a B ∧
      ∀ n : ℕ, S.P n = P m c G hr n := by
  let R := 2*K m a B + 1
  obtain ⟨τ,hτ,hl⟩ := minorize m c G hr hG hg R
  have hd := (channels hr).drift G (fixed Unit) m c ha hm hb hc
  have hK : 0 ≤ K m a B := by unfold K; positivity
  have hf (n : ℕ) (x : E ι) : Integrable V (P m c G hr n x) :=
    (hd x (Nat.cast_nonneg n)).1
  have hz : V (embed 0 (0:ι → ℝ)) ≤ R := by simp [V,embed,R]; linarith
  let S : Skeleton (E ι) := {
    P := fun n => P m c G hr n
    V := V
    q := exp (-a)
    K := K m a B
    R := R
    τ := τ
    prob := fun _ _ => inferInstance
    start := fun x => by rw [Nat.cast_zero];exact (channels hr).initial _ _ _ _ _
    meas := fun _ h n => (test m c G hr h n).1
    semigroup := fun f h n k x => by
      rw [Nat.cast_add]
      exact semigroup m c G hr (Nat.cast_nonneg n) (Nat.cast_nonneg k) x (h.int _)
    Vm := Vmeas
    Vp := Vpos
    finite := hf
    moment := fun n x => by
      have hi := hf (n+1) x
      rw [Nat.cast_add] at hi ⊢
      exact semigroup m c G hr (Nat.cast_nonneg n) (Nat.cast_nonneg 1) x hi
    qp := (exp_pos _).le
    qu := exp_lt_one_iff.mpr (neg_lt_zero.mpr ha)
    Kp := hK
    Rp := lt_add_one _
    drift := fun x => by
      simpa only [Nat.cast_one,mul_one,K] using (hd x (T:=1) zero_le_one).2
    Tf := isFiniteMeasure_of_le _ (hl _ hz)
    Tp := hτ
    minor := fun x hx => by rw [Nat.cast_one];exact hl x hx }
  exact ⟨S,rfl,rfl,fun _ => rfl⟩

end Cycle
end RenewableSelfRevision.HistoricalFieldClosure
