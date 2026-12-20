import RenewableSelfRevision.Probe.Apply
import RenewableSelfRevision.Heat.TimeAll
import RenewableSelfRevision.Duration.Boundary
import RenewableSelfRevision.Duration.Short

/-! Translate a one-store ordered probe to a width, including an
independently measured response for which only the inverse is isolated. -/
noncomputable section
namespace RenewableSelfRevision.Probe
open Filter Topology MeasureTheory Wiener Coefficient Service Set Upper Markov Markov.Law
open Joint Reserve
open scoped Classical
variable {S A : Type*} [Fintype A] [Fintype S] (Q : Law S A) (o : S)
  (L : S → A → List ℝ) {v T θ a : ℝ} {u : ℝ → ℝ} {f : ℝ → ℝ → S → ℝ}

def scalar (T B x : ℝ) (i : S) := Duration.prob Q L B x (horizon T B) i
def passes (f : ℝ → ℝ → S → ℝ) (θ B : ℝ) (x : Unit → ℝ) (i : S) := θ ≤ f B (x ()) i

def convergence (f : ℝ → ℝ → S → ℝ) (u : ℝ → ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ B in atTop, ∀ x ∈ Icc (0:ℝ) 1, ∀ i, |f B x i-u x| < ε

omit [Fintype S] in
theorem trial_eq (T B x : ℝ) (i : S) :
    trial Q (fun _ : Unit => L) T B (fun _ => x) i = scalar Q L T B x i := by
  unfold trial scalar Duration.prob
  congr 1
  funext w
  simp [ok,Duration.fundedFrom]

theorem scalar_limit (hm : Duration.mean Q o L = 0)
    (hv : 0 < Duration.variance Q o L) (ht : 0 < T) :
    convergence (scalar Q L T) (Heat.u (Duration.variance Q o L) T) := by
  let ℓ := fun _ : Unit => ContinuousLinearMap.id ℝ ℝ
  let Y := net L
  let D := Q.driver o (Q.correct o Y)
  have he : fluctuates ℓ D := fun _ => hv
  intro ε hp
  filter_upwards [uniform_limit Q o Y (fun _ : Unit => L) ℓ (fun _ _ _ => rfl)
    ht hm he ε hp] with B hB x hx i
  have hc := hB i (fun _ => x) ⟨fun _ => hx.1,fun _ => hx.2⟩
  have eq : response ℓ D T (fun _ => x) = Heat.u (Duration.variance Q o L) T x := by
    have hs : shut ℓ T (fun _ => x) 1 = Heat.cap (axis ℓ ()) T x 1 := by
      ext w
      exact ⟨fun h => mem_iInter.mp h (),fun h => mem_iInter.mpr fun _ => h⟩
    rw [response,hs,Heat.cap_eq]
    exact Heat.survival_eq (axis ℓ ()) D (he ()) ht hx.1 hx.2
  rw [trial_eq,eq] at hc
  exact hc

theorem interval_iff (ha : 0 < a) (x : Unit → ℝ) :
    x ∈ RobinPass.interval a ↔ x () ∈ Icc 0 a := by
  change a⁻¹ • x ∈ box Unit ↔ _
  constructor
  · intro h
    exact ⟨nonneg_of_mul_nonneg_right (h.1 ()) (inv_pos.mpr ha),
      by simpa using (inv_mul_le_iff₀ ha).mp (h.2 ())⟩
  · intro h
    exact ⟨fun _ => mul_nonneg (inv_nonneg.mpr ha.le) h.1,fun _ =>
      (inv_mul_le_iff₀ ha).mpr (by simpa using h.2)⟩

theorem twice {b : ℝ} :
    dilate b (RobinPass.interval a) = RobinPass.interval (b*a) := by
  ext x
  change a⁻¹ • b⁻¹ • x ∈ box Unit ↔ (b*a)⁻¹ • x ∈ box Unit
  rw [smul_smul,mul_inv_rev]

omit [Fintype S] in
theorem isolated (hm : AntitoneOn u (Icc (0:ℝ) 1)) (hi : Duration.Isolated u θ a)
    (hu : convergence f u) : brackets (RobinPass.interval a) (passes f θ) := by
  intro e he
  have ha := hi.1.1
  have hb := hi.1.2
  have hc : 0 < 1-e := sub_pos.mpr he.2
  have hd : 0 < 1+e := add_pos zero_lt_one he.1
  have hl := mul_pos hc ha
  have hl' : (1-e)*a < a := by nlinarith [mul_pos he.1 ha]
  have hr : a < (1+e)*a := by nlinarith [mul_pos he.1 ha]
  filter_upwards [Duration.width_intervals hm hi hu _ (min ((1+e)*a) 1)
    hl.le hl' (lt_min hr hb) (min_le_right ..)] with B hB x hx i
  have hx' : x () ∈ Icc 0 1 := ⟨hx.1 (),hx.2 ()⟩
  rw [twice,twice,interval_iff hl,interval_iff (mul_pos hd ha)]
  exact ⟨fun h => ((hB _ hx' i).1 h.2).le,
    fun h => ⟨hx'.1,((hB _ hx' i).2 h).le.trans (min_le_left ..)⟩⟩

theorem heat_isolated (hv : 0 < v) (ht : 0 < T) (hθ : 0 < θ) (hs : θ < Heat.u v T 0) :
    Duration.Isolated (Heat.u v T) θ (Heat.width v T θ) := by
  obtain ⟨h,h'⟩ := Heat.width_spec hv ht hθ hs
  have hw := Ioo_subset_Icc_self h
  exact ⟨h,fun _ hx ha => h' ▸ Heat.u_strictAnti hv ht hx hw ha,
    fun _ hx ha => (Heat.u_strictAnti hv ht hw hx ha).trans_eq h'⟩

theorem critical (hm : Duration.mean Q o L = 0)
    (hv : 0 < Duration.variance Q o L) (ht : 0 < T)
    (hθ : 0 < θ) (hs : θ < Heat.u (Duration.variance Q o L) T 0) :
    brackets (RobinPass.interval (Heat.width (Duration.variance Q o L) T θ))
      (passes (scalar Q L T) θ) :=
  isolated (Heat.u_strictAnti hv ht).antitoneOn (heat_isolated hv ht hθ hs)
    (scalar_limit Q o L hm hv ht)

end RenewableSelfRevision.Probe
