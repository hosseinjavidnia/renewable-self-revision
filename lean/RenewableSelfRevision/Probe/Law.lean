import RenewableSelfRevision.Probe.Factor

/-! Quiet loss for an actual operating reference, transfer from a probe
at a different variance, and divergence at the limiting ceiling. -/
noncomputable section
namespace RenewableSelfRevision.Probe
open Filter Topology Set Upper Markov Markov.Law
open Joint Reserve Real
open scoped Classical
variable {S Z A κ H U : Type*} [Fintype A] [Fintype S] [Nonempty S] [Fintype Z] [Fintype κ]
    (M : Perron.Block S A) (Q : Law Z A) (f : Z → S) (o : Z)
    (L : κ → Z → A → List ℝ) (W : Z → A → List ℝ)
    (s : Schedule Unit Z A H)
    {a T θ : ℝ} {u : ℝ → ℝ} {g : ℝ → ℝ → H → ℝ}

def events (g : ℝ → ℝ → H → ℝ) (θ : ℝ) :=
  funded_checks Q L (fun _ : Unit => W) (passes g θ) s
def serviceFactor (g : ℝ → ℝ → H → ℝ) (θ : ℝ) :=
  factor (physical M f) (events Q L W s g θ)

variable (h : Shadow M Q f) (hm : Duration.mean Q o W = 0)
    (hv : 0 < Duration.variance Q o W) (hl : ∀ j, Duration.mean Q o (L j) < 0)

include h hm hv in
theorem law (hl : ∀ j, Duration.mean Q o (L j) < 0)
    (ha : a ∈ Ioc (0:ℝ) 1) (hb : brackets (RobinPass.interval a) (passes g θ))
    (j : ℝ → Z) :
    (∀ᶠ B in atTop, ∀ i, 0 < serviceFactor M Q f L W s g θ B i) ∧
    Tendsto (fun B => B^2 * log (M.eigen.root/serviceFactor M Q f L W s g θ B (j B)))
      atTop (𝓝 (price (Duration.variance Q o W) a)) := by
  obtain ⟨_,hd⟩ := readiness Q L (fun _ : Unit => W) _ s (interval_geometry ha) hb
  have hh := quiet M Q f o L W (events Q L W s g θ) h hm hv hl ha hd
  refine ⟨factor_pos hh,?_⟩
  simpa only [neg_neg] using factor_limit M.eigen.pos hh j

omit [Fintype Z] [Fintype κ] in
theorem no_paths (hn : nonePass g θ) :
    ∀ᶠ B in atTop, ∀ i w, ¬ events Q L W s g θ B i w := by
  filter_upwards [hn] with B hB i w hw
  obtain ⟨x,⟨hx,hx'⟩,_⟩ := hw.2.2.1 [] w rfl
  exact (hB _ ⟨hx.1 (),hx.2 ()⟩ _).not_ge hx'

theorem narrow {v r : ℝ} (hv : 0 < v) :
    ∃ a ∈ Ioc (0:ℝ) 1, -price v a < r := by
  have ht : Tendsto (fun a : ℝ => r*(8*a^2)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using (show Continuous (fun a : ℝ => r*(8*a^2)) by fun_prop).continuousWithinAt
      (x:=(0:ℝ)) (s:=Ioi 0) |>.tendsto
  obtain ⟨a,ha,ha'⟩ := ((ht.eventually_const_lt (neg_neg_of_pos
    (mul_pos (sq_pos_of_pos pi_pos) hv))).and (Ioo_mem_nhdsGT zero_lt_one)).exists
  refine ⟨a,Ioo_subset_Ioc_self ha',?_⟩
  rw [price,← neg_div,div_lt_iff₀ (by have := ha'.1; positivity)]
  exact ha

omit [Fintype κ] in
include h hm hv in
theorem infinite (hx : vanishes g θ) (j : ℝ → Z) :
    Tendsto (fun B => scaled M.eigen.root B (serviceFactor M Q f L W s g θ B (j B)))
      atTop (𝓝 ⊤) := by
  apply divergent M.eigen.pos (p:=physical M f) (F:=events Q L W s g θ)
    (fun _ _ => M.weight_nn _ _)
  intro r
  obtain ⟨a,ha,hr⟩ := narrow (r:=r) hv
  refine quiet_upper M Q f o W _ h hm hv ha (d:=fun _ => 0) tendsto_const_nhds
    (Eventually.of_forall fun _ => le_rfl) ?_ hr
  filter_upwards [hx a ha] with B hB i w _ hw
  refine ⟨0,le_rfl,?_⟩
  intro u v he
  obtain ⟨x,⟨hx,hx'⟩,he'⟩ := hw.2.2.1 u v he
  rw [add_zero,one_mul]
  exact ⟨x,(interval_iff ha.1 x).mpr ⟨hx.1 (),hB _ ⟨hx.1 (),hx.2 ()⟩ _ hx'⟩,he'⟩

variable [Fintype H] [Fintype U] (P : Law H U) (k : H) (W' : H → U → List ℝ)

include h hm hv hl in
theorem from_future (hf : Duration.mean P k W' = 0)
    (hs : 0 < Duration.variance P k W') (ht : 0 < T)
    (hθ : 0 < θ) (hu : θ < Heat.u (Duration.variance P k W') T 0)
    (j : ℝ → Z) (j' : ℝ → H) :
    let a := Heat.width (Duration.variance P k W') T θ
    let lamQ := serviceFactor M Q f L W s (scalar P W' T) θ
    Tendsto (fun B => stockFloor (scalar P W' T) θ B (j' B)) atTop (𝓝 (1-a)) ∧
    (∀ᶠ B in atTop, ∀ i, 0 < lamQ B i) ∧
    Tendsto (fun B => B^2 * log (M.eigen.root/lamQ B (j B)))
      atTop (𝓝 (π^2*Duration.variance Q o W/(8*a^2))) := by
  have ha := Ioo_subset_Ioc_self (Heat.width_spec hs ht hθ hu).1
  have hb := critical P k W' hf hs ht hθ hu
  exact ⟨floor_limit ha hb j',law M Q f o L W s h hm hv hl ha hb j⟩

include h hm hv hl in
theorem with_surplus (hf : Duration.mean P k W' < 0) (ht : 0 < T)
    (hθ : θ < 1) (j : ℝ → Z) :
    let lamQ := serviceFactor M Q f L W s (scalar P W' T) θ
    Tendsto (fun B => B^2 * log (M.eigen.root/lamQ B (j B)))
      atTop (𝓝 (π^2*Duration.variance Q o W/8)) := by
  have ha : (1:ℝ) ∈ Ioc (0:ℝ) 1 := ⟨one_pos,le_rfl⟩
  simpa [price] using (law M Q f o L W s h hm hv hl ha (surplus P k W' hf ht hθ) j).2

omit [Fintype κ] in
include h hm hv in
theorem boundary (hf : Duration.mean P k W' = 0)
    (hs : 0 < Duration.variance P k W') (ht : 0 < T)
    (hθ : Heat.u (Duration.variance P k W') T 0 ≤ θ) (j : ℝ → Z) :
    Tendsto (fun B => scaled M.eigen.root B
      (serviceFactor M Q f L W s (scalar P W' T) θ B (j B))) atTop (𝓝 ⊤) :=
  infinite M Q f o L W s h hm hv (at_ceiling P k W' hf hs ht hθ) j

end RenewableSelfRevision.Probe
