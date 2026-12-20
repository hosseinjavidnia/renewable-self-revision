import RenewableSelfRevision.Spill.Rare
noncomputable section
namespace RenewableSelfRevision.Spill
open Markov Markov.Law Coefficient Lower Upper Filter Topology MeasureTheory Real
open scoped Classical InnerProductSpace
variable {κ ι S A E : Type*} [Fintype S] [Fintype A] [Fintype κ] [Fintype ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  (Q : Law S A) (o : S) (Y : S → A → E)
  (service : ℝ → S → List A → Prop)
  (L : κ → S → A → List ℝ) (R : ι → S → A → List ℝ)
  (ℓ : ι → E →L[ℝ] ℝ) {D : Set (ι → ℝ)}
  {γ : ℝ} {e : ℝ → ℝ}
variable (hy : Q.center o (Q.row Y) = 0)
    (hL : ∀ j, Q.center o (Q.row (net (L j))) < 0)
    (he : ∀ j i a, net (R j) i a = ℓ j (Y i a)) (hd : Joint.Geometry D γ)
    (hr : Joint.Readiness Q service L R D e)

def centerAt (hd : Joint.Geometry D γ) :=
  mean (ContinuousLinearMap.pi ℓ) D (lawMap Q o Y) hd

def reading (g : E →L[ℝ] ℝ) (B : ℝ) (i : S) (w : List A) :=
  B*g (Q.accumulated Y i w)/w.length

include hy he hL hd hr in
theorem below (g : E →L[ℝ] ℝ) (c : ℝ)
    (hc : value Q o Y ℓ D g - c < value Q o Y ℓ D 0) :
    rare Q service (fun B i w => (c/B)*w.length ≤ g (Q.accumulated Y i w)) := by
  obtain ⟨v,hv,hv'⟩ := exists_between hc
  obtain ⟨r,hr₁,hr₂⟩ := exists_between (sub_lt_iff_lt_add.mp hv)
  have ht := tail Q o Y service L R ℓ hy he hd hr g c hr₁
  have hh := denominator Q o Y service L R ℓ hy hL he hd hr hv'
  refine ⟨v-(r-c),by linarith,?_⟩
  filter_upwards [ht,hh] with B he hf
  filter_upwards [he,hf] with n hn hm i
  refine ⟨(exp_pos _).trans_le (hm i), (hn i).trans ?_⟩
  apply le_trans _ (mul_le_mul_of_nonneg_left (hm i) (exp_pos _).le)
  rw [←exp_add,exp_le_exp]
  exact le_of_eq (by ring)

include hy he hL hd hr in
theorem one_side (g : E →L[ℝ] ℝ) {δ : ℝ} (hδ : 0 < δ) :
    rare Q service (fun B i w => centerAt Q o Y ℓ hd g + δ ≤ reading Q Y g B i w) := by
  let m := centerAt Q o Y ℓ hd g
  let v := quadratic (lawMap Q o Y) g
  have hh : Tendsto (fun u : ℝ => u*v) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_id.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0)).mul_const v
  obtain ⟨u,hv,hu⟩ := ((hh.eventually (gt_mem_nhds hδ)).and
    (self_mem_nhdsWithin : ∀ᶠ u in 𝓝[>] (0:ℝ), u ∈ Set.Ioi 0)).exists
  change u*v < δ at hv
  change 0 < u at hu
  have hx : value Q o Y ℓ D (u • g) - value Q o Y ℓ D 0 ≤ u*m + u^2*v :=
    (line (ContinuousLinearMap.pi ℓ) D (lawMap Q o Y) hd g u).2
  have hp := below Q o Y service L R ℓ hy hL he hd hr (u • g) (u*(m+δ))
    (by linarith only [hx,mul_lt_mul_of_pos_left hv hu])
  apply smaller Q service hp
  filter_upwards [eventually_gt_atTop (0:ℝ)] with B hb
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn i w hw _ _ hg
  have hlen : 0 < (w.length : ℝ) := by rw [hw]; exact_mod_cast hn
  change m+δ ≤ B*g (Q.accumulated Y i w)/w.length at hg
  rw [le_div_iff₀ hlen] at hg
  rw [ContinuousLinearMap.smul_apply,smul_eq_mul,div_mul_eq_mul_div,div_le_iff₀ hb]
  linarith only [mul_le_mul_of_nonneg_left hg hu.le]

include hy he hL hd hr in
theorem concentrate (g : E →L[ℝ] ℝ) {δ : ℝ} (hδ : 0 < δ) :
    rare Q service (fun B i w => δ ≤ |reading Q Y g B i w - centerAt Q o Y ℓ hd g|) := by
  have h := both Q service (one_side Q o Y service L R ℓ hy hL he hd hr g hδ)
    (one_side Q o Y service L R ℓ hy hL he hd hr (-g) hδ)
  apply smaller Q service h
  filter_upwards with B
  filter_upwards with n i w _ _ _ hg
  rw [map_neg, show reading Q Y (-g) B i w = -reading Q Y g B i w by
    simp [reading,neg_div]]
  by_contra! hh
  exact (not_lt.mpr hg) (abs_lt.mpr (by constructor <;> linarith [hh.1,hh.2]))

end RenewableSelfRevision.Spill
