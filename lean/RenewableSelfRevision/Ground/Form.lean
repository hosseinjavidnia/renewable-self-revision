import RenewableSelfRevision.Energy.Data

noncomputable section
namespace RenewableSelfRevision.Ground
open RenewableSelfRevision.Energy Set MeasureTheory Filter Topology
open scoped RealInnerProductSpace Classical

variable {ι : Type*} [Fintype ι] {v : ι → ℝ} {G : Set (ι → ℝ)} {γ : ℝ}
  {f g : Trial G} {x y : Space ι} {d e : ι → Space ι}

def Lowest (v : ι → ℝ) (f : Trial G) := ∀ g : Trial G, cost v f ≤ cost v g

def HasGrad (x : Space ι) (d : ι → Space ι) := ∀ i, (coord i).Grad x (d i)

theorem HasGrad.add (hx : HasGrad x d) (hy : HasGrad y e) : HasGrad (x+y) (d+e) := by
  intro i t ht
  rw [Pi.add_apply,map_add,map_add,hx i _ ht,hy i _ ht,add_sub_add_comm]

theorem HasGrad.sub (hx : HasGrad x d) (hy : HasGrad y e) : HasGrad (x-y) (d-e) := by
  intro i t ht
  rw [Pi.sub_apply,map_sub,map_sub,hx i _ ht,hy i _ ht,sub_sub_sub_comm]

theorem HasGrad.smul (a : ℝ) (hx : HasGrad x d) : HasGrad (a • x) (a • d) := by
  intro i t ht
  rw [Pi.smul_apply,map_smul,map_smul,hx i _ ht,smul_sub]

theorem add_support (hx : supported G x) (hy : supported G y) : supported G (x+y) := by
  filter_upwards [hx,hy,Lp.coeFn_add x y] with a ha hb he h
  rw [he,Pi.add_apply,ha h,hb h,add_zero]

theorem sub_support (hx : supported G x) (hy : supported G y) : supported G (x-y) := by
  filter_upwards [hx,hy,Lp.coeFn_sub x y] with a ha hb he h
  rw [he,Pi.sub_apply,ha h,hb h,sub_zero]

theorem scale_energy (v : ι → ℝ) (a : ℝ) (d : ι → Space ι) :
    energy v (a • d) = a^2 * energy v d := by
  rw [energy,energy,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Pi.smul_apply,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  ring

theorem unit_lower (hf : Lowest v f) (hs : supported G x) (hn : 0 ≤ x)
    (hx : x ≠ 0) (hd : HasGrad x d) : cost v f * ‖x‖^2 ≤ energy v d := by
  obtain ⟨g,_,hg⟩ := normalize hs hn hx hd
  specialize hf g
  change cost v f ≤ energy v g.diff at hf
  rw [hg,show (fun j => ‖x‖⁻¹ • d j) = ‖x‖⁻¹ • d by rfl,scale_energy,inv_pow,
    inv_mul_eq_div] at hf
  exact (le_div_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr hx))).mp hf

theorem lower (hv : ∀ i, 0 < v i) (hf : Lowest v f) (hs : supported G x)
    (hn : 0 ≤ x) (hd : HasGrad x d) : cost v f * ‖x‖^2 ≤ energy v d := by
  by_cases hx : x = 0
  · simpa only [hx,norm_zero,zero_pow (by decide : 2 ≠ 0),mul_zero] using energy_nn hv d
  exact unit_lower hf hs hn hx hd

theorem par_norm (x y : Space ι) : ‖x+y‖^2+‖x-y‖^2=2*‖x‖^2+2*‖y‖^2 := by
  rw [norm_add_sq_real,norm_sub_sq_real]
  ring

theorem par_energy (v : ι → ℝ) (d e : ι → Space ι) :
    energy v (d+e) + energy v (d-e) = 2*energy v d + 2*energy v e := by
  simp only [energy,Finset.mul_sum,← Finset.sum_add_distrib,Pi.add_apply,Pi.sub_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← mul_add,par_norm]
  ring

theorem abs_grad (hx : HasGrad x d) (hv : ∀ i, 0 < v i) :
    ∃ e, HasGrad |x| e ∧ energy v e ≤ energy v d := by
  have hh (i : ι) : ∀ᶠ t in 𝓝[>] (0:ℝ), ‖(coord i).slope t |x|‖ ≤ ‖d i‖ := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    refine le_trans ?_ ((coord i).slope_bound (hx i) ht)
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [slope_ae i ht (Lp.coeFn_abs x),slope_ae i ht (EventuallyEq.rfl
      (f := (x : (ι → ℝ) → ℝ)))] with a he he'
    rw [he,he']
    split
    · simp only [Real.norm_eq_abs,abs_mul]
      exact mul_le_mul_of_nonneg_left (abs_abs_sub_abs_le_abs_sub _ _) (abs_nonneg _)
    · exact le_rfl
  choose e hd he using fun i => (coord i).exists_grad (hh i)
  exact ⟨e,hd,Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (he i) 2) (half_pos (hv i)).le⟩

theorem abs_support (hx : supported G x) : supported G |x| := by
  filter_upwards [hx,Lp.coeFn_abs x] with a ha he h
  rw [he,ha h,abs_zero]

theorem signed_lower (hv : ∀ i, 0 < v i) (hf : Lowest v f)
    (hs : supported G x) (hd : HasGrad x d) : cost v f * ‖x‖^2 ≤ energy v d := by
  obtain ⟨e,he,h⟩ := abs_grad hd hv
  simpa only [norm_abs_eq_norm] using (lower hv hf (abs_support hs) (abs_nonneg x) he).trans h



def Optimal (v : ι → ℝ) (f : Trial G) (x : Space ι) :=
  supported G x ∧ ∃ d, HasGrad x d ∧ energy v d = cost v f * ‖x‖^2

theorem opt_of_min (hf : Lowest v f) (hg : Lowest v g) : Optimal v f g.amp := by
  refine ⟨g.support,g.diff,g.deriv,?_⟩
  rw [g.unit,one_pow,mul_one]
  exact le_antisymm (hg _) (hf _)

theorem Optimal.abs (hv : ∀ i, 0 < v i) (hf : Lowest v f) (h : Optimal v f x) :
    Optimal v f |x| := by
  obtain ⟨hs,d,hd,he⟩ := h
  obtain ⟨e,he',hh⟩ := abs_grad hd hv
  refine ⟨abs_support hs,e,he',le_antisymm ?_ (signed_lower hv hf (abs_support hs) he')⟩
  rwa [norm_abs_eq_norm,← he]

theorem Optimal.pair (hv : ∀ i, 0 < v i) (hf : Lowest v f)
    (hx : Optimal v f x) (hy : Optimal v f y) :
    Optimal v f (x+y) ∧ Optimal v f (x-y) := by
  obtain ⟨hsx,d,hd,he⟩ := hx
  obtain ⟨hsy,k,hk,hl⟩ := hy
  have ha := add_support hsx hsy
  have hs := sub_support hsx hsy
  have h1 := signed_lower hv hf ha (hd.add hk)
  have h2 := signed_lower hv hf hs (hd.sub hk)
  have heq : energy v (d+k) + energy v (d-k) =
      cost v f * ‖x+y‖^2 + cost v f * ‖x-y‖^2 := by
    rw [par_energy,he,hl,← mul_add (cost v f),par_norm]
    ring
  exact ⟨⟨ha,d+k,hd.add hk,by linarith⟩,⟨hs,d-k,hd.sub hk,by linarith⟩⟩

theorem Optimal.normalize (hf : Lowest v f) (h : Optimal v f x) (hn : 0 ≤ x) (hp : x ≠ 0) :
    ∃ g : Trial G, Lowest v g ∧ g.amp = ‖x‖⁻¹ • x := by
  obtain ⟨hs,d,hd,he⟩ := h
  obtain ⟨g,hg,hg'⟩ := Energy.normalize hs hn hp hd
  refine ⟨g,?_,hg⟩
  intro u
  suffices cost v g = cost v f by rw [this]; exact hf u
  have hxp := norm_pos_iff.mpr hp
  change energy v g.diff = _
  rw [hg',show (fun j => ‖x‖⁻¹ • d j) = ‖x‖⁻¹ • d by rfl,scale_energy,he]
  field_simp


end RenewableSelfRevision.Ground

