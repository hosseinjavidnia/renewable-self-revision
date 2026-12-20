import RenewableSelfRevision.Coefficient.Physical
import RenewableSelfRevision.Coefficient.SpillPenalty
import RenewableSelfRevision.Coefficient.Available

/-!
# Weighted spill on physical paths

The terminal spill statistic is nonnegative, continuous in both arguments
separately, and exactly additive at a join. Its zero set on the survival
event is exactly the mixed reflected section.
-/

namespace RenewableSelfRevision.Coefficient
open Filter Set MeasureTheory RenewableSelfRevision.Wiener RenewableSelfRevision.LogConcave
open scoped NNReal Topology

variable {E I F : Type*}

def StrictWeight (a : (I → ℝ) →ₗ[ℝ] ℝ) : Prop :=
  ∀ x, 0 ≤ x → 0 ≤ a x ∧ (a x = 0 → x = 0)

theorem strictWeight_of_unit [Fintype I] [DecidableEq I] {a : (I → ℝ) →ₗ[ℝ] ℝ}
    (h : ∀ i, 0 < a (unitCoord i)) : StrictWeight a := by
  intro x hx
  have he : a x = ∑ i, x i * a (unitCoord i) := by
    have hh : x = ∑ i, x i • unitCoord i := by
      convert (Finset.univ_sum_single x).symm using 1
      refine Finset.sum_congr rfl fun i _ => ?_
      ext j
      simp [unitCoord, Pi.single_apply, mul_ite]
    conv_lhs => rw [hh]
    simp [map_sum]
  have hh (i : I) (_ : i ∈ Finset.univ) : 0 ≤ x i * a (unitCoord i) :=
    mul_nonneg (hx i) (h i).le
  rw [he]
  refine ⟨Finset.sum_nonneg hh, fun hz => ?_⟩
  ext i
  exact (mul_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg hh).mp hz i
    (Finset.mem_univ _))).resolve_right (h i).ne'

variable [NormedAddCommGroup E] [NormedSpace ℝ E]
    (R : I ⊕ F → E →L[ℝ] ℝ)
    {G : Set (I ⊕ F → ℝ)} {S T : ℝ} {a : (I → ℝ) →ₗ[ℝ] ℝ}

noncomputable def spill (a : (I → ℝ) →ₗ[ℝ] ℝ) (T : ℝ) (x : I → ℝ) (w : C(ℝ≥0,E)) :=
  a (endpoint R x w T - (x + displacement R w T))

theorem spill_bounds (ha : StrictWeight a) (T : ℝ) (x : I → ℝ) (w : C(ℝ≥0,E)) :
    0 ≤ spill R a T x w ∧
      (spill R a T x w = 0 → endpoint R x w T = x + displacement R w T) := by
  have he : 0 ≤ endpoint R x w T - (x + displacement R w T) :=
    sub_nonneg.mpr (fun i => (reflected_bounds (useHistory_bdd R w T (.inl i))
      (x i) _).1)
  exact ⟨(ha _ he).1,fun hz => sub_eq_zero.mp ((ha _ he).2 hz)⟩

theorem spill_splice (a : (I → ℝ) →ₗ[ℝ] ℝ) (x : I → ℝ) (w v : C(ℝ≥0,E))
    (hS : 0 ≤ S) (hT : 0 ≤ T) :
    spill R a (S+T) x (splice S.toNNReal (w,v)) =
      spill R a S x w + spill R a T (endpoint R x w S) v := by
  have he : displacement R (splice S.toNNReal (w,v)) (S+T) =
      displacement R w S + displacement R v T := by
    ext i
    simp [displacement, uses, splice_last w v hS hT]
  unfold spill
  rw [he, endpoint_splice R x w v hS hT, ← map_add]
  congr 1
  abel

theorem section_ready (hn : ∀ g ∈ G, 0 ≤ g) (a : (I → ℝ) →ₗ[ℝ] ℝ) (hT : 0 ≤ T)
    (x : I → ℝ) {w : C(ℝ≥0,E)} (hw : w ∈ continuousEvent (uses R) G T x) :
    w ∈ ready R G T x ∧ spill R a T x w = 0 := by
  have he (t : ℝ) (ht : t ∈ Icc 0 T) : physical R x w t = mixedPath x (uses R w) t := by
    ext i
    cases i with
    | inr j => rfl
    | inl i =>
      refine (reflected_no_spill_iff (useHistory_bdd R w t (.inl i)) (x i) _).mpr ?_
      rintro _ ⟨s,hs,rfl⟩
      exact hn _ (hw s ⟨hs.1,hs.2.trans ht.2⟩) (.inl i)
  refine ⟨fun t ht => by rw [he t ht]; exact hw t ht, ?_⟩
  have hend : endpoint R x w T = x + displacement R w T :=
    funext fun _ => congrFun (he T (right_mem_Icc.mpr hT)) _
  rw [spill, hend, sub_self, map_zero]

theorem ready_no_spill (hn : ∀ g ∈ G, 0 ≤ g) (ha : StrictWeight a) (hT : 0 ≤ T)
    (x : I → ℝ) :
    ready R G T x ∩ {w | spill R a T x w = 0} =
      continuousEvent (uses R) G T x := by
  refine Subset.antisymm ?_ (fun _ hw => section_ready R hn a hT x hw)
  rintro w ⟨hw,hz⟩ t ht
  have he := (spill_bounds R ha T x w).2 hz
  have hh : physical R x w t = mixedPath x (uses R w) t := by
    ext i
    cases i with
    | inr j => rfl
    | inl i =>
      refine (reflected_no_spill_iff (useHistory_bdd R w t (.inl i)) (x i) _).mpr ?_
      rintro _ ⟨s,hs,rfl⟩
      exact (reflected_no_spill_iff (useHistory_bdd R w T (.inl i)) (x i)
        (uses R w T (.inl i))).mp (congrFun he i) _ ⟨s,⟨hs.1,hs.2.trans ht.2⟩,rfl⟩
  rw [← hh]
  exact hw t ht

variable [Fintype I]

theorem spill_start_continuous (a : (I → ℝ) →ₗ[ℝ] ℝ) (hT : 0 ≤ T) (w : C(ℝ≥0,E)) :
    Continuous (fun x => spill R a T x w) :=
  a.continuous_of_finiteDimensional.comp
    ((continuous_pi fun i => (continuous_apply (Sum.inl i : I ⊕ F)).comp
      (physical_start_continuous R w hT)).sub (continuous_id.add continuous_const))

variable [Fintype F]

theorem spill_path_continuous (a : (I → ℝ) →ₗ[ℝ] ℝ) (hT : 0 ≤ T) (x : I → ℝ) :
    Continuous (spill R a T x) := by
  have hh : Continuous (fun w => displacement R w T) := by
    unfold displacement uses
    fun_prop
  exact a.continuous_of_finiteDimensional.comp
    ((continuous_pi fun i => (continuous_apply (Sum.inl i : I ⊕ F)).comp
      (physical_path_continuous R x hT)).sub (continuous_const.add hh))


variable {ι : Type*} [Fintype ι] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E] (Z : E →L[ℝ] ℝ) (L : (ι → ℝ) →L[ℝ] E)

noncomputable def penalized (G : Set (I ⊕ F → ℝ)) (a : (I → ℝ) →ₗ[ℝ] ℝ)
    (n : ℕ) (T : ℝ) (x : I → ℝ) :=
  penalizedWeight (ready R G T x) (spill R a T x) (fun w => Real.exp (mark Z T w)) n

omit [Fintype I] [Fintype F] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E] in
theorem penalized_nonneg (G : Set (I ⊕ F → ℝ)) (ha : StrictWeight a)
    (n : ℕ) (T : ℝ) (x : I → ℝ) (w : C(ℝ≥0,E)) :
    0 ≤ penalized R Z G a n T x w :=
  (penalizedWeight_bounds _ _ _ _ _ (spill_bounds R ha T x w).1 (Real.exp_pos _).le).1

theorem penalized_integrable (hc : IsClosed G) (ha : StrictWeight a)
    (n : ℕ) (hT : 0 ≤ T) (x : I → ℝ) :
    Integrable (penalized R Z G a n T x) (law L) := by
  have hm : Measurable (penalized R Z G a n T x) :=
    ((mark_measurable Z T).exp.mul
      ((measurable_const.mul (spill_path_continuous R a hT x).measurable).neg.exp)).indicator
      (ready_closed R hc T x).measurableSet
  refine (exp_mark_integrable Z L T).mono' hm.aestronglyMeasurable ?_
  apply Eventually.of_forall
  intro w
  rw [Real.norm_eq_abs, abs_of_nonneg (penalized_nonneg R Z G ha n T x w)]
  exact (penalizedWeight_bounds _ _ _ _ _ (spill_bounds R ha T x w).1 (Real.exp_pos _).le).2

theorem penalized_eventually (hd : Downward G) (hn : ∀ g ∈ G, 0 ≤ g)
    (hk : IsCompact G) (ha : StrictWeight a) (hT : 0 ≤ T)
    {M : ℝ} (hm : sectionSup R Z L G T < M) :
    ∀ᶠ n : ℕ in atTop, ∀ x ∈ startDomain G, (∫ w, penalized R Z G a n T x w ∂law L) < M := by
  letI : CompactSpace (startDomain G) :=
    isCompact_iff_compactSpace.mp (startDomain_compact hk hd hn)
  have he := uniform_penalty_bound (law L) (fun x : startDomain G => ready R G T x.val)
    (fun x => spill R a T x.val) (fun w => Real.exp (mark Z T w))
    (fun w => (ready_start_closed R hk.isClosed T w).preimage continuous_subtype_val)
    (fun x => (ready_closed R hk.isClosed T x.val).measurableSet)
    (fun w => (spill_start_continuous R a hT w).comp continuous_subtype_val)
    (fun x => (spill_path_continuous R a hT x.val).measurable)
    (fun x w => (spill_bounds R ha T x.val w).1) (fun _ => (Real.exp_pos _).le)
    (mark_measurable Z T).exp (exp_mark_integrable Z L T) (M := M) (by
      intro x
      rw [ready_no_spill R hn ha hT]
      exact (sectionMass_le_sup R Z L G hT x.val).trans_lt hm)
  filter_upwards [he] with n hh
  exact fun x hx => hh ⟨x,hx⟩

omit [Fintype I] [Fintype F] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E] in
theorem penalized_splice (hd : Downward G) (ha : StrictWeight a) (n : ℕ)
    (hS : 0 ≤ S) (hT : 0 ≤ T) (x : I → ℝ) (w v : C(ℝ≥0,E)) :
    penalized R Z G a n (S+T) x (splice S.toNNReal (w,v)) ≤
      penalized R Z G a n S x w * penalized R Z G a n T (endpoint R x w S) v := by
  by_cases h : splice S.toNNReal (w,v) ∈ ready R G (S+T) x
  · obtain ⟨hw,hv⟩ := ready_splice R hd hS hT x w v h
    simp only [penalized, penalizedWeight, indicator_of_mem h, indicator_of_mem hw,
      indicator_of_mem hv, mark, splice_last w v hS hT, map_add, spill_splice R a x w v hS hT,
      mul_add, neg_add, Real.exp_add]
    exact le_of_eq (by ring)
  · rw [penalized, penalizedWeight, indicator_of_notMem h]
    exact mul_nonneg (penalized_nonneg R Z G ha n S x w) (penalized_nonneg R Z G ha n T _ v)



variable [CompleteSpace E]

theorem penalized_join (hd : Downward G) (hc : IsClosed G) (ha : StrictWeight a)
    (n : ℕ) (hS : 0 ≤ S) (hT : 0 ≤ T) (x : I → ℝ)
    {M : ℝ} (hm : ∀ y ∈ startDomain G, (∫ v, penalized R Z G a n T y v ∂law L) ≤ M) :
    (∫ w, penalized R Z G a n (S+T) x w ∂law L) ≤
      (∫ w, penalized R Z G a n S x w ∂law L) * M := by
  rw [splice_integral L S (penalized_integrable R Z L hc ha n (add_nonneg hS hT) x),
    ← integral_mul_const]
  refine integral_mono_of_nonneg (Eventually.of_forall fun w =>
    integral_nonneg fun v => penalized_nonneg R Z G ha n (S+T) x _)
      ((penalized_integrable R Z L hc ha n hS x).mul_const _) ?_
  apply Eventually.of_forall
  intro w
  have hw :
      penalized R Z G a n S x w *
        (∫ v, penalized R Z G a n T (endpoint R x w S) v ∂law L) ≤
          penalized R Z G a n S x w * M := by
    by_cases h : w ∈ ready R G S x
    · exact mul_le_mul_of_nonneg_left (hm _ (endpoint_mem R hd hS h))
        (penalized_nonneg R Z G ha n S x w)
    · simp [penalized, penalizedWeight, h]
  refine le_trans ?_ hw
  rw [← integral_const_mul]
  exact integral_mono_of_nonneg (Eventually.of_forall fun v => penalized_nonneg R Z G ha n _ _ _)
    ((penalized_integrable R Z L hc ha n hT _).const_mul _)
    (Eventually.of_forall (penalized_splice R Z hd ha n hS hT x w))

theorem penalized_iterate (hd : Downward G) (hc : IsClosed G) (ha : StrictWeight a)
    (n : ℕ) (hT : 0 ≤ T) (x : I → ℝ)
    {M : ℝ} (hm₀ : 0 ≤ M) (hm : ∀ y ∈ startDomain G,
      (∫ v, penalized R Z G a n T y v ∂law L) ≤ M) (k : ℕ) :
    (∫ w, penalized R Z G a n (k*T) x w ∂law L) ≤ M^k := by
  induction k with
  | zero =>
    have h₁ : (∫ _ : C(ℝ≥0,E), (1:ℝ) ∂law L) = 1 := by simp
    rw [pow_zero, Nat.cast_zero, zero_mul, ← h₁]
    refine integral_mono (penalized_integrable R Z L hc ha n le_rfl x) (integrable_const _)
      (fun w => ?_)
    have hh := (penalizedWeight_bounds (ready R G 0 x) (spill R a 0 x)
      (fun p => Real.exp (mark Z 0 p)) n w (spill_bounds R ha 0 x w).1 (Real.exp_pos _).le).2
    simpa [mark, penalized] using hh
  | succ k ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact (penalized_join R Z L hd hc ha n (mul_nonneg (Nat.cast_nonneg _) hT)
      hT x hm).trans (mul_le_mul_of_nonneg_right ih hm₀)


end RenewableSelfRevision.Coefficient


