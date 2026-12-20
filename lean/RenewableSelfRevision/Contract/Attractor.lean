import RenewableSelfRevision.Contract.Past

/-! Compact graph-directed attractors from all infinite pasts. -/
noncomputable section
namespace RenewableSelfRevision.Contract
open Set Filter Topology Markov Markov.Law
open scoped Classical

variable {S A I : Type*} [Fintype A] [Fintype I] {Q : Law S A}

namespace Model
variable (M : Model Q I) {i j : S} {a : A} {x y : I → ℝ} {w : List A} {B : ℝ}
variable {p : ℕ → S × A}

def trunc (j : S) (p : ℕ → S × A) (n : ℕ) :=
  M.run (source j p n) 0 (suffix p n)

def anchor (j : S) (p : ℕ → S × A) := limUnder atTop (M.trunc j p)

def attractor (j : S) := M.anchor j '' past Q j

def passes := ∀ i a, 0 < Q.p i a → M.attractor i ⊆ M.guard i a

theorem trunc_nn (h : p ∈ past Q j) (n : ℕ) : 0 ≤ M.trunc j p n :=
  M.run_nn (suffix_legal h n).1 le_rfl

theorem scales (R : ℝ) : Tendsto (fun n : ℕ => M.k^n * R) atTop (𝓝 0) := by
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one M.nn M.strict).mul_const R

theorem attractor_nonempty (j : S) : (M.attractor j).Nonempty :=
  (past_nonempty Q j).image _

variable [Fintype S]

theorem trunc_bound (h : p ∈ past Q j) (n : ℕ) :
    ‖M.trunc j p n‖ ≤ M.radius :=
  M.run_stable le_rfl (suffix_legal h n).1 le_rfl (by rw [norm_zero];exact M.radius_pos.le)

theorem trunc_close (h : p ∈ past Q j) {n m : ℕ} (hm : n ≤ m) :
    dist (M.trunc j p n) (M.trunc j p m) ≤ M.k^n * M.radius := by
  obtain ⟨u,hu,he,hj⟩ := suffix_extend h hm
  rw [trunc,trunc,hu,run_append,hj]
  have hh := M.run_dist (suffix_legal h n).1 le_rfl (M.run_nn he (x:=0) le_rfl)
  rw [suffix_length,dist_zero_left] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left (M.run_stable le_rfl he le_rfl
    (by rw [norm_zero];exact M.radius_pos.le)) (pow_nonneg M.nn _))

theorem trunc_limit (h : p ∈ past Q j) :
    Tendsto (M.trunc j p) atTop (𝓝 (M.anchor j p)) := by
  obtain ⟨x,hx⟩ := cauchySeq_tendsto_of_complete
    (cauchySeq_of_le_tendsto_0' _ (fun _ _ hle => M.trunc_close h hle) (M.scales M.radius))
  rw [anchor,hx.limUnder_eq]
  exact hx

theorem past_limit (h : p ∈ past Q j) (hx : 0 ≤ x) :
    Tendsto (fun n => M.run (source j p n) x (suffix p n)) atTop (𝓝 (M.anchor j p)) := by
  refine (M.trunc_limit h).congr_dist (squeeze_zero (fun _ => dist_nonneg) (fun n => ?_)
    (M.scales ‖x‖))
  have hh := M.run_dist (suffix_legal h n).1 le_rfl hx
  rwa [suffix_length,dist_zero_left] at hh

theorem anchor_nn (h : p ∈ past Q j) : 0 ≤ M.anchor j p :=
  isClosed_Ici.mem_of_tendsto (M.trunc_limit h) (Eventually.of_forall (M.trunc_nn h))

theorem anchor_bound (h : p ∈ past Q j) : ‖M.anchor j p‖ ≤ M.radius :=
  le_of_tendsto (M.trunc_limit h).norm (Eventually.of_forall (M.trunc_bound h))

theorem approx (h : p ∈ past Q j) (n : ℕ) :
    dist (M.anchor j p) (M.trunc j p n) ≤ M.k^n*M.radius := by
  refine le_of_tendsto ((M.trunc_limit h).dist tendsto_const_nhds) ?_
  filter_upwards [eventually_ge_atTop n] with m hm
  rw [dist_comm]
  exact M.trunc_close h hm

theorem attractor_compact (j : S) : IsCompact (M.attractor j) := by
  letI : TopologicalSpace S := ⊥
  letI : DiscreteTopology S := ⟨rfl⟩
  letI : TopologicalSpace A := ⊥
  letI : DiscreteTopology A := ⟨rfl⟩
  letI : TopologicalSpace (List A) := ⊥
  letI : DiscreteTopology (List A) := ⟨rfl⟩
  have hh : TendstoUniformlyOn (fun n p => M.trunc j p n) (M.anchor j) atTop (past Q j) := by
    refine Metric.tendstoUniformlyOn_iff.mpr (fun ε hε => ?_)
    filter_upwards [(M.scales M.radius).eventually_lt_const hε] with n hn p hp
    exact (M.approx hp n).trans_lt hn
  refine (past_compact Q j).image_of_continuousOn (hh.continuousOn ?_)
  refine Eventually.of_forall fun n => Continuous.continuousOn ?_
  have hu : Continuous (fun r : S × List A => M.run r.1 0 r.2) := continuous_of_discreteTopology
  exact hu.comp ((source_cont j n).prodMk (suffix_cont n))


theorem anchor_shift (h : p ∈ past Q j) :
    M.anchor j p = M.update (p 0).1 (p 0).2 (M.anchor (p 0).1 (tail p)) := by
  let e := p 0
  have ht := tail_legal h
  have hu := M.trunc_limit ht
  have hv := (M.trunc_limit h).comp (tendsto_add_atTop_nat 1)
  apply tendsto_nhds_unique hv
  rw [tendsto_iff_dist_tendsto_zero]
  have hw := tendsto_iff_dist_tendsto_zero.mp hu
  have hk : Tendsto (fun n => M.k*dist (M.trunc e.1 (tail p) n) (M.anchor e.1 (tail p)))
      atTop (𝓝 0) := by simpa [e] using hw.const_mul M.k
  refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) hk
  rw [Function.comp_apply,trunc,suffix_tail,source_tail,run_append,(suffix_legal ht n).2]
  exact M.contract _ _ (h 0).1 _ _ (M.trunc_nn ht n) (M.anchor_nn ht)

theorem attractor_next (ha : 0 < Q.p i a) (hx : x ∈ M.attractor i) :
    M.update i a x ∈ M.attractor (Q.dest i a) := by
  obtain ⟨p,hp,rfl⟩ := hx
  have h := push_legal hp ha
  exact ⟨push i a p,h,M.anchor_shift h⟩

theorem attractor_eq (j : S) (x : I → ℝ) :
    x ∈ M.attractor j ↔ ∃ i a, 0 < Q.p i a ∧ Q.dest i a = j ∧
      ∃ y ∈ M.attractor i, M.update i a y = x := by
  constructor
  · rintro ⟨p,hp,rfl⟩
    exact ⟨_,_,(hp 0).1,(hp 0).2,_,⟨tail p,tail_legal hp,rfl⟩,(M.anchor_shift hp).symm⟩
  · rintro ⟨i,a,ha,rfl,y,hy,rfl⟩
    exact M.attractor_next ha hy

theorem attractor_bounds (hx : x ∈ M.attractor i) : 0 ≤ x ∧ ‖x‖ ≤ M.radius := by
  obtain ⟨p,hp,rfl⟩ := hx
  exact ⟨M.anchor_nn hp,M.anchor_bound hp⟩

theorem permits (h : M.passes) (hB : M.radius ≤ B) (hw : Q.admissible i w)
    (hx : x ∈ M.attractor i) (hy : x ≤ y) : M.accepted B i y w := by
  induction w generalizing i x y with
  | nil => exact trivial
  | cons a w ih =>
    have hh := (M.attractor_bounds hx).1
    have hu := M.attractor_next hw.1 hx
    refine ⟨hw.1,M.upper i a hw.1 x y hh hy (h i a hw.1 hx),ih hw.2 hu ?_⟩
    exact le_inf (M.mono i a hw.1 x y hh hy) (fun l =>
      (le_abs_self _).trans ((norm_le_pi_norm _ l).trans ((M.attractor_bounds hu).2.trans hB)))

theorem all_words (h : M.passes) (hB : M.radius ≤ B) (hw : Q.admissible i w) :
    M.accepted B i (full B) w := by
  obtain ⟨x,hx⟩ := M.attractor_nonempty i
  exact M.permits h hB hw hx (fun l =>
    (le_abs_self _).trans ((norm_le_pi_norm _ l).trans ((M.attractor_bounds hx).2.trans hB)))


structure Fixed (D : S → Set (I → ℝ)) : Prop where
  nn : ∀ i, ∀ x ∈ D i, 0 ≤ x
  ne : ∀ i, (D i).Nonempty
  compact : ∀ i, IsCompact (D i)
  equation : ∀ j x, x ∈ D j ↔ ∃ i a, 0 < Q.p i a ∧ Q.dest i a = j ∧
    ∃ y ∈ D i, M.update i a y = x

theorem fixed : M.Fixed M.attractor :=
  ⟨fun _ _ h => (M.attractor_bounds h).1,M.attractor_nonempty,
    M.attractor_compact,M.attractor_eq⟩

theorem fixed_subset {D E : S → Set (I → ℝ)} (hD : M.Fixed D) (hE : M.Fixed E)
    (j : S) : D j ⊆ E j := by
  obtain ⟨C,hC⟩ := (isCompact_iUnion hD.compact).exists_bound_of_continuousOn
    (continuousOn_id' _)
  obtain ⟨R,hR⟩ := (isCompact_iUnion hE.compact).exists_bound_of_continuousOn
    (continuousOn_id' _)
  have he (n : ℕ) (i : S) (x : I → ℝ) (hx : x ∈ D i) :
      ∃ y ∈ E i, dist x y ≤ M.k^n*(C+R) := by
    induction n generalizing i x with
    | zero =>
      obtain ⟨y,hy⟩ := hE.ne i
      rw [pow_zero,one_mul]
      exact ⟨y,hy,(dist_le_norm_add_norm _ _).trans
        (add_le_add (hC _ (mem_iUnion.mpr ⟨i,hx⟩)) (hR _ (mem_iUnion.mpr ⟨i,hy⟩)))⟩
    | succ n ih =>
      obtain ⟨k,a,ha,rfl,u,hu,rfl⟩ := (hD.equation i x).mp hx
      obtain ⟨y,hy,hd⟩ := ih k u hu
      refine ⟨_,(hE.equation _ _).mpr ⟨k,a,ha,rfl,y,hy,rfl⟩,?_⟩
      rw [pow_succ',mul_assoc]
      exact (M.contract _ _ ha _ _ (hD.nn k _ hu) (hE.nn k _ hy)).trans
        (mul_le_mul_of_nonneg_left hd M.nn)
  intro x hx
  rw [← (hE.compact j).isClosed.closure_eq,Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨n,hn⟩ := ((M.scales (C+R)).eventually_lt_const hε).exists
  obtain ⟨y,hy,hd⟩ := he n j x hx
  exact ⟨y,hy,hd.trans_lt hn⟩

theorem fixed_unique {D : S → Set (I → ℝ)} (hD : M.Fixed D) : D = M.attractor := by
  funext j
  exact Subset.antisymm (M.fixed_subset hD M.fixed j) (M.fixed_subset M.fixed hD j)

end Model
end RenewableSelfRevision.Contract
