import RenewableSelfRevision.EntranceAudit.Harris
noncomputable section
namespace RenewableSelfRevision.EntranceAudit
open HistoricalDynamics MeasureTheory Set Filter Topology
open scoped ENNReal Classical
namespace Process
variable {Y Ω : Type*} [MetricSpace Y] [MeasurableSpace Y] [MeasurableSpace Ω]
    (P : Process Y Ω) 
variable [PolishSpace Y] [BorelSpace Y] {B D U : Set Y}

variable {d : ℝ} {x : Y} {A : Set Ω}

def recorded (U : Set Y) (A : Set Ω) (n k : ℕ) :=
  {w | ∃ s ∈ Ioc (n:ℝ) (k:ℝ), P.Z w s ∈ U ∧ P.next w s ∈ A}

theorem seen_record {μ : Measure Ω} [IsFiniteMeasure μ] (hu : MeasurableSet U)
    (hd : 0 ≤ d) (ha : P.Readable d A) (n k : ℕ) :
    NullMeasurableSet (P.recorded U A n k) μ := by
  letI := TopologicalSpace.metrizableSpaceMetric (History Y)
  obtain ⟨M,hm,he⟩ := ha
  let H := save ((k:ℝ)+d) P.Z (fun _ => 0)
  let G : Set (History Y × ℝ) :=
    {z | z.2 ∈ Ioc (n:ℝ) (k:ℝ) ∧ read (z.1.1,z.2) ∈ U ∧
       (fun t : Icc 0 d => read (z.1.1,z.2+t.val)) ∈ M}
  have hh : Measurable H := saved (by positivity) (fun _ ht => P.state _ ht.1) measurable_const
  have hg : MeasurableSet G :=
    (measurableSet_Ioc.preimage measurable_snd).inter
      ((hu.preimage (decoded.comp (measurable_fst.fst.prodMk measurable_snd))).inter
        (hm.preimage (measurable_pi_lambda _ (fun t => decoded.comp
          (measurable_fst.fst.prodMk (measurable_snd.add measurable_const))))))
  have eq (w : Ω) (s : ℝ) (hs : s ∈ Ioc (n:ℝ) (k:ℝ)) :
      (H w,s) ∈ G ↔ P.Z w s ∈ U ∧ P.next w s ∈ A := by
    have hl := (Nat.cast_nonneg n).trans hs.1.le
    have hr : read ((H w).1,s) = P.Z w s :=
      right ⟨hl,hs.2.trans (le_add_of_nonneg_right hd)⟩ (P.cad w s hl)
    have hv : (fun t : Icc 0 d => read ((H w).1,s+t.val)) =
        fun t : Icc 0 d => P.Z (P.next w s) t.val := by
      ext t
      rw [P.shift _ _ _ hl t.property.1]
      exact right ⟨add_nonneg hl t.property.1,add_le_add hs.2 t.property.2⟩
        (P.cad w _ (add_nonneg hl t.property.1))
    change (s ∈ Ioc (n:ℝ) (k:ℝ) ∧ read ((H w).1,s) ∈ U ∧
      (fun t : Icc 0 d => read ((H w).1,s+t.val)) ∈ M) ↔ _
    rw [hr,hv,he,and_iff_right hs]
  have hb : P.recorded U A n k = H ⁻¹' (Prod.fst '' G) := by
    ext w
    constructor
    · rintro ⟨s,hs,h⟩
      exact ⟨(H w,s),(eq w s hs).mpr h,rfl⟩
    rintro ⟨⟨a,s⟩,hg,he⟩
    change a = H w at he
    subst a
    exact ⟨s,hg.1,(eq w s hg.1).mp hg⟩
  rw [hb]
  exact (projectionMeasurable (μ:=μ.map H) Prod.fst continuous_fst hg).preimage
    ⟨hh,Measure.AbsolutelyContinuous.rfl⟩

theorem seen_forever {μ : Measure Ω} [IsFiniteMeasure μ] (hu : MeasurableSet U)
    (hd : 0 ≤ d) (ha : P.Readable d A) :
    NullMeasurableSet {w | P.recurrent U A w} μ := by
  have he : {w | P.recurrent U A w} = ⋂ n : ℕ, ⋃ k : ℕ, P.recorded U A n k := by
    ext w
    rw [mem_iInter]
    constructor
    · intro h n
      obtain ⟨s,_,hl,h⟩ := h (n:ℝ)
      obtain ⟨k,hk⟩ := exists_nat_ge s
      exact mem_iUnion.mpr ⟨k,s,⟨hl,hk⟩,h⟩
    intro h t
    obtain ⟨n,hn⟩ := exists_nat_ge t
    obtain ⟨k,s,hs,h⟩ := mem_iUnion.mp (h n)
    exact ⟨s,(Nat.cast_nonneg _).trans hs.1.le,hn.trans_lt hs.1,h⟩
  rw [he]
  exact NullMeasurableSet.iInter fun _ => NullMeasurableSet.iUnion fun _ =>
    P.seen_record hu hd ha _ _
end Process
end RenewableSelfRevision.EntranceAudit
