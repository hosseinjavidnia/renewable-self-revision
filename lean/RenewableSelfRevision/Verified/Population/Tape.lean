import RenewableSelfRevision.Verified.Parent.ParentRace
import Mathlib.Probability.Independence.Integration
import Mathlib.Data.Set.Finite.List

/-! A complete potential history. Each proposed vertex has two *potential*
successors, a continuation (false) and a fresh branch (true). The actual
vertices will be selected by the transition rule. No path law is an input. -/
noncomputable section
namespace Population
open ProbabilityTheory MeasureTheory Filter Set Topology Real
open scoped ENNReal

abbrev Node := List Bool
abbrev Draw := ℝ × ℝ
abbrev Tree := Node → Draw

def coin : Measure ℝ := volume.restrict (Ioc 0 1)
instance coinProb : IsProbabilityMeasure coin := by
  constructor
  simp [coin]

def draw : Measure Draw := (expMeasure 1).prod coin
instance unitProb : IsProbabilityMeasure (expMeasure 1) :=
  isProbabilityMeasure_expMeasure one_pos
instance drawProb : IsProbabilityMeasure draw := by unfold draw; infer_instance

def law : Measure Tree := Measure.infinitePi (fun _ : Node => draw)
instance lawProb : IsProbabilityMeasure law := by unfold law; infer_instance

def root (w : Tree) := w []
def sub (b : Bool) (w : Tree) : Tree := fun i => w (b::i)

@[fun_prop] theorem root_meas : Measurable root := measurable_pi_apply _
@[fun_prop] theorem sub_meas (b : Bool) : Measurable (sub b) :=
  measurable_pi_lambda _ fun _ => measurable_pi_apply _

theorem iid : iIndepFun (fun (i : Node) (w : Tree) => w i) law :=
  iIndepFun_infinitePi (μ:=fun _ : Node => draw) (X:=fun _ => id) (fun _ => measurable_id)

theorem at_node (i : Node) : MeasurePreserving (fun w : Tree => w i) law draw :=
  measurePreserving_eval_infinitePi (fun _ : Node => draw) i

theorem child (b : Bool) : MeasurePreserving (sub b) law law := by
  refine ⟨sub_meas b, ?_⟩
  have h := (iIndepFun_iff_map_fun_eq_infinitePi_map
    (X:=fun (i : Node) (w : Tree) => w (b::i)) (fun _ => measurable_pi_apply _)).mp
    (iid.precomp (g:=List.cons b) (by intro i j h; simpa using h))
  simp_rw [(at_node _).map_eq] at h
  exact h

def seen (I : Set Node) : MeasurableSpace Tree :=
  ⨆ i ∈ I, MeasurableSpace.comap (fun w : Tree => w i) inferInstance

theorem read {I : Set Node} {i : Node} (hi : i ∈ I) :
    Measurable[seen I] (fun w : Tree => w i) :=
  Measurable.of_comap_le (le_iSup₂_of_le i hi le_rfl)

theorem fresh {I J : Set Node} (h : Disjoint I J)
    {A B : Type} [MeasurableSpace A] [MeasurableSpace B] {f : Tree → A} {g : Tree → B}
    (hf : Measurable[seen I] f) (hg : Measurable[seen J] g) : IndepFun f g law := by
  have hh : Indep (seen I) (seen J) law :=
    indep_iSup_of_disjoint (fun i => (measurable_pi_apply i).comap_le) iid h
  exact indep_of_indep_of_le_right (indep_of_indep_of_le_left hh hf.comap_le) hg.comap_le

theorem branches : IndepFun (sub false) (sub true) law := by
  apply fresh (I:=range (List.cons false)) (J:=range (List.cons true))
  · rw [disjoint_left]
    rintro _ ⟨a,rfl⟩ ⟨b,h⟩
    cases h
  · exact @measurable_pi_lambda _ _ _ (seen (range (List.cons false))) _ _ fun i => read ⟨i,rfl⟩
  · exact @measurable_pi_lambda _ _ _ (seen (range (List.cons true))) _ _ fun i => read ⟨i,rfl⟩

def kids (w : Tree) := (sub false w, sub true w)

theorem parent : IndepFun root kids law := by
  refine fresh (I:={[]}) (J:={[]}ᶜ) disjoint_compl_right (read (mem_singleton [])) ?_
  have hh (b : Bool) : Measurable[seen {[]}ᶜ] (sub b) :=
    @measurable_pi_lambda _ _ _ (seen {[]}ᶜ) _ _ fun i => read (by simp : b :: i ∈ ({[]}ᶜ : Set Node))
  exact (hh false).prodMk (hh true)

theorem split : MeasurePreserving (fun w => (root w, kids w)) law (draw.prod (law.prod law)) := by
  have hk : Measurable kids := (sub_meas false).prodMk (sub_meas true)
  have he := (indepFun_iff_map_prod_eq_prod_map_map (sub_meas false).aemeasurable
    (sub_meas true).aemeasurable).mp branches
  rw [(child false).map_eq,(child true).map_eq] at he
  have hh := (indepFun_iff_map_prod_eq_prod_map_map root_meas.aemeasurable hk.aemeasurable).mp parent
  have hr : law.map root = draw := (at_node []).map_eq
  change law.map kids = _ at he
  rw [hr,he] at hh
  exact ⟨root_meas.prodMk hk,hh⟩

theorem coin_real {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a ≤ b) :
    coin.real (Ioc a b) = b-a := by
  rw [measureReal_def,coin,Measure.restrict_apply measurableSet_Ioc,
    inter_eq_self_of_subset_left (Ioc_subset_Ioc ha hb),Real.volume_Ioc,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]

theorem coin_le {a : ℝ} (ha : a ∈ Icc (0:ℝ) 1) :
    coin.real (Iic a) = a := by
  have h : Iic a ∩ Ioc 0 1 = Ioc 0 a := by
    ext x; exact ⟨fun h => ⟨h.2.1,h.1⟩,fun h => ⟨h.2,h.1,h.2.trans ha.2⟩⟩
  rw [measureReal_def,coin,Measure.restrict_apply measurableSet_Iic,h,
    Real.volume_Ioc,sub_zero,ENNReal.toReal_ofReal ha.1]

def clock (x : Draw) := max x.1 0
@[fun_prop] theorem clock_meas : Measurable clock := by unfold clock; fun_prop

theorem holding {r : ℝ} (hr : 0 < r) :
    MeasurePreserving (fun x => clock x / r) draw (expMeasure r) := by
  haveI := isProbabilityMeasure_expMeasure hr
  have h : Measurable (fun x => clock x / r) := by fun_prop
  refine ⟨h,Measure.ext_of_Iic _ _ ?_⟩
  intro t
  rw [Measure.map_apply h measurableSet_Iic]
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  change draw.real _ = (expMeasure r).real _
  rw [←cdf_eq_real,cdf_expMeasure_eq hr]
  split_ifs with ht
  · have hh : (fun x => clock x / r) ⁻¹' Iic t = Prod.fst ⁻¹' Iic (r*t) := by
      ext x
      simp only [mem_preimage,mem_Iic,clock,div_le_iff₀ hr,max_le_iff]
      rw [mul_comm t,and_iff_left (mul_nonneg hr.le ht)]
    have hp : MeasurePreserving Prod.fst draw (expMeasure 1) := measurePreserving_fst
    rw [hh,hp.measureReal_preimage measurableSet_Iic.nullMeasurableSet,
        ←cdf_eq_real,cdf_expMeasure_eq one_pos,if_pos (mul_nonneg hr.le ht),one_mul]
  · have hh : (fun x => clock x / r) ⁻¹' Iic t = ∅ := by
      ext x
      exact iff_of_false (fun h => ht (le_trans (div_nonneg (le_max_right _ _) hr.le) h)) (by simp)
    rw [hh,measureReal_empty]

theorem clock_ae : ∀ᵐ w ∂law, ∀ i, 0 < clock (w i) := by
  rw [ae_all_iff]
  intro i
  have hp : MeasurePreserving (fun w : Tree => (w i).1) law (expMeasure 1) :=
    (show MeasurePreserving Prod.fst draw (expMeasure 1) from measurePreserving_fst).comp (at_node i)
  have ht : ∀ᵐ x ∂expMeasure 1, 0 < x := by
    rw [ae_iff]
    simp only [not_lt]
    apply (measureReal_eq_zero_iff).mp
    change (expMeasure 1).real (Iic 0) = 0
    rw [←cdf_eq_real,cdf_expMeasure_eq one_pos]
    simp
  filter_upwards [hp.quasiMeasurePreserving.ae ht] with w hw
  exact hw.trans_le (le_max_left _ _)

end Population
