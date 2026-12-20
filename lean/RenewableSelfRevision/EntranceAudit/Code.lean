import RenewableSelfRevision.ReturnTime.Pass
import Mathlib.MeasureTheory.Function.Floor

noncomputable section
namespace RenewableSelfRevision.EntranceAudit
open MeasureTheory Set Filter Topology
open scoped ENNReal Classical
variable {Y : Type*} [TopologicalSpace Y] [PolishSpace Y]
    [MeasurableSpace Y] [BorelSpace Y]

abbrev Record (Y : Type*) := ℕ × ℕ → Y

def encode (Z : ℝ → Y) (T : ℝ) : Record Y :=
  fun i => Z (min T ((i.2:ℝ)/(i.1+1)))

def grid (n : ℕ) (t : ℝ) := ⌈t*(n+1)⌉₊

def select (n : ℕ) (a : Record Y × ℝ) := a.1 (n,grid n a.2)

omit [TopologicalSpace Y] [PolishSpace Y] [BorelSpace Y] in
theorem seen (n : ℕ) : Measurable (select (Y:=Y) n) := by
  let f : Record Y × ℕ → Y := fun a => a.1 (n,a.2)
  have hf : Measurable f := measurable_from_prod_countable_left (fun k => measurable_pi_apply (n,k))
  exact hf.comp (measurable_fst.prodMk
    (Nat.measurable_ceil.comp (measurable_snd.mul measurable_const)))

def good (a : Record Y × ℝ) := ∃ y : Y, Tendsto (fun n => select n a) atTop (𝓝 y)

def read (a : Record Y × ℝ) :=
  if h : good a then h.choose else select 0 a

theorem decoded : Measurable (read (Y:=Y)) := by
  have hh : MeasurableSet {a : Record Y × ℝ | good a} :=
    measurableSet_exists_tendsto (l:=atTop) seen
  apply measurable_of_tendsto_metrizable
    (f:=fun n a => if good a then select n a else select 0 a)
    (fun n => Measurable.ite hh (seen _) (seen _))
  apply tendsto_pi_nhds.mpr
  intro a
  by_cases ha : good a
  · simp only [read,dif_pos ha,if_pos ha]
    exact ha.choose_spec
  simp only [read,dif_neg ha,if_neg ha]
  exact tendsto_const_nhds

theorem future {t T : ℝ} (ht : t ∈ Icc 0 T) :
    Tendsto (fun n => min T ((grid n t:ℝ)/(n+1))) atTop (𝓝[≥] t) := by
  have hh (n : ℕ) : t ≤ min T ((grid n t:ℝ)/(n+1)) :=
    le_min ht.2 ((le_div_iff₀ (by positivity)).mpr (Nat.le_ceil _))
  have hl (n : ℕ) : min T ((grid n t:ℝ)/(n+1)) ≤ t + 1/((n:ℝ)+1) := by
    refine (min_le_right _ _).trans ?_
    have hn : 0 < (n:ℝ)+1 := by positivity
    rw [div_le_iff₀ hn,add_mul,div_mul_cancel₀ _ hn.ne']
    exact (Nat.ceil_lt_add_one (mul_nonneg ht.1 hn.le)).le
  have hu : Tendsto (fun n : ℕ => t+1/((n:ℝ)+1)) atTop (𝓝 t) :=
    by simpa using (tendsto_const_nhds (x:=t)).add tendsto_one_div_add_atTop_nhds_zero_nat
  exact tendsto_nhdsWithin_iff.mpr ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds hu hh hl,Eventually.of_forall hh⟩

omit [MeasurableSpace Y] [BorelSpace Y] in
theorem right {Z : ℝ → Y} {t T : ℝ} (ht : t ∈ Icc 0 T)
    (hz : ContinuousWithinAt Z (Ici t) t) :
    read (encode Z T,t) = Z t := by
  have hh : Tendsto (fun n => select n (encode Z T,t)) atTop (𝓝 (Z t)) :=
    hz.tendsto.comp (future ht)
  have he : good (encode Z T,t) := ⟨Z t,hh⟩
  rw [read,dif_pos he]
  exact tendsto_nhds_unique he.choose_spec hh

end RenewableSelfRevision.EntranceAudit
