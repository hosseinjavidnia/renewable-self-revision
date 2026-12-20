import RenewableSelfRevision.Energy.Test
import RenewableSelfRevision.Trace.Data

noncomputable section
namespace RenewableSelfRevision.Energy
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace Classical
variable {ι : Type*} [Fintype ι] {G : Set (ι → ℝ)}
  {v : ι → ℝ} {a : ℝ}

theorem tent (ho : G ⊆ quadrant ι) (ha : 0 < a) (hc : cube ι a ⊆ G) :
    ∃ f : Trial G, surface f = 0 := by
  let c : ι → ℝ := fun _ => a/2
  let u := fun x => max 0 (a/4 - ‖x-c‖)
  have hu : Continuous u := by unfold u; fun_prop
  have hw (x : ι → ℝ) (hx : u x ≠ 0) : ∀ i, a/4 < x i ∧ x i < a := by
    have hh : 0 < u x := lt_of_le_of_ne (le_max_left ..) (Ne.symm hx)
    have h : ‖x-c‖ < a/4 := sub_pos.mp (lt_of_not_ge fun h' => hx (max_eq_left h'))
    intro i
    have hi := (norm_le_pi_norm (x-c) i).trans_lt h
    rw [Real.norm_eq_abs,Pi.sub_apply,abs_lt] at hi
    dsimp [c] at hi
    constructor <;> linarith
  have hs : Function.support u ⊆ cube ι a :=
    fun x hx => ⟨fun i => (show (0:ℝ) < a/4 by positivity).le.trans (hw x hx i).1.le,
      fun i => (hw x hx i).2.le⟩
  have hm : MemLp u 2 volume := hu.memLp_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact (cube_compact ι a) hs)
  let f : Space ι := hm.toLp u
  have hf : ⇑f =ᵐ[volume] u := hm.coeFn_toLp
  have hp : f ≠ 0 := by
    intro he
    rw [he] at hf
    have hz : u = 0 := Measure.eq_of_ae_eq (hf.symm.trans (Lp.coeFn_zero ℝ 2 volume)) hu continuous_const
    have hc' : (0:ℝ) < u c := by simp [u]; positivity
    rw [hz] at hc'
    exact lt_irrefl _ hc'
  have hn : 0 ≤ f := by
    rw [← Lp.coeFn_nonneg]
    filter_upwards [hf] with x hx
    rw [hx]
    exact le_max_left ..
  have hg : supported G f := by
    filter_upwards [hf] with x hx h'
    rw [hx]
    exact not_ne_iff.mp fun he => h' (hc (hs he))
  have hl (x y : ι → ℝ) : |u x-u y| ≤ ‖x-y‖ := by
    have he := abs_norm_sub_norm_le (x-c) (y-c)
    rw [sub_sub_sub_cancel_right,abs_le] at he
    unfold u
    rw [abs_le]
    rcases le_total (a/4-‖x-c‖) 0 with hx|hx <;>
      rcases le_total (a/4-‖y-c‖) 0 with hy|hy <;>
      simp only [max_eq_left,max_eq_right,hx,hy] <;> constructor <;> linarith [norm_nonneg (x-y)]
  choose d hd using fun i => test_grad i hf (r:=a)
    (fun x hx => not_ne_iff.mp fun he => hx (hs he)) hl
  obtain ⟨g,he,_⟩ := normalize hg hn hp hd
  refine ⟨g,funext fun j => no_face j ho g.support
    (show (0:ℝ) < a/4 by positivity) ?_ (g.deriv j)⟩
  rw [he]
  filter_upwards [Lp.coeFn_smul ‖f‖⁻¹ f,hf] with x hx he' hl'
  have hz : u x = 0 := not_ne_iff.mp fun hh => (hw x hh j).1.not_gt hl'
  rw [hx,Pi.smul_apply,he',hz,smul_zero]

def data (hG : IsCompact G) (ho : G ⊆ quadrant ι) (ha : 0 < a) (hc : cube ι a ⊆ G)
    (hv : ∀ i, 0 < v i) : Trace.Data (Trial G) ι where
  energy := cost v
  trace := surface
  nn f := energy_nn hv f.diff
  interior := tent ho ha hc
  mix f g _ _ hx hy he := mix hx hy f g ho hv he
  compact := compact_levels hG ho hv

end RenewableSelfRevision.Energy
