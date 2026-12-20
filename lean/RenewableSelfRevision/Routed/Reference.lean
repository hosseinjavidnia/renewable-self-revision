import RenewableSelfRevision.Routed.Law
import RenewableSelfRevision.Service.Upper
import RenewableSelfRevision.Transport.Service

/-! Full reserve survival without a current and without an added readiness
test. The critical, surplus and flat partition uses the unpriced lift. -/
noncomputable section
namespace RenewableSelfRevision.Routed
open Markov Markov.Law Coefficient Joint Transport Filter Topology Reserve
open scoped Classical
variable {S A V : Type*} [Fintype S] [Fintype A] [Fintype V] {Q : Law S A}
    (R : Routes Q V) (o : S)

def vector (z : R.Lift o) (a : A) : Vec (CriticalLine R o) :=
  WithLp.toLp 2 (fun j => net (critical R o j) z a)

def projection (j : CriticalLine R o) : Vec (CriticalLine R o) →L[ℝ] ℝ :=
  EuclideanSpace.proj j

theorem vector_center :
    (R.lifted o).center (R.start o) ((R.lifted o).row (vector R o)) = 0 := by
  ext j
  change projection R o j ((R.lifted o).center _ _) = (0:ℝ)
  rw [read_center]
  exact critical_center R o j

def paid (B : ℝ) (z : R.Lift o) :=
  Perron.paid (R.lifted o) (R.lists o) B z 0

theorem paid_lower (hcut : R.Cut) (hmean : ∀ l, load R o l ≤ 0) :
    ∀ᶠ B in atTop, Lower.sufficient (R.lifted o) (vector R o) (surplus R o)
      (0 : Vec (CriticalLine R o) →L[ℝ] ℝ) (critical R o) (Service.box _)
      (fun B _ => paid R o B) B B := by
  filter_upwards [funding R o hcut hmean,R.sufficient_eventually,eventually_ge_atTop (0:ℝ)]
    with B hf hs hb
  intro _ _ z w ha _ hx hy _
  exact (reduce R o hcut hs hb z w ha).mp (hf z w ha hx hy)

theorem paid_upper :
    Upper.BlockInclusion (R.lifted o) (R.start o) (vector R o)
      (ContinuousLinearMap.pi (projection R o)) (Service.box _)
      (fun B _ => paid R o B) := by
  let G := Service.box (CriticalLine R o)
  have hg := Service.box_geometry (κ := CriticalLine R o)
  have htest : ∀ᶠ B in atTop, ∀ ε : ℝ, 0 < ε → ∀ i w, (R.lifted o).admissible i w →
      paid R o B i w → ∃ x, 0 ≤ x ∧ (R.lifted o).endpoints (critical R o)
        (inRegion G ((1+(fun _ : ℝ => 0) B)*B)) x i w := by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with B hb
    intro _ _ z w _ hw
    refine ⟨0,le_rfl,?_⟩
    intro a b e
    let x := (R.lifted o).balances (critical R o) 0 z a
    have hn : 0 ≤ x := (R.lifted o).balances_nn _ le_rfl _ _
    have hu (j : CriticalLine R o) : x j ≤ B := by
      have hh := hw j.val
      rw [Pi.zero_apply,funded_iff (le_refl (0:ℝ))] at hh
      exact hh ((R.lifted o).book (R.lists o j.val) z a)
        ((R.lifted o).book (R.lists o j.val) ((R.lifted o).last z a) b) (by rw [e,book_append])
    refine ⟨fun j => x j / B,⟨fun j => div_nonneg (hn j) hb.le,
      fun j => (div_le_one hb).mpr (hu j)⟩,fun j => ?_⟩
    rw [add_zero,one_mul,mul_div_cancel₀ _ hb.ne']
  obtain ⟨η,hl,hh⟩ := (R.lifted o).outer_inclusion (R.start o) (vector R o) (critical R o)
    (projection R o) hg.cap hg.down hg.nn (fun _ _ _ => rfl)
    (δ := fun _ => 0) tendsto_const_nhds (Eventually.of_forall fun _ => le_rfl)
    (F := fun B _ => paid R o B) htest
  exact fun T _ => ⟨η,hl,hh T⟩

end RenewableSelfRevision.Routed
