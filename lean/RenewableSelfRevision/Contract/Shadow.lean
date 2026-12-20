import RenewableSelfRevision.Contract.Current
import RenewableSelfRevision.Service.Uniform

noncomputable section
namespace RenewableSelfRevision.Contract.Pool
open Set Filter Topology Markov Markov.Law Reserve
open scoped Classical

variable {S A ι : Type*} [Fintype A] [Fintype S] [Fintype ι] {I : ι → Type*}
  [∀ j, Fintype (I j)] (Q : Law S A) (P : ∀ j, Cells S A (I j))
  {i : S} {w : List A} {B : ℝ}
open Joint Routed
variable (o : S)

def vector (i : S) (a : A) : Vec (Critical Q P o) :=
  WithLp.toLp 2 (fun j => net (bookOf Q P o j) i a)

def coordinate (j : Critical Q P o) : Vec (Critical Q P o) →L[ℝ] ℝ := EuclideanSpace.proj j

theorem vector_center : Q.center o (Q.row (vector Q P o)) = 0 := by
  ext j
  change coordinate Q P o j (Q.center o _) = (0:ℝ)
  rw [read_center]
  exact critical_center Q P o j

def chi := Service.chi (ContinuousLinearMap.pi (coordinate Q P o))
    (Lower.lawMap Q o (vector Q P o))

theorem chi_pos (h : Nonempty (Critical Q P o)) : 0 < chi Q P o := by
  have hh := Joint.strict Q o (vector Q P o) (guarded (critical Q P o))
    (coordinate Q P o) (0 : Vec (Critical Q P o) →L[ℝ] ℝ)
    Service.box_geometry (fun j _ _ => by rw [totals];rfl) (flows Q P o h)
  have he : threshold Q o (vector Q P o) (coordinate Q P o)
      (0 : Vec (Critical Q P o) →L[ℝ] ℝ) (Service.box _) = -chi Q P o :=
    Service.trivial_price _ _
  rw [he] at hh
  exact neg_neg_iff_pos.mp hh

theorem sufficient (h : Passing Q P o) :
    ∀ᶠ B in atTop, Lower.sufficient Q (vector Q P o) (guarded (negative Q P o))
      (0 : Vec (Critical Q P o) →L[ℝ] ℝ) (guarded (critical Q P o))
      (Service.box _) (fun B _ => localPaid Q P B) B B := by
  filter_upwards [inner Q (negative Q P o),inner Q (critical Q P o),
    bounded Q (fixed Q P) (fun j => j.property)] with B hf hp hn
  intro _ _ i w hw _ ha hb _
  exact (split_iff Q P o h).mpr ⟨hp i w hb,hf i w ha,hn i w hw⟩

theorem lower_shadow (h : Passing Q P o) {r : ℝ} (hr : r < -chi Q P o) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ B in atTop, ∀ n : ℕ, ∀ i,
      c * Real.exp (n*(r/B^2)) ≤ Q.probability n i (localPaid Q P B i) :=
  Service.uniform_lower Q o (vector Q P o) (guarded (negative Q P o))
    (guarded (critical Q P o)) (coordinate Q P o) (localPaid Q P)
    (vector_center Q P o) (negative_center Q P o) (fun j _ _ => by rw [totals];rfl)
    (sufficient Q P o h) hr

theorem inclusion : Upper.BlockInclusion Q o (vector Q P o)
    (ContinuousLinearMap.pi (coordinate Q P o)) (Service.box _)
    (fun B _ => localPaid Q P B) := by
  let G := Service.box (Critical Q P o)
  have hg := Service.box_geometry (κ := Critical Q P o)
  have htest : ∀ᶠ B in atTop, ∀ ε : ℝ, 0 < ε → ∀ i w, Q.admissible i w →
      localPaid Q P B i w → ∃ x, 0 ≤ x ∧ Q.endpoints (bookOf Q P o)
        (inRegion G ((1+(fun _ : ℝ => 0) B)*B)) x i w := by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with B hb
    intro _ _ i w _ hw
    refine ⟨0,le_rfl,?_⟩
    intro u v e
    let x := Q.balances (bookOf Q P o) 0 i u
    have hn : 0 ≤ x := Q.balances_nn _ le_rfl _ _
    have hu (j : Critical Q P o) : x j ≤ B := by
      exact ((P j.val).outer Q (hw j.val)).2 (Q.book (charges P j.val) i u)
        (Q.book (charges P j.val) (Q.last i u) v) (by rw [e,book_append];rfl)
    refine ⟨fun j => x j / B,⟨fun j => div_nonneg (hn j) hb.le,
      fun j => (div_le_one hb).mpr (hu j)⟩,fun j => ?_⟩
    rw [add_zero,one_mul,mul_div_cancel₀ _ hb.ne']
  obtain ⟨η,hl,hh⟩ := Q.outer_inclusion o (vector Q P o) (bookOf Q P o)
    (coordinate Q P o) hg.cap hg.down hg.nn (fun _ _ _ => rfl)
    (δ := fun _ => 0) tendsto_const_nhds (Eventually.of_forall fun _ => le_rfl)
    (F := fun B _ => localPaid Q P B) htest
  exact fun T _ => ⟨η,hl,hh T⟩

theorem upper_shadow (hc : Nonempty (Critical Q P o)) {r : ℝ} (hr : -chi Q P o < r) :
    ∃ c : ℝ, 1 ≤ c ∧ ∀ᶠ B in atTop, ∀ n : ℕ, ∀ i,
      Q.probability n i (localPaid Q P B i) ≤ c * Real.exp (n*(r/B^2)) := by
  have hq := lt_min hr (neg_neg_of_pos (chi_pos Q P o hc))
  obtain ⟨c,hc',hu⟩ := Service.uniform_upper Q o (vector Q P o)
    (ContinuousLinearMap.pi (coordinate Q P o)) (localPaid Q P)
    (vector_center Q P o) (inclusion Q P o) (min_le_right r 0) hq
  refine ⟨c,hc',?_⟩
  filter_upwards [hu] with B hb n i
  exact (hb n i).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (min_le_left r 0) (sq_nonneg _))
      (Nat.cast_nonneg _))) (zero_le_one.trans hc'))

end RenewableSelfRevision.Contract.Pool
