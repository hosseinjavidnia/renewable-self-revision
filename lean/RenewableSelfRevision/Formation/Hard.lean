import RenewableSelfRevision.Formation.Amounts
import RenewableSelfRevision.Soft.Law
import RenewableSelfRevision.Markov.Cycles

open RenewableSelfRevision.Perron RenewableSelfRevision.Markov RenewableSelfRevision.Markov.Law RenewableSelfRevision.Reserve Finset Real Filter Topology
noncomputable section
namespace RenewableSelfRevision.Formation.Supply
variable {S A : Type*} [Fintype A] [Fintype S] [Nonempty S] (s : Supply) (P : Block S A)
  (o : S) (J : S → A → ℝ)

def ordered (_ : Unit) (_ : S) (x : Letter A) := [flag x.1, -flag x.2.1]

def hard (B : ℝ) (i : S) (w : List (Letter A)) :=
  funded (B-1) (B-1) ((s.law P).book (ordered ()) i w)

theorem outer {x : Unit → ℝ} {a : ℝ} (ha : 0 < a) (hx : 0 ≤ x) (h : x () ≤ a) :
    inRegion (Service.box Unit) a x :=
  ⟨fun _ => x ()/a,⟨fun _ => div_nonneg (hx _) ha.le,fun _ => (div_le_one ha).mpr h⟩,
    fun _ => (mul_div_cancel₀ _ ha.ne').symm⟩

theorem readiness :
    Joint.Readiness (s.law P) (s.hard P) (fun _ : Empty => ordered ()) ordered
      (Service.box Unit) (fun B => 1/B) := by
  refine ⟨tendsto_const_nhds.div_atTop tendsto_id,
    (eventually_gt_atTop 0).mono fun _ h => by positivity, ?_, ?_⟩
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with B hB
    intro i w _ h
    refine ⟨0,le_rfl,?_⟩
    intro u v he
    have hx : safe (B-1) 0 ((s.law P).book (ordered ()) i w) :=
      (funded_iff (by norm_num : (0:ℝ) ≤ 0) _).mp (by simpa using h)
    subst w
    rw [book_append] at hx
    apply outer (by positivity) ((s.law P).balances_nn ordered le_rfl i u)
    change run 0 ((s.law P).book (ordered ()) i u) ≤ _
    exact (hx _ _ rfl).trans (by rw [add_mul,one_mul,div_mul_cancel₀ _ hB.ne']; linarith)
  filter_upwards [eventually_gt_atTop (1:ℝ)] with B hB
  intro i w _ _ _ h
  have hp : 0 < B := by linarith
  rw [sub_mul,one_mul,div_mul_cancel₀ _ hp.ne'] at h
  have he := (s.law P).everyStep_funded ordered (B := B-1)
    (fun y hy j => by
      obtain ⟨z,hz,hzy⟩ := hy
      rw [hzy j]
      exact mul_le_of_le_one_right (by linarith) (hz.2 j)) le_rfl h ()
  simpa using he

theorem debits (fresh : Bool) (l : Unit) (i : S) (x : Letter A) :
    net (ordered l) i x = bill l (s.driver P.eigen.law o J fresh i x) := by
  change _ = netUse i x
  simp [net,ordered,netUse,sub_eq_add_neg]

theorem circuit : Joint.circulating (s.law P) ordered := by
  have he (i : S) : ∃ w, (s.law P).admissible i w ∧
      0 < inner ℝ ((s.law P).accumulated (net (ordered ())) i w) (1:ℝ) := by
    obtain ⟨a,ha⟩ := P.live i
    refine ⟨[(true,false,a)],⟨mul_pos (mul_pos (s.coin_pos _) (s.coin_pos _))
      ((P.eigen.q_pos i a).mpr ha),trivial⟩,?_⟩
    simp [accumulated,net,ordered,flag]
  obtain ⟨i,w,hw,hl,hp⟩ := (s.law P).positive_cycle he
    (Classical.arbitrary S)
  exact ⟨(),i,w,hw,hl,by simpa using hp⟩

theorem neutral (fresh : Bool) : Joint.biased (s.raw P) (event J fresh) 0 = s.raw P := by
  unfold Joint.biased
  generalize s.raw P = M
  cases M
  simp [Block.tilt]

theorem lift (fresh : Bool) :
    Joint.lift (s.law P) (s.driver P.eigen.law o J fresh) read (s.raw P) id
      (event J fresh) 0 (s.rate P.eigen.law o J fresh) := by
  refine ⟨?_,fun _ _ _ => rfl, fun _ _ _ => rfl⟩
  intro i x
  rw [s.neutral]
  exact congrArg (fun T => T.p i x) (s.normalized P).symm

theorem base (fresh : Bool) :
    Joint.basePrice (s.raw P) (event J fresh) 0 (s.rate P.eigen.law o J fresh) = log s.R := by
  rw [Joint.basePrice,s.neutral,s.raw_root]
  simp

end RenewableSelfRevision.Formation.Supply
