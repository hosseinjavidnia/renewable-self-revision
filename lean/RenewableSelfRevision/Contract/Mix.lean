import RenewableSelfRevision.Contract.Packet

/-! The carried state is computed from full, with no reset. Its first
component records the preceding history for the paid mixer. -/
noncomputable section
namespace RenewableSelfRevision.Contract.Pool.Cells
open Set Filter Topology Markov Markov.Law Reserve
open scoped Classical

variable {S A I : Type*} [Fintype I]

variable (P : Cells S A I) {x y : I → ℝ} {D B d : ℝ} {u : List (I → ℝ)}
variable [Fintype A] (Q : Law S A) {i : S} {a : A} {w : List A}

def charges (s : S) (a : A) := (P.packets s a).map P.total

def mixer (B : ℝ) (i : S) (p : List A × (I → ℝ)) (a : A) :=
  (p.1 ++ [a],localRun (P.mix B i p.1 a p.2) (P.packets (Q.last i p.1) a))

def carry (B : ℝ) (i : S) (w : List A) :=
  (w.foldl (P.mixer Q B i) ([],0)).2

def stage (B : ℝ) (i : S) (w : List A) (a : A) (k : ℕ) :=
  localRun (P.mix B i w a (P.carry Q B i w)) ((P.packets (Q.last i w) a).take k)

def physical (B : ℝ) (i : S) (w : List A) : Prop :=
  P.stocked B 0 ∧ ∀ v a u, w = v ++ a::u → ∀ k, P.stocked B (P.stage Q B i v a k)

def ideal (i : S) (w : List A) := run 0 (Q.book P.charges i w)

theorem chain (B : ℝ) (i : S) (w : List A) :
    w.foldl (P.mixer Q B i) ([],0) = (w,P.carry Q B i w) := by
  refine Prod.ext ?_ rfl
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton w a ih =>
    rw [List.foldl_append,List.foldl_cons,List.foldl_nil,mixer]
    exact congrArg (· ++ [a]) ih

theorem carry_append (B : ℝ) (i : S) (w : List A) (a : A) :
    P.carry Q B i (w++[a]) =
      localRun (P.mix B i w a (P.carry Q B i w)) (P.packets (Q.last i w) a) := by
  rw [carry,List.foldl_append,P.chain]
  rfl

theorem ideal_append (i : S) (w : List A) (a : A) :
    P.ideal Q i (w++[a]) = run (P.ideal Q i w) (P.charges (Q.last i w) a) := by
  simp only [ideal,book_append,book,List.append_nil,joined]

theorem physical_append (B : ℝ) (i : S) (w : List A) (a : A) :
    P.physical Q B i (w++[a]) ↔
      P.physical Q B i w ∧ ∀ k, P.stocked B (P.stage Q B i w a k) := by
  constructor
  · intro h
    exact ⟨⟨h.1,fun v b u he => h.2 v b (u++[a]) (by simp [he])⟩,h.2 w a [] rfl⟩
  · rintro ⟨hw,ha⟩
    refine ⟨hw.1,fun v b u he => ?_⟩
    rcases List.append_eq_append_iff.mp he with ⟨r,h,h'⟩|⟨r,h,h'⟩
    · cases r with
      | nil =>
        simp only [List.append_nil,List.nil_append,List.cons.injEq] at h h'
        rw [h,← h'.1]
        exact ha
      | cons c r =>
        simp only [List.cons_append,List.cons.injEq] at h'
        simp at h'
    · cases r with
      | nil =>
        simp only [List.append_nil,List.nil_append,List.cons.injEq] at h h'
        rw [← h,h'.1]
        exact ha
      | cons c r =>
        simp only [List.cons_append,List.cons.injEq] at h'
        rw [h'.1]
        exact hw.2 v c r h

theorem last_stocked (h : P.physical Q B i w) : P.stocked B (P.carry Q B i w) := by
  induction w using List.reverseRecOn with
  | nil => exact h.1
  | append_singleton w a _ =>
    rw [carry_append]
    simpa [stage] using h.2 w a [] rfl (P.packets (Q.last i w) a).length

theorem safe_app (B : ℝ) (i : S) (w : List A) (a : A) (L : S → A → List ℝ) :
    safe B 0 (Q.book L i (w++[a])) ↔ safe B 0 (Q.book L i w) ∧
      safe B (run 0 (Q.book L i w)) (L (Q.last i w) a) := by
  rw [book_append,book,book,List.append_nil,←funded_iff le_rfl,paid_join,sub_sub_cancel,
    funded_iff le_rfl,funded_iff (end_nonneg le_rfl _)]

variable [Fintype S]

def guarded (i : S) (a : A) := P.buffer :: -P.buffer :: P.charges i a

theorem guarded_net : net P.guarded = net P.charges := by
  funext i a
  simp [net,guarded]

theorem guarded_run (i : S) (w : List A) :
    run 0 (Q.book P.guarded i w) = P.ideal Q i w := by
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton w a ih =>
    have hh : 0 ≤ P.ideal Q i w := end_nonneg le_rfl _
    rw [book_append,book,book,List.append_nil,joined,ih,guarded,run,run,
      max_eq_right (add_nonneg hh P.buffer_pos.le),add_neg_cancel_right,
      max_eq_right hh,P.ideal_append]



theorem mixed (h : P.Tracks (P.carry Q B i w) d P.margin P.margin)
    (hs : P.stocked B (P.carry Q B i w)) (a : A) :
    P.Tracks (P.mix B i w a (P.carry Q B i w)) d P.margin (P.theta*P.margin) := by
  obtain ⟨hl,_,he,hr⟩ := P.mixing B i w a _ h.x_nn (P.stocked_cap hs)
  change P.total _ = P.total _ at he
  refine ⟨hl,h.d_nn,h.lower.trans_eq he.symm,he.trans_le h.upper,
    mul_nonneg P.theta_nn h.range_nn,?_,hr _ h.range_nn h.range⟩
  exact mul_le_of_le_one_left h.range_nn P.theta_lt.le

theorem toll_room (i : S) (a : A) :
    P.theta*P.margin + toll (P.packets i a) ≤ P.margin :=
  (add_le_add_left (P.K_bound i a) _).trans_eq P.margin_identity

theorem outer (h : P.physical Q B i w) :
    P.Tracks (P.carry Q B i w) (P.ideal Q i w) P.margin P.margin ∧
    safe B 0 (Q.book P.charges i w) := by
  induction w using List.reverseRecOn with
  | nil =>
    have he := P.total_upper (P.stocked_cap h.1)
    rw [P.total_zero] at he
    exact ⟨P.zero_tracks,(funded_iff le_rfl _).mp (by simpa [book,funded] using he)⟩
  | append_singleton w a ih =>
    obtain ⟨hw,ha⟩ := (P.physical_append Q B i w a).mp h
    obtain ⟨ht,hs⟩ := ih hw
    have hh := P.mixed Q ht (P.last_stocked Q hw) a
    have hr := P.toll_room (Q.last i w) a
    rw [carry_append,ideal_append,safe_app]
    refine ⟨?_,hs,P.local_safe hh hr ha⟩
    have he := P.listed hh hr
    exact ⟨he.x_nn,he.d_nn,he.lower,he.upper,P.margin_pos.le,le_rfl,
      fun l j => (he.range l j).trans (add_le_add_left hr _)⟩

theorem inner (hb : P.buffer ≤ B) (h : safe B 0 (Q.book P.guarded i w)) :
    P.physical Q B i w := by
  induction w using List.reverseRecOn with
  | nil =>
    refine ⟨?_,by simp⟩
    intro l
    rw [Pi.zero_apply,zero_add]
    apply le_trans ((le_abs_self _).trans (norm_le_pi_norm P.stock l)) _
    exact (le_add_of_nonneg_left (add_nonneg (add_nonneg P.K_pos.le P.margin_pos.le)
      P.margin_pos.le)).trans hb
  | append_singleton w a ih =>
    rw [safe_app,guarded,guarded_run,safe_cons,safe_cons] at h
    have hw := ih h.1
    have hh := P.mixed Q (P.outer Q hw).1 (P.last_stocked Q hw) a
    have hd := (le_max_right ..).trans h.2.2.1
    rw [physical_append]
    refine ⟨hw,fun k l => ?_⟩
    have he := (P.substeps hh (P.toll_room (Q.last i w) a) k).1
    have hu := P.small_cells he l
    have hp : run (P.ideal Q i w) (((P.packets (Q.last i w) a).map P.total).take k) ≤
        P.ideal Q i w + P.K := by
      rw [← List.map_take]
      exact (P.ideal_upper hh.d_nn _).trans
        (add_le_add_left ((toll_take _ _).trans (P.K_bound ..)) _)
    have hc : P.stock l ≤ ‖P.stock‖ := (le_abs_self _).trans (norm_le_pi_norm P.stock l)
    unfold stage
    unfold buffer at hd
    linarith


omit [Fintype S] in
theorem physical_prefix {v : List A} (h : P.physical Q B i (w++v)) :
    P.physical Q B i w := by
  refine ⟨h.1,fun u a s he => h.2 u a (s++v) ?_⟩
  simp [he]

theorem intermediate (h : P.physical Q B i w) (a : A) (k : ℕ) :
    0 ≤ P.total (P.stage Q B i w a k) ∧
    P.total (P.stage Q B i w a k) ≤ P.ideal Q i w + P.buffer := by
  have hh := P.mixed Q (P.outer Q h).1 (P.last_stocked Q h) a
  obtain ⟨he,hb⟩ := P.substeps hh (P.toll_room (Q.last i w) a) k
  refine ⟨P.total_nn he.x_nn,hb.trans ?_⟩
  unfold buffer
  linarith [P.K_bound (Q.last i w) a,P.margin_pos,norm_nonneg P.stock]

theorem terminal (h : P.physical Q B i w) :
    P.ideal Q i w ≤ P.total (P.carry Q B i w) ∧
    P.total (P.carry Q B i w) ≤ P.ideal Q i w + P.buffer := by
  have hh := (P.outer Q h).1
  refine ⟨hh.lower,hh.upper.trans ?_⟩
  unfold buffer
  linarith [P.K_pos,P.margin_pos,norm_nonneg P.stock]

end RenewableSelfRevision.Contract.Pool.Cells

