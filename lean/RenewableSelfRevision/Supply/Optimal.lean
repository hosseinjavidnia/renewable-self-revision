import RenewableSelfRevision.Supply.Budget

noncomputable section
namespace RenewableSelfRevision.Supply.Menu
open Finset Real Entry Entry.Graph Filter Topology Euler UnitLaw
open scoped Classical
variable {S E A J I : Type} [Fintype E] {M : Menu S E A J}
  {D : Set E} {x : E → ℝ} {a : S → A} {o : S} {c : E → ℕ} {N : ℕ}
  {q : E → ℕ} {t b d ε : ℝ} {P : M.Plant o I}

def admitted (M : Menu S E A J) (o : S) := {x | ∃ D, M.Sector o D ∧ x ∈ M.flows D}

theorem admitted_compact (M : Menu S E A J) (o : S) : IsCompact (M.admitted o) := by
  let T := {D : Set E // M.Sector o D}
  have he : M.admitted o = ⋃ D : T, M.flows D.val := by
    ext x
    simp only [admitted,Set.mem_setOf,Set.mem_iUnion]
    exact ⟨fun ⟨D,hD,hx⟩ => ⟨⟨D,hD⟩,hx⟩,fun ⟨D,hx⟩ => ⟨_,D.property,hx⟩⟩
  rw [he]
  exact isCompact_iUnion fun D => feasible_compact M.data _

theorem quota_nn (hx : x ∈ M.admitted o) (q : E → ℕ) : 0 ≤ quota q x := by
  obtain ⟨_,_,hx⟩ := hx
  exact sum_nonneg fun e _ => mul_nonneg (hx.1.1.1 e) (Nat.cast_nonneg _)

def quiet (M : Menu S E A J) (o : S) (q : E → ℕ) :=
  M.admitted o ∩ {x | quota q x = 0}

theorem quiet_compact (M : Menu S E A J) (o : S) (q : E → ℕ) : IsCompact (M.quiet o q) :=
  (M.admitted_compact o).inter_right (isClosed_eq (by unfold quota; fun_prop) continuous_const)

theorem quota_zero (x : E → ℝ) : quota 0 x = 0 := by simp [quota]

theorem quiet_all (M : Menu S E A J) (o : S) : M.quiet o 0 = M.admitted o := by
  ext
  simp [quiet,quota_zero]

variable [Fintype S] [Fintype A]

def scoreAt (M : Menu S E A J) (q : E → ℕ) (t : ℝ) (x : E → ℝ) :=
  exp (M.value x+t*quota q x)

def best (M : Menu S E A J) (o : S) (q : E → ℕ) (t : ℝ) :=
  sSup (insert 0 (M.scoreAt q t '' M.admitted o))

def zeroCost (M : Menu S E A J) (o : S) (q : E → ℕ) :=
  sSup (insert 0 ((fun x => exp (M.value x)) '' M.quiet o q))

theorem best_is (M : Menu S E A J) (o : S) (q : E → ℕ) (t : ℝ) :
    IsGreatest (insert 0 (M.scoreAt q t '' M.admitted o)) (M.best o q t) := by
  have hh : Continuous (M.scoreAt q t) := by
    exact (M.rows.entropy_continuous.add (continuous_const.mul (show Continuous (quota q) by unfold quota; fun_prop))).rexp
  exact (((M.admitted_compact o).image hh).insert 0).isGreatest_sSup (Set.insert_nonempty ..)

theorem zeroCost_is (M : Menu S E A J) (o : S) (q : E → ℕ) :
    IsGreatest (insert 0 ((fun x => exp (M.value x)) '' M.quiet o q)) (M.zeroCost o q) :=
  (((M.quiet_compact o q).image M.rows.entropy_continuous.rexp).insert 0).isGreatest_sSup
    (Set.insert_nonempty ..)

theorem best_nn (M : Menu S E A J) (o : S) (q : E → ℕ) (t : ℝ) :
    0 ≤ M.best o q t := (M.best_is o q t).2 (Or.inl rfl)

theorem zeroCost_nn (M : Menu S E A J) (o : S) (q : E → ℕ) :
    0 ≤ M.zeroCost o q := (M.zeroCost_is o q).2 (Or.inl rfl)

theorem base (M : Menu S E A J) (o : S) (q : E → ℕ) : M.best o q 0 = M.zeroCost o 0 := by
  simp [best,zeroCost,scoreAt,quiet_all]

theorem zeroCost_le (M : Menu S E A J) (o : S) (q : E → ℕ) (t : ℝ) :
    M.zeroCost o q ≤ M.best o q t := by
  rcases (M.zeroCost_is o q).1 with hz|⟨x,⟨hx,hq⟩,he⟩
  · rw [hz]; exact M.best_nn ..
  exact (M.best_is o q t).2 (Or.inr ⟨x,hx,by simpa [scoreAt,show quota q x = 0 from hq] using he⟩)

theorem zeroCost_positive : 0 < M.zeroCost o q ↔ (M.quiet o q).Nonempty := by
  constructor
  · intro h
    rcases (M.zeroCost_is o q).1 with hz|⟨x,hx,_⟩
    · exact False.elim (h.ne' hz)
    exact ⟨x,hx⟩
  rintro ⟨x,hx⟩
  exact (exp_pos _).trans_le ((M.zeroCost_is o q).2 (Or.inr ⟨x,hx,rfl⟩))

variable [Fintype J]

namespace Plant

def scale (P : M.Plant o I) (q : E → ℕ) (ε : ℝ) := sSup (insert 0 (Set.range (P.rate q ε)))

theorem upper (P : M.Plant o I) (q : E → ℕ) (ε : ℝ) (ht : t ≤ 0) (l : I) :
    P.rate q ε l ≤ exp (-(ε*t))*M.best o q t := by
  refine upper_price (M.best_nn o q t) ht (fun D hD x hx => ?_) ε _
  rw [P.mode] at hD
  exact (M.best_is o q t).2 (Or.inr ⟨x,⟨D,hD,hx⟩,rfl⟩)

theorem supremum (P : M.Plant o I) (q : E → ℕ) (ε : ℝ) :
    IsLUB (insert 0 (Set.range (P.rate q ε))) (P.scale q ε) := by
  refine isLUB_csSup (Set.insert_nonempty ..) ⟨exp (-(ε*0))*M.best o q 0,?_⟩
  rintro y (rfl|⟨l,rfl⟩)
  · exact mul_nonneg (exp_pos _).le (M.best_nn ..)
  exact P.upper q ε le_rfl l

theorem scale_bound (P : M.Plant o I) (q : E → ℕ) (ε : ℝ) (ht : t ≤ 0) :
    P.scale q ε ≤ exp (-(ε*t))*M.best o q t := by
  apply (P.supremum q ε).2
  rintro y (rfl|⟨l,rfl⟩)
  · exact mul_nonneg (exp_pos _).le (M.best_nn ..)
  exact P.upper q ε ht l

theorem attainable (hs : P.supports) (he : 0 < ε) : M.zeroCost o q ≤ P.scale q ε := by
  by_contra! h
  have hn : 0 ≤ P.scale q ε := (P.supremum q ε).1 (Or.inl rfl)
  rcases (M.zeroCost_is o q).1 with hz|⟨x,⟨⟨D,hD,hx⟩,hq⟩,heq⟩
  · exact (hn.trans_lt h).ne' hz
  obtain ⟨a,ha,ha'⟩ := exists_between h
  have hp := hn.trans_lt ha
  obtain ⟨l,hl⟩ := P.realize hs hD hx
    ((log_lt_iff_lt_exp hp).mpr (ha'.trans_eq heq.symm)) (hq.trans_lt he)
  rw [exp_log hp] at hl
  exact ha.not_ge (hl.trans ((P.supremum q ε).1 (Or.inr (Set.mem_range_self l))))

theorem balance_formula (hs : P.supports) (he : 0 < ε) : P.scale 0 ε = M.zeroCost o 0 :=
  le_antisymm (by simpa [base] using P.scale_bound 0 ε (t:=0) le_rfl) (attainable hs he)

end Plant
end RenewableSelfRevision.Supply.Menu
