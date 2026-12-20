import RenewableSelfRevision.Formation.Prices
import RenewableSelfRevision.Sensitivity.Innovation

open RenewableSelfRevision.Perron RenewableSelfRevision.Markov RenewableSelfRevision.Markov.Law Finset
noncomputable section
namespace RenewableSelfRevision.Formation.Supply
variable {S A : Type*} [Fintype A] (s : Supply) (Q : Law S A)

abbrev Letter (A : Type*) := Bool × Bool × A
def flag (b : Bool) : ℝ := if b then 1 else 0
def coin (b : Bool) := if b then s.d else 1-s.d
theorem dpos : 0 < s.d := s.hu.trans s.d_range.1
theorem coin_pos (b : Bool) : 0 < s.coin b := by
  cases b
  · exact sub_pos.mpr s.d_range.2
  exact s.dpos

/-- At balance both independent flags have parameter d under the
continuation law. The extra powered letter on a passive step is sampled
without effect. Each powered transition advances the actual state once. -/
def period : Law S (Letter A) where
  dest i x := if x.1 then Q.dest i x.2.2 else i
  p i x := s.coin x.1 * s.coin x.2.1 * Q.p i x.2.2
  nn i x := mul_nonneg (mul_pos (s.coin_pos _) (s.coin_pos _)).le (Q.nn _ _)
  total i := by
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, ← mul_sum,Q.total]
    simp [coin]
    ring
  reach i j := by
    apply Relation.ReflTransGen.mono _ (Q.reach i j)
    rintro k l ⟨a,ha,h⟩
    exact ⟨(true,false,a),mul_pos (mul_pos (s.coin_pos _) (s.coin_pos _)) ha,h⟩

theorem flag_sum (i : S) (f : Letter A → ℝ) :
    ∑ x, (s.period Q).p i x * f x =
    ∑ a, Q.p i a * (s.d^2 * f (true,true,a) + s.d*(1-s.d)*f (true,false,a)
      + (1-s.d)*s.d*f (false,true,a) + (1-s.d)^2*f (false,false,a)) := by
  simp only [period,Fintype.sum_prod_type,Fintype.sum_bool,← sum_add_distrib]
  exact sum_congr rfl fun a _ => by simp [coin]; ring

theorem period_avg (u : S → ℝ) (i : S) :
    (s.period Q).avg u i = (1-s.d)*u i + s.d*Q.avg u i := by
  rw [avg,s.flag_sum]
  calc
    _ = ∑ a, Q.p i a * ((1-s.d)*u i + s.d*u (Q.dest i a)) := by
      exact sum_congr rfl fun a _ => by simp only [period, if_pos, if_neg, Bool.false_eq_true, not_false_eq_true]; ring
    _ = _ := by
      simp only [mul_add,sum_add_distrib,← sum_mul,Q.total,one_mul,avg,mul_sum]
      congr 1
      exact sum_congr rfl fun a _ => by ring

variable [Fintype S] (o : S)

theorem period_mean : (s.period Q).mean o = Q.mean o := by
  symm
  apply (s.period Q).unique_mean o _ (Q.mean_constant o)
  intro u
  have he : (s.period Q).avg u = (1-s.d) • u + s.d • Q.avg u :=
    funext (s.period_avg Q u)
  rw [he,map_add,map_smul,map_smul,Q.invariant,smul_eq_mul,smul_eq_mul]
  ring

theorem period_weight (i : S) : (s.period Q).weight o i = Q.weight o i := by
  rw [weight,s.period_mean]
  rfl

end RenewableSelfRevision.Formation.Supply

namespace RenewableSelfRevision.Formation.Supply
variable {S A : Type*} [Fintype A] [Fintype S] [Nonempty S] (s : Supply) (P : Block S A)

abbrev law := s.period P.eigen.law

def raw : Block S (Letter A) where
  dest := (s.law P).dest
  p i x := (s.law P).p i x * (s.R * P.eigen.v i) / P.eigen.v ((s.law P).dest i x)
  nn i x := div_nonneg
    (mul_nonneg ((s.law P).nn i x) (mul_pos s.Rpos (P.eigen.positive i)).le)
    (P.eigen.positive _).le
  live i := by
    obtain ⟨a,ha⟩ := P.live i
    have hh := mul_pos (mul_pos (s.coin_pos true) (s.coin_pos false))
      ((P.eigen.q_pos i a).mpr ha)
    exact ⟨(true,false,a),div_pos (mul_pos hh (mul_pos s.Rpos (P.eigen.positive i)))
      (P.eigen.positive _)⟩
  reach i j := by
    apply Relation.ReflTransGen.mono _ ((s.law P).reach i j)
    rintro k l ⟨a,ha,h⟩
    exact ⟨a,div_pos (mul_pos ha (mul_pos s.Rpos (P.eigen.positive k)))
      (P.eigen.positive _),h⟩

def exactVector : (s.raw P).Eigen where
  root := s.R
  v := P.eigen.v
  pos := s.Rpos
  positive := P.eigen.positive
  row i := by
    rw [Block.op_apply]
    have he (x : Letter A) :
        (s.raw P).p i x * P.eigen.v ((s.raw P).dest i x) =
        (s.law P).p i x * (s.R * P.eigen.v i) :=
      div_mul_cancel₀ _ (P.eigen.positive _).ne'
    simp only [he, ← sum_mul,(s.law P).total,one_mul]

theorem raw_root : (s.raw P).eigen.root = s.R :=
  (s.raw P).eigen.root_unique (Classical.arbitrary S) (s.exactVector P)

theorem normalized : (s.raw P).eigen.law = s.law P := by
  rw [RenewableSelfRevision.Sensitivity.same_law _ _ (s.exactVector P)]
  have he : (s.exactVector P).q = (s.law P).p := by
    funext i x
    change ((s.law P).p i x * (s.R*P.eigen.v i) / P.eigen.v ((s.law P).dest i x) *
      P.eigen.v ((s.law P).dest i x)) / (s.R*P.eigen.v i) = _
    rw [div_mul_cancel₀ _ (P.eigen.positive _).ne',
      mul_div_cancel_right₀ _ (mul_pos s.Rpos (P.eigen.positive _)).ne']
  unfold Block.Eigen.law
  simp only [he]
  rfl

theorem deployed (h : P.eigen.root = s.v) (i : S) (a : A) (b : Bool) :
    (s.raw P).p i (true,b,a) = s.u * s.coin b * P.p i a := by
  change s.d * s.coin b *
    (P.p i a * P.eigen.v (P.dest i a) / (P.eigen.root * P.eigen.v i)) *
    (s.R * P.eigen.v i) / P.eigen.v (P.dest i a) = _
  rw [d,c,h]
  have h0 := s.Rpos
  have h1 := P.eigen.positive i
  have h2 := P.eigen.positive (P.dest i a)
  have hv := s.vpos
  field_simp

theorem passive (i : S) (a : A) (b : Bool) :
    (s.raw P).p i (false,b,a) = s.a * s.coin b * P.eigen.q i a := by
  change (1-s.d)*s.coin b*P.eigen.q i a*(s.R*P.eigen.v i) / P.eigen.v i = _
  have h0 := s.Rpos
  have h1 := P.eigen.positive i
  rw [d]
  field_simp
  unfold R
  ring

end RenewableSelfRevision.Formation.Supply
