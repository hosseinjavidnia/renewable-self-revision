import RenewableSelfRevision.Transport.Lift

set_option autoImplicit false
noncomputable section
namespace RenewableSelfRevision.Transport.Routes
open Markov Markov.Law
open scoped Classical
variable {S A V : Type*} [Fintype A] {Q : Law S A} (R : Routes Q V) (o : S)

abbrev Label := R.Inherited o

abbrev Assignment := Σ i : S, R.Label o ≃ R.Inherited i

def identity : R.Assignment o := ⟨o,Equiv.refl _⟩

variable [Fintype V]

def transport (z : R.Assignment o) (a : A) : R.Assignment o :=
  if h : 0 < Q.p z.1 a then ⟨Q.dest z.1 a,z.2.trans (R.back h).symm⟩ else z

theorem transport_inj (x y : R.Assignment o) (a : A)
    (he : x.1 = y.1) (hp : 0 < Q.p x.1 a) (h : R.transport o x a = R.transport o y a) :
    x = y := by
  obtain ⟨i,u⟩ := x
  obtain ⟨j,v⟩ := y
  change i = j at he
  subst j
  change 0 < Q.p i a at hp
  simp only [transport,dif_pos hp,Sigma.mk.injEq,heq_eq_eq,true_and] at h
  have huv : u = v := Equiv.ext fun l => (R.back hp).symm.injective
    (congrArg (fun e => e l) h)
  rw [huv]

def cover : Cover Q (R.Assignment o) where
  mode := Sigma.fst
  step := R.transport o
  proj := by intro z a h; simp [transport,h]
  inj := R.transport_inj o

abbrev Lift := (R.cover o).Orbit (R.identity o)

def start : R.Lift o := (R.cover o).start (R.identity o)

def mode (z : R.Lift o) : S := z.val.1

def labels (z : R.Lift o) : R.Label o ≃ R.Inherited (R.mode o z) := z.val.2

def lists (l : R.Label o) (z : R.Lift o) (a : A) : List ℝ :=
  R.use (R.mode o z) a (R.labels o z l)

variable [Fintype S]

def lifted : Law (R.Lift o) A := (R.cover o).law (R.identity o)

theorem mode_succ (z : R.Lift o) (a : A) (h : 0 < Q.p (R.mode o z) a) :
    R.mode o ((R.lifted o).dest z a) = Q.dest (R.mode o z) a :=
  (R.cover o).projection _ z a h

theorem prev_label (z : R.Lift o) (a : A) (h : 0 < Q.p (R.mode o z) a) (l : R.Label o) :
    R.prev (R.mode o z) a (R.labels o ((R.lifted o).dest z a) l) =
      some (R.labels o z l).val := by
  change R.prev z.val.1 a ((((R.cover o).dest (R.identity o) z a).val.2) l).val =
    some (z.val.2 l).val
  rw [(R.cover o).dest_val _ _ _ h]
  change R.prev z.val.1 a (((R.transport o z.val a).2) l).val = _
  unfold mode at h
  unfold transport
  rw [dif_pos h]
  exact R.carried h _

theorem weight_lift (z : R.Lift o) (w : List A) :
    Q.weightPath (R.mode o z) w = (R.lifted o).weightPath z w :=
  (R.cover o).weight _ z w

theorem weight_start (w : List A) : Q.weightPath o w = (R.lifted o).weightPath (R.start o) w :=
  R.weight_lift o (R.start o) w

end RenewableSelfRevision.Transport.Routes
