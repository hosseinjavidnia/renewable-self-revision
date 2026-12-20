import RenewableSelfRevision.Supply.Criterion
import RenewableSelfRevision.Supply.Timing

noncomputable section
namespace RenewableSelfRevision.Supply
open Finset Real Entry Entry.Graph Filter Topology Menu
open scoped Classical

structure Drive (S E : Type) [Fintype E] extends Graph S E where
  signal : E → Flag
  b : ℝ
  v : ℝ
  blind : 0 < b
  useful : b < v
  sub : v ≤ 1
  total : ∀ i, toGraph.out p i = 1
  irr : toGraph.Irreducible

namespace Drive
variable {S E : Type} [Fintype E] (D : Drive S E) {x : Bool × E → ℝ} {y : E → ℝ}

def score (e : E) := if (D.signal e).1 then D.v else D.b
def debit (e : E) := offer (D.signal e)
def add (e : E) := (D.signal e).2.toNat
def drift (e : E) := (D.add e:ℝ) - D.debit e

theorem powered : 0 < D.v := D.blind.trans D.useful
theorem score_bound (e : E) : D.b ≤ D.score e ∧ D.score e ≤ D.v := by
  unfold score
  split <;> simp [D.useful.le]

def full : Graph S E where
  src := D.src
  dst := D.dst
  p e := D.p e * D.score e
  pos e := mul_pos (D.pos e) (D.blind.trans_le (D.score_bound e).1)

theorem irreducible : D.full.Irreducible := by
  refine ⟨D.irr.live,fun i j => ?_⟩
  obtain ⟨w,hw⟩ := D.irr.reach i j
  refine ⟨w,?_⟩
  induction w generalizing i with
  | nil => exact ⟨trivial,hw.2⟩
  | cons e w ih =>
    have hh := ih (i:=D.dst e) ⟨hw.1.2,hw.2⟩
    exact ⟨⟨hw.1.1,hh.1⟩,hh.2⟩

def menu : Menu S (Bool × E) Bool Unit where
  src z := D.src z.2
  dst z := D.dst z.2
  p z := if z.1 then D.full.p z.2 else D.p z.2 * D.b
  pos z := by split; exact D.full.pos _; exact mul_pos (D.pos _) D.blind
  plan := Prod.fst
  input z _ := (D.add z.2:ℤ) - if z.1 then (D.debit z.2:ℤ) else 0

def project (x : Bool × E → ℝ) (e : E) := x (true,e) + x (false,e)
def choose (y : E → ℝ) (z : Bool × E) := if z.1 then y z.2 else 0

theorem project_total (x : Bool × E → ℝ) : ∑ e, project x e = ∑ z, x z := by
  simp [project,Fintype.sum_prod_type,sum_add_distrib]

theorem project_flow (hx : D.menu.toGraph.Flow x) : D.full.Flow (project x) := by
  refine ⟨⟨fun _ => add_nonneg (hx.simplex.1 _) (hx.simplex.1 _),
    (project_total _).trans hx.simplex.2⟩,fun i => ?_⟩
  have hh := hx.balanced i
  simp only [out,incoming,Fintype.sum_prod_type,Fintype.sum_bool,menu] at hh
  simpa only [out,incoming,full,project,ite_add_zero,←sum_add_distrib] using hh

theorem menu_paid : D.menu.paid := by
  rintro ⟨i,u⟩
  rw [out,Fintype.sum_prod_type,Fintype.sum_bool]
  have he := D.total i
  rw [←he]
  cases u
  · simp [menu,rows]
    refine sum_le_sum fun e _ => ?_
    split
    · exact mul_le_of_le_one_right (D.pos _).le (D.useful.le.trans D.sub)
    exact le_rfl
  simp [menu,rows]
  refine sum_le_sum fun e _ => ?_
  split
  · exact mul_le_of_le_one_right (D.pos _).le ((D.score_bound _).2.trans D.sub)
  exact le_rfl

theorem take_flow (hy : D.full.Flow y) : D.menu.toGraph.Flow (choose y) := by
  refine ⟨⟨fun z => by unfold choose; split; exact hy.simplex.1 _; exact le_rfl,?_⟩,fun i => ?_⟩
  · simp [Fintype.sum_prod_type,choose,hy.simplex.2]
  simpa [menu,out,incoming,Fintype.sum_prod_type,choose] using hy.balanced i

theorem take_material (y : E → ℝ) (j : Unit) :
    mean D.menu.material (choose y) j = ∑ e, y e * D.drift e := by
  simp [mean,material,menu,Fintype.sum_prod_type,choose,drift]

theorem choose_walk {i j : S} {w : List E} (hw : D.full.walk i j w) :
    D.menu.toGraph.walk i j (w.map (fun e => (true,e))) := by
  induction w generalizing i with
  | nil => exact ⟨trivial,hw.2⟩
  | cons e w ih =>
    have hh := ih (i:=D.dst e) ⟨hw.1.2,hw.2⟩
    exact ⟨⟨hw.1.1,hh.1⟩,hh.2⟩

theorem take_support (hy : D.full.Flow y) (hp : ∀ e, 0 < y e)
    (hu : 0 ≤ ∑ e, y e * D.drift e) (o : S) :
    choose y ∈ D.menu.admitted o := by
  let T := {z : Bool × E | z.1 = true}
  have hh : choose y ∈ D.menu.flows T :=
    D.menu.flows_iff.mpr ⟨D.take_flow hy,fun j => hu.trans_eq (D.take_material y j).symm,
      fun z hz => if_neg hz⟩
  obtain ⟨e,he⟩ := D.irr.live o
  refine ⟨T,⟨⟨o,⟨(true,e),rfl,he⟩,reaches.refl ..⟩,?_,⟨_,hh,fun z hz => ?_⟩⟩,hh⟩
  · intro i j _ _
    obtain ⟨w,hw⟩ := D.irreducible.reach i j
    refine ⟨_,D.choose_walk hw,fun z hz => ?_⟩
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hz
    rfl
  rw [choose,if_pos (show z.1=true from hz)]
  exact hp _

end Drive
end RenewableSelfRevision.Supply
