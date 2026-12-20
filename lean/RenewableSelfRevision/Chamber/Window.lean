import RenewableSelfRevision.Chamber.Fill

/-! A monitored joint readout, followed by a prescribed number of
admitted inputs. The state reached retains the original records and
damage even though the next observation of work can change. -/
noncomputable section
namespace RenewableSelfRevision.Chamber
open scoped Classical
variable {I J O : Type}
variable {C : Capacity I J} {p : Price I J O} {s : Step I J O}
  {x y : State I J} {w : List (Step I J O)}

def deficit (C : Capacity I J) (p : Price I J O) (x : State I J) :=
  C.work - (x.work-(p.read+p.monitor))

def refillWord (C : Capacity I J) (p : Price I J O) (x : State I J) (c : I) :=
  ⟨x,c,.reaction .readout⟩ ::
    filling (O:=O) (atWork x (x.work-(p.read+p.monitor))) c (deficit C p x)

def refillPlan (r : Rates I J) (n : ℕ) : List (Slot I J) :=
  ⟨r,.sense,.readout⟩ :: List.replicate n ⟨r,.wait,.input⟩

theorem perform {c : I} (hx : Bounded C x) (hl : Live C x) (ha : x.active = some c)
    (hw : p.read + p.monitor ≤ x.work) :
    Steps C p x (refillWord C p x c) (atWork x C.work) ∧
    tally takes (refillWord C p x c) = deficit C p x := by
  obtain ⟨hh,he⟩ := read hx hl ha hw
  have hf := hh.fit
  rw [he] at hf
  have heq : (atWork x (x.work-(p.read+p.monitor))).work + deficit C p x = C.work :=
    Nat.add_sub_of_le hf.1
  obtain ⟨hs,hn⟩ := refill p hf hl ha heq.le
  rw [heq] at hs
  refine ⟨.cons hh (he.symm ▸ hs),?_⟩
  simp only [refillWord,tally,List.map_cons,List.sum_cons,takes,input,zero_add] at hn ⊢
  exact hn

theorem funded_window {c : I} {m b : ℕ} (a D : ℝ) (ha : 0 < a) (ht : 0 < D)
    (r : Rates I J) (q : I → I → ℝ)
    (h : Enabled C p s) (hstart : s.src.work = C.work)
    (hl : Live C (out p s)) (hc : (out p s).active = some c)
    (hp : 0 < r.sense) (hi : 0 < r.input c)
    (hb : cost p s.c s.e ≤ b)
    (hw : p.read + p.monitor + b ≤ C.work) (hm : p.read + p.monitor + b ≤ m) :
    let z := out p s
    let l := refillWord C p z c
    let n := deficit C p z
    p.read + p.monitor ≤ z.work ∧ n ≤ m ∧ tally takes l = n ∧
      Steps C p s.src (s::l) (atWork z C.work) ∧
      0 < branch C p q a D (refillPlan r n) l := by
  let z := out p s
  have hz : z.work = C.work - cost p s.c s.e + input s.e := by simp [z,out,hstart]
  have hu : p.read + p.monitor ≤ z.work := by omega
  have hn : deficit C p z ≤ m := by unfold deficit; omega
  obtain ⟨hs,hh⟩ := perform h.fit hl hc hu
  refine ⟨hu,hn,hh,.cons h hs,positive_branch ha ht hs ?_⟩
  exact .cons ⟨rfl,by simpa [rate] using hp,rfl⟩ (slots_live p q _ _ hi)

theorem read_shift (h : Enabled C p s) (hf : s.src.work = C.work)
    (hd : cost p s.c s.e = 1) (hz : input s.e = 0)
    (hp : p.read = 1) (hm : p.monitor = 1) (hw : C.work = 4) (c : I)
    (hl : Live C (out p s)) (hc : (out p s).active = some c) :
    let x := out p s
    Enabled C p ⟨x,c,.reaction .readout⟩ ∧
    Enabled C p ⟨atWork x C.work,c,.reaction .readout⟩ ∧
    (out p ⟨x,c,.reaction .readout⟩).work = 1 ∧
    (out p ⟨atWork x C.work,c,.reaction .readout⟩).work = 2 := by
  have hx : (out p s).work = 3 := by simp [out,hf,hw,hd,hz]
  have h1 := (read (p:=p) h.fit hl hc (by omega)).1
  have hw' : Bounded C (atWork (out p s) C.work) := ⟨le_rfl,h.fit.2⟩
  have h2 := (read (p:=p) hw' hl hc (by simp [atWork,hp,hm,hw])).1
  have he := read_after_pay h1
  have he' := read_after_pay h2
  rw [show (atWork (out p s) C.work).work = 4 from hw] at he'
  dsimp only
  exact ⟨h1,h2,by omega,by omega⟩

end RenewableSelfRevision.Chamber
