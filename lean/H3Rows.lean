import H3Variable
import Mathlib.Data.List.Dedup

/-! A book is a list of clauses annotated by the actual two clause-thread
signals of each occurrence. A variable section uses these same ports by
filtering the book; repeated literals are separate occurrences. -/

namespace H3
open C

abbrev Lit (V : Type*) := V × Bool
abbrev Clause (V : Type*) := Lit V × Lit V × Lit V
abbrev Occ (V : Type*) := Lit V × Port
abbrev Book (V : Type*) := List (Occ V × Occ V × Occ V)

variable {V : Type*}

def plain (u : Occ V × Occ V × Occ V) : Clause V := (u.1.1,u.2.1.1,u.2.2.1)
def contents (bs : Book V) : List (Occ V) := bs.flatMap fun u => [u.1,u.2.1,u.2.2]

def Allowed (f : V → Bool) (o : Occ V) := o.2.2 = o.2.1 ∧ (o.2.1 ≠ z → f o.1.1 = o.1.2)
def Satisfies (f : V → Bool) (c : Clause V) :=
  f c.1.1 = c.1.2 ∨ f c.2.1.1 = c.2.1.2 ∨ f c.2.2.1 = c.2.2.2
def Sat (cs : List (Clause V)) := ∃ f, ∀ c ∈ cs, Satisfies f c

section Listed
variable [DecidableEq V]

def names (cs : List (Clause V)) :=
  (cs.flatMap fun c => [c.1.1,c.2.1.1,c.2.2.1]).dedup

theorem listed {bs : Book V} {o : Occ V} (h : o ∈ contents bs) :
    o.1.1 ∈ names (bs.map plain) := by
  obtain ⟨u,hu,ho⟩ := List.mem_flatMap.mp h
  apply List.mem_dedup.mpr
  refine List.mem_flatMap.mpr ⟨plain u,List.mem_map.mpr ⟨u,hu,rfl⟩,?_⟩
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ho ⊢
  rcases ho with rfl|rfl|rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

def side (bs : Book V) (x : V) (s : Bool) :=
  ((contents bs).filter (fun o => decide (o.1 = (x,s)))).map Prod.snd

theorem in_side {bs : Book V} {x : V} {s : Bool} {p : Port} :
    p ∈ side bs x s ↔ ((x,s),p) ∈ contents bs := by
  constructor
  · intro h
    obtain ⟨⟨l,q⟩,w,he⟩ := List.mem_map.mp h
    simp [List.mem_filter] at w
    change q = p at he
    rw [← he,← w.2]
    exact w.1
  · intro h
    exact List.mem_map.mpr ⟨((x,s),p),List.mem_filter.mpr ⟨h,by simp⟩,rfl⟩

def At (bs : Book V) (x : V) (d : Bool) : Prop :=
  Valid d (side bs x true) (side bs x false)

theorem permit {bs : Book V} {x : V} {f : V → Bool} (h : At bs x (f x))
    {s : Bool} {p : Port} (hp : ((x,s),p) ∈ contents bs) :
    Allowed f ((x,s),p) := by
  have m := in_side.mpr hp
  change p.2 = p.1 ∧ (p.1 ≠ z → f x = s)
  unfold At Valid at h
  cases s <;> cases he : f x <;> simp [he] at h
  · exact ⟨h.2 p m,fun _ => rfl⟩
  · simp [h.2 p m]
  · simp [h.1 p m]
  · exact ⟨h.1 p m,fun _ => rfl⟩

theorem permit_rev {bs : Book V} {f : V → Bool} (hh : ∀ o ∈ contents bs, Allowed f o)
    (x : V) : At bs x (f x) := by
  have free (s) : Free (side bs x s) := fun _ h => (hh _ (in_side.mp h)).1
  have blocked (s) (d : f x ≠ s) : Blocked (side bs x s) := by
    intro p hp
    obtain ⟨pe,ne⟩ := hh _ (in_side.mp hp)
    have e : p.1 = z := by by_contra k; exact d (ne k)
    exact Prod.ext e (pe.trans e)
  unfold At Valid
  cases he : f x
  · exact ⟨blocked true (by simp [he]),free false⟩
  · exact ⟨free true,blocked false (by simp [he])⟩

inductive Rows (bs : Book V) : List V → T → T → Prop
| nil (st) : Rows bs [] st st
| cons {x xs s t u} (row : Row (side bs x true) (side bs x false) s t)
    (rest : Rows bs xs t u) : Rows bs (x :: xs) s u

theorem Rows.sound {bs : Book V} {xs : List V} {s t : T} (h : Rows bs xs s t)
    (e : s = live) : t = live ∧ ∀ x ∈ xs, ∃ d, At bs x d := by
  induction h with
  | nil => exact ⟨e,by simp⟩
  | cons row _ ih =>
    subst e
    obtain ⟨k,d⟩ := row.sound
    obtain ⟨f,w⟩ := ih k
    exact ⟨f,List.forall_mem_cons.mpr ⟨d,w⟩⟩

theorem Rows.all {bs : Book V} {t : T} (h : Rows bs (names (bs.map plain)) live t) :
    t = live ∧ ∃ f, ∀ o ∈ contents bs, Allowed f o := by
  classical
  obtain ⟨e,ok⟩ := h.sound rfl
  have choices : ∀ x, ∃ d, x ∈ names (bs.map plain) → At bs x d := by
    intro x
    by_cases hx : x ∈ names (bs.map plain)
    · obtain ⟨d,k⟩ := ok x hx
      exact ⟨d,fun _ => k⟩
    · exact ⟨false,fun h => (hx h).elim⟩
  obtain ⟨f,hf⟩ := Classical.axiomOfChoice choices
  refine ⟨e,f,?_⟩
  rintro ⟨⟨x,s⟩,p⟩ ho
  exact permit (hf x (listed ho)) ho

theorem Rows.complete {bs : Book V} {f : V → Bool} (h : ∀ o ∈ contents bs, Allowed f o)
    (xs : List V) : Rows bs xs live live := by
  induction xs with
  | nil => exact .nil live
  | cons x _ ih => exact .cons (Row.complete (permit_rev h x)) ih

end Listed
end H3
