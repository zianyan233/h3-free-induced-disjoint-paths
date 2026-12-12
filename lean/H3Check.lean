import H3Rows

/-! Clause fork constraints and arbitrary finite formula equivalence. -/

namespace H3
open C

variable {V : Type*}

def Entr (u : Occ V × Occ V × Occ V) : T := ⟨u.1.2.1,u.2.1.2.1,u.2.2.2.1⟩
def Exit (u : Occ V × Occ V × Occ V) : T := ⟨u.1.2.2,u.2.1.2.2,u.2.2.2.2⟩

/-- Both the input and the output have three hub ports plus one chain port. -/
def Fork (s : C) (es : T) := ∃ c, only c s ∧ es.mono c ∧
    (c ≠ z → bit s + es.bits = 2)

inductive Checker : Book V → C → C → Prop
| nil (x) : Checker [] x x
| cons {u us a d e} (pre : Fork a (Entr u)) (post : Fork d (Exit u))
    (next : Checker us d e) : Checker (u :: us) a e

theorem Fork.starts {d : T} (h : Fork b d) : d.mono b ∧ d.bits = 1 := by
  obtain ⟨c,x,m,t⟩ := h
  have n : b ≠ z := by decide
  rw [← force x n] at m t
  have k := t n
  rw [bit_one n] at k
  exact ⟨m,by omega⟩

theorem T.used {d : T} (h : d.bits = 1) : d.p ≠ z ∨ d.q ≠ z ∨ d.v ≠ z := by
  by_contra! n
  simp [T.bits,n.1,n.2.1,n.2.2,bit] at h

theorem Fork.ends {d : T} {s : C} (h : Fork s d) (m : d.mono b) (p : d.bits = 1) : s = b := by
  obtain ⟨c,x,u,t⟩ := h
  have e : c = b := by
    by_contra d
    have a := T.off_of_two d u m
    rw [a] at p
    simp [off,T.bits,bit] at p
  subst c
  have l := t (by decide)
  exact force x (by intro ne; simp [ne,bit,p] at l)

theorem Checker.sound {bs : Book V} {start stop : C} {f : V → Bool}
    (h : Checker bs start stop) (e : start = b)
    (a : ∀ o ∈ contents bs, Allowed f o) : ∀ c ∈ bs.map plain, Satisfies f c := by
  induction h with
  | nil => simp
  | @cons u us _ _ _ pre post _ ih =>
    subst e
    simp only [contents,List.flatMap_cons,List.cons_append,List.nil_append,
      List.forall_mem_cons] at a
    obtain ⟨p,q,r,tail⟩ := a
    obtain ⟨m,k⟩ := pre.starts
    have he : Exit u = Entr u := T.equal p.1 q.1 r.1
    rw [he] at post
    refine List.forall_mem_cons.mpr ⟨?_,ih (post.ends m k) tail⟩
    rcases T.used k with w|w|w
    · exact Or.inl (p.2 w)
    · exact Or.inr (Or.inl (q.2 w))
    · exact Or.inr (Or.inr (r.2 w))

def Chosen (u : Occ V × Occ V × Occ V) (f : V → Bool) : Prop :=
  Allowed f u.1 ∧ Allowed f u.2.1 ∧ Allowed f u.2.2 ∧
    Fork b (Entr u) ∧ Fork b (Exit u)

theorem realize {c : Clause V} {f : V → Bool} (h : Satisfies f c) :
    ∃ u, plain u = c ∧ Chosen u f := by
  obtain ⟨p,q,t⟩ := c
  rcases h with k|k|k
  · exact ⟨((p,b,b),(q,z,z),(t,z,z)),rfl,⟨rfl,fun _ => k⟩,⟨rfl,fun n => (n rfl).elim⟩,
      ⟨rfl,fun n => (n rfl).elim⟩,
      ⟨b,Or.inr rfl,⟨Or.inr rfl,Or.inl rfl,Or.inl rfl⟩,fun _ => rfl⟩,
      ⟨b,Or.inr rfl,⟨Or.inr rfl,Or.inl rfl,Or.inl rfl⟩,fun _ => rfl⟩⟩
  · exact ⟨((p,z,z),(q,b,b),(t,z,z)),rfl,⟨rfl,fun n => (n rfl).elim⟩,⟨rfl,fun _ => k⟩,
      ⟨rfl,fun n => (n rfl).elim⟩,
      ⟨b,Or.inr rfl,⟨Or.inl rfl,Or.inr rfl,Or.inl rfl⟩,fun _ => rfl⟩,
      ⟨b,Or.inr rfl,⟨Or.inl rfl,Or.inr rfl,Or.inl rfl⟩,fun _ => rfl⟩⟩
  · exact ⟨((p,z,z),(q,z,z),(t,b,b)),rfl,⟨rfl,fun n => (n rfl).elim⟩,
      ⟨rfl,fun n => (n rfl).elim⟩,⟨rfl,fun _ => k⟩,
      ⟨b,Or.inr rfl,⟨Or.inl rfl,Or.inl rfl,Or.inr rfl⟩,fun _ => rfl⟩,
      ⟨b,Or.inr rfl,⟨Or.inl rfl,Or.inl rfl,Or.inr rfl⟩,fun _ => rfl⟩⟩

theorem Checker.complete {cs : List (Clause V)} {f : V → Bool}
    (h : ∀ c ∈ cs, Satisfies f c) :
    ∃ bs : Book V, bs.map plain = cs ∧ Checker bs b b ∧ ∀ o ∈ contents bs, Allowed f o := by
  induction cs with
  | nil => exact ⟨[],rfl,.nil b,by simp [contents]⟩
  | cons c cs ih =>
    obtain ⟨hc,hs⟩ := List.forall_mem_cons.mp h
    obtain ⟨u,rfl,p,q,t,pre,post⟩ := realize hc
    obtain ⟨bs,rfl,rest,w⟩ := ih hs
    refine ⟨u :: bs,rfl,.cons pre post rest,?_⟩
    simp only [contents,List.flatMap_cons,List.cons_append,List.nil_append,
      List.forall_mem_cons]
    exact ⟨p,q,t,w⟩

variable [DecidableEq V]

/-- Exact port system of the constructed layout, relaxed at an active
star only by dropping the prohibition against using both ports of a leaf.
Even this stronger adversary cannot supply a false positive. -/
def Plan (cs : List (Clause V)) := ∃ (bs : Book V) (finish : T), bs.map plain = cs ∧
  Rows bs (names cs) live finish ∧ finish.p = finish.q ∧ Checker bs finish.v b

theorem reduction {cs : List (Clause V)} : Plan cs ↔ Sat cs := by
  constructor
  · rintro ⟨bs,t,rfl,h,_,check⟩
    obtain ⟨rfl,f,af⟩ := h.all
    exact ⟨f,check.sound rfl af⟩
  · rintro ⟨f,h⟩
    obtain ⟨bs,rfl,c,w⟩ := Checker.complete h
    exact ⟨bs,live,rfl,Rows.complete w _,rfl,c⟩

end H3
