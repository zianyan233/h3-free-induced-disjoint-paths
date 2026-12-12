import Mathlib.Data.List.Basic

/-! Local calculus derived from nonterminal degree two and anticompleteness.
Terminals are attached by long threads; an incident signal records the
color on the interior vertex of a used thread. -/

namespace H3

inductive C | z | r | b
  deriving DecidableEq, Repr
open C

def bit : C → ℕ | z => 0 | _ => 1
def only (c a : C) : Prop := a = z ∨ a = c

theorem bit_zero {x} (h : bit x = 0) : x = z := by
  cases x <;> simp_all [bit]

theorem bit_one {x} (h : x ≠ z) : bit x = 1 := by
  cases x <;> simp_all [bit]

theorem force {c x} (h : only c x) (hc : x ≠ z) : x = c := h.resolve_left hc

theorem differ {c d x} (e : c ≠ d) (hc : only c x) (hd : only d x) : x = z := by
  by_contra n
  exact e ((force hc n).symm.trans (force hd n))

structure T where
  p : C
  q : C
  v : C
  deriving DecidableEq, Repr

def off : T := ⟨z,z,z⟩
def live : T := ⟨r,r,b⟩
def T.bits (u : T) : ℕ := bit u.p + bit u.q + bit u.v
def T.mono (u : T) (c : C) : Prop := only c u.p ∧ only c u.q ∧ only c u.v
def T.mixed (u : T) : Prop := ∀ c, ¬u.mono c

theorem T.equal {u v : T} (a : u.p = v.p) (b : u.q = v.q) (c : u.v = v.v) : u = v := by
  cases u; cases v
  simp_all

theorem T.off_of_two {u : T} {c d} (e : c ≠ d) (a : u.mono c) (b : u.mono d) : u = off := by
  rcases u with ⟨p,q,v⟩
  exact T.equal (differ e a.1 b.1) (differ e a.2.1 b.2.1) (differ e a.2.2 b.2.2)

theorem T.mixed23 {u : T} (h : u.q = r) (k : u.v = b) : u.mixed := by
  rintro c ⟨_,hc,kc⟩
  simp [only, h, k] at hc kc
  exact C.noConfusion (hc.trans kc.symm)

theorem T.mixed13 {u : T} (h : u.p = r) (k : u.v = b) : u.mixed := by
  rintro c ⟨hc,_,kc⟩
  simp [only, h, k] at hc kc
  exact C.noConfusion (hc.trans kc.symm)

theorem live_mixed : live.mixed := T.mixed23 rfl rfl

/-- A possibly inactive center, with two longitudinal signals and three leaves.
The active alternative is allowed to connect two ports on the same side. -/
inductive Star (l : C) (u : T) (w : C) (v : T) : Prop
| pass (hl : l = z) (hw : w = z) (e : v = u)
| used (c : C) (n : c ≠ z) (hl : only c l) (hu : u.mono c)
    (hw : only c w) (hv : v.mono c) (count : bit l + u.bits + bit w + v.bits = 2)

theorem Star.mixed {l w u v} (s : Star l u w v) (h : u.mixed) : l = z ∧ w = z ∧ v = u := by
  cases s with
  | pass x y he => exact ⟨x,y,he⟩
  | used c _ _ hu _ _ _ => exact False.elim (h c hu)

theorem Star.in_mono {l w u v} (s : Star l u w v) (h : l ≠ z) : u.mono l := by
  cases s with
  | pass x _ _ => contradiction
  | used c _ hl hu _ _ _ => rwa [force hl h]

theorem Star.out_mono {l w u v} (s : Star l u w v) (h : l ≠ z) : v.mono l := by
  cases s with
  | pass x _ _ => contradiction
  | used c _ hl _ _ hv _ => rwa [force hl h]

def Single (c w : C) (v : T) : Prop := only c w ∧ v.mono c ∧ bit w + v.bits = 1

theorem Star.one {l w v} (s : Star l off w v) (h : l ≠ z) : Single l w v := by
  cases s with
  | pass x _ _ => contradiction
  | used c _ hl _ hw hv hn =>
    rw [force hl h]
    rw [bit_one h, show off.bits = 0 from rfl] at hn
    exact ⟨hw,hv,by omega⟩

theorem Single.stays {x y u} (h : Single x y u) (f : u = off) : y = x := by
  have e := h.2.2
  rw [f, show off.bits = 0 from rfl] at e
  exact force h.1 (fun he => by simp [he,bit] at e)

theorem Star.enter {w : C} {v : T} (h : Star z ⟨z,z,b⟩ w v)
    (hv : v.mono r) : w = b ∧ v = off := by
  cases h with
  | pass _ _ e =>
    have p := hv.2.2
    simp [only,e] at p
  | used c _ _ hu hw hvc hcount =>
    have p := hu.2.2
    change only c b at p
    have cp := force p (by decide)
    subst c
    have eo := T.off_of_two (by decide : b ≠ r) hvc hv
    rw [eo,show off.bits = 0 from rfl,show T.bits ⟨z,z,b⟩ = 1 from rfl] at hcount
    exact ⟨force hw (fun e => by simp [e,bit] at hcount),eo⟩

/-- A branch vertex has the two incident thread signals l,w and some neighbors
over short contacts. If used, all its incident signals are compatible and its
total degree on the two prescribed paths is two. -/
def Node (x l w : C) (nbr : ℕ) : Prop :=
  only x l ∧ only x w ∧ (x ≠ z → bit l + bit w + nbr = 2)

/-- A leaf's short neighbor c might be unoccupied. -/
def Leaf (c x l w : C) : Prop :=
  Node x l w (bit c) ∧ (c ≠ z → only c x)

theorem Node.empty {l w d} (h : Node z l w d) : l = z ∧ w = z := by
  exact ⟨by simpa [only] using h.1, by simpa [only] using h.2.1⟩

theorem Node.passes {x l w} (h : Node x l w 0) : w = l := by
  by_cases e : x = z
  · subst x
    exact h.empty.2.trans h.empty.1.symm
  have d := h.2.2 e
  have h1 : bit l ≤ 1 := by cases l <;> decide
  have h2 : bit w ≤ 1 := by cases w <;> decide
  have e1 : l ≠ z := by intro a; rw [a,show bit z = 0 from rfl] at d; omega
  have e2 : w ≠ z := by intro a; rw [a,show bit z = 0 from rfl] at d; omega
  exact (force h.2.1 e2).trans (force h.1 e1).symm

theorem Leaf.pass {x l w} (h : Leaf z x l w) : w = l := h.1.passes

theorem Leaf.used {c x l w} (h : Leaf c x l w) (n : c ≠ z) :
    only c l ∧ only c w ∧ bit l + bit w = bit x := by
  by_cases e : x = z
  · subst x
    obtain ⟨rfl,rfl⟩ := h.1.empty
    exact ⟨Or.inl rfl,Or.inl rfl,rfl⟩
  obtain ⟨⟨hl,hr,hd⟩,hx⟩ := h
  specialize hd e
  rw [bit_one n] at hd
  rw [← force (hx n) e,bit_one e]
  exact ⟨hl,hr,by omega⟩

/-- Local physical degrees imply the relaxed star rule, including all turns.
Unused slots of a capped gate are represented by a dummy idle leaf. -/
theorem physical {c l w} {x u v : T} (a : Node c l w x.bits)
    (p : Leaf c x.p u.p v.p) (q : Leaf c x.q u.q v.q) (t : Leaf c x.v u.v v.v) :
    Star l u w v := by
  by_cases e : c = z
  · subst c
    exact .pass a.empty.1 a.empty.2 (by
      rcases v with ⟨vp,vq,vv⟩
      rcases u with ⟨up,uq,uv⟩
      exact T.equal p.pass q.pass t.pass)
  obtain ⟨hp,kp,ep⟩ := p.used e
  obtain ⟨hq,kq,eq⟩ := q.used e
  obtain ⟨ht,kt,et⟩ := t.used e
  have d := a.2.2 e
  refine .used c e a.1 ⟨hp,hq,ht⟩ a.2.1 ⟨kp,kq,kt⟩ ?_
  unfold T.bits at d ⊢
  omega

theorem dummy (c : C) : Leaf c z z z :=
  ⟨⟨Or.inl rfl,Or.inl rfl,fun e => (e rfl).elim⟩,fun _ => Or.inl rfl⟩

end H3
