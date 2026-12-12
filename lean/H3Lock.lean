import H3Ports

/-! Full gates, capped gate, and the four-gate locking block. -/

namespace H3
open C

structure F where
  s : T
  o : T
  deriving DecidableEq, Repr

def A : F := ⟨live,off⟩
def I : F := ⟨off,live⟩
def F.swap (x : F) : F := ⟨x.o,x.s⟩
def T.cap (x : T) : T := ⟨x.p,z,x.v⟩

theorem F.equal {x y : F} (s : x.s = y.s) (o : x.o = y.o) : x = y := by
  cases x; cases y; simp_all

structure G1 (x y : F) : Prop where
  star : Star x.s.p x.o y.s.p y.o
  q : y.s.q = x.s.q
  v : y.s.v = x.s.v

structure G2 (x y : F) : Prop where
  star : Star x.s.q x.o y.s.q y.o
  p : y.s.p = x.s.p
  v : y.s.v = x.s.v

structure G3 (x y : F) : Prop where
  star : Star x.s.v x.o y.s.v y.o
  p : y.s.p = x.s.p
  q : y.s.q = x.s.q

structure Cap (x y : F) : Prop where
  star : Star x.s.p x.o.cap y.s.p y.o.cap
  q : y.s.q = x.s.q
  v : y.s.v = x.s.v
  o : y.o.q = x.o.q

structure H (x y : F) (e : C × C) : Prop where
  hub : Star e.1 x.s e.2 y.s
  o : y.o = x.o

def U (x y : F) : Prop := ∃ l m n, G3 x l ∧ G1 l m ∧ G3 m n ∧ G2 n y

def Ready1 (x : F) : Prop := x.s.v = b ∧ x.s.q = r ∧ Single r x.s.p x.o
def Ready2 (x : F) : Prop := x.s.v = b ∧ x.s.p = r ∧ Single r x.s.q x.o
def Ready (x : F) : Prop := Ready1 x ∨ Ready2 x

/-- The order of the three entry junctions is R, R, B. -/
def Choose (c a d : C) := (a = c ∧ d = z) ∨ (a = z ∧ d = c)
def Entry (x : F) := Choose r x.s.p x.o.p ∧ Choose r x.s.q x.o.q ∧ Choose b x.s.v x.o.v

variable {x l m n y : F} {e : C × C}

theorem G1.pass (g : G1 x y) (h : x.o.mixed) : x.s.p = z ∧ y = x := by
  obtain ⟨a,d,f⟩ := g.star.mixed h
  exact ⟨a,F.equal (T.equal (d.trans a.symm) g.q g.v) f⟩

theorem G2.pass (g : G2 x y) (h : x.o.mixed) : x.s.q = z ∧ y = x := by
  obtain ⟨a,d,f⟩ := g.star.mixed h
  exact ⟨a,F.equal (T.equal g.p (d.trans a.symm) g.v) f⟩

theorem G3.pass (g : G3 x y) (h : x.o.mixed) : x.s.v = z ∧ y = x := by
  obtain ⟨a,d,f⟩ := g.star.mixed h
  exact ⟨a,F.equal (T.equal g.p g.q (d.trans a.symm)) f⟩

theorem Cap.inactive (g : Cap I y) : y = I := by
  obtain ⟨_,d,f⟩ := g.star.mixed (T.mixed13 rfl rfl)
  have p := congrArg T.p f
  have v := congrArg T.v f
  exact F.equal (T.equal d g.q g.v) (T.equal p g.o v)

theorem U.pass (u : U x y) (h : x.o.mixed) : x.s = off ∧ y = x := by
  obtain ⟨a,b,c,f,g,k,j⟩ := u
  obtain ⟨v,rfl⟩ := f.pass h
  obtain ⟨p,rfl⟩ := g.pass h
  obtain ⟨_,rfl⟩ := k.pass h
  obtain ⟨q,rfl⟩ := j.pass h
  exact ⟨T.equal p q v,rfl⟩

theorem H.block (h : H x y e) (a : Ready x) : e = (z,z) ∧ y = x := by
  have m : x.s.mixed := by
    rcases a with a|a
    · exact T.mixed23 a.2.1 a.1
    · exact T.mixed13 a.2.1 a.1
  obtain ⟨p,q,k⟩ := h.hub.mixed m
  exact ⟨Prod.ext p q,F.equal k h.o⟩

theorem H.free (h : H I y e) (u : U y l) : e.2 = e.1 ∧ l = I := by
  obtain ⟨p,rfl⟩ := u.pass (h.o.symm ▸ live_mixed : y.o.mixed)
  refine ⟨?_,F.equal p h.o⟩
  have s := h.hub
  rw [p] at s
  cases s with
  | pass a b _ => exact b.trans a.symm
  | used c _ hl _ hw _ count =>
    change bit e.1 + 0 + bit e.2 + 0 = 2 at count
    have hl' : bit e.1 ≤ 1 := by cases e.1 <;> decide
    have hr' : bit e.2 ≤ 1 := by cases e.2 <;> decide
    have lne : e.1 ≠ z := by intro he; rw [he,show bit z = 0 from rfl] at count; omega
    have wne : e.2 ≠ z := by intro he; rw [he,show bit z = 0 from rfl] at count; omega
    exact (force hw wne).trans (force hl lne).symm

theorem Ready.lock (h : Ready x) (g : G3 x y) : x = A := by
  have b3 : x.s.v = b := h.elim And.left And.left
  have rb := g.star.in_mono (by simp [b3])
  rw [b3] at rb
  rcases h with a|a
  · have q := T.off_of_two (by decide : b ≠ r) rb a.2.2.2.1
    exact F.equal (T.equal (a.2.2.stays q) a.2.1 a.1) q
  · have q := T.off_of_two (by decide : b ≠ r) rb a.2.2.2.1
    exact F.equal (T.equal a.2.1 (a.2.2.stays q) a.1) q

theorem G3.full (g : G3 A y) (h : y.o.mono r) : y = A := by
  have s := g.star.one (by decide)
  have d := T.off_of_two (by decide : b ≠ r) s.2.1 h
  exact F.equal (T.equal g.p g.q (s.stays d)) d

theorem G1.active (g : G1 A y) : Ready1 y := ⟨g.v,g.q,g.star.one (by decide)⟩
theorem G2.active (g : G2 A y) : Ready2 y := ⟨g.v,g.p,g.star.one (by decide)⟩

theorem pair1 (g : G3 A l) (j : G1 l m) : Ready1 m := by
  have p : l.s.p = r := g.p
  have d := j.star.in_mono (by simp [p])
  rw [p] at d
  rw [g.full d] at j
  exact j.active

theorem pair2 (g : G3 A l) (j : G2 l m) : Ready2 m := by
  have p : l.s.q = r := g.q
  have d := j.star.in_mono (by simp [p])
  rw [p] at d
  rw [g.full d] at j
  exact j.active

theorem U.active (u : U A y) : Ready2 y := by
  obtain ⟨l,m,n,s,t,g,j⟩ := u
  have a : Ready m := Or.inl (pair1 s t)
  rw [a.lock g] at g
  exact pair2 g j

theorem U.lock (u : U x y) (h : Ready x) : Ready2 y := by
  obtain ⟨l,g⟩ : ∃ l, G3 x l := by obtain ⟨l,_,_,g,_⟩ := u; exact ⟨l,g⟩
  rw [h.lock g] at u
  exact u.active

theorem U.first (u : U x y) (h : Entry x) : Ready2 y ∨ y = I := by
  by_cases mix : x.o.mixed
  · obtain ⟨f,rfl⟩ := u.pass mix
    right
    refine F.equal f (T.equal ?_ ?_ ?_)
    · have hp := h.1
      simp [Choose,f,off] at hp
      exact hp
    · have hq := h.2.1
      simp [Choose,f,off] at hq
      exact hq
    · have hv := h.2.2
      simp [Choose,f,off] at hv
      exact hv
  left
  obtain ⟨l,m,n,g,j,k,o⟩ := u
  rcases h with ⟨hp,hq,⟨sv,ov⟩|⟨sv,ov⟩⟩
  · have t := g.star.in_mono (by simp [sv])
    rw [sv] at t
    have p : x.s.p = r ∧ x.o.p = z := hp.resolve_right (fun he => by
      have hh := t.1; simp [only,he.2] at hh)
    have q : x.s.q = r ∧ x.o.q = z := hq.resolve_right (fun he => by
      have hh := t.2.1; simp [only,he.2] at hh)
    have a : x = A := F.equal (T.equal p.1 q.1 sv) (T.equal p.2 q.2 ov)
    exact (show U A y from ⟨l,m,n,a ▸ g,j,k,o⟩).active
  · have p : x.s.p = r ∧ x.o.p = z := hp.resolve_right (fun he => mix (T.mixed13 he.2 ov))
    have q : x.s.q = r ∧ x.o.q = z := hq.resolve_right (fun he => mix (T.mixed23 he.2 ov))
    have lp := g.p.trans p.1
    have red := j.star.in_mono (by simp [lp])
    rw [lp] at red
    have gs := g.star
    rw [sv,show x.o = ⟨z,z,b⟩ from T.equal p.2 q.2 ov] at gs
    obtain ⟨lb,lo⟩ := gs.enter red
    have a : l = A := F.equal (T.equal lp (g.q.trans q.1) lb) lo
    rw [a] at j
    have ready : Ready m := Or.inl j.active
    rw [ready.lock k] at k
    exact pair2 k o

end H3
