import H3Lock

/-! Junctions and the capped tail rule out a premature same-color fold. -/

namespace H3
open C

def J (a d e : C) := ∃ c, only c a ∧ only c d ∧ only c e ∧
    (c ≠ z → bit a + bit d + bit e = 2)

def Ends (x : F) (signals : T) : Prop :=
  J x.s.p x.o.p signals.p ∧ J x.s.q x.o.q signals.q ∧ J x.s.v x.o.v signals.v

variable {x l m n y : F} {a d e c : C} {signals : T}

theorem J.same (j : J a d e) (ha : a ≠ z) : only a d := by
  obtain ⟨c,h,k,_⟩ := j
  rwa [force h ha]

theorem J.output (j : J a d e) (hc : c ≠ z) (h : Choose c a d) : e = c := by
  obtain ⟨v,p,q,w,t⟩ := j
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rw [← force p hc] at w t
    exact force w (by intro ez; have zt := t hc; simp [ez,bit_one hc,show bit z = 0 from rfl] at zt)
  · rw [← force q hc] at w t
    exact force w (by intro ez; have zt := t hc; simp [ez,bit_one hc,show bit z = 0 from rfl] at zt)

theorem J.input (j : J a d e) (he : e ≠ z) : Choose e a d := by
  obtain ⟨v,p,q,w,t⟩ := j
  rw [← force w he] at p q t
  have h := t he
  rw [bit_one he] at h
  rcases p with rfl|rfl <;> rcases q with rfl|rfl <;>
    simp_all [Choose,bit]

theorem Ends.entry (h : Ends x live) : Entry x :=
  ⟨h.1.input (by decide),h.2.1.input (by decide),h.2.2.input (by decide)⟩

theorem Ends.output (h : Ends x signals) (a : Entry x) : signals = live :=
  T.equal (h.1.output (by decide : r ≠ z) a.1)
    (h.2.1.output (by decide : r ≠ z) a.2.1) (h.2.2.output (by decide : b ≠ z) a.2.2)

theorem Ends.inactive (h : Ends I signals) : signals = live := by
  apply h.output
  simp [Entry,Choose,I,off,live]

theorem Single.cap_out {v : T} (h : Single r a v.cap) (w : v.v = z) : Choose r a v.p := by
  obtain ⟨pa,⟨px,_,_⟩,hn⟩ := h
  change only r v.p at px
  change bit a + (bit v.p + bit z + bit v.v) = 1 at hn
  rcases pa with rfl|rfl <;> rcases px with px|px <;> simp_all [Choose,bit]

/-- In G3, a turn to O1 or O3 is blocked by G1*; a turn to O2 would meet
a red thread at junction 2. The cap prevents the last red center itself
from turning to O2 and closing red early. -/
theorem capped (g : G3 A l) (j : Cap l y) (e : Ends y signals) : signals = live := by
  have hp : l.s.p = r := g.p
  have hq : l.s.q = r := g.q
  have c3 : Single b l.s.v l.o := g.star.one (by decide)
  have cm := j.star.in_mono (by simp [hp])
  rw [hp] at cm
  have sq : y.s.q = r := j.q.trans hq
  have mq := e.2.1.same (by simp [sq])
  rw [sq,j.o] at mq
  have k : b ≠ r := by decide
  have ho : l.o = off := T.equal (differ k c3.2.1.1 cm.1)
    (differ k c3.2.1.2.1 mq) (differ k c3.2.1.2.2 cm.2.2)
  have sv : y.s.v = b := j.v.trans (c3.stays ho)
  have qz : y.o.q = z := j.o.trans (congrArg T.q ho)
  have mv := e.2.2.same (by simp [sv])
  rw [sv] at mv
  have st := j.star
  rw [hp,ho] at st
  have st' : Star r off y.s.p y.o.cap := st
  have u := st'.one (by decide)
  have vz : y.o.v = z := differ k mv u.2.1.2.2
  exact e.output ⟨u.cap_out vz,Or.inl ⟨sq,qz⟩,Or.inl ⟨sv,vz⟩⟩

theorem phase_change (rdy : Ready1 x) (u : U x.swap y) : y = I := by
  have h : x.swap.o.mixed := T.mixed23 rdy.2.1 rdy.1
  obtain ⟨f,rfl⟩ := u.pass h
  exact F.equal f (T.equal (rdy.2.2.stays f) rdy.2.1 rdy.1)

end H3
