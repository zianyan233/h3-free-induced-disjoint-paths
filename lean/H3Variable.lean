import H3Tail

/-! Unbounded sections. A run starts just after the initial U. Each hub
is followed by another U. Only the negative section has a capped last gate. -/

namespace H3
open C

abbrev Port := C × C

def Blocked (es : List Port) : Prop := ∀ e ∈ es, e = (z,z)
def Free (es : List Port) : Prop := ∀ e ∈ es, e.2 = e.1

def Valid (truth : Bool) (ps ns : List Port) : Prop :=
  if truth then Free ps ∧ Blocked ns else Blocked ps ∧ Free ns

inductive Run : List Port → F → F → Prop
| nil (x) : Run [] x x
| step {e es x l m y} (h : H x l e) (u : U l m) (tail : Run es m y) : Run (e :: es) x y

def Pos (ps : List Port) (x y : F) : Prop :=
  ∃ m n a, U x m ∧ Run ps m n ∧ G3 n a ∧ G1 a y
def Neg (ns : List Port) (x y : F) : Prop :=
  ∃ m n a, U x m ∧ Run ns m n ∧ G3 n a ∧ Cap a y

def Row (ps ns : List Port) (start finish : T) : Prop :=
  ∃ x y w, Ends x start ∧ Pos ps x y ∧ Neg ns y.swap w ∧ Ends w finish

variable {x y : F} {es ps ns : List Port} {finish : T}

theorem Run.active (r : Run es x y) (a : Ready2 x) : Blocked es ∧ Ready2 y := by
  induction r with
  | nil => exact ⟨by simp [Blocked],a⟩
  | step h u _ ih =>
    obtain ⟨e,rfl⟩ := h.block (Or.inr a)
    obtain ⟨p,k⟩ := ih (u.lock (Or.inr a))
    exact ⟨by simpa [Blocked,e] using p,k⟩

theorem Run.inactive (r : Run es x y) (a : x = I) : Free es ∧ y = I := by
  induction r with
  | nil => exact ⟨by simp [Free],a⟩
  | step h u _ ih =>
    subst a
    obtain ⟨e,k⟩ := h.free u
    obtain ⟨p,q⟩ := ih k
    exact ⟨by simpa [Free,e] using p,q⟩

theorem Pos.choice (p : Pos ps x y) (e : Entry x) :
    (Blocked ps ∧ Ready1 y) ∨ (Free ps ∧ y = I) := by
  obtain ⟨l,m,n,u,w,g,j⟩ := p
  rcases u.first e with a|a
  · obtain ⟨d,k⟩ := w.active a
    rw [Ready.lock (Or.inr k) g] at g
    exact Or.inl ⟨d,pair1 g j⟩
  · obtain ⟨d,rfl⟩ := w.inactive a
    obtain ⟨_,rfl⟩ := g.pass live_mixed
    exact Or.inr ⟨d,(j.pass live_mixed).2⟩

theorem Neg.active (p : Neg ns A y) (e : Ends y finish) :
    Blocked ns ∧ finish = live := by
  obtain ⟨l,m,n,u,w,g,j⟩ := p
  obtain ⟨d,k⟩ := w.active u.active
  rw [Ready.lock (Or.inr k) g] at g
  exact ⟨d,capped g j e⟩

theorem Neg.inactive (p : Neg ns x.swap y) (q : Ready1 x) (e : Ends y finish) :
    Free ns ∧ finish = live := by
  obtain ⟨l,m,n,u,w,g,j⟩ := p
  obtain ⟨d,rfl⟩ := w.inactive (phase_change q u)
  obtain ⟨_,rfl⟩ := g.pass live_mixed
  rw [j.inactive] at e
  exact ⟨d,e.inactive⟩

/-- A folded variable with arbitrary many occurrences in either sign.
All forward threads are forced. Exactly one sign can transmit nonzero
hub ports, and each such hub preserves the color at its two ends. -/
theorem Row.sound (h : Row ps ns live finish) :
    finish = live ∧ ∃ value, Valid value ps ns := by
  obtain ⟨x,y,w,s,p,n,e⟩ := h
  rcases p.choice s.entry with ⟨block,rdy⟩|⟨free,rfl⟩
  · obtain ⟨free,he⟩ := n.inactive rdy e
    exact ⟨he,false,block,free⟩
  · obtain ⟨block,he⟩ := Neg.active (y := w) n e
    exact ⟨he,true,free,block⟩

/- Canonical colorings for the converse. -/
theorem Star.live {c} (n : c ≠ z) : Star c off c off :=
  .used c n (Or.inr rfl) ⟨Or.inl rfl,Or.inl rfl,Or.inl rfl⟩
    (Or.inr rfl) ⟨Or.inl rfl,Or.inl rfl,Or.inl rfl⟩
    (by rw [bit_one n]; rfl)

theorem g1A : G1 A A := ⟨Star.live (by decide),rfl,rfl⟩
theorem g2A : G2 A A := ⟨Star.live (by decide),rfl,rfl⟩
theorem g3A : G3 A A := ⟨Star.live (by decide),rfl,rfl⟩
theorem cA : Cap A A := ⟨Star.live (by decide),rfl,rfl,rfl⟩
theorem g1I : G1 I I := ⟨.pass rfl rfl rfl,rfl,rfl⟩
theorem g2I : G2 I I := ⟨.pass rfl rfl rfl,rfl,rfl⟩
theorem g3I : G3 I I := ⟨.pass rfl rfl rfl,rfl,rfl⟩
theorem cI : Cap I I := ⟨.pass rfl rfl rfl,rfl,rfl,rfl⟩
theorem uA : U A A := ⟨A,A,A,g3A,g1A,g3A,g2A⟩
theorem uI : U I I := ⟨I,I,I,g3I,g1I,g3I,g2I⟩

theorem Blocked.run (h : Blocked es) : Run es A A := by
  induction es with
  | nil => exact .nil A
  | cons e es ih =>
    have eq := h e List.mem_cons_self
    subst e
    exact .step ⟨.pass rfl rfl rfl,rfl⟩ uA
      (ih (fun a ha => h a (List.mem_cons_of_mem _ ha)))

theorem Free.run (h : Free es) : Run es I I := by
  induction es with
  | nil => exact .nil I
  | cons e es ih =>
    have eq := h e List.mem_cons_self
    have s : Star e.1 off e.2 off := by
      rw [eq]
      by_cases p : e.1 = z
      · exact .pass p p rfl
      · exact .live p
    exact .step (show H I I e from ⟨s,rfl⟩) uI (ih (fun a ha => h a (List.mem_cons_of_mem _ ha)))

theorem J.straight {c} (n : c ≠ z) : J c z c ∧ J z c c := by
  constructor
  · exact ⟨c,Or.inr rfl,Or.inl rfl,Or.inr rfl,fun _ => by rw [bit_one n]; rfl⟩
  · exact ⟨c,Or.inl rfl,Or.inr rfl,Or.inr rfl,fun _ => by rw [bit_one n]; rfl⟩

theorem endsA : Ends A live :=
  ⟨(J.straight (by decide : r ≠ z)).1,(J.straight (by decide : r ≠ z)).1,
    (J.straight (by decide : b ≠ z)).1⟩

theorem endsI : Ends I live :=
  ⟨(J.straight (by decide : r ≠ z)).2,(J.straight (by decide : r ≠ z)).2,
    (J.straight (by decide : b ≠ z)).2⟩

theorem Row.complete {truth} (h : Valid truth ps ns) : Row ps ns live live := by
  cases truth
  · change Blocked ps ∧ Free ns at h
    exact ⟨A,A,I,endsA,⟨A,A,A,uA,h.1.run,g3A,g1A⟩,⟨I,I,I,uI,h.2.run,g3I,cI⟩,endsI⟩
  · change Free ps ∧ Blocked ns at h
    exact ⟨I,I,A,endsI,⟨I,I,I,uI,h.1.run,g3I,g1I⟩,⟨A,A,A,uA,h.2.run,g3A,cA⟩,endsA⟩

end H3
