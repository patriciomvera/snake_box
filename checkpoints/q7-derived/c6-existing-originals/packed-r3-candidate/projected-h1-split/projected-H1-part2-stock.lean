import Lean

/- Direct consequences of the no-triangle fork hypotheses at five and
   six crossings. The final theorems specialize their fourth-port tests.
   No private replay modules or assumed exclusions. -/

namespace Wedge
def adjacent (p x: Nat): Bool:= [1,2,4,8,16,32].contains (p ^^^ x)
def odd6 (x: Nat): Bool :=
  ((List.range 6).countP x.testBit % 2 == 1)

abbrev Word (n : Nat) := Fin n → Bool
def FlipAt {n : Nat} (x y : Word n) (i : Fin n) : Prop :=
  x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
def wordAdj {n : Nat} (x y : Word n) : Prop := ∃ i, FlipAt x y i
def singleFlip (n x y : Nat) := (List.range n).any (fun i => x ^^^ (1 <<< i) == y)

def pack {n : Nat} (w : Word n) : Nat := (BitVec.ofBoolListLE (List.ofFn w)).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_lt {n : Nat} (w : Word n) : pack w < 2^n := by
  simpa only [pack,List.length_ofFn] using (BitVec.ofBoolListLE (List.ofFn w)).isLt

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_bit {n : Nat} (w : Word n) (i : Fin n) : (pack w).testBit i.val = w i := by
  change (BitVec.ofBoolListLE (List.ofFn w)).getLsbD i.val = w i
  rw [BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD,List.getD_getElem?]
  rw [dif_pos (by simp [i.isLt]),List.getElem_ofFn]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_injective {n : Nat} : Function.Injective (@pack n) := by
  intro a b he
  funext i
  rw [←pack_bit a i,←pack_bit b i,he]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem flip_pack {n : Nat} {a b : Word n} {i : Fin n} :
    FlipAt a b i ↔ pack a ^^^ 2^i.val = pack b := by
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.testBit_xor,Nat.testBit_two_pow]
    by_cases hk : k < n
    · let j : Fin n := ⟨k,hk⟩
      change ((pack a).testBit j.val ^^ decide (i.val=j.val)) = (pack b).testBit j.val
      rw [pack_bit a j,pack_bit b j]
      by_cases eq : i.val=j.val
      · have eql : i=j := Fin.ext eq
        subst j
        have ne := h.1
        cases ha : a i <;> cases hb : b i <;> simp_all
      · have ne : j≠i := fun e => eq (congrArg Fin.val e).symm
        simp [eq,h.2 j ne]
    · have le : 2^n ≤ 2^k := Nat.pow_le_pow_right (by decide) (by omega)
      have ha := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (pack_lt a) le)
      have hb := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (pack_lt b) le)
      have ne : i.val ≠ k := by have h := i.isLt; omega
      simp [ha,hb,ne]
  · intro he
    constructor
    · have e := congrArg (fun v : Nat => v.testBit i.val) he
      simp only [Nat.testBit_xor,Nat.testBit_two_pow,decide_true,pack_bit] at e
      intro same
      rw [same] at e
      cases b i <;> simp_all
    · intro j neq
      have ne : i.val≠j.val := fun h => neq (Fin.ext h.symm)
      have e := congrArg (fun v : Nat => v.testBit j.val) he
      simpa only [Nat.testBit_xor,Nat.testBit_two_pow,decide_eq_false ne,Bool.xor_false,pack_bit] using e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem packAdj {n : Nat} (a b : Word n) :
    singleFlip n (pack a) (pack b) = true ↔ wordAdj a b := by
  rw [singleFlip,List.any_eq_true]
  constructor
  · rintro ⟨j,mem,e⟩
    have h := List.mem_range.mp mem
    refine ⟨⟨j,h⟩,flip_pack.mpr ?_⟩
    simpa [Nat.shiftLeft_eq] using beq_iff_eq.mp e
  · rintro ⟨i,h⟩
    refine ⟨i.val,List.mem_range.mpr i.isLt,beq_iff_eq.mpr ?_⟩
    simpa [Nat.shiftLeft_eq] using flip_pack.mp h



abbrev Path := Fin 52 → Bool × Word 6
abbrev col (p : Path) (i : Fin 52) := pack (p i).2
abbrev Good (p : Path) := Function.Injective p ∧
  ∀ i j, (((p i).1 = (p j).1 ∧ wordAdj (p i).2 (p j).2) ∨
    ((p i).1 ≠ (p j).1 ∧ (p i).2 = (p j).2)) ↔ i.val+1=j.val ∨ j.val+1=i.val

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adj_pack (x y : Word 6) : adjacent (pack x) (pack y) ↔ wordAdj x y := by
  rw [← packAdj, adjacent, List.contains_iff_mem, singleFlip, List.any_eq_true]
  have h : [1,2,4,8,16,32] = (List.range 6).map (fun i => 1 <<< i : Nat → Nat) := by decide
  rw [h,List.mem_map]
  apply exists_congr
  intro i
  rw [beq_iff_eq]
  constructor
  · rintro ⟨m,e⟩
    exact ⟨m, by rw [e, ← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]⟩
  · rintro ⟨m,e⟩
    exact ⟨m, by rw [← e, ← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]⟩


def Double (p : Path) (x : Nat) := ∃ i j : Fin 52, i.val+1=j.val ∧
  col p i = x ∧ col p j = x ∧ (p i).1 ≠ (p j).1


def changes : Bool → List Bool → Nat
  | _, [] => 0
  | s, t :: xs => (if s = t then 0 else 1) + changes t xs

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem flip (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

def bit (x : Nat) := if odd6 x then 1 else 0
def tailSides (p : Path) (i : Fin 52) (n : Nat) (h : i.val+n=51) :=
  List.ofFn fun j : Fin n => (p ⟨i.val+j.val+1,by omega⟩).1
def Starts (p : Path) (x : Nat) (u : Nat) :=
  ∃ i j : Fin 52, u ≤ i.val ∧ i.val+1=j.val ∧ col p i=x ∧ col p j=x ∧ (p i).1 ≠ (p j).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem close {p : Path} (g : Good p) {i j : Fin 52} (eq : col p i = col p j) :
    i = j ∨ i.val+1=j.val ∨ j.val+1=i.val := by
  by_cases h : (p i).1 = (p j).1
  · exact .inl (g.1 (Prod.ext h (pack_injective eq)))
  exact .inr ((g.2 i j).mp (.inr ⟨h,pack_injective eq⟩))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem projectAux (p : Path) (g : Good p) (n : Nat) (i : Fin 52) (h : i.val+n=51) :
    ∃ w d : List Nat, w.Nodup ∧ d.Nodup ∧
      (∀ x, x ∈ w ↔ ∃ j : Fin 52, i.val ≤ j.val ∧ col p j = x) ∧
      (∀ x, x ∈ d ↔ Starts p x i.val) ∧
      d.length = changes (p i).1 (tailSides p i n h) ∧
      w.length + d.length = n+1 ∧
      2*w.countP odd6 + 1 = w.length + bit (col p i) + bit (col p 51) := by
  induction n generalizing i with
  | zero =>
    have e : i=51 := Fin.ext (by omega)
    subst i
    refine ⟨[col p 51],[],by simp,by simp,?_,?_,by simp [tailSides,changes],rfl,?_⟩
    · intro x
      simp only [List.mem_singleton]
      exact ⟨fun eq => ⟨51,Nat.le_refl _,eq.symm⟩,fun ⟨j,hj,c⟩ => c.symm.trans (congrArg (col p) (Fin.ext (by omega)))⟩
    · intro x
      simp only [List.not_mem_nil,false_iff]
      rintro ⟨a,b,ha,hb,_⟩
      omega
    · simp [bit]; split <;> omega
  | succ n ih =>
    let j : Fin 52 := ⟨i.val+1,by omega⟩
    have ij : i.val+1=j.val := rfl
    have hj : j.val+n=51 := by omega
    obtain ⟨w,d,nw,nd,mw,md,sz,len,bal⟩ := ih j hj
    have ts : tailSides p i (n+1) h = (p j).1 :: tailSides p j n hj := by
      unfold tailSides
      rw [List.ofFn_succ]
      congr 1
      apply congrArg List.ofFn
      funext a
      exact congrArg (fun l => (p l).1) (Fin.ext (by simp; omega))
    rw [ts, changes]
    have sm (x) : Starts p x i.val ↔
        (col p i=x ∧ col p j=x ∧ (p i).1 ≠ (p j).1) ∨ Starts p x j.val := by
      constructor
      · rintro ⟨a,b,ha,hb,r⟩
        by_cases e : i=a
        · have f : j=b := Fin.ext (by omega)
          exact .inl (e.symm ▸ f.symm ▸ r)
        exact .inr ⟨a,b,by omega,hb,r⟩
      · rintro (r|⟨a,b,ha,hb,r⟩)
        · exact ⟨i,j,Nat.le_refl _,ij,r⟩
        exact ⟨a,b,by omega,hb,r⟩
    have wm (x) : (∃ a : Fin 52, i.val ≤ a.val ∧ col p a=x) ↔ x=col p i ∨ x ∈ w := by
      rw [mw]
      constructor
      · rintro ⟨a,ha,rfl⟩
        by_cases e : a=i
        · exact .inl (congrArg _ e)
        exact .inr ⟨a,by omega,rfl⟩
      · rintro (rfl|⟨a,ha,rfl⟩)
        · exact ⟨i,Nat.le_refl _,rfl⟩
        exact ⟨a,by omega,rfl⟩
    rcases (g.2 i j).mpr (.inl ij) with ⟨s,a⟩|⟨s,a⟩
    · have f := flip (col p i) (col p j) (pack_lt (p i).2) ((adj_pack _ _).mpr a)
      have ne : col p i ≠ col p j := by intro e; rw [e] at f; simp at f
      refine ⟨col p i :: w,d,List.nodup_cons.mpr ⟨?_,nw⟩,nd,fun x => List.mem_cons.trans (wm x).symm,?_,by simp [s,sz],by simp; omega,?_⟩
      · rw [mw]
        rintro ⟨b,hb,e⟩
        have := close g e
        exact ne (e.symm.trans (congrArg _ (Fin.ext (by omega))))
      · intro x
        simp [sm,s,md]
      · simp only [List.countP_cons,List.length_cons,bit] at bal ⊢
        cases u : odd6 (col p i) <;> cases v : odd6 (col p j) <;> simp [u,v] at f bal ⊢ <;> omega
    · have eq : col p i = col p j := congrArg pack a
      refine ⟨w,col p i :: d,nw,List.nodup_cons.mpr ⟨?_,nd⟩,?_,?_,by simp [s,sz,Nat.add_comm],by simp; omega,by rwa [eq]⟩
      · rw [md]
        rintro ⟨a,b,ha,hb,_,e,_⟩
        have := close g e
        omega
      · intro x
        rw [wm]
        exact ⟨Or.inr,fun z => z.elim (fun ex => (mw x).mpr ⟨j,Nat.le_refl _,eq.symm.trans ex.symm⟩) id⟩
      · intro x
        simp [sm,eq,s,md,eq_comm]

structure Sheet (p : Path) (k : Nat) (w d : List Nat) : Prop where
  good : Good p
  nd : w.Nodup
  distinct : d.Nodup
  seen : ∀ x, x ∈ w ↔ ∃ j, col p j = x
  ports : ∀ x, x ∈ d ↔ Double p x
  size : d.length = k
  area : w.length + k = 52
  balance : 2*w.countP odd6 + 1 = w.length + bit (col p 0) + bit (col p 51)


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem projection (p : Path) (ord : Good p) :
    ∃ w d, Sheet p (changes (p 0).1 (tailSides p 0 51 rfl)) w d := by
  obtain ⟨w,d,nw,nd,mw,md,sz,len,bal⟩ := projectAux p ord 51 0 rfl
  refine ⟨w,d,ord,nw,nd,?_,?_,sz,by omega,bal⟩
  · simp [mw]
  · simp [md,Starts,Double]

variable {p : Path} {k : Nat} {w d : List Nat}
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Sheet.bound (h : Sheet p k w d) : ∀ x ∈ w, x < 64 := by
  intro x hx
  obtain ⟨i,rfl⟩ := (h.seen x).mp hx
  exact pack_lt _
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Sheet.degree (h : Sheet p k w d) (x : Nat) (hx : x ∈ d) :
    w.countP (adjacent x) ≤ 2 := by
  have dbl := (h.ports x).mp hx
  obtain ⟨i,j,ij,ci,cj,ne⟩ := dbl
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(j.val+1)%52,by omega⟩
  rw [List.countP_eq_length_filter]
  suffices sub : w.filter (adjacent x) ⊆ [col p l,col p r] from
    (h.nd.sublist List.filter_sublist).length_le_of_subset sub
  intro y mem
  obtain ⟨m,a⟩ := List.mem_filter.mp mem
  obtain ⟨v,rfl⟩ := (h.seen y).mp m
  have sep : col p v ≠ x := by
    intro eq
    rw [eq,adjacent,Nat.xor_self] at a
    contradiction
  have vi : v ≠ i := fun e => sep (e ▸ ci)
  have vj : v ≠ j := fun e => sep (e ▸ cj)
  have close : ∀ u, col p u = x → (p u).1 = (p v).1 →
      u.val+1=v.val ∨ v.val+1=u.val := by
    intro u c s
    rw [← c] at a
    exact (h.good.2 u v).mp (Or.inl ⟨s,(adj_pack _ _).mp a⟩)
  by_cases si : (p i).1 = (p v).1
  · have := close i ci si
    have eq : v = l := Fin.ext (by simp [l]; omega)
    exact List.mem_cons.mpr (Or.inl (congrArg (col p) eq))
  · have sj : (p j).1 = (p v).1 := by
      cases e : (p i).1 <;> cases f : (p j).1 <;> cases g : (p v).1 <;> simp_all
    have := close j cj sj
    have eq : v = r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show j.val+1<52 by omega)]; omega)
    simp [eq]


def cube := List.range 64
def emptyCols (w : List Nat) := cube.filter fun x => !w.contains x
def shade (b : Bool) (x : Nat) := odd6 x == b
variable {p : Path} {k : Nat} {w d : List Nat}
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem partition (s w : List Nat) (p : Nat → Bool) :
    (s.filter w.contains).countP p + (s.filter (fun x => !w.contains x)).countP p =
      s.countP p := by
  induction s with
  | nil => simp
  | cons x xs ih =>
    cases e : w.contains x <;> simp only [List.filter_cons, e, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.countP_cons] <;> omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem subsetCount (s w : List Nat) (p : Nat → Bool) (ns : s.Nodup) :
    (s.filter w.contains).countP p ≤ w.countP p := by
  simp only [List.countP_eq_length_filter]
  apply List.Nodup.length_le_of_subset
    ((ns.sublist List.filter_sublist).sublist List.filter_sublist)
  intro x hx
  simp only [List.mem_filter, List.contains_iff_mem] at hx ⊢
  exact ⟨hx.1.2,hx.2⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Sheet.split (h : Sheet p k w d) (f : Nat → Bool) :
    w.countP f + (emptyCols w).countP f = cube.countP f := by
  have a := partition cube w f
  have eq : (cube.filter w.contains).countP f = w.countP f := by
    apply Nat.le_antisymm (subsetCount cube w f List.nodup_range)
    simp only [List.countP_eq_length_filter]
    apply List.Nodup.length_le_of_subset (h.nd.sublist List.filter_sublist)
    intro x hx
    simp only [cube,List.mem_filter,List.contains_iff_mem,List.mem_range] at hx ⊢
    exact ⟨⟨h.bound x hx.1,hx.1⟩,hx.2⟩
  rwa [eq] at a

def cap (k : Nat) := (13+k)/2
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Sheet.capacity (h : Sheet p k w d) :
    (emptyCols w).length = 12+k ∧
    ∀ b, (12+k)/2 ≤ (emptyCols w).countP (shade b) ∧
         (emptyCols w).countP (shade b) ≤ cap k := by
  have ar := h.area
  have a := h.split (fun _ => true)
  have t (l : List Nat) : l.countP (fun _ => true) = l.length := by
    induction l <;> simp_all only [List.countP_cons, List.length_cons, ↓reduceIte, List.countP_nil,List.length_nil]
  rw [t,t,t,show cube.length = 64 by rfl] at a
  have b := h.split odd6
  rw [show cube.countP odd6 = 32 by decide] at b
  have c := h.balance
  have e (x) : bit x ≤ 1 := by unfold bit; split <;> decide
  have e0 := e (col p 0)
  have e1 := e (col p 51)
  have comp (l : List Nat) : l.countP (shade false) + l.countP odd6 = l.length := by
    induction l with
    | nil => rfl
    | cons x l ih => cases hx : odd6 x <;> simp [shade,hx] at * <;> omega
  refine ⟨by omega,?_⟩
  intro z
  have := comp (emptyCols w)
  unfold cap
  cases z
  · omega
  · rw [show shade true = odd6 by funext x; simp [shade]]
    omega

def near (s : List Nat) (x : Nat) := s.any fun y => adjacent y x

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Sheet.union (h : Sheet p k w d) (s : List Nat) (sub : s ⊆ d) :
    w.countP (near s) ≤ 2*s.length := by
  induction s with
  | nil => simp [near]
  | cons y s ih =>
    have add (l : List Nat) : l.countP (near (y::s)) ≤ l.countP (adjacent y) + l.countP (near s) := by
      induction l with
      | nil => simp
      | cons x l il =>
        simp only [List.countP_cons,show near (y::s) x = (adjacent y x || near s x) by simp [near]]
        cases adjacent y x <;> cases near s x <;> simp <;> omega
    have := add w
    have u := ih (fun x hx => sub (by simp [hx]))
    have v := h.degree y (sub (by simp))
    rw [List.length_cons]
    omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Sheet.cut (h : Sheet p k w d) (s : List Nat) (sub : s ⊆ d)
    (b : Bool) (mono : ∀ y ∈ s, odd6 y = b) :
    cube.countP (near s) ≤ 2*s.length + cap k := by
  have a := h.split (near s)
  have c := (h.capacity.2 (!b)).2
  have u := h.union s sub
  have m : (emptyCols w).countP (near s) ≤ (emptyCols w).countP (shade (!b)) := by
    simp only [List.countP_eq_length_filter]
    apply List.Nodup.length_le_of_subset
      ((List.nodup_range.sublist (show List.Sublist (emptyCols w) cube from List.filter_sublist)).sublist List.filter_sublist)
    intro x hx
    obtain ⟨hx,ex⟩ := List.mem_filter.mp hx
    obtain ⟨y,hy,ad⟩ := List.any_eq_true.mp ex
    obtain ⟨i,j,_,e,_⟩ := (h.ports y).mp (sub hy)
    have lt : y<64 := e ▸ (show col p i < 64 from pack_lt _)
    have f := flip y x lt ad
    rw [mono y hy] at f
    exact List.mem_filter.mpr ⟨hx,by cases b <;> cases z : odd6 x <;> simp [shade,z] at *⟩
  omega

end Wedge

namespace Wedge

set_option maxHeartbeats 1000000 in
theorem six (a : Nat) (ha : a < 64) : cube.countP (adjacent a) = 6 := by
  have uniform : ∀ x : Fin 64, cube.countP (adjacent x.val) = 6 := by decide
  exact uniform ⟨a,ha⟩

-- Translate by a. Only the nonzero displacement of the two centers matters.
theorem two (a b : Nat) (ha : a < 64) (hb : b < 64) (ab : a ≠ b) :
    cube.countP (fun x => adjacent a x && adjacent b x) ≤ 2 := by
  let axes : List Nat := [1,2,4,8,16,32]
  have small : ∀ d : Fin 64, d.val ≠ 0 → (axes.filter (adjacent d.val)).length ≤ 2 := by
    decide
  have nz : b ^^^ a ≠ 0 := by
    intro h
    apply ab
    have t := congrArg (fun z => b ^^^ z) h
    simpa only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor, Nat.xor_zero] using t
  have lt : b ^^^ a < 64 := Nat.xor_lt_two_pow (n := 6) hb ha
  rw [List.countP_eq_length_filter]
  let candidates := (axes.filter (adjacent (b ^^^ a))).map (fun i => a ^^^ i)
  have bound : candidates.length ≤ 2 := by
    unfold candidates
    rw [List.length_map]
    exact small ⟨_,lt⟩ nz
  refine Nat.le_trans ((List.nodup_range.sublist List.filter_sublist).length_le_of_subset ?_) bound
  intro x h
  obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp (List.mem_filter.mp h).2
  refine List.mem_map.mpr ⟨a ^^^ x,List.mem_filter.mpr ⟨List.contains_iff_mem.mp h₁,?_⟩,?_⟩
  · rw [adjacent,Nat.xor_assoc,← Nat.xor_assoc a,Nat.xor_self,Nat.zero_xor]
    exact h₂
  · rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]

theorem triple (d : List Nat) (nd : d.Nodup) (sz : 5 ≤ d.length) (c : Nat → Bool) :
    ∃ a b z, a ∈ d ∧ b ∈ d ∧ z ∈ d ∧ a ≠ b ∧ a ≠ z ∧ b ≠ z ∧ c a = c b ∧ c a = c z := by
  have split (xs : List Nat) :
      (xs.filter c).length + (xs.filter (fun x => !c x)).length = xs.length := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      cases h : c x <;> simp [h] <;> omega
  have large : ∃ t : Bool, 3 ≤ (d.filter (fun x => c x == t)).length := by
    by_cases h : 3 ≤ (d.filter c).length
    · exact ⟨true, by simpa using h⟩
    · have h' : 3 ≤ (d.filter (fun x => !c x)).length := by
        have := split d
        omega
      exact ⟨false, by simpa using h'⟩
  obtain ⟨t,ht⟩ := large
  have hn : (d.filter (fun x => c x == t)).Nodup := nd.filter (fun x => c x == t)
  have hm (a : Nat) (h : a ∈ d.filter (fun x => c x == t)) : a ∈ d ∧ c a = t :=
    ⟨(List.mem_filter.mp h).1, eq_of_beq (List.mem_filter.mp h).2⟩
  generalize d.filter (fun x => c x == t) = xs at ht hn hm
  revert ht hn hm
  match xs with
  | a :: b :: z :: _ =>
    intro _ hn hm
    have ha := hm a (by simp)
    have hb := hm b (by simp)
    have hz := hm z (by simp)
    simp only [List.nodup_cons, List.mem_cons, not_or] at hn
    exact ⟨a, b, z, ha.1, hb.1, hz.1, hn.1.1, hn.1.2.1, hn.2.1.1,
      ha.2.trans hb.2.symm, ha.2.trans hz.2.symm⟩
  | [] | [_] | [_, _] => simp


def overlap (a b : Nat) := cube.countP (fun x => adjacent a x && adjacent b x)

-- The first two terms of inclusion-exclusion suffice, even if a column
-- neighbors all three ports.
theorem coverBound (a b c : Nat) :
    cube.countP (adjacent a) + cube.countP (adjacent b) + cube.countP (adjacent c) ≤
    cube.countP (near [a,b,c]) + overlap a b + overlap a c + overlap b c := by
  unfold overlap
  generalize cube = l
  induction l with
  | nil => simp
  | cons x xs ih =>
    have eq : near [a,b,c] x = (adjacent a x || adjacent b x || adjacent c x) := by
      simp [near,Bool.or_assoc]
    simp only [List.countP_cons,eq]
    cases adjacent a x <;> cases adjacent b x <;> cases adjacent c x <;> simp <;> omega

theorem recover (x : Nat) (hx : x < 64) : ∃ u : Word 6, pack u = x := by
  have all : ∀ y : Fin 64, pack (fun i : Fin 6 => y.val.testBit i.val) = y.val := by decide
  exact ⟨_,all ⟨x,hx⟩⟩

def Port (p : Path) (u : Word 6) : Prop :=
  ∃ i j, (p i).1 ≠ (p j).1 ∧ (p i).2 = u ∧ (p j).2 = u
def Near (u v : Word 6) : Prop := u ≠ v ∧ ∃ x, wordAdj u x ∧ wordAdj v x
def Fork (p : Path) : Prop :=
  ∃ u v w, Port p u ∧ Port p v ∧ Port p w ∧ Near u v ∧ Near u w ∧ v ≠ w

theorem liftNear (u v : Word 6) (a b : Nat) (hu : pack u = a) (hv : pack v = b)
    (ab : a ≠ b) (pos : 0 < overlap a b) : Near u v := by
  refine ⟨fun e => ab (hu.symm.trans ((congrArg pack e).trans hv)), ?_⟩
  rw [overlap,List.countP_eq_length_filter] at pos
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos pos)
  obtain ⟨mem,ex⟩ := List.mem_filter.mp hx
  obtain ⟨z,ez⟩ := recover x (List.mem_range.mp mem)
  obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp ex
  exact ⟨z,(adj_pack _ _).mp (by rw [hu,ez]; exact ha),
           (adj_pack _ _).mp (by rw [hv,ez]; exact hb)⟩

variable {p : Path} {k : Nat} {w d : List Nat}
theorem Sheet.port (h : Sheet p k w d) (a : Nat) (ha : a ∈ d) :
    ∃ u, Port p u ∧ pack u = a := by
  obtain ⟨i,j,_,u,v,neq⟩ := (h.ports a).mp ha
  exact ⟨(p i).2,⟨i,j,neq,rfl,pack_injective (v.trans u.symm)⟩,u⟩

theorem Near.symm {u v} (h : Near u v) : Near v u := by
  obtain ⟨ne,x,hx,hy⟩ := h
  exact ⟨ne.symm,x,hy,hx⟩


end Wedge
namespace Wedge

def jumps : List Bool → Nat
  | [] => 0
  | x :: xs => changes x xs

theorem skipRun (b : Bool) (n : Nat) (xs : List Bool) :
    changes b (List.replicate n b ++ xs) = changes b xs := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ,changes,ih]

theorem stepRun (b t : Bool) (n : Nat) (xs : List Bool) :
    changes b (List.replicate (n+1) t ++ xs) =
    (if b = t then 0 else 1) + changes t xs := by
  rw [List.replicate_succ,List.cons_append,changes,skipRun]

theorem lastRun (b t : Bool) (n : Nat) :
    changes b (List.replicate (n+1) t) = (if b = t then 0 else 1) := by
  simpa only [List.append_nil,changes,Nat.add_zero] using stepRun b t n []

theorem jumpsRun (b : Bool) (n : Nat) (xs : List Bool) :
    jumps (List.replicate (n+1) b ++ xs) = changes b xs := by
  rw [List.replicate_succ,List.cons_append,jumps,skipRun]


end Wedge
namespace Wedge

def Carries (s : Fin 52 → Bool) (q : Fin 52 → Word 6) (n : Nat) :=
  ∃ i j, s i ≠ s j ∧ q i = (fun h => n.testBit h.val) ∧ q j = (fun h => n.testBit h.val)

theorem Carries.port {s : Fin 52 → Bool} {q : Fin 52 → Word 6} {k n : Nat}
    {w d : List Nat} (h : Carries s q n) (lt : n < 64)
    (sh : Sheet (fun i => (s i,q i)) k w d) : n ∈ d := by
  obtain ⟨i,j,ne,u,v⟩ := h
  have tab : ∀ x : Fin 64, pack (fun h : Fin 6 => x.val.testBit h.val) = x.val := by decide
  have eq := tab ⟨n,lt⟩
  have a : pack (q i) = n := (congrArg pack u).trans eq
  have b : pack (q j) = n := (congrArg pack v).trans eq
  apply (sh.ports n).mpr
  rcases (sh.good.2 i j).mp (Or.inr ⟨ne,u.trans v.symm⟩) with e|e
  · exact ⟨i,j,e,a,b,ne⟩
  · exact ⟨j,i,e,b,a,Ne.symm ne⟩

set_option maxHeartbeats 3000000 in
theorem narrowed (s : Fin 52 → Bool) (q : Fin 52 → Word 6)
    (inj : ∀ i j, s i = s j → q i = q j → i = j)
    (adj : ∀ i j, ((s i = s j ∧ wordAdj (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔
      i.val+1=j.val ∨ j.val+1=i.val)
    (count : jumps (List.ofFn s) ≤ 6)
    (p0 : Carries s q 0) (p12 : Carries s q 12) (p48 : Carries s q 48)
    (n : Nat) (hn : n ∈ [3,15,23,29,63]) (pn : Carries s q n) : False := by
  let p : Path := fun i => (s i, q i)
  have g : Good p := ⟨fun i j e => inj i j (congrArg Prod.fst e) (congrArg Prod.snd e),adj⟩
  obtain ⟨w,d,h⟩ := projection p g
  have eq : jumps (List.ofFn s) = changes (p 0).1 (tailSides p 0 51 rfl) := by
    rw [List.ofFn_succ,jumps]
    apply congrArg (changes (s 0))
    unfold tailSides
    apply congrArg List.ofFn
    funext i
    apply congrArg s
    exact Fin.ext (by simp)
  rw [eq] at count
  have facts : n < 64 ∧ odd6 n = false ∧ 18 ≤ cube.countP (near [0,12,48,n]) := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl|rfl|rfl|rfl <;> decide
  have sub : [0,12,48,n] ⊆ d := by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl
    · exact p0.port (by decide) h
    · exact p12.port (by decide) h
    · exact p48.port (by decide) h
    · exact pn.port facts.1 h
  have u := h.cut [0,12,48,n] sub false (by
    intro y hy
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl|rfl|rfl|rfl
    · decide
    · decide
    · decide
    · exact facts.2.1)
  simp only [List.length_cons,List.length_nil,cap] at u
  omega

def Triangle (p : Path) : Prop :=
  ∃ u v z, Port p u ∧ Port p v ∧ Port p z ∧ Near u v ∧ Near u z ∧ Near v z

def square : List Nat := [0,12,48,60]

def outer : List Nat := [7,11,19,31,35,47,55,59,21,22,25,26,37,38,41,42]

theorem separate (s : Fin 52 → Bool) (q : Fin 52 → (Fin 6 → Bool))
    (rel : ∀ i j, ((s i=s j ∧ (∃ a, (q i) a ≠ (q j) a ∧ ∀ b, b ≠ a → (q i) b = (q j) b)) ∨ (s i ≠ s j ∧ q i=q j)) ↔
      i.val+1=j.val ∨ j.val+1=i.val)
    (x y : (Fin 6 → Bool))
    (px : ∃ i j, s i ≠ s j ∧ q i=x ∧ q j=x)
    (py : ∃ i j, s i ≠ s j ∧ q i=y ∧ q j=y) : ¬ (∃ i, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j) := by
  intro e
  have both (z : (Fin 6 → Bool)) (h : ∃ i j, s i ≠ s j ∧ q i=z ∧ q j=z) (b : Bool) :
      ∃ i, s i=b ∧ q i=z := by
    obtain ⟨i,j,ne,a,c⟩ := h
    by_cases eq : s i=b
    · exact ⟨i,eq,a⟩
    exact ⟨j,by cases g : s i <;> cases f : s j <;> cases b <;> simp_all,c⟩
  obtain ⟨i,si,ix⟩ := both x px false
  obtain ⟨j,sj,jx⟩ := both x px true
  obtain ⟨l,sl,ly⟩ := both y py false
  obtain ⟨m,sm,my⟩ := both y py true
  have ij := (rel i j).mp (.inr ⟨by simp [si,sj],ix.trans jx.symm⟩)
  have lm := (rel l m).mp (.inr ⟨by simp [sl,sm],ly.trans my.symm⟩)
  have il := (rel i l).mp (.inl ⟨si.trans sl.symm,by rwa [ix,ly]⟩)
  have jm := (rel j m).mp (.inl ⟨sj.trans sm.symm,by rwa [jx,my]⟩)
  have im : i ≠ m := by rintro rfl; simp [si] at sm
  have jl : j ≠ l := by rintro rfl; simp [sj] at sl
  omega

variable {p : Path} {k : Nat} {w d : List Nat}
theorem Sheet.noThird (h : Sheet p k w d) (nt : ¬Triangle p)
    {a b x : Nat} (ha : a ∈ d) (hb : b ∈ d) (hx : x ∈ d)
    (ab : a ≠ b) (ax : x ≠ a) (bx : x ≠ b)
    (pos : 0 < overlap a b) : overlap a x = 0 ∨ overlap b x = 0 := by
  obtain ⟨u,pu,hu⟩ := h.port a ha
  obtain ⟨v,pv,hv⟩ := h.port b hb
  obtain ⟨z,pz,hz⟩ := h.port x hx
  apply Classical.byContradiction; intro no
  exact nt ⟨u,v,z,pu,pv,pz,liftNear _ _ _ _ hu hv ab pos,
    liftNear _ _ _ _ hu hz ax.symm (by omega),liftNear _ _ _ _ hv hz bx.symm (by omega)⟩

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem squareData : ∀ t : Fin 64, t.val ∉ square → near square t.val = false →
    (overlap 0 t.val = 0 ∨ overlap 12 t.val = 0) →
    (overlap 0 t.val = 0 ∨ overlap 48 t.val = 0) →
    (overlap 60 t.val = 0 ∨ overlap 12 t.val = 0) →
    (overlap 60 t.val = 0 ∨ overlap 48 t.val = 0) →
    t.val ∈ outer ∨ (odd6 t.val = false ∧ 20 ≤ cube.countP (near [0,12,48,60,t.val])) := by decide

set_option maxHeartbeats 2000000 in
theorem Sheet.squareOuter (h : Sheet p k w d) (hi : k ≤ 6) (nt : ¬Triangle p)
    (sub : square ⊆ d) (x : Nat) (hx : x ∈ d) (nx : x ∉ square) : x ∈ outer := by
  obtain ⟨z,pz,hz⟩ := h.port x hx
  have lt : x < 64 := hz ▸ (show pack z < 64 from pack_lt _)
  have notAdj : near square x = false := by
    apply Classical.byContradiction; intro bad
    obtain ⟨a,ha,adj⟩ := List.any_eq_true.mp (show near square x = true from by cases t : near square x <;> simp [t] at bad ⊢)
    obtain ⟨u,pu,hu⟩ := h.port a (sub ha)
    exact separate (fun i => (p i).1) (fun i => (p i).2) h.good.2 u z pu pz
      ((adj_pack _ _).mp (by rw [hu,hz]; exact adj))
  have noThird (a b : Nat) (as : a ∈ square) (bs : b ∈ square)
      (ne : a ≠ b) (pos : 0 < overlap a b) :=
    h.noThird nt (sub as) (sub bs) hx ne (fun e => nx (e.symm ▸ as))
      (fun e => nx (e.symm ▸ bs)) pos
  rcases squareData ⟨x,lt⟩ nx notAdj
    (noThird 0 12 (by decide) (by decide) (by decide) (by decide))
    (noThird 0 48 (by decide) (by decide) (by decide) (by decide))
    (noThird 60 12 (by decide) (by decide) (by decide) (by decide))
    (noThird 60 48 (by decide) (by decide) (by decide) (by decide)) with fine|⟨mono,large⟩
  · exact fine
  have subs : [0,12,48,60,x] ⊆ d := by
    intro y hy
    by_cases e : y = x
    · exact e.symm ▸ hx
    · exact sub (by simpa [square,e] using hy)
  have u := h.cut [0,12,48,60,x] subs false (by
    intro y hy
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl|rfl|rfl|rfl|rfl
    · decide
    · decide
    · decide
    · decide
    · exact mono)
  change 20 ≤ cube.countP (near [0,12,48,60,x]) at large
  simp only [List.length_cons,List.length_nil,cap] at u
  omega

def fringe (x : Nat) : Bool := [1,2,13,14,49,50,61,62].contains x
def common (x : Nat) : Bool := [4,8,16,32,28,44,52,56].contains x
def farOdd (x : Nat) : Bool := outer.contains x
def wt (f : Nat → Bool) (x : Nat) := if f x then 1 else 0

set_option maxHeartbeats 5000000 in
theorem squareCounts (l : List Nat) (bd : ∀ x ∈ l, x < 64) :
    l.countP fringe + l.countP common + l.countP farOdd = l.countP odd6 ∧
    l.countP fringe + 2*l.countP common =
      l.countP (adjacent 0) + l.countP (adjacent 12) +
      l.countP (adjacent 48) + l.countP (adjacent 60) := by
  have tab : ∀ x : Fin 64,
      wt fringe x.val + wt common x.val + wt farOdd x.val = wt odd6 x.val ∧
      wt fringe x.val + 2*wt common x.val =
        wt (adjacent 0) x.val + wt (adjacent 12) x.val +
        wt (adjacent 48) x.val + wt (adjacent 60) x.val := by decide
  induction l with
  | nil => decide
  | cons x xs ih =>
    have a := ih (by intro y hy; exact bd y (by simp [hy]))
    -- Identify the bounded entry with the head of this list.
    have t := tab ⟨x,bd x (by simp)⟩
    dsimp only at t
    have row (f : Nat → Bool) : (x :: xs).countP f = xs.countP f + wt f x := by
      cases h : f x <;> simp [wt,h]
    simp only [row]
    omega

set_option maxHeartbeats 2000000 in
theorem Sheet.saturation (h : Sheet p k w d) (hi : k ≤ 6) (sub : square ⊆ d) :
    6 ≤ w.countP fringe ∧ w.countP common ≤ 1 ∧ 15 ≤ w.countP farOdd ∧
    (24 ≤ w.countP odd6 → w.countP fringe = 8 ∧ w.countP common = 0 ∧ w.countP farOdd = 16) := by
  have o := h.split odd6
  have c := (h.capacity.2 true).2
  rw [show shade true = odd6 by funext x; simp [shade]] at c
  rw [show cube.countP odd6 = 32 by decide] at o
  unfold cap at c
  have outerSize := h.split farOdd
  rw [show cube.countP farOdd = 16 by decide] at outerSize
  have sums := squareCounts w h.bound
  have a := h.degree 0 (sub (by decide))
  have b := h.degree 12 (sub (by decide))
  have c12 := h.degree 48 (sub (by decide))
  have d12 := h.degree 60 (sub (by decide))
  omega

theorem flipInj (a b c : Bool) : (a != b) = (a != c) ↔ b = c := by
  cases a <;> cases b <;> cases c <;> decide

theorem isometry (u : (Fin 6 → Bool)) (r t : Fin 6 → Fin 6)
    (back : ∀ i, t (r i) = i) (forth : ∀ i, r (t i) = i) :
    let edge := fun x y : (Fin 6 → Bool) => (∃ i, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j)
    let f := fun x : (Fin 6 → Bool) => fun j => u (r j) != x (r j)
    (∀ x y, f x = f y ↔ x=y) ∧ (∀ x y, edge (f x) (f y) ↔ edge x y) := by
  intro edge f
  have bit (x y : (Fin 6 → Bool)) (i : Fin 6) : f x i = f y i ↔ x (r i) = y (r i) := flipInj _ _ _
  constructor
  · intro x y
    refine ⟨fun e => ?_,congrArg f⟩
    funext j
    simpa only [forth] using (bit x y (t j)).mp (congrFun e _)
  intro x y
  constructor
  · rintro ⟨i,d,e⟩
    refine ⟨r i,fun same => d ((bit x y i).mpr same),fun j ji => ?_⟩
    have ne : t j ≠ i := fun eq => ji ((forth j).symm.trans (congrArg r eq))
    simpa only [forth] using (bit x y _).mp (e (t j) ne)
  · rintro ⟨i,d,e⟩
    refine ⟨t i,?_, fun j ji => (bit x y _).mpr (e _ ?_)⟩
    · intro same
      apply d
      simpa only [forth] using (bit x y _).mp same
    exact fun eq => ji ((back j).symm.trans (congrArg t eq))

theorem transport (s : Fin 52 → Bool) (q : Fin 52 → (Fin 6 → Bool))
    (inj : ∀ i j, s i=s j → q i=q j → i=j)
    (rel : ∀ i j, ((s i=s j ∧ (∃ a, (q i) a ≠ (q j) a ∧ ∀ b, b ≠ a → (q i) b = (q j) b)) ∨ (s i ≠ s j ∧ q i=q j)) ↔
      i.val+1=j.val ∨ j.val+1=i.val)
    (u : (Fin 6 → Bool)) (r t : Fin 6 → Fin 6)
    (back : ∀ i, t (r i) = i) (forth : ∀ i, r (t i)=i) :
    let edge := fun x y : (Fin 6 → Bool) => (∃ i, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j)
    let f := fun x : (Fin 6 → Bool) => fun j => u (r j) != x (r j)
    let p := fun i => f (q i)
    let port := fun (z : Fin 52 → (Fin 6 → Bool)) (x : (Fin 6 → Bool)) => ∃ i j, s i ≠ s j ∧ z i=x ∧ z j=x
    let near := fun x y : (Fin 6 → Bool) => x ≠ y ∧ ∃ z, edge x z ∧ edge y z
    let triangle := fun z => ∃ x y w, port z x ∧ port z y ∧ port z w ∧
      near x y ∧ near x w ∧ near y w
    (∀ i j, s i=s j → p i=p j → i=j) ∧
    (∀ i j, ((s i=s j ∧ edge (p i) (p j)) ∨ (s i ≠ s j ∧ p i=p j)) ↔
      i.val+1=j.val ∨ j.val+1=i.val) ∧
    (∀ x, port q x → port p (f x)) ∧ (¬triangle q → ¬triangle p) := by
  intro edge f p port near tri
  obtain ⟨iso,adj⟩ := isometry u r t back forth
  have eq (x y) : f x=f y ↔ x=y := iso _ _
  have ed (x y) : edge (f x) (f y) ↔ edge x y := adj _ _
  refine ⟨fun i j z e => inj i j z ((eq _ _).mp e),?_,?_,?_⟩
  · intro i j
    unfold p
    rw [eq,ed]
    exact rel i j
  · rintro x ⟨i,j,d,e,g⟩
    exact ⟨i,j,d,congrArg f e,congrArg f g⟩
  · intro nt h
    have surj (x : (Fin 6 → Bool)) : ∃ y, f y=x := by
      refine ⟨fun i => u i != x (t i),?_⟩
      funext j
      simp only [f,back]
      cases u (r j) <;> cases x j <;> rfl
    have lift (x) (hp : port p (f x)) : port q x := by
      obtain ⟨i,j,d,e,g⟩ := hp
      exact ⟨i,j,d,(eq _ _).mp e,(eq _ _).mp g⟩
    have liftEdge (x y) (h : near (f x) (f y)) : near x y := by
      obtain ⟨ne,z,a,b⟩ := h
      obtain ⟨z,rfl⟩ := surj z
      exact ⟨fun e => ne (congrArg f e),z,(ed _ _).mp a,(ed _ _).mp b⟩
    obtain ⟨a,b,c,x,y,z,h1,h2,h3⟩ := h
    obtain ⟨a,rfl⟩ := surj a
    obtain ⟨b,rfl⟩ := surj b
    obtain ⟨c,rfl⟩ := surj c
    exact nt ⟨a,b,c,lift _ x,lift _ y,lift _ z,liftEdge _ _ h1,liftEdge _ _ h2,liftEdge _ _ h3⟩

-- The stabilizer of the four even ports has two types of extra port.
-- A translation by a corner and a swap of coordinate pairs, or of the
-- first two coordinates, suffice to send these types to 31 and 21.
def bits (n : Nat) : Word 6 := fun i => n.testBit i.val
def pairSwap (x : Nat) := [7,11,55,59].contains x
def lowSwap (x : Nat) := [22,26,38,42].contains x
def destination (x : Nat) := if [7,11,19,31,35,47,55,59].contains x then 31 else 21
def trans (x : Nat) := x ^^^ (if pairSwap x then 55 else if lowSwap x then 22 else destination x)
def perm (x : Nat) (i : Fin 6) : Fin 6 :=
  if pairSwap x then ([0,1,4,5,2,3] : List (Fin 6))[i.val]'(by simp)
  else if lowSwap x then ([1,0,2,3,4,5] : List (Fin 6))[i.val]'(by simp)
  else i
def action (x : Nat) (z : Word 6) := fun i => bits (trans x) (perm x i) != z (perm x i)
def pre (x y : Nat) := trans x ^^^ (if pairSwap x then if y=12 then 48 else if y=48 then 12 else y else y)

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
theorem data : ∀ x : Fin 64, x.val ∈ outer →
    let n := x.val
    (∀ i, perm n (perm n i) = i) ∧
    (∀ y ∈ square, pre n y ∈ square ∧ ∀ i, action n (bits (pre n y)) i = bits y i) ∧
    destination n ∈ [21,31] ∧ (∀ i, action n (bits n) i = bits (destination n) i) := by decide

def Normal (s : Fin 52 → Bool) :=
  ∃ (q : Fin 52 → Word 6) (y : Nat),
      Good (fun i => (s i,q i)) ∧ ¬Triangle (fun i => (s i,q i)) ∧
      (∀ a ∈ square, Carries s q a) ∧ y ∈ [21,31] ∧ Carries s q y

set_option maxHeartbeats 4000000 in
theorem normalized (s : Fin 52 → Bool) (q : Fin 52 → Word 6)
    (inj : ∀ i j, s i = s j → q i = q j → i = j)
    (adj : ∀ i j, ((s i = s j ∧ wordAdj (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔
      i.val+1=j.val ∨ j.val+1=i.val)
    (count : 5 ≤ jumps (List.ofFn s) ∧ jumps (List.ofFn s) ≤ 6)
    (nt : ¬Triangle (fun i => (s i,q i)))
    (p0 : Carries s q 0) (p12 : Carries s q 12) (p48 : Carries s q 48)
    (p60 : Carries s q 60) : Normal s := by
  let p : Path := fun i => (s i, q i)
  have g : Good p := ⟨fun i j e => inj i j (congrArg Prod.fst e) (congrArg Prod.snd e),adj⟩
  obtain ⟨w,d,h⟩ := projection p g
  have eq : jumps (List.ofFn s) = changes (p 0).1 (tailSides p 0 51 rfl) := by
    rw [List.ofFn_succ,jumps]
    apply congrArg (changes (s 0))
    unfold tailSides
    apply congrArg List.ofFn
    funext i
    apply congrArg s
    exact Fin.ext (by simp)
  rw [eq] at count
  have all : ∀ a ∈ square, Carries s q a := by
    intro a ha
    simp only [square,List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|rfl|rfl|rfl <;> assumption
  have sub : square ⊆ d := by
    intro a ha
    exact (all a ha).port (by simp [square] at ha; omega) h
  obtain ⟨x,hx,out⟩ : ∃ x ∈ d, x ∉ square := by
    apply Classical.byContradiction
    intro no
    have small := h.distinct.length_le_of_subset (show d ⊆ square by
      intro a ha
      apply Classical.byContradiction; intro e; exact no ⟨a,ha,e⟩)
    rw [h.size,show square.length = 4 by rfl] at small
    omega
  have xx := h.squareOuter count.2 nt sub x hx out
  obtain ⟨z,pz,hz⟩ := h.port x hx
  have lt : x < 64 := hz ▸ (show pack z < 64 from pack_lt _)
  have ez : z = bits x := by
    funext i
    exact (pack_bit z i).symm.trans (congrArg (fun a : Nat => a.testBit i.val) hz)
  have px : Carries s q x := by rwa [ez] at pz
  obtain ⟨invol,kept,dest,toDest⟩ := data ⟨x,lt⟩ xx
  obtain ⟨inj',adj',lift,nt'⟩ := transport s q inj adj (bits (trans x)) (perm x) (perm x) invol invol
  let q' := fun i => action x (q i)
  have take (a b : Nat) (pa : Carries s q a) (toB : ∀ i, action x (bits a) i = bits b i) :
      Carries s q' b := by
    have pb := lift (bits a) pa
    change Port (fun i => (s i,q' i)) (action x (bits a)) at pb
    rw [funext toB] at pb
    exact pb
  refine ⟨q',destination x,⟨fun i j e => inj' i j (congrArg Prod.fst e) (congrArg Prod.snd e),adj'⟩,
      nt' nt,?_,dest,take _ _ px toDest⟩
  intro y hy
  exact take _ _ (all _ (kept y hy).1) (kept y hy).2

end Wedge

-- Upstream parent SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H1.R1.H2.R1
theorem exclude5 :
  let edge := fun x y : Fin 6 → Bool =>
    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  ∀ (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool),
    (∀ i j, s i = s j → q i = q j → i = j) →
    (∀ i j, ((s i = s j ∧ edge (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔
       i.val+1=j.val ∨ j.val+1=i.val) →
    ∀ a b c d e f : Nat, a+b+c+d+e+f = 46 → 2 ≤ b → 2 ≤ c → 2 ≤ d → 2 ≤ e →
    List.ofFn s = List.replicate (a+1) false ++ List.replicate (b+1) true ++ List.replicate (c+1) false ++ List.replicate (d+1) true ++ List.replicate (e+1) false ++ List.replicate (f+1) true →
  let port := fun u : Fin 6 → Bool => ∃ i j, s i ≠ s j ∧ q i = u ∧ q j = u
  let near := fun u v : Fin 6 → Bool => u ≠ v ∧ ∃ x, edge u x ∧ edge v x
  let triangle := ∃ u v w, port u ∧ port v ∧ port w ∧
    near u v ∧ near u w ∧ near v w
  ¬triangle →
  let has := fun n : Nat => ∃ i j, s i ≠ s j ∧
    q i = (fun h : Fin 6 => n.testBit h.val) ∧ q j = (fun h : Fin 6 => n.testBit h.val)
  has 0 → has 12 → has 48 → ∀ n ∈ [3,15,23,29,63], has n → False := by
  intro edge s q inj adj a b c d e f _ _ _ _ _ shape
  have h : Wedge.jumps (List.ofFn s) = 5 := by
    rw [shape]
    simp only [List.append_assoc,Wedge.jumpsRun,Wedge.stepRun,Wedge.lastRun]
    decide
  exact fun _ a₀ a₁ a₂ n hn pn =>
    Wedge.narrowed s q inj adj (by omega) a₀ a₁ a₂ n hn pn

theorem square5 :
  let edge := fun x y : Fin 6 → Bool =>
    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  ∀ (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool),
    (∀ i j, s i = s j → q i = q j → i = j) →
    (∀ i j, ((s i = s j ∧ edge (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔
       i.val+1=j.val ∨ j.val+1=i.val) →
    ∀ a b c d e f : Nat, a+b+c+d+e+f = 46 → 2 ≤ b → 2 ≤ c → 2 ≤ d → 2 ≤ e →
    List.ofFn s = List.replicate (a+1) false ++ List.replicate (b+1) true ++ List.replicate (c+1) false ++ List.replicate (d+1) true ++ List.replicate (e+1) false ++ List.replicate (f+1) true →
  let port := fun u : Fin 6 → Bool => ∃ i j, s i ≠ s j ∧ q i = u ∧ q j = u
  let near := fun u v : Fin 6 → Bool => u ≠ v ∧ ∃ x, edge u x ∧ edge v x
  let triangle := ∃ u v w, port u ∧ port v ∧ port w ∧
    near u v ∧ near u w ∧ near v w
  ¬triangle →
  let has := fun n : Nat => ∃ i j, s i ≠ s j ∧
    q i = (fun h : Fin 6 => n.testBit h.val) ∧ q j = (fun h : Fin 6 => n.testBit h.val)
  has 0 → has 12 → has 48 → has 60 → Wedge.Normal s := by
  intro edge s q inj adj a b c d e f _ _ _ _ _ shape
  have h : Wedge.jumps (List.ofFn s) = 5 := by
    rw [shape]
    simp only [List.append_assoc,Wedge.jumpsRun,Wedge.stepRun,Wedge.lastRun]
    decide
  exact fun nt a₀ a₁ a₂ a₃ =>
    Wedge.normalized s q inj adj (by omega) nt a₀ a₁ a₂ a₃

-- Upstream parent SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H2.R1.H2.R1
theorem exclude6 :
  let edge := fun x y : Fin 6 → Bool =>
    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  ∀ (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool),
    (∀ i j, s i = s j → q i = q j → i = j) →
    (∀ i j, ((s i = s j ∧ edge (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔
       i.val+1=j.val ∨ j.val+1=i.val) →
    ∀ a b c d e f g : Nat, a+b+c+d+e+f+g = 45 → 2 ≤ b → 2 ≤ c → 2 ≤ d → 2 ≤ e → 2 ≤ f →
    List.ofFn s = List.replicate (a+1) false ++ List.replicate (b+1) true ++ List.replicate (c+1) false ++ List.replicate (d+1) true ++ List.replicate (e+1) false ++ List.replicate (f+1) true ++ List.replicate (g+1) false →
  let port := fun u : Fin 6 → Bool => ∃ i j, s i ≠ s j ∧ q i = u ∧ q j = u
  let near := fun u v : Fin 6 → Bool => u ≠ v ∧ ∃ x, edge u x ∧ edge v x
  let triangle := ∃ u v w, port u ∧ port v ∧ port w ∧
    near u v ∧ near u w ∧ near v w
  ¬triangle →
  let has := fun n : Nat => ∃ i j, s i ≠ s j ∧
    q i = (fun h : Fin 6 => n.testBit h.val) ∧ q j = (fun h : Fin 6 => n.testBit h.val)
  has 0 → has 12 → has 48 → ∀ n ∈ [3,15,23,29,63], has n → False := by
  intro edge s q inj adj a b c d e f g _ _ _ _ _ _ shape
  have h : Wedge.jumps (List.ofFn s) = 6 := by
    rw [shape]
    simp only [List.append_assoc,Wedge.jumpsRun,Wedge.stepRun,Wedge.lastRun]
    decide
  exact fun _ a₀ a₁ a₂ n hn pn =>
    Wedge.narrowed s q inj adj (by omega) a₀ a₁ a₂ n hn pn

theorem square6 :
  let edge := fun x y : Fin 6 → Bool =>
    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  ∀ (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool),
    (∀ i j, s i = s j → q i = q j → i = j) →
    (∀ i j, ((s i = s j ∧ edge (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔
       i.val+1=j.val ∨ j.val+1=i.val) →
    ∀ a b c d e f g : Nat, a+b+c+d+e+f+g = 45 → 2 ≤ b → 2 ≤ c → 2 ≤ d → 2 ≤ e → 2 ≤ f →
    List.ofFn s = List.replicate (a+1) false ++ List.replicate (b+1) true ++ List.replicate (c+1) false ++ List.replicate (d+1) true ++ List.replicate (e+1) false ++ List.replicate (f+1) true ++ List.replicate (g+1) false →
  let port := fun u : Fin 6 → Bool => ∃ i j, s i ≠ s j ∧ q i = u ∧ q j = u
  let near := fun u v : Fin 6 → Bool => u ≠ v ∧ ∃ x, edge u x ∧ edge v x
  let triangle := ∃ u v w, port u ∧ port v ∧ port w ∧
    near u v ∧ near u w ∧ near v w
  ¬triangle →
  let has := fun n : Nat => ∃ i j, s i ≠ s j ∧
    q i = (fun h : Fin 6 => n.testBit h.val) ∧ q j = (fun h : Fin 6 => n.testBit h.val)
  has 0 → has 12 → has 48 → has 60 → Wedge.Normal s := by
  intro edge s q inj adj a b c d e f g _ _ _ _ _ _ shape
  have h : Wedge.jumps (List.ofFn s) = 6 := by
    rw [shape]
    simp only [List.append_assoc,Wedge.jumpsRun,Wedge.stepRun,Wedge.lastRun]
    decide
  exact fun nt a₀ a₁ a₂ a₃ =>
    Wedge.normalized s q inj adj (by omega) nt a₀ a₁ a₂ a₃


namespace Higher
open Wedge

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def crossings (p : Path) := changes (p 0).1 (tailSides p 0 51 rfl)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem sheetOf {p : Path} (g : Good p) : ∃ w d, Sheet p (crossings p) w d := projection p g
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem close {p : Path} (g : Good p) {i j : Fin 52} (eq : col p i = col p j) :
    i = j ∨ i.val+1=j.val ∨ j.val+1=i.val := Wedge.close g eq
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def Banned (k : Nat) (s : List Nat) := ∀ p : Path, Good p → crossings p = k →
    (∀ x ∈ s, Double p x) → False
variable {k : Nat} {p : Path} {w d : List Nat}

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem independent (g : Good p) {x y} (a : Double p x) (b : Double p y) :
    adjacent x y = false := by
  obtain ⟨i,j,ij,ci,cj,ne⟩ := a
  obtain ⟨u,v,uv,cu,cv,dif⟩ := b
  by_cases e : x=y
  · rw [e,adjacent,Nat.xor_self]; rfl
  have dis : j.val < u.val ∨ v.val < i.val := by
    have a : i ≠ u := fun q => e (ci.symm.trans (q.symm ▸ cu))
    have b : i ≠ v := fun q => e (ci.symm.trans (q.symm ▸ cv))
    have c : j ≠ u := fun q => e (cj.symm.trans (q.symm ▸ cu))
    omega
  apply Bool.eq_false_iff.mpr
  intro ad
  have edge (a b : Fin 52) (ca : col p a=x) (cb : col p b=y) (s : (p a).1=(p b).1) :
      a.val+1=b.val ∨ b.val+1=a.val := by
    rw [←ca,←cb] at ad
    exact (g.2 a b).mp (.inl ⟨s,(adj_pack _ _).mp ad⟩)
  rcases dis with h|h
  · by_cases s : (p i).1=(p u).1
    · have := edge i u ci cu s; omega
    have := edge i v ci cv (by rw [Bool.eq_not_of_ne s,Bool.eq_not_of_ne dif];simp)
    omega
  · by_cases s : (p j).1=(p u).1
    · have := edge j u cj cu s; omega
    have := edge j v cj cv (by rw [Bool.eq_not_of_ne s,Bool.eq_not_of_ne dif];simp)
    omega

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def Compatible (k : Nat) (d : List Nat) :=
  d.length = k ∧ d.Nodup ∧ (∀ x ∈ d, x < 64) ∧ (∀ x ∈ d, ∀ y ∈ d, adjacent x y = false) ∧
  ∀ s ⊆ d, ∀ b, (∀ y ∈ s, odd6 y = b) → cube.countP (near s) ≤ 2*s.length + cap k

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem compatible (h : Sheet p k w d) : Compatible k d := by
  refine ⟨h.size,h.distinct,?_,?_,h.cut⟩
  · intro x hx
    obtain ⟨i,j,_,rfl,_⟩ := (h.ports x).mp hx
    exact pack_lt _
  intro x hx y hy
  exact independent h.good ((h.ports x).mp hx) ((h.ports y).mp hy)


end Higher

-- Tight
namespace Higher
open Wedge
open Wedge

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem oddBudget {p k w d} (h : Sheet p k w d) (hk : k%2=1) :
    odd6 (col p 0) = odd6 (col p 51) ∧
    (emptyCols w).countP odd6 + bit (col p 0) = cap k := by
  have a := h.split odd6
  rw [show cube.countP odd6 = 32 by decide] at a
  have b := h.balance
  have c := h.area
  unfold cap
  unfold bit at *
  cases x : odd6 (col p 0) <;> cases y : odd6 (col p 51) <;>
    simp only [x,y,Bool.false_eq_true,↓reduceIte] at b ⊢ <;> first | omega | exact ⟨True.intro,by omega⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem tight {p k w d} (h : Sheet p k w d) (hk : k%2=1)
    (s : List Nat) (sub : s ⊆ d) (mono : ∀ x ∈ s, odd6 x = false) :
    cube.countP (near s) + bit (col p 0) ≤ 2*s.length + cap k := by
  have m : (emptyCols w).countP (near s) ≤ (emptyCols w).countP odd6 := by
    simp only [List.countP_eq_length_filter]
    apply List.Nodup.length_le_of_subset
      ((List.nodup_range.sublist (show List.Sublist (emptyCols w) cube from List.filter_sublist)).sublist List.filter_sublist)
    intro x hx
    obtain ⟨hx,ex⟩ := List.mem_filter.mp hx
    obtain ⟨y,hy,ad⟩ := List.any_eq_true.mp ex
    obtain ⟨i,j,_,e,_⟩ := (h.ports y).mp (sub hy)
    have lt : y<64 := e ▸ (show col p i < 64 from Wedge.pack_lt _)
    have f := flip y x lt ad
    rw [mono y hy] at f
    exact List.mem_filter.mpr ⟨hx,by simpa using f⟩
  have := h.union s sub
  have a := h.split (near s)
  have b := (oddBudget h hk).2
  omega

end Higher

-- Slack
namespace Higher.Slack
open Wedge
open Wedge
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def mult (s : List Nat) (x : Nat) := s.countP (fun y => adjacent y x)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def demand (s l : List Nat) := ((l.map (mult s)).sum)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def outside (s : List Nat) (x : Nat) := decide (mult s x = 0)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def extra (s l : List Nat) := (l.map fun x => mult s x - 1).sum
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def pool (s l : List Nat) := l.countP fun x => decide (0 < mult s x)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def side (b : Bool) := cube.filter (shade b)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def losses (s w : List Nat) (b : Bool) :=
  ((side b).filter fun x => !w.contains x).countP (outside s) +
  extra s ((side b).filter w.contains)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem debit (s w l : List Nat) :
    pool s l + ((l.filter fun x => !w.contains x).countP (outside s) + extra s (l.filter w.contains)) =
    (l.filter fun x => !w.contains x).length + demand s (l.filter w.contains) := by
  induction l with
  | nil => simp [pool,extra,demand]
  | cons x l ih =>
    cases hx : w.contains x <;> by_cases hz : mult s x = 0 <;>
      simp only [pool,extra,demand,List.countP_cons,List.filter_cons,List.map_cons,List.sum_cons,
        hx,Bool.not_true,Bool.not_false,if_true,Bool.false_eq_true,if_false,List.length_cons,
        outside,decide_eq_true_eq] at * <;> (repeat' split) <;> omega
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem countMore (x : Nat) (s l : List Nat) :
    demand (x::s) l = l.countP (adjacent x) + demand s l := by
  induction l with
  | nil => simp [demand]
  | cons z l ih =>
    simp only [demand,List.map_cons,List.sum_cons,List.countP_cons,mult] at *
    split <;> omega
variable {p : Path} {k : Nat} {w d : List Nat}
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem paid (h : Sheet p k w d) (s : List Nat) (sub : s ⊆ d) (b : Bool) :
    demand s ((side b).filter w.contains) ≤ 2*s.length := by
  induction s with
  | nil =>
    have zero (l : List Nat) : demand [] l = 0 := by
      induction l <;> simp_all only [demand,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
        mult,List.countP_nil,Nat.zero_add]
    rw [zero]; simp
  | cons x s ih =>
    have nd : (side b).Nodup := List.nodup_range.sublist List.filter_sublist
    have one : ((side b).filter w.contains).countP (adjacent x) ≤ w.countP (adjacent x) := by
      simp only [List.countP_eq_length_filter]
      apply List.Nodup.length_le_of_subset ((nd.sublist List.filter_sublist).sublist List.filter_sublist)
      intro z hz
      simp only [List.mem_filter,List.contains_iff_mem] at hz ⊢
      exact ⟨hz.1.2,hz.2⟩
    have := h.degree x (sub (by simp))
    have := ih (fun _ hz => sub (List.mem_cons_of_mem _ hz))
    rw [countMore,List.length_cons]
    omega
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem cut (h : Sheet p k w d) (s : List Nat) (sub : s ⊆ d) (b : Bool) :
    pool s (side b) + losses s w b ≤ cap k + 2*s.length := by
  have a := (h.capacity.2 b).2
  rw [List.countP_eq_length_filter] at a
  have bound : ((side b).filter fun x => !w.contains x).length ≤ cap k := by
    simpa only [side,emptyCols,List.filter_filter,Bool.and_comm] using a
  unfold losses
  rw [debit]
  exact Nat.add_le_add bound (paid h s sub b)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem oddCut (h : Sheet p k w d) (hk : k%2=1) (s : List Nat) (sub : s ⊆ d) :
    pool s (side true) + losses s w true + bit (col p 0) ≤ cap k + 2*s.length := by
  have a := (oddBudget h hk).2
  rw [List.countP_eq_length_filter] at a
  have bound : ((side true).filter fun x => !w.contains x).length + bit (col p 0) = cap k := by
    simpa [side,emptyCols,shade,List.filter_filter,Bool.and_comm] using a
  unfold losses
  rw [debit]
  have := paid h s sub true
  omega

end Higher.Slack

-- RootBounds
namespace Higher.Slack
open Wedge
open Wedge
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem charge5_0 {p : Path} {w d} (h : Sheet p 5 w d) (sub : [0, 40, 48] ⊆ d) :
    losses [0, 40, 48] w true + bit (col p 0) ≤ 2 := by
  have t := oddCut h (by decide) _ sub
  rw [show pool [0, 40, 48] (side true) = 13 by decide +kernel] at t
  simp only [cap,List.length_cons,List.length_nil] at t; omega
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem charge5_1 {p : Path} {w d} (h : Sheet p 5 w d) (sub : [0, 12, 48] ⊆ d) :
    losses [0, 12, 48] w true + bit (col p 0) ≤ 1 := by
  have t := oddCut h (by decide) _ sub
  rw [show pool [0, 12, 48] (side true) = 14 by decide +kernel] at t
  simp only [cap,List.length_cons,List.length_nil] at t; omega
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem charge6_0 {p : Path} {w d} (h : Sheet p 6 w d) (sub : [0, 40, 48] ⊆ d) :
    losses [0, 40, 48] w true ≤ 2 := by
  have t := cut h _ sub true
  rw [show pool [0, 40, 48] (side true) = 13 by decide +kernel] at t
  simp only [cap,List.length_cons,List.length_nil] at t; omega
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem charge6_1 {p : Path} {w d} (h : Sheet p 6 w d) (sub : [0, 12, 48] ⊆ d) :
    losses [0, 12, 48] w true ≤ 1 := by
  have t := cut h _ sub true
  rw [show pool [0, 12, 48] (side true) = 14 by decide +kernel] at t
  simp only [cap,List.length_cons,List.length_nil] at t; omega
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem charge7_0 {p : Path} {w d} (h : Sheet p 7 w d) (sub : [0, 24, 40, 48] ⊆ d) :
    losses [0, 24, 40, 48] w true + bit (col p 0) ≤ 2 := by
  have t := oddCut h (by decide) _ sub
  rw [show pool [0, 24, 40, 48] (side true) = 16 by decide +kernel] at t
  simp only [cap,List.length_cons,List.length_nil] at t; omega
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem charge7_1 {p : Path} {w d} (h : Sheet p 7 w d) (sub : [0, 36, 40, 48] ⊆ d) :
    losses [0, 36, 40, 48] w true + bit (col p 0) ≤ 3 := by
  have t := oddCut h (by decide) _ sub
  rw [show pool [0, 36, 40, 48] (side true) = 15 by decide +kernel] at t
  simp only [cap,List.length_cons,List.length_nil] at t; omega
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem charge7_2 {p : Path} {w d} (h : Sheet p 7 w d) (sub : [0, 20, 40, 48] ⊆ d) :
    losses [0, 20, 40, 48] w true + bit (col p 0) ≤ 2 := by
  have t := oddCut h (by decide) _ sub
  rw [show pool [0, 20, 40, 48] (side true) = 16 by decide +kernel] at t
  simp only [cap,List.length_cons,List.length_nil] at t; omega
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem charge7_3 {p : Path} {w d} (h : Sheet p 7 w d) (sub : [0, 60, 12, 48] ⊆ d) :
    losses [0, 60, 12, 48] w true + bit (col p 0) ≤ 2 := by
  have t := oddCut h (by decide) _ sub
  rw [show pool [0, 60, 12, 48] (side true) = 16 by decide +kernel] at t
  simp only [cap,List.length_cons,List.length_nil] at t; omega

end Higher.Slack

-- OneLoss
namespace Higher.Slack
open Wedge
open Wedge
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def penalty (s w : List Nat) (x : Nat) :=
  if w.contains x then mult s x - 1 else if mult s x = 0 then 1 else 0
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem sumLoss (s w l : List Nat) :
    ((l.filter fun x => !w.contains x).countP (outside s) + extra s (l.filter w.contains)) =
    (l.map (penalty s w)).sum := by
  induction l with
  | nil => simp [extra]
  | cons x l ih =>
    cases a : w.contains x <;>
      simp only [List.filter_cons,a,penalty,extra,List.map_cons,List.sum_cons,Bool.not_true,
         Bool.not_false,Bool.false_eq_true,if_true,if_false,List.countP_cons,outside,decide_eq_true_eq] at *
    all_goals omega
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem point (s w l : List Nat) (x : Nat) (hx : x ∈ l) :
    penalty s w x ≤ (l.map (penalty s w)).sum := by
  induction l with
  | nil => simp at hx
  | cons a l ih =>
    rw [List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp hx with rfl|h
    · omega
    have := ih h
    omega
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem pair (s w l : List Nat) (x y : Nat) (hx : x ∈ l) (hy : y ∈ l) (ne : x ≠ y) :
    penalty s w x + penalty s w y ≤ (l.map (penalty s w)).sum := by
  induction l with
  | nil => simp at hx
  | cons a l ih =>
    rw [List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp hx with rfl|h <;> rcases List.mem_cons.mp hy with rfl|k
    · contradiction
    · have := point s w l y k; omega
    · have := point s w l x h; omega
    · have := ih h k; omega
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def regular (s w : List Nat) (x : Nat) := penalty s w x = 0
variable {p : Path} {k : Nat} {w d : List Nat}
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem pairCut (h : Sheet p k w d) (hk : k=5 ∨ k=6) (sub : [0,12,48] ⊆ d)
    (x y : Nat) (hx : x ∈ side true) (hy : y ∈ side true) (ne : x ≠ y) :
    regular [0,12,48] w x ∨ regular [0,12,48] w y := by
  have a : losses [0,12,48] w true ≤ 1 := by
    rcases hk with rfl|rfl
    · have := charge5_1 h sub; omega
    exact charge6_1 h sub
  unfold losses at a
  rw [sumLoss] at a
  have := pair [0,12,48] w _ x y hx hy ne
  unfold regular; omega
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem endCut (h : Sheet p 5 w d) (sub : [0,12,48] ⊆ d)
    (x : Nat) (hx : x ∈ side true) (odd : odd6 (col p 0)) :
    regular [0,12,48] w x := by
  have a := charge5_1 h sub
  unfold losses bit at a
  rw [sumLoss,if_pos odd] at a
  have := point [0,12,48] w _ x hx
  unfold regular; omega

end Higher.Slack

-- Glued
namespace Higher.Glued
open Wedge
open Wedge
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def Valid (f : Nat → Bool) (c : Nat) : Prop :=
  ∃ k, c.testBit k ∧ f (k / 2) = (k % 2 == 0)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def pos (i : Nat) := 2^(2*i)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def neg (i : Nat) := 2^(2*i+1)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
abbrev Assignment := Nat → Bool
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def slot (x s : Nat) := 1+x+64*s
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def project (x : Nat) := (x-1)%64
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def sheet (x : Nat) := (x-1)/64
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def near (x y : Nat) : Bool :=
  if sheet x = sheet y then adjacent (project x) (project y) else project x == project y
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def cycleOK (xs : List Nat) := xs ≠ [] ∧ xs.Nodup ∧
    ∀ x ∈ xs, 1 ≤ x ∧ x ≤ 128 ∧ 2 ≤ (xs.filter (near x)).length
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
instance (xs) : Decidable (cycleOK xs) := by unfold cycleOK; infer_instance

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def lits (g : Nat → Nat) : List Nat → Nat
  | [] => 0
  | x::xs => g x ||| lits g xs

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem left {f : Assignment} {a b} (h : Valid f a) : Valid f (a ||| b) := by
  obtain ⟨k,t,e⟩ := h
  exact ⟨k,by simp [Nat.testBit_or,t],e⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem right {f : Assignment} {a b} (h : Valid f b) : Valid f (a ||| b) := by
  rw [Nat.or_comm]; exact left h
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem posOk {f : Assignment} {i} (h : f i = true) : Valid f (pos i) :=
  ⟨2*i,by simp [pos],by rw [show 2*i/2=i by omega,show 2*i%2=0 by omega];exact h⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem negOk {f : Assignment} {i} (h : f i ≠ true) : Valid f (neg i) :=
  ⟨2*i+1,by simp [neg],by rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega];exact Bool.eq_false_iff.mpr h⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem anyOk {f : Assignment} {g xs x} (mem : x ∈ xs) (h : Valid f (g x)) : Valid f (lits g xs) := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rw [lits]
    rcases List.mem_cons.mp mem with rfl|m
    · exact left h
    · exact right (ih m)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def layer (p : Path) (i : Fin 52) : Nat := if (p i).1 = (p 0).1 then 0 else 1
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def Seen (p : Path) (x s : Nat) := ∃ i, col p i = x ∧ layer p i = s
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def EndAt (p : Path) (x : Nat) := col p 0 = x ∨ col p 51 = x

variable {p : Path}
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem layer_eq (p : Path) (i j : Fin 52) : layer p i = layer p j ↔ (p i).1 = (p j).1 := by
  unfold layer
  cases (p i).1 <;> cases (p j).1 <;> cases (p 0).1 <;> decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem layer_lt (p : Path) (i : Fin 52) : layer p i < 2 := by unfold layer; split <;> decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem col_lt (p : Path) (i : Fin 52) : col p i < 64 := pack_lt (p i).2
open scoped Classical
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
noncomputable def assign (p : Path) (n : Nat) : Bool := decide (Seen p ((n-1)%64) ((n-1)/64))
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem cell {x s : Nat} (hx : x < 64) (hs : s < 2) :
    assign p (slot x s) = true ↔ Seen p x s := by
  unfold assign slot
  rw [decide_eq_true_eq,show (1+x+64*s-1)%64 = x by omega,
    show (1+x+64*s-1)/64 = s by omega]


set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem forest (h : Good p) (xs : List Nat) (ok : cycleOK xs)
    (all : ∀ x ∈ xs, assign p x = true) : False := by
  have slotEq (x : Nat) (hx : x ∈ xs) : slot (project x) (sheet x) = x := by
    have := ok.2.2 x hx
    unfold slot project sheet
    omega
  have seen (x : Nat) (hx : x ∈ xs) : Seen p (project x) (sheet x) := by
    have := ok.2.2 x hx
    apply (cell (by unfold project; omega) (by unfold sheet; omega)).mp
    rw [slotEq x hx]; exact all x hx
  have earlier (n : Nat) : ∀ i : Fin 52, i.val < n → ∀ x ∈ xs,
      col p i = project x → layer p i = sheet x → False := by
    induction n with
    | zero => intros; omega
    | succ n ih =>
      intro i hi x hx ci li
      let r : Fin 52 := ⟨(i.val+1)%52,by omega⟩
      have sub : xs.filter (near x) ⊆ [slot (col p r) (layer p r)] := by
        intro y hy
        obtain ⟨mem,edge⟩ := List.mem_filter.mp hy
        obtain ⟨j,cj,lj⟩ := seen y mem
        have close : i.val+1=j.val ∨ j.val+1=i.val := by
          apply (h.2 i j).mp
          unfold near at edge
          rw [← ci,← cj,← li,← lj] at edge
          split at edge
          · rename_i eq
            exact Or.inl ⟨(layer_eq p i j).mp eq,(adj_pack _ _).mp edge⟩
          · rename_i ne
            exact Or.inr ⟨mt (layer_eq p i j).mpr ne,pack_injective (beq_iff_eq.mp edge)⟩
        rcases close with f|f
        · have jr : j = r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show i.val+1<52 by omega)];omega)
          subst j
          rw [cj,lj,slotEq y mem]
          exact List.mem_cons_self
        · exact (ih j (by omega) y mem cj lj).elim
      have b := List.Nodup.length_le_of_subset (ok.2.1.sublist List.filter_sublist) sub
      have a := (ok.2.2 x hx).2.2
      simp only [List.length_cons,List.length_nil] at b
      omega
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil xs ok.1
  obtain ⟨i,ci,li⟩ := seen x hx
  exact earlier 52 i i.isLt x hx ci li
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem cycleC (m : Good p) (xs : List Nat) (h : cycleOK xs) : Valid (assign p) (lits neg xs) := by
  apply Classical.byContradiction
  intro no
  apply forest m xs h
  intro x hx
  exact Classical.byContradiction (fun ne => no (anyOk (g:=neg) hx (negOk ne)))

end Higher.Glued

-- Phase
namespace Higher.Glued
open Wedge
open Wedge
variable {p : Path} {x : Nat}
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def idAt (p : Path) (i : Fin 52) := slot (col p i) (layer p i)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def inside (x : Nat) : Prop := 1 ≤ x ∧ x ≤ 128
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
instance (x) : Decidable (inside x) := by unfold inside; infer_instance
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem inv (h : inside x) : slot (project x) (sheet x) = x := by
  unfold inside at h; unfold slot project sheet; omega
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem proj (p : Path) (i) : project (idAt p i) = col p i := by
  have := col_lt p i
  unfold project idAt slot; omega
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem side (p : Path) (i) : sheet (idAt p i) = layer p i := by
  have := col_lt p i
  unfold sheet idAt slot; omega
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem bounds (p : Path) (i) : inside (idAt p i) := by
  have := col_lt p i
  have := layer_lt p i
  unfold inside idAt slot; omega
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem hit {x} (b : inside x) : assign p x = true ↔ ∃ i, idAt p i = x := by
  have eq := inv b
  have h := cell (p:=p) (x:=project x) (s:=sheet x) (by unfold project; omega)
    (by unfold inside at b; unfold sheet; omega)
  rw [eq] at h
  rw [h]
  constructor
  · rintro ⟨i,ci,li⟩
    exact ⟨i,by rw [idAt,ci,li,eq]⟩
  · rintro ⟨i,rfl⟩
    exact ⟨i,(proj p i).symm,(side p i).symm⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem edge (h : Good p) (i j) :
    near (idAt p i) (idAt p j) = true ↔ i.val+1=j.val ∨ j.val+1=i.val := by
  rw [←h.2,near,proj,proj,side,side]
  by_cases e : (p i).1 = (p j).1
  · rw [if_pos ((layer_eq p i j).mpr e)]
    simp [e,col,adj_pack]
  rw [if_neg (mt (layer_eq p i j).mp e)]
  simp [e,col,pack_injective.eq_iff]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem inj (h : Good p) : Function.Injective (idAt p) := by
  intro i j e
  have a := congrArg project e
  have b := congrArg sheet e
  rw [proj,proj] at a
  rw [side,side] at b
  exact h.1 (Prod.ext ((layer_eq _ _ _).mp b) (pack_injective a))


open scoped Classical
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
noncomputable def rank (p : Path) (x : Nat) : Nat :=
  if h : ∃ i, idAt p i = x then (Classical.choose h).val else 0
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem rankAt (g : Good p) (i : Fin 52) : rank p (idAt p i) = i.val := by
  unfold rank
  have h : ∃ j, idAt p j = idAt p i := ⟨i,rfl⟩
  rw [dif_pos h]
  exact congrArg Fin.val (inj g (Classical.choose_spec h))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def turn (x y z : Nat) := inside x ∧ inside y ∧ inside z ∧ near y x ∧ near y z ∧ x ≠ z
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
instance (x y z) : Decidable (turn x y z) := by unfold turn; infer_instance

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem twoSteps (g : Good p) {x y z : Nat} (t : turn x y z)
    (a : assign p x) (b : assign p y) (c : assign p z) :
    rank p x + 2 = rank p z ∨ rank p z + 2 = rank p x := by
  obtain ⟨bx,byy,bz,xy,yz,ne⟩ := t
  obtain ⟨i,rfl⟩ := (hit bx).mp a
  obtain ⟨j,rfl⟩ := (hit byy).mp b
  obtain ⟨k,rfl⟩ := (hit bz).mp c
  rw [rankAt g,rankAt g]
  have sep : i ≠ k := fun e => ne (congrArg _ e)
  have u := (edge g j i).mp xy
  have v := (edge g j k).mp yz
  omega

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
noncomputable def phase (p : Path) (x : Nat) := decide (rank p x / 2 % 2 = 1)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem opposite (g : Good p) {x y z : Nat} (t : turn x y z)
    (a : assign p x) (b : assign p y) (c : assign p z) :
    phase p x ≠ phase p z := by
  have := twoSteps g t a b c
  unfold phase
  simp only [ne_eq,decide_eq_decide]
  omega

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
noncomputable def extended (p : Path) (start n : Nat) :=
  if n ≤ start then assign p n else phase p (n-start)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem phaseC (g : Good p) (start : Nat) (bound : 128 ≤ start) (x y z : Nat)
    (t : turn x y z) (sign : Bool) :
    Valid (extended p start)
      (lits neg [x,y,z] ||| lits (if sign then pos else neg) [start+x,start+z]) := by
  let f := extended p start
  have same (v : Nat) (bv : inside v) : f v = assign p v := by
    unfold f extended; rw [if_pos (Nat.le_trans bv.2 bound)]
  have ext (v : Nat) (bv : inside v) : f (start+v) = phase p v := by
    unfold inside at bv; unfold f extended
    rw [if_neg (by omega),Nat.add_sub_cancel_left]
  by_cases a : assign p x
  · by_cases b : assign p y
    · by_cases c : assign p z
      · apply right
        have ne := opposite g t a b c
        rw [←ext x t.1,←ext z t.2.2.1] at ne
        cases sign <;> simp only [Bool.false_eq_true,↓reduceIte]
        · by_cases h : f (start+x)
          · exact anyOk (x:=start+z) (by simp) (negOk (fun hz => ne (h.trans hz.symm)))
          · exact anyOk (x:=start+x) (by simp) (negOk h)
        · by_cases h : f (start+x)
          · exact anyOk (x:=start+x) (by simp) (posOk h)
          · exact anyOk (x:=start+z) (by simp) (posOk (by apply Classical.byContradiction; intro hz; exact ne ((Bool.eq_false_iff.mpr h).trans (Bool.eq_false_iff.mpr hz).symm)))
      · apply left; exact anyOk (x:=z) (by simp) (negOk (by change f z ≠ true; rw [same z t.2.2.1]; exact c))
    · apply left; exact anyOk (x:=y) (by simp) (negOk (by change f y ≠ true; rw [same y t.2.1]; exact b))
  · apply left; exact anyOk (x:=x) (by simp) (negOk (by change f x ≠ true; rw [same x t.1]; exact a))

end Higher.Glued

-- Residue
namespace Higher.Glued
open Wedge
open Wedge
variable {p : Path} {x y z m i j : Nat}
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def touches (x y : Nat) := inside x ∧ inside y ∧ near x y
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem oneStep (g : Good p) (t : touches x y) (a : assign p x) (b : assign p y) :
    rank p x + 1 = rank p y ∨ rank p y + 1 = rank p x := by
  obtain ⟨bx,byy,xy⟩ := t
  obtain ⟨i,rfl⟩ := (hit bx).mp a
  obtain ⟨j,rfl⟩ := (hit byy).mp b
  rw [rankAt g,rankAt g]
  exact (edge g i j).mp xy
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def consecutive (m i j : Nat) := (i+1)%m=j ∨ (j+1)%m=i
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def label (p : Path) (m x i : Nat) := assign p x = true ∧ rank p x % m = i
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem neighborLabel (g : Good p) (t : touches x y)
    (a : label p m x i) (b : label p m y j) : consecutive m i j := by
  obtain ⟨a,rfl⟩ := a
  obtain ⟨b,rfl⟩ := b
  rcases oneStep g t a b with e|e
  · left; rw [Nat.mod_add_mod,e]
  · right; rw [Nat.mod_add_mod,e]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem different (g : Good p) (t : turn x y z) (hm : m=3 ∨ m=5)
    (a : label p m x i) (b : assign p y) (c : label p m z i) : False := by
  have := twoSteps g t a.1 b c.1
  have u := a.2
  have v := c.2
  rcases hm with rfl|rfl <;> omega
variable (f : Assignment) (idx : Nat → Nat → Nat)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
structure Labels (p : Path) (m : Nat) : Prop where
  phys : ∀ v, inside v → f v = assign p v
  spec : ∀ v, inside v → ∀ i, i < m → (f (idx v i) = true ↔ label p m v i)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem chooseC (h : Labels f idx p m) (hm : 0<m) (hx : inside x) :
    Valid f (neg x ||| lits pos ((List.range m).map (idx x))) := by
  by_cases e : f x
  · rw [h.phys x hx] at e
    have l := Nat.mod_lt (rank p x) hm
    exact right (anyOk (List.mem_map.mpr ⟨_, List.mem_range.mpr l,rfl⟩)
      (posOk ((h.spec x hx _ l).mpr ⟨e,rfl⟩)))
  exact left (negOk e)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem adjacentC (h : Labels f idx p m) (g : Good p) (t : touches x y)
    (hi : i<m) (hj : j<m) (no : ¬consecutive m i j) :
    Valid f (neg (idx x i) ||| neg (idx y j)) := by
  by_cases e : f (idx x i)
  · exact right (negOk (fun b => no (neighborLabel g t ((h.spec x t.1 i hi).mp e)
      ((h.spec y t.2.1 j hj).mp b))))
  exact left (negOk e)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem differentC (h : Labels f idx p m) (g : Good p) (t : turn x y z)
    (hm : m=3 ∨ m=5) (hi : i<m) :
    Valid f (neg (idx x i) ||| (neg y ||| neg (idx z i))) := by
  by_cases a : f (idx x i)
  · apply right
    by_cases b : f y
    · rw [h.phys y t.2.1] at b
      exact right (negOk (fun c => different g t hm ((h.spec x t.1 i hi).mp a) b
        ((h.spec z t.2.2.1 i hi).mp c)))
    exact left (negOk b)
  exact left (negOk a)

end Higher.Glued

-- Extend
namespace Higher.Glued
open Wedge
open Wedge
open scoped Classical
variable {p : Path} {f : Assignment} {n : Nat}
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def ind (n x i : Nat) := n + 128*i + x
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
noncomputable def fill (p : Path) (m n : Nat) (u : Nat) : Bool :=
  decide (label p m ((u-n-1)%128+1) ((u-n-1)/128))
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
noncomputable def extend (p : Path) (f : Assignment) (n u : Nat) :=
  if u ≤ n then f u else if u ≤ n+384 then fill p 3 n u else fill p 5 (n+384) u
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem atInd (p : Path) (m n x i : Nat) (h : inside x) :
    fill p m n (ind n x i) = true ↔ label p m x i := by
  unfold inside at h
  unfold fill ind
  rw [decide_eq_true_eq,show (n+128*i+x-n-1)%128+1=x by omega,
      show (n+128*i+x-n-1)/128=i by omega]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem extendLabels (b : 128 ≤ n) (a : ∀ x, inside x → f x = assign p x) :
    (∀ u, u ≤ n → extend p f n u = f u) ∧
    Labels (extend p f n) (ind n) p 3 ∧ Labels (extend p f n) (ind (n+384)) p 5 := by
  have unchanged (u) (h : u ≤ n) : extend p f n u = f u := by simp [extend,h]
  have phys (v) (h : inside v) := (unchanged v (Nat.le_trans h.2 b)).trans (a v h)
  refine ⟨unchanged,⟨phys,?_⟩,⟨phys,?_⟩⟩
  · intro v hv i hi
    unfold extend
    rw [if_neg (by unfold inside at hv; unfold ind; omega),if_pos (by unfold inside at hv; unfold ind; omega)]
    exact atInd _ _ _ _ _ hv
  · intro v hv i hi
    unfold extend
    rw [if_neg (by unfold inside at hv; unfold ind; omega),if_neg (by unfold inside at hv; unfold ind; omega)]
    exact atInd _ _ _ _ _ hv

end Higher.Glued

-- SixEnds
namespace Higher
open Wedge
open Wedge
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem sideIff (p : Path) : crossings p % 2 = 1 ↔ (p 0).1 ≠ (p 51).1 := by
  have aux (n : Nat) (a : Nat) (h : a+n=51) :
      changes ((p ⟨a,by omega⟩).1) (List.ofFn fun j : Fin n => (p ⟨a+j.val+1,by omega⟩).1) % 2 = 1 ↔
      (p ⟨a,by omega⟩).1 ≠ (p 51).1 := by
    induction n generalizing a with
    | zero =>
      have e : (⟨a,by omega⟩ : Fin 52) = 51 := Fin.ext (by simp; omega)
      simp [e,changes]
    | succ n ih =>
      have t := ih (a+1) (by omega)
      rw [List.ofFn_succ,changes]
      have eq : (List.ofFn fun j : Fin n => (p ⟨a+j.succ.val+1,by omega⟩).1) =
          (List.ofFn fun j : Fin n => (p ⟨a+1+j.val+1,by omega⟩).1) := by
        apply congrArg List.ofFn
        funext j
        exact congrArg (fun x => (p x).1) (Fin.ext (by simp; omega))
      rw [eq]
      simp only [Fin.val_zero,Nat.add_zero]
      have step (x y z : Bool) (l : List Bool) (r : changes y l % 2 = 1 ↔ y ≠ z) :
          ((if x=y then 0 else 1) + changes y l) % 2 = 1 ↔ x ≠ z := by
        cases x <;> cases y <;> cases z <;> simp at r ⊢ <;> omega
      exact step _ _ _ _ t
  exact aux 51 0 rfl

variable {p : Path} {w d : List Nat}
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem sixEnds (h : Sheet p 6 w d) (c : crossings p = 6) :
    Glued.layer p 51 = 0 ∧ bit (col p 0) + bit (col p 51) = 1 ∧
    ∀ b, (emptyCols w).countP (shade b) = 9 := by
  have e : (p 51).1 = (p 0).1 := by
    apply Eq.symm
    exact Classical.byContradiction (fun ne => by have := (sideIff p).mpr ne;omega)
  refine ⟨if_pos e,?_,fun b => Nat.le_antisymm (h.capacity.2 b).2 (h.capacity.2 b).1⟩
  have b := h.balance
  have a := h.area
  have f (x) : bit x ≤ 1 := by unfold bit;split <;>decide
  have := f (col p 0)
  have := f (col p 51)
  omega

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def isSixEnd (p : Path) (x : Nat) := x = col p 0 ∨ x = col p 51
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem singleByColor (h : Sheet p 6 w d) (c : crossings p = 6)
    {x y : Nat} (a : isSixEnd p x) (b : isSixEnd p y) (same : odd6 x = odd6 y) : x = y := by
  have z := (sixEnds h c).2.1
  have ne : odd6 (col p 0) ≠ odd6 (col p 51) := by
    intro e
    unfold bit at z
    rw [e] at z
    split at z <;> omega
  rcases a with rfl|rfl <;> rcases b with rfl|rfl <;> first | rfl | exact False.elim (ne same) | exact False.elim (ne same.symm)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem twoHoles (h : Sheet p 6 w d) (sub : [0,12,48] ⊆ d) :
    ∀ x ∈ Slack.side true, ∀ y ∈ Slack.side true, x ≠ y →
    Slack.regular [0,12,48] w x ∨ Slack.regular [0,12,48] w y := by
  intro x hx y hy ne
  exact Slack.pairCut h (.inr rfl) sub x y hx hy ne

end Higher

-- SixPorts
namespace Higher
open Wedge
open Wedge
variable {p : Path} {w d r : List Nat}
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def sixChoices (r : List Nat) := cube.filter fun x =>
  !r.contains x && r.all fun y => !adjacent x y
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem exactExtras (h : Sheet p 6 w d) (sub : r ⊆ d) (nd : r.Nodup) (size : r.length=4) :
    ∃ x ∈ sixChoices r, ∃ y ∈ sixChoices r, x ≠ y ∧ d.Perm (x::y::r) := by
  have c := compatible h
  have extra (s : List Nat) (l : s.length < 6) : ∃ x ∈ d, x ∉ s := by
    apply Classical.byContradiction;intro no
    have sub' : d ⊆ s := fun x hx => Classical.byContradiction fun n => no ⟨x,hx,n⟩
    have := List.Nodup.length_le_of_subset h.distinct sub'
    have := h.size; omega
  have ok (x : Nat) (a : x ∈ d) (b : x ∉ r) : x ∈ sixChoices r := by
    apply List.mem_filter.mpr
    refine ⟨List.mem_range.mpr (c.2.2.1 _ a),?_⟩
    simp only [Bool.and_eq_true,Bool.not_eq_true',List.all_eq_true]
    refine ⟨by simp [b],fun y hy => ?_⟩
    simp [c.2.2.2.1 x a y (sub hy)]
  obtain ⟨y,hy,ny⟩ := extra r (by omega)
  obtain ⟨x,hx,nx⟩ := extra (y::r) (by simp [size])
  rw [List.mem_cons,not_or] at nx
  refine ⟨x,ok x hx nx.2,y,ok y hy ny,nx.1,?_⟩
  have distinct : (x::y::r).Nodup := by simp [nx.1,nx.2,ny,nd]
  have s : x::y::r ⊆ d := by
    intro u hu
    rcases List.mem_cons.mp hu with rfl|m
    · exact hx
    rcases List.mem_cons.mp m with rfl|k
    · exact hy
    exact sub k
  have back : d ⊆ x::y::r := by
    intro z hz
    apply Classical.byContradiction;intro bad
    have n : (z::x::y::r).Nodup := List.nodup_cons.mpr ⟨bad,distinct⟩
    have s' : z::x::y::r ⊆ d := by
      intro u hu
      rcases List.mem_cons.mp hu with rfl|m
      · exact hz
      exact s m
    have := List.Nodup.length_le_of_subset n s'
    simp [size,h.size] at this
  exact (List.perm_ext_iff_of_nodup h.distinct distinct).mpr (fun _ => ⟨fun a => back a,fun a => s a⟩)

end Higher

-- SixCap
namespace Higher.Six
open Wedge
open Wedge Glued
variable {p : Path} {d w : List Nat} {f : Assignment}
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def track (b : Bool) := Slack.side b
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def missing (w : List Nat) (b : Bool) (n : Nat) :=
  (((track b).take n).filter fun x => !w.contains x).length
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def H (x : Nat) := 257+x
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def T (b : Bool) (x j : Nat) := 320+330*b.toNat+10*x+j
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem trackLen (b : Bool) : (track b).length=32 := by cases b <;> decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem finished (h : Sheet p 6 w d) (b : Bool) : missing w b 32 = 9 := by
  have e : ((track b).filter fun x => !w.contains x).length = (emptyCols w).countP (shade b) := by
    simp only [track,Slack.side,emptyCols,List.countP_eq_length_filter,List.filter_filter,Bool.and_comm]
  unfold missing
  rw [List.take_of_length_le (by rw [trackLen];exact Nat.le_refl _),e]
  exact Nat.le_antisymm (h.capacity.2 b).2 (h.capacity.2 b).1
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def next (b : Bool) (i x : Nat) := i<32 ∧ (track b)[i]? = some x
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
instance (b i x) : Decidable (next b i x) := by unfold next;infer_instance
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem step (w : List Nat) {b i x} (a : next b i x) :
    missing w b (i+1) = missing w b i + if x ∈ w then 0 else 1 := by
  have l : i < (track b).length := by rw [trackLen]; exact a.1
  have e : (track b)[i]=x := by simpa [List.getElem?_eq_getElem l] using a.2
  unfold missing
  rw [List.take_succ_eq_append_getElem l,e,List.filter_append,List.length_append]
  by_cases hx : x ∈ w <;> simp [hx]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
structure Counts (f : Assignment) (w : List Nat) : Prop where
  empty : ∀ x, x<64 → (f (H x) = true ↔ x ∉ w)
  count : ∀ b x j, x≤32 → 1≤j → j≤10 → (f (T b x j) = true ↔ j ≤ missing w b x)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
noncomputable def aux (w : List Nat) (f : Assignment) (n : Nat) :=
  if n ≤ 256 then f n else if n ≤ 320 then !(w.contains (n-257))
  else decide ((n-321)%10+1 ≤ missing w (decide (650 < n)) ((n-321)%330/10))
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem auxCounts (w : List Nat) (f : Assignment) : Counts (aux w f) w := by
  constructor
  · intro x hx
    rw [aux,if_neg (by unfold H;omega),if_pos (by unfold H;omega)]
    simp [H]
  intro b x j hx l u
  unfold aux T
  rw [if_neg (by omega),if_neg (by omega),decide_eq_true_eq]
  cases b <;> simp only [Bool.toNat_false,Bool.toNat_true]
  · rw [decide_eq_false (by omega),show (320+330*0+10*x+j-321)%330/10=x by omega,
        show (320+330*0+10*x+j-321)%10+1=j by omega]
  · rw [decide_eq_true (by omega),show (320+330*1+10*x+j-321)%330/10=x by omega,
        show (320+330*1+10*x+j-321)%10+1=j by omega]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem capC (h : Sheet p 6 w d) (c : Counts f w) (b : Bool) :
    Glued.Valid f (neg (T b 32 10)) := by
  apply negOk
  rw [ne_eq,c.count _ _ _ (by decide) (by decide) (by decide),finished h b]
  decide

end Higher.Six

-- SixClauses
namespace Higher.Six
open Wedge
open Wedge Glued
variable {p : Path} {d w : List Nat} {f : Assignment} {b : Bool} {x i j : Nat}
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem nextBound (a : next b i x) : x<64 := by
  have mem := List.mem_of_getElem? a.2
  exact List.mem_range.mp (List.mem_filter.mp mem).1
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem stay (h : Counts f w) (ok : i<32 ∧ 1≤j ∧ j≤10) :
    Glued.Valid f (neg (T b i j) ||| pos (T b (i+1) j)) := by
  by_cases a : f (T b i j)
  · obtain ⟨l,u,v⟩ := ok
    apply right;apply posOk
    rw [h.count _ _ _ (by omega) u v] at a
    rw [h.count _ _ _ (by omega) u v]
    have l' : i < (track b).length := by rw [trackLen];exact l
    have t : next b i ((track b)[i]) := ⟨l,List.getElem?_eq_getElem l'⟩
    rw [step _ t]; omega
  exact left (negOk a)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem first (h : Counts f w) (a : next b i x) :
    Glued.Valid f (neg (H x) ||| pos (T b (i+1) 1)) := by
  by_cases e : f (H x)
  · have := a.1
    apply right;apply posOk
    rw [h.count _ _ _ (by omega) (by decide) (by decide),step _ a,if_neg ((h.empty x (nextBound a)).mp e)]
    omega
  exact left (negOk e)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem inc (h : Counts f w) (a : next b i x) (l : 2≤j) (u : j≤10) :
    Glued.Valid f (neg (H x) ||| (neg (T b i (j-1)) ||| pos (T b (i+1) j))) := by
  by_cases e : f (H x)
  · apply right
    have := a.1
    by_cases q : f (T b i (j-1))
    · apply right;apply posOk
      rw [h.count _ _ _ (by omega) (by omega) (by omega)] at q
      rw [h.count _ _ _ (by omega) (by omega) u,step _ a,if_neg ((h.empty x (nextBound a)).mp e)]
      omega
    exact left (negOk q)
  exact left (negOk e)

end Higher.Six

-- SixAssignment
namespace Higher.Six
open Wedge
open Wedge Glued
open scoped Classical
variable {p : Path} {w d : List Nat}
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def E (x : Nat) := 129+x
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def D (x : Nat) := 193+x
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
noncomputable def early (p : Path) (d : List Nat) (n : Nat) : Bool :=
  if n≤128 then assign p n else if n≤192 then decide (isSixEnd p (n-129)) else decide (n-193 ∈ d)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
noncomputable def mid (p : Path) (d w : List Nat) (n : Nat) : Bool :=
  if n ≤ 980 then aux w (early p d) n else phase p (n-980)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
noncomputable def model (p : Path) (d w : List Nat) := extend p (mid p d w) 1108
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem small {u} (b : u≤980) :
    model p d w u = aux w (early p d) u := by
  unfold model extend
  rw [if_pos (by omega),mid,if_pos b]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem counters : Counts (model p d w) w := by
  constructor
  · intro x hx
    rw [small (by unfold H;omega)]
    exact (auxCounts _ _).empty _ hx
  intro b i j hi hj l
  have ub : T b i j ≤ 980 := by
    unfold T; cases b <;> simp only [Bool.toNat_true,Bool.toNat_false] <;> omega
  rw [small ub]
  exact (auxCounts _ _).count _ _ _ hi hj l
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem occ (x : Nat) (b : inside x) : model p d w x = assign p x := by
  unfold inside at b
  rw [small (by omega),aux,if_pos (by omega),early,if_pos b.2]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem labels : Labels (model p d w) (ind 1108) p 3 ∧ Labels (model p d w) (ind 1492) p 5 := by
  have a (x) (b : inside x) : mid p d w x = assign p x := by
    unfold inside at b
    rw [mid,if_pos (by omega),aux,if_pos (by omega),early,if_pos b.2]
  exact (extendLabels (n:=1108) (by decide) a).2
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem endE {x} (b : x<64) : model p d w (E x) = true ↔ isSixEnd p x := by
  unfold E
  rw [small (by omega),aux,if_pos (by omega),early,if_neg (by omega),if_pos (by omega),decide_eq_true_eq]
  simp
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem portD {x} (b : x<64) : model p d w (D x) = true ↔ x ∈ d := by
  unfold D
  rw [small (by omega),aux,if_pos (by omega),early,if_neg (by omega),if_neg (by omega),decide_eq_true_eq]
  simp
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem endC (h : Sheet p 6 w d) (c : crossings p = 6) (x y : Nat)
    (ok : x<64 ∧ y<64 ∧ odd6 x = odd6 y ∧ x≠y) :
    Glued.Valid (model p d w) (neg (E x) ||| neg (E y)) := by
  by_cases a : model p d w (E x)
  · exact right (negOk (fun b => ok.2.2.2 (singleByColor h c ((endE ok.1).mp a)
      ((endE ok.2.1).mp b) ok.2.2.1)))
  exact left (negOk a)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem extraC (h : Sheet p 6 w d) {r} (s : r ⊆ d) (n : r.Nodup) (l : r.length=4)
    (a : Nat) (xs : List Nat) (ok : ∀ x ∈ sixChoices r, x≠a → x ∈ xs) :
    Glued.Valid (model p d w) (lits (fun x => pos (D x)) xs) := by
  obtain ⟨x,hx,y,hy,ne,m⟩ := exactExtras h s n l
  have use (v : Nat) (z : v ∈ sixChoices r) (e : v ≠ a) (v0 : v ∈ x::y::r) :
      Glued.Valid (model p d w) (lits (fun x => pos (D x)) xs) :=
    anyOk (g:=fun x => pos (D x)) (ok v z e)
      (posOk ((portD (List.mem_range.mp (List.mem_filter.mp z).1)).mpr (m.mem_iff.mpr v0)))
  by_cases b : x = a
  · exact use y hy (by omega) (by simp)
  exact use x hx b (by simp)

end Higher.Six

-- SixGraph
namespace Higher.Glued
open Wedge
open Wedge
variable {p : Path} {w d : List Nat}
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def triple (x : Nat) (ns : List Nat) := inside x ∧ ns.Nodup ∧ ns.length=3 ∧
  ∀ y ∈ ns, inside y ∧ near x y = true
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
instance (x ns) : Decidable (triple x ns) := by unfold triple; infer_instance
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem upper (h : Good p) (x ns) (ok : triple x ns)
    (a : assign p x) (all : ∀ y ∈ ns, assign p y = true) : False := by
  obtain ⟨i,rfl⟩ := (hit ok.1).mp a
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(i.val+1)%52,by omega⟩
  have sub : ns ⊆ [idAt p l,idAt p r] := by
    intro y hy
    obtain ⟨b,e⟩ := ok.2.2.2 y hy
    obtain ⟨j,rfl⟩ := (hit b).mp (all y hy)
    rcases (edge h i j).mp e with f|f
    · have : j=r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show i.val+1<52 by omega)];omega)
      simp [this]
    · have : j=l := Fin.ext (by simp [l];omega)
      simp [this]
  have a := ok.2.1.length_le_of_subset sub
  rw [ok.2.2.1] at a
  contradiction

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def six (x : Nat) (ns : List Nat) := inside x ∧ ns.Nodup ∧ ns.length=6 ∧
  ∀ y ∈ ns, inside y ∧ near x y = true
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
instance (x ns) : Decidable (six x ns) := by unfold six; infer_instance
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem sixCap {x : Nat} {ys : List Nat} (nd : ys.Nodup) (ad : ∀ y ∈ ys, adjacent x y) :
    ys.length ≤ 6 := by
  apply List.Nodup.length_le_of_subset nd (l₂:=[1,2,4,8,16,32].map (fun z => x ^^^ z))
  intro y hy
  exact List.mem_map.mpr ⟨x ^^^ y,List.contains_iff_mem.mp (ad y hy),
    by rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem cap7 (x : Nat) (bx : inside x) (ys : List Nat) (nd : ys.Nodup)
    (ad : ∀ y ∈ ys, inside y ∧ near x y = true) : ys.length ≤ 7 := by
  let l := slot (project x) (1-sheet x) ::
    [1,2,4,8,16,32].map (fun z => slot (project x ^^^ z) (sheet x))
  apply List.Nodup.length_le_of_subset nd (l₂:=l)
  intro y hy
  obtain ⟨b,e⟩ := ad y hy
  unfold near at e
  split at e
  · rename_i a
    exact List.mem_cons.mpr (.inr (List.mem_map.mpr ⟨_,List.contains_iff_mem.mp e,by
      rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor,a,inv b]⟩))
  · rename_i a
    have eq : 1-sheet x = sheet y := by
      unfold inside at b bx
      unfold sheet at *
      omega
    exact List.mem_cons.mpr (.inl (by rw [beq_iff_eq.mp e,eq,inv b]))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem lower (h : Sheet p 6 w d) (c : crossings p = 6) (x ns) (ok : six x ns) (a : assign p x) :
    (sheet x = 0 ∧ isSixEnd p (project x)) ∨ ∃ y ∈ ns, assign p y = true := by
  obtain ⟨i,rfl⟩ := (hit ok.1).mp a
  rw [proj,side]
  by_cases l : i=0
  · subst i
    exact .inl ⟨by simp [layer],Or.inl rfl⟩
  by_cases r : i=51
  · subst i
    exact .inl ⟨(sixEnds h c).1,Or.inr rfl⟩
  right
  let u : Fin 52 := ⟨i.val-1,by omega⟩
  let v : Fin 52 := ⟨i.val+1,by omega⟩
  have ui : u.val+1=i.val := by simp [u];omega
  have iv : i.val+1=v.val := rfl
  apply Classical.byContradiction
  intro no
  have miss (j) : idAt p j ∉ ns := fun m => no ⟨_,m,(hit (bounds p j)).mpr ⟨j,rfl⟩⟩
  have ne : idAt p u ≠ idAt p v := fun e => by have := inj h.good e; omega
  have nd : (idAt p u :: idAt p v :: ns).Nodup := List.nodup_cons.mpr
    ⟨by simp [ne,miss],List.nodup_cons.mpr ⟨miss v,ok.2.1⟩⟩
  have z := cap7 _ ok.1 _ nd (by
    intro y hy
    rcases List.mem_cons.mp hy with rfl|m
    · exact ⟨bounds _ _,(edge h.good _ _).mpr (.inr ui)⟩
    rcases List.mem_cons.mp m with rfl|m
    · exact ⟨bounds _ _,(edge h.good _ _).mpr (.inl iv)⟩
    exact ok.2.2.2 _ m)
  simp [ok.2.2.1] at z


open Higher.Six
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem upperC (h : Sheet p 6 w d) (x ns) (ok : triple x ns) :
    Valid (model p d w) (neg x ||| lits neg ns) := by
  by_cases a : model p d w x
  · apply right
    apply Classical.byContradiction
    intro no
    rw [occ _ ok.1] at a
    apply upper h.good x ns ok a
    intro y hy
    rw [←occ (d:=d) (w:=w) _ (ok.2.2.2 y hy).1]
    exact Classical.byContradiction (fun ne => no (anyOk (g:=neg) hy (negOk ne)))
  exact left (negOk a)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem lowerC (h : Sheet p 6 w d) (c : crossings p = 6) (x ns) (ok : six x ns) :
    Valid (model p d w) ((neg x ||| lits pos ns) ||| (if sheet x = 0 then pos (E (project x)) else 0)) := by
  by_cases a : model p d w x
  · rw [occ _ ok.1] at a
    rcases lower h c x ns ok a with ⟨e,z⟩|⟨y,hy,r⟩
    · apply right
      rw [if_pos e]
      exact posOk ((endE (by unfold project;omega)).mpr z)
    · apply left;apply right;apply anyOk (g:=pos) hy;apply posOk
      rw [occ _ (ok.2.2.2 y hy).1]
      exact r
  exact left (left (negOk a))
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem gluedC (h : Sheet p 6 w d) (xs) (ok : cycleOK xs) :
    Valid (model p d w) (lits neg xs) := by
  apply Classical.byContradiction
  intro no
  apply forest h.good xs ok
  intro x hx
  have b := ok.2.2 x hx
  rw [←occ (d:=d) (w:=w) x ⟨b.1,b.2.1⟩]
  exact Classical.byContradiction (fun ne => no (anyOk (g:=neg) hx (negOk ne)))

end Higher.Glued

-- SixLink
namespace Higher.Glued
open Wedge
open Wedge Higher.Six
variable {p : Path} {d w : List Nat} (h : Sheet p 6 w d)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem occSlot (x s : Nat) (b : x<64) (u : s<2) :
    model p d w (slot x s) = true ↔ Seen p x s := by
  rw [occ _ (by unfold inside slot;omega),cell b u]
include h
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem pinC (x s : Nat) (a : x ∈ d) (u : s<2) : Valid (model p d w) (pos (slot x s)) := by
  have b := (compatible h).2.2.1 x a
  apply posOk
  rw [occSlot _ _ b u]
  obtain ⟨i,j,_,l,r,dif⟩ := (h.ports x).mp a
  have ne := mt (layer_eq p i j).mp dif
  have := layer_lt p i
  have := layer_lt p j
  by_cases e : layer p i = s
  · exact ⟨i,l,e⟩
  exact ⟨j,r,by omega⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem dblC (x s : Nat) (ok : x<64 ∧ s<2) :
    Valid (model p d w) (neg (D x) ||| pos (slot x s)) := by
  by_cases a : model p d w (D x)
  · exact right (pinC h x s ((portD ok.1).mp a) ok.2)
  exact left (negOk a)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def notD (x : Nat) := neg (slot x 0) ||| neg (slot x 1)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem absentC (x : Nat) (b : x<64) (no : x ∉ d) : Valid (model p d w) (notD x) := by
  unfold notD
  by_cases a : model p d w (slot x 0)
  · apply right;apply negOk;intro u
    rw [occSlot _ _ b (by decide)] at a
    rw [occSlot _ _ b (by decide)] at u
    obtain ⟨i,l,v⟩ := a
    obtain ⟨j,r,w'⟩ := u
    have dif : (p i).1 ≠ (p j).1 := fun e => by have := (layer_eq _ _ _).mpr e; omega
    apply no
    apply (h.ports x).mpr
    rcases Higher.close h.good (l.trans r.symm) with e|e|e
    · exact False.elim (dif (congrArg (fun a => (p a).1) e))
    · exact ⟨i,j,e,l,r,dif⟩
    exact ⟨j,i,e,r,l,Ne.symm dif⟩
  exact left (negOk a)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem noThree {r} (sub : r ⊆ d) (nd : r.Nodup) (len : r.length=4)
    (x y z : Nat) (ok : x<64 ∧ y<64 ∧ z<64 ∧ x ∉ r ∧ y ∉ r ∧ z ∉ r ∧ x<y ∧ y<z) :
    Valid (model p d w) (notD x ||| (notD y ||| notD z)) := by
  obtain ⟨a,b,c,u,v,k,l,t⟩ := ok
  obtain ⟨i,_,j,_,ne,m⟩ := exactExtras h sub nd len
  by_cases hx : x ∈ d
  · apply right
    by_cases hy : y ∈ d
    · apply right; apply absentC h z c
      intro hz
      rw [m.mem_iff] at hx hy hz
      simp only [List.mem_cons,u,v,k,or_false] at hx hy hz
      rcases hx with ex|ex <;> rcases hy with ey|ey <;> rcases hz with ez|ez <;> omega
    exact left (absentC h _ b hy)
  exact left (absentC h _ a hx)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem presentC (x : Nat) (b : x<64) (a : x ∈ w) :
    Valid (model p d w) (pos (slot x 0) ||| pos (slot x 1)) := by
  obtain ⟨i,rfl⟩ := (h.seen x).mp a
  have := layer_lt p i
  by_cases e : layer p i = 0
  · exact left (posOk ((occSlot _ _ b (by decide)).mpr ⟨i,rfl,e⟩))
  exact right (posOk ((occSlot _ _ b (by decide)).mpr ⟨i,rfl,by omega⟩))
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem holeC (x : Nat) (b : x<64) :
    Valid (model p d w) ((pos (slot x 0) ||| pos (slot x 1)) ||| pos (H x)) := by
  by_cases a : x ∈ w
  · exact left (presentC h _ b a)
  exact right (posOk ((Six.counters.empty _ b).mpr a))

end Higher.Glued

-- SixPhase
namespace Higher.Glued
open Wedge
open Wedge
open Higher.Six
variable {p : Path}
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem phaseSix (g : Good p) (t0 d : List Nat) (x y z : Nat)
    (t : turn x y z) (sign : Bool) :
    Valid (model p d t0)
      (lits neg [x,y,z] ||| lits (if sign then pos else neg) [980+x,980+z]) := by
  let f := model p d t0
  have same (v : Nat) (bv : inside v) : f v = assign p v := by
    exact occ v bv
  have ext (v : Nat) (bv : inside v) : f (980+v) = phase p v := by
    unfold inside at bv
    unfold f model extend
    rw [if_pos (by omega),mid,if_neg (by omega),Nat.add_sub_cancel_left]
  by_cases a : assign p x
  · by_cases b : assign p y
    · by_cases c : assign p z
      · apply right
        have ne := opposite g t a b c
        rw [←ext x t.1,←ext z t.2.2.1] at ne
        cases sign <;> simp only [Bool.false_eq_true,↓reduceIte]
        · by_cases h : f (980+x)
          · exact anyOk (x:=980+z) (by simp) (negOk (fun hz => ne (h.trans hz.symm)))
          · exact anyOk (x:=980+x) (by simp) (negOk h)
        · by_cases h : f (980+x)
          · exact anyOk (x:=980+x) (by simp) (posOk h)
          · exact anyOk (x:=980+z) (by simp) (posOk (by apply Classical.byContradiction; intro hz; exact ne ((Bool.eq_false_iff.mpr h).trans (Bool.eq_false_iff.mpr hz).symm)))
      · apply left; exact anyOk (x:=z) (by simp) (negOk (by change f z ≠ true; rw [same z t.2.2.1]; exact c))
    · apply left; exact anyOk (x:=y) (by simp) (negOk (by change f y ≠ true; rw [same y t.2.1]; exact b))
  · apply left; exact anyOk (x:=x) (by simp) (negOk (by change f x ≠ true; rw [same x t.1]; exact a))

end Higher.Glued

-- SixPair
namespace Higher.Glued
open Wedge
open Wedge Higher.Six
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def trouble (x s : Nat) := x ∈ Slack.side true ∧ s<2 ∧ Slack.mult [0,12,48] x ≠ 1
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
instance (x s) : Decidable (trouble x s) := by unfold trouble;infer_instance
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def fixC (x s : Nat) :=
  if Slack.mult [0,12,48] x = 0 then pos (slot x 0) ||| pos (slot x 1) else neg (slot x s)
variable {p : Path} {d w : List Nat} (h : Sheet p 6 w d)
include h
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem repair (x s : Nat) (e : trouble x s) (r : Slack.regular [0,12,48] w x) :
    Valid (model p d w) (fixC x s) := by
  have b : x<64 := List.mem_range.mp (List.mem_filter.mp e.1).1
  unfold Slack.regular Slack.penalty at r
  unfold fixC
  split
  · rename_i z
    apply presentC h x b
    apply Classical.byContradiction;intro m
    simp [m,z] at r
  · rename_i z
    have v := e.2.2
    apply negOk;intro a
    obtain ⟨i,a,_⟩ := (occSlot _ _ b e.2.1).mp a
    have hx := (h.seen x).mpr ⟨i,a⟩
    simp [hx] at r
    omega
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem pairC (sub : [0,12,48] ⊆ d) (x s y a : Nat)
    (ok : trouble x s ∧ trouble y a ∧ x ≠ y) :
    Valid (model p d w) (fixC x s ||| fixC y a) := by
  rcases twoHoles h sub x ok.1.1 y ok.2.1.1 ok.2.2 with r|r
  · exact left (repair h x s ok.1 r)
  exact right (repair h y a ok.2.1 r)

end Higher.Glued

-- Forty
namespace Higher.Forty
open Wedge
open Wedge Higher.Glued Higher.Six Higher.Slack
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def cost (s : List Nat) (x : Nat) := if mult s x = 0 then 1 else mult s x - 1
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def lit (s : List Nat) (x a : Nat) :=
  if mult s x = 0 then pos (slot x 0) ||| pos (slot x 1) else neg (slot x a)
variable {p : Path} {w d : List Nat} (h : Sheet p 6 w d) {s : List Nat}
include h
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem pay (x a : Nat) (b : x ∈ side true) (u : a < 2)
    (fail : ¬ Glued.Valid (model p d w) (lit s x a)) :
    cost s x ≤ penalty s w x := by
  have xb : x<64 := List.mem_range.mp (List.mem_filter.mp b).1
  unfold cost penalty
  unfold lit at fail
  by_cases r : w.contains x = true
  · rw [if_pos r]
    split
    · rename_i m
      rw [if_pos m] at fail
      exact False.elim (fail (presentC h _ xb (List.contains_iff_mem.mp r)))
    · exact Nat.le_refl _
  · rw [if_neg r]
    split
    · exact Nat.le_refl _
    · rename_i m
      rw [if_neg m] at fail
      exfalso
      apply fail
      apply negOk
      intro t
      obtain ⟨i,e,_⟩ := (occSlot _ _ xb u).mp t
      exact r (List.contains_iff_mem.mpr ((h.seen x).mpr ⟨i,e⟩))
omit h in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem tripleLoss (s w : List Nat) (x y z : Nat) (l : List Nat)
    (a : x ∈ l) (b : y ∈ l) (c : z ∈ l) (ab : x ≠ y) (ac : x ≠ z) (bc : y ≠ z) :
    penalty s w x + penalty s w y + penalty s w z ≤ (l.map (penalty s w)).sum := by
  induction l with
  | nil => simp at a
  | cons j l ih =>
    rw [List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp a with rfl|ax
    ·
      have := pair s w l y z ((List.mem_cons.mp b).resolve_left (Ne.symm ab))
        ((List.mem_cons.mp c).resolve_left (Ne.symm ac)) bc
      omega
    rcases List.mem_cons.mp b with rfl|byy
    · have := pair s w l x z ax ((List.mem_cons.mp c).resolve_left (Ne.symm bc)) ac
      omega
    rcases List.mem_cons.mp c with rfl|cz
    · have := pair s w l x y ax byy ab
      omega
    have := ih ax byy cz
    omega
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem budget (sub : s ⊆ d) {k : Nat} (e : pool s (side true) + k = 9 + 2*s.length) :
    ((side true).map (penalty s w)).sum ≤ k := by
  have t := cut h _ sub true
  unfold losses at t
  rw [sumLoss] at t
  change pool s (side true) + _ ≤ 9 + 2*s.length at t
  omega
variable {k : Nat} (lim : ((side true).map (penalty s w)).sum ≤ k)
include lim
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem one (x a : Nat) (ok : x ∈ side true ∧ a<2 ∧ k < cost s x) :
    Glued.Valid (model p d w) (lit s x a) := by
  apply Classical.byContradiction;intro n
  have := pay h x a ok.1 ok.2.1 n
  have := point s w _ x ok.1
  omega
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem two (x a y b : Nat)
    (ok : x ∈ side true ∧ a<2 ∧ y ∈ side true ∧ b<2 ∧ x≠y ∧ k < cost s x + cost s y) :
    Glued.Valid (model p d w) (lit s x a ||| lit s y b) := by
  rcases ok with ⟨X,A,Y,B,N,H⟩
  apply Classical.byContradiction;intro n
  have i := pay (s:=s) h x a X A (fun v => n (left v))
  have j := pay (s:=s) h y b Y B (fun v => n (right v))
  have := pair s w _ x y X Y N
  omega
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem three (x a y b z c : Nat)
    (ok : x ∈ side true ∧ a<2 ∧ y ∈ side true ∧ b<2 ∧ z ∈ side true ∧ c<2 ∧
      x≠y ∧ x≠z ∧ y≠z ∧ k < cost s x + cost s y + cost s z) :
    Glued.Valid (model p d w) (lit s x a ||| (lit s y b ||| lit s z c)) := by
  rcases ok with ⟨X,A,Y,B,Z,C,N,M,L,H⟩
  apply Classical.byContradiction;intro n
  have i := pay (s:=s) h x a X A (fun v => n (left v))
  have j := pay (s:=s) h y b Y B (fun v => n (right (left v)))
  have t := pay (s:=s) h z c Z C (fun v => n (right (right v)))
  have := tripleLoss s w x y z _ X Y Z N M L
  omega

end Higher.Forty

-- Family
namespace Higher.Family
open Wedge
open Wedge Glued Six
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
abbrev Pairs := List (Nat × Nat)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def Done (r : List Nat) (ps : Pairs) := ∀ q ∈ ps, Banned 6 (r ++ [q.1,q.2])
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
def Fits (r : List Nat) (ps : Pairs) (d : List Nat) :=
  ∃ q ∈ ps, d.Perm (r ++ [q.1,q.2])
variable {r d w : List Nat} {ps : Pairs} {p : Path}
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem pickC (fit : Fits r ps d) (xs : List Nat)
    (ok : ∀ q ∈ ps, ∃ x ∈ xs, x < 64 ∧ x ∈ [q.1,q.2]) :
    Glued.Valid (model p d w) (lits (fun x => pos (D x)) xs) := by
  obtain ⟨q,hq,e⟩ := fit
  obtain ⟨x,m,b,v⟩ := ok q hq
  exact anyOk (g:=fun x => pos (D x)) m
    (posOk ((portD b).mpr (e.mem_iff.mpr (List.mem_append.mpr (.inr v)))))
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem edgeC (fit : Fits r ps d) (a : Nat) (xs : List Nat)
    (ok : a < 64 ∧ ∀ q ∈ ps, a ∈ r ++ [q.1,q.2] → ∃ x ∈ xs, x < 64 ∧ x ∈ [q.1,q.2]) :
    Glued.Valid (model p d w) (neg (D a) ||| lits (fun x => pos (D x)) xs) := by
  by_cases u : model p d w (D a)
  · obtain ⟨q,hq,e⟩ := fit
    obtain ⟨x,m,b,v⟩ := ok.2 q hq (e.mem_iff.mp ((portD ok.1).mp u))
    exact right (anyOk (g:=fun x => pos (D x)) m
      (posOk ((portD b).mpr (e.mem_iff.mpr (List.mem_append.mpr (.inr v))))))
  exact left (negOk u)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem gone (h : Sheet p 6 w d) (fit : Fits r ps d) (x : Nat)
    (ok : x<64 ∧ ∀ q ∈ ps, x ∉ r ++ [q.1,q.2]) :
    Glued.Valid (model p d w) (notD x) := by
  obtain ⟨q,hq,e⟩ := fit
  exact absentC h x ok.1 (fun m => ok.2 q hq (e.mem_iff.mp m))
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem doneOf (nd : ∀ q ∈ ps, (r ++ [q.1,q.2]).Nodup) (len : r.length=4)
    (f : ∀ {p : Path} {d w}, Sheet p 6 w d → crossings p = 6 → r ⊆ d → Fits r ps d → False) :
    Done r ps := by
  intro q hq p g e dbl
  obtain ⟨w,d,h⟩ := sheetOf g
  rw [e] at h
  have sub : r ++ [q.1,q.2] ⊆ d := fun x hx => (h.ports x).mpr (dbl x hx)
  have z : d ⊆ r ++ [q.1,q.2] := by
    intro x hx
    apply Classical.byContradiction;intro bad
    have t := (List.nodup_cons.mpr ⟨bad,nd _ hq⟩).length_le_of_subset
      (show x :: (r ++ [q.1,q.2]) ⊆ d from fun y hy => by
        rcases List.mem_cons.mp hy with rfl | m
        · exact hx
        · exact sub m)
    simp [len,h.size] at t
  exact f h e (fun x hx => sub (List.mem_append.mpr (.inl hx)))
    ⟨q,hq,List.perm_ext_iff_of_nodup h.distinct (nd _ hq) |>.mpr (fun _ => ⟨fun m => z m,fun m => sub m⟩)⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem capacity {s t : List Nat} (sub : t ⊆ s) (b : Bool)
    (col : ∀ x ∈ t, odd6 x = b) (big : 2*t.length + 9 < cube.countP (Wedge.near t)) :
    Banned 6 s := by
  intro p g e dbl
  obtain ⟨w,d,h⟩ := sheetOf g
  rw [e] at h
  exact Nat.not_lt.mpr (h.cut t (fun x hx => (h.ports x).mpr (dbl x (sub hx))) b col) big

end Higher.Family

namespace Replay
def Sat (f : Nat → Bool) (m : Nat) := ∃ i, m.testBit i = true ∧ f (i/2) = (i%2 == 0)
def merge (x y k : Nat) := (x ^^^ 2^(2*k)) ||| (y ^^^ 2^(2*k+1))
theorem correct {f : Nat → Bool} {x y : Nat} (a : Sat f x) (b : Sat f y) (k : Nat) : Sat f (merge x y k) := by
  obtain ⟨i,h,e⟩ := a
  obtain ⟨j,g,d⟩ := b
  by_cases u : 2*k=i
  · by_cases v : 2*k+1=j
    · subst i j
      rw [show 2*k/2=k by omega,show 2*k%2=0 by omega] at e
      rw [show (2*k+1)/2=k by omega,show (2*k+1)%2=1 by omega] at d
      simp_all
    · exact ⟨j,by simp [merge,Nat.testBit_or,Nat.testBit_xor,v,g],d⟩
  · exact ⟨i,by simp [merge,Nat.testBit_or,Nat.testBit_xor,u,h],e⟩
inductive Store where
 | tip : Nat → Store
 | fork : Store → Store → Store
def get : Store → Nat → Nat
 | .tip v, _ => v
 | .fork a b, i => if i%2 = 0 then get a (i/2) else get b (i/2)
def Good (f : Nat → Bool) (s : Store) := ∀ i, Sat f (get s i)
def Claims (f : Nat → Bool) : Store → Prop
 | .tip n => Sat f n
 | .fork a b => Claims f a ∧ Claims f b
theorem init {s : Store} {f : Nat → Bool} (h : Claims f s) : Good f s := by
  induction s with
  | tip m => exact fun _ => h
  | fork a b left right =>
    rw [Claims] at h
    intro i
    rw [get]
    split
    · exact left h.1 _
    · exact right h.2 _
def readBits : Nat → Nat → Nat
 | 0,_ => 0
 | n+1,v => if v=0 then 0 else (1 <<< (v%2048)) ||| readBits n (v/2048)
end Replay


namespace ReplayFast

private theorem lsb_pow2 (m : Nat) (hm : m ≠ 0) :
    ∃ j, m.testBit j = true ∧ m ^^^ (m &&& (m - 1)) = 2 ^ j := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases hodd : m % 2 = 1
    · refine ⟨0, by simp [Nat.testBit_zero, hodd], ?_⟩
      apply Nat.eq_of_testBit_eq
      intro k
      rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow]
      cases k with
      | zero =>
        have h0 : (m - 1) % 2 = 0 := by omega
        simp [Nat.testBit_zero, hodd, h0]
      | succ k =>
        have hdiv : (m - 1) / 2 = m / 2 := by omega
        rw [Nat.testBit_succ, Nat.testBit_succ, hdiv]
        cases (m / 2).testBit k <;> simp
    · have heven : m % 2 = 0 := by omega
      have hk_pos : m / 2 ≠ 0 := by omega
      have hk_lt : m / 2 < m := by omega
      obtain ⟨j, hj_bit, hj_eq⟩ := ih (m / 2) hk_lt hk_pos
      refine ⟨j + 1, by simp [Nat.testBit_succ, hj_bit], ?_⟩
      apply Nat.eq_of_testBit_eq
      intro k
      rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow]
      cases k with
      | zero =>
        have h0 : (m - 1) % 2 = 1 := by omega
        simp [Nat.testBit_zero, heven, h0]
      | succ k =>
        have hdiv : (m - 1) / 2 = m / 2 - 1 := by omega
        have hk_eq := congrArg (fun v => v.testBit k) hj_eq
        rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow] at hk_eq
        rw [Nat.testBit_succ, Nat.testBit_succ, hdiv, hk_eq]
        simp

def evenMaskSmall (n : Nat) : Nat := (4 ^ n - 1) / 3

private theorem evenMaskSmall_succ (n : Nat) : evenMaskSmall (n + 1) = 1 + 4 * evenMaskSmall n := by
  have hdiv : ∀ t, 3 ∣ (4 ^ t - 1) := by
    intro t
    induction t with
    | zero => exact ⟨0, rfl⟩
    | succ k ih =>
      obtain ⟨q, hq⟩ := ih
      have hgk : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by decide)
      refine ⟨4 * q + 1, ?_⟩
      rw [Nat.pow_succ, Nat.mul_comm]
      omega
  unfold evenMaskSmall
  have h4 : 4 ^ (n + 1) = 4 * 4 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
  have hge : 1 ≤ 4 ^ n := Nat.one_le_pow n 4 (by decide)
  obtain ⟨q, hq⟩ := hdiv n
  omega

private theorem evenMaskSmall_even (n : Nat) : ∀ k, (evenMaskSmall n).testBit k = true → k % 2 = 0 := by
  induction n with
  | zero => intro k hk; simp [evenMaskSmall] at hk
  | succ n ih =>
    intro k hk
    rw [evenMaskSmall_succ] at hk
    match k with
    | 0 => rfl
    | 1 =>
      have : (1 + 4 * evenMaskSmall n).testBit 1 = false := by
        rw [Nat.testBit_succ]
        have h1 : (1 + 4 * evenMaskSmall n) / 2 = 2 * evenMaskSmall n := by omega
        rw [h1, Nat.testBit_zero]
        have h2 : (2 * evenMaskSmall n) % 2 = 0 := by omega
        simp [h2]
      rw [this] at hk; cases hk
    | k + 2 =>
      rw [Nat.testBit_succ, Nat.testBit_succ] at hk
      have hdiv : (1 + 4 * evenMaskSmall n) / 2 / 2 = evenMaskSmall n := by omega
      rw [hdiv] at hk
      have := ih k hk
      omega

def evenMask : Nat → Nat
  | 0 => 0
  | n + 1 => evenMaskSmall 64 ||| (evenMask n <<< 128)

private theorem evenMask_even (n : Nat) : ∀ k, (evenMask n).testBit k = true → k % 2 = 0 := by
  induction n with
  | zero => intro k hk; simp [evenMask] at hk
  | succ n ih =>
    intro k hk
    rw [evenMask, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true] at hk
    rcases hk with h1 | h2
    · exact evenMaskSmall_even 64 k h1
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
      have := ih (k - 128) h2.2
      omega

private theorem or_sound {f : Nat → Bool} {x y : Nat} (a : Replay.Sat f x) : Replay.Sat f (x ||| y) := by
  obtain ⟨i, h, e⟩ := a
  exact ⟨i, by simp [Nat.testBit_or, h], e⟩

def res (mask x y : Nat) : Nat :=
  let m := (x &&& (y >>> 1)) &&& mask
  if m != 0 then
    let p := m ^^^ (m &&& (m - 1))
    (x ^^^ p) ||| (y ^^^ (p * 2))
  else
    let m2 := ((x >>> 1) &&& y) &&& mask
    if m2 != 0 then
      let p := m2 ^^^ (m2 &&& (m2 - 1))
      (y ^^^ p) ||| (x ^^^ (p * 2))
    else
      x ||| y

theorem res_sound {f : Nat → Bool} {n x y : Nat} (a : Replay.Sat f x) (b : Replay.Sat f y) :
    Replay.Sat f (res (evenMask n) x y) := by
  unfold res; dsimp only; split
  · rename_i hm
    have hm0 : ((x &&& (y >>> 1)) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm
    obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
    have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
    have hev : j % 2 = 0 := evenMask_even n j hmask
    have hj2 : j = 2 * (j / 2) := by omega
    rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
    exact Replay.correct a b (j / 2)
  · split
    · rename_i hm2
      have hm0 : (((x >>> 1) &&& y) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm2
      obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
      have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
      have hev : j % 2 = 0 := evenMask_even n j hmask
      have hj2 : j = 2 * (j / 2) := by omega
      rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
      exact Replay.correct b a (j / 2)
    · exact or_sound a

inductive Store4 where
  | tip : Nat → Store4
  | node : Store4 → Store4 → Store4 → Store4 → Store4
  deriving DecidableEq

def get4 : Store4 → Nat → Nat
  | .tip v, _ => v
  | .node a b c d, i =>
    let r := i % 4; let q := i / 4
    if r < 2 then if r == 0 then get4 a q else get4 b q
    else if r == 2 then get4 c q else get4 d q

def put4 : Nat → Store4 → Nat → Nat → Store4
  | 0, _, _, x => .tip x
  | n + 1, .tip v, i, x =>
    let t := Store4.tip v; let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n t q x) t t t else .node t (put4 n t q x) t t
    else
      if r == 2 then .node t t (put4 n t q x) t else .node t t t (put4 n t q x)
  | n + 1, .node a b c d, i, x =>
    let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n a q x) b c d else .node a (put4 n b q x) c d
    else
      if r == 2 then .node a b (put4 n c q x) d else .node a b c (put4 n d q x)

def Good4 (f : Nat → Bool) (s : Store4) : Prop := ∀ i, Replay.Sat f (get4 s i)

theorem put4_sound {f : Nat → Bool} (n : Nat) {s : Store4} (h : Good4 f s) (i : Nat) {x : Nat} (hx : Replay.Sat f x) :
    Good4 f (put4 n s i x) := by
  induction n generalizing s i with
  | zero => intro _; exact hx
  | succ n ih =>
    cases s with
    | tip v =>
      have hv : Good4 f (.tip v) := h
      have t := ih hv (i / 4)
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first | exact t (k / 4) | exact hv 0)
    | node a b c d =>
      have ha : Good4 f a := fun j => by
        have := h (4 * j); simpa [get4, show (4 * j) % 4 = 0 by omega, show (4 * j) / 4 = j by omega] using this
      have hb : Good4 f b := fun j => by
        have := h (4 * j + 1); simpa [get4, show (4 * j + 1) % 4 = 1 by omega, show (4 * j + 1) / 4 = j by omega] using this
      have hc : Good4 f c := fun j => by
        have := h (4 * j + 2); simpa [get4, show (4 * j + 2) % 4 = 2 by omega, show (4 * j + 2) / 4 = j by omega] using this
      have hd : Good4 f d := fun j => by
        have := h (4 * j + 3); simpa [get4, show (4 * j + 3) % 4 = 3 by omega, show (4 * j + 3) / 4 = j by omega] using this
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first
        | exact ih ha (i / 4) (k / 4) | exact ih hb (i / 4) (k / 4)
        | exact ih hc (i / 4) (k / 4) | exact ih hd (i / 4) (k / 4)
        | exact ha (k / 4) | exact hb (k / 4) | exact hc (k / 4) | exact hd (k / 4))

def fromStore2 : Replay.Store → Store4
  | .tip v => .tip v
  | .fork (.tip v) (.tip w) => .node (.tip v) (.tip w) (.tip v) (.tip w)
  | .fork (.tip v) (.fork b d) => .node (.tip v) (fromStore2 b) (.tip v) (fromStore2 d)
  | .fork (.fork a c) (.tip w) => .node (fromStore2 a) (.tip w) (fromStore2 c) (.tip w)
  | .fork (.fork a c) (.fork b d) => .node (fromStore2 a) (fromStore2 b) (fromStore2 c) (fromStore2 d)

theorem get4_fromStore2 (s : Replay.Store) : ∀ i, get4 (fromStore2 s) i = Replay.get s i := by
  match s with
  | .tip v => intro i; rfl
  | .fork (.tip v) (.tip w) =>
    intro i; simp only [fromStore2, get4, Replay.get]
    by_cases h0 : i % 4 = 0
    · have : i % 2 = 0 := by omega
      simp [h0, this]
    · by_cases h1 : i % 4 = 1
      · have : i % 2 = 1 := by omega
        simp [h1, this]
      · by_cases h2 : i % 4 = 2
        · have : i % 2 = 0 := by omega
          simp [h2, this]
        · have h3 : i % 4 = 3 := by omega
          have : i % 2 = 1 := by omega
          simp [h3, this]
  | .fork (.tip v) (.fork b d) =>
    intro i; simp only [fromStore2, get4, Replay.get]
    have ihb := get4_fromStore2 b (i / 4)
    have ihd := get4_fromStore2 d (i / 4)
    by_cases h0 : i % 4 = 0
    · have : i % 2 = 0 := by omega
      simp [h0, this]
    · by_cases h1 : i % 4 = 1
      · have h2 : i % 2 = 1 := by omega
        have h3 : (i / 2) % 2 = 0 := by omega
        have h4 : (i / 2) / 2 = i / 4 := by omega
        simp [h1, h2, h3, h4, ihb]
      · by_cases h2 : i % 4 = 2
        · have : i % 2 = 0 := by omega
          simp [h2, this]
        · have h3 : i % 4 = 3 := by omega
          have h4 : i % 2 = 1 := by omega
          have h5 : (i / 2) % 2 = 1 := by omega
          have h6 : (i / 2) / 2 = i / 4 := by omega
          simp [h3, h4, h5, h6, ihd]
  | .fork (.fork a c) (.tip w) =>
    intro i; simp only [fromStore2, get4, Replay.get]
    have iha := get4_fromStore2 a (i / 4)
    have ihc := get4_fromStore2 c (i / 4)
    by_cases h0 : i % 4 = 0
    · have h2 : i % 2 = 0 := by omega
      have h3 : (i / 2) % 2 = 0 := by omega
      have h4 : (i / 2) / 2 = i / 4 := by omega
      simp [h0, h2, h3, h4, iha]
    · by_cases h1 : i % 4 = 1
      · have : i % 2 = 1 := by omega
        simp [h1, this]
      · by_cases h2 : i % 4 = 2
        · have h3 : i % 2 = 0 := by omega
          have h4 : (i / 2) % 2 = 1 := by omega
          have h5 : (i / 2) / 2 = i / 4 := by omega
          simp [h2, h3, h4, h5, ihc]
        · have h3 : i % 4 = 3 := by omega
          have : i % 2 = 1 := by omega
          simp [h3, this]
  | .fork (.fork a c) (.fork b d) =>
    intro i; simp only [fromStore2, get4, Replay.get]
    have iha := get4_fromStore2 a (i / 4)
    have ihb := get4_fromStore2 b (i / 4)
    have ihc := get4_fromStore2 c (i / 4)
    have ihd := get4_fromStore2 d (i / 4)
    by_cases h0 : i % 4 = 0
    · have h2 : i % 2 = 0 := by omega
      have h3 : (i / 2) % 2 = 0 := by omega
      have h4 : (i / 2) / 2 = i / 4 := by omega
      simp [h0, h2, h3, h4, iha]
    · by_cases h1 : i % 4 = 1
      · have h2 : i % 2 = 1 := by omega
        have h3 : (i / 2) % 2 = 0 := by omega
        have h4 : (i / 2) / 2 = i / 4 := by omega
        simp [h1, h2, h3, h4, ihb]
      · by_cases h2 : i % 4 = 2
        · have h3 : i % 2 = 0 := by omega
          have h4 : (i / 2) % 2 = 1 := by omega
          have h5 : (i / 2) / 2 = i / 4 := by omega
          simp [h2, h3, h4, h5, ihc]
        · have h3 : i % 4 = 3 := by omega
          have h4 : i % 2 = 1 := by omega
          have h5 : (i / 2) % 2 = 1 := by omega
          have h6 : (i / 2) / 2 = i / 4 := by omega
          simp [h3, h4, h5, h6, ihd]

theorem good4_fromStore2 {f : Nat → Bool} {s : Replay.Store} (h : Replay.Good f s) :
    Good4 f (fromStore2 s) := fun i => by rw [get4_fromStore2]; exact h i

inductive Prog where
  | w4 : Nat → Nat → Nat → Nat → Prog
  | seq : Prog → Prog → Prog

def stepTok (depth : Nat) (mask : Nat) (st : Store4 × Nat) (tok : Nat) : Store4 × Nat :=
  let tag := tok &&& 3
  let slot := tok >>> 2
  if tag == 0 then st
  else if tag == 1 then (st.1, get4 st.1 slot)
  else if tag == 2 then (st.1, res mask st.2 (get4 st.1 slot))
  else (put4 depth st.1 slot st.2, st.2)

def stepWord (depth : Nat) (mask : Nat) (st : Store4 × Nat) (w : Nat) : Store4 × Nat :=
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  stepTok depth mask st (w >>> 15)

def runProg (depth : Nat) (mask : Nat) : Store4 × Nat → Prog → Store4 × Nat
  | st, .w4 a b c d =>
    let st := stepWord depth mask st a
    let st := stepWord depth mask st b
    let st := stepWord depth mask st c
    stepWord depth mask st d
  | st, .seq p q => runProg depth mask (runProg depth mask st p) q

theorem stepTok_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Replay.Sat f st.2) (tok : Nat) :
    Good4 f (stepTok depth (evenMask n) st tok).1 ∧ Replay.Sat f (stepTok depth (evenMask n) st tok).2 := by
  unfold stepTok; dsimp only; split
  · exact ⟨hs, ha⟩
  · split
    · exact ⟨hs, hs _⟩
    · split
      · exact ⟨hs, res_sound ha (hs _)⟩
      · exact ⟨put4_sound depth hs _ ha, ha⟩

theorem stepWord_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Replay.Sat f st.2) (w : Nat) :
    Good4 f (stepWord depth (evenMask n) st w).1 ∧ Replay.Sat f (stepWord depth (evenMask n) st w).2 := by
  unfold stepWord; dsimp only
  have h1 := stepTok_sound depth n hs ha (w &&& 32767)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 15) &&& 32767)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 15) >>> 15) &&& 32767)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 15) >>> 15) >>> 15)

theorem runProg_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Replay.Sat f st.2) (p : Prog) :
    Good4 f (runProg depth (evenMask n) st p).1 ∧ Replay.Sat f (runProg depth (evenMask n) st p).2 := by
  induction p generalizing st with
  | w4 a b c d =>
    unfold runProg; dsimp only
    have h1 := stepWord_sound depth n hs ha a
    have h2 := stepWord_sound depth n h1.1 h1.2 b
    have h3 := stepWord_sound depth n h2.1 h2.2 c
    exact stepWord_sound depth n h3.1 h3.2 d
  | seq p q ihp ihq =>
    unfold runProg
    have h1 := ihp hs ha
    exact ihq h1.1 h1.2

theorem finish_target {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    {m : Nat} (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = m) : Replay.Sat f m := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact h


def packedGroup : Nat → Nat → Prog
  | 0, x =>
    let mask : Nat := 1152921504606846975
    .w4 (x &&& mask) ((x >>> 60) &&& mask)
      ((x >>> 120) &&& mask) (x >>> 180)
  | d + 1, x =>
    let n := 240 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast
namespace DonorSeed
open Wedge Higher Higher.Glued Higher.Six Higher.Forty Higher.Slack
inductive Rule where
  | pin (x s : Nat)
  | up (x : Nat) (ns : List Nat)
  | low (x : Nat) (ns : List Nat)
  | cycle (xs : List Nat)
  | endpt (x y : Nat)
  | dbl (x s : Nat)
  | absent (x : Nat)
  | extra (a : Nat) (xs : List Nat)
  | pair (x s y a : Nat)
  | nth (x y z : Nat)
  | hole (x : Nat)
  | stayc (b : Bool) (i j : Nat)
  | firstc (b : Bool) (i x : Nat)
  | incc (b : Bool) (i j x : Nat)
  | capc (b : Bool)
  | phasec (x y z : Nat) (sign : Bool)
  | choose3 (x : Nat)
  | choose5 (x : Nat)
  | adj3 (x y i j : Nat)
  | adj5 (x y i j : Nat)
  | diff3 (x y z i : Nat)
  | diff5 (x y z i : Nat)
def Rule.good (root : List Nat) : Rule → Prop
  | .pin x s => x ∈ root ∧ s < 2
  | .up x ns => triple x ns
  | .low x ns => six x ns
  | .cycle xs => cycleOK xs
  | .endpt x y => x<64 ∧ y<64 ∧ odd6 x = odd6 y ∧ x≠y
  | .dbl x s => x<64 ∧ s<2
  | .absent x => x<64 ∧ x ∉ root ∧ x ∉ sixChoices root
  | .extra a xs => ∀ x ∈ sixChoices root, x≠a → x ∈ xs
  | .pair x s y a => trouble x s ∧ trouble y a ∧ x≠y
  | .nth x y z => x<64 ∧ y<64 ∧ z<64 ∧ x ∉ root ∧ y ∉ root ∧ z ∉ root ∧ x<y ∧ y<z
  | .hole x => x<64
  | .stayc b i j => i<32 ∧ 1≤j ∧ j≤10
  | .firstc b i x => next b i x
  | .incc b i j x => next b i x ∧ 2≤j ∧ j≤10
  | .capc b => True
  | .phasec x y z sign => turn x y z
  | .choose3 x => inside x
  | .choose5 x => inside x
  | .adj3 x y i j => touches x y ∧ i<3 ∧ j<3 ∧ ¬consecutive 3 i j
  | .adj5 x y i j => touches x y ∧ i<5 ∧ j<5 ∧ ¬consecutive 5 i j
  | .diff3 x y z i => turn x y z ∧ i<3
  | .diff5 x y z i => turn x y z ∧ i<5
instance (x y : Nat) : Decidable (touches x y) := by unfold touches inside; infer_instance
instance (m i j : Nat) : Decidable (consecutive m i j) := by unfold consecutive; infer_instance
instance (x s : Nat) : Decidable (trouble x s) := by unfold trouble; infer_instance
instance (root : List Nat) (r : Rule) : Decidable (r.good root) := by
  cases r <;> unfold Rule.good <;> infer_instance
def Rule.val : Rule → Nat
  | .pin x s => pos (slot x s)
  | .up x ns => neg x ||| lits neg ns
  | .low x ns => (neg x ||| lits pos ns) ||| (if sheet x = 0 then pos (E (project x)) else 0)
  | .cycle xs => lits neg xs
  | .endpt x y => neg (E x) ||| neg (E y)
  | .dbl x s => neg (D x) ||| pos (slot x s)
  | .absent x => notD x
  | .extra a xs => lits (fun x => pos (D x)) xs
  | .pair x s y a => fixC x s ||| fixC y a
  | .nth x y z => notD x ||| (notD y ||| notD z)
  | .hole x => (pos (slot x 0) ||| pos (slot x 1)) ||| pos (H x)
  | .stayc b i j => neg (T b i j) ||| pos (T b (i+1) j)
  | .firstc b i x => neg (H x) ||| pos (T b (i+1) 1)
  | .incc b i j x => neg (H x) ||| (neg (T b i (j-1)) ||| pos (T b (i+1) j))
  | .capc b => neg (T b 32 10)
  | .phasec x y z sign => lits neg [x,y,z] ||| lits (if sign then pos else neg) [980+x,980+z]
  | .choose3 x => neg x ||| lits pos ((List.range 3).map (ind 1108 x))
  | .choose5 x => neg x ||| lits pos ((List.range 5).map (ind 1492 x))
  | .adj3 x y i j => neg (ind 1108 x i) ||| neg (ind 1108 y j)
  | .adj5 x y i j => neg (ind 1492 x i) ||| neg (ind 1492 y j)
  | .diff3 x y z i => neg (ind 1108 x i) ||| (neg y ||| neg (ind 1108 z i))
  | .diff5 x y z i => neg (ind 1492 x i) ||| (neg y ||| neg (ind 1492 z i))
theorem Rule.sound {p : Path} {d w root : List Nat}
    (h : Sheet p 6 w d) (c : crossings p=6) (sub : root ⊆ d) (base : [0,12,48] ⊆ root)
    (rootND : root.Nodup) (rootLen : root.length=4)
    (r : Rule) (ok : r.good root) : Replay.Sat (model p d w) r.val := by
  change Higher.Glued.Valid (model p d w) r.val
  cases r with
  | pin x s =>
    simp only [Rule.good, Rule.val] at ok ⊢
    exact pinC h x s (sub ok.1) ok.2
  | up x ns =>
    simp only [Rule.good, Rule.val] at ok ⊢
    exact upperC h x ns ok
  | low x ns =>
    simp only [Rule.good, Rule.val] at ok ⊢
    exact lowerC h c x ns ok
  | cycle xs =>
    simp only [Rule.good, Rule.val] at ok ⊢
    exact gluedC h xs ok
  | endpt x y =>
    simp only [Rule.good, Rule.val] at ok ⊢
    exact endC h c x y ok
  | dbl x s =>
    simp only [Rule.good, Rule.val] at ok ⊢
    exact dblC h x s ok
  | absent x =>
    simp only [Rule.good, Rule.val] at ok ⊢
    apply absentC h x ok.1
    intro hx
    obtain ⟨u,hu,v,hv,ne,m⟩ := exactExtras h sub rootND rootLen
    rw [m.mem_iff] at hx
    rcases List.mem_cons.mp hx with rfl|q
    · exact ok.2.2 hu
    rcases List.mem_cons.mp q with rfl|q
    · exact ok.2.2 hv
    exact ok.2.1 q
  | extra a xs =>
    simp only [Rule.good, Rule.val] at ok ⊢
    exact extraC h sub rootND rootLen a xs ok
  | pair x s y a =>
    simp only [Rule.good, Rule.val] at ok ⊢
    exact pairC h (fun x hx => sub (base hx)) x s y a ok
  | nth x y z =>
    simp only [Rule.good, Rule.val] at ok ⊢
    exact noThree h sub rootND rootLen x y z ok
  | hole x =>
    simp only [Rule.good, Rule.val] at ok ⊢
    exact holeC h x ok
  | stayc b i j =>
    simp only [Rule.good, Rule.val] at ok ⊢
    exact stay counters ok
  | firstc b i x =>
    simp only [Rule.good, Rule.val] at ok ⊢
    exact first counters ok
  | incc b i j x =>
    simp only [Rule.good, Rule.val] at ok ⊢
    exact inc counters ok.1 ok.2.1 ok.2.2
  | capc b =>
    simp only [Rule.good, Rule.val] at ok ⊢
    exact capC h counters b
  | phasec x y z sign =>
    simp only [Rule.good, Rule.val] at ok ⊢
    exact phaseSix h.good w d x y z ok sign
  | choose3 x =>
    simp only [Rule.good, Rule.val] at ok ⊢
    exact chooseC _ _ labels.1 (by decide) ok
  | choose5 x =>
    simp only [Rule.good, Rule.val] at ok ⊢
    exact chooseC _ _ labels.2 (by decide) ok
  | adj3 x y i j =>
    simp only [Rule.good, Rule.val] at ok ⊢
    exact adjacentC _ _ labels.1 h.good ok.1 ok.2.1 ok.2.2.1 ok.2.2.2
  | adj5 x y i j =>
    simp only [Rule.good, Rule.val] at ok ⊢
    exact adjacentC _ _ labels.2 h.good ok.1 ok.2.1 ok.2.2.1 ok.2.2.2
  | diff3 x y z i =>
    simp only [Rule.good, Rule.val] at ok ⊢
    exact differentC _ _ labels.1 h.good ok.1 (by decide) ok.2
  | diff5 x y z i =>
    simp only [Rule.good, Rule.val] at ok ⊢
    exact differentC _ _ labels.2 h.good ok.1 (by decide) ok.2
end DonorSeed
namespace C6Projection
open Wedge Higher Higher.Glued Higher.Six
def wordOf (x : Fin 64) : Wedge.Word 6 := fun j => x.val.testBit j.val
theorem packWord (x : Fin 64) : Wedge.pack (wordOf x) = x.val := by
  have h : ∀ x : Fin 64, Wedge.pack (wordOf x) = x.val := by decide +kernel
  exact h x
def ofZ (z : Fin 52 → Bool × Fin 64) : Wedge.Path := fun i => ((z i).1, wordOf (z i).2)
theorem colOfZ (z : Fin 52 → Bool × Fin 64) (i : Fin 52) :
    Wedge.col (ofZ z) i = (z i).2.val := packWord _
theorem wordEq (z : Fin 52 → Bool × Fin 64) (i j : Fin 52) :
    ((ofZ z) i).2 = ((ofZ z) j).2 ↔ (z i).2 = (z j).2 := by
  constructor
  · intro h
    apply Fin.ext
    have e := congrArg Wedge.pack h
    exact (colOfZ z i).symm.trans (e.trans (colOfZ z j))
  · intro h
    change wordOf (z i).2 = wordOf (z j).2
    rw [h]
theorem goodOfZ (z : Fin 52 → Bool × Fin 64) (inj : Function.Injective z)
    (adj : ∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
      ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) :
    Wedge.Good (ofZ z) := by
  constructor
  · intro i j e
    apply inj
    have es : (ofZ z i).1 = (ofZ z j).1 := congrArg Prod.fst e
    change (z i).1 = (z j).1 at es
    exact Prod.ext es ((wordEq z i j).mp (congrArg Prod.snd e))
  intro i j
  rw [← Wedge.adj_pack, wordEq z i j]
  change (((z i).1=(z j).1 ∧ Wedge.adjacent (Wedge.col (ofZ z) i) (Wedge.col (ofZ z) j)) ∨
      ((z i).1≠(z j).1 ∧ (z i).2=(z j).2)) ↔ i.val+1=j.val ∨ j.val+1=i.val
  rw [colOfZ z i,colOfZ z j]
  exact adj i j
def seenZ (z : Fin 52 → Bool × Fin 64) (n : Nat) : Prop :=
  ∃ i, (z i).2.val=(n-1)%64 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=(n-1)/64
theorem modelSeenZ (z : Fin 52 → Bool × Fin 64) (d w : List Nat) (n : Nat) (hn : Higher.Glued.inside n) :
    Higher.Six.model (ofZ z) d w n = true ↔ seenZ z n := by
  classical
  rw [Higher.Six.occ n hn, Higher.Glued.assign, decide_eq_true_eq]
  unfold Higher.Glued.Seen seenZ
  simp only [colOfZ, Higher.Glued.layer, ofZ]
  rfl
theorem sheetZ (z : Fin 52 → Bool × Fin 64) (w d : List Nat)
    (h : Function.Injective z ∧
      (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
      ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) ∧
      (z 0).1=(z 51).1 ∧ w.Nodup ∧ d.Nodup ∧ w.length=46 ∧ d.length=6 ∧
      (∀ x,x ∈ w ↔ ∃ i,(z i).2.val=x) ∧
      (∀ x,x ∈ d ↔ ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) ∧
      (∀ x ∈ d,w.countP (fun y => [1,2,4,8,16,32].contains (x ^^^ y)) ≤ 2) ∧
      (∀ b : Bool, ((List.range 64).filter fun x => !w.contains x).countP
        (fun x => (((List.range 6).countP x.testBit % 2 == 1) == b)) = 9) ∧
      ([0,12,48,7] : List Nat) ⊆ d) :
    ∃ w' d' : List Nat, Wedge.Sheet (ofZ z) 6 w' d' ∧
      Higher.crossings (ofZ z)=6 ∧ ([0,12,48,7] : List Nat) ⊆ d' := by
  rcases h with ⟨inj,adj,ends,wn,dn,wl,dl,wm,dm,degree,cap,sub⟩
  have g := goodOfZ z inj adj
  obtain ⟨w',d',hs⟩ := Higher.sheetOf g
  have ports : ∀ x, x ∈ d' ↔ x ∈ d := by
    intro x
    rw [hs.ports x, dm x]
    unfold Wedge.Double
    simp only [colOfZ,ofZ]
  have perm : d'.Perm d := (List.perm_ext_iff_of_nodup hs.distinct dn).mpr ports
  have c : Higher.crossings (ofZ z) = 6 := hs.size.symm.trans (perm.length_eq.trans dl)
  refine ⟨w',d',?_,c,fun x hx => (ports x).mpr (sub hx)⟩
  simpa only [c] using hs

-- Exact projection of a proven clause under occupancy facts that falsify all removed literals.
def prune (m cut : Nat) : Nat := m ^^^ (m &&& cut)
theorem pruneSound {f : Nat → Bool} {m cut : Nat}
    (h : Replay.Sat f m)
    (hf : ∀ k, cut.testBit k = true → f (k/2) ≠ (k%2 == 0)) :
    Replay.Sat f (prune m cut) := by
  obtain ⟨i,hi,e⟩ := h
  have a : cut.testBit i = false := by
    cases eq : cut.testBit i
    · rfl
    exact (hf i eq e).elim
  exact ⟨i,by simp [prune,Nat.testBit_xor,Nat.testBit_and,hi,a],e⟩

def evens : List Nat → List Nat
  | [] => []
  | [a] => [a]
  | a :: _ :: t => a :: evens t
theorem evensSub : ∀ (xs : List Nat) a, a ∈ evens xs → a ∈ xs
  | [], a, h => by simp [evens] at h
  | [x], a, h => by simpa [evens] using h
  | x::y::t, a, h => by
    simp only [evens,List.mem_cons] at h ⊢
    rcases h with rfl|h
    · exact .inl rfl
    · exact .inr (.inr (evensSub t a h))
def mkStore : Nat → List Nat → Replay.Store
  | 0, xs => .tip (Replay.readBits 40 (xs.headD 0))
  | _+1, [] => .tip 0
  | _+1, [a] => .tip (Replay.readBits 40 a)
  | d+1, a::b::t => .fork (mkStore d (evens (a::b::t))) (mkStore d (evens (b::t)))
theorem mkClaims {f : Nat → Bool} (depth : Nat) (xs : List Nat) (nonempty : xs ≠ [])
    (h : ∀ a ∈ xs, Replay.Sat f (Replay.readBits 40 a)) :
    Replay.Claims f (mkStore depth xs) := by
  induction depth generalizing xs with
  | zero =>
    cases xs with
    | nil => exact (nonempty rfl).elim
    | cons a t => exact h a (by simp)
  | succ depth ih =>
    cases xs with
    | nil => exact (nonempty rfl).elim
    | cons a xs =>
      cases xs with
      | nil => exact h a (by simp)
      | cons b t =>
        change Replay.Claims f (mkStore depth (evens (a::b::t))) ∧ Replay.Claims f (mkStore depth (evens (b::t)))
        constructor
        · apply ih
          · simp [evens]
          · intro v hv; exact h v (evensSub _ v hv)
        · apply ih
          · cases t <;> simp [evens]
          · intro v hv; exact h v (List.mem_cons_of_mem a (evensSub _ v hv))
end C6Projection
namespace C6Projection
open Wedge Higher Higher.Glued Higher.Six
abbrev Row := DonorSeed.Rule × Nat
def root : List Nat := [0,12,48,7]
def checkRows (cut : Nat) (rows : List Row) : Bool :=
  rows.all fun t => decide (t.1.good root) && (prune t.1.val cut == Replay.readBits 40 t.2)
theorem checkAppend (cut : Nat) (a b : List Row) :
    checkRows cut (a++b) = (checkRows cut a && checkRows cut b) := by
  simp only [checkRows,List.all_append]
theorem checkJoin (cut : Nat) (a b : List Row) (ha : checkRows cut a = true) (hb : checkRows cut b = true) :
    checkRows cut (a ++ b) = true := by
  rw [checkAppend,ha,hb]; rfl
theorem rowsSound {p : Path} {w d : List Nat} (h : Sheet p 6 w d) (c : crossings p=6)
    (sub : root ⊆ d) (cut : Nat) (rows : List Row) (checked : checkRows cut rows = true)
    (hf : ∀ k, cut.testBit k = true → model p d w (k/2) ≠ (k%2 == 0)) :
    ∀ u ∈ rows.map Prod.snd, Replay.Sat (model p d w) (Replay.readBits 40 u) := by
  intro u hu
  obtain ⟨t,ht,eq⟩ := List.mem_map.mp hu
  subst u
  have a := List.all_eq_true.mp checked t ht
  obtain ⟨good,eq⟩ := Bool.and_eq_true_iff.mp a
  rw [←beq_iff_eq.mp eq]
  exact pruneSound (DonorSeed.Rule.sound h c sub (by decide) (by decide) rfl t.1 (of_decide_eq_true good)) hf
end C6Projection

namespace C6R7Projected
namespace Case6
def cut : Nat := 0x200000200000008000200000004045000000000000000000000000002040500
private def rows0 : List C6Projection.Row := [((.pin 0 0), 0x2),
((.pin 0 1), 0x82),
((.pin 12 0), 0x1a),
((.pin 12 1), 0x9a),
((.pin 48 0), 0x62),
((.pin 48 1), 0xe2),
((.pin 7 0), 0x10),
((.pin 7 1), 0x90),
((.up 1 [2, 3, 65]), 0x10601c02803),
((.low 1 [2, 3, 5, 9, 17, 33]), 0x8104204401802003),
((.up 2 [1, 10, 18]), 0x4a05402803),
((.up 2 [1, 10, 34]), 0x8a05402803),
((.low 2 [4, 6, 10, 18, 34, 66]), 0x8204404805006005),
((.up 3 [1, 7, 11]), 0x2e03c03803),
((.up 3 [1, 11, 19]), 0x4e05c03803),
((.up 3 [1, 11, 35]), 0x8e05c03803),
((.up 3 [1, 19, 35]), 0x8e09c03803),
((.up 6 [8, 2, 22]), 0x5a04406805),
((.up 6 [8, 2, 38]), 0x9a04406805),
((.up 6 [8, 14, 22]), 0x5a0740880d),
((.up 6 [8, 14, 38]), 0x9a0740880d),
((.up 6 [8, 22, 38]), 0x9a0b40880d),
((.low 6 [5, 2, 14, 22, 38, 70]), 0x4304604c05807006804),
((.cycle [6, 8, 70, 72]), 0x1222340880d),
((.up 7 [8, 3, 23]), 0x5e04407807),
((.up 7 [8, 3, 39]), 0x9e04407807),
((.up 7 [8, 15, 23]), 0x5e07c0880f),
((.up 7 [8, 15, 39]), 0x9e07c0880f),
((.up 7 [8, 23, 39]), 0x9e0bc0880f),
((.cycle [7, 8, 71, 72]), 0x12223c0880f),
((.up 8 [7, 6, 72]), 0x1220440780d),
((.up 8 [7, 16, 72]), 0x1220840880f)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows0OK : C6Projection.checkRows cut rows0 = true := by decide +kernel
private def rows1 : List C6Projection.Row := [((.up 8 [6, 16, 72]), 0x1220840880d),
((.up 8 [6, 24, 72]), 0x1220c40880d),
((.up 8 [16, 24, 72]), 0x1220c410811),
((.up 8 [16, 40, 72]), 0x12214410811),
((.up 8 [24, 40, 72]), 0x12214418811),
((.low 8 [7, 6, 4, 16, 24, 40]), 0x440280300400440700c),
((.cycle [8, 24, 72, 88]), 0x24418811),
((.cycle [8, 40, 72, 104]), 0x1a224428811),
((.up 10 [12, 14, 26]), 0xd40e815),
((.up 10 [12, 14, 42]), 0x1540e815),
((.up 10 [12, 2, 26]), 0xd40a805),
((.up 10 [12, 2, 42]), 0x1540a805),
((.up 10 [12, 26, 42]), 0x1541a815),
((.up 10 [12, 26, 74]), 0x2541a815),
((.up 10 [12, 42, 74]), 0x2542a815),
((.up 10 [2, 26, 42]), 0xaa0d40a805),
((.low 10 [9, 14, 2, 26, 42, 74]), 0x4504a0540680700a804),
((.cycle [10, 12, 42, 44]), 0x1642a815),
((.endpt 9 0), 0x8a903),
((.up 11 [12, 15, 3]), 0x7c0b807),
((.up 11 [12, 15, 27]), 0xdc0f817),
((.up 11 [12, 15, 43]), 0x15c0f817),
((.up 11 [12, 15, 75]), 0x25c0f817),
((.up 11 [12, 3, 27]), 0xdc0b807),
((.up 11 [12, 3, 43]), 0x15c0b807),
((.up 11 [12, 27, 43]), 0x15c1b817),
((.up 11 [12, 27, 75]), 0x25c1b817),
((.up 11 [12, 43, 75]), 0x25c2b817),
((.cycle [11, 12, 43, 44]), 0x1642b817),
((.cycle [11, 12, 75, 76]), 0x2644b817),
((.low 12 [10, 16, 4, 28, 44, 76]), 0x8c0980b00e010014),
((.low 12 [11, 16, 4, 28, 44, 76]), 0x8c0980b00e010016)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows1OK : C6Projection.checkRows cut rows1 = true := by decide +kernel
private def rows2 : List C6Projection.Row := [((.low 12 [11, 10, 16, 4, 44, 76]), 0x8c0980b00800b014),
((.low 12 [11, 10, 16, 4, 28, 76]), 0x8c0980700800b014),
((.low 12 [11, 10, 16, 4, 28, 44]), 0x8c0580700800b014),
((.endpt 11 7), 0x8c911),
((.up 13 [14, 15, 77]), 0x13607c0e81b),
((.up 13 [14, 29, 77]), 0x1360ec0e81b),
((.up 13 [14, 45, 77]), 0x13616c0e81b),
((.up 13 [15, 29, 77]), 0x1360ec0f81b),
((.up 13 [29, 45, 77]), 0x13616c1d81b),
((.low 13 [14, 15, 9, 5, 29, 45]), 0x8d05a0740780e01b),
((.cycle [13, 14, 77, 78]), 0x13a26c0e81b),
((.endpt 12 0), 0x8d903),
((.up 14 [13, 10, 30]), 0x7a0740d815),
((.low 14 [16, 10, 6, 30, 46, 78]), 0x2382702e03c0400740a00c),
((.low 15 [16, 11, 7, 31, 47, 79]), 0x23c2782f03e04007c0b00e),
((.up 16 [15, 12, 8]), 0x840f811),
((.up 16 [15, 8, 32]), 0x820840f811),
((.up 16 [15, 8, 48]), 0xc20840f811),
((.up 16 [14, 12, 8]), 0x840e811),
((.up 16 [14, 8, 32]), 0x820840e811),
((.up 16 [14, 8, 48]), 0xc20840e811),
((.up 16 [12, 8, 32]), 0x10410811),
((.up 16 [12, 8, 48]), 0x18410811),
((.up 16 [8, 32, 48]), 0xc210410811),
((.up 17 [19, 1, 49]), 0xc609c11803),
((.up 18 [20, 22, 26]), 0x6a0b414825),
((.up 18 [20, 22, 2]), 0x5a0a412805),
((.up 18 [20, 22, 50]), 0xca0b414825),
((.up 18 [20, 22, 82]), 0x14a0b414825),
((.up 18 [20, 26, 2]), 0x6a0a412805),
((.up 18 [20, 26, 50]), 0xca0d414825),
((.up 18 [20, 2, 50]), 0xca0a412805)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows2OK : C6Projection.checkRows cut rows2 = true := by decide +kernel
private def rows3 : List C6Projection.Row := [((.up 18 [22, 26, 82]), 0x14a0d416825),
((.low 18 [17, 22, 26, 2, 50, 82]), 0x2482903203405809411004),
((.cycle [18, 20, 26, 28]), 0x720d414825),
((.endpt 17 0), 0x92903),
((.endpt 17 5), 0x9290d),
((.up 19 [20, 23, 27]), 0x6e0bc14827),
((.up 19 [20, 23, 3]), 0x5e0a413807),
((.up 19 [20, 23, 51]), 0xce0bc14827),
((.up 19 [20, 23, 83]), 0x14e0bc14827),
((.up 19 [20, 27, 3]), 0x6e0a413807),
((.up 19 [20, 27, 51]), 0xce0dc14827),
((.up 19 [20, 3, 51]), 0xce0a413807),
((.up 19 [23, 27, 83]), 0x14e0dc17827),
((.low 19 [17, 23, 27, 3, 51, 83]), 0x24c2983303605c09c11006),
((.endpt 18 0), 0x93903),
((.low 20 [18, 24, 28, 4, 52, 84]), 0x4a0540680700c014824),
((.low 20 [19, 24, 28, 4, 52, 84]), 0x4a0540680700c014826),
((.low 20 [19, 18, 24, 4, 52, 84]), 0x4a0540680600a413024),
((.low 20 [19, 18, 24, 28, 4, 84]), 0x4a0540380600a413024),
((.low 20 [19, 18, 24, 28, 4, 52]), 0x4a0340380600a413024),
((.endpt 19 1), 0x94905),
((.endpt 19 7), 0x94911),
((.endpt 19 11), 0x94919),
((.up 21 [22, 23, 53]), 0xd60bc1682b),
((.low 22 [24, 18, 30, 6, 54, 86]), 0x2582b03603c0600b41200c),
((.low 22 [21, 24, 30, 6, 54, 86]), 0x2582b03603c0600b41500c),
((.low 22 [21, 24, 18, 30, 6, 86]), 0x2582b01e03005a0a81200c),
((.endpt 21 7), 0x96911),
((.endpt 21 19), 0x96929),
((.up 23 [21, 19, 31]), 0x7e0bc15827),
((.up 23 [21, 19, 55]), 0xde0bc15827),
((.up 23 [21, 7, 55]), 0xde0bc1580f)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows3OK : C6Projection.checkRows cut rows3 = true := by decide +kernel
private def rows4 : List C6Projection.Row := [((.low 23 [24, 19, 31, 7, 55, 87]), 0x25c2b83703e0600bc1300e),
((.low 23 [24, 21, 19, 31, 55, 87]), 0x25c2b83703e0600bc15026),
((.cycle [23, 31, 55, 63]), 0xfe1bc1f82f),
((.endpt 22 19), 0x97929),
((.up 24 [23, 22, 8]), 0x620bc16811),
((.up 24 [23, 20, 8]), 0x620bc14811),
((.up 24 [23, 32, 8]), 0x820c417811),
((.up 24 [23, 8, 56]), 0xe20c417811),
((.up 24 [22, 20, 8]), 0x620b414811),
((.up 24 [22, 32, 8]), 0x820c416811),
((.up 24 [22, 8, 56]), 0xe20c416811),
((.up 24 [20, 32, 8]), 0x820c414811),
((.up 24 [20, 8, 56]), 0xe20c414811),
((.up 24 [32, 8, 56]), 0xe210418811),
((.up 25 [26, 27, 57]), 0xe60dc1a833),
((.low 25 [27, 29, 17, 9, 57, 89]), 0x4c8590720740d819822),
((.endpt 24 12), 0x9991b),
((.low 26 [28, 30, 18, 10, 58, 90]), 0x2682d03a03c0700d412014),
((.low 26 [25, 28, 30, 10, 58, 90]), 0x2682d03a03c0700d419014),
((.endpt 25 19), 0x9a929),
((.endpt 25 21), 0x9a92d),
((.low 27 [28, 31, 19, 11, 59, 91]), 0x26c2d83b03e0700dc13016),
((.cycle [27, 28, 31, 32]), 0x820fc1c837),
((.cycle [27, 31, 59, 63]), 0xfe1dc1f837),
((.endpt 26 11), 0x9b919),
((.up 28 [27, 26, 32]), 0x820e41b835),
((.up 28 [27, 32, 20]), 0x820e41b829),
((.up 28 [27, 32, 12]), 0x1041c837),
((.up 28 [27, 20, 12]), 0xe41b829),
((.up 28 [26, 32, 20]), 0x820e41a829),
((.up 28 [26, 32, 12]), 0x1041c835),
((.up 28 [26, 20, 12]), 0xe41a829)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows4OK : C6Projection.checkRows cut rows4 = true := by decide +kernel
private def rows5 : List C6Projection.Row := [((.up 28 [32, 20, 12]), 0x1041c829),
((.up 28 [32, 20, 92]), 0x1721041c829),
((.up 28 [32, 12, 60]), 0x1e420839),
((.up 28 [32, 12, 92]), 0x2e420839),
((.up 29 [30, 13, 61]), 0xf60f41d81b),
((.up 30 [29, 32, 22]), 0x820f41d82d),
((.up 30 [29, 32, 62]), 0xfa1041e83b),
((.up 30 [32, 26, 22]), 0x820f41a82d),
((.up 30 [32, 26, 62]), 0xfa1041e835),
((.up 30 [32, 22, 62]), 0xfa1041e82d),
((.up 30 [32, 14, 62]), 0xfa1041e81d),
((.up 30 [32, 62, 94]), 0x17a1f42083d),
((.up 30 [26, 22, 62]), 0xfa0f41a82d),
((.up 30 [26, 62, 94]), 0x17a1f41e835),
((.up 30 [22, 14, 62]), 0xfa0f41681d),
((.up 30 [22, 62, 94]), 0x17a1f41e82d),
((.cycle [30, 32, 62, 64]), 0x1021f42083d),
((.up 31 [32, 29, 23]), 0x820fc1d82f),
((.up 31 [32, 29, 63]), 0xfe1041f83b),
((.up 31 [32, 27, 23]), 0x820fc1b82f),
((.up 31 [32, 27, 63]), 0xfe1041f837),
((.up 31 [32, 27, 95]), 0x17e1041f837),
((.up 31 [32, 23, 15]), 0x820fc1781f),
((.up 31 [32, 23, 63]), 0xfe1041f82f),
((.up 31 [32, 23, 95]), 0x17e1041f82f),
((.up 31 [32, 15, 63]), 0xfe1041f81f),
((.up 31 [32, 63, 95]), 0x17e1fc2083f),
((.up 31 [29, 23, 63]), 0xfe0fc1d82f),
((.up 31 [27, 23, 63]), 0xfe0fc1b82f),
((.cycle [31, 32, 63, 64]), 0x1021fc2083f),
((.up 32 [31, 30, 28]), 0x820fc1e839),
((.up 32 [31, 30, 96]), 0x1821041f83d)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows5OK : C6Projection.checkRows cut rows5 = true := by decide +kernel
private def rows6 : List C6Projection.Row := [((.up 32 [31, 28, 96]), 0x1821041f839),
((.up 32 [30, 28, 96]), 0x1821041e839),
((.up 32 [30, 64, 96]), 0x1822042083d),
((.up 32 [28, 16, 64]), 0x1021041c821),
((.up 32 [16, 64, 96]), 0x18220420821),
((.low 32 [30, 28, 24, 16, 64, 96]), 0x280300400410780e018020),
((.low 32 [31, 28, 24, 16, 64, 96]), 0x2803004004107c0e018020),
((.low 32 [31, 30, 24, 16, 64, 96]), 0x2803004004107c0f018020),
((.low 32 [31, 30, 28, 16, 64, 96]), 0x2803004004107c0f01c020),
((.low 32 [31, 30, 28, 24, 64, 96]), 0x2803004004107c0f01c030),
((.low 32 [31, 30, 28, 24, 16, 96]), 0x2803002083e0780e018020),
((.low 32 [31, 30, 28, 24, 16, 64]), 0x2802002083e0780e018020),
((.endpt 31 7), 0xa0911),
((.endpt 31 11), 0xa0919),
((.endpt 31 19), 0xa0929),
((.endpt 31 22), 0xa092f),
((.endpt 31 25), 0xa0935),
((.endpt 31 26), 0xa0937),
((.up 34 [36, 38, 42]), 0xaa13424845),
((.up 34 [36, 38, 50]), 0xca13424845),
((.up 34 [36, 38, 2]), 0x9a12422805),
((.up 34 [36, 42, 50]), 0xca15424845),
((.up 34 [36, 42, 2]), 0xaa12422805),
((.up 34 [38, 42, 2]), 0xaa13422805),
((.cycle [34, 36, 98, 100]), 0x19231424845),
((.cycle [34, 38, 42, 46]), 0xba15426845),
((.up 35 [36, 39, 43]), 0xae13c24847),
((.up 35 [36, 39, 3]), 0x9e12423807),
((.up 35 [36, 43, 51]), 0xce15c24847),
((.up 35 [36, 43, 3]), 0xae12423807),
((.low 36 [34, 40, 44, 52, 4, 100]), 0x520640680b014024844),
((.low 36 [35, 40, 44, 52, 4, 100]), 0x520640680b014024846)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows6OK : C6Projection.checkRows cut rows6 = true := by decide +kernel
private def rows7 : List C6Projection.Row := [((.low 36 [35, 34, 44, 52, 4, 100]), 0x520640680b012423044),
((.low 36 [35, 34, 40, 52, 4, 100]), 0x520640680a012423044),
((.low 36 [35, 34, 40, 44, 4, 100]), 0x520640580a012423044),
((.low 36 [35, 34, 40, 44, 52, 100]), 0x290320340580a012423044),
((.low 36 [35, 34, 40, 44, 52, 4]), 0x520340580a012423044),
((.endpt 35 7), 0xa4911),
((.endpt 35 11), 0xa4919),
((.endpt 35 19), 0xa4929),
((.endpt 35 21), 0xa492d),
((.endpt 35 22), 0xa492f),
((.endpt 35 26), 0xa4937),
((.endpt 35 31), 0xa4941),
((.up 37 [38, 39, 45]), 0xb613c2684b),
((.up 37 [38, 39, 53]), 0xd613c2684b),
((.low 37 [38, 33, 45, 53, 5, 101]), 0x5286506a0b413025842),
((.endpt 36 12), 0xa591b),
((.up 38 [37, 34, 46]), 0xba13425845),
((.low 38 [40, 34, 46, 54, 6, 102]), 0x2983303605c0a01342200c),
((.low 38 [37, 40, 46, 54, 6, 102]), 0x2983303605c0a01342500c),
((.low 38 [37, 40, 34, 46, 6, 102]), 0x2983302e05009a1282200c),
((.endpt 37 22), 0xa692f),
((.endpt 37 31), 0xa6941),
((.endpt 37 35), 0xa6949),
((.low 39 [40, 35, 47, 55, 7, 103]), 0x29c3383705e0a013c2300e),
((.low 39 [40, 37, 47, 55, 7, 103]), 0x29c3383705e0a013c2500e),
((.low 39 [40, 37, 35, 55, 7, 103]), 0x29c3383705009e1282300e),
((.low 39 [40, 37, 35, 47, 7, 103]), 0x29c3382f05009e1282300e),
((.low 39 [40, 37, 35, 47, 55, 103]), 0x29c3383705e0a013c25046),
((.low 39 [40, 37, 35, 47, 55, 7]), 0x29c1b82f05009e1282300e),
((.cycle [39, 47, 55, 63]), 0xfe1bc2f84f),
((.endpt 38 11), 0xa7919),
((.endpt 38 35), 0xa7949)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows7OK : C6Projection.checkRows cut rows7 = true := by decide +kernel
private def rows8 : List C6Projection.Row := [((.endpt 38 37), 0xa794d),
((.up 40 [39, 38, 8]), 0xa213c26811),
((.up 40 [39, 36, 8]), 0xa213c24811),
((.up 40 [39, 48, 8]), 0xc214427811),
((.up 40 [39, 56, 8]), 0xe214427811),
((.up 40 [38, 36, 8]), 0xa213424811),
((.up 40 [38, 48, 8]), 0xc214426811),
((.up 40 [38, 56, 8]), 0xe214426811),
((.up 40 [36, 48, 8]), 0xc214424811),
((.up 40 [36, 56, 8]), 0xe214424811),
((.up 40 [48, 56, 8]), 0xe218428811),
((.low 41 [42, 45, 33, 57, 9, 105]), 0x548690720b415029842),
((.up 42 [34, 58, 10]), 0xea15422815),
((.low 42 [44, 46, 34, 58, 10, 106]), 0x2a83503a05c0b015422014),
((.low 42 [41, 44, 46, 34, 58, 106]), 0x2a83503a05c0b015429044),
((.cycle [42, 46, 58, 62]), 0xfa1d42e855),
((.endpt 41 31), 0xaa941),
((.up 43 [44, 59, 107]), 0x1ae1dc2c857),
((.up 43 [41, 35, 59]), 0xee15c29847),
((.up 43 [35, 59, 11]), 0xee15c23817),
((.low 43 [44, 47, 35, 59, 11, 107]), 0x2ac3583b05e0b015c23016),
((.low 43 [44, 41, 47, 59, 11, 107]), 0x2ac3583b05e0b015c29016),
((.cycle [43, 47, 59, 63]), 0xfe1dc2f857),
((.cycle [43, 47, 107, 111]), 0x1be35c2f857),
((.endpt 42 11), 0xab919),
((.endpt 42 26), 0xab937),
((.up 44 [43, 42, 36]), 0xb215c2a849),
((.up 44 [43, 42, 12]), 0x1642b855),
((.up 44 [43, 42, 108]), 0x1b21642b855),
((.up 44 [43, 48, 36]), 0xc21642b849),
((.up 44 [43, 48, 12]), 0x1842c857),
((.up 44 [43, 36, 12]), 0x1642b849)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows8OK : C6Projection.checkRows cut rows8 = true := by decide +kernel
private def rows9 : List C6Projection.Row := [((.up 44 [42, 48, 12]), 0x1842c855),
((.up 44 [42, 36, 12]), 0x1642a849),
((.up 44 [42, 36, 108]), 0x1b21642a849),
((.up 44 [42, 60, 12]), 0x1e42c855),
((.up 44 [48, 36, 12]), 0x1842c849),
((.up 44 [48, 60, 12]), 0x1e430859),
((.up 44 [36, 60, 12]), 0x1e42c849),
((.up 45 [46, 61, 13]), 0xf61742d81b),
((.up 45 [37, 61, 13]), 0xf616c2581b),
((.up 46 [45, 48, 42]), 0xc21742d855),
((.up 46 [45, 42, 38]), 0xba16c2a84d),
((.up 46 [45, 42, 62]), 0xfa1742d855),
((.up 46 [48, 42, 38]), 0xc21742a84d),
((.up 46 [48, 42, 62]), 0xfa1842e855),
((.up 46 [48, 42, 14]), 0xc21742a81d),
((.up 46 [48, 42, 110]), 0x1ba1842e855),
((.up 46 [48, 38, 62]), 0xfa1842e84d),
((.up 46 [48, 38, 110]), 0x1ba1842e84d),
((.up 46 [48, 62, 110]), 0x1ba1f43085d),
((.up 46 [42, 38, 62]), 0xfa1742a84d),
((.up 46 [42, 38, 14]), 0xba1542681d),
((.up 46 [42, 38, 110]), 0x1ba1742a84d),
((.up 46 [42, 62, 14]), 0xfa1742a81d),
((.up 46 [42, 62, 110]), 0x1ba1f42e855),
((.up 46 [38, 62, 14]), 0xfa1742681d),
((.up 46 [38, 62, 110]), 0x1ba1f42e84d),
((.low 46 [45, 48, 42, 38, 14, 110]), 0x2b83703005d0b41502601c),
((.endpt 45 12), 0xae91b),
((.up 47 [48, 45, 43]), 0xc217c2d857),
((.up 47 [48, 43, 39]), 0xc217c2b84f),
((.up 47 [48, 43, 63]), 0xfe1842f857),
((.up 47 [48, 43, 15]), 0xc217c2b81f)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows9OK : C6Projection.checkRows cut rows9 = true := by decide +kernel
private def rows10 : List C6Projection.Row := [((.up 47 [48, 43, 111]), 0x1be1842f857),
((.up 47 [48, 39, 63]), 0xfe1842f84f),
((.up 47 [48, 63, 111]), 0x1be1fc3085f),
((.up 47 [43, 39, 63]), 0xfe17c2b84f),
((.up 47 [43, 63, 15]), 0xfe17c2b81f),
((.up 47 [43, 63, 111]), 0x1be1fc2f857),
((.up 47 [39, 63, 111]), 0x1be1fc2f84f),
((.cycle [47, 48, 111, 112]), 0x37c3085f),
((.up 48 [47, 46, 112]), 0x1842f85d),
((.up 48 [46, 16, 112]), 0x1842e821),
((.low 48 [47, 46, 44, 40, 64, 16]), 0x2c02003085e0b816028020),
((.endpt 47 11), 0xb0919),
((.endpt 47 19), 0xb0929),
((.endpt 47 31), 0xb0941),
((.endpt 47 35), 0xb0949),
((.endpt 47 41), 0xb0955),
((.up 49 [50, 51, 113]), 0x1c619c32863),
((.up 49 [50, 53, 113]), 0x1c61ac32863),
((.up 49 [50, 57, 113]), 0x1c61cc32863),
((.up 49 [51, 53, 113]), 0x1c61ac33863),
((.up 49 [51, 57, 113]), 0x1c61cc33863),
((.up 49 [53, 57, 113]), 0x1c61cc35863),
((.low 49 [50, 51, 53, 57, 33, 17]), 0x2c41c8350660c818c21022),
((.endpt 48 0), 0xb1903),
((.endpt 48 12), 0xb191b),
((.endpt 48 40), 0xb1953),
((.low 51 [52, 55, 59, 35, 19, 115]), 0x2cc3983b06e0d019c23026),
((.up 52 [51, 56, 36]), 0xe21a433849),
((.up 52 [51, 36, 20]), 0xd219c24829),
((.up 52 [50, 56, 36]), 0xe21a432849),
((.up 52 [50, 36, 20]), 0xd219424829),
((.up 52 [56, 60, 36]), 0xf21c434849)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows10OK : C6Projection.checkRows cut rows10 = true := by decide +kernel
private def rows11 : List C6Projection.Row := [((.up 52 [56, 60, 20]), 0xf21c434829),
((.up 52 [56, 60, 116]), 0x1d21e438869),
((.up 52 [56, 36, 20]), 0xe21a424829),
((.up 52 [56, 36, 116]), 0x1d21c434849),
((.up 52 [56, 20, 116]), 0x1d21c434829),
((.up 52 [60, 36, 20]), 0xf21a424829),
((.up 52 [36, 20, 116]), 0x1d21a424829),
((.up 53 [54, 55, 49]), 0xde1b435863),
((.up 53 [49, 61, 37]), 0xf61ac3184b),
((.up 53 [49, 61, 21]), 0xf61ac3182b),
((.up 54 [53, 56, 62]), 0xfa1c43686b),
((.up 54 [53, 62, 22]), 0xfa1b43582d),
((.up 54 [53, 38, 22]), 0xda1ac2682d),
((.up 54 [56, 50, 38]), 0xe21b43284d),
((.up 54 [56, 62, 38]), 0xfa1c43684d),
((.up 54 [56, 62, 22]), 0xfa1c43682d),
((.up 54 [56, 62, 118]), 0x1da1f43886d),
((.up 54 [56, 38, 22]), 0xe21b42682d),
((.up 54 [56, 38, 118]), 0x1da1c43684d),
((.up 54 [56, 22, 118]), 0x1da1c43682d),
((.up 54 [62, 38, 22]), 0xfa1b42682d),
((.up 54 [62, 38, 118]), 0x1da1f43684d),
((.up 54 [38, 22, 118]), 0x1da1b42682d),
((.cycle [54, 56, 62, 64]), 0x1021f43886d),
((.up 55 [56, 63, 39]), 0xfe1c43784f),
((.up 55 [56, 63, 23]), 0xfe1c43782f),
((.up 55 [56, 63, 119]), 0x1de1fc3886f),
((.up 55 [56, 39, 23]), 0xe21bc2782f),
((.up 55 [56, 39, 119]), 0x1de1c43784f),
((.up 55 [56, 23, 119]), 0x1de1c43782f),
((.up 55 [63, 39, 23]), 0xfe1bc2782f),
((.up 55 [63, 23, 119]), 0x1de1fc3782f)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows11OK : C6Projection.checkRows cut rows11 = true := by decide +kernel
private def rows12 : List C6Projection.Row := [((.cycle [55, 56, 63, 64]), 0x1021fc3886f),
((.cycle [55, 56, 119, 120]), 0x1e23bc3886f),
((.up 56 [55, 64, 120]), 0x1e22043886f),
((.up 56 [54, 64, 120]), 0x1e22043886d),
((.low 56 [54, 52, 64, 40, 24, 120]), 0x2e03c0400710d81a028030),
((.low 56 [55, 52, 64, 40, 24, 120]), 0x2e03c0400710dc1a028030),
((.low 56 [55, 54, 64, 40, 24, 120]), 0x2e03c0400710dc1b028030),
((.low 56 [55, 54, 52, 40, 24, 120]), 0x2e03c03886e0d81a028030),
((.low 56 [55, 54, 52, 64, 24, 120]), 0x2e03c0400710dc1b034030),
((.low 56 [55, 54, 52, 64, 40, 120]), 0x2e03c0400710dc1b034050),
((.low 56 [55, 54, 52, 64, 40, 24]), 0x2e02003886e0d81a028030),
((.endpt 55 7), 0xb8911),
((.endpt 55 11), 0xb8919),
((.endpt 55 13), 0xb891d),
((.endpt 55 14), 0xb891f),
((.endpt 55 19), 0xb8929),
((.endpt 55 21), 0xb892d),
((.endpt 55 22), 0xb892f),
((.endpt 55 25), 0xb8935),
((.endpt 55 26), 0xb8937),
((.endpt 55 31), 0xb8941),
((.endpt 55 35), 0xb8949),
((.endpt 55 37), 0xb894d),
((.endpt 55 38), 0xb894f),
((.endpt 55 41), 0xb8955),
((.endpt 55 42), 0xb8957),
((.endpt 55 47), 0xb8961),
((.endpt 55 50), 0xb8967),
((.up 57 [58, 61, 49]), 0xf61d439863),
((.up 58 [57, 62, 42]), 0xfa1d439855),
((.up 58 [57, 62, 26]), 0xfa1d439835),
((.up 58 [60, 62, 42]), 0xfa1e43a855)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows12OK : C6Projection.checkRows cut rows12 = true := by decide +kernel
private def rows13 : List C6Projection.Row := [((.up 58 [60, 62, 26]), 0xfa1e43a835),
((.up 58 [60, 26, 122]), 0x1ea1e43a835),
((.up 58 [62, 50, 42]), 0xfa1d432855),
((.up 58 [62, 50, 26]), 0xfa1d432835),
((.up 58 [62, 42, 26]), 0xfa1d42a835),
((.up 58 [62, 42, 122]), 0x1ea1f43a855),
((.up 58 [62, 26, 122]), 0x1ea1f43a835),
((.low 58 [57, 60, 50, 42, 26, 122]), 0x2e83d03c0750e41902a034),
((.endpt 57 0), 0xba903),
((.up 59 [60, 63, 43]), 0xfe1e43b857),
((.up 59 [60, 63, 27]), 0xfe1e43b837),
((.up 59 [60, 63, 123]), 0x1ee1fc3c877),
((.up 59 [60, 43, 27]), 0xf21dc2b837),
((.up 59 [60, 27, 123]), 0x1ee1e43b837),
((.up 59 [57, 63, 27]), 0xfe1dc39837),
((.up 59 [63, 51, 43]), 0xfe1dc33857),
((.up 59 [63, 51, 27]), 0xfe1dc33837),
((.up 59 [63, 43, 27]), 0xfe1dc2b837),
((.up 59 [63, 43, 123]), 0x1ee1fc3b857),
((.up 59 [63, 27, 123]), 0x1ee1fc3b837),
((.up 59 [43, 27, 123]), 0x1ee1dc2b837),
((.up 60 [58, 52, 124]), 0x1e43a869),
((.up 60 [52, 28, 124]), 0x1e434839),
((.low 60 [59, 58, 64, 52, 44, 28]), 0x2f02003c8760e81a02c038),
((.endpt 59 11), 0xbc919),
((.endpt 59 31), 0xbc941),
((.endpt 59 55), 0xbc971),
((.up 61 [62, 63, 57]), 0xfe1f43d873),
((.up 61 [62, 63, 53]), 0xfe1f43d86b),
((.up 61 [62, 63, 45]), 0xfe1f43d85b),
((.up 61 [62, 63, 29]), 0xfe1f43d83b),
((.up 62 [61, 58, 30]), 0xfa1ec3a83d)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows13OK : C6Projection.checkRows cut rows13 = true := by decide +kernel
private def rows14 : List C6Projection.Row := [((.up 62 [61, 54, 46]), 0xfa1ec3685d),
((.low 62 [64, 58, 54, 46, 30, 126]), 0x2f83f04007d0e81b02e03c),
((.low 62 [61, 64, 54, 46, 30, 126]), 0x2f83f04007d0f41b02e03c),
((.low 62 [61, 64, 58, 46, 30, 126]), 0x2f83f04007d0f41d02e03c),
((.low 62 [61, 64, 58, 54, 30, 126]), 0x2f83f04007d0f41d03603c),
((.low 62 [61, 64, 58, 54, 46, 126]), 0x2f83f04007d0f41d03605c),
((.endpt 61 11), 0xbe919),
((.endpt 61 31), 0xbe941),
((.endpt 61 35), 0xbe949),
((.endpt 61 37), 0xbe94d),
((.endpt 61 41), 0xbe955),
((.endpt 61 47), 0xbe961),
((.endpt 61 55), 0xbe971),
((.up 63 [61, 59, 31]), 0xfe1ec3b83f),
((.up 63 [61, 47, 31]), 0xfe1ec2f83f),
((.low 63 [64, 59, 55, 47, 31, 127]), 0x2fc3f84007f0ec1b82f03e),
((.low 63 [64, 61, 55, 47, 31, 127]), 0x2fc3f84007f0f41b82f03e),
((.low 63 [64, 61, 59, 47, 31, 127]), 0x2fc3f84007f0f41d82f03e),
((.low 63 [64, 61, 59, 55, 31, 127]), 0x2fc3f84007f0f41d83703e),
((.low 63 [64, 61, 59, 55, 47, 127]), 0x2fc3f84007f0f41d83705e),
((.endpt 62 7), 0xbf911),
((.endpt 62 11), 0xbf919),
((.endpt 62 31), 0xbf941),
((.endpt 62 35), 0xbf949),
((.endpt 62 47), 0xbf961),
((.endpt 62 55), 0xbf971),
((.endpt 62 61), 0xbf97d),
((.up 64 [63, 62, 60]), 0x1021fc3e879),
((.up 64 [63, 62, 56]), 0x1021fc3e871),
((.up 64 [63, 62, 32]), 0x1021fc3e841),
((.up 64 [63, 60, 56]), 0x1021fc3c871),
((.up 64 [63, 60, 48]), 0x1021fc3c861)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows14OK : C6Projection.checkRows cut rows14 = true := by decide +kernel
private def rows15 : List C6Projection.Row := [((.up 64 [63, 60, 32]), 0x1021fc3c841),
((.up 64 [63, 56, 48]), 0x1021fc38861),
((.up 64 [63, 56, 32]), 0x1021fc38841),
((.up 64 [63, 48, 32]), 0x1021fc30841),
((.up 64 [62, 60, 56]), 0x1021f43c871),
((.up 64 [62, 60, 32]), 0x1021f43c841),
((.up 64 [62, 56, 48]), 0x1021f438861),
((.up 64 [62, 56, 32]), 0x1021f438841),
((.up 64 [62, 48, 32]), 0x1021f430841),
((.up 64 [60, 56, 48]), 0x1021e438861),
((.up 64 [60, 56, 32]), 0x1021e438841),
((.up 64 [60, 48, 32]), 0x1021e430841),
((.up 64 [56, 48, 32]), 0x1021c430841),
((.low 64 [63, 62, 60, 56, 48, 128]), 0x3004004087e0f81e038060),
((.endpt 63 0), 0xc0903),
((.up 68 [72, 76, 84]), 0x15226448889),
((.up 68 [72, 76, 100]), 0x19226448889),
((.up 68 [72, 84, 100]), 0x1922a448889),
((.up 70 [72, 86, 102]), 0x19a2b44888d),
((.up 71 [72, 79, 103]), 0x19e27c4888f),
((.up 71 [72, 87, 103]), 0x19e2bc4888f),
((.up 72 [71, 70, 8]), 0x12223c46811),
((.up 72 [71, 80, 8]), 0x14224447811),
((.up 72 [71, 88, 8]), 0x24447811),
((.up 72 [71, 104, 8]), 0x1a224447811),
((.up 72 [70, 68, 8]), 0x12223444811),
((.up 72 [70, 80, 8]), 0x14224446811),
((.up 72 [70, 88, 8]), 0x24446811),
((.up 72 [70, 104, 8]), 0x1a224446811),
((.up 72 [68, 80, 8]), 0x14224444811),
((.up 72 [68, 88, 8]), 0x24444811),
((.up 72 [68, 104, 8]), 0x1a224444811)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows15OK : C6Projection.checkRows cut rows15 = true := by decide +kernel
private def rows16 : List C6Projection.Row := [((.up 72 [80, 88, 8]), 0x28448811),
((.up 72 [80, 104, 8]), 0x1a228448811),
((.up 72 [88, 104, 8]), 0x34448811),
((.up 74 [76, 78, 90]), 0x16a2744c895),
((.up 74 [76, 78, 106]), 0x1aa2744c895),
((.up 74 [76, 90, 106]), 0x1aa2d44c895),
((.up 74 [76, 106, 10]), 0x1aa2644a815),
((.up 74 [90, 106, 10]), 0x1aa2d44a815),
((.low 74 [73, 76, 78, 66, 106, 10]), 0xd41382604a814),
((.low 74 [73, 76, 78, 66, 90, 10]), 0xb41382604a814),
((.cycle [74, 90, 106, 122]), 0x1ea3545a895),
((.up 75 [76, 79, 91]), 0x16e27c4c897),
((.up 75 [76, 79, 107]), 0x1ae27c4c897),
((.up 75 [76, 91, 107]), 0x1ae2dc4c897),
((.up 75 [79, 91, 11]), 0x16e27c4b817),
((.up 75 [79, 107, 11]), 0x1ae27c4b817),
((.up 75 [91, 107, 11]), 0x1ae2dc4b817),
((.low 75 [76, 73, 79, 67, 107, 11]), 0xd613c2604b816),
((.low 75 [76, 73, 79, 67, 91, 11]), 0xb613c2604b816),
((.cycle [75, 76, 107, 108]), 0x1b235c4c897),
((.up 76 [75, 74, 12]), 0x2644b895),
((.up 76 [75, 68, 12]), 0x2644b889),
((.up 76 [75, 92, 12]), 0x2e44c897),
((.up 76 [74, 68, 12]), 0x2644a889),
((.up 76 [74, 92, 12]), 0x2e44c895),
((.low 76 [75, 74, 80, 68, 92, 108]), 0x3605c0a01322584a088),
((.cycle [76, 92, 108, 124]), 0x3645c899),
((.up 77 [78, 79, 13]), 0x13e2744d81b),
((.up 77 [78, 93, 13]), 0x1762744d81b),
((.up 77 [78, 109, 13]), 0x1b62744d81b),
((.up 77 [79, 93, 13]), 0x17627c4d81b),
((.up 77 [79, 109, 13]), 0x1b627c4d81b)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows16OK : C6Projection.checkRows cut rows16 = true := by decide +kernel
private def rows17 : List C6Projection.Row := [((.up 77 [93, 109, 13]), 0x1b62ec4d81b),
((.low 77 [78, 79, 73, 69, 93, 109]), 0xda1742784e09b),
((.up 78 [77, 80, 74]), 0x1422744d895),
((.up 78 [77, 74, 70]), 0x13a26c4a88d),
((.up 78 [77, 74, 94]), 0x17a2744d895),
((.up 78 [77, 74, 110]), 0x1ba2744d895),
((.up 78 [77, 94, 110]), 0x1ba2f44e89b),
((.up 79 [77, 75, 71]), 0x13e26c4b88f),
((.up 79 [77, 75, 111]), 0x1be27c4d897),
((.up 80 [79, 72, 112]), 0x2844f891),
((.up 80 [78, 72, 96]), 0x1822844e891),
((.up 80 [78, 72, 112]), 0x2844e891),
((.up 80 [76, 72, 96]), 0x1822844c891),
((.up 80 [76, 72, 112]), 0x2844c891),
((.up 80 [72, 96, 112]), 0x30450891),
((.up 81 [82, 65, 113]), 0x1c629451883),
((.up 82 [84, 86, 90]), 0x16a2b4548a5),
((.up 82 [84, 90, 18]), 0x16a2a452825),
((.up 82 [86, 90, 18]), 0x16a2b452825),
((.low 82 [81, 86, 90, 66, 114, 18]), 0x720b415829451024),
((.low 82 [81, 84, 86, 66, 114, 18]), 0x720ac15029451024),
((.up 83 [84, 87, 91]), 0x16e2bc548a7),
((.up 83 [87, 91, 19]), 0x16e2bc53827),
((.low 83 [81, 87, 91, 67, 115, 19]), 0x730b615c29c51026),
((.low 83 [84, 81, 87, 67, 115, 19]), 0x730ae15029c51026),
((.up 84 [83, 116, 20]), 0x1d22a453829),
((.low 84 [83, 82, 92, 68, 116, 20]), 0x3a05c0a914c29044028),
((.up 86 [88, 118, 22]), 0x3b45682d),
((.up 88 [87, 86, 72]), 0x2bc56891),
((.up 88 [87, 84, 72]), 0x2bc54891),
((.up 88 [87, 96, 72]), 0x30457891),
((.up 88 [87, 72, 120]), 0x3c457891)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows17OK : C6Projection.checkRows cut rows17 = true := by decide +kernel
private def rows18 : List C6Projection.Row := [((.up 88 [86, 84, 72]), 0x2b454891),
((.up 88 [86, 96, 72]), 0x30456891),
((.up 88 [86, 72, 120]), 0x3c456891),
((.up 88 [84, 96, 72]), 0x30454891),
((.up 88 [84, 72, 120]), 0x3c454891),
((.up 88 [96, 72, 120]), 0x3c460891),
((.up 89 [90, 91, 93]), 0x1762dc5a8b3),
((.up 89 [91, 93, 25]), 0x1762dc59833),
((.cycle [89, 90, 91, 92]), 0x1722dc5a8b3),
((.up 90 [89, 94, 74]), 0x17a2d459895),
((.low 90 [92, 94, 82, 74, 122, 26]), 0x3d05e0b816a2904a034),
((.low 90 [89, 94, 82, 74, 122, 26]), 0x3d05e0b51642904a034),
((.low 90 [89, 92, 94, 82, 122, 26]), 0x3d05e0b816a2c852034),
((.low 90 [89, 92, 94, 82, 74, 26]), 0x2f05c0b51642904a034),
((.up 91 [92, 75, 27]), 0x1722dc4b837),
((.up 91 [95, 75, 27]), 0x17e2dc4b837),
((.up 91 [83, 75, 27]), 0x16e29c4b837),
((.low 91 [92, 95, 83, 75, 123, 27]), 0x3d85f0b816e2984b036),
((.low 91 [92, 89, 95, 83, 123, 27]), 0x3d85f0b816e2c853036),
((.low 91 [92, 89, 95, 83, 75, 27]), 0x2f85c0b71642984b036),
((.up 92 [91, 90, 124]), 0x2e45b8b5),
((.up 92 [91, 96, 76]), 0x1822e45b899),
((.up 92 [91, 96, 124]), 0x3045c8b7),
((.up 92 [91, 84, 124]), 0x2e45b8a9),
((.up 92 [91, 76, 124]), 0x2e45b899),
((.up 92 [91, 124, 28]), 0x2e45b839),
((.up 92 [90, 96, 124]), 0x3045c8b5),
((.up 92 [90, 84, 124]), 0x2e45a8a9),
((.up 92 [90, 76, 124]), 0x2e45a899),
((.up 92 [96, 84, 124]), 0x3045c8a9),
((.up 92 [96, 76, 124]), 0x3045c899),
((.up 92 [96, 124, 28]), 0x3045c839)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows18OK : C6Projection.checkRows cut rows18 = true := by decide +kernel
private def rows19 : List C6Projection.Row := [((.up 92 [84, 76, 124]), 0x2e454899),
((.up 92 [76, 124, 28]), 0x2e44c839),
((.up 93 [94, 89, 77]), 0x17a2ec5989b),
((.up 93 [94, 77, 125]), 0x1f62f45d89b),
((.up 94 [93, 96, 90]), 0x1822f45d8b5),
((.up 94 [93, 96, 86]), 0x1822f45d8ad),
((.up 94 [93, 96, 126]), 0x1fa3045e8bb),
((.up 94 [93, 90, 86]), 0x17a2ec5a8ad),
((.up 94 [93, 90, 126]), 0x1fa2f45d8b5),
((.up 94 [96, 90, 86]), 0x1822f45a8ad),
((.up 94 [96, 90, 78]), 0x1822f45a89d),
((.up 94 [96, 90, 126]), 0x1fa3045e8b5),
((.up 94 [96, 90, 30]), 0x1822f45a83d),
((.up 94 [96, 86, 126]), 0x1fa3045e8ad),
((.up 94 [96, 86, 30]), 0x1822f45683d),
((.up 94 [96, 78, 126]), 0x1fa3045e89d),
((.up 94 [90, 86, 126]), 0x1fa2f45a8ad),
((.up 94 [90, 78, 126]), 0x1fa2f45a89d),
((.up 94 [90, 126, 30]), 0x1fa2f45a83d),
((.low 94 [93, 90, 86, 78, 126, 30]), 0x3f05e8ba1682b04e03c),
((.up 95 [96, 93, 91]), 0x1822fc5d8b7),
((.up 95 [96, 91, 87]), 0x1822fc5b8af),
((.up 95 [96, 91, 79]), 0x1822fc5b89f),
((.up 95 [96, 91, 127]), 0x1fe3045f8b7),
((.up 95 [93, 91, 127]), 0x1fe2fc5d8b7),
((.up 95 [91, 87, 127]), 0x1fe2fc5b8af),
((.up 95 [91, 127, 31]), 0x1fe2fc5b83f),
((.up 96 [92, 88, 32]), 0x3045c841),
((.up 96 [88, 128, 32]), 0x40460841),
((.low 96 [95, 94, 92, 80, 128, 32]), 0x400608be1782e050040),
((.up 97 [98, 113, 65]), 0x38c62883),
((.up 97 [99, 113, 65]), 0x38c63883)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows19OK : C6Projection.checkRows cut rows19 = true := by decide +kernel
private def rows20 : List C6Projection.Row := [((.up 97 [101, 113, 65]), 0x38c65883),
((.up 97 [105, 113, 65]), 0x38c69883),
((.up 97 [113, 65, 33]), 0x38c41843),
((.up 100 [108, 116, 36]), 0x1d236464849),
((.low 100 [99, 104, 108, 116, 68, 36]), 0x3a06c0d019231844048),
((.low 100 [99, 98, 108, 116, 68, 36]), 0x3a06c0c918c31044048),
((.low 100 [99, 98, 104, 116, 68, 36]), 0x3a0680c918c31044048),
((.low 100 [99, 98, 104, 108, 68, 36]), 0x360680c918c31044048),
((.low 100 [99, 98, 104, 108, 116, 36]), 0x3a06c0d019231862048),
((.low 100 [99, 98, 104, 108, 116, 68]), 0x3a06c0d019231862088),
((.cycle [100, 108, 116, 124]), 0x3a46c8c9),
((.low 102 [104, 98, 110, 118, 70, 38]), 0x3b06e0d019a3104604c),
((.low 102 [101, 98, 110, 118, 70, 38]), 0x3b06e0cd1943104604c),
((.low 102 [101, 104, 98, 118, 70, 38]), 0x3b0680cd1943104604c),
((.low 102 [101, 104, 98, 110, 70, 38]), 0x370680cd1943104604c),
((.low 102 [101, 104, 98, 110, 118, 38]), 0x3b06e0d019a3286204c),
((.low 102 [101, 104, 98, 110, 118, 70]), 0x3b06e0d019a3286208c),
((.cycle [102, 110, 118, 126]), 0x1fa3b46e8cd),
((.low 103 [101, 99, 111, 119, 71, 39]), 0x3b86f0cf1943184704e),
((.low 103 [104, 101, 99, 119, 71, 39]), 0x3b8680cf1943184704e),
((.low 103 [104, 101, 99, 111, 71, 39]), 0x378680cf1943184704e),
((.low 103 [104, 101, 99, 111, 119, 39]), 0x3b86f0d019e3286304e),
((.cycle [103, 111, 119, 127]), 0x1fe3bc6f8cf),
((.up 104 [103, 102, 72]), 0x1a233c66891),
((.up 104 [103, 112, 72]), 0x34467891),
((.up 104 [103, 120, 72]), 0x1e234467891),
((.up 104 [102, 100, 72]), 0x1a233464891),
((.up 104 [102, 112, 72]), 0x34466891),
((.up 104 [102, 120, 72]), 0x1e234466891),
((.up 104 [100, 112, 72]), 0x34464891),
((.up 104 [100, 120, 72]), 0x1e234464891),
((.up 104 [112, 120, 72]), 0x3c468891)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows20OK : C6Projection.checkRows cut rows20 = true := by decide +kernel
private def rows21 : List C6Projection.Row := [((.up 106 [110, 122, 74]), 0x1ea3746a895),
((.low 106 [105, 108, 98, 122, 74, 42]), 0x3d06c0d51a43104a054),
((.low 106 [105, 108, 110, 98, 74, 42]), 0x3706c0d51a43104a054),
((.low 106 [105, 108, 110, 98, 122, 42]), 0x3d06e0d81aa34862054),
((.cycle [106, 108, 110, 112]), 0x3746c8d5),
((.cycle [106, 110, 122, 126]), 0x1fa3d46e8d5),
((.up 107 [111, 123, 75]), 0x1ee37c6b897),
((.up 107 [111, 123, 43]), 0x1ee37c6b857),
((.up 107 [123, 75, 43]), 0x1ee35c4b857),
((.low 107 [105, 111, 99, 123, 75, 43]), 0x3d86f0d71a43184b056),
((.low 107 [108, 105, 99, 123, 75, 43]), 0x3d86c0d71a43184b056),
((.low 107 [108, 105, 111, 99, 75, 43]), 0x3786c0d71a43184b056),
((.low 107 [108, 105, 111, 99, 123, 43]), 0x3d86f0d81ae34863056),
((.low 107 [108, 105, 111, 99, 123, 75]), 0x3d86f0d81ae34863096),
((.cycle [107, 108, 111, 112]), 0x37c6c8d7),
((.cycle [107, 108, 123, 124]), 0x3dc6c8d7),
((.cycle [107, 111, 123, 127]), 0x1fe3dc6f8d7),
((.up 108 [107, 106, 112]), 0x3646b8d5),
((.up 108 [107, 106, 124]), 0x3646b8d5),
((.up 108 [107, 112, 124]), 0x6c8d7),
((.up 108 [107, 112, 76]), 0x3646b899),
((.up 108 [107, 124, 76]), 0x3646b899),
((.up 108 [107, 124, 44]), 0x3646b859),
((.up 108 [106, 112, 100]), 0x3646a8c9),
((.up 108 [106, 112, 124]), 0x6c8d5),
((.up 108 [106, 112, 76]), 0x3646a899),
((.up 108 [106, 100, 124]), 0x3646a8c9),
((.up 108 [106, 100, 76]), 0x1b235464899),
((.up 108 [106, 124, 76]), 0x3646a899),
((.up 108 [106, 124, 44]), 0x3646a859),
((.up 108 [112, 100, 124]), 0x6c8c9),
((.up 108 [112, 100, 76]), 0x36464899)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows21OK : C6Projection.checkRows cut rows21 = true := by decide +kernel
private def rows22 : List C6Projection.Row := [((.up 108 [112, 124, 76]), 0x6c899),
((.up 108 [112, 124, 44]), 0x6c859),
((.up 108 [100, 124, 76]), 0x36464899),
((.up 108 [100, 124, 44]), 0x36464859),
((.up 108 [124, 76, 44]), 0x3644c859),
((.up 109 [110, 111, 77]), 0x1be3746d89b),
((.up 110 [109, 112, 106]), 0x3746d8d5),
((.up 110 [109, 112, 102]), 0x3746d8cd),
((.up 110 [109, 112, 126]), 0x3f46e8db),
((.up 110 [109, 106, 102]), 0x1ba36c6a8cd),
((.up 110 [112, 106, 102]), 0x3746a8cd),
((.up 110 [112, 106, 126]), 0x3f46e8d5),
((.up 110 [112, 106, 78]), 0x3746a89d),
((.up 110 [112, 106, 46]), 0x3746a85d),
((.up 110 [112, 102, 126]), 0x3f46e8cd),
((.up 110 [112, 102, 78]), 0x3746689d),
((.up 110 [112, 126, 78]), 0x3f46e89d),
((.up 110 [112, 126, 46]), 0x3f46e85d),
((.up 110 [106, 102, 46]), 0x1ba3546685d),
((.up 110 [106, 126, 46]), 0x1fa3746a85d),
((.up 110 [102, 126, 46]), 0x1fa3746685d),
((.up 111 [112, 109, 107]), 0x37c6d8d7),
((.up 111 [112, 109, 103]), 0x37c6d8cf),
((.up 111 [112, 109, 127]), 0x3fc6f8db),
((.up 111 [112, 107, 103]), 0x37c6b8cf),
((.up 111 [112, 107, 127]), 0x3fc6f8d7),
((.up 111 [112, 107, 79]), 0x37c6b89f),
((.up 111 [112, 107, 47]), 0x37c6b85f),
((.up 111 [112, 103, 127]), 0x3fc6f8cf),
((.up 111 [112, 103, 79]), 0x37c6789f),
((.up 111 [112, 103, 47]), 0x37c6785f),
((.up 111 [112, 127, 79]), 0x3fc6f89f)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows22OK : C6Projection.checkRows cut rows22 = true := by decide +kernel
private def rows23 : List C6Projection.Row := [((.up 111 [112, 127, 47]), 0x3fc6f85f),
((.up 111 [107, 127, 47]), 0x1fe37c6b85f),
((.up 112 [111, 110, 108]), 0x37c6e8d9),
((.up 112 [111, 110, 104]), 0x37c6e8d1),
((.up 112 [111, 110, 128]), 0x4046f8dd),
((.up 112 [111, 110, 48]), 0x37c6e861),
((.up 112 [111, 104, 128]), 0x4046f8d1),
((.up 112 [111, 104, 48]), 0x37c68861),
((.up 112 [110, 104, 48]), 0x37468861),
((.up 112 [110, 128, 48]), 0x4046e861),
((.low 112 [110, 108, 104, 128, 80, 48]), 0x800dc1b034050060),
((.low 112 [111, 108, 104, 128, 80, 48]), 0x800de1b034050060),
((.low 112 [111, 110, 104, 128, 80, 48]), 0x800de1b834050060),
((.low 112 [111, 110, 108, 128, 80, 48]), 0x800de1b836050060),
((.low 112 [111, 110, 108, 104, 80, 48]), 0x6f0dc1b034050060),
((.low 112 [111, 110, 108, 104, 128, 48]), 0x800de1b836068060),
((.low 112 [111, 110, 108, 104, 128, 80]), 0x800de1b8360680a0),
((.up 113 [114, 97, 49]), 0x39471863),
((.up 113 [115, 97, 49]), 0x39c71863),
((.up 113 [117, 97, 49]), 0x3ac71863),
((.up 113 [121, 97, 49]), 0x3cc71863),
((.up 116 [120, 124, 100]), 0x3c4748c9),
((.up 116 [120, 124, 84]), 0x3c4748a9),
((.up 116 [120, 124, 52]), 0x3c474869),
((.up 116 [124, 100, 84]), 0x3a4648a9),
((.up 116 [124, 100, 52]), 0x3a464869),
((.up 116 [124, 84, 52]), 0x3a454869),
((.low 116 [115, 114, 120, 100, 84, 52]), 0x3c0748e61c832054068),
((.up 118 [120, 126, 102]), 0x1fa3c4768cd),
((.up 118 [120, 126, 86]), 0x1fa3c4768ad),
((.up 118 [120, 126, 54]), 0x1fa3c47686d),
((.up 118 [120, 102, 86]), 0x1e23b4668ad)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows23OK : C6Projection.checkRows cut rows23 = true := by decide +kernel
private def rows24 : List C6Projection.Row := [((.up 118 [120, 102, 54]), 0x1e23b46686d),
((.up 118 [126, 102, 86]), 0x1fa3b4668ad),
((.up 118 [126, 102, 54]), 0x1fa3b46686d),
((.up 118 [126, 86, 54]), 0x1fa3b45686d),
((.low 118 [117, 120, 114, 126, 86, 54]), 0x3f0780ed1d43905606c),
((.up 119 [120, 127, 103]), 0x1fe3c4778cf),
((.up 119 [120, 103, 87]), 0x1e23bc678af),
((.up 119 [120, 87, 55]), 0x1e23bc5786f),
((.up 119 [127, 103, 87]), 0x1fe3bc678af),
((.up 119 [127, 103, 55]), 0x1fe3bc6786f),
((.low 119 [117, 115, 127, 103, 87, 55]), 0x3f8778ea1cc3385706e),
((.low 119 [120, 117, 115, 127, 87, 55]), 0x3f8780ef1d43985706e),
((.up 120 [119, 118, 116]), 0x1e23bc768e9),
((.up 120 [119, 118, 88]), 0x3c4778ed),
((.up 120 [119, 118, 56]), 0x1e23bc76871),
((.up 120 [119, 116, 88]), 0x3c4778e9),
((.up 120 [119, 88, 56]), 0x3c477871),
((.up 120 [118, 116, 88]), 0x3c4768e9),
((.up 120 [116, 88, 56]), 0x3c474871),
((.low 120 [119, 118, 116, 128, 104, 56]), 0x400788ee1d83a068070),
((.up 122 [124, 126, 106]), 0x3f47a8d5),
((.up 122 [124, 126, 90]), 0x3f47a8b5),
((.up 122 [124, 126, 58]), 0x3f47a875),
((.up 122 [124, 106, 90]), 0x3d46a8b5),
((.up 122 [124, 106, 58]), 0x3d46a875),
((.up 123 [124, 127, 107]), 0x3fc7b8d7),
((.up 123 [124, 127, 91]), 0x3fc7b8b7),
((.up 123 [124, 127, 59]), 0x3fc7b877),
((.up 123 [124, 107, 91]), 0x3dc6b8b7),
((.up 123 [124, 107, 59]), 0x3dc6b877),
((.up 123 [124, 91, 59]), 0x3dc5b877),
((.up 123 [127, 107, 91]), 0x1fe3dc6b8b7)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows24OK : C6Projection.checkRows cut rows24 = true := by decide +kernel
private def rows25 : List C6Projection.Row := [((.up 124 [123, 122, 128]), 0x4047b8f5),
((.up 124 [123, 122, 116]), 0x3dc7a8e9),
((.up 124 [123, 122, 92]), 0x3dc7a8b9),
((.up 124 [123, 122, 60]), 0x3dc7a879),
((.up 124 [123, 128, 116]), 0x4047b8e9),
((.up 124 [123, 116, 92]), 0x3dc748b9),
((.up 124 [122, 128, 116]), 0x4047a8e9),
((.up 124 [122, 128, 60]), 0x4047a879),
((.up 124 [122, 116, 92]), 0x3d4748b9),
((.low 124 [122, 128, 116, 108, 92, 60]), 0x800f41d03605c078),
((.low 124 [123, 128, 116, 108, 92, 60]), 0x800f61d03605c078),
((.low 124 [123, 122, 116, 108, 92, 60]), 0x7b0f41d03605c078),
((.low 124 [123, 122, 128, 108, 92, 60]), 0x800f61e83605c078),
((.low 124 [123, 122, 128, 116, 92, 60]), 0x800f61e83a05c078),
((.low 124 [123, 122, 128, 116, 108, 60]), 0x800f61e83a06c078),
((.low 124 [123, 122, 128, 116, 108, 92]), 0x800f61e83a06c0b8),
((.up 125 [126, 93, 61]), 0x1fa3ec5d87b),
((.up 125 [127, 93, 61]), 0x1fe3ec5d87b),
((.low 125 [126, 121, 117, 109, 93, 61]), 0x3f07d8f21d43685d07a),
((.up 126 [122, 118, 94]), 0x1fa3d4768bd),
((.up 126 [122, 110, 94]), 0x1fa3d46e8bd),
((.up 126 [122, 110, 62]), 0x1fa3d46e87d),
((.low 126 [128, 122, 118, 110, 94, 62]), 0x4007e8f41d83705e07c),
((.low 126 [125, 128, 122, 118, 94, 62]), 0x4007e8fa1e83b05e07c),
((.low 126 [125, 128, 122, 118, 110, 62]), 0x4007e8fa1e83b06e07c),
((.low 127 [128, 123, 119, 111, 95, 63]), 0x4007f8f61dc3785f07e),
((.low 127 [128, 125, 123, 111, 95, 63]), 0x4007f8fa1ec3785f07e),
((.low 127 [128, 125, 123, 119, 95, 63]), 0x4007f8fa1ec3b85f07e),
((.up 128 [127, 126, 112]), 0x4047f8fd),
((.up 128 [127, 126, 96]), 0x2023fc7e8c1),
((.up 128 [127, 124, 120]), 0x4047f8f1),
((.up 128 [127, 124, 112]), 0x808ff)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows25OK : C6Projection.checkRows cut rows25 = true := by decide +kernel
private def rows26 : List C6Projection.Row := [((.up 128 [127, 124, 96]), 0x4047f8c1),
((.up 128 [127, 120, 112]), 0x4047f8f1),
((.up 128 [127, 112, 96]), 0x4047f8c1),
((.up 128 [126, 124, 120]), 0x4047e8f1),
((.up 128 [126, 124, 112]), 0x808fd),
((.up 128 [126, 124, 96]), 0x4047e8c1),
((.up 128 [126, 120, 112]), 0x4047e8f1),
((.up 128 [126, 112, 96]), 0x4047e8c1),
((.up 128 [124, 120, 112]), 0x808f1),
((.up 128 [124, 120, 64]), 0x40478881),
((.up 128 [124, 112, 96]), 0x808c1),
((.up 128 [124, 112, 64]), 0x80881),
((.up 128 [124, 96, 64]), 0x40460881),
((.up 128 [120, 112, 96]), 0x404788c1),
((.nth 10 42 59), 0xd712e1e42b817),
((.nth 11 19 35), 0xc915226424829),
((.nth 11 19 62), 0xff1522643f829),
((.nth 11 26 47), 0x16e26430837),
((.nth 11 29 42), 0xd717a2642b83d),
((.nth 11 31 35), 0xc918226424841),
((.nth 11 31 42), 0xd71822642b841),
((.nth 11 31 47), 0x18226430841),
((.nth 11 31 59), 0x1822643c841),
((.nth 11 35 37), 0xcd19226426849),
((.nth 11 35 47), 0x19226430849),
((.nth 11 35 59), 0x1922643c849),
((.nth 11 37 41), 0xd519a2642a84d),
((.nth 11 38 42), 0xd719e2642b84f),
((.nth 11 42 47), 0x1ae26430857),
((.nth 11 42 54), 0xef1ae26437857),
((.nth 11 42 55), 0xf11ae26438857),
((.nth 11 42 59), 0x1ae2643c857)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows26OK : C6Projection.checkRows cut rows26 = true := by decide +kernel
private def rows27 : List C6Projection.Row := [((.nth 11 47 55), 0x1e226438861),
((.nth 11 47 59), 0x2643c861),
((.nth 26 31 42), 0x6b8c116e15c20837),
((.nth 26 42 47), 0xd716e1842b837),
((.nth 26 42 59), 0xd716e1e42b837),
((.nth 26 47 59), 0x16e1e430837),
((.nth 31 35 37), 0x668c918213424841),
((.nth 31 35 47), 0xc918218424841),
((.nth 31 35 55), 0x788c91821c424841),
((.nth 31 35 58), 0x7b8c91821dc24841),
((.nth 31 42 59), 0xd71821e42b841),
((.nth 31 47 54), 0xef1821bc30841),
((.nth 35 42 55), 0x788d71921c42b849),
((.nth 35 47 55), 0xf11921c430849),
((.nth 35 47 59), 0x1921e430849),
((.nth 35 55 59), 0xf11921e438849),
((.nth 42 47 59), 0x1ae1e430857),
((.nth 42 59 60), 0xfb1ae1ec3c857),
((.pair 16 0 32 1), 0x23),
((.pair 16 1 32 1), 0xa3),
((.pair 19 0 32 1), 0x54028),
((.pair 21 0 25 0), 0x1682b01a02c),
((.pair 21 0 32 1), 0x5602c),
((.pair 21 0 37 0), 0x1982b02602c),
((.pair 21 0 55 0), 0x1e02b03802c),
((.pair 22 0 32 1), 0x5702e),
((.pair 25 0 32 1), 0x5a034),
((.pair 26 0 32 1), 0x5b036),
((.pair 31 0 32 1), 0x60040),
((.pair 32 1 35 0), 0x64048),
((.pair 32 1 37 0), 0x6604c),
((.pair 32 1 38 0), 0x6704e)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows27OK : C6Projection.checkRows cut rows27 = true := by decide +kernel
private def rows28 : List C6Projection.Row := [((.pair 32 1 41 0), 0x6a054),
((.pair 32 1 42 0), 0x6b056),
((.pair 32 1 55 0), 0x78070),
((.pair 32 1 61 0), 0x7e07c),
((.pair 32 1 62 0), 0x7f07e),
((.pair 35 0 42 0), 0x1ac3202b048),
((.pair 37 0 41 0), 0x1a83302a04c),
((.pair 37 0 55 0), 0x1e03303804c),
((.pair 37 0 61 0), 0x1f83303e04c),
((.pair 38 0 42 0), 0x1ac3382b04e),
((.pair 41 0 61 0), 0x1f83503e054),
((.hole 1), 0x102004),
((.firstc true 0 1), 0x295205),
((.hole 2), 0x103006),
((.stayc true 1 1), 0x29f52b),
((.firstc true 1 2), 0x29f207),
((.incc true 1 2 2), 0x150295a07),
((.hole 4), 0x20a),
((.incc true 2 2 4), 0x15529fa0b),
((.incc true 2 3 4), 0x155aa0a0b),
((.stayc true 3 2), 0x2b4555),
((.stayc true 3 3), 0x2b5557),
((.hole 8), 0x212),
((.incc true 4 3 8), 0x15fab4a13),
((.incc true 4 4 8), 0x1602b5a13),
((.stayc true 5 3), 0x2c957f),
((.stayc true 5 4), 0x2ca581),
((.hole 13), 0x8704e01c),
((.stayc true 6 3), 0x2d3593),
((.stayc true 6 4), 0x2d4595),
((.incc true 6 4 13), 0x16a2c9a1d),
((.incc true 6 5 13), 0x16aacaa1d)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows28OK : C6Projection.checkRows cut rows28 = true := by decide +kernel
private def rows29 : List C6Projection.Row := [((.hole 14), 0x8784f01e),
((.stayc true 7 4), 0x2de5a9),
((.incc true 7 4 14), 0x16f2d3a1f),
((.stayc true 7 5), 0x2df5ab),
((.incc true 7 5 14), 0x16fad4a1f),
((.incc true 7 6 14), 0x1702d5a1f),
((.hole 16), 0x88851022),
((.incc true 8 5 16), 0x174adea23),
((.incc true 8 6 16), 0x1752dfa23),
((.incc true 8 7 16), 0x175ae0a23),
((.stayc true 9 5), 0x2f35d3),
((.stayc true 9 6), 0x2f45d5),
((.stayc true 9 7), 0x2f55d7),
((.stayc true 10 5), 0x2fd5e7),
((.stayc true 10 6), 0x2fe5e9),
((.stayc true 10 7), 0x2ff5eb),
((.stayc true 11 5), 0x3075fb),
((.stayc true 11 6), 0x3085fd),
((.stayc true 11 7), 0x3095ff),
((.stayc true 12 5), 0x31160f),
((.stayc true 12 6), 0x312611),
((.stayc true 12 7), 0x313613),
((.stayc true 13 5), 0x31b623),
((.stayc true 13 6), 0x31c625),
((.stayc true 13 7), 0x31d627),
((.hole 28), 0x8e85d03a),
((.stayc true 14 6), 0x326639),
((.incc true 14 6 28), 0x19331ba3b),
((.stayc true 14 7), 0x32763b),
((.incc true 14 7 28), 0x193b1ca3b),
((.stayc true 15 6), 0x33064d),
((.stayc true 15 7), 0x33164f)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows29OK : C6Projection.checkRows cut rows29 = true := by decide +kernel
private def rows30 : List C6Projection.Row := [((.stayc true 16 6), 0x33a661),
((.stayc true 16 7), 0x33b663),
((.stayc true 17 6), 0x344675),
((.stayc true 17 7), 0x345677),
((.stayc true 18 6), 0x34e689),
((.stayc true 18 7), 0x34f68b),
((.stayc true 19 6), 0x35869d),
((.stayc true 19 7), 0x35969f),
((.stayc true 20 6), 0x3626b1),
((.stayc true 20 7), 0x3636b3),
((.stayc true 21 6), 0x36c6c5),
((.stayc true 21 7), 0x36d6c7),
((.hole 44), 0x9686d05a),
((.stayc true 22 7), 0x3776db),
((.incc true 22 7 44), 0x1bbb6ca5b),
((.stayc true 23 7), 0x3816ef),
((.hole 49), 0x99072064),
((.stayc true 24 7), 0x38b703),
((.incc true 24 8 49), 0x1c6381a65),
((.hole 50), 0x99873066),
((.stayc true 25 8), 0x396719),
((.incc true 25 8 50), 0x1cb38ba67),
((.incc true 25 9 50), 0x1cbb8ca67),
((.hole 52), 0x9a87506a),
((.stayc true 26 9), 0x3a172f),
((.incc true 26 9 52), 0x1d0b96a6b),
((.incc true 26 10 52), 0x1d1397a6b),
((.stayc true 27 9), 0x3ab743),
((.stayc true 27 10), 0x3ac745),
((.hole 56), 0x9c879072),
((.stayc true 28 10), 0x3b6759),
((.incc true 28 10 56), 0x1db3aba73)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows30OK : C6Projection.checkRows cut rows30 = true := by decide +kernel
private def rows31 : List C6Projection.Row := [((.stayc true 29 10), 0x3c076d),
((.stayc true 30 10), 0x3ca781),
((.stayc true 31 10), 0x3d4795),
((.capc true), 0x7a9)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rows31OK : C6Projection.checkRows cut rows31 = true := by decide +kernel
private def rows : List C6Projection.Row := (((((rows0 ++ rows1) ++ (rows2 ++ rows3)) ++ ((rows4 ++ rows5) ++ (rows6 ++ rows7))) ++ (((rows8 ++ rows9) ++ (rows10 ++ rows11)) ++ ((rows12 ++ rows13) ++ (rows14 ++ rows15)))) ++ ((((rows16 ++ rows17) ++ (rows18 ++ rows19)) ++ ((rows20 ++ rows21) ++ (rows22 ++ rows23))) ++ (((rows24 ++ rows25) ++ (rows26 ++ rows27)) ++ ((rows28 ++ rows29) ++ (rows30 ++ rows31)))))
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 32768 in
private theorem rowsOK : C6Projection.checkRows cut rows = true := (C6Projection.checkJoin cut ((((rows0 ++ rows1) ++ (rows2 ++ rows3)) ++ ((rows4 ++ rows5) ++ (rows6 ++ rows7))) ++ (((rows8 ++ rows9) ++ (rows10 ++ rows11)) ++ ((rows12 ++ rows13) ++ (rows14 ++ rows15)))) ((((rows16 ++ rows17) ++ (rows18 ++ rows19)) ++ ((rows20 ++ rows21) ++ (rows22 ++ rows23))) ++ (((rows24 ++ rows25) ++ (rows26 ++ rows27)) ++ ((rows28 ++ rows29) ++ (rows30 ++ rows31)))) (C6Projection.checkJoin cut (((rows0 ++ rows1) ++ (rows2 ++ rows3)) ++ ((rows4 ++ rows5) ++ (rows6 ++ rows7))) (((rows8 ++ rows9) ++ (rows10 ++ rows11)) ++ ((rows12 ++ rows13) ++ (rows14 ++ rows15))) (C6Projection.checkJoin cut ((rows0 ++ rows1) ++ (rows2 ++ rows3)) ((rows4 ++ rows5) ++ (rows6 ++ rows7)) (C6Projection.checkJoin cut (rows0 ++ rows1) (rows2 ++ rows3) (C6Projection.checkJoin cut rows0 rows1 rows0OK rows1OK) (C6Projection.checkJoin cut rows2 rows3 rows2OK rows3OK)) (C6Projection.checkJoin cut (rows4 ++ rows5) (rows6 ++ rows7) (C6Projection.checkJoin cut rows4 rows5 rows4OK rows5OK) (C6Projection.checkJoin cut rows6 rows7 rows6OK rows7OK))) (C6Projection.checkJoin cut ((rows8 ++ rows9) ++ (rows10 ++ rows11)) ((rows12 ++ rows13) ++ (rows14 ++ rows15)) (C6Projection.checkJoin cut (rows8 ++ rows9) (rows10 ++ rows11) (C6Projection.checkJoin cut rows8 rows9 rows8OK rows9OK) (C6Projection.checkJoin cut rows10 rows11 rows10OK rows11OK)) (C6Projection.checkJoin cut (rows12 ++ rows13) (rows14 ++ rows15) (C6Projection.checkJoin cut rows12 rows13 rows12OK rows13OK) (C6Projection.checkJoin cut rows14 rows15 rows14OK rows15OK)))) (C6Projection.checkJoin cut (((rows16 ++ rows17) ++ (rows18 ++ rows19)) ++ ((rows20 ++ rows21) ++ (rows22 ++ rows23))) (((rows24 ++ rows25) ++ (rows26 ++ rows27)) ++ ((rows28 ++ rows29) ++ (rows30 ++ rows31))) (C6Projection.checkJoin cut ((rows16 ++ rows17) ++ (rows18 ++ rows19)) ((rows20 ++ rows21) ++ (rows22 ++ rows23)) (C6Projection.checkJoin cut (rows16 ++ rows17) (rows18 ++ rows19) (C6Projection.checkJoin cut rows16 rows17 rows16OK rows17OK) (C6Projection.checkJoin cut rows18 rows19 rows18OK rows19OK)) (C6Projection.checkJoin cut (rows20 ++ rows21) (rows22 ++ rows23) (C6Projection.checkJoin cut rows20 rows21 rows20OK rows21OK) (C6Projection.checkJoin cut rows22 rows23 rows22OK rows23OK))) (C6Projection.checkJoin cut ((rows24 ++ rows25) ++ (rows26 ++ rows27)) ((rows28 ++ rows29) ++ (rows30 ++ rows31)) (C6Projection.checkJoin cut (rows24 ++ rows25) (rows26 ++ rows27) (C6Projection.checkJoin cut rows24 rows25 rows24OK rows25OK) (C6Projection.checkJoin cut rows26 rows27 rows26OK rows27OK)) (C6Projection.checkJoin cut (rows28 ++ rows29) (rows30 ++ rows31) (C6Projection.checkJoin cut rows28 rows29 rows28OK rows29OK) (C6Projection.checkJoin cut rows30 rows31 rows30OK rows31OK)))))
private def store : Replay.Store := C6Projection.mkStore 10 (rows.map Prod.snd)
private def prog1 : ReplayFast.Prog := (.seq ((.seq (ReplayFast.packedGroup 6 0xafc16e811906010a8e380848b0ac613f43e585950dfa08242cb870704c618bc25b8543081e102c24086f901560994041819b05461a4434b867f0e0a1c2408c87e885471be432c86530c6617b4384870502d20eec08c818c84cb13f4262807300ea15542b085570c761c242e485b10b6e05a41dd86530dfe17b42fa870505ba046417887db0611098e09b81390df21204374425184ca098c17685a50e2104a612882a105461e9c3d787bb0f561ecc093c00b0f6d03ee0b380cb0322067407240f5821e068409381290322062c072804101f603d23e4c2090f91126e15f82c30a19105624c8415093519ae056866a90271104209481185e60ee4186480f8a0216e42ef42ad86120ab4185480d82320f140cb430186120c04187480b865606f2404c09f014a181a403c047008207940f1824f0352025e04980970025201637286e70e990ac61bb837906f60df4155c2ab0562024a04dc095014e026a0c8c191008a064a401c4c909aa10f2400c34102a20dbc1b98192876f0f241db87050e121a0e00786828fff013422f845b0df21bb405581530315116600683fb08b1119e1fb83f108b3122c262850c8183116437686f50182119a3fec117058a037a3fdc05900f91fe60da81ee8fef073c0df47f587be161421947f380720402335c23d00e601fa2d3c0ad00e604e4042434d863e038a077c01301de1f3a176c5a705d909ce0a882dd04e619ac1a683828fe30ba40a983828fdf06d40df47c9834a06f2387c1090f910efe1df828305291bc625a862f0cb115ae2b586f08e1b02cc07246f18c661952377c1070201181e39b87410e921cf2075c0eb009516a627484ed0879104602e84108ac315542b0855685cf181430382e685db097c2d482630e190b9e17682e705ca1bba176c6f105da1c3a3f5c2df0fd51fb6179830a8fd703c419083088fd305a40c642b385660aaa3f3c5ad08791f1600787c48fcb05bc0c647e385e604023f0c5910b5e17623efc5eb0d0e194a3ebc4570d1e1f5a28bc3e30c06145a3eec30b0fb70ecc1cf47d98c56194a3ebc5a30ba91f5618d809a8fa7032c0b3812a8fa317042eb40bb8176037a3e7c2af05551f3605980f08f97151420a85468f9300e402547c781960382341c6830b66175a3e2c68d0b2e17523e1c2df06291f062dc86830bad17962f282aa8f7f0bc4103830a8f7b11542ea47b98afa17523dac355068209341b745e9878a05bc179818d06520c32005c00b0f7d14f629e87b48bcf17b42f780e0884701dc21145e5855e004a2f1c37706f20aaa2c5c3df0a1d14fe1f1851a8a7b1ee43de800b8f821f0c3e387c48013002c2f480088a77002c2f380088a73002c2f280088a6f002c2f18008800f162c003400f8a7e003a29ac53d001d14ce29d800e8a6314e4007452f8a6e003a282c535001d140e299800e8a0314c400744ff8a5e003a001c00b0a0a000a27ec00b0a06000a263c00b0a02000a262c00b09fe000a245c00b09fa000a244c4c7000d121e2628006890b122c00744838912003a240c487001d11fe242800e88fb120c007447b8902003a23cc47f001d117e23e800e88bb11ec007445b88f2003a22cc00308be002a22bc45d001d115622d800e88a71164007445188ae003a227c455001d1136229800e889711440034449889e001a223c44d000d11162258006888711240034441888e001a21fc445000d10f62218006800b001c22080048877001c21f80048873001c21e8004886f001c21d8004880b001c21c80048807001c21b8004801b003c202800c8803003c201800c87ff003c200800c87fb003c1ff800c87f7003c1fe800c87f3003c1fd800c87ef003c1fc800c87eb003c1fb800c87e7003c1fa800c87e3003c1f9800c87df003c1f8800c87db003c1f7800c87d7003c1f6800c87d3003c1f5800c87cf0fa400743e587ce003a1f1c3e5001d0f861f1800e87bf0f84007433987be003a169c33900110b461698008859f0b4400442ad859e0022155c2ad00110aa600482ab00150a9e00482a900150a9600482a700150a8e00482a500150a8600482a30015094600482a10015093e1288004842b093c0024213842a0032108c2130019083e108800c841b083c006420b841a0032104c20b0019081e104800c840b081c0064203840a00320a4c2030019046e0a480048233046c00641178232003208ac1170019044e08a800c8223044c006410f82220032086c10f0019042e086800c8213042c00640b182120032000c00101620022057c0af001902b6056800c815702ac00640a981520032053c0a700190296052800c8147028c00640a18142003204fc09f0019026604c8004812b001404a80068127024c0024091800a0244003408f800a023c003408d800a0234003408b800a022c0034089800a0224003404f801a013c007404d801a0134007404b80960032024c00d0092003a023c00d008e003a022c00d008a003a021c00d0086003a020c00d0082003a01fc00d007e003a01ec00d007a003a01dc00d0076003a01cc039001900de01b800c806b00d4006403380660032018c031001900be006802f001d00ae015800c805300a40064027804e0032012c0250019008e011800c80430084000401f803e000200ec01d0001006e00d8000802f005c0004015802a0002009c0130001004600080110005) (ReplayFast.packedGroup 6 0xedc33287090c8e151c12885cb0ba20efc2ab86ff00ea14a42248424885b1bf426384c50916141428983f187e214721bac4c50916013c10783750a221bea209c0ad09fa131403f866b080301d42aa43b78dc215821bac213041e1c142f586fa86e71c042b2812f09fa122c1b986290b2e151a1b9c707079a0f4438284850df10ab608487c685471c1c37c862f0c621bd40a8818b071e0e0a111c19b031904be1ff812e82d71c0427e848b0f9609942a240658b2e165438382dd0df901860308065002504be111812f0dd205ac38282c5022e0844380856304c60a8c37c80ab023a165c2ca87070dfa0f3c16e8309065206340b387ff0de5047637c80ab0dd21c1408b87010dca000c27e848b0a8e1f2c2a286290c621bd402d870702a20f3c0c5819d03420ca406f80e10176049415680bd01aa034c009811d0f9d0a8e34a8223025e1ba40b58705058a0844380856304c613f424582a30a8e10042ea86290b6614bc38387090dfa0b7417642a38d2a088c09786e902d61c1416282110e02158c13185970b2a1c1c37e82dd05da0a8c38442ed8dd21c1408b83b906020ca418f80e101961ffc37942a38b6600342eb416b82d6121437c426580b6104a0b5c7010ac6003c13286910bae16c437f85b70d061c243e28707044604bc374826309fa1314055811502d20eec15182cd05da0eb41a1839f0c760d8c2aa8655085a05aa1a1c2fd08f21bca176c709077612140c642a38e02158c3418709025e003c34885d70b621bfc131847902d21ba408a86f301960bf401c86ef01c1099638085630d061c243e28707044604bc374826305da0b2c1db82a3022a12140b480ab049a1c0427e848b031a200413286f50c5e150a151c4850df1099602d824d03360dcc03e87b508161bd2111c7010ac6131424586fb0a660fec287405b881e016c37a416b89fa13142aa849d0cc904be3808563098a122c09786fb0a660f84287412f825e120437c412f84ca1c042b1863b02d61bd427e84c504461c241b1812f0aaa1c1c314837484470994380856305da18ec27e84c50b6615842ad8223054504be0a880ab0e02158c176863b04c613f4262848b025e0d8c1dd85550ab201d42d886ff0686177c32a85c90a9a10a42a245df8bea17b43828119101a0ca43df454d81561c0427e848b0d2a17240c885450336016c04143438c761304257866484cb05ac37a87010ac6098c27e84c509160d0c34d80ab04ca08fc2b0870902d215342a385450c52016c383867502a20eec320855500ea10a4041819b090206422a6c7010ac61584384816901561bd427e848b0b32165c3838151077615342d885b70dfe1aa4327854300b6104c21885df0b921a72327c5950dfa165c32746a9871e12040c8454d8e02165437e85970dea158c27e84c50aae15642a683748d37120437c4265868605ac37a87010ac6098c27e84c5091602ac15182650a8e1514314805b0e0e19d40a886410aaa156c03985b304e6021438485d5033605a4007880d0e09190631986410e1210042ea8169077616c42db800f0dfe1c142efc2f1101a0eb41cf426586860a8c055816b0dea1c042b1826309fa122c2cc85970b2a1c1c37e81510412177c2a1805b082610c4132808503361a6c319870902d20eec0c8880d0d2a1a7638285ed0ca51a6e27e84c50ab6172432c45df8b2e1c1c0a885950dfa02ac2b184fd098a15342aa855b00e616cc38481690776193c1c7838d03221aa403f454d8e0e0544319870902d20eec327838f09020642151c0ab02d61bd4380856304c601d41ba862904e6177c38386330a9a0544384840102d20eec2ca86fd0c9e0e3c0c8880d05461c121bac70109fa122c2a185470b320dd22efc07502d61bd4380856304c613f424582730d36151402d8675001a1752139c7010c521c1c0a880ab09fa122c34a86910d2e1c1408c818b03360e3c042805b0a8a165413986fc8803177c20085da8d3718a438385630b2a1bf4104869b085a19542fa85ed06b51a6e38380ab00fe0e3432783bb079e1c2438286830bda113432a84af0849193e383827309061c121bac6f500b610a4209435b8e0a0f3c08c85950dfa0b74139839906110d0e0b586f50e02158c13184fd098a122c12683750a8a150c2cb85950e0e1bf432786470d3602ac1e581510d3a01d41a185590d921afc03f8425071a113413985d7001e1c121a1c24d0e0e0f2c1a185b10b661bfc384848306b51a7605584fd098a15542ad80730daa1afc2d9807f0e12066c0b481908d37120437c437582d6098c37a805b0cea0934380856309fa122c1ba85470c52193c3188707076e17542ed85010a5e003c2d986ff0dfa0d6c384467588a2115420943758dea016c126856309fa13142cc85970b2a104c38386fd08aa1afc2148341076e15842ab87090b621bfc241835b84121c1415f82dd05e20dbc1ba831286b31efc38242ed89fa13141aa835906b60bb438442a388ae1a6c00785d682d70a8c380848b0ac613f43e585950dfa165c2c682630c5e150c207840b090205aa332c4fd098a15642aa85b50b4b01d4212456189fa131431982ed8b6615620b5c24d0e0e14ec00484fd098a1be405583cb00fa066c18c82ed0ac205a40b587090c6616cc2ac855b0cea1a7436484250dc610e433245618df201340c642ed84121a4433f87050e12))) ((.seq (ReplayFast.packedGroup 6 0x122c0a881950336067404280df00b602cc2a186ed08fe0d6a237c0cb0255113e0da803903dd106622b87010ae2003434a85d7088a104c22784810b2a1bf410486e90b2e1c1c026848508be1c1437980650196038418f8811061e1c2417b8418889f104c224c481090a1ba41628704846708a4119812a888b1c042b880510e06104c11f807309fa122c2a287cb00b619d4139800d0ba9110e0cd818a84e7122c380857109fa1f2c37a85470d2a09cc37c44338a021a142dc85d8885f04340bc87e2885700ac376434d898e13141a642ed8c1a0bb2214c02b01e110662dc86fe88271bec380856f0c8d100624584c50df614cc380856f0a1e0fe41cb84fd0a8e19342ea43ef8df617c42ba839681b31bcc29c86e701b211ba1f2c6fd0a62131c24582d70c0214fc376408d8e362014391872d0e2e018438c808d0e421e64393879d0e561e5439887910e6a1e3439d87890e921e143a887810eae1df43ae87750ec60efe3b78768801714ec00487b10a7a1edc3d7800b05521eea1dbc52b07de14921c0c6ff06e7182c281852a85db131c26286ff0a060d62030c6e500060182131c05b010908be28786fa825f04bc37c422382a604440c5412f8216059c0c64051825e02b41318701098e13f4262848b0aca0dcc1ba8051045e18cc38482230a8a150c12886430496172c1cb8249052a174414186ff07da14a2111c0510df208bc319870902d204bc1b980ad04c6088c14d804d0319088e380805b00a21be411786330e1205a4097856506e602b413184fd098a0e0412885cb08920bb4124823d0df60e5c2ab85eb00ea1c14041811904450e06380805b00a21be411786330e1205a431d812f0aca0dd41b980ad04c614ec29b84c709fa122c2a387cb0c52190c37a870702a206440cd83ad072e092403e8449050a0a542b183a3073e09842e785b107021bf428f86ff07c60d0c3044397898a122c28586fa845f014437c812f0e0215941ba8373015a098c27e848b072e0edc2a387cb0a8a18a437a822f0e0e05440cd804d03150ede05684c709fa131412885cb0ab208f42098294872f014409787010aca0dcc056826309fa122c14b822f0496150a117c0ad09fa131402d822f0cd61004041424b85361be431786290dea1c1c0a8804d031508be21483b680a304bc380856509fa1314217822f00a2172c2ac4051885e110c380812f04a215941ba8373015a131c26286330e12014414a8283050a174437f83ed0a51014631987090496110c380812f085e09441b98565015a098c27e848b052e0e5c03e805b0a8618bc31486310dea1c1c0ad8050872f0a641f287010aca098c27e848b072e10a421585430c5e190c37a8511077d0e5e117842f0e0204bc2b284fd098a172c2ab435987ce149a117c3e507fe110c380812f085e09442b2837506e602b41318073045e18cc2a785510e1209f414a8297066a01fc04284bd0d7a016c21987f507fa0ce437d844f0dd21bfc08b82c506b108be2218701025e10bc128856506ea0dcc05684c709fa13141cb8295045e104e13d85d10d721b1c2ad86ff0cca16921cbc07307ca10bc125844707fe110c380812f04a20dcc2b280ad04c6131c27e848b072e0a5c2098085097a1a9402d85430c5218c4383838305ba0b7c17086fd0dda164c1f184cb0a3610f41fe841908650f96242870480ab180417586fc80a31c1c05686e500060bb41cb8297070e01f403f837d06f6014402a806900de025a176c375015a131c27e84c5052a0a0c142827d0ba21bfc294855907ca177a125c3ff08861c04097842f04a2092c2b2837304c60bb42a0805b088a1c242e5849e888b1c042b286330d021964222865c893f0dd405684c7098a112403e8297052a127c14185d10dfe19961f28528889313f426284290d72155a176c3ff08861c04097842f04a2092c2b2837304c613f4245854308921a541764645898e122c16e82df05c21bf437684ff0a7d1446240847d0dd21bb405987fc889f1adc29d8539098e1314294852b07ce1aec30b444986ea02b426384fd098a12b425e864508260a5c14a849f0b961744332855b04f611241a6c5290dfd0bb631487070c5e1bd42b2837505da19540268481090a11f422f86470dd21c1437686f3059a0b7c05980cb069a0c22176c6290e0e15941ba86330e121204242847d0c8e1ba438286ed058a0b7c17644458e0213f424584b5097a19442a18265888a0992221c12f04921c042b28646885f04bc380856506ea0dcc13184fd0916151c3e585450c52016c383842f102605ac201844f0886127c32082490c8d142e28583fd0a21191e37d84c5091600341fd850e8c8302b403e82970ac5127e24f85c3850a170c384449f8bbe13f426285590ab609f42d28709093e12b4362868109f5177e27e84c50c6618e438485a5050a09f42ab4563852a098424ec4c709161bf4297851c885f18a4383856506ea02b426384fd098a122c214842f076e18cc32187090d72155c14283bf0492127414a85cf04c20fd42a6c51d0df912763838335009a1204242847d0dd21c1437682c5084b0b7c18443bf898a122c28586fa876f13f426286b90aa9092e09783b7052e092c380856504c60efc32386c308250efe12587010aca02b427e848b0a86016c361807c876f092c380856506ea02b426384fd098a122c36186e10d96) (ReplayFast.packedGroup 6 0xd04329450585e20bcc2944381898e122c1c042b38e0e1b940018383070a0d1c158422b8e0a045c2968300842f1b9400184fd045208ac0dc82b3042d12f6263848b05ba0b841c0c6fd0a320fdc28f42938df614140974291898e13141c042138e0a1c1c25082130a7614dc263848b07320cd41c18293052209842b186fd07ee0f8c304851e89430b7c16e86ed0dfa0f8c24e449f8df614cc097c4c5091604ba23ac399070511160ac847d0dd910c622a87010ae600342ea428185021c1206cc6e908ea128422e80d8885b1c1426384c500ca1724186838185e20bd41b4c3b70dfd0a06140830a84e714cc280827285871584381405185860142140c705098e13143df82f304f70bd437f86f30a020d62139c1a30dfd092e262848b009e0844097c58b0df5047608780de810b0a04042408d84a2172c14a8085898e131413e827b0701014615f83968017002c38080510ae202142988706810b0f441e686f9090a1c12028c70100a21c1c2b8853080a31c042b8808d001611140288703047a02b4039808500fe066c2428479025e1bca042c0850e02002c281844500a21c0c11e80ad09fa122c26084bd086212e437486f90a86151437a811502a209440c5824b06520a5413e811d0e110236042800b0e0209cc2bc808c84e71c14042844500a21c0c005823d015a01cc03f849f033612ec25b86f90a561bd2046c7050e02140c27e848b098212f421884b90dd21be42a185450dea14b41ad40858e02002c22280510e0608f405680730a16021403f80ed011a09cc1b487070c5215c4132436987a21c1424286f884e71bd438083d9079a1be4383862904ca15d428886fa84cb1c0427e848b0a8609942a3408d885a120c38085710e0213f424585510e0a1c0421683ef001602b4028870300e608f4222808500fe0c6428184c7098a156c29282bf0bea023437f864508ba1bcc086830d10220bec38485b9076d0236380842d07de002c05680510e0601cc11e8445010a01fc14b82310a0609ec046829506d2094413986548a4b1c1418c81cd03461bfc29286450de60434184455b898a122c1f085f10a66144a292c7050632131c26286ff0a4a0f9c28086450e12149c17a8312885b1c042b88085093e002c05680510e0601cc11e844500fe1c0427e848b085a154638386290b2e151a216c6e90462066c3818691085a17bc1cb82cb0caa0da404682ed0de61214097454f82d20e7a216c6e9052e07340768503055a1bcc176827b03460a542f5825104c210b224fc7010ae21ba43828117001602b4028870300e608f4222807f06321c0428184fd091614b4184853100ca1c1c0b5854505ba110424e411d84f6127a042c0850e0215e400585310e0e0f441e686f9090a1c12042c11d0906002c08e850b0dea11140288703047a01cc382808509021be2042c7010af214c438380ad09fa122c355811902a2062c0cd838f010a016c2a1864f0a89150629386fe8a631c0427e848b0c52165c2a3408d84f60232296c2c505920e5a14cc53507be17ac28941a38fde1bea08ec6e90a5a1c042bc8445001602b4028870300e61a8c28786fb023a1bcc08480cb05320b1416687050d2219541b485310d56059c09781a3025514c622486f885331bec37487010016140c22280510e0608f405684fd091603840768299039e0c7c2d381bf00b606d42a185450c5209442e58707052a104c13e8708823b11e400587010af2143c37d86e90a5a140c22280ad0a6e14e43828117058a17dc29886ab023a09442e9859700ca0a8c329453188be1be2287c4c509161ac41ef85330a1d14b6361800a8a5704640a8818a8a171c040058503088a0144381823d015a01cc27e848b081601fc0cd82970a161be4295870502320f640c6812f02d21bcc384852504f60a542b882510f95149626384c50dfe0f9c30885b90a4914ae28586f9001602b4028870300e608f4222840b00fe0a5c0cd87010a0613f4245852b0f9609442cb870707a204bc14a86f304f60bb2295c5710e0114a617686f28a17120402684490a150e061c087088a171ba400580ad00a21c0c039823d088a102c03f80ed01c2032c22f86f285db0bb437f440b8e0218bc27e848b0af2102c2a14449890a1c1424086e908920b2422cc4590df5140e10783750aea1bea24fc2810825111609b81390df2120437444198dfe0d3429685268827131c26286ff076e184c30586110e0a1bcc32283cd021a0c32131c05b08160202005c00b026e04e437c84810dd102360da822880170034380857108260ffc04686e9093e002c16285d70d221c12046c04d08321be40558701088a165c383859b0ae201443818413047e01cc27e848b0906117438286f300ca0f3c0b3818d0546066c13185428017013420c86f90156104c38084450b2a1bf410485970e0e16340288703047e01cc00585370a721ba424f82c505720af438287a70f4211fc23c87ad0dda1bcc3d2802b02a6059c065879f032a06640cd819d00961c3c04280e5006a00c437f805b002a02cc2dd808d0e81127e02684190df2104c38084450b2a1bf410485970e0e0144381823f00e6127c0b386f308f21c1403283cf06120ca43ff449f809a1be405587010b2e1c1c2b884fd0916127c37a862f0a86016c042819b099706540b0818c893f1ba402686f901561c042cb870709fa))))
private def prog2 : ReplayFast.Prog := (.seq ((.seq (ReplayFast.packedGroup 6 0x1c24068c2f305e209ea032c3290732062c1c1869504c200342ea401f8e0a1c042ca86fd041a165c38380650b1a16642cd800b0dee13f4245801f0df2115c34a85a9095a13ec006804d0892191c240847d08be047c37486ed07320cb4190833302be00ac07980f107060e140f282d1016602dc31882d3049e1bd42a184931006026c25284a70c7a18d431c841d08961c2438185d7047a09f410b409b8de61ba429c86e701a211c200fc7050e02165437e820d0b2e1c1c03280a300161bdc26384c50232007c29680510dd212bc2fa81250e12026c186881105e20bd414886f30dfe171c1ac409b8e0214b437483ef00161bdc02884af0bea01e411f81250e120adc15d80ab0b2e1c1c2ca86fd00ca166c372800309fa122c1cc83b306320c6c0fc862f0a86177c32b805b04c6172431e807d00d60a4404d815502fa0ac41d2409b8e0e1b94001809b05620e120fcc7010dea193c132407989fa131438186390ab2172432a401f814602ac38281190e02165437e820d00ca002c37b84fd098a122c184831903f218bc2a1805b003e0fbc374814100fa020c03c870303ef18e42108554803f1c0405184fd091607e4317854300b61c142ca86fd041a0464032830906560c641cc80ab0b2e1c1c2cd86e5000607dc131807d0282051409e86e90ab606f40df81a9034e007c0098351042a054c23d86ec842b0e0c1c282d3069d07e638287010b2a1bf410685970e0e028c37a835b04c907de05180ab0e0a0464380859700ca166c00586f709fa131411f824d0e0618e42ac85c903ee07e425984a9054609920fcc7050b2a1bf410685970b26196431786f483ef1c1438085950dfa08342cb800b0dee12b437885930de907863fe86e8823f1c14026847d06120b7c37640a986ae106c38140a38e0a047c05180a9093d070e00586f70e020f4c1e683c30e0e1c24314813f8c6a1962054c6f90d32102c37a87010a621c1c1e682ef088a10c40268595090211f437e86e90dda02cc015813f01e203e428840a38c8e14c408f86f90892002c37b84f103c208ec383811f0df2102c37a84b10e0a092c38084fd0916111405185470c6201340e140a3823e1be420586f500161bdc25887070d2a1114380870509420784278824b0b3616542e580a3009a0c22051c6fd04761c1c00586f70e021b94001853907320cb419a8333066e0e0c1c2863106820cf41a386590c7a18d431c870904fa0a441be837906f60a5410b80a30152201c158801d003e0ad20f0c11f0df207dc22481e083ef047c37c84530d2a00342ea41e1809a1c042ca86fd023e1be420586f50e0e111438284a104960c24190848108fa1ba4376802b0f99047e20586f50e0a092c38084fd091604642f482b30a8e18a4318870702a212f408f86fb08020e5c14985f30dfa0c241308474823f1c142f482b30e0213f424585470c521c1c20586f502a218c408c800b0dee13c4258824b023e08ec0e1c7050e0e12f426384c504260c2418682c700a20494384881105e20bd414886f30dfe173c1ac41258cfe18d432a411f8e0a17a4159870109fa122c2a386290e0e12f420586f502a2151420486310232002c37b84f10962092c26384c508aa0be40fb8695023e0aec15b8125061a204417882f505221bcc37f85cd06b1049638381510dca000c194839907ee0e24090c0a1014e0ac208fc7050496002c37b84f1023217a4159870109fa122c2a386290c62102c37a870702a21154258854508120be40fb86950c9a19fc25e840d05020ca41cc832f064a0cac1c18389042a0df41bb83f7007e028408f80a7012609dc13a411f88aa1bd40a887050a7614e426384c504e2024c09081c30dfe14042ee85ad0b7610f408f812502761ba41f6845d0a4e0bd430b411f8dee1b94247811e8387092c262848b05e206d414381ef03f214040f081c30b4f0f7c28943f7831e062c0b7813b0de6117437441f78e0a1c1c25e86e5000617542e983f70a66140424e86ff05e206d41868399065e0cac1c1838903de09c40fb803705760adc15844f189fa131438186390837106c2aa42f98e0a1c1c25e87090cfe18d4161880f0bb6175437f85c10b7e16bc1fb8533036a10f424e84f10b4e0c241cc832f06560e0c1c486630cee0be40fbc1f703c2070a2f4c3cf0a621c1a2efc2c700a2194a2e8c7030c721592216c33505290ace382811908161bd412587010a621c1c0a882b30d2a19fc384842d065202ac09e818a85671c043828065093e14c408c840b0dea002c37b84b10496174431a86390e121c0c055813d0bbe1ba42ad82b3089211742f486f28bbf04f4055870702a21c043828065093e0464125822b0a5a0ca415986a703150ace11f813d01561c1c0a887010b2a1bf438280650b36046427e848b06b60c242a1832907320c6c195805b101a06fc04d817303720aca2e9c28b050e175c28086fe813700a404d45d18e0a164c2d3c2c700a219522c9c70702a21c14032859b02320d6c184865907320d041c1458b801e1ef21ebc3cb07ae15bc3834575890a1be2294c1a30a510476059811c8adf11543e2456589fa13142b1c5590e0504be37d8535025d0bfe30782ff0de5158637e85ff07011546376853f0df914ae2f686e88a4b032c37782ac811b08ec04644a180ca128228fc7070fe211fc376451982ce11e4379450b8c62) (ReplayFast.packedGroup 6 0x13d402d80770a86194414084a28493121400f412f802e007c3808573025e0f5c24286f8825f1c042b9801f00161bdc258840b0dea09243848125025e17b4374813b04c1092614e8707002e007c1dd8574825f102c37a800b0dee1c042b984f10962007c0978125009e17ac2f685ef04061ba412481a3039e047423f86ec84c3121437c4249825e1c0400586f70ae608fc278423b8dfa17e41c0420b807206660cc804a802f0a7400b41a1813613d4251404f898e131437f85b906e5005e00f86910e0e1c040d08571003e0abc37c801700161bdc38084fd09161f2c2a2821502d61bd402d8441087e04f4105804f0492190404287030c72170c2b241a1802e0abc37c80ab0e0e007c00586f70e0213f4245812f0af2102c27883250a8e15142c5837504760214318840d0342120c37441a18df21bd40a8813b0316068414d8123052a02cc13082a2855f121400f42a38ac21bb2105c01f0e02003c2b885d4840b09843f8404f898e1314245804f041e081410586fb0dfe1bf41c0851d07d2119c30c8526853b1c042b885308217042c3f240678dca000c15a82b1055e019c00942978de600e417e810b02de0402097c6fb003e1c042bb812e8503098c04d4265898a122c28686fa84c711ac23680e10dd109461748428849b131424585a6834f131c26286ff0c16149a00bc7010b361c042a4800b0dee005c25686f9095e1ba408a84b1015612a437a84b3003e1c04132854b0c621c1c0a8818b071e165428f86fc820b007c380857b047e085200bc7010a92005a04cc10b02de063a046c04d090a11e4168818c802f007c00b84850df1005e00f8017042a023416584830dd1023600f87010b2a1bf42cb87070d22166c05580170bde194c31786310dea04f40a8851f071e1214026818a802f007c00b84850df101e61d18105074d005e00f8691002d01861bd8386802f098c03c824d028a007c10a800b0dee172c36e85d10e02165437e801f0156085412481a70b2e0944281808d05360a5c14e807f00fa06f418d807100b6005c159818b01320182126c07900161bdc2e585d10e02165437e8597003e0a0410a826300f2092412885030156023414b829d049a0c6c15986f48503007c10a8079049202ac0d3424d8156007c38084fd091618bc2a18653081e17b403e81a982821ba20d3c7010a06007c10a800b0dee172c2e887010b2e1c1c2ca86fd0d9e172c00f86e50006131c2628085011a0ec414e8335037e06f40d181bb0372069c0d486ff05da104c00983b70de61c2415786d7066d01e613180ab003e085400586f70e0213f4262848b0b3216542c685970dfa1c1c1048079049a051415186f50c5e150c207807d03360eac07681cd06e20be411186ed05021c0c31c85590cbe16d42f6843d0dd2133c246811501be119420a428184461bb438086f50c5e007c007800b0dee0c6c0c5818d02ae0b4c13a8465082a123421e844d0bae0a042dd85bf0dfe1c241a9836f06860dfc1d342d3803e002c37b85ed0ab60b4c32f431b8216045437986e905da156c0d142f9890a007a151c26300f2051400f8215049a1c042cb87070b2a1bf42cd80ab00161bdc27e84c502a20d0415182f90e060b0c31c87090aaa108403f819b071a0dc40c8838707360dba17cc01f042a0824159810b022a1bcc37482ed0ab60c6a151c485003d01e600f82150e02165437e820904c602ac00586f709fa122c03c86f50c5e150c3298659081e17b431c86e90e06050408a823f00fa066c0e682f9090a063203cc01f042a1c042ca86fd0412165c383859b04c601e411f82a30566042c08a86f30dd20bb42f6855b0a160c6e0d183910a3d0ace00f8215047e1c1c0a8813d01561c0427e848b0316066c1c7807d00b6150c318851e8547121400f40798e02165c383813d003e165437e859b0156002c37b870300f218e42f686590dd2045415982a305d211fc376426388161bd400586f709e2007c10a8701015608fc09e83330a06094404282950536098c356831b08fe1bb2131c0ab06661c04128800b0dee13c400f8215047e140c0428295053a0a6c20586f5027a0c9435582628667007c380840b0dea15bc3838151027a02ac19283330dd20acc0c5819d023a11fc376433782de0ad41d043338906007a192c01f022a120c374431b8222053c0c542f9803e002c37b86530cb217ac169c63503461c2417682d182de1bca15ac6e50006178a159c485003d0a4e0ce81908503174c2e0870883cb05440f242778cfa18d432d427581be1ba20f2c1e50de909c628d86fc815313f426283530151098e00f800b0dee1c040c5818d02a21c1c31486870fbe196431a870902de14a211ec4230e05085e37f85b9076d085637d85eb072d007e3808571003d084e25686350d02196a0fcc75d0ee61d8c3bd83be83cb054c0ab86ed08c212520e1c46109c2125200fc705003e002c37b87010bd21be434c84ad038614c422b870707920ee4384863509de1bc4006848108fa117c27d85d50dda026c223815f094a121c27340a3821a2042032c4ff0a4d007e382801f09fa122c3808545014605ac220849d041a11443e586f50a8e002c37b85310c621c1c25080650df21a54222800d0892191c08f85d50492084a032c7070e0a083426384c5023202ac0a8813d00ca0c24186852d00a21ba425785f5024a))) ((.seq (ReplayFast.packedGroup 6 0x7ba172c5790c52194a019c0330e0503fe37d8585072d00963828025003e14ec29b84c7091603dc16286e901fe1bf40c4852f07ea11ec13fc11f0c12146a0f7c11f0e0d04b60c5812d031d070e0a88153079903fe3828025003e03dc16286e900b6084408c800b034a092422e847b0de61bb401c802b025e06d40058235038a02ac00b4033863a1bda016c2fb05ee1502012c705042608441fa800d01fe0464005853b0a6e131c245812f03be09240da80250dfa062408f851b0e0e18241e7847b08ee00cc19581c9035a06ac37480ab028200b2012c12f042609240da81df0cfe1c141088119001614dc29c81a5004a07240e6832b03de15c42c0857d015604f418e86f50dee18ac31a84a903860bdc379845d08b617dc376865b05c60f5418441c38e0a046429b853906160c3c1ea83cf038617dc32d41ef849200341ff8705023207b419581ef05ee1bcc22d86ed05c600ac18483d90baa09e62ce85a303c507be19581ff049200341ff870502320c2c18783d905c6175c37685c10b72116c0f780390de509261f6800d0dfe16e41a640258e0a1c1c1e7802483871bd4383800b05c6092437685a10822070a124c70705ca0b8c33684e10dd904f609e87fa842f04dc37b40338e0a0c2418882070dfe184c10b402980ee00a437b402d863e0ca4372800304ea062c0a881550dea119406180c7005a00cc025418983961c1c06483b0830b002c11b807f00fa01cc02c86f709521bd20b5c6fb0afa05aa0b1c7c90df504be38185670585026e2c885a108790096382820d01fe0464383822f03960c2418f83190652002c01286fb01ee15f42f882c3093e1ba40558141046e06340c580e100fe054403980770dea1bdc25480298c6a13d4251846d013500961958335065219fc00586e5000606940ef87c9039214cc2be82c3036a06ec37f82170b7218441a686f307d600ec2eb80af052a012c13f8279004a00a404b814d02c6063a08fc4c709160f7207fc7050426084422f86f308fa1bb422483f5001a047c08c83e305c600ac124818503120f6409781d10656005c07980ff061d0f8e263848b0dfa167428e42498426077c382821108fa1bb4224811f0232002c17181a504920c24367880a87bb1bf428d85230a390f5e37e84c709160ff41f843d38dfa180c1c043cd8dda118437a411d827604721e4c6330ce50efe01581e2842f131c262821682c3068c381412f83be115c33d800b02c215f4299812e82c3077c22b867b02c2002a1d8c6fd0b3a0e02124c1df08ae1c14108867b00160924184857d0a660cac097c2c3025e175c2ce85b90dfa1bfc1d4c1a5036a072218ec0ab00e604dc03f424983be115c38282110cf6002c184832b02c31f2437e859d02c2092437f411f89f21c1438383cf0232002c29d8537098e122c00683f508fa112408286ed0c12054c18b811f067e0e0c1cc8309041a09c208fc707062e047c109431787ea003400584c70916099c137854c84271bec22c85150c8d047e383847d0dda054c24086e908be1bcc382800d020a13dc22483cf001614dc29c8211023e0e6418f838306960b9c37b86350426196428385f685cf04d415641df8016160c11a82c2819317f4173409383be024a016c0c90059004e1ee801281bb037400940c7818e004a04ec31d0139012e18b804a810f021c02540e98752012a00cc0e900310a06140872c855f0abc396428185021c8a14dc29b0e450a7614e8722824f049c3dd42b385661eba151c2a30f5d0ace15987a6856b0ad43d342a385461e82159c2b30f410ad615a87a086670ccc3a64325864a1d3218dc31b0e990be617c874085a30b443a043a78e8a1d0217cc2f90e6d0b86170873685a70b4c39b435186a21dca1a3c3470ee50dd61ba879885471ecc151438d8f361e5a1bac79d0f290dce3c9878e86e31e443c6436f8f161e1a1adc7890f090d663c1877e86af1e043be43518ef61dba1a7c7750edd0d1e3bb876c86871dc43b543418ece1d8219ec7650ebd0cde3b1875c86671d643a943258eae1d4218dc7550e9d0be63a5873e85c31d1c39f42d38e861cf2168c7490e750b1e3a1873a855f1ccc397429b85360aba14ec29b05390ace29e82b2856b1ec4159c7ad0f490a8e3d487a485031cd4398828085371ca4392428185360a8c14042af8e3a0a02151c7210e350a7638f871a85371cac39342818e321c5a130c6790fc1092622b8432845f1c1438381cb001614ec29b826704de1bf424e838107c618220e5c2dd020a14bc37e416b898a122c1174161825e160c2be856703461c0a097c00b058617542998273046a1bea082c4c709160b8416e82df0aa103de37d857d072d016e2be855a803f0b1c2f986fa802f072c025400b802e007c005829d0e0e0f2c24286f88017007c00584850df1002e0058709002e0eec14e87068017007c00584850df1002e00586f70c6a005c00f86930e020a742b8870707a203dc02d84b3028214ac32a40f7803e003c09785d508a205aa02dc017053a1c1c0b087010ae2007c10a804f040602ac00586f70c6a1a4c2ca86fd0492016c32a84af09521ba437a811508f211fc37986ed007200ac17480b3009603dc078405b803e1c042b88215009e080c09782c3020a0a7438380ab00161bdc31a84fd091617ac2f685ef0dd2068c08a81d7039a073c265807d00fe) (ReplayFast.packedGroup 6 0x90622f86f284571bf4263848b0bfe14fa107c4fd098a0d8c1b3856282071bfc28083e70699038e27f86fc8147103c089850501c501961f18704803f002c00f82410b02127c287820f001a0fd4242848108fa112438286e90dda011c1f0822a803f160400f86fd00861c1c2428705039611f413f401f803e1214382401f80ca1c1c00f84ab08a61214051844902061a5427d410383960ee40058581093e069410482430d4e046440580fe814713ac37987070396002c1338581093e0694104824301460cb419584490f921abc1df847d0dd901962c0849f0016090c00f84ab08a6019435384850e0a0f14382800b034a082422f84490de6202c1f140658d1e13ec00684ed09d2026c2ea401f8b02002c24287050496019424f8695003e0ee438384db0dda057c02186fd034a096c11584810dd1010e297828c803f01942c0824709e2121438284ab003e062423e827e803f160424f87050496002c11b81a5003e1bb426984db09ba1bd4383822f00b2072c1a4838302060e4c1cc86b501fe010c166401f8016160424f81a50d2a1c14125823702260b8c00f84cd09be096c222830d0dfe1044148425b80560b8c1968279001a111a00fc70505c6044c0058581093e069434a824b0e0e08bc0ad80ff07320cb41958383077e0d2c3578653003e1f2207fc705098e1314222830d014609ea032c581090a1c14125800b09e208dc056827d078603fc383825b052a0cd403282dd0146117c3794065890a1c141e180ad0b02092c00584f1046e09f407f870704b60a5419a86fd00ca11f437640658e0a131c262811305be1114051830d0dfe1bcc17a83e700c903fe0058581048e13c411b84850e0a092c056827d0786136c37684ab0d16135c37a805901fe007c14f86fd0762181413f429f82260b8c12c842d061103fe00580ff0ca60b9433486670c5a0e040d2825904360a7c14a425f8406068a11dc00b04be08ea123c00b048e1604006804d07ea117c242847d0892191c37987050dda1acc179824b077a011c18583e184fe0cac3e442eb8f92062418a42c5858a1bf211dc25904b608ea162c5f9076108ee11d8706811f17bc00f8704808f0b8c16f82ea808b011c0058485025e1c1423e8213049208dc37681b5008a057c195827f034a0722022c485008e011400683ed07ea117c379802d011e0c3c38382e3023d09fe37e853b0a6e131c245800d07ea09fa0afc2e30311056e0ad84d902bd0b0615f82c10df50ace00f82c501ed09962f782cb0df614d413242a38a7614dc29c80090f4604a415182b285d7047c38342c9858a0b2407f42c1898a122c160849b07c21ba2122c0c905d61c1a11cc239048a161c2b6870a859b1bf41df81e30dda0b74166441d86ea0dc41ad8357069e1da419b83250c0e0abc00843d9822a02bc00b410f836a00e410180170391012e087802b009503be33680ef08390056232801507b1113e184839907090f7e0a88133032106be1cf83ad032d04c609883de803306bc00c423f85e605bc3ee40eb847e06d403980eb0639027610187f880bf1684228800f0d1a175201bc0370139006602f8018859b136c38342a78bd60b32066c229019a0a02118c6ff0406113a114c10f0e1903ae118822881cb02cc01580eb01c905660878158853b18e432a429b835a06ac0dc85e480230a74008829a85470a8c153812688eb11542b485d687ef0fdc3794471816603ea1cac2f10dfe0bcc17a86f307ce131426385268363169437b410384360e541c141018d2217ac32940ef8cda122433840db8a2606c428440318202040c01880ee8003000406d446f878a1fa2236c167026e132a233c00f0f81082e25b87d8833300e41018198840f081c1054437836e0712166c2cd0fee179a1e4c5b30791023e0238045011d0bbe022803f02f2032c080810701c9023e18582ef061d00160028437011310ec047808b011211b2047c77906860cf419982f905c2023c233446d85a2119e1a883250ed20cda0ddc1bb037d038e1dc87c2818b038406280e2889b0d3c3b48337064a0b1c168831b011e0f72225c52f0b3a145a223c5810f79111610382f1061911060068626885304440a987ea882b16742cb8211034a10a20bbc177082910f61d0822d0749105620a837d087910fe0668031020110f611683a088670d4c1b2865488630d4c1b28658885300ac17181e304f209ac38a442587c60c7c04a415d8c76156205ec0d5017a179209cc039082502962808424812b04e41564053812a0294013826d00a605743ea43ef85aa0fbc1c544258b62175a1bbc33b06ee0e2a211c2e300561f5c0f14421892e124424a441d89c610f220dc48d09a212621dfc2e3077d095e052805300f9018612b8060813f01ac04f807e882b0df40bb83a4882705e429244118b761f9a146c4570d1e16742ea41fb8b6e0a320fac057012d07ce0fa81fb03e5103e0898424881b0dec1be8096881700e40254409822e1f3205fc0bf012d0a362de828d0e25100623280b90dd90ff605b80b50bc90fde06587f282b305643e640cf819a033c2f2415f82be137437543f184ae0dec1c243ef86ee1792069c0d301c10b5616a837907150f8e08687ec87bf05e423743dd868e0d043ad43d9818e030a1eac3f90a250f361ef82fb898a122c299857f0a2500b626384c5005907be005825b04b2))))
private def prog3 : ReplayFast.Prog := (.seq ((.seq (ReplayFast.packedGroup 6 0xf6400b81ed088e098405080a70b0216842ce826b04f2175c0f382d90b7e0764151879f083901e6382800d07da017c0d382130406120c37481df0cfa03c423c86f3007211fc37683f5009a0ffc009801f0df2002c3838153010a0f441e580790b020b0c31184670bae068c07185c103fe073c0e881a500560ba404e810f01e6061c07e80e0810b1c1400683ed00be069c109820303be03c40098085034604ba042c7070e0a017c24186e90cfa11e4379847f0dda004c00f86f900160e440e7827b01520b9c19f834b0b021bd437b84b9027d017e38284790de6120c37483ed009a00341ff8013003e1be43848019042602d43438581010a0f1c02f870309e2029437b86ff026a04e202fc3ff0e12007c37c87050026084c24186e9001a0fd405a811f01e216043438085078e175c086800b00be11fc37681a5041211e437983ed0032013411a81bd03fe073c11880a905ce02dc20886f50dee09d4268848d097218ac05c8498810b1c2400f86f90e0a004c24186e9001a160423c86f307da0064026808509e21bdc17381350826067401f810a810b1c2400f86f90e0a004c1098483001a0fd405a811f01e21604343800b034a082423c86f307da00640b7847f0dda0ffc11a81bd075e073c05486f5097218ac218839f010a174a05ac01f0df21c2438383bb0e0a11fc376815308f21bcc0b784830dd2004c2c080b509e21bdc1738135052502d6382801f0df2004c3848707077603c424186e908fe1bb40a9800d08f21bcc1f6801902de0fd4026800b0dca000c11a813b01c60ba43e481d707220ebc0e981d1031e0fc40bb843f04a2028405380b5012d04ee00582350e0a1c2400f86f908fe1bb40a9858101e204ec1dd800d08f21bcc1f6801902de004c30d862302b2080c0d1828703ae0ebc1cf8191098610ca0acc3ed001a050e26384c50a8104ee34887048247045409a80d281171b94373834f0ed20cdc19282c705c20b4418d808b08720f72083c2a50552049c15a40fb8df615fc24f40f98dfe004415786e50dce010401f80a1014e181c19283370ed20d3c1ab835b06e203e40f3820103e103e60ed81d905461e7c1ba40f58dca1b9c00882af0e720e9c18d875b06820df41bd837905461e7c1ba841d06e210141ad8357068d02de00f81410df1024e27e84c5045a07ec0ae870280c31c1c10186f900161b9400184c704561bb41118153016a02dc01f80a700c2024c04b81b701ae07cc15881dd07ca0e22078c4c50916161414c40e58f92002a059c4d10cc219ba02cc5f90489006626384c505fe0bf42a040138e0a007c37c800b0dca000c047800d07f601341f683f5090611fc23c84590dd21bb437982cb00b2077c33e8079023e08240d2802b034e00e40788143086a12c425c824d0dee1bd4065814f0166039411480fb015e03e408381cf0032094414b843700260f6a078c00b034a082433e81df003e1be42b58703036a160417d81250caa071437b863703aa04d403987d280f3120c37484790de611fc37683f5009a003400f86f90e0e054c03c8143096212e437b86f50196059c0598229033a03e40ca825100821bf4071860102b101e633e845903be11e437984830dd200341ff801f0df215ac381804f0b0206d409286550dee18dc09a80730196059c11980850fa1016638284830dd2023c22c82cb08f21bcc23f86ed07ea0134006801f0df2002c384816f0d2201e408f81a5005601640a184b109721bdc37a80cb029e02cc114819d01f2065407882ef0bfa0bfc22040598d22160400f86f902de1ba4376800b0ca60b94316862b0dea04ec0a780f5078e111c2d180ab048601640ca8221043503d637486ed0dea02cc00f86f9029e04ec00580f500b2048a03cc4830dd2007c026847908fe1bb42c087090de61be43838153077601e40a184b109721bdc23886f480f31be43848707077611fc376815309061ba404784590596003402684790d221bcc0b782bd05720ffc00586e5000609c432a82050bae043413d838f076a02640c980a1014e04d415886f70c7a01e213dc47f0dda1c1c0a9831707ea00343f8827a840b1be423f86ed0e0e054c18b83f5009a0034057818f071e081413dc38300aa038a122c00b0dfa069410482450bf610ac0f1427186d60d2c329425b811e0db4099820b0de9091e187804b04fd09060d2880a81a3131c26280d080871c241e1853b0a72010c3ee411d8e1214ec29c80af052a047402141798a66002c280852f0dfe1bf417881a510160c4a021c28f0506010c0818616823b0e542e78290821b174c0fd40a9823a1ba2032c0a900c9042637286e7069e1da419b8325089a101417040e3898e122c13840cf8dca000c067406586aa1bda023c4810dd1010e26384c505060a141b4401f8902112423e845f0de61ba4376801f0e1201140848581098e131400683ed07ea1214382824b005a011c13f830f009600e420c401f890a160401d8449003d00ee0058243093d007e2c0849f04821c1408685810496007c195830102be11f4376401f84821c1408685810496002c00f869907860ee4383804308fa1bf437687c905c614cc1808447065a105200fc45f04821c14179810d0b02092c00f86f702f2002c29d8539098e1314032831f0646091c04a80cb0d420fdc34f842f0c2e1bfc3e4803b01c6149a123c4810dd1) (ReplayFast.packedGroup 6 0x943848581000213c437b801305921ba4017868904b605a41e28119075a02ac0c6402f80260b2407d82b7003e1be400380250e12160400084f10dee05a406883c504960464383822f03960184186839901520e12000c013003e1be400380250e1203441e2858104960464005803d06160ecc190832b010a02e400086f70d1212c404e8273016e168c223825903de06241e9802f0dda030c218862b0dea053c20440c3800e007c37c802500261c240688085000202dc2d1800b0b02092c1e28119007a0c2c19580fb04e61a2422382530fba05940b986b1018502de00985810496001c00f86f9004a1c241e280d1023200f4185832b01f609cc1d9808501721bdc25880010d120cd41968331001602dc223859d0b2e1bf40d281c9077e1bb4063823f08b61bca063c431044a18b410e409d803e1be40098007004a1c241e280d10b02092c08c803d06160214000832b01f61ba402d80c7013a168c06483f509390326003801f0df20094009870901a21ba402d80fb0b02092c01e83c502320c2c19580e4818f002c0c481a50379030e003801f0df20094009870901a2021400085a30b02092c1e28119007a0c2c19580fb03761a2400586e5000609cc0de8447035a097404b409d803e1be400985810496001c0128709078a034408c803d06160cd404280b700021a2407d8179013a167422340b7815e0a5204ec00b04821bf2042c7090a7614e426384c505160a1c37f81030c2e0eda000c00700261604125801f0df2009438483c501a2046401e830b0e0e0ca4000823f013a021405b80ab031502de379801f0df2054c22d86ec813b007c37c8007004a1c2400983c50b02092c08c803d000208fc379845d0dd1000600f86f90026001c0128709078a03442c0824b023200f418583b301721bdc2588009045e0e64005870703960ddc093831f01f6004415786e50a6e14e4373835306ca0d7c04e8001016e05d41cd816f02ca05cc227838b0de605440ab815502fa0d141a586f504c61ff415a84a5094610043cf848d082e10841c6840706e6181c1b7832506b207e205bc09d003e1be400380250e12004c1e280d10b02092c08c803d06160ca405b80ab031902de00f81410df102a638383990652007c37c8013078a046400586e500060e0c0c783450241000607d86f70962001c11780130b02092c00f86f9004a1c241e280d1023200f4185839900161c1c0e5837706560c7c1d986e50006016c0dd8079037a0a8416a8379035a0d241a5844f087a031c06e865702a6070c0be816f08e6030c00080e6813b007c37c8007004a1c24374809d02de1174379409d802616041258007003e1be40128709078a034408c803d06160cac07d86e900b60ecc117839900161c1c0e5837707420de403c4085803e050437c407980161b9400181bb037a0a6c0df403d803e1be400380250e12160422a80850d1201e401e827d0ba501e604280130b020b24374801f0df2001c012870901a20f14125811907660c340648078807b004c16486e90982023c2c0801f0df2001c0128709010a1a2421980d1078a00f2042c013059203ec15b82bb003e1be400380250e1203441e285810496046437280030e0e08bc0e5830d06520e640308385010a0a241ce82b1014e063a042c01f0df2001c0128709011e004c2c0805105921ba4260800b0e0e0f140e5822f01a20464125830d073201841c1834b0cae0d941d9803d873e05bc01e86f280c31ba40a9847b0dd900f600982c908ba1ba2003c0130b02092c07d8455003e1be4005800f01e21a4404284470bae02a40038307060a0f3c1e287070e120b142ce85a30586119c02785c1034a06d40e381ed03fe078c01e809c800f003c3488085088e11542c085d70152001c0788013049603ec00f86f90232002c05b8703025e13c405285b70b6a1c2437b80d102d2018426184b90dea02d40798706816b004c2c0824b003e1be408c81cb07be0ca418a4061816e04bc384858109e21bdc22a800f0d2202142eb87030b6e007c37c81690026034405a839f06ce01942da80a5088e02a400380f1049603ec08c800b0caa17b4374813500c203ce16285a10b3a168c0d287c901f2075c2374061803e1be42c080b709e21bdc097870908aa003c34880850bae1c0c2db81690026034405a839f00ca0d9c32a85ed0dd204d407d86590742029437f80a901e2092c08c800b0e0e072c1be834b062a0ca41cc832f063e0cac0c680e10ffa1f240508060816b004c05b812f0e12034405a40b78b02115405b87090026092c0078691010a175c05480f1009e068c0ff84670b8203cc17b84790de503ce07d823108f21bca05bc0fb0d22021422a8581015203c4009824b01a2174c05b8467009e068c0ff823108f21bca05bc013003e1be40688691010a11542c085d3016a02e437b84b10c4a02da05cc3630a9d02de00980d1016a1a4404284550b02174c00f86f908660e7c0b784790de502d62c080a901e2004c12580fb003e1be408c800b075e0ecc17540a980260b2424186e8810b1b040094079803e1be401287090026046400683f508f60e5407186ed05c60c3202fc70309fa13142b284270aa5004e00f86f900161b94373870500260ffc006804d07da0fd4241847f08f21ba437686f300be069c01c821301e219f40ef820300f2047c0d2802b0f92))) ((.seq (ReplayFast.packedGroup 6 0x5cc02b8030811b1c1c00d81cb001e046400080ab007a141400586fb0422012418a837706320cac02881bd04561bb40a98383070a08641bc808100fa01e409b80930ded01ee368806b8bd603da032c01b0566120c374405f81561c1c00d8169026e20340cd838f000e0e1202ac4850df10126007803d003614141c88399062a028c08b86ed0dd208ac02d805080870c4c024831080830afc16085330df500ee348800f0bd6010a00dc0650e0a003c262848b00aa006c2be85eb07f6144a00dc0410dd20504382803b058a00f4055801b00a2075c085805e80ab1214382403b8e0a1a44007803d00020104055800b098e122c383809b013a01ac01d823b04ce09bc10f826d0dfa08ac1c0851d0dda01541f98153044617540cd838f0ace01f403f83890e06015c050406b813a026c3838705007a010405580750dee05a4035818d07be045437a84b70dd101d600080ab001612a425786f50dd204f40a88115088500ee04e8705008202ac01d86f7011a01ae0208169013a1c1c382803d000202ac00584fd098a066c1d6807d04ae01fc18e805700de01a403a8703025e0084009856706ce155c0fd83a28077027404d87070e0a003c01e8001008202ac00d800b0dca000c01d85ed0bd61ba437d8115014e062c0cd819d03ae0e3c03e825700fe09d40288057012601c4035822b00f6004c37683e5070e0cec10c83fd03720702053c041013a026c3838705001e00f4055801b02a61bb4115805103ae042c02f403b809a1c1400784c5091600ec2be83fb0a250286038806b002500ee07b809d01361c1c382800f007a000402080ab0036002c050818b0336075c1c7807d04ae01fc028803b00aa0fd407140a18e0e1c14020815308fe1bb204ec7050082050424186e881371214382409389fa1314381856703ed01ee37d800100161c1402080ab007a01f402b807f04ae1c1c00d809f00e2004c1c2838f0722065c0b7807b0de5019e1a5838a8077002c02b87070e0a1a4401e801b07060e1419f83450432019c01d81c103721c0a03dc25f05d90196241870480bf11e437940218e0613f4262802080b3100424a405182c6002a020c705090a1be201ec00b0472090c10a4031803a004a00dc0010e0a002c047800f00621a34162803d0476168c0d9826904aa0ffc02683ed090a120c23f847908b217542ec86f90dd21bb43798243041215740558141005605bc00c810b03321c0c0cd81d7009e0104021807f038a089c00d4043898a122c2be83d50ba9010601f828b07d6176200dc111000202ac00586e5000606bc1cf814b075603a403e807f013e006a01ec70500620b14346800f011e0004005803d009a0fb4242848308fe11e422c86f90dd21bb4379824301560504015816f003202340cd81eb075a066409e80590dfe013c1a686f50b5a16ec017862b0166026c077401b803607d201fc28b050e0d3201ec70500620b14007808f001601341f68485090611fc23c84590df21ba437686f3048602ac15c82bd028200ac0b78019021606640cd83ad009e00de003802e80631c1c18b80010016023c07b82430e0e1c1400786e5000600dc055803d05720af408a814107da11fc23c808d0dda1bcc0cd819f071e054c0b78019000e01f413d838500ae0cec16b80cf006100f638284830dd100ee2b3829c806f1c1424286f8805f10f41d283a10e06159c04940078002001c00540218aa615742aa401f86d60d2c138855f0cb5004e37280030819001e12b807d00fe015c03340018002162401d4001803e1be400981190b02092c00380250e120f1406880010e0613c437b8169005e0c2c19480210d1200dc3748135031a02bc01e81fb001a11d201ec45500421a2400087030b02007c37c8007004a1c2427886f702d2004c1e2811904960344017830b065200dc3748135031a02bc05286ff063e03ec07080d5014e028401f87fd0322048c19783b30dca000c3ee83a103e20d7408d82cf049e02fc155403780421a24017801f0df2001c01287090b02000427886f702d21c0c00980d1078a092c08c80370fba010c0fd800d08e900de010805b006e1bd431584c10d12160400084f10dee007c37c8007004a1c2403283670cb100de01080130b02092c003801f0df2009438483c501a20464017830b06560ca400084f10dee05a407d800b091604cc0c8814f0dda1f2422586fc8043004c2c0824b000e007c37c80250e120f140688119005e0c2c195832707660e64194800109e21bdc0b4870301f6002c372800309fa1314383822f039605e401b81fb0126017c2ab8043074a01ec23a8649007a0f3409a81bd037e064409581ad035600841bf80d507dd00f6000801f0df2001c0128709006e07ec02f8703002616041258707039603ec01783c502f2034427886f702d20464049804308ea192427e84c50aae02d437a84b906160ca4374833900c20364096846108c6010421486ec806f004c38381cb000e08bc2c0824b003e1be40128709078a034408c802f06160ecc00084f10dee05a438184fd098a1f741d0820f06c20d9c05485b50b6216ac2aa81550dfe01ec07a80a1006d00be00f86f9000e00943848581000213c437b81690e06004c06883c50a6e13f4262808f00a20b243748339098200bc344820b0caa0d9c01e839f03f6155c06c847b018100f600f86f9000e) ((.seq (ReplayFast.packedGroup 6 0x4c26280f7040606d400f802f034607242be86df0db61b6406d81250caa0fe437b86370bae1704075402f80061c2400a8025001e1c1c00f81050232013c07b8203025e19f401e8001002607340e7832b063a0c5437b830305ee18d437984f3079219cc2df823d0946098c23581a8803f000c384812f002a009402780f7036a080c007803d0026131400f81a3039215f41fd80da803f006c0018709002a009405581d7003e013424181a90315007e00a802f0e0d006e0018709002a1214012401580261c1c00187090df2011400a87050396117c379800d07da084c240847d049209fc01682110dd21bb401c804b0085005624286f88027000c3848013002a009415984830dd1005622486f88027007c00d801301561c1438380030e12120c23f86e90dda0504111819b071e005413d402f8e0a054c23f86ec803f1214382401d8a32065a00dc0070e09005633e803d0002023c005834b003e09dc01940138e0a121437c40118dd214dc373840108d1001e1fd848304ca1ba2001c02f0dee000c00e81370156006c08c801501a20044194803108dd000e00d80d1000200bc37b801d026e05a408c80ab002a001c00586e5000600f4162820d090a06340cd819d03ae0ca403f813d00fa014418a806f0dea016c0af82db002609d200ec02f0dee1be400e8031802a006c109848108be084437484250de500be00a800700360004005802f01560464068803500220c64196832b001a0fd4109811f0422090c0d287c9027a016c2be86f5006211f436786cd08461bb201ac01b005e04640558007058a1214241847f08f2188437486ed0de605640a0802b040e042a018c0010dd20504003862b00360464055801500160ca418c831f031604f403e80df09ca01742008420805f0054003801b00161be434580d108fa115c376811302be0074008832d06560034109827f0422090c0d2802b00a209e42be85d50bc202b4142829e803b121437c4015811e03dc00d821105661ba40688015023202ac003853b0a7200341fa847b0906117408f86ed004a1bcc30b815f00560564205830c802b112437c4013802a1bb2008c30b008608340c44007803600040058707000e004406881cb003a1be40558147002608e4121823700c600f41cb87030086192c18c8021010600ec20f81b080270004003801d0df2051c00d811901560344383800b00ea1bdc0b4846f03360eb403f807d030a095c034806f00ae04bc009802e803b001c383801b03960344008800b0dca000c25f84b5095a12ec37a86f70dd20d2408b8485045e010c1cc831f05aa0ddc06280d3017602f413a4011800e1c1c00d80010016023c15986e9096e12bc25d80f70dea1bdc37c824302a202ac08c813d033604b2003c707003600040058031045e00dc00880ab023203440e5831106520e6418c832b06ee001c00e812d03160e0c1c286f702820de4374805b0df608441218079037a024c10c8080803b001c00d8707006208bc01b80110232072c0688311063e0c641cc8329000202ac005815502a205340ab86f5006a1bec07b805b0dd20504237827501c21bdc200803b00fa007402e837b00ce108201dc001001608dc0318093010500d6383801102a61bb40a886f5000e006c018822f006e04640e5800b01a20c441cc831f06320ecc012800101561b940018243006a0e2c0178345069605a40be86f700fa01fc049805d00e2079400a81e0806b0004005824302aa006c08c81cb01a20c4418c8329015601840a0818d08de01f403f81730dee015c00980710125001e383801b006208bc01b80110232072c00580d106220e641bb803507060e14109837900160d2c1a2833f0036046422b869503960344188832b063e0cd418c8025000202ac108824302f2010432c811d0bae043401d805b0da61ba43ee814102e6095c03e800701c2015c06b8012807700040058243015606f403c82190e0601f431c8216806b1c1c008815308fa1bb200ec6f50002002c372800300fa01fc02b805d003a125404b8643013e01b40104011806e00c4117870700360044157800b0dca1b9c37c80d10396010c1cc803b02b60e0c1f8838506920df41bc86f50546134c26484d50f3e1bb41c6805306e60b4c1b7831b06b21d6c1a883410ed20d1c19b8357064a0d6c1b883750876181c404821300361bb406880430df20844240845f04fe1ba437980350095010600582430ace15f403c87028077006c3838031045e00dc37c80d10396010c19684570d2a002c29d8537098e122c27d800d07ea120423e821308be1ba4376860904fe0844379802b034a078c21285210dee167c2c785a8806f00c4383801b011e00ec055811903960acc07b86e9042203fc194803700c2026422e86f2806f1c1c018801b039600ec08c808f01ee084407f831907660e6415b82bb0016090c02080d1004a02ac1178695006e0e0c1c2805f0696007c00386f70cb61c0c0c0863d010a0e7a01bc01b01a202ac0c1817f006d00ee22486f880631c1c00d800b0a0a00f402a8119001e1a440e58065006208ec133826f07ae00ec24e838102d60fcc1f4861d042217540a183150ace0cac0b0403180ca1c1c00d81cb00aa046400080ab007a1414005808d00b615f403d86e9042a050410886df00920c54080832906320c7c1a5818d04ae01f403f80e10716) (ReplayFast.packedGroup 6 0x2683f5042600140018249002a000410186f9033603b40558025028e120c23f84790dd21bb43798039010e00ac01180270dfa0b1424e87070b1e11b426586f702da12a400780cd0de9000e002821307da013400683ff00061a5c29d85390e12007c00e86f90dea051c1dd83c7078a05ec25484b70e0e1c1437b86e9058a11e437980190036032c38180130ace02942ea86ff0c2a16742d183f7088207a4122400584260fd4026800d00061a5c00887090492080c00a86f901560094241847f08f21ba437686f3028200e4000819b010e00ac16280e3093a1c1c30d83cb08da132c37b81710c6a19cc2e286230249000600080150df2009424186e9028202ac097800b0426090c004879f071a0dcc1b783590dca1b9c03f807d00e2015c0028006802b084c124820307da01340068485090211f422f84490e0a1ba437686f3008a00b40af8039048d0046005821304860134001801f0df202ac1dd83c50e0e1c14162801508fe11e437686f300560074008808f0bd6187c02881590072005a00ec001003e1be400183c50e0a120c374814108fe1bb40bd80ab0016084c121813d03360072008c3ed001a000c00f86f9078a1c1423c86f300320eec38382c508fe1bb40158015078202ac109804d0d2e131c26286f50c56194c2b38703007e00440fe8087046200e4293834d0c3617142d685bb01dd0046001801f0df20eec38383c50e0a120c23f86f5002218ac3748001028211e4379801b083602ac0058213048600243cf838d06e60dbc1ac86e50dce01fc04f807d04ae01c402b805d0502125400784e30111007e005821304860fb4026800d07fe000c34b848508fa117c22487050dda1bcc016821107720f0c0af830f0e0e09fc196832b082a1ee40284005800a0a0200ec111029e065200dc6f700060f14382803d00020c74039836302610056162820900d61bea009c03d011e17ac2f381cf00a1001e000800b04ae01fc03e800700ae0a04007c0090f3e0e341b9836f06b21b9437380130872100c045800f05c1004e37286e700121e7c1c6837306de0d643bc8343067a0ccc17c82d102121014007c32506ae0cdc1ad876906e20d440488374801314ec29b853900121e8c1518129020d001e000809f00d201b438180210c7e1bda001c00100061c24003800f004a1be425684bb097e1bdc3748013008a04bc0c280ed012a117c3794013800e000c384800f004a1be425d86e905661c12007c015000e000c3848001001600f400782c5009e04bc0a4801b0156051c0c281cd0025006e24286f8801f00f40008015000e000c384800b098a122c04782c5001e013c09780f7029206940da84490df202ac0a38185039a07142be83fb0a25005600a80030e1200940008007002a051c055870700061c2409781850336006c111847f0dd9006e00080150156001c0a380030e1204bc0c2819b0e0e12d425684bb0dea1bdc3748151022a007200ac00700061c2400086f9002a011425f84ad097604bc37b86e9030a03b4156845f0de5005600a87050df2001c15984bb0dd1005624286f8802701442be83a90429001e00f80030e12004c00a800700360094162803d000202ac00585ed0bd61ba402881150282075c0e681cf031601f413a813d00ba1bd431584e500b1007e001870900260054003801b004a013c1628149025e00f400080ab001603dc0da81a50392075c0e6813d063a1bd437b862b0c6a09dc0a2807f00ee0134241847903420632003c00b004a0b1404780f7034a04bc02781b50292003c01e84c50916001c0e681c50afa0fec289400780160094047812f007a0004055813d063a1bd437b862b000e09da00dc4850049005600187090df211f4376845f0de602c400a870502be1124022824904fe011c01c820d00960c2200ac4850df1004e00187090002004c00a80ab004a00f4097804f0036007c2f685eb0dd21bec08a8141040606d415381a303ae07340c6831d005201fa00fc0030e120054012804f001e04bc33e803d0002))))))
set_option maxRecDepth 65536 in
private def state1 : ReplayFast.Store4 × Nat := ((.node (.node (.node (.node (.node (.node (.tip 0x8800000000) (.tip 0x1000000000000000122400100010000024121000000000000) (.tip 0x4) (.tip 0x4)) (.tip (Replay.readBits 2 0xa794d)) (.node (.tip (Replay.readBits 4 0x1b81802a048)) (.tip (Replay.readBits 3 0x28448811)) (.tip (Replay.readBits 3 0x28448811)) (.tip (Replay.readBits 3 0x28448811))) (.tip (Replay.readBits 4 0x1e23b46686d))) (.node (.tip (Replay.readBits 6 0x8c0980b00800b014)) (.node (.tip (Replay.readBits 7 0x5c0780800fe1a028030)) (.tip (Replay.readBits 4 0x1be1842f857)) (.tip (Replay.readBits 4 0x1be1842f857)) (.tip (Replay.readBits 4 0x1be1842f857))) (.node (.tip (Replay.readBits 2 0x608a9)) (.tip (Replay.readBits 3 0x2b454891)) (.tip (Replay.readBits 3 0x2b454891)) (.tip (Replay.readBits 3 0x2b454891))) (.tip (Replay.readBits 3 0x4047f8c1))) (.node (.tip (Replay.readBits 8 0x25c2b83703e0600bc1300e)) (.node (.tip (Replay.readBits 8 0x2e03c03f8710d81a028030)) (.tip (Replay.readBits 4 0x1021fc3886f)) (.tip (Replay.readBits 4 0x1021fc3886f)) (.tip (Replay.readBits 4 0x1021fc3886f))) (.node (.tip (Replay.readBits 2 0x688cf)) (.tip (Replay.readBits 3 0x38c65883)) (.tip (Replay.readBits 3 0x38c65883)) (.tip (Replay.readBits 3 0x38c65883))) (.tip (Replay.readBits 2 0x6a054))) (.node (.tip (Replay.readBits 4 0x1821041f839)) (.node (.tip (Replay.readBits 3 0x3b06e04c)) (.tip (Replay.readBits 4 0xfa1ec3685d)) (.tip (Replay.readBits 4 0xfa1ec3685d)) (.tip (Replay.readBits 4 0xfa1ec3685d))) (.tip (Replay.readBits 2 0x6c899)) (.tip (Replay.readBits 2 0x33a661)))) (.node (.node (.node (.tip 0x800000008000000080) (.tip 0x800000008000000088) (.tip 0x800000008000000088) (.tip 0x800000008000000088)) (.tip (Replay.readBits 2 0xaa941)) (.tip (Replay.readBits 4 0x1ae2dc4b817)) (.tip (Replay.readBits 3 0x3c477871))) (.node (.node (.tip 0x20000000280000000) (.tip 0x20000000280020000) (.tip 0x20000000280020000) (.tip 0x20000000280020000)) (.node (.tip (Replay.readBits 2 0x35865)) (.tip (Replay.readBits 4 0x1c619c32863)) (.tip (Replay.readBits 4 0x1c619c32863)) (.tip (Replay.readBits 4 0x1c619c32863))) (.node (.tip (Replay.readBits 4 0x1b81f43886d)) (.tip (Replay.readBits 4 0x16e29c4b837)) (.tip (Replay.readBits 4 0x16e29c4b837)) (.tip (Replay.readBits 4 0x16e29c4b837))) (.tip (Replay.readBits 5 0xff1522643f829))) (.node (.tip (Replay.readBits 2 0x9991b)) (.tip (Replay.readBits 2 0xb892d)) (.tip (Replay.readBits 7 0x3b06e0d019a3286208c)) (.tip (Replay.readBits 3 0x150295a07))) (.node (.tip (Replay.readBits 2 0xa0935)) (.tip (Replay.readBits 8 0x2fc3f84007f0f41b82f03e)) (.tip (Replay.readBits 3 0x3f46e89d)) (.tip (Replay.readBits 3 0x99072064)))) (.node (.node (.node (.tip 0x200002000) (.tip (Replay.readBits 4 0x1220840880d)) (.tip (Replay.readBits 4 0x1220840880d)) (.tip (Replay.readBits 4 0x1220840880d))) (.tip 0x2022000000000000000000000) (.node (.tip (Replay.readBits 3 0x2744a88d)) (.tip (Replay.readBits 4 0x1b62ec4d81b)) (.tip (Replay.readBits 4 0x1b62ec4d81b)) (.tip (Replay.readBits 4 0x1b62ec4d81b))) (.node (.tip (Replay.readBits 11 0x3704c08c1001f43085e0b01401c014)) (.tip (Replay.readBits 3 0x4047b8f5)) (.tip (Replay.readBits 3 0x4047b8f5)) (.tip (Replay.readBits 3 0x4047b8f5)))) (.node (.node (.tip (Replay.readBits 4 0x1c82d0560a5)) (.tip (Replay.readBits 4 0x14a0d416825)) (.tip (Replay.readBits 4 0x14a0d416825)) (.tip (Replay.readBits 4 0x14a0d416825))) (.tip (Replay.readBits 4 0xf21c434829)) (.tip (Replay.readBits 3 0x2e454899)) (.tip (Replay.readBits 4 0x1e226438861))) (.node (.tip 0x20200020000000000) (.tip (Replay.readBits 4 0xfa1e43a835)) (.node (.tip (Replay.readBits 6 0x770d01943184704e)) (.tip (Replay.readBits 4 0x1ea3746a895)) (.tip (Replay.readBits 4 0x1ea3746a895)) (.tip (Replay.readBits 4 0x1ea3746a895))) (.tip (Replay.readBits 3 0x8784f01e))) (.node (.tip (Replay.readBits 7 0x520640680b012423044)) (.tip (Replay.readBits 4 0x1021fc3c841)) (.tip (Replay.readBits 3 0x3fc6f85f)) (.node (.tip (Replay.readBits 7 0x3fc788d81a033c50060)) (.tip (Replay.readBits 2 0x3c076d)) (.tip (Replay.readBits 2 0x3c076d)) (.tip (Replay.readBits 2 0x3c076d))))) (.node (.node (.node (.tip 0x10000000000000001000000010000010200050) (.tip (Replay.readBits 7 0x4504a0540680700a804)) (.tip (Replay.readBits 7 0x4504a0540680700a804)) (.tip (Replay.readBits 7 0x4504a0540680700a804))) (.tip (Replay.readBits 4 0xfa1842e84d)) (.tip (Replay.readBits 4 0x16a2b4548a5)) (.tip (Replay.readBits 4 0x1fa3ec5d87b))) (.node (.tip (Replay.readBits 7 0x4a0540680700c014826)) (.tip (Replay.readBits 4 0x1da1f43886d)) (.tip (Replay.readBits 4 0x1fa2f45a8ad)) (.tip (Replay.readBits 4 0x1ae1e430857))) (.node (.tip (Replay.readBits 4 0x1021f42083d)) (.tip (Replay.readBits 4 0xfe1dc33837)) (.node (.tip (Replay.readBits 4 0x1fe3606b856)) (.tip (Replay.readBits 4 0x1fe3dc6f8d7)) (.tip (Replay.readBits 4 0x1fe3dc6f8d7)) (.tip (Replay.readBits 4 0x1fe3dc6f8d7))) (.tip (Replay.readBits 2 0x3075fb))) (.node (.tip 0x200028200000000000000000) (.node (.tip (Replay.readBits 3 0x32454889)) (.tip (Replay.readBits 4 0x19226448889)) (.tip (Replay.readBits 4 0x19226448889)) (.tip (Replay.readBits 4 0x19226448889))) (.tip (Replay.readBits 6 0x800de1b8360680a0)) (.node (.tip (Replay.readBits 7 0x4007f8fd1b634050060)) (.tip (Replay.readBits 4 0x19226448889)) (.tip (Replay.readBits 4 0x19226448889)) (.tip (Replay.readBits 4 0x19226448889)))))) (.node (.node (.node (.node (.tip (Replay.readBits 1 0xf3)) (.tip (Replay.readBits 5 0x5beb262784e021)) (.tip (Replay.readBits 1 0x62)) (.tip (Replay.readBits 1 0x62))) (.node (.tip 0x222000000000000000000) (.tip 0x20000000280000000000000020000) (.tip 0x20000000280000000000000020000) (.tip 0x20000000280000000000000020000)) (.tip (Replay.readBits 4 0x1aa2744c895)) (.tip (Replay.readBits 7 0x3f0780ed1d43905606c))) (.node (.node (.tip 0xa0000000) (.tip (Replay.readBits 4 0x13607c0e81b)) (.tip (Replay.readBits 4 0x13607c0e81b)) (.tip (Replay.readBits 4 0x13607c0e81b))) (.tip (Replay.readBits 4 0xfe17c2b81f)) (.node (.tip (Replay.readBits 3 0x3ec5e8bb)) (.tip (Replay.readBits 3 0x3c454891)) (.tip (Replay.readBits 3 0x3c454891)) (.tip (Replay.readBits 3 0x3c454891))) (.tip (Replay.readBits 2 0x808fd))) (.node (.node (.tip 0x2820000000000) (.tip 0x2a00000020000) (.tip 0x2a00000020000) (.tip 0x2a00000020000)) (.tip (Replay.readBits 8 0x2e03c0400710d81a028030)) (.tip (Replay.readBits 7 0x3a06c0d019231844048)) (.tip (Replay.readBits 2 0x7f07e))) (.node (.tip (Replay.readBits 4 0x18220420821)) (.tip (Replay.readBits 8 0x2f83f04007d0f41d03603c)) (.tip (Replay.readBits 3 0x3644c859)) (.tip (Replay.readBits 2 0x34e689)))) (.node (.node (.node (.tip 0x20000000000020002000) (.tip 0x20000000000020022000) (.tip 0x20000000000020022000) (.tip 0x20000000000020022000)) (.tip (Replay.readBits 8 0x2ac3583b05e0b015c23016)) (.node (.tip (Replay.readBits 8 0x2582b03604d0780c016824)) (.tip (Replay.readBits 3 0x2644b895)) (.tip (Replay.readBits 3 0x2644b895)) (.tip (Replay.readBits 3 0x2644b895))) (.tip (Replay.readBits 3 0x3f47a8d5))) (.node (.node (.tip 0x2000000000000000220000000) (.tip 0x2000000000000000220020000) (.tip 0x2000000000000000220020000) (.tip 0x2000000000000000220020000)) (.node (.tip (Replay.readBits 2 0x3986b)) (.tip (Replay.readBits 4 0x1c61cc33863)) (.tip (Replay.readBits 4 0x1c61cc33863)) (.tip (Replay.readBits 4 0x1c61cc33863))) (.tip (Replay.readBits 3 0x2e45b8b5)) (.node (.tip (Replay.readBits 7 0x5f4548800820f81e038)) (.tip (Replay.readBits 5 0xd71822642b841)) (.tip (Replay.readBits 5 0xd71822642b841)) (.tip (Replay.readBits 5 0xd71822642b841)))) (.node (.node (.tip (Replay.readBits 5 0x7171e43a873065)) (.tip (Replay.readBits 2 0x9a92d)) (.tip (Replay.readBits 2 0x9a92d)) (.tip (Replay.readBits 2 0x9a92d))) (.tip (Replay.readBits 2 0xb8941)) (.node (.tip (Replay.readBits 3 0x3c42702e)) (.tip (Replay.readBits 7 0x378680cf1943184704e)) (.tip (Replay.readBits 7 0x378680cf1943184704e)) (.tip (Replay.readBits 7 0x378680cf1943184704e))) (.tip (Replay.readBits 2 0x2b4555))) (.node (.tip 0x22200000000000000020) (.tip (Replay.readBits 2 0xbf911)) (.node (.tip (Replay.readBits 5 0xda1822fc5b89c)) (.tip (Replay.readBits 4 0x1fa3746685d)) (.tip (Replay.readBits 4 0x1fa3746685d)) (.tip (Replay.readBits 4 0x1fa3746685d))) (.tip (Replay.readBits 2 0x396719)))) (.node (.node (.node (.tip 0x200000002000000000000) (.tip (Replay.readBits 4 0x12214418811)) (.tip (Replay.readBits 4 0x12214418811)) (.tip (Replay.readBits 4 0x12214418811))) (.tip 0x2020002000000000000000000) (.node (.tip (Replay.readBits 2 0x60869)) (.tip (Replay.readBits 4 0x17a2744d895)) (.tip (Replay.readBits 4 0x17a2744d895)) (.tip (Replay.readBits 4 0x17a2744d895))) (.tip (Replay.readBits 3 0x4047b8e9))) (.node (.tip (Replay.readBits 2 0x9290d)) (.tip (Replay.readBits 4 0x1d21c434829)) (.tip (Replay.readBits 4 0x1822f45d8b5)) (.tip (Replay.readBits 5 0xd716e1e42b837))) (.node (.node (.tip 0x2a0000000000000000000) (.tip (Replay.readBits 4 0xf60f41d81b)) (.tip (Replay.readBits 4 0xf60f41d81b)) (.tip (Replay.readBits 4 0xf60f41d81b))) (.tip (Replay.readBits 4 0xfa1d42a835)) (.tip (Replay.readBits 3 0x3746c8d5)) (.tip (Replay.readBits 3 0x16fad4a1f))) (.node (.tip (Replay.readBits 7 0x520340580a012423044)) (.tip (Replay.readBits 4 0x1021f43c871)) (.tip (Replay.readBits 3 0x4046f8dd)) (.node (.tip (Replay.readBits 7 0x520640680b015426849)) (.tip (Replay.readBits 4 0x1021f43c871)) (.tip (Replay.readBits 4 0x1021f43c871)) (.tip (Replay.readBits 4 0x1021f43c871))))) (.node (.node (.tip 0x80000080800000) (.tip 0x202020000000000020000000) (.tip (Replay.readBits 6 0x720ac15029451024)) (.tip (Replay.readBits 4 0x1fa3d46e8bd))) (.node (.tip (Replay.readBits 2 0x94905)) (.tip (Replay.readBits 4 0xfa1b42682d)) (.tip (Replay.readBits 4 0x1822fc5d8b7)) (.tip (Replay.readBits 2 0x54028))) (.node (.tip (Replay.readBits 4 0xfe1041f837)) (.node (.tip (Replay.readBits 5 0xee1bc3286304e)) (.tip (Replay.readBits 4 0x1ee1dc2b837)) (.tip (Replay.readBits 4 0x1ee1dc2b837)) (.tip (Replay.readBits 4 0x1ee1dc2b837))) (.tip (Replay.readBits 3 0x3646b899)) (.tip (Replay.readBits 2 0x312611))) (.node (.tip (Replay.readBits 2 0xa692f)) (.node (.tip (Replay.readBits 2 0x4788d)) (.tip (Replay.readBits 4 0x19e2bc4888f)) (.tip (Replay.readBits 4 0x19e2bc4888f)) (.tip (Replay.readBits 4 0x19e2bc4888f))) (.node (.tip (Replay.readBits 11 0x3c06007f0e21b0280410700c017820)) (.tip (Replay.readBits 3 0x3cc71863)) (.tip (Replay.readBits 3 0x3cc71863)) (.tip (Replay.readBits 3 0x3cc71863))) (.node (.tip (Replay.readBits 9 0x1401802003f8410700dc18020)) (.tip (Replay.readBits 4 0x19e2bc4888f)) (.tip (Replay.readBits 4 0x19e2bc4888f)) (.tip (Replay.readBits 4 0x19e2bc4888f)))))) (.node (.node (.node (.node (.tip 0xa0) (.tip (Replay.readBits 9 0x1701e01fc3e8710d81401802f)) (.tip (Replay.readBits 4 0x10601c02803)) (.tip (Replay.readBits 4 0x10601c02803))) (.node (.tip (Replay.readBits 3 0x1c428849)) (.tip 0x2000202000000000000020000) (.tip 0x2000202000000000000020000) (.tip 0x2000202000000000000020000)) (.node (.tip (Replay.readBits 5 0xd41382604a855)) (.tip (Replay.readBits 5 0xd41382604a814)) (.tip (Replay.readBits 5 0xd41382604a814)) (.tip (Replay.readBits 5 0xd41382604a814))) (.tip (Replay.readBits 4 0x1fe3bc678af))) (.node (.node (.tip 0x80000000800000000000000) (.tip (Replay.readBits 4 0x13616c1d81b)) (.tip (Replay.readBits 4 0x13616c1d81b)) (.tip (Replay.readBits 4 0x13616c1d81b))) (.node (.tip (Replay.readBits 4 0x1bc1fc3886f)) (.tip 0x2a00000000000000000000000) (.tip 0x2a00000000000000000000000) (.tip 0x2a00000000000000000000000)) (.tip (Replay.readBits 4 0x1722dc5a8b3)) (.tip (Replay.readBits 2 0x808f1))) (.node (.node (.tip 0x20002200000000000) (.tip 0x2220000020000) (.tip 0x2220000020000) (.tip 0x2220000020000)) (.tip (Replay.readBits 8 0x2e03c0400710dc1b034030)) (.node (.tip (Replay.readBits 6 0x940c10e21241c035)) (.tip (Replay.readBits 7 0x3a06c0d019231862048)) (.tip (Replay.readBits 7 0x3a06c0d019231862048)) (.tip (Replay.readBits 7 0x3a06c0d019231862048))) (.tip (Replay.readBits 4 0x1f83303e04c))) (.node (.node (.tip (Replay.readBits 7 0x500600800820f81e038)) (.tip (Replay.readBits 8 0x2803004004107c0f01c020)) (.tip (Replay.readBits 8 0x2803004004107c0f01c020)) (.tip (Replay.readBits 8 0x2803004004107c0f01c020))) (.tip (Replay.readBits 2 0xbe949)) (.tip (Replay.readBits 3 0x3f46e8db)) (.tip (Replay.readBits 2 0x3626b1)))) (.node (.node (.node (.tip 0x800000008080) (.tip 0x800000028080) (.tip 0x800000028080) (.tip 0x800000028080)) (.tip (Replay.readBits 2 0xab919)) (.node (.tip (Replay.readBits 5 0x1001b826430054)) (.tip (Replay.readBits 3 0x2e44c895)) (.tip (Replay.readBits 3 0x2e44c895)) (.tip (Replay.readBits 3 0x2e44c895))) (.tip (Replay.readBits 3 0x3d46a875))) (.node (.node (.tip 0x2a00000000000) (.tip 0x8000000000000008800000008) (.tip 0x8000000000000008800000008) (.tip 0x8000000000000008800000008)) (.node (.tip 0xa8000050000000040000000450000000) (.tip (Replay.readBits 2 0xb191b)) (.tip (Replay.readBits 2 0xb191b)) (.tip (Replay.readBits 2 0xb191b))) (.tip (Replay.readBits 3 0x2e45b899)) (.tip (Replay.readBits 4 0x19226430849))) (.node (.tip (Replay.readBits 2 0x9b919)) (.tip (Replay.readBits 2 0xb8955)) (.node (.tip (Replay.readBits 3 0x3f46c054)) (.tip (Replay.readBits 3 0x34467891)) (.tip (Replay.readBits 3 0x34467891)) (.tip (Replay.readBits 3 0x34467891))) (.tip (Replay.readBits 3 0x1602b5a13))) (.node (.tip (Replay.readBits 4 0x19231424845)) (.tip (Replay.readBits 2 0xbf961)) (.tip (Replay.readBits 3 0x37c6b8cf)) (.tip (Replay.readBits 2 0x3a172f)))) (.node (.node (.node (.tip (Replay.readBits 4 0x1b01e438869)) (.tip 0x20000020200000) (.tip 0x20000020200000) (.tip 0x20000020200000)) (.node (.tip (Replay.readBits 4 0x1ba3543085d)) (.tip (Replay.readBits 4 0xf616c2581b)) (.tip (Replay.readBits 4 0xf616c2581b)) (.tip (Replay.readBits 4 0xf616c2581b))) (.node (.tip (Replay.readBits 2 0x5089d)) (.tip (Replay.readBits 4 0x1be27c4d897)) (.tip (Replay.readBits 4 0x1be27c4d897)) (.tip (Replay.readBits 4 0x1be27c4d897))) (.tip (Replay.readBits 3 0x3d4748b9))) (.node (.tip (Replay.readBits 4 0x14e0bc14827)) (.node (.tip (Replay.readBits 3 0x1ec3582b)) (.tip (Replay.readBits 4 0xf61ac3184b)) (.tip (Replay.readBits 4 0xf61ac3184b)) (.tip (Replay.readBits 4 0xf61ac3184b))) (.tip (Replay.readBits 4 0x1fa2f45d8b5)) (.tip (Replay.readBits 6 0x788c91821c424841))) (.node (.tip (Replay.readBits 4 0xfa1041e835)) (.tip (Replay.readBits 2 0xba903)) (.node (.tip (Replay.readBits 6 0x6c0d51a43103e054)) (.tip (Replay.readBits 4 0x1ee35c4b857)) (.tip (Replay.readBits 4 0x1ee35c4b857)) (.tip (Replay.readBits 4 0x1ee35c4b857))) (.tip (Replay.readBits 3 0x1752dfa23))) (.node (.tip (Replay.readBits 2 0xa492d)) (.tip (Replay.readBits 4 0x1021f430841)) (.tip (Replay.readBits 3 0x37468861)) (.node (.tip (Replay.readBits 7 0x4007f8d81a02803005f)) (.tip (Replay.readBits 4 0x1021f430841)) (.tip (Replay.readBits 4 0x1021f430841)) (.tip (Replay.readBits 4 0x1021f430841))))) (.node (.node (.tip 0x8000000000000000800080) (.tip (Replay.readBits 4 0xfa1742681d)) (.tip (Replay.readBits 6 0x730ae15029c51026)) (.tip (Replay.readBits 7 0x4007e8fa1e83b06e07c))) (.node (.tip (Replay.readBits 8 0x2582b03603c0600b41200c)) (.tip (Replay.readBits 4 0xfe1c43784f)) (.tip (Replay.readBits 4 0x1fe2fc5d8b7)) (.node (.tip (Replay.readBits 7 0x4007b0d81aa3045a878)) (.tip (Replay.readBits 4 0x1e02b03802c)) (.tip (Replay.readBits 4 0x1e02b03802c)) (.tip (Replay.readBits 4 0x1e02b03802c)))) (.node (.tip (Replay.readBits 4 0x17e1041f82f)) (.tip (Replay.readBits 2 0xbc919)) (.tip (Replay.readBits 2 0x6c8d5)) (.tip (Replay.readBits 2 0x31d627))) (.node (.tip (Replay.readBits 8 0x29c3383705e0a013c2500e)) (.node (.tip (Replay.readBits 7 0x370680cd1943104484c)) (.tip (Replay.readBits 4 0x1a224447811)) (.tip (Replay.readBits 4 0x1a224447811)) (.tip (Replay.readBits 4 0x1a224447811))) (.tip (Replay.readBits 3 0x3a4648a9)) (.node (.tip (Replay.readBits 9 0x17c1f82003e8740b81342082d)) (.tip (Replay.readBits 4 0x1a224447811)) (.tip (Replay.readBits 4 0x1a224447811)) (.tip (Replay.readBits 4 0x1a224447811)))))) (.node (.node (.node (.tip (Replay.readBits 6 0x8204404805006005)) (.tip 0x200000002000200000000000200000) (.node (.tip (Replay.readBits 6 0x7f8d01943184704e)) (.tip (Replay.readBits 4 0x1ae27c4c897)) (.tip (Replay.readBits 4 0x1ae27c4c897)) (.tip (Replay.readBits 4 0x1ae27c4c897))) (.tip (Replay.readBits 4 0x1e23bc768e9))) (.node (.node (.tip 0x2000000020200000) (.tip 0x2000000028200000) (.tip 0x2000000028200000) (.tip 0x2000000028200000)) (.node (.tip (Replay.readBits 6 0x788d819231862099)) (.tip (Replay.readBits 2 0xb0929)) (.tip (Replay.readBits 2 0xb0929)) (.tip (Replay.readBits 2 0xb0929))) (.tip (Replay.readBits 7 0x3d05e0b816a2c852034)) (.tip (Replay.readBits 3 0x40460881))) (.node (.node (.tip (Replay.readBits 3 0x1c420831)) (.tip 0x20000000000000002020000020000) (.tip 0x20000000000000002020000020000) (.tip 0x20000000000000002020000020000)) (.tip (Replay.readBits 2 0xb8919)) (.tip (Replay.readBits 7 0x3b06e0cd1943104604c)) (.tip (Replay.readBits 2 0x295205))) (.node (.tip (Replay.readBits 2 0xa0911)) (.tip (Replay.readBits 2 0xbe971)) (.tip (Replay.readBits 3 0x3746a89d)) (.tip (Replay.readBits 3 0x9686d05a)))) (.node (.node (.node (.tip 0x80000000800000008000) (.tip 0x80000000800000028000) (.tip 0x80000000800000028000) (.tip 0x80000000800000028000)) (.tip (Replay.readBits 4 0x1b21642b855)) (.node (.tip (Replay.readBits 2 0x5d89f)) (.tip (Replay.readBits 4 0x1762744d81b)) (.tip (Replay.readBits 4 0x1762744d81b)) (.tip (Replay.readBits 4 0x1762744d81b))) (.tip (Replay.readBits 3 0x3dc6b8b7))) (.node (.tip (Replay.readBits 4 0x14a0b414825)) (.tip 0x280000002000000020000000000) (.tip (Replay.readBits 3 0x2e45a899)) (.tip (Replay.readBits 4 0x1ae26430857))) (.node (.tip 0x280020000000000) (.node (.tip (Replay.readBits 3 0x2a44c889)) (.tip (Replay.readBits 4 0xf61d439863)) (.tip (Replay.readBits 4 0xf61d439863)) (.tip (Replay.readBits 4 0xf61d439863))) (.node (.tip (Replay.readBits 1 0xe7)) (.tip (Replay.readBits 4 0x1e234466891)) (.tip (Replay.readBits 4 0x1e234466891)) (.tip (Replay.readBits 4 0x1e234466891))) (.tip (Replay.readBits 2 0x2d3593))) (.node (.tip 0x80008002800000000000000000) (.tip (Replay.readBits 4 0x1021fc3e871)) (.tip (Replay.readBits 3 0x3fc6f8cf)) (.node (.tip (Replay.readBits 6 0x800dc1a032450060)) (.tip (Replay.readBits 2 0x3ac745)) (.tip (Replay.readBits 2 0x3ac745)) (.tip (Replay.readBits 2 0x3ac745))))) (.node (.node (.tip 0x2000000020000000200000) (.tip 0x2202020000000000000000000) (.node (.tip (Replay.readBits 2 0x74048)) (.tip (Replay.readBits 4 0x1822844c891)) (.tip (Replay.readBits 4 0x1822844c891)) (.tip (Replay.readBits 4 0x1822844c891))) (.tip (Replay.readBits 6 0x800f61e83605c078))) (.node (.node (.tip (Replay.readBits 7 0x3a05c0a412e2201b828)) (.tip (Replay.readBits 4 0x14e0dc17827)) (.tip (Replay.readBits 4 0x14e0dc17827)) (.tip (Replay.readBits 4 0x14e0dc17827))) (.tip 0x2800000020000000200000000000) (.tip (Replay.readBits 4 0x1822f45a83d)) (.tip (Replay.readBits 6 0x788d71921c42b849))) (.node (.tip (Replay.readBits 4 0xfa0f41a82d)) (.node (.tip (Replay.readBits 7 0x3b8680cf1943185784e)) (.tip (Replay.readBits 4 0xf21dc2b837)) (.tip (Replay.readBits 4 0xf21dc2b837)) (.tip (Replay.readBits 4 0xf21dc2b837))) (.tip (Replay.readBits 7 0x3d86f0d81ae34863056)) (.tip (Replay.readBits 2 0x2f55d7))) (.node (.tip 0x800a8000000000000000000) (.tip (Replay.readBits 4 0x1021c430841)) (.tip (Replay.readBits 6 0x800de1b834050060)) (.node (.tip (Replay.readBits 7 0x4007e8e81b02e05a878)) (.tip (Replay.readBits 4 0x1021c430841)) (.tip (Replay.readBits 4 0x1021c430841)) (.tip (Replay.readBits 4 0x1021c430841))))) (.node (.node (.tip 0x28000000000000000800000) (.tip 0x2888000000000000000000000) (.node (.tip (Replay.readBits 2 0x788af)) (.tip (Replay.readBits 3 0x2bc56891)) (.tip (Replay.readBits 3 0x2bc56891)) (.tip (Replay.readBits 3 0x2bc56891))) (.tip (Replay.readBits 3 0x4047f8fd))) (.node (.tip (Replay.readBits 2 0x96929)) (.tip (Replay.readBits 4 0x1de1c43784f)) (.tip (Replay.readBits 3 0x40460841)) (.tip (Replay.readBits 2 0x60040))) (.node (.tip (Replay.readBits 4 0xfe0fc1b82f)) (.tip (Replay.readBits 4 0xfe1f43d86b)) (.tip (Replay.readBits 3 0x3646a899)) (.tip (Replay.readBits 2 0x32763b))) (.node (.tip (Replay.readBits 8 0x29c1b82f05009e1282300e)) (.node (.tip (Replay.readBits 2 0x50889)) (.tip (Replay.readBits 4 0x1a224446811)) (.tip (Replay.readBits 4 0x1a224446811)) (.tip (Replay.readBits 4 0x1a224446811))) (.tip (Replay.readBits 4 0x1fa3c4768cd)) (.node (.tip (Replay.readBits 9 0x14e19c1b82f0570a013c2480e)) (.tip (Replay.readBits 4 0x1a224446811)) (.tip (Replay.readBits 4 0x1a224446811)) (.tip (Replay.readBits 4 0x1a224446811))))))) (.node (.node (.node (.node (.node (.tip 0x80000000000000000) (.tip (Replay.readBits 5 0xda1822f45a89e)) (.tip (Replay.readBits 1 0x82)) (.tip (Replay.readBits 1 0x82))) (.node (.tip 0x282000000000000000000) (.tip 0x2a0000000000000020000) (.tip 0x2a0000000000000020000) (.tip 0x2a0000000000000020000)) (.node (.tip (Replay.readBits 2 0x4f89d)) (.tip (Replay.readBits 4 0x1a228448811)) (.tip (Replay.readBits 4 0x1a228448811)) (.tip (Replay.readBits 4 0x1a228448811))) (.tip (Replay.readBits 4 0x1fa3b4668ad))) (.node (.tip (Replay.readBits 6 0x8c0980700800b014)) (.tip (Replay.readBits 4 0xfe1842f84f)) (.node (.tip (Replay.readBits 2 0x788a9)) (.tip (Replay.readBits 3 0x30456891)) (.tip (Replay.readBits 3 0x30456891)) (.tip (Replay.readBits 3 0x30456891))) (.node (.tip (Replay.readBits 6 0x7f8f11b035c50060)) (.tip (Replay.readBits 3 0x4047f8f1)) (.tip (Replay.readBits 3 0x4047f8f1)) (.tip (Replay.readBits 3 0x4047f8f1)))) (.node (.tip (Replay.readBits 8 0x25c2b83703e0600bc15026)) (.tip (Replay.readBits 4 0x1e23bc3886f)) (.node (.tip (Replay.readBits 3 0x35430851)) (.tip (Replay.readBits 3 0x38c69883)) (.tip (Replay.readBits 3 0x38c69883)) (.tip (Replay.readBits 3 0x38c69883))) (.tip (Replay.readBits 2 0x6b056))) (.node (.tip (Replay.readBits 4 0x1821041e839)) (.tip (Replay.readBits 8 0x2f83f04007d0e81b02e03c)) (.tip (Replay.readBits 2 0x6c859)) (.tip (Replay.readBits 2 0x33b663)))) (.node (.node (.node (.tip 0x200000002020) (.tip 0x200000022020) (.tip 0x200000022020) (.tip 0x200000022020)) (.node (.tip (Replay.readBits 8 0x2803004007d0820e016820)) (.tip (Replay.readBits 4 0x1ae1dc2c857)) (.tip (Replay.readBits 4 0x1ae1dc2c857)) (.tip (Replay.readBits 4 0x1ae1dc2c857))) (.node (.tip (Replay.readBits 5 0xd613c2604b857)) (.tip (Replay.readBits 5 0xd613c2604b816)) (.tip (Replay.readBits 5 0xd613c2604b816)) (.tip (Replay.readBits 5 0xd613c2604b816))) (.tip (Replay.readBits 3 0x3c4768e9))) (.node (.node (.tip 0x2000000000000000280000000) (.tip 0x2000000000000000280020000) (.tip 0x2000000000000000280020000) (.tip 0x2000000000000000280020000)) (.node (.tip (Replay.readBits 10 0x7e0f51aa3004006c0b80e018020)) (.tip (Replay.readBits 4 0x1c61ac32863)) (.tip (Replay.readBits 4 0x1c61ac32863)) (.tip (Replay.readBits 4 0x1c61ac32863))) (.tip (Replay.readBits 7 0x3d85f0b816e2984b036)) (.tip (Replay.readBits 4 0x16e26430837))) (.node (.tip (Replay.readBits 8 0x2682d03a03c0700d412014)) (.tip (Replay.readBits 2 0xb892f)) (.tip (Replay.readBits 4 0x1fa3b46e8cd)) (.tip (Replay.readBits 1 0x20a))) (.node (.node (.tip (Replay.readBits 7 0x520640680b015c2804f)) (.tip (Replay.readBits 2 0xa0937)) (.tip (Replay.readBits 2 0xa0937)) (.tip (Replay.readBits 2 0xa0937))) (.tip (Replay.readBits 8 0x2fc3f84007f0f41d82f03e)) (.tip (Replay.readBits 3 0x3f46e85d)) (.tip (Replay.readBits 2 0x38b703)))) (.node (.node (.node (.tip 0x2000000002000) (.tip (Replay.readBits 4 0x1220c40880d)) (.tip (Replay.readBits 4 0x1220c40880d)) (.tip (Replay.readBits 4 0x1220c40880d))) (.tip 0x22002000000000000000000) (.node (.tip (Replay.readBits 8 0x232300400410780e018020)) (.tip (Replay.readBits 5 0xda1742784e09b)) (.tip (Replay.readBits 5 0xda1742784e09b)) (.tip (Replay.readBits 5 0xda1742784e09b))) (.tip (Replay.readBits 3 0x3dc7a8e9))) (.node (.tip (Replay.readBits 8 0x2482903203405809411004)) (.node (.tip (Replay.readBits 3 0x3fc6c056)) (.tip (Replay.readBits 4 0x1d21e438869)) (.tip (Replay.readBits 4 0x1d21e438869)) (.tip (Replay.readBits 4 0x1d21e438869))) (.tip (Replay.readBits 3 0x2e44c839)) (.tip (Replay.readBits 3 0x2643c861))) (.node (.tip (Replay.readBits 4 0x1721041c829)) (.node (.tip (Replay.readBits 4 0x1e21fc3784f)) (.tip (Replay.readBits 4 0x1ea1e43a835)) (.tip (Replay.readBits 4 0x1ea1e43a835)) (.tip (Replay.readBits 4 0x1ea1e43a835))) (.tip (Replay.readBits 7 0x3d06c0d51a43104a054)) (.tip (Replay.readBits 2 0x2de5a9))) (.node (.tip (Replay.readBits 7 0x520640680a012423044)) (.tip (Replay.readBits 4 0x1021fc38861)) (.node (.tip (Replay.readBits 4 0x1be35c3085f)) (.tip (Replay.readBits 4 0x1fe37c6b85f)) (.tip (Replay.readBits 4 0x1fe37c6b85f)) (.tip (Replay.readBits 4 0x1fe37c6b85f))) (.node (.tip (Replay.readBits 9 0x1701001f43886e0d01401802d)) (.tip (Replay.readBits 2 0x3ca781)) (.tip (Replay.readBits 2 0x3ca781)) (.tip (Replay.readBits 2 0x3ca781))))) (.node (.node (.tip 0x22000000000000000200000) (.node (.tip (Replay.readBits 7 0x4606a8b512a16010016)) (.tip (Replay.readBits 4 0x1ba1842e84d)) (.tip (Replay.readBits 4 0x1ba1842e84d)) (.tip (Replay.readBits 4 0x1ba1842e84d))) (.tip (Replay.readBits 4 0x16a2a452825)) (.tip (Replay.readBits 4 0x1fe3ec5d87b))) (.node (.tip (Replay.readBits 7 0x4a0540680600a413024)) (.tip 0x22000000020000000200000000000) (.tip (Replay.readBits 4 0x1fa2f45a89d)) (.tip (Replay.readBits 5 0xfb1ae1ec3c857))) (.node (.tip 0x28800800000000000) (.tip (Replay.readBits 4 0xfe1dc2b837)) (.node (.tip (Replay.readBits 10 0xb00dc1182003e8610bc16028020)) (.tip (Replay.readBits 3 0x3646b8d5)) (.tip (Replay.readBits 3 0x3646b8d5)) (.tip (Replay.readBits 3 0x3646b8d5))) (.tip (Replay.readBits 2 0x3085fd))) (.node (.tip (Replay.readBits 8 0x2983303605c0a01342200c)) (.node (.tip (Replay.readBits 3 0x3345688d)) (.tip (Replay.readBits 4 0x1922a448889)) (.tip (Replay.readBits 4 0x1922a448889)) (.tip (Replay.readBits 4 0x1922a448889))) (.node (.tip (Replay.readBits 8 0x2c41fc3e87b0cc19021022)) (.tip (Replay.readBits 3 0x39471863)) (.tip (Replay.readBits 3 0x39471863)) (.tip (Replay.readBits 3 0x39471863))) (.node (.tip (Replay.readBits 9 0x12e15c1fc3883e0600bc1300e)) (.tip (Replay.readBits 4 0x1922a448889)) (.tip (Replay.readBits 4 0x1922a448889)) (.tip (Replay.readBits 4 0x1922a448889)))))) (.node (.node (.node (.node (.tip 0x1000000080000000000000) (.tip (Replay.readBits 7 0x5c4640680b014024844)) (.tip (Replay.readBits 1 0xe2)) (.tip (Replay.readBits 1 0xe2))) (.node (.tip 0x2000220000000000000000000) (.tip 0x222000000000000020000) (.tip 0x222000000000000020000) (.tip 0x222000000000000020000)) (.node (.tip (Replay.readBits 3 0x2d44c854)) (.tip (Replay.readBits 4 0x1aa2d44c895)) (.tip (Replay.readBits 4 0x1aa2d44c895)) (.tip (Replay.readBits 4 0x1aa2d44c895))) (.tip (Replay.readBits 4 0x1fe3c4778cf))) (.node (.node (.tip 0x800000020000000) (.tip (Replay.readBits 4 0x1360ec0e81b)) (.tip (Replay.readBits 4 0x1360ec0e81b)) (.tip (Replay.readBits 4 0x1360ec0e81b))) (.tip (Replay.readBits 4 0x1be1fc2f857)) (.node (.tip (Replay.readBits 1 0xc5)) (.tip (Replay.readBits 3 0x3c460891)) (.tip (Replay.readBits 3 0x3c460891)) (.tip (Replay.readBits 3 0x3c460891))) (.tip (Replay.readBits 3 0x4047e8c1))) (.node (.node (.tip 0x20002800000000000) (.tip 0x2820000020000) (.tip 0x2820000020000) (.tip 0x2820000020000)) (.tip (Replay.readBits 8 0x2e03c0400710dc1a028030)) (.node (.tip (Replay.readBits 3 0x2d42a037)) (.tip (Replay.readBits 7 0x3a06c0c918c31044048)) (.tip (Replay.readBits 7 0x3a06c0c918c31044048)) (.tip (Replay.readBits 7 0x3a06c0c918c31044048))) (.tip (Replay.readBits 4 0x1ac3202b048))) (.node (.tip (Replay.readBits 8 0x280300400410780e018020)) (.tip (Replay.readBits 8 0x2f83f04007d0f41d03605c)) (.node (.tip (Replay.readBits 7 0x360680c918c3104c848)) (.tip (Replay.readBits 4 0x1be3746d89b)) (.tip (Replay.readBits 4 0x1be3746d89b)) (.tip (Replay.readBits 4 0x1be3746d89b))) (.tip (Replay.readBits 2 0x34f68b)))) (.node (.node (.node (.tip 0x20000000200000002000) (.tip 0x20000000200000022000) (.tip 0x20000000200000022000) (.tip 0x20000000200000022000)) (.node (.tip (Replay.readBits 7 0x5c0780d80fe1b028029)) (.tip (Replay.readBits 8 0x2ac3583b05e0b015c29016)) (.tip (Replay.readBits 8 0x2ac3583b05e0b015c29016)) (.tip (Replay.readBits 8 0x2ac3583b05e0b015c29016))) (.node (.tip (Replay.readBits 3 0x2b02680d)) (.tip (Replay.readBits 3 0x2644b889)) (.tip (Replay.readBits 3 0x2644b889)) (.tip (Replay.readBits 3 0x2644b889))) (.tip (Replay.readBits 3 0x3f47a8b5))) (.node (.node (.tip 0x20000000200000000) (.tip 0x20000000200020000) (.tip 0x20000000200020000) (.tip 0x20000000200020000)) (.node (.tip 0x40450040000040400000450000000) (.tip (Replay.readBits 4 0x1c61cc35863)) (.tip (Replay.readBits 4 0x1c61cc35863)) (.tip (Replay.readBits 4 0x1c61cc35863))) (.tip (Replay.readBits 4 0x1822e45b899)) (.tip (Replay.readBits 4 0x18226430841))) (.node (.tip (Replay.readBits 8 0x26c2d83b03e0700dc13016)) (.tip (Replay.readBits 2 0xb8949)) (.node (.tip (Replay.readBits 9 0x1401802003e8710820e01a820)) (.tip (Replay.readBits 7 0x3b86f0d019e3286304e)) (.tip (Replay.readBits 7 0x3b86f0d019e3286304e)) (.tip (Replay.readBits 7 0x3b86f0d019e3286304e))) (.tip (Replay.readBits 2 0x2b5557))) (.node (.tip 0x20002002200000000000000000) (.tip (Replay.readBits 2 0xbf919)) (.tip (Replay.readBits 3 0x37c6d8d7)) (.tip (Replay.readBits 3 0x1cb38ba67)))) (.node (.node (.node (.tip (Replay.readBits 6 0x880500600800700c)) (.tip (Replay.readBits 7 0x440280300400440700c)) (.tip (Replay.readBits 7 0x440280300400440700c)) (.tip (Replay.readBits 7 0x440280300400440700c))) (.node (.tip (Replay.readBits 4 0x1b026438851)) (.tip (Replay.readBits 3 0x1e430859)) (.tip (Replay.readBits 3 0x1e430859)) (.tip (Replay.readBits 3 0x1e430859))) (.node (.tip (Replay.readBits 3 0x37c4f897)) (.tip (Replay.readBits 4 0x1ba2744d895)) (.tip (Replay.readBits 4 0x1ba2744d895)) (.tip (Replay.readBits 4 0x1ba2744d895))) (.tip (Replay.readBits 3 0x3dc748b9))) (.node (.tip 0x80828000000000) (.tip (Replay.readBits 4 0xf21a424829)) (.node (.tip (Replay.readBits 8 0x2803003e84107c0e018020)) (.tip (Replay.readBits 4 0x1822f45d8ad)) (.tip (Replay.readBits 4 0x1822f45d8ad)) (.tip (Replay.readBits 4 0x1822f45d8ad))) (.tip (Replay.readBits 4 0x16e1e430837))) (.node (.tip 0x22800200000000000) (.tip (Replay.readBits 4 0x1ea1f43a855)) (.tip (Replay.readBits 4 0x1fa3d46e8d5)) (.tip (Replay.readBits 3 0x1702d5a1f))) (.node (.tip (Replay.readBits 2 0xa4911)) (.tip (Replay.readBits 4 0x1021f43c841)) (.tip (Replay.readBits 3 0x37c6e861)) (.node (.tip (Replay.readBits 7 0x3706c0d51a43105a854)) (.tip (Replay.readBits 4 0x1021f43c841)) (.tip (Replay.readBits 4 0x1021f43c841)) (.tip (Replay.readBits 4 0x1021f43c841))))) (.node (.node (.tip 0x8000000000000080800000) (.tip (Replay.readBits 4 0x1ba1742a84d)) (.tip (Replay.readBits 4 0x16e2bc548a7)) (.node (.tip (Replay.readBits 6 0x8c0980c215c1c037)) (.tip (Replay.readBits 4 0x1fa3d46e87d)) (.tip (Replay.readBits 4 0x1fa3d46e87d)) (.tip (Replay.readBits 4 0x1fa3d46e87d)))) (.node (.node (.tip (Replay.readBits 6 0x948500600800700c)) (.tip (Replay.readBits 2 0x94911)) (.tip (Replay.readBits 2 0x94911)) (.tip (Replay.readBits 2 0x94911))) (.tip (Replay.readBits 4 0x1da1f43684d)) (.tip (Replay.readBits 4 0x1822fc5b8af)) (.tip (Replay.readBits 4 0x1682b01a02c))) (.node (.node (.tip (Replay.readBits 5 0xdc1b02704c054)) (.tip (Replay.readBits 4 0x17e1041f837)) (.tip (Replay.readBits 4 0x17e1041f837)) (.tip (Replay.readBits 4 0x17e1041f837))) (.tip (Replay.readBits 3 0x1e43a869)) (.node (.tip (Replay.readBits 7 0x4007f8e81ae2e04c878)) (.tip (Replay.readBits 3 0x3646b899)) (.tip (Replay.readBits 3 0x3646b899)) (.tip (Replay.readBits 3 0x3646b899))) (.tip (Replay.readBits 2 0x313613))) (.node (.tip (Replay.readBits 2 0xa6941)) (.node (.tip (Replay.readBits 2 0x5088f)) (.tip (Replay.readBits 4 0x12223c46811)) (.tip (Replay.readBits 4 0x12223c46811)) (.tip (Replay.readBits 4 0x12223c46811))) (.tip (Replay.readBits 3 0x3c4748c9)) (.node (.tip (Replay.readBits 12 0x1e02b04007d0e21a02803c0600b41200c)) (.tip (Replay.readBits 4 0x12223c46811)) (.tip (Replay.readBits 4 0x12223c46811)) (.tip (Replay.readBits 4 0x12223c46811)))))) (.node (.node (.node (.node (.tip (Replay.readBits 5 0x10208408803004)) (.tip (Replay.readBits 5 0xb413025446814)) (.tip (Replay.readBits 6 0x8104204401802003)) (.tip (Replay.readBits 6 0x8104204401802003))) (.node (.tip (Replay.readBits 9 0x1711f83c06e0800e81842c03c)) (.tip 0x20000000202000000000000020000) (.tip 0x20000000202000000000000020000) (.tip 0x20000000202000000000000020000)) (.node (.tip (Replay.readBits 7 0x5c07f8de0fa1842804e)) (.tip (Replay.readBits 5 0xb41382604a814)) (.tip (Replay.readBits 5 0xb41382604a814)) (.tip (Replay.readBits 5 0xb41382604a814))) (.tip (Replay.readBits 4 0x1fe3bc6786f))) (.node (.node (.tip (Replay.readBits 5 0x11a0b40e80f01c)) (.tip (Replay.readBits 6 0x8d05a0740780e01b)) (.tip (Replay.readBits 6 0x8d05a0740780e01b)) (.tip (Replay.readBits 6 0x8d05a0740780e01b))) (.node (.tip (Replay.readBits 4 0x1b03344c848)) (.tip 0x2200000000000000200000000) (.tip 0x2200000000000000200000000) (.tip 0x2200000000000000200000000)) (.tip (Replay.readBits 4 0x17a2d459895)) (.tip (Replay.readBits 3 0x40478881))) (.node (.node (.tip (Replay.readBits 3 0x1c41882d)) (.tip 0x20002200000020000) (.tip 0x20002200000020000) (.tip 0x20002200000020000)) (.tip (Replay.readBits 8 0x2e03c0400710dc1b034050)) (.tip (Replay.readBits 7 0x3a06c0d019231862088)) (.tip (Replay.readBits 4 0x1ac3382b04e))) (.node (.tip (Replay.readBits 8 0x2803004004107c0f01c030)) (.tip (Replay.readBits 2 0xbe94d)) (.tip (Replay.readBits 4 0x1ba36c6a8cd)) (.tip (Replay.readBits 2 0x3636b3)))) (.node (.node (.node (.tip 0x80000000000000008080) (.tip 0x80000000000000028080) (.tip 0x80000000000000028080) (.tip 0x80000000000000028080)) (.node (.tip 0x400000004000000000000000400000418000404180004000400000) (.tip (Replay.readBits 2 0xab937)) (.tip (Replay.readBits 2 0xab937)) (.tip (Replay.readBits 2 0xab937))) (.node (.tip (Replay.readBits 6 0x7f8dc19e30450060)) (.tip (Replay.readBits 7 0x3605c0a01322584a088)) (.tip (Replay.readBits 7 0x3605c0a01322584a088)) (.tip (Replay.readBits 7 0x3605c0a01322584a088))) (.tip (Replay.readBits 3 0x3fc7b8d7))) (.node (.tip 0x20222000000000) (.node (.tip (Replay.readBits 11 0x5f07e0800fe1b03305c0780d40f01c)) (.tip (Replay.readBits 2 0xb1953)) (.tip (Replay.readBits 2 0xb1953)) (.tip (Replay.readBits 2 0xb1953))) (.tip (Replay.readBits 3 0x2e45b839)) (.tip (Replay.readBits 4 0x1922643c849))) (.node (.tip 0x202a0000000000000) (.tip (Replay.readBits 2 0xb8957)) (.node (.tip (Replay.readBits 2 0x688c9)) (.tip (Replay.readBits 4 0x1e234467891)) (.tip (Replay.readBits 4 0x1e234467891)) (.tip (Replay.readBits 4 0x1e234467891))) (.tip (Replay.readBits 2 0x2c957f))) (.node (.tip 0x202020200000000000000000) (.tip (Replay.readBits 2 0xbf971)) (.tip (Replay.readBits 3 0x3fc6f8d7)) (.tip (Replay.readBits 3 0x1d0b96a6b)))) (.node (.node (.tip 0x2000000000000020200000) (.tip 0x2282000000000000000000000) (.node (.tip (Replay.readBits 3 0x30450899)) (.tip (Replay.readBits 3 0x2844f891)) (.tip (Replay.readBits 3 0x2844f891)) (.tip (Replay.readBits 3 0x2844f891))) (.tip (Replay.readBits 6 0x800f41d03605c078))) (.node (.tip 0x80028000000080) (.node (.tip (Replay.readBits 3 0x1ec3a873)) (.tip (Replay.readBits 4 0xf61ac3182b)) (.tip (Replay.readBits 4 0xf61ac3182b)) (.tip (Replay.readBits 4 0xf61ac3182b))) (.tip (Replay.readBits 4 0x1822f45a8ad)) (.tip (Replay.readBits 6 0x7b8c91821dc24841))) (.node (.tip (Replay.readBits 4 0xfa1041e82d)) (.tip (Replay.readBits 4 0xfe1e43b857)) (.tip (Replay.readBits 7 0x3d86f0d71a43184b056)) (.tip (Replay.readBits 3 0x175ae0a23))) (.node (.tip (Replay.readBits 2 0xa492f)) (.tip (Replay.readBits 4 0x1021e438861)) (.tip (Replay.readBits 3 0x4046e861)) (.node (.tip (Replay.readBits 9 0x13616c1d82083806e0bc14816)) (.tip (Replay.readBits 4 0x1021e438861)) (.tip (Replay.readBits 4 0x1021e438861)) (.tip (Replay.readBits 4 0x1021e438861))))) (.node (.node (.tip 0x8000000080000000800000) (.node (.tip (Replay.readBits 6 0xa40d10d01602b850)) (.tip (Replay.readBits 4 0x1ba1f42e84d)) (.tip (Replay.readBits 4 0x1ba1f42e84d)) (.tip (Replay.readBits 4 0x1ba1f42e84d))) (.tip (Replay.readBits 4 0x1d22a453829)) (.tip (Replay.readBits 7 0x4007f8f61dc3785f07e))) (.node (.tip (Replay.readBits 8 0x2582b03603c0600b41500c)) (.tip (Replay.readBits 4 0xfe1c43782f)) (.tip (Replay.readBits 4 0x1fe2fc5b8af)) (.tip (Replay.readBits 2 0x5702e))) (.node (.tip (Replay.readBits 4 0xfe1041f81f)) (.node (.tip (Replay.readBits 7 0x3fc788de19e3286304e)) (.tip (Replay.readBits 2 0xbc941)) (.tip (Replay.readBits 2 0xbc941)) (.tip (Replay.readBits 2 0xbc941))) (.tip (Replay.readBits 3 0x3646a899)) (.tip (Replay.readBits 3 0x8e85d03a))) (.node (.tip (Replay.readBits 8 0x29c3383705009e1282300e)) (.node (.tip (Replay.readBits 2 0x5088d)) (.tip (Replay.readBits 4 0x12223444811)) (.tip (Replay.readBits 4 0x12223444811)) (.tip (Replay.readBits 4 0x12223444811))) (.tip (Replay.readBits 3 0x3a464869)) (.node (.tip (Replay.readBits 8 0x25c2b83704f07c0c017826)) (.tip (Replay.readBits 4 0x12223444811)) (.tip (Replay.readBits 4 0x12223444811)) (.tip (Replay.readBits 4 0x12223444811)))))) (.node (.node (.node (.node (.tip 0x808080) (.tip 0x808088) (.tip 0x808088) (.tip 0x808088)) (.tip (Replay.readBits 8 0x2a83503a05c0b015422014)) (.tip (Replay.readBits 4 0x1ae2dc4c897)) (.tip (Replay.readBits 3 0x3c4778ed))) (.node (.node (.tip (Replay.readBits 7 0x4702e0410780740a00c)) (.tip (Replay.readBits 8 0x2382702e03c0400740a00c)) (.tip (Replay.readBits 8 0x2382702e03c0400740a00c)) (.tip (Replay.readBits 8 0x2382702e03c0400740a00c))) (.tip (Replay.readBits 2 0xb0941)) (.node (.tip (Replay.readBits 8 0x1a0324630c41101e438869)) (.tip (Replay.readBits 7 0x2f05c0b51642904a034)) (.tip (Replay.readBits 7 0x2f05c0b51642904a034)) (.tip (Replay.readBits 7 0x2f05c0b51642904a034))) (.node (.tip (Replay.readBits 2 0x54840)) (.tip (Replay.readBits 3 0x404788c1)) (.tip (Replay.readBits 3 0x404788c1)) (.tip (Replay.readBits 3 0x404788c1)))) (.node (.node (.tip (Replay.readBits 3 0x1ec1e83b)) (.tip 0x20000000000020002000000020000) (.tip 0x20000000000020002000000020000) (.tip 0x20000000000020002000000020000)) (.tip (Replay.readBits 2 0xb891d)) (.tip (Replay.readBits 7 0x3b0680cd1943104604c)) (.tip (Replay.readBits 2 0x103006))) (.node (.tip (Replay.readBits 2 0xa0919)) (.tip (Replay.readBits 4 0xfe1ec3b83f)) (.tip (Replay.readBits 3 0x3746a85d)) (.tip (Replay.readBits 2 0x3776db)))) (.node (.node (.node (.tip (Replay.readBits 2 0x4780f)) (.tip (Replay.readBits 4 0x12223c0880f)) (.tip (Replay.readBits 4 0x12223c0880f)) (.tip (Replay.readBits 4 0x12223c0880f))) (.tip 0x2028002000000000000000000) (.node (.tip (Replay.readBits 2 0x6d89f)) (.tip (Replay.readBits 4 0x1b62744d81b)) (.tip (Replay.readBits 4 0x1b62744d81b)) (.tip (Replay.readBits 4 0x1b62744d81b))) (.tip (Replay.readBits 3 0x3dc6b877))) (.node (.node (.tip (Replay.readBits 8 0x2502a03403806a0c014805)) (.tip 0x20022000000020) (.tip 0x20022000000020) (.tip 0x20022000000020)) (.tip 0x20220000002000000000000000000) (.tip (Replay.readBits 3 0x3045c8a9)) (.tip (Replay.readBits 5 0xef1ae26437857))) (.node (.tip 0x20220020000000000) (.tip (Replay.readBits 4 0xfa1d439855)) (.node (.tip (Replay.readBits 1 0xeb)) (.tip (Replay.readBits 3 0x34464891)) (.tip (Replay.readBits 3 0x34464891)) (.tip (Replay.readBits 3 0x34464891))) (.tip (Replay.readBits 2 0x2d4595))) (.node (.tip 0x8002800000000000000080) (.tip (Replay.readBits 4 0x1021fc3e841)) (.tip (Replay.readBits 3 0x37c6789f)) (.tip (Replay.readBits 3 0x9c879072)))) (.node (.node (.node (.tip (Replay.readBits 3 0x3544a815)) (.tip (Replay.readBits 3 0x2541a815)) (.tip (Replay.readBits 3 0x2541a815)) (.tip (Replay.readBits 3 0x2541a815))) (.tip (Replay.readBits 4 0xfa1842e855)) (.node (.tip (Replay.readBits 2 0x578ad)) (.tip (Replay.readBits 3 0x2844c891)) (.tip (Replay.readBits 3 0x2844c891)) (.tip (Replay.readBits 3 0x2844c891))) (.tip (Replay.readBits 6 0x800f61e83a05c078))) (.node (.tip (Replay.readBits 8 0x24c2983303605c09c11006)) (.tip 0x22020000020000000000000000000) (.tip (Replay.readBits 4 0x1fa3045e8ad)) (.tip (Replay.readBits 5 0xf11921c430849))) (.node (.tip (Replay.readBits 4 0x17a1f41e835)) (.node (.tip (Replay.readBits 9 0xf51e03746a87d0d014020835)) (.tip (Replay.readBits 4 0x1ee1e43b837)) (.tip (Replay.readBits 4 0x1ee1e43b837)) (.tip (Replay.readBits 4 0x1ee1e43b837))) (.node (.tip (Replay.readBits 3 0x360648a9)) (.tip (Replay.readBits 7 0x3d86f0d81ae34863096)) (.tip (Replay.readBits 7 0x3d86f0d81ae34863096)) (.tip (Replay.readBits 7 0x3d86f0d81ae34863096))) (.tip (Replay.readBits 2 0x2fd5e7))) (.node (.tip 0x8000000a8000000000000000000) (.tip (Replay.readBits 8 0x3004004087e0f81e038060)) (.tip (Replay.readBits 6 0x800de1b836050060)) (.node (.tip (Replay.readBits 8 0x2e23f84007f0ec1b82f03e)) (.tip (Replay.readBits 8 0x3004004087e0f81e038060)) (.tip (Replay.readBits 8 0x3004004087e0f81e038060)) (.tip (Replay.readBits 8 0x3004004087e0f81e038060))))) (.node (.node (.tip (Replay.readBits 3 0x2644b817)) (.node (.tip (Replay.readBits 7 0x3286307f0e21bc2702e)) (.tip 0x2808080000000000000000000) (.tip 0x2808080000000000000000000) (.tip 0x2808080000000000000000000)) (.node (.tip (Replay.readBits 2 0x568a9)) (.tip (Replay.readBits 3 0x2bc54891)) (.tip (Replay.readBits 3 0x2bc54891)) (.tip (Replay.readBits 3 0x2bc54891))) (.tip (Replay.readBits 4 0x2023fc7e8c1))) (.node (.node (.tip 0x1000001000000000100000000000000021181821000000000) (.tip 0x8000888000000000) (.tip 0x8000888000000000) (.tip 0x8000888000000000)) (.tip (Replay.readBits 4 0x1de1c43782f)) (.tip (Replay.readBits 7 0x400608be1782e050040)) (.tip (Replay.readBits 2 0x64048))) (.node (.tip (Replay.readBits 4 0x1021fc2083f)) (.tip (Replay.readBits 4 0xfe1f43d85b)) (.tip (Replay.readBits 3 0x3646a859)) (.tip (Replay.readBits 3 0x193b1ca3b))) (.node (.tip (Replay.readBits 4 0xfe1bc2f84f)) (.node (.tip (Replay.readBits 1 0x89)) (.tip (Replay.readBits 4 0x14224444811)) (.tip (Replay.readBits 4 0x14224444811)) (.tip (Replay.readBits 4 0x14224444811))) (.tip (Replay.readBits 4 0x1fa3c4768ad)) (.node (.tip (Replay.readBits 7 0x4604c0580aa0e01a820)) (.tip (Replay.readBits 4 0x14224444811)) (.tip (Replay.readBits 4 0x14224444811)) (.tip (Replay.readBits 4 0x14224444811))))))) (.node (.node (.node (.node (.node (.tip (Replay.readBits 2 0x6d8bb)) (.tip (Replay.readBits 1 0x222)) (.tip 0x4000000) (.tip 0x4000000)) (.node (.tip 0x2000280000000000000000000) (.tip 0x282000000000000020000) (.tip 0x282000000000000020000) (.tip 0x282000000000000020000)) (.node (.tip (Replay.readBits 2 0x5d89d)) (.tip (Replay.readBits 3 0x34448811)) (.tip (Replay.readBits 3 0x34448811)) (.tip (Replay.readBits 3 0x34448811))) (.tip (Replay.readBits 4 0x1fa3b46686d))) (.node (.node (.tip (Replay.readBits 4 0x1e21842f857)) (.tip (Replay.readBits 6 0x8c0580700800b014)) (.tip (Replay.readBits 6 0x8c0580700800b014)) (.tip (Replay.readBits 6 0x8c0580700800b014))) (.tip (Replay.readBits 4 0x1be1fc3085f)) (.node (.tip (Replay.readBits 2 0x788c1)) (.tip (Replay.readBits 3 0x3c456891)) (.tip (Replay.readBits 3 0x3c456891)) (.tip (Replay.readBits 3 0x3c456891))) (.tip (Replay.readBits 3 0x4047f8c1))) (.node (.tip (Replay.readBits 4 0xfe1bc1f82f)) (.tip (Replay.readBits 4 0x1e22043886f)) (.node (.tip (Replay.readBits 4 0x1e21fc3886f)) (.tip (Replay.readBits 3 0x38c41843)) (.tip (Replay.readBits 3 0x38c41843)) (.tip (Replay.readBits 3 0x38c41843))) (.tip (Replay.readBits 2 0x78070))) (.node (.tip (Replay.readBits 4 0x1822042083d)) (.tip (Replay.readBits 8 0x2f83f04007d0f41b02e03c)) (.tip (Replay.readBits 3 0x36464899)) (.tip (Replay.readBits 2 0x344675)))) (.node (.node (.node (.tip 0x20000000000000002020) (.tip 0x20000000000000022020) (.tip 0x20000000000000022020) (.tip 0x20000000000000022020)) (.tip 0x800000008800800000000000000000) (.node (.tip (Replay.readBits 9 0x1701e02003e8710d01401802d)) (.tip (Replay.readBits 5 0xb613c2604b816)) (.tip (Replay.readBits 5 0xb613c2604b816)) (.tip (Replay.readBits 5 0xb613c2604b816))) (.tip (Replay.readBits 3 0x3c474871))) (.node (.node (.tip 0x220000000) (.tip 0x220020000) (.tip 0x220020000) (.tip 0x220020000)) (.node (.tip (Replay.readBits 2 0x35867)) (.tip (Replay.readBits 4 0x1c61cc32863)) (.tip (Replay.readBits 4 0x1c61cc32863)) (.tip (Replay.readBits 4 0x1c61cc32863))) (.tip (Replay.readBits 7 0x3d85f0b816e2c853036)) (.tip (Replay.readBits 5 0xd717a2642b83d))) (.node (.tip (Replay.readBits 8 0x2682d03a03c0700d419014)) (.tip (Replay.readBits 2 0xb8935)) (.node (.tip (Replay.readBits 9 0x1191e03204007d0d01602b850)) (.tip (Replay.readBits 7 0x3b86f0cf1943184704e)) (.tip (Replay.readBits 7 0x3b86f0cf1943184704e)) (.tip (Replay.readBits 7 0x3b86f0cf1943184704e))) (.tip (Replay.readBits 3 0x15529fa0b))) (.node (.tip 0x2022200000000000000000) (.tip (Replay.readBits 8 0x2fc3f84007f0f41d83703e)) (.node (.tip (Replay.readBits 5 0xb613c2604b837)) (.tip (Replay.readBits 4 0x1ba3546685d)) (.tip (Replay.readBits 4 0x1ba3546685d)) (.tip (Replay.readBits 4 0x1ba3546685d))) (.tip (Replay.readBits 3 0x1c6381a65)))) (.node (.node (.node (.tip 0x2000200000000) (.tip (Replay.readBits 4 0x1220c410811)) (.tip (Replay.readBits 4 0x1220c410811)) (.tip (Replay.readBits 4 0x1220c410811))) (.tip (Replay.readBits 4 0x1b21642a849)) (.node (.tip (Replay.readBits 4 0x1821f41e835)) (.tip (Replay.readBits 4 0x1422744d895)) (.tip (Replay.readBits 4 0x1422744d895)) (.tip (Replay.readBits 4 0x1422744d895))) (.node (.tip (Replay.readBits 4 0x19e1f43886d)) (.tip (Replay.readBits 3 0x3dc7a8b9)) (.tip (Replay.readBits 3 0x3dc7a8b9)) (.tip (Replay.readBits 3 0x3dc7a8b9)))) (.node (.tip 0x220022000000000) (.tip 0x20200000002000000020000000000) (.node (.tip (Replay.readBits 1 0xc7)) (.tip (Replay.readBits 4 0x17a2ec5989b)) (.tip (Replay.readBits 4 0x17a2ec5989b)) (.tip (Replay.readBits 4 0x17a2ec5989b))) (.tip (Replay.readBits 6 0x6b8c116e15c20837))) (.node (.tip (Replay.readBits 3 0x1e420839)) (.tip (Replay.readBits 4 0xfa1d432855)) (.tip (Replay.readBits 7 0x3706c0d51a43104a054)) (.tip (Replay.readBits 3 0x16f2d3a1f))) (.node (.tip (Replay.readBits 7 0x520640580a012423044)) (.tip (Replay.readBits 4 0x1021fc38841)) (.tip (Replay.readBits 3 0x37c6e8d9)) (.node (.tip (Replay.readBits 6 0x7e8f11b035450060)) (.tip (Replay.readBits 2 0x3d4795)) (.tip (Replay.readBits 2 0x3d4795)) (.tip (Replay.readBits 2 0x3d4795))))) (.node (.node (.node (.tip (Replay.readBits 4 0x1ba3543886d)) (.tip (Replay.readBits 2 0x8a903)) (.tip (Replay.readBits 2 0x8a903)) (.tip (Replay.readBits 2 0x8a903))) (.node (.tip (Replay.readBits 5 0xf41b02d04c054)) (.tip (Replay.readBits 4 0x1ba1f43085d)) (.tip (Replay.readBits 4 0x1ba1f43085d)) (.tip (Replay.readBits 4 0x1ba1f43085d))) (.tip (Replay.readBits 4 0x16a2b452825)) (.node (.tip (Replay.readBits 7 0x378680cf1943184f84e)) (.tip (Replay.readBits 7 0x3f07d8f21d43685d07a)) (.tip (Replay.readBits 7 0x3f07d8f21d43685d07a)) (.tip (Replay.readBits 7 0x3f07d8f21d43685d07a)))) (.node (.tip (Replay.readBits 7 0x4a0540380600a413024)) (.tip (Replay.readBits 4 0x1da1c43684d)) (.tip (Replay.readBits 4 0x1fa2f45a83d)) (.tip 0x800000000)) (.node (.tip (Replay.readBits 4 0xfe1041f83b)) (.tip (Replay.readBits 4 0x1ee1fc3b857)) (.tip (Replay.readBits 3 0x3646b8d5)) (.tip (Replay.readBits 2 0x3095ff))) (.node (.tip (Replay.readBits 8 0x2983303605c0a01342500c)) (.node (.tip (Replay.readBits 5 0xf10fa1b43584c)) (.tip (Replay.readBits 4 0x19a2b44888d)) (.tip (Replay.readBits 4 0x19a2b44888d)) (.tip (Replay.readBits 4 0x19a2b44888d))) (.node (.tip 0x40450000000040000000400000050) (.tip (Replay.readBits 3 0x39c71863)) (.tip (Replay.readBits 3 0x39c71863)) (.tip (Replay.readBits 3 0x39c71863))) (.node (.tip (Replay.readBits 9 0x1401802003f8410700c017820)) (.tip (Replay.readBits 4 0x19a2b44888d)) (.tip (Replay.readBits 4 0x19a2b44888d)) (.tip (Replay.readBits 4 0x19a2b44888d)))))) (.node (.node (.node (.node (.tip (Replay.readBits 1 0xd1)) (.tip (Replay.readBits 8 0x2801fc3884107c0f01c020)) (.tip 0x10000) (.tip 0x10000)) (.node (.tip (Replay.readBits 3 0x1c42884d)) (.tip 0x2000220000000000000020000) (.tip 0x2000220000000000000020000) (.tip 0x2000220000000000000020000)) (.tip (Replay.readBits 4 0x1aa2644a815)) (.tip (Replay.readBits 4 0x1e23bc678af))) (.node (.node (.tip (Replay.readBits 10 0xb00f11ba354400610b015c28020)) (.tip (Replay.readBits 4 0x13616c0e81b)) (.tip (Replay.readBits 4 0x13616c0e81b)) (.tip (Replay.readBits 4 0x13616c0e81b))) (.tip (Replay.readBits 4 0x1be1fc2f84f)) (.tip (Replay.readBits 4 0x1762dc5a8b3)) (.tip (Replay.readBits 3 0x4047e8f1))) (.node (.node (.tip (Replay.readBits 3 0x1c41882f)) (.tip 0x20002800000020000) (.tip 0x20002800000020000) (.tip 0x20002800000020000)) (.tip (Replay.readBits 8 0x2e03c0400710dc1b028030)) (.tip (Replay.readBits 7 0x3a0680c918c31044048)) (.node (.tip (Replay.readBits 8 0x2502a01c0350600b414826)) (.tip (Replay.readBits 4 0x1a83302a04c)) (.tip (Replay.readBits 4 0x1a83302a04c)) (.tip (Replay.readBits 4 0x1a83302a04c)))) (.node (.tip (Replay.readBits 8 0x2803004004107c0e018020)) (.tip (Replay.readBits 2 0xbe919)) (.tip (Replay.readBits 3 0x3746d8d5)) (.tip (Replay.readBits 2 0x35869d)))) (.node (.node (.tip (Replay.readBits 7 0x4304604c05807006804)) (.tip (Replay.readBits 4 0xfe1dc2f857)) (.node (.tip (Replay.readBits 9 0x1702023c06e8d51001fc28030)) (.tip (Replay.readBits 3 0x2e44c897)) (.tip (Replay.readBits 3 0x2e44c897)) (.tip (Replay.readBits 3 0x2e44c897))) (.tip (Replay.readBits 3 0x3f47a875))) (.node (.node (.tip 0x2000000000000000200000000) (.tip 0x2000000000000000200020000) (.tip 0x2000000000000000200020000) (.tip 0x2000000000000000200020000)) (.node (.tip (Replay.readBits 7 0x4a0540680700dc17829)) (.tip (Replay.readBits 8 0x2c41c8350660c818c21022)) (.tip (Replay.readBits 8 0x2c41c8350660c818c21022)) (.tip (Replay.readBits 8 0x2c41c8350660c818c21022))) (.tip (Replay.readBits 3 0x3045c8b7)) (.tip (Replay.readBits 4 0x1822643c841))) (.node (.tip 0x28280000000000000) (.tip (Replay.readBits 2 0xb894d)) (.node (.tip (Replay.readBits 4 0x1b01c434829)) (.tip (Replay.readBits 4 0x1fe3bc6f8cf)) (.tip (Replay.readBits 4 0x1fe3bc6f8cf)) (.tip (Replay.readBits 4 0x1fe3bc6f8cf))) (.tip (Replay.readBits 1 0x212))) (.node (.tip 0x2002200000000000000020) (.tip (Replay.readBits 2 0xbf941)) (.tip (Replay.readBits 3 0x37c6d8cf)) (.tip (Replay.readBits 3 0x1cbb8ca67)))) (.node (.node (.node (.tip 0x2000000000000) (.tip (Replay.readBits 3 0x24418811)) (.tip (Replay.readBits 3 0x24418811)) (.tip (Replay.readBits 3 0x24418811))) (.tip (Replay.readBits 3 0x1e42c849)) (.node (.tip (Replay.readBits 2 0x5089f)) (.tip (Replay.readBits 4 0x1ba2f44e89b)) (.tip (Replay.readBits 4 0x1ba2f44e89b)) (.tip (Replay.readBits 4 0x1ba2f44e89b))) (.tip (Replay.readBits 3 0x4047a8e9))) (.node (.tip 0x828000000080) (.tip (Replay.readBits 4 0x1d21a424829)) (.tip (Replay.readBits 4 0x1fa3045e8bb)) (.tip (Replay.readBits 6 0x668c918213424841))) (.node (.tip (Replay.readBits 4 0xfa1041e83b)) (.node (.tip (Replay.readBits 4 0x1bc3404704e)) (.tip (Replay.readBits 4 0x1ea1f43a835)) (.tip (Replay.readBits 4 0x1ea1f43a835)) (.tip (Replay.readBits 4 0x1ea1f43a835))) (.node (.tip (Replay.readBits 6 0x6e0d01943104604c)) (.tip (Replay.readBits 4 0x1ee37c6b897)) (.tip (Replay.readBits 4 0x1ee37c6b897)) (.tip (Replay.readBits 4 0x1ee37c6b897))) (.tip (Replay.readBits 3 0x88851022))) (.node (.tip (Replay.readBits 2 0xa4919)) (.tip (Replay.readBits 4 0x1021f438861)) (.tip (Replay.readBits 3 0x4046f8d1)) (.node (.tip (Replay.readBits 9 0x12c1581b01e0350600b41480c)) (.tip (Replay.readBits 4 0x1021f438861)) (.tip (Replay.readBits 4 0x1021f438861)) (.tip (Replay.readBits 4 0x1021f438861))))) (.node (.node (.tip (Replay.readBits 3 0x25c0f817)) (.tip (Replay.readBits 4 0xfa1742a81d)) (.tip (Replay.readBits 4 0x16e2bc53827)) (.tip (Replay.readBits 7 0x4007e8f41d83705e07c))) (.node (.tip (Replay.readBits 2 0x94919)) (.node (.tip (Replay.readBits 3 0x3c45784e)) (.tip (Replay.readBits 4 0x1da1b42682d)) (.tip (Replay.readBits 4 0x1da1b42682d)) (.tip (Replay.readBits 4 0x1da1b42682d))) (.tip (Replay.readBits 4 0x1822fc5b89f)) (.tip (Replay.readBits 2 0x5602c))) (.node (.tip 0x28000800080000000) (.tip (Replay.readBits 3 0x1e434839)) (.tip (Replay.readBits 3 0x3646b859)) (.tip (Replay.readBits 2 0x31b623))) (.node (.tip (Replay.readBits 2 0xa6949)) (.node (.tip (Replay.readBits 1 0x8f)) (.tip (Replay.readBits 4 0x14224447811)) (.tip (Replay.readBits 4 0x14224447811)) (.tip (Replay.readBits 4 0x14224447811))) (.tip (Replay.readBits 3 0x3c4748a9)) (.node (.tip (Replay.readBits 9 0x1701e02003f8710d01401802f)) (.tip (Replay.readBits 4 0x14224447811)) (.tip (Replay.readBits 4 0x14224447811)) (.tip (Replay.readBits 4 0x14224447811)))))) (.node (.node (.node (.node (.tip 0x2000200020) (.tip 0x2000200028) (.tip 0x2000200028) (.tip 0x2000200028)) (.node (.tip (Replay.readBits 3 0x1ec2e85b)) (.tip 0x20002000200000000000000020000) (.tip 0x20002000200000000000000020000) (.tip 0x20002000200000000000000020000)) (.node (.tip (Replay.readBits 7 0x3545e0b816a2c852034)) (.tip (Replay.readBits 4 0x1ea3545a895)) (.tip (Replay.readBits 4 0x1ea3545a895)) (.tip (Replay.readBits 4 0x1ea3545a895))) (.tip (Replay.readBits 7 0x3f8778ea1cc3385706e))) (.node (.node (.tip (Replay.readBits 2 0x4e81d)) (.tip (Replay.readBits 4 0x13a26c0e81b)) (.tip (Replay.readBits 4 0x13a26c0e81b)) (.tip (Replay.readBits 4 0x13a26c0e81b))) (.tip (Replay.readBits 8 0x2c02003085e0b816028020)) (.tip (Replay.readBits 7 0x3d05e0b816a2904a034)) (.tip (Replay.readBits 2 0x808c1))) (.node (.node (.tip 0x20002020000000000) (.tip 0x20000000000000002200000020000) (.tip 0x20000000000000002200000020000) (.tip 0x20000000000000002200000020000)) (.tip (Replay.readBits 8 0x2e02003886e0d81a028030)) (.tip (Replay.readBits 3 0x3a46c8c9)) (.tip (Replay.readBits 4 0x1f83503e054))) (.node (.tip (Replay.readBits 8 0x2803002083e0780e018020)) (.tip (Replay.readBits 2 0xbe955)) (.tip (Replay.readBits 3 0x3746a8cd)) (.tip (Replay.readBits 2 0x36c6c5)))) (.node (.node (.node (.tip 0x800080008000) (.tip 0x800080028000) (.tip 0x800080028000) (.tip 0x800080028000)) (.tip 0x2a002000000000000000000) (.tip (Replay.readBits 3 0x3645c899)) (.tip (Replay.readBits 3 0x3fc7b8b7))) (.node (.tip 0x222000000020) (.tip (Replay.readBits 8 0x2cc3983b06e0d019c23026)) (.tip (Replay.readBits 3 0x3045c8b5)) (.tip (Replay.readBits 5 0xd519a2642a84d))) (.node (.tip 0x20280020000000000) (.tip (Replay.readBits 2 0xb8961)) (.node (.tip (Replay.readBits 3 0x3c4688c9)) (.tip (Replay.readBits 4 0x1a233464891)) (.tip (Replay.readBits 4 0x1a233464891)) (.tip (Replay.readBits 4 0x1a233464891))) (.tip (Replay.readBits 2 0x2ca581))) (.node (.tip 0x8082800000000000000000) (.tip (Replay.readBits 2 0xbf97d)) (.tip (Replay.readBits 3 0x37c6b89f)) (.node (.tip (Replay.readBits 10 0xbc0800fe1f43c8680920e01b835)) (.tip (Replay.readBits 3 0x1d1397a6b)) (.tip (Replay.readBits 3 0x1d1397a6b)) (.tip (Replay.readBits 3 0x1d1397a6b))))) (.node (.node (.node (.tip (Replay.readBits 4 0x1e23b43e86d)) (.tip 0x20000000200020) (.tip 0x20000000200020) (.tip 0x20000000200020)) (.tip 0x282020000000000000000000) (.node (.tip (Replay.readBits 2 0x50899)) (.tip (Replay.readBits 4 0x1822844e891)) (.tip (Replay.readBits 4 0x1822844e891)) (.tip (Replay.readBits 4 0x1822844e891))) (.tip (Replay.readBits 6 0x800f61d03605c078))) (.node (.tip 0x80000000000080028000000000) (.tip (Replay.readBits 4 0xfa1c43686b)) (.tip (Replay.readBits 4 0x1822f45a89d)) (.tip (Replay.readBits 5 0xd71821e42b841))) (.node (.tip (Replay.readBits 4 0xfa1041e81d)) (.tip (Replay.readBits 4 0xfe1e43b837)) (.tip (Replay.readBits 7 0x3d86c0d71a43184b056)) (.tip (Replay.readBits 2 0x2f35d3))) (.node (.tip (Replay.readBits 2 0xa4937)) (.tip (Replay.readBits 4 0x1021e438841)) (.tip (Replay.readBits 6 0x800dc1b034050060)) (.node (.tip (Replay.readBits 8 0x2e22702e03c0400740a00c)) (.tip (Replay.readBits 4 0x1021e438841)) (.tip (Replay.readBits 4 0x1021e438841)) (.tip (Replay.readBits 4 0x1021e438841))))) (.node (.node (.tip (Replay.readBits 3 0x25c1b817)) (.tip (Replay.readBits 8 0x2b83703005d0b41502601c)) (.node (.tip (Replay.readBits 8 0x2e23f04007d0e81b02e03c)) (.tip (Replay.readBits 7 0x3a05c0a914c29044028)) (.tip (Replay.readBits 7 0x3a05c0a914c29044028)) (.tip (Replay.readBits 7 0x3a05c0a914c29044028))) (.node (.tip (Replay.readBits 4 0x1682844a814)) (.tip (Replay.readBits 7 0x4007f8fa1ec3785f07e)) (.tip (Replay.readBits 7 0x4007f8fa1ec3785f07e)) (.tip (Replay.readBits 7 0x4007f8fa1ec3785f07e)))) (.node (.node (.tip (Replay.readBits 12 0x26a300560a81001041e03805e0b414824)) (.tip (Replay.readBits 8 0x2582b01e03005a0a81200c)) (.tip (Replay.readBits 8 0x2582b01e03005a0a81200c)) (.tip (Replay.readBits 8 0x2582b01e03005a0a81200c))) (.tip (Replay.readBits 4 0x1de1fc3886f)) (.tip (Replay.readBits 4 0x1fe2fc5b83f)) (.tip (Replay.readBits 2 0x5a034))) (.node (.tip (Replay.readBits 4 0x17e1fc2083f)) (.node (.tip (Replay.readBits 3 0x36030851)) (.tip (Replay.readBits 2 0xbc971)) (.tip (Replay.readBits 2 0xbc971)) (.tip (Replay.readBits 2 0xbc971))) (.tip (Replay.readBits 3 0x3646a8c9)) (.tip (Replay.readBits 2 0x326639))) (.node (.tip (Replay.readBits 8 0x29c3382f05009e1282300e)) (.node (.tip (Replay.readBits 1 0x8d)) (.tip (Replay.readBits 4 0x14224446811)) (.tip (Replay.readBits 4 0x14224446811)) (.tip (Replay.readBits 4 0x14224446811))) (.tip (Replay.readBits 3 0x3a454869)) (.node (.tip (Replay.readBits 6 0x648b81402644b094)) (.tip (Replay.readBits 4 0x14224446811)) (.tip (Replay.readBits 4 0x14224446811)) (.tip (Replay.readBits 4 0x14224446811)))))) (.node (.node (.node (.node (.tip 0x8000800080) (.tip 0x8000800088) (.tip 0x8000800088) (.tip 0x8000800088)) (.tip (Replay.readBits 8 0x2a83503a05c0b015429044)) (.tip (Replay.readBits 4 0x16e27c4b817)) (.tip (Replay.readBits 4 0x1e23bc76871))) (.node (.tip (Replay.readBits 8 0x23c2782f03e04007c0b00e)) (.tip (Replay.readBits 2 0xb0949)) (.node (.tip (Replay.readBits 3 0x3704604c)) (.tip (Replay.readBits 4 0x1722dc4b837)) (.tip (Replay.readBits 4 0x1722dc4b837)) (.tip (Replay.readBits 4 0x1722dc4b837))) (.node (.tip (Replay.readBits 7 0x4007a0d81702a43c070)) (.tip (Replay.readBits 5 0xd712e1e42b817)) (.tip (Replay.readBits 5 0xd712e1e42b817)) (.tip (Replay.readBits 5 0xd712e1e42b817)))) (.node (.node (.tip (Replay.readBits 7 0x4a0540680700b414824)) (.tip 0x800000000000000a8000000000000) (.tip 0x800000000000000a8000000000000) (.tip 0x800000000000000a8000000000000)) (.tip (Replay.readBits 2 0xb891f)) (.tip (Replay.readBits 7 0x370680cd1943104604c)) (.tip (Replay.readBits 2 0x29f52b))) (.node (.tip (Replay.readBits 2 0xa0929)) (.tip (Replay.readBits 4 0xfe1ec2f83f)) (.tip (Replay.readBits 3 0x3f46e8cd)) (.tip (Replay.readBits 3 0x1bbb6ca5b)))) (.node (.node (.node (.tip 0xa000) (.tip (Replay.readBits 4 0x1220440780d)) (.tip (Replay.readBits 4 0x1220440780d)) (.tip (Replay.readBits 4 0x1220440780d))) (.tip 0x2028000000000000000000000) (.node (.tip (Replay.readBits 4 0x1b42e84f09c)) (.tip (Replay.readBits 4 0x17627c4d81b)) (.tip (Replay.readBits 4 0x17627c4d81b)) (.tip (Replay.readBits 4 0x17627c4d81b))) (.tip (Replay.readBits 3 0x3dc5b877))) (.node (.tip 0x20000000000020022000000000) (.tip 0x220000002000000020000000000) (.node (.tip (Replay.readBits 4 0x1b81f43886d)) (.tip (Replay.readBits 3 0x3045c899)) (.tip (Replay.readBits 3 0x3045c899)) (.tip (Replay.readBits 3 0x3045c899))) (.tip (Replay.readBits 5 0xf11ae26438857))) (.node (.tip 0x20220000000000000) (.tip (Replay.readBits 4 0xfa1d439835)) (.node (.tip (Replay.readBits 2 0x397a6b)) (.tip (Replay.readBits 4 0x1e234464891)) (.tip (Replay.readBits 4 0x1e234464891)) (.tip (Replay.readBits 4 0x1e234464891))) (.tip (Replay.readBits 3 0x16a2c9a1d))) (.node (.tip (Replay.readBits 7 0x520640680b014024844)) (.tip (Replay.readBits 4 0x1021fc3c871)) (.tip (Replay.readBits 3 0x37c6785f)) (.node (.tip (Replay.readBits 6 0x800dc1b03404c860)) (.tip (Replay.readBits 2 0x3b6759)) (.tip (Replay.readBits 2 0x3b6759)) (.tip (Replay.readBits 2 0x3b6759))))) (.node (.node (.tip (Replay.readBits 3 0x2542a815)) (.tip 0x2202000000000000020000000) (.node (.tip (Replay.readBits 2 0x578a9)) (.tip (Replay.readBits 3 0x30450891)) (.tip (Replay.readBits 3 0x30450891)) (.tip (Replay.readBits 3 0x30450891))) (.tip (Replay.readBits 6 0x800f61e83a06c078))) (.node (.tip (Replay.readBits 2 0x93903)) (.tip (Replay.readBits 4 0xfa1c43684d)) (.tip (Replay.readBits 4 0x1822f45683d)) (.tip (Replay.readBits 4 0x1921e430849))) (.node (.tip (Replay.readBits 4 0xfa0f41681d)) (.tip (Replay.readBits 4 0xfe1dc39837)) (.tip (Replay.readBits 3 0x37c6c8d7)) (.tip (Replay.readBits 2 0x2fe5e9))) (.node (.tip (Replay.readBits 7 0x5286506a0b413025842)) (.tip (Replay.readBits 2 0xc0903)) (.tip (Replay.readBits 6 0x6f0dc1b034050060)) (.node (.tip (Replay.readBits 12 0x1fc3c04007f0ec1c4370680bc1401f030)) (.tip (Replay.readBits 2 0xc0903)) (.tip (Replay.readBits 2 0xc0903)) (.tip (Replay.readBits 2 0xc0903))))) (.node (.node (.tip (Replay.readBits 6 0x8c0980b00e010014)) (.tip (Replay.readBits 4 0xfe1842f857)) (.node (.tip (Replay.readBits 2 0x608ad)) (.tip (Replay.readBits 3 0x30457891)) (.tip (Replay.readBits 3 0x30457891)) (.tip (Replay.readBits 3 0x30457891))) (.tip (Replay.readBits 3 0x4047f8f1))) (.node (.tip 0x8000000000000000888000000000) (.tip (Replay.readBits 4 0xfe1bc2782f)) (.node (.tip (Replay.readBits 1 0xd3)) (.tip (Replay.readBits 3 0x38c62883)) (.tip (Replay.readBits 3 0x38c62883)) (.tip (Replay.readBits 3 0x38c62883))) (.tip (Replay.readBits 2 0x6604c))) (.node (.tip 0x2a200000000000000) (.tip (Replay.readBits 4 0xfe1f43d83b)) (.tip (Replay.readBits 2 0x6c8c9)) (.tip (Replay.readBits 2 0x33064d))) (.node (.tip (Replay.readBits 2 0xa7919)) (.node (.tip (Replay.readBits 2 0x68889)) (.tip (Replay.readBits 3 0x24444811)) (.tip (Replay.readBits 3 0x24444811)) (.tip (Replay.readBits 3 0x24444811))) (.tip (Replay.readBits 4 0x1fa3c47686d)) (.node (.tip (Replay.readBits 7 0x4a0540710920e014824)) (.tip (Replay.readBits 3 0x24444811)) (.tip (Replay.readBits 3 0x24444811)) (.tip (Replay.readBits 3 0x24444811))))))) (.node (.node (.node (.node (.node (.tip (Replay.readBits 3 0x37c6e8db)) (.tip (Replay.readBits 14 0xa60cc0f61b02e04d0921081d0220420780e006)) (.tip (Replay.readBits 1 0x9a)) (.tip (Replay.readBits 1 0x9a))) (.node (.tip (Replay.readBits 3 0x1c42884f)) (.tip 0x2000280000000000000020000) (.tip 0x2000280000000000000020000) (.tip 0x2000280000000000000020000)) (.tip (Replay.readBits 4 0x16a2744c895)) (.node (.tip (Replay.readBits 6 0x2df59313c2700f01c)) (.tip (Replay.readBits 4 0x1fa3b45686d)) (.tip (Replay.readBits 4 0x1fa3b45686d)) (.tip (Replay.readBits 4 0x1fa3b45686d)))) (.node (.tip (Replay.readBits 2 0x8c911)) (.tip (Replay.readBits 4 0xfe17c2b84f)) (.node (.tip (Replay.readBits 3 0x2f45d8b3)) (.tip (Replay.readBits 3 0x30454891)) (.tip (Replay.readBits 3 0x30454891)) (.tip (Replay.readBits 3 0x30454891))) (.tip (Replay.readBits 3 0x4047e8f1))) (.node (.tip (Replay.readBits 2 0x97929)) (.tip (Replay.readBits 4 0x1e22043886d)) (.tip (Replay.readBits 4 0x1d236464849)) (.tip (Replay.readBits 2 0x7e07c))) (.node (.tip (Replay.readBits 4 0x1021041c821)) (.tip (Replay.readBits 8 0x2f83f04007d0f41d02e03c)) (.tip (Replay.readBits 3 0x36464859)) (.tip (Replay.readBits 2 0x345677)))) (.node (.node (.node (.tip 0x200020002000) (.tip 0x200020022000) (.tip 0x200020022000) (.tip 0x200020022000)) (.tip 0x800000008000800000000000800000) (.tip (Replay.readBits 4 0x1b235c4c897)) (.tip (Replay.readBits 7 0x400788ee1d83a068070))) (.node (.node (.tip 0x20000000220000000) (.tip 0x20000000220020000) (.tip 0x20000000220020000) (.tip 0x20000000220020000)) (.node (.tip (Replay.readBits 2 0x39867)) (.tip (Replay.readBits 4 0x1c61ac33863)) (.tip (Replay.readBits 4 0x1c61ac33863)) (.tip (Replay.readBits 4 0x1c61ac33863))) (.tip (Replay.readBits 7 0x2f85c0b71642984b036)) (.tip (Replay.readBits 5 0xc918226424841))) (.node (.node (.tip (Replay.readBits 2 0x3a1a73)) (.tip (Replay.readBits 2 0x9a929)) (.tip (Replay.readBits 2 0x9a929)) (.tip (Replay.readBits 2 0x9a929))) (.tip (Replay.readBits 2 0xb8937)) (.tip (Replay.readBits 7 0x3b8680cf1943184704e)) (.tip (Replay.readBits 3 0x155aa0a0b))) (.node (.tip 0x20000022200000000000000000) (.tip (Replay.readBits 8 0x2fc3f84007f0f41d83705e)) (.node (.tip (Replay.readBits 7 0x460308580ae0dc14814)) (.tip (Replay.readBits 4 0x1fa3746a85d)) (.tip (Replay.readBits 4 0x1fa3746a85d)) (.tip (Replay.readBits 4 0x1fa3746a85d))) (.tip (Replay.readBits 3 0x99873066)))) (.node (.node (.node (.tip 0x200000000000200000000) (.tip (Replay.readBits 4 0x12214410811)) (.tip (Replay.readBits 4 0x12214410811)) (.tip (Replay.readBits 4 0x12214410811))) (.tip (Replay.readBits 3 0x1e42c855)) (.node (.tip (Replay.readBits 3 0x3745e89d)) (.tip (Replay.readBits 4 0x13a26c4a88d)) (.tip (Replay.readBits 4 0x13a26c4a88d)) (.tip (Replay.readBits 4 0x13a26c4a88d))) (.node (.tip (Replay.readBits 2 0x6c048)) (.tip (Replay.readBits 3 0x3dc7a879)) (.tip (Replay.readBits 3 0x3dc7a879)) (.tip (Replay.readBits 3 0x3dc7a879)))) (.node (.tip (Replay.readBits 2 0x92903)) (.tip (Replay.readBits 4 0x1d21c434849)) (.node (.tip (Replay.readBits 1 0xcb)) (.tip (Replay.readBits 4 0x1f62f45d89b)) (.tip (Replay.readBits 4 0x1f62f45d89b)) (.tip (Replay.readBits 4 0x1f62f45d89b))) (.tip (Replay.readBits 5 0xd716e1842b837))) (.node (.tip (Replay.readBits 3 0x2e420839)) (.tip (Replay.readBits 4 0xfa1d432835)) (.tip (Replay.readBits 7 0x3d06e0d81aa34862054)) (.tip (Replay.readBits 2 0x2df5ab))) (.node (.tip (Replay.readBits 8 0x290320340580a012423044)) (.tip (Replay.readBits 4 0x1021fc30841)) (.tip (Replay.readBits 3 0x37c6e8d1)) (.node (.tip (Replay.readBits 8 0x2502a03403806e0c017829)) (.tip (Replay.readBits 1 0x7a9)) (.tip (Replay.readBits 1 0x7a9)) (.tip (Replay.readBits 1 0x7a9))))) (.node (.node (.tip 0x80800080) (.tip (Replay.readBits 4 0xfa1742a84d)) (.node (.tip (Replay.readBits 4 0x1d032446848)) (.tip (Replay.readBits 6 0x720b415829451024)) (.tip (Replay.readBits 6 0x720b415829451024)) (.tip (Replay.readBits 6 0x720b415829451024))) (.tip (Replay.readBits 4 0x1fa3d4768bd))) (.node (.tip (Replay.readBits 7 0x4a0340380600a413024)) (.node (.tip (Replay.readBits 4 0x1fa3c07686d)) (.tip (Replay.readBits 4 0x1da1c43682d)) (.tip (Replay.readBits 4 0x1da1c43682d)) (.tip (Replay.readBits 4 0x1da1c43682d))) (.tip (Replay.readBits 7 0x3f05e8ba1682b04e03c)) (.tip (Replay.readBits 1 0xa3))) (.node (.tip 0x28080800000000000) (.tip (Replay.readBits 4 0x1ee1fc3b837)) (.tip (Replay.readBits 2 0x6c8d7)) (.tip (Replay.readBits 2 0x31160f))) (.node (.tip (Replay.readBits 8 0x2983302e05009a1282200c)) (.node (.tip (Replay.readBits 3 0x33c5788f)) (.tip (Replay.readBits 4 0x19e27c4888f)) (.tip (Replay.readBits 4 0x19e27c4888f)) (.tip (Replay.readBits 4 0x19e27c4888f))) (.node (.tip (Replay.readBits 7 0x4a0788e90700c014826)) (.tip (Replay.readBits 3 0x3ac71863)) (.tip (Replay.readBits 3 0x3ac71863)) (.tip (Replay.readBits 3 0x3ac71863))) (.node (.tip (Replay.readBits 5 0xdf19e2e84f09c)) (.tip (Replay.readBits 4 0x19e27c4888f)) (.tip (Replay.readBits 4 0x19e27c4888f)) (.tip (Replay.readBits 4 0x19e27c4888f)))))) (.node (.node (.node (.node (.tip (Replay.readBits 2 0x788d1)) (.tip (Replay.readBits 6 0x800ff1b836067860)) (.tip (Replay.readBits 1 0x90)) (.tip (Replay.readBits 1 0x90))) (.node (.tip 0x2000202000000000000000000) (.tip 0x20000000220000000000000020000) (.tip 0x20000000220000000000000020000) (.tip 0x20000000220000000000000020000)) (.tip (Replay.readBits 4 0x1aa2d44a815)) (.tip (Replay.readBits 4 0x1e23bc5786f))) (.node (.node (.tip 0x800000080000000) (.tip (Replay.readBits 4 0x1360ec0f81b)) (.tip (Replay.readBits 4 0x1360ec0f81b)) (.tip (Replay.readBits 4 0x1360ec0f81b))) (.tip (Replay.readBits 3 0x37c3085f)) (.tip (Replay.readBits 4 0x1762dc59833)) (.tip (Replay.readBits 3 0x4047e8c1))) (.node (.node (.tip 0x2220000000000) (.tip 0x20000000000000002800000020000) (.tip 0x20000000000000002800000020000) (.tip 0x20000000000000002800000020000)) (.tip (Replay.readBits 8 0x2e03c03886e0d81a028030)) (.node (.tip (Replay.readBits 4 0x1b03244c861)) (.tip (Replay.readBits 7 0x360680c918c31044048)) (.tip (Replay.readBits 7 0x360680c918c31044048)) (.tip (Replay.readBits 7 0x360680c918c31044048))) (.node (.tip (Replay.readBits 7 0x4402804f05e0a41000c)) (.tip (Replay.readBits 4 0x1e03303804c)) (.tip (Replay.readBits 4 0x1e03303804c)) (.tip (Replay.readBits 4 0x1e03303804c)))) (.node (.tip (Replay.readBits 8 0x2803004004107c0f018020)) (.tip (Replay.readBits 2 0xbe941)) (.tip (Replay.readBits 3 0x3746d8cd)) (.tip (Replay.readBits 2 0x35969f)))) (.node (.node (.node (.tip (Replay.readBits 2 0x4680d)) (.tip (Replay.readBits 4 0x1222340880d)) (.tip (Replay.readBits 4 0x1222340880d)) (.tip (Replay.readBits 4 0x1222340880d))) (.node (.tip (Replay.readBits 6 0x6c0d018c31044048)) (.tip (Replay.readBits 4 0x1be35c2f857)) (.tip (Replay.readBits 4 0x1be35c2f857)) (.tip (Replay.readBits 4 0x1be35c2f857))) (.node (.tip (Replay.readBits 8 0x25c2b83f87106e0bc1300e)) (.tip (Replay.readBits 3 0x2644a889)) (.tip (Replay.readBits 3 0x2644a889)) (.tip (Replay.readBits 3 0x2644a889))) (.tip (Replay.readBits 3 0x3d46a8b5))) (.node (.node (.tip 0x2000000020000000200000000) (.tip 0x2000000020000000200020000) (.tip 0x2000000020000000200020000) (.tip 0x2000000020000000200020000)) (.tip (Replay.readBits 2 0xb1903)) (.tip (Replay.readBits 3 0x2e45b8a9)) (.tip (Replay.readBits 5 0xcd19226426849))) (.node (.node (.tip (Replay.readBits 4 0x1b03404c848)) (.tip (Replay.readBits 4 0xfe1dc1f837)) (.tip (Replay.readBits 4 0xfe1dc1f837)) (.tip (Replay.readBits 4 0xfe1dc1f837))) (.tip (Replay.readBits 2 0xb894f)) (.node (.tip (Replay.readBits 2 0x688cd)) (.tip (Replay.readBits 4 0x1a233c66891)) (.tip (Replay.readBits 4 0x1a233c66891)) (.tip (Replay.readBits 4 0x1a233c66891))) (.tip (Replay.readBits 3 0x15fab4a13))) (.node (.tip 0x2020200000000000000020) (.tip (Replay.readBits 2 0xbf949)) (.tip (Replay.readBits 3 0x3fc6f8db)) (.tip (Replay.readBits 3 0x9a87506a)))) (.node (.node (.node (.tip (Replay.readBits 2 0x68851)) (.tip (Replay.readBits 4 0x1a224428811)) (.tip (Replay.readBits 4 0x1a224428811)) (.tip (Replay.readBits 4 0x1a224428811))) (.node (.tip (Replay.readBits 3 0x1ec2d84b)) (.tip (Replay.readBits 4 0xf61742d81b)) (.tip (Replay.readBits 4 0xf61742d81b)) (.tip (Replay.readBits 4 0xf61742d81b))) (.node (.tip (Replay.readBits 9 0x14e19c1b82f0570a013c2482f)) (.tip (Replay.readBits 4 0x13e26c4b88f)) (.tip (Replay.readBits 4 0x13e26c4b88f)) (.tip (Replay.readBits 4 0x13e26c4b88f))) (.node (.tip (Replay.readBits 8 0x2f83d46e8d515220020835)) (.tip (Replay.readBits 3 0x4047a879)) (.tip (Replay.readBits 3 0x4047a879)) (.tip (Replay.readBits 3 0x4047a879)))) (.node (.tip 0x80000000000000828000000000) (.node (.tip (Replay.readBits 3 0x1ec3584b)) (.tip 0xa808000000000000000000000000) (.tip 0xa808000000000000000000000000) (.tip 0xa808000000000000000000000000)) (.tip (Replay.readBits 4 0x17a2ec5a8ad)) (.tip (Replay.readBits 5 0xc918218424841))) (.node (.tip 0x22020200000000000) (.tip (Replay.readBits 8 0x2e83d03c0750e41902a034)) (.node (.tip (Replay.readBits 9 0x17e1fc2003f8760dc17820837)) (.tip (Replay.readBits 4 0x1ee37c6b857)) (.tip (Replay.readBits 4 0x1ee37c6b857)) (.tip (Replay.readBits 4 0x1ee37c6b857))) (.tip (Replay.readBits 3 0x174adea23))) (.node (.tip (Replay.readBits 2 0xa4929)) (.tip (Replay.readBits 4 0x1021f438841)) (.tip (Replay.readBits 3 0x37c68861)) (.node (.tip (Replay.readBits 7 0x40c3906a0cc19021022)) (.tip (Replay.readBits 4 0x1021f438841)) (.tip (Replay.readBits 4 0x1021f438841)) (.tip (Replay.readBits 4 0x1021f438841))))) (.node (.node (.tip 0x80000000800080) (.tip (Replay.readBits 4 0x1ba1f42e855)) (.node (.tip (Replay.readBits 9 0x13616c1d81f03806e0bc14816)) (.tip (Replay.readBits 6 0x730b615c29c51026)) (.tip (Replay.readBits 6 0x730b615c29c51026)) (.tip (Replay.readBits 6 0x730b615c29c51026))) (.tip (Replay.readBits 7 0x4007e8fa1e83b05e07c))) (.node (.node (.tip 0x40050000000040000a80400000050) (.tip 0x800000000000000a80000000000) (.tip 0x800000000000000a80000000000) (.tip 0x800000000000000a80000000000)) (.tip (Replay.readBits 4 0x1021f43886d)) (.tip (Replay.readBits 4 0x1fe3045f8b7)) (.node (.tip (Replay.readBits 8 0x2522b83703e0600bc1300e)) (.tip (Replay.readBits 4 0x1982b02602c)) (.tip (Replay.readBits 4 0x1982b02602c)) (.tip (Replay.readBits 4 0x1982b02602c)))) (.node (.tip (Replay.readBits 4 0xfe1041f82f)) (.tip (Replay.readBits 8 0x2f02003c8760e81a02c038)) (.tip (Replay.readBits 3 0x3646a8c9)) (.tip (Replay.readBits 2 0x31c625))) (.node (.tip (Replay.readBits 8 0x29c3383705e0a013c2300e)) (.node (.tip (Replay.readBits 3 0x35454848)) (.tip (Replay.readBits 3 0x24447811)) (.tip (Replay.readBits 3 0x24447811)) (.tip (Replay.readBits 3 0x24447811))) (.tip (Replay.readBits 3 0x3c474869)) (.node (.tip (Replay.readBits 8 0x290320340580ae14027849)) (.tip (Replay.readBits 3 0x24447811)) (.tip (Replay.readBits 3 0x24447811)) (.tip (Replay.readBits 3 0x24447811)))))) (.node (.node (.node (.node (.tip 0x200000000000200020) (.tip 0x200000000000200028) (.tip 0x200000000000200028) (.tip 0x200000000000200028)) (.node (.tip (Replay.readBits 13 0x1561ac1d83906a0c81782d0580ae15024816)) (.tip (Replay.readBits 7 0x548690720b415029842)) (.tip (Replay.readBits 7 0x548690720b415029842)) (.tip (Replay.readBits 7 0x548690720b415029842))) (.tip (Replay.readBits 4 0x16e27c4c897)) (.tip (Replay.readBits 7 0x3f8780ef1d43985706e))) (.node (.node (.tip 0x40000040400000450000050) (.tip (Replay.readBits 2 0x8d903)) (.tip (Replay.readBits 2 0x8d903)) (.tip (Replay.readBits 2 0x8d903))) (.tip (Replay.readBits 2 0xb0919)) (.tip (Replay.readBits 7 0x3d05e0b51642904a034)) (.tip (Replay.readBits 2 0x80881))) (.node (.node (.tip (Replay.readBits 3 0x1c418829)) (.tip 0x20002020000020000) (.tip 0x20002020000020000) (.tip 0x20002020000020000)) (.tip (Replay.readBits 2 0xb8911)) (.node (.tip (Replay.readBits 7 0x3f46e0d019a3105684c)) (.tip (Replay.readBits 7 0x3b06e0d019a3104604c)) (.tip (Replay.readBits 7 0x3b06e0d019a3104604c)) (.tip (Replay.readBits 7 0x3b06e0d019a3104604c))) (.tip (Replay.readBits 2 0x102004))) (.node (.tip (Replay.readBits 8 0x2802002083e0780e018020)) (.node (.tip (Replay.readBits 3 0x3a06c048)) (.tip (Replay.readBits 2 0xbe961)) (.tip (Replay.readBits 2 0xbe961)) (.tip (Replay.readBits 2 0xbe961))) (.tip (Replay.readBits 3 0x3f46e8d5)) (.tip (Replay.readBits 2 0x36d6c7)))) (.node (.node (.node (.tip 0x80000000000080008000) (.tip 0x80000000000080028000) (.tip 0x80000000000080028000) (.tip 0x80000000000080028000)) (.tip 0x2a000000000000000000000) (.node (.tip (Replay.readBits 2 0x6d89d)) (.tip (Replay.readBits 4 0x13e2744d81b)) (.tip (Replay.readBits 4 0x13e2744d81b)) (.tip (Replay.readBits 4 0x13e2744d81b))) (.tip (Replay.readBits 3 0x3fc7b877))) (.node (.tip 0x20000000000000222000000000) (.tip 0x20280000002000000000000000000) (.tip (Replay.readBits 3 0x2e45a8a9)) (.tip (Replay.readBits 5 0xd719e2642b84f))) (.node (.tip 0x20280000000000000) (.tip (Replay.readBits 2 0xb8967)) (.node (.tip (Replay.readBits 1 0xe5)) (.tip (Replay.readBits 3 0x34466891)) (.tip (Replay.readBits 3 0x34466891)) (.tip (Replay.readBits 3 0x34466891))) (.tip (Replay.readBits 3 0x8704e01c))) (.node (.tip 0x82800000000000000080) (.node (.tip (Replay.readBits 6 0x770de19e3286304e)) (.tip (Replay.readBits 4 0x1021fc3e879)) (.tip (Replay.readBits 4 0x1021fc3e879)) (.tip (Replay.readBits 4 0x1021fc3e879))) (.tip (Replay.readBits 3 0x37c6b85f)) (.tip (Replay.readBits 2 0x3ab743)))) (.node (.node (.tip 0x2000000000000000200020) (.tip (Replay.readBits 4 0xfa1742d855)) (.node (.tip (Replay.readBits 2 0x608a1)) (.tip (Replay.readBits 3 0x2844e891)) (.tip (Replay.readBits 3 0x2844e891)) (.tip (Replay.readBits 3 0x2844e891))) (.tip (Replay.readBits 6 0x7b0f41d03605c078))) (.node (.tip 0x80000000000000028000000080) (.tip (Replay.readBits 4 0xfa1b43582d)) (.tip (Replay.readBits 4 0x1fa3045e8b5)) (.tip (Replay.readBits 5 0xef1821bc30841))) (.node (.tip (Replay.readBits 4 0x17a1f42083d)) (.tip (Replay.readBits 4 0x1ee1fc3c877)) (.tip (Replay.readBits 7 0x3786c0d71a43184b056)) (.tip (Replay.readBits 2 0x2f45d5))) (.node (.tip (Replay.readBits 2 0xa4941)) (.tip (Replay.readBits 4 0x1021e430841)) (.tip (Replay.readBits 6 0x800de1b034050060)) (.node (.tip (Replay.readBits 6 0x7e8d81a03043005d)) (.tip (Replay.readBits 4 0x1021e430841)) (.tip (Replay.readBits 4 0x1021e430841)) (.tip (Replay.readBits 4 0x1021e430841))))) (.node (.node (.tip (Replay.readBits 3 0x25c2b817)) (.tip (Replay.readBits 2 0xae91b)) (.tip (Replay.readBits 3 0x3b45682d)) (.tip (Replay.readBits 7 0x4007f8fa1ec3b85f07e))) (.node (.tip (Replay.readBits 2 0x96911)) (.tip 0x28000000080000000800000000000) (.tip (Replay.readBits 3 0x3045c841)) (.tip (Replay.readBits 2 0x5b036))) (.node (.tip (Replay.readBits 4 0xfe0fc1d82f)) (.tip (Replay.readBits 4 0xfe1f43d873)) (.tip (Replay.readBits 4 0x1b235464899)) (.tip (Replay.readBits 3 0x19331ba3b))) (.node (.tip (Replay.readBits 8 0x29c3383705e0a013c25046)) (.node (.tip (Replay.readBits 2 0x6888d)) (.tip (Replay.readBits 3 0x24446811)) (.tip (Replay.readBits 3 0x24446811)) (.tip (Replay.readBits 3 0x24446811))) (.tip (Replay.readBits 7 0x3c0748e61c832054068)) (.node (.tip (Replay.readBits 7 0x4a4640680b014024846)) (.tip (Replay.readBits 3 0x24446811)) (.tip (Replay.readBits 3 0x24446811)) (.tip (Replay.readBits 3 0x24446811)))))) (.node (.node (.node (.node (.tip 0x800000000000800080) (.tip 0x800000000000800088) (.tip 0x800000000000800088) (.tip 0x800000000000800088)) (.tip (Replay.readBits 4 0xfa1d42e855)) (.tip (Replay.readBits 4 0x1ae27c4b817)) (.tip (Replay.readBits 3 0x3c4778e9))) (.node (.node (.tip 0x280000000) (.tip 0x280020000) (.tip 0x280020000) (.tip 0x280020000)) (.tip (Replay.readBits 2 0xb0955)) (.node (.tip (Replay.readBits 3 0x3604c848)) (.tip (Replay.readBits 4 0x17e2dc4b837)) (.tip (Replay.readBits 4 0x17e2dc4b837)) (.tip (Replay.readBits 4 0x17e2dc4b837))) (.tip (Replay.readBits 5 0xc915226424829))) (.node (.tip (Replay.readBits 7 0x4c8590720740d819822)) (.tip (Replay.readBits 2 0xb8929)) (.tip (Replay.readBits 7 0x3b06e0d019a3286204c)) (.tip (Replay.readBits 2 0x29f207))) (.node (.tip (Replay.readBits 2 0xa092f)) (.tip (Replay.readBits 8 0x2fc3f84007f0ec1b82f03e)) (.tip (Replay.readBits 3 0x3746689d)) (.tip (Replay.readBits 2 0x3816ef)))) (.node (.node (.node (.tip 0x200008000) (.tip (Replay.readBits 4 0x1220840880f)) (.tip (Replay.readBits 4 0x1220840880f)) (.tip (Replay.readBits 4 0x1220840880f))) (.tip 0x28002000000000000000000) (.node (.tip (Replay.readBits 3 0x2844e895)) (.tip (Replay.readBits 4 0x1b627c4d81b)) (.tip (Replay.readBits 4 0x1b627c4d81b)) (.tip (Replay.readBits 4 0x1b627c4d81b))) (.tip (Replay.readBits 4 0x1fe3dc6b8b7))) (.node (.tip 0x20000000000000022000000020) (.tip (Replay.readBits 4 0xf21c434849)) (.tip (Replay.readBits 3 0x3045c839)) (.tip (Replay.readBits 4 0x1ae2643c857))) (.node (.tip 0x220020000000000) (.tip (Replay.readBits 4 0xfa1e43a855)) (.node (.tip (Replay.readBits 7 0x3b0680cd1943105684c)) (.tip (Replay.readBits 3 0x3c468891)) (.tip (Replay.readBits 3 0x3c468891)) (.tip (Replay.readBits 3 0x3c468891))) (.tip (Replay.readBits 3 0x16aacaa1d))) (.node (.tip (Replay.readBits 7 0x520640680b014024846)) (.node (.tip (Replay.readBits 2 0x31c611)) (.tip (Replay.readBits 4 0x1021fc3c861)) (.tip (Replay.readBits 4 0x1021fc3c861)) (.tip (Replay.readBits 4 0x1021fc3c861))) (.tip (Replay.readBits 3 0x3fc6f89f)) (.node (.tip (Replay.readBits 8 0x2e03c04007f0e21a027830)) (.tip (Replay.readBits 3 0x1db3aba73)) (.tip (Replay.readBits 3 0x1db3aba73)) (.tip (Replay.readBits 3 0x1db3aba73))))) (.node (.node (.tip 0x2000000020000000200020) (.tip (Replay.readBits 4 0x1ba1842e855)) (.node (.tip (Replay.readBits 2 0x608af)) (.tip (Replay.readBits 4 0x1c629451883)) (.tip (Replay.readBits 4 0x1c629451883)) (.tip (Replay.readBits 4 0x1c629451883))) (.tip (Replay.readBits 6 0x800f61e83a06c0b8))) (.node (.tip (Replay.readBits 7 0x4a0540680700c014824)) (.tip (Replay.readBits 4 0xfa1c43682d)) (.tip (Replay.readBits 4 0x1fa3045e89d)) (.tip (Replay.readBits 5 0xf11921e438849))) (.node (.tip (Replay.readBits 4 0x17a1f41e82d)) (.tip (Replay.readBits 4 0xfe1dc33857)) (.tip (Replay.readBits 3 0x3dc6c8d7)) (.tip (Replay.readBits 2 0x2ff5eb))) (.node (.tip (Replay.readBits 2 0xa591b)) (.node (.tip (Replay.readBits 3 0x3244c889)) (.tip (Replay.readBits 4 0x15226448889)) (.tip (Replay.readBits 4 0x15226448889)) (.tip (Replay.readBits 4 0x15226448889))) (.node (.tip (Replay.readBits 8 0x1ee3606b89e1301842f837)) (.tip (Replay.readBits 6 0x800de1b836068060)) (.tip (Replay.readBits 6 0x800de1b836068060)) (.tip (Replay.readBits 6 0x800de1b836068060))) (.node (.tip (Replay.readBits 7 0x3f47a0f11b03245c078)) (.tip (Replay.readBits 4 0x15226448889)) (.tip (Replay.readBits 4 0x15226448889)) (.tip (Replay.readBits 4 0x15226448889))))) (.node (.node (.tip (Replay.readBits 6 0x8c0980b00e010016)) (.tip 0x2808000000000000080000000) (.node (.tip (Replay.readBits 2 0x788ad)) (.tip (Replay.readBits 3 0x3c457891)) (.tip (Replay.readBits 3 0x3c457891)) (.tip (Replay.readBits 3 0x3c457891))) (.tip (Replay.readBits 2 0x808ff))) (.node (.tip 0x8000000000000000880000008000) (.tip (Replay.readBits 4 0x1de1fc3782f)) (.node (.tip (Replay.readBits 3 0x344678cd)) (.tip (Replay.readBits 3 0x38c63883)) (.tip (Replay.readBits 3 0x38c63883)) (.tip (Replay.readBits 3 0x38c63883))) (.tip (Replay.readBits 2 0x6704e))) (.node (.tip (Replay.readBits 4 0x1821041f83d)) (.tip (Replay.readBits 4 0xfa1ec3a83d)) (.tip (Replay.readBits 3 0x36464899)) (.tip (Replay.readBits 2 0x33164f))) (.node (.tip (Replay.readBits 2 0xa7949)) (.node (.tip (Replay.readBits 1 0xa1)) (.tip (Replay.readBits 4 0x1a224444811)) (.tip (Replay.readBits 4 0x1a224444811)) (.tip (Replay.readBits 4 0x1a224444811))) (.tip (Replay.readBits 4 0x1e23b4668ad)) (.node (.tip (Replay.readBits 5 0x14015e2003e838)) (.tip (Replay.readBits 4 0x1a224444811)) (.tip (Replay.readBits 4 0x1a224444811)) (.tip (Replay.readBits 4 0x1a224444811)))))))), 0x10010010001000000010000000000000020200000000000000020000000000000)
set_option maxRecDepth 65536 in
private def state2 : ReplayFast.Store4 × Nat := ((.node (.node (.node (.node (.node (.node (.tip (Replay.readBits 7 0x4985306606c0b813806)) (.tip 0x1000000000000000122400100010000024121000000000000) (.tip 0x4) (.tip 0x4)) (.tip (Replay.readBits 2 0xa794d)) (.node (.tip (Replay.readBits 4 0x16a29414825)) (.tip (Replay.readBits 3 0x28448811)) (.tip (Replay.readBits 3 0x28448811)) (.tip (Replay.readBits 3 0x28448811))) (.tip (Replay.readBits 4 0x1e23b46686d))) (.node (.tip (Replay.readBits 6 0x8c0980b00800b014)) (.node (.tip (Replay.readBits 3 0x165003004)) (.tip (Replay.readBits 4 0x1be1842f857)) (.tip (Replay.readBits 4 0x1be1842f857)) (.tip (Replay.readBits 4 0x1be1842f857))) (.node (.tip (Replay.readBits 2 0x608a9)) (.tip (Replay.readBits 3 0x2b454891)) (.tip (Replay.readBits 3 0x2b454891)) (.tip (Replay.readBits 3 0x2b454891))) (.tip (Replay.readBits 3 0x4047f8c1))) (.node (.node (.tip (Replay.readBits 6 0x7a0f11b03245c078)) (.tip (Replay.readBits 8 0x25c2b83703e0600bc1300e)) (.tip (Replay.readBits 8 0x25c2b83703e0600bc1300e)) (.tip (Replay.readBits 8 0x25c2b83703e0600bc1300e))) (.node (.tip (Replay.readBits 8 0x2e03c03f8710d81a028030)) (.tip (Replay.readBits 4 0x1021fc3886f)) (.tip (Replay.readBits 4 0x1021fc3886f)) (.tip (Replay.readBits 4 0x1021fc3886f))) (.node (.tip (Replay.readBits 2 0x688cf)) (.tip (Replay.readBits 3 0x38c65883)) (.tip (Replay.readBits 3 0x38c65883)) (.tip (Replay.readBits 3 0x38c65883))) (.tip (Replay.readBits 2 0x6a054))) (.node (.tip (Replay.readBits 4 0x1821041f839)) (.node (.tip (Replay.readBits 3 0x3b06e04c)) (.tip (Replay.readBits 4 0xfa1ec3685d)) (.tip (Replay.readBits 4 0xfa1ec3685d)) (.tip (Replay.readBits 4 0xfa1ec3685d))) (.tip (Replay.readBits 2 0x6c899)) (.tip (Replay.readBits 2 0x33a661)))) (.node (.node (.node (.tip 0x800000008000000080) (.tip 0x800000008000000088) (.tip 0x800000008000000088) (.tip 0x800000008000000088)) (.tip (Replay.readBits 2 0xaa941)) (.node (.tip (Replay.readBits 7 0x3d05e0b716a2904a034)) (.tip (Replay.readBits 4 0x1ae2dc4b817)) (.tip (Replay.readBits 4 0x1ae2dc4b817)) (.tip (Replay.readBits 4 0x1ae2dc4b817))) (.tip (Replay.readBits 3 0x3c477871))) (.node (.node (.tip 0x20000000280000000) (.tip 0x20000000280020000) (.tip 0x20000000280020000) (.tip 0x20000000280020000)) (.node (.tip (Replay.readBits 2 0x35865)) (.tip (Replay.readBits 4 0x1c619c32863)) (.tip (Replay.readBits 4 0x1c619c32863)) (.tip (Replay.readBits 4 0x1c619c32863))) (.node (.tip (Replay.readBits 4 0x1aa1f43886d)) (.tip (Replay.readBits 4 0x16e29c4b837)) (.tip (Replay.readBits 4 0x16e29c4b837)) (.tip (Replay.readBits 4 0x16e29c4b837))) (.tip (Replay.readBits 5 0xff1522643f829))) (.node (.node (.tip 0xa8000050000000060000000600000000) (.tip (Replay.readBits 2 0x9991b)) (.tip (Replay.readBits 2 0x9991b)) (.tip (Replay.readBits 2 0x9991b))) (.tip (Replay.readBits 2 0xb892d)) (.tip (Replay.readBits 7 0x3b06e0d019a3286208c)) (.tip (Replay.readBits 3 0x150295a07))) (.node (.node (.tip (Replay.readBits 9 0xff1ec2e05b8ae1502581f836)) (.tip (Replay.readBits 2 0xa0935)) (.tip (Replay.readBits 2 0xa0935)) (.tip (Replay.readBits 2 0xa0935))) (.tip (Replay.readBits 8 0x2fc3f84007f0f41b82f03e)) (.tip (Replay.readBits 3 0x3f46e89d)) (.tip (Replay.readBits 3 0x99072064)))) (.node (.node (.node (.tip 0x200002000) (.tip (Replay.readBits 4 0x1220840880d)) (.tip (Replay.readBits 4 0x1220840880d)) (.tip (Replay.readBits 4 0x1220840880d))) (.node (.tip (Replay.readBits 2 0x6082e)) (.tip 0x2022000000000000000000000) (.tip 0x2022000000000000000000000) (.tip 0x2022000000000000000000000)) (.node (.tip (Replay.readBits 6 0x800f11dc3b074070)) (.tip (Replay.readBits 4 0x1b62ec4d81b)) (.tip (Replay.readBits 4 0x1b62ec4d81b)) (.tip (Replay.readBits 4 0x1b62ec4d81b))) (.node (.tip (Replay.readBits 11 0x3704c08c1001f43085e0b01401c014)) (.tip (Replay.readBits 3 0x4047b8f5)) (.tip (Replay.readBits 3 0x4047b8f5)) (.tip (Replay.readBits 3 0x4047b8f5)))) (.node (.node (.tip (Replay.readBits 4 0x1c82d0560a5)) (.tip (Replay.readBits 4 0x14a0d416825)) (.tip (Replay.readBits 4 0x14a0d416825)) (.tip (Replay.readBits 4 0x14a0d416825))) (.node (.tip (Replay.readBits 4 0x1a01e438869)) (.tip (Replay.readBits 4 0xf21c434829)) (.tip (Replay.readBits 4 0xf21c434829)) (.tip (Replay.readBits 4 0xf21c434829))) (.tip (Replay.readBits 3 0x2e454899)) (.tip (Replay.readBits 4 0x1e226438861))) (.node (.tip 0x20200020000000000) (.node (.tip (Replay.readBits 2 0x3115fb)) (.tip (Replay.readBits 4 0xfa1e43a835)) (.tip (Replay.readBits 4 0xfa1e43a835)) (.tip (Replay.readBits 4 0xfa1e43a835))) (.node (.tip (Replay.readBits 6 0x770d01943184704e)) (.tip (Replay.readBits 4 0x1ea3746a895)) (.tip (Replay.readBits 4 0x1ea3746a895)) (.tip (Replay.readBits 4 0x1ea3746a895))) (.tip (Replay.readBits 3 0x8784f01e))) (.node (.tip (Replay.readBits 7 0x520640680b012423044)) (.tip (Replay.readBits 4 0x1021fc3c841)) (.tip (Replay.readBits 3 0x3fc6f85f)) (.node (.tip (Replay.readBits 7 0x3fc788d81a033c50060)) (.tip (Replay.readBits 2 0x3c076d)) (.tip (Replay.readBits 2 0x3c076d)) (.tip (Replay.readBits 2 0x3c076d))))) (.node (.node (.node (.tip (Replay.readBits 9 0x17c1f82003f87d0e816c2a83c)) (.tip (Replay.readBits 7 0x4504a0540680700a804)) (.tip (Replay.readBits 7 0x4504a0540680700a804)) (.tip (Replay.readBits 7 0x4504a0540680700a804))) (.node (.tip (Replay.readBits 6 0x7f8fd1b634050060)) (.tip (Replay.readBits 4 0xfa1842e84d)) (.tip (Replay.readBits 4 0xfa1842e84d)) (.tip (Replay.readBits 4 0xfa1842e84d))) (.tip (Replay.readBits 4 0x16a2b4548a5)) (.tip (Replay.readBits 4 0x1fa3ec5d87b))) (.node (.tip (Replay.readBits 7 0x4a0540680700c014826)) (.node (.tip (Replay.readBits 4 0xb7d6544e01c)) (.tip (Replay.readBits 4 0x1da1f43886d)) (.tip (Replay.readBits 4 0x1da1f43886d)) (.tip (Replay.readBits 4 0x1da1f43886d))) (.tip (Replay.readBits 4 0x1fa2f45a8ad)) (.tip (Replay.readBits 4 0x1ae1e430857))) (.node (.node (.tip (Replay.readBits 7 0x5206b0c80d01602804f)) (.tip (Replay.readBits 4 0x1021f42083d)) (.tip (Replay.readBits 4 0x1021f42083d)) (.tip (Replay.readBits 4 0x1021f42083d))) (.tip (Replay.readBits 4 0xfe1dc33837)) (.node (.tip (Replay.readBits 4 0x1e23705684c)) (.tip (Replay.readBits 4 0x1fe3dc6f8d7)) (.tip (Replay.readBits 4 0x1fe3dc6f8d7)) (.tip (Replay.readBits 4 0x1fe3dc6f8d7))) (.tip (Replay.readBits 2 0x3075fb))) (.node (.node (.tip (Replay.readBits 6 0x940a80e21241c024)) (.tip 0x200028200000000000000000) (.tip 0x200028200000000000000000) (.tip 0x200028200000000000000000)) (.node (.tip (Replay.readBits 9 0x1711e03205606c0d01602a849)) (.tip (Replay.readBits 4 0x19226448889)) (.tip (Replay.readBits 4 0x19226448889)) (.tip (Replay.readBits 4 0x19226448889))) (.tip (Replay.readBits 6 0x800de1b8360680a0)) (.node (.tip (Replay.readBits 7 0x4007f8fd1b634050060)) (.tip (Replay.readBits 4 0x19226448889)) (.tip (Replay.readBits 4 0x19226448889)) (.tip (Replay.readBits 4 0x19226448889)))))) (.node (.node (.node (.node (.tip (Replay.readBits 1 0xf3)) (.tip (Replay.readBits 5 0x5beb262784e021)) (.tip (Replay.readBits 1 0x62)) (.tip (Replay.readBits 1 0x62))) (.node (.tip 0x222000000000000000000) (.tip 0x20000000280000000000000020000) (.tip 0x20000000280000000000000020000) (.tip 0x20000000280000000000000020000)) (.node (.tip (Replay.readBits 9 0x12c1581c43603c06a0b41480c)) (.tip (Replay.readBits 4 0x1aa2744c895)) (.tip (Replay.readBits 4 0x1aa2744c895)) (.tip (Replay.readBits 4 0x1aa2744c895))) (.tip (Replay.readBits 7 0x3f0780ed1d43905606c))) (.node (.node (.tip (Replay.readBits 7 0x193aca8db1742884e022)) (.tip (Replay.readBits 4 0x13607c0e81b)) (.tip (Replay.readBits 4 0x13607c0e81b)) (.tip (Replay.readBits 4 0x13607c0e81b))) (.tip (Replay.readBits 4 0xfe17c2b81f)) (.node (.tip (Replay.readBits 3 0x3ec5e8bb)) (.tip (Replay.readBits 3 0x3c454891)) (.tip (Replay.readBits 3 0x3c454891)) (.tip (Replay.readBits 3 0x3c454891))) (.tip (Replay.readBits 2 0x808fd))) (.node (.node (.tip 0x2820000000000) (.tip 0x2a00000020000) (.tip 0x2a00000020000) (.tip 0x2a00000020000)) (.tip (Replay.readBits 8 0x2e03c0400710d81a028030)) (.tip (Replay.readBits 7 0x3a06c0d019231844048)) (.tip (Replay.readBits 2 0x7f07e))) (.node (.node (.tip (Replay.readBits 3 0x1c43684c)) (.tip (Replay.readBits 4 0x18220420821)) (.tip (Replay.readBits 4 0x18220420821)) (.tip (Replay.readBits 4 0x18220420821))) (.tip (Replay.readBits 8 0x2f83f04007d0f41d03603c)) (.tip (Replay.readBits 3 0x3644c859)) (.tip (Replay.readBits 2 0x34e689)))) (.node (.node (.node (.tip (Replay.readBits 8 0x1fe2e05405707e0d813817)) (.tip 0x20000000000020022000) (.tip 0x20000000000020022000) (.tip 0x20000000000020022000)) (.node (.tip (Replay.readBits 7 0x4a05403806a0b414826)) (.tip (Replay.readBits 8 0x2ac3583b05e0b015c23016)) (.tip (Replay.readBits 8 0x2ac3583b05e0b015c23016)) (.tip (Replay.readBits 8 0x2ac3583b05e0b015c23016))) (.node (.tip (Replay.readBits 11 0x3c0560800fa1c4340500820b41200c)) (.tip (Replay.readBits 3 0x2644b895)) (.tip (Replay.readBits 3 0x2644b895)) (.tip (Replay.readBits 3 0x2644b895))) (.tip (Replay.readBits 3 0x3f47a8d5))) (.node (.node (.tip (Replay.readBits 6 0x6c0b71321fc3c877)) (.tip 0x2000000000000000220020000) (.tip 0x2000000000000000220020000) (.tip 0x2000000000000000220020000)) (.node (.tip (Replay.readBits 2 0x3986b)) (.tip (Replay.readBits 4 0x1c61cc33863)) (.tip (Replay.readBits 4 0x1c61cc33863)) (.tip (Replay.readBits 4 0x1c61cc33863))) (.tip (Replay.readBits 3 0x2e45b8b5)) (.node (.tip (Replay.readBits 7 0x5f4548800820f81e038)) (.tip (Replay.readBits 5 0xd71822642b841)) (.tip (Replay.readBits 5 0xd71822642b841)) (.tip (Replay.readBits 5 0xd71822642b841)))) (.node (.node (.tip (Replay.readBits 5 0x7171e43a873065)) (.tip (Replay.readBits 2 0x9a92d)) (.tip (Replay.readBits 2 0x9a92d)) (.tip (Replay.readBits 2 0x9a92d))) (.tip (Replay.readBits 2 0xb8941)) (.node (.tip (Replay.readBits 8 0x2903c4640680b015c2802e)) (.tip (Replay.readBits 7 0x378680cf1943184704e)) (.tip (Replay.readBits 7 0x378680cf1943184704e)) (.tip (Replay.readBits 7 0x378680cf1943184704e))) (.tip (Replay.readBits 2 0x2b4555))) (.node (.node (.tip (Replay.readBits 3 0x2a020839)) (.tip 0x22200000000000000020) (.tip 0x22200000000000000020) (.tip 0x22200000000000000020)) (.node (.tip (Replay.readBits 9 0x1480d01602b8550a013c26849)) (.tip (Replay.readBits 2 0xbf911)) (.tip (Replay.readBits 2 0xbf911)) (.tip (Replay.readBits 2 0xbf911))) (.node (.tip (Replay.readBits 5 0xda1822fc5b89c)) (.tip (Replay.readBits 4 0x1fa3746685d)) (.tip (Replay.readBits 4 0x1fa3746685d)) (.tip (Replay.readBits 4 0x1fa3746685d))) (.tip (Replay.readBits 2 0x396719)))) (.node (.node (.node (.tip 0x200000002000000000000) (.tip (Replay.readBits 4 0x12214418811)) (.tip (Replay.readBits 4 0x12214418811)) (.tip (Replay.readBits 4 0x12214418811))) (.node (.tip (Replay.readBits 2 0x7f84e)) (.tip 0x2020002000000000000000000) (.tip 0x2020002000000000000000000) (.tip 0x2020002000000000000000000)) (.node (.tip (Replay.readBits 2 0x60869)) (.tip (Replay.readBits 4 0x17a2744d895)) (.tip (Replay.readBits 4 0x17a2744d895)) (.tip (Replay.readBits 4 0x17a2744d895))) (.tip (Replay.readBits 3 0x4047b8e9))) (.node (.node (.tip (Replay.readBits 3 0x3f47686d)) (.tip (Replay.readBits 2 0x9290d)) (.tip (Replay.readBits 2 0x9290d)) (.tip (Replay.readBits 2 0x9290d))) (.node (.tip (Replay.readBits 4 0x1321c434829)) (.tip (Replay.readBits 4 0x1d21c434829)) (.tip (Replay.readBits 4 0x1d21c434829)) (.tip (Replay.readBits 4 0x1d21c434829))) (.tip (Replay.readBits 4 0x1822f45d8b5)) (.tip (Replay.readBits 5 0xd716e1e42b837))) (.node (.node (.tip 0x2a0000000000000000000) (.tip (Replay.readBits 4 0xf60f41d81b)) (.tip (Replay.readBits 4 0xf60f41d81b)) (.tip (Replay.readBits 4 0xf60f41d81b))) (.tip (Replay.readBits 4 0xfa1d42a835)) (.tip (Replay.readBits 3 0x3746c8d5)) (.tip (Replay.readBits 3 0x16fad4a1f))) (.node (.tip (Replay.readBits 7 0x520340580a012423044)) (.node (.tip (Replay.readBits 6 0x800ff1dc35c5f07e)) (.tip (Replay.readBits 4 0x1021f43c871)) (.tip (Replay.readBits 4 0x1021f43c871)) (.tip (Replay.readBits 4 0x1021f43c871))) (.tip (Replay.readBits 3 0x4046f8dd)) (.node (.tip (Replay.readBits 7 0x520640680b015426849)) (.tip (Replay.readBits 4 0x1021f43c871)) (.tip (Replay.readBits 4 0x1021f43c871)) (.tip (Replay.readBits 4 0x1021f43c871))))) (.node (.node (.tip 0x80000080800000) (.tip 0x202020000000000020000000) (.tip (Replay.readBits 6 0x720ac15029451024)) (.tip (Replay.readBits 4 0x1fa3d46e8bd))) (.node (.node (.tip (Replay.readBits 6 0xbf8500600800700c)) (.tip (Replay.readBits 2 0x94905)) (.tip (Replay.readBits 2 0x94905)) (.tip (Replay.readBits 2 0x94905))) (.tip (Replay.readBits 4 0xfa1b42682d)) (.tip (Replay.readBits 4 0x1822fc5d8b7)) (.tip (Replay.readBits 2 0x54028))) (.node (.tip (Replay.readBits 4 0xfe1041f837)) (.node (.tip (Replay.readBits 5 0xee1bc3286304e)) (.tip (Replay.readBits 4 0x1ee1dc2b837)) (.tip (Replay.readBits 4 0x1ee1dc2b837)) (.tip (Replay.readBits 4 0x1ee1dc2b837))) (.tip (Replay.readBits 3 0x3646b899)) (.tip (Replay.readBits 2 0x312611))) (.node (.tip (Replay.readBits 2 0xa692f)) (.node (.tip (Replay.readBits 2 0x4788d)) (.tip (Replay.readBits 4 0x19e2bc4888f)) (.tip (Replay.readBits 4 0x19e2bc4888f)) (.tip (Replay.readBits 4 0x19e2bc4888f))) (.node (.tip (Replay.readBits 5 0xd81021c42a041)) (.tip (Replay.readBits 3 0x3cc71863)) (.tip (Replay.readBits 3 0x3cc71863)) (.tip (Replay.readBits 3 0x3cc71863))) (.node (.tip (Replay.readBits 9 0x1401802003f8410700dc18020)) (.tip (Replay.readBits 4 0x19e2bc4888f)) (.tip (Replay.readBits 4 0x19e2bc4888f)) (.tip (Replay.readBits 4 0x19e2bc4888f)))))) (.node (.node (.node (.node (.tip (Replay.readBits 1 0x568)) (.tip (Replay.readBits 9 0x1701e01fc3e8710d81401802f)) (.tip (Replay.readBits 4 0x10601c02803)) (.tip (Replay.readBits 4 0x10601c02803))) (.node (.tip (Replay.readBits 3 0x1c428849)) (.tip 0x2000202000000000000020000) (.tip 0x2000202000000000000020000) (.tip 0x2000202000000000000020000)) (.node (.tip (Replay.readBits 4 0x1be33c5d09c)) (.tip (Replay.readBits 5 0xd41382604a814)) (.tip (Replay.readBits 5 0xd41382604a814)) (.tip (Replay.readBits 5 0xd41382604a814))) (.tip (Replay.readBits 4 0x1fe3bc678af))) (.node (.node (.tip 0x80000000800000000000000) (.tip (Replay.readBits 4 0x13616c1d81b)) (.tip (Replay.readBits 4 0x13616c1d81b)) (.tip (Replay.readBits 4 0x13616c1d81b))) (.node (.tip (Replay.readBits 4 0x1bc1fc3886f)) (.tip 0x2a00000000000000000000000) (.tip 0x2a00000000000000000000000) (.tip 0x2a00000000000000000000000)) (.tip (Replay.readBits 4 0x1722dc5a8b3)) (.tip (Replay.readBits 2 0x808f1))) (.node (.node (.tip 0x20002200000000000) (.tip 0x2220000020000) (.tip 0x2220000020000) (.tip 0x2220000020000)) (.tip (Replay.readBits 8 0x2e03c0400710dc1b034030)) (.node (.tip (Replay.readBits 6 0x940c10e21241c035)) (.tip (Replay.readBits 7 0x3a06c0d019231862048)) (.tip (Replay.readBits 7 0x3a06c0d019231862048)) (.tip (Replay.readBits 7 0x3a06c0d019231862048))) (.tip (Replay.readBits 4 0x1f83303e04c))) (.node (.node (.tip (Replay.readBits 7 0x500600800820f81e038)) (.tip (Replay.readBits 8 0x2803004004107c0f01c020)) (.tip (Replay.readBits 8 0x2803004004107c0f01c020)) (.tip (Replay.readBits 8 0x2803004004107c0f01c020))) (.tip (Replay.readBits 2 0xbe949)) (.tip (Replay.readBits 3 0x3f46e8db)) (.tip (Replay.readBits 2 0x3626b1)))) (.node (.node (.node (.tip (Replay.readBits 14 0x970ae0e41b8330640840f81802f05a09811004)) (.tip 0x800000028080) (.tip 0x800000028080) (.tip 0x800000028080)) (.node (.tip (Replay.readBits 7 0x5386706e0bc15c2482f)) (.tip (Replay.readBits 2 0xab919)) (.tip (Replay.readBits 2 0xab919)) (.tip (Replay.readBits 2 0xab919))) (.node (.tip (Replay.readBits 7 0x4007a0d81701fc3b857)) (.tip (Replay.readBits 3 0x2e44c895)) (.tip (Replay.readBits 3 0x2e44c895)) (.tip (Replay.readBits 3 0x2e44c895))) (.tip (Replay.readBits 3 0x3d46a875))) (.node (.node (.tip 0x2a00000000000) (.tip 0x8000000000000008800000008) (.tip 0x8000000000000008800000008) (.tip 0x8000000000000008800000008)) (.node (.tip 0xa8000050000000040000000450000000) (.tip (Replay.readBits 2 0xb191b)) (.tip (Replay.readBits 2 0xb191b)) (.tip (Replay.readBits 2 0xb191b))) (.tip (Replay.readBits 3 0x2e45b899)) (.tip (Replay.readBits 4 0x19226430849))) (.node (.node (.tip (Replay.readBits 9 0x11916c1fc3b03806e0bc14816)) (.tip (Replay.readBits 2 0x9b919)) (.tip (Replay.readBits 2 0x9b919)) (.tip (Replay.readBits 2 0x9b919))) (.tip (Replay.readBits 2 0xb8955)) (.node (.tip (Replay.readBits 3 0x3f46c054)) (.tip (Replay.readBits 3 0x34467891)) (.tip (Replay.readBits 3 0x34467891)) (.tip (Replay.readBits 3 0x34467891))) (.tip (Replay.readBits 3 0x1602b5a13))) (.node (.node (.tip (Replay.readBits 4 0x16c2784c097)) (.tip (Replay.readBits 4 0x19231424845)) (.tip (Replay.readBits 4 0x19231424845)) (.tip (Replay.readBits 4 0x19231424845))) (.node (.tip (Replay.readBits 3 0x3f47604c)) (.tip (Replay.readBits 2 0xbf961)) (.tip (Replay.readBits 2 0xbf961)) (.tip (Replay.readBits 2 0xbf961))) (.tip (Replay.readBits 3 0x37c6b8cf)) (.tip (Replay.readBits 2 0x3a172f)))) (.node (.node (.node (.tip (Replay.readBits 4 0x1b01e438869)) (.tip 0x20000020200000) (.tip 0x20000020200000) (.tip 0x20000020200000)) (.node (.tip (Replay.readBits 8 0x2582b03e84d0780c016824)) (.tip (Replay.readBits 4 0xf616c2581b)) (.tip (Replay.readBits 4 0xf616c2581b)) (.tip (Replay.readBits 4 0xf616c2581b))) (.node (.tip (Replay.readBits 2 0x5089d)) (.tip (Replay.readBits 4 0x1be27c4d897)) (.tip (Replay.readBits 4 0x1be27c4d897)) (.tip (Replay.readBits 4 0x1be27c4d897))) (.tip (Replay.readBits 3 0x3d4748b9))) (.node (.node (.tip (Replay.readBits 5 0xca18c1fc3886f)) (.tip (Replay.readBits 4 0x14e0bc14827)) (.tip (Replay.readBits 4 0x14e0bc14827)) (.tip (Replay.readBits 4 0x14e0bc14827))) (.node (.tip (Replay.readBits 4 0xb7d6544f01e)) (.tip (Replay.readBits 4 0xf61ac3184b)) (.tip (Replay.readBits 4 0xf61ac3184b)) (.tip (Replay.readBits 4 0xf61ac3184b))) (.tip (Replay.readBits 4 0x1fa2f45d8b5)) (.tip (Replay.readBits 6 0x788c91821c424841))) (.node (.tip (Replay.readBits 4 0xfa1041e835)) (.node (.tip (Replay.readBits 4 0xc9d8945d03a)) (.tip (Replay.readBits 2 0xba903)) (.tip (Replay.readBits 2 0xba903)) (.tip (Replay.readBits 2 0xba903))) (.node (.tip (Replay.readBits 6 0x760d01943102602c)) (.tip (Replay.readBits 4 0x1ee35c4b857)) (.tip (Replay.readBits 4 0x1ee35c4b857)) (.tip (Replay.readBits 4 0x1ee35c4b857))) (.tip (Replay.readBits 3 0x1752dfa23))) (.node (.tip (Replay.readBits 2 0xa492d)) (.tip (Replay.readBits 4 0x1021f430841)) (.node (.tip (Replay.readBits 4 0x1bc3605b856)) (.tip (Replay.readBits 3 0x37468861)) (.tip (Replay.readBits 3 0x37468861)) (.tip (Replay.readBits 3 0x37468861))) (.node (.tip (Replay.readBits 7 0x4007f8d81a02803005f)) (.tip (Replay.readBits 4 0x1021f430841)) (.tip (Replay.readBits 4 0x1021f430841)) (.tip (Replay.readBits 4 0x1021f430841))))) (.node (.node (.tip 0x8000000000000000800080) (.node (.tip (Replay.readBits 6 0x760d01943104604c)) (.tip (Replay.readBits 4 0xfa1742681d)) (.tip (Replay.readBits 4 0xfa1742681d)) (.tip (Replay.readBits 4 0xfa1742681d))) (.node (.tip 0x10000010000000001000000000000000211a1a20000000000) (.tip (Replay.readBits 6 0x730ae15029c51026)) (.tip (Replay.readBits 6 0x730ae15029c51026)) (.tip (Replay.readBits 6 0x730ae15029c51026))) (.tip (Replay.readBits 7 0x4007e8fa1e83b06e07c))) (.node (.tip (Replay.readBits 8 0x2582b03603c0600b41200c)) (.tip (Replay.readBits 4 0xfe1c43784f)) (.node (.tip (Replay.readBits 4 0x1b02dc4c856)) (.tip (Replay.readBits 4 0x1fe2fc5d8b7)) (.tip (Replay.readBits 4 0x1fe2fc5d8b7)) (.tip (Replay.readBits 4 0x1fe2fc5d8b7))) (.node (.tip (Replay.readBits 7 0x4007b0d81aa3045a878)) (.tip (Replay.readBits 4 0x1e02b03802c)) (.tip (Replay.readBits 4 0x1e02b03802c)) (.tip (Replay.readBits 4 0x1e02b03802c)))) (.node (.tip (Replay.readBits 4 0x17e1041f82f)) (.node (.tip (Replay.readBits 2 0x36269d)) (.tip (Replay.readBits 2 0xbc919)) (.tip (Replay.readBits 2 0xbc919)) (.tip (Replay.readBits 2 0xbc919))) (.tip (Replay.readBits 2 0x6c8d5)) (.tip (Replay.readBits 2 0x31d627))) (.node (.tip (Replay.readBits 8 0x29c3383705e0a013c2500e)) (.node (.tip (Replay.readBits 9 0x17c1f82003f87d0d816c2a83c)) (.tip (Replay.readBits 4 0x1a224447811)) (.tip (Replay.readBits 4 0x1a224447811)) (.tip (Replay.readBits 4 0x1a224447811))) (.tip (Replay.readBits 3 0x3a4648a9)) (.node (.tip (Replay.readBits 9 0x17c1f82003e8740b81342082d)) (.tip (Replay.readBits 4 0x1a224447811)) (.tip (Replay.readBits 4 0x1a224447811)) (.tip (Replay.readBits 4 0x1a224447811)))))) (.node (.node (.node (.node (.tip (Replay.readBits 7 0x4a42a84d06a09006005)) (.tip (Replay.readBits 6 0x8204404805006005)) (.tip (Replay.readBits 6 0x8204404805006005)) (.tip (Replay.readBits 6 0x8204404805006005))) (.tip 0x200000002000200000000000200000) (.node (.tip (Replay.readBits 6 0x7f8d01943184704e)) (.tip (Replay.readBits 4 0x1ae27c4c897)) (.tip (Replay.readBits 4 0x1ae27c4c897)) (.tip (Replay.readBits 4 0x1ae27c4c897))) (.tip (Replay.readBits 4 0x1e23bc768e9))) (.node (.node (.tip (Replay.readBits 8 0x2803004007f0820f017820)) (.tip 0x2000000028200000) (.tip 0x2000000028200000) (.tip 0x2000000028200000)) (.node (.tip (Replay.readBits 6 0x788d819231862099)) (.tip (Replay.readBits 2 0xb0929)) (.tip (Replay.readBits 2 0xb0929)) (.tip (Replay.readBits 2 0xb0929))) (.tip (Replay.readBits 7 0x3d05e0b816a2c852034)) (.tip (Replay.readBits 3 0x40460881))) (.node (.node (.tip (Replay.readBits 3 0x1c420831)) (.tip 0x20000000000000002020000020000) (.tip 0x20000000000000002020000020000) (.tip 0x20000000000000002020000020000)) (.tip (Replay.readBits 2 0xb8919)) (.node (.tip (Replay.readBits 4 0x1e21041f837)) (.tip (Replay.readBits 7 0x3b06e0cd1943104604c)) (.tip (Replay.readBits 7 0x3b06e0cd1943104604c)) (.tip (Replay.readBits 7 0x3b06e0cd1943104604c))) (.tip (Replay.readBits 2 0x295205))) (.node (.node (.tip (Replay.readBits 7 0x504278490600bc1000c)) (.tip (Replay.readBits 2 0xa0911)) (.tip (Replay.readBits 2 0xa0911)) (.tip (Replay.readBits 2 0xa0911))) (.tip (Replay.readBits 2 0xbe971)) (.tip (Replay.readBits 3 0x3746a89d)) (.tip (Replay.readBits 3 0x9686d05a)))) (.node (.node (.node (.tip 0x80000000800000008000) (.tip 0x80000000800000028000) (.tip 0x80000000800000028000) (.tip 0x80000000800000028000)) (.node (.tip (Replay.readBits 3 0x3642c855)) (.tip (Replay.readBits 4 0x1b21642b855)) (.tip (Replay.readBits 4 0x1b21642b855)) (.tip (Replay.readBits 4 0x1b21642b855))) (.node (.tip (Replay.readBits 2 0x5d89f)) (.tip (Replay.readBits 4 0x1762744d81b)) (.tip (Replay.readBits 4 0x1762744d81b)) (.tip (Replay.readBits 4 0x1762744d81b))) (.tip (Replay.readBits 3 0x3dc6b8b7))) (.node (.tip (Replay.readBits 4 0x14a0b414825)) (.tip 0x280000002000000020000000000) (.tip (Replay.readBits 3 0x2e45a899)) (.tip (Replay.readBits 4 0x1ae26430857))) (.node (.node (.tip 0x41000000000080004100000080000181820000000000) (.tip 0x280020000000000) (.tip 0x280020000000000) (.tip 0x280020000000000)) (.node (.tip (Replay.readBits 3 0x2a44c889)) (.tip (Replay.readBits 4 0xf61d439863)) (.tip (Replay.readBits 4 0xf61d439863)) (.tip (Replay.readBits 4 0xf61d439863))) (.node (.tip (Replay.readBits 1 0xe7)) (.tip (Replay.readBits 4 0x1e234466891)) (.tip (Replay.readBits 4 0x1e234466891)) (.tip (Replay.readBits 4 0x1e234466891))) (.tip (Replay.readBits 2 0x2d3593))) (.node (.tip 0x80008002800000000000000000) (.tip (Replay.readBits 4 0x1021fc3e871)) (.tip (Replay.readBits 3 0x3fc6f8cf)) (.node (.tip (Replay.readBits 6 0x800dc1a032450060)) (.tip (Replay.readBits 2 0x3ac745)) (.tip (Replay.readBits 2 0x3ac745)) (.tip (Replay.readBits 2 0x3ac745))))) (.node (.node (.tip 0x2000000020000000200000) (.tip 0x2202020000000000000000000) (.node (.tip (Replay.readBits 2 0x74048)) (.tip (Replay.readBits 4 0x1822844c891)) (.tip (Replay.readBits 4 0x1822844c891)) (.tip (Replay.readBits 4 0x1822844c891))) (.tip (Replay.readBits 6 0x800f61e83605c078))) (.node (.node (.tip (Replay.readBits 7 0x3a05c0a412e2201b828)) (.tip (Replay.readBits 4 0x14e0dc17827)) (.tip (Replay.readBits 4 0x14e0dc17827)) (.tip (Replay.readBits 4 0x14e0dc17827))) (.tip 0x2800000020000000200000000000) (.tip (Replay.readBits 4 0x1822f45a83d)) (.tip (Replay.readBits 6 0x788d71921c42b849))) (.node (.node (.tip (Replay.readBits 8 0x2582b03e86c06a0b41480c)) (.tip (Replay.readBits 4 0xfa0f41a82d)) (.tip (Replay.readBits 4 0xfa0f41a82d)) (.tip (Replay.readBits 4 0xfa0f41a82d))) (.node (.tip (Replay.readBits 2 0x33b64f)) (.tip (Replay.readBits 4 0xf21dc2b837)) (.tip (Replay.readBits 4 0xf21dc2b837)) (.tip (Replay.readBits 4 0xf21dc2b837))) (.tip (Replay.readBits 7 0x3d86f0d81ae34863056)) (.tip (Replay.readBits 2 0x2f55d7))) (.node (.tip 0x800a8000000000000000000) (.node (.tip (Replay.readBits 7 0x524308500820a40700c)) (.tip (Replay.readBits 4 0x1021c430841)) (.tip (Replay.readBits 4 0x1021c430841)) (.tip (Replay.readBits 4 0x1021c430841))) (.tip (Replay.readBits 6 0x800de1b834050060)) (.node (.tip (Replay.readBits 7 0x4007e8e81b02e05a878)) (.tip (Replay.readBits 4 0x1021c430841)) (.tip (Replay.readBits 4 0x1021c430841)) (.tip (Replay.readBits 4 0x1021c430841))))) (.node (.node (.node (.tip (Replay.readBits 8 0x2fc3f84007f0f41d82f02f)) (.tip 0x28000000000000000800000) (.tip 0x28000000000000000800000) (.tip 0x28000000000000000800000)) (.node (.tip (Replay.readBits 8 0x2983f46e86c0a01342200c)) (.tip 0x2888000000000000000000000) (.tip 0x2888000000000000000000000) (.tip 0x2888000000000000000000000)) (.node (.tip (Replay.readBits 2 0x788af)) (.tip (Replay.readBits 3 0x2bc56891)) (.tip (Replay.readBits 3 0x2bc56891)) (.tip (Replay.readBits 3 0x2bc56891))) (.tip (Replay.readBits 3 0x4047f8fd))) (.node (.tip (Replay.readBits 2 0x96929)) (.node (.tip (Replay.readBits 6 0x2e059513c2700f01c)) (.tip (Replay.readBits 4 0x1de1c43784f)) (.tip (Replay.readBits 4 0x1de1c43784f)) (.tip (Replay.readBits 4 0x1de1c43784f))) (.tip (Replay.readBits 3 0x40460841)) (.tip (Replay.readBits 2 0x60040))) (.node (.tip (Replay.readBits 4 0xfe0fc1b82f)) (.tip (Replay.readBits 4 0xfe1f43d86b)) (.tip (Replay.readBits 3 0x3646a899)) (.tip (Replay.readBits 2 0x32763b))) (.node (.node (.tip (Replay.readBits 4 0xc9d7a45d03a)) (.tip (Replay.readBits 8 0x29c1b82f05009e1282300e)) (.tip (Replay.readBits 8 0x29c1b82f05009e1282300e)) (.tip (Replay.readBits 8 0x29c1b82f05009e1282300e))) (.node (.tip (Replay.readBits 2 0x50889)) (.tip (Replay.readBits 4 0x1a224446811)) (.tip (Replay.readBits 4 0x1a224446811)) (.tip (Replay.readBits 4 0x1a224446811))) (.tip (Replay.readBits 4 0x1fa3c4768cd)) (.node (.tip (Replay.readBits 9 0x14e19c1b82f0570a013c2480e)) (.tip (Replay.readBits 4 0x1a224446811)) (.tip (Replay.readBits 4 0x1a224446811)) (.tip (Replay.readBits 4 0x1a224446811))))))) (.node (.node (.node (.node (.node (.tip 0x80000000000000000) (.tip (Replay.readBits 5 0xda1822f45a89e)) (.tip (Replay.readBits 1 0x82)) (.tip (Replay.readBits 1 0x82))) (.node (.tip 0x282000000000000000000) (.tip 0x2a0000000000000020000) (.tip 0x2a0000000000000020000) (.tip 0x2a0000000000000020000)) (.node (.tip (Replay.readBits 2 0x4f89d)) (.tip (Replay.readBits 4 0x1a228448811)) (.tip (Replay.readBits 4 0x1a228448811)) (.tip (Replay.readBits 4 0x1a228448811))) (.tip (Replay.readBits 4 0x1fa3b4668ad))) (.node (.tip (Replay.readBits 6 0x8c0980700800b014)) (.tip (Replay.readBits 4 0xfe1842f84f)) (.node (.tip (Replay.readBits 2 0x788a9)) (.tip (Replay.readBits 3 0x30456891)) (.tip (Replay.readBits 3 0x30456891)) (.tip (Replay.readBits 3 0x30456891))) (.node (.tip (Replay.readBits 6 0x7f8f11b035c50060)) (.tip (Replay.readBits 3 0x4047f8f1)) (.tip (Replay.readBits 3 0x4047f8f1)) (.tip (Replay.readBits 3 0x4047f8f1)))) (.node (.node (.tip (Replay.readBits 3 0x3785784e)) (.tip (Replay.readBits 8 0x25c2b83703e0600bc15026)) (.tip (Replay.readBits 8 0x25c2b83703e0600bc15026)) (.tip (Replay.readBits 8 0x25c2b83703e0600bc15026))) (.tip (Replay.readBits 4 0x1e23bc3886f)) (.node (.tip (Replay.readBits 3 0x35430851)) (.tip (Replay.readBits 3 0x38c69883)) (.tip (Replay.readBits 3 0x38c69883)) (.tip (Replay.readBits 3 0x38c69883))) (.tip (Replay.readBits 2 0x6b056))) (.node (.tip (Replay.readBits 4 0x1821041e839)) (.tip (Replay.readBits 8 0x2f83f04007d0e81b02e03c)) (.tip (Replay.readBits 2 0x6c859)) (.tip (Replay.readBits 2 0x33b663)))) (.node (.node (.node (.tip 0x200000002020) (.tip 0x200000022020) (.tip 0x200000022020) (.tip 0x200000022020)) (.node (.tip (Replay.readBits 8 0x2803004007d0820e016820)) (.tip (Replay.readBits 4 0x1ae1dc2c857)) (.tip (Replay.readBits 4 0x1ae1dc2c857)) (.tip (Replay.readBits 4 0x1ae1dc2c857))) (.node (.tip (Replay.readBits 12 0x2983f46c0d0198304388600a01342202d)) (.tip (Replay.readBits 5 0xd613c2604b816)) (.tip (Replay.readBits 5 0xd613c2604b816)) (.tip (Replay.readBits 5 0xd613c2604b816))) (.tip (Replay.readBits 3 0x3c4768e9))) (.node (.node (.tip (Replay.readBits 8 0x2e02003f87d0e21a02802d)) (.tip 0x2000000000000000280020000) (.tip 0x2000000000000000280020000) (.tip 0x2000000000000000280020000)) (.node (.tip (Replay.readBits 2 0x38186a)) (.tip (Replay.readBits 4 0x1c61ac32863)) (.tip (Replay.readBits 4 0x1c61ac32863)) (.tip (Replay.readBits 4 0x1c61ac32863))) (.tip (Replay.readBits 7 0x3d85f0b816e2984b036)) (.tip (Replay.readBits 4 0x16e26430837))) (.node (.tip (Replay.readBits 8 0x2682d03a03c0700d412014)) (.tip (Replay.readBits 2 0xb892f)) (.tip (Replay.readBits 4 0x1fa3b46e8cd)) (.tip (Replay.readBits 1 0x20a))) (.node (.node (.tip (Replay.readBits 7 0x520640680b015c2804f)) (.tip (Replay.readBits 2 0xa0937)) (.tip (Replay.readBits 2 0xa0937)) (.tip (Replay.readBits 2 0xa0937))) (.tip (Replay.readBits 8 0x2fc3f84007f0f41d82f03e)) (.tip (Replay.readBits 3 0x3f46e85d)) (.tip (Replay.readBits 2 0x38b703)))) (.node (.node (.node (.tip (Replay.readBits 5 0xfd1b033460860)) (.tip (Replay.readBits 4 0x1220c40880d)) (.tip (Replay.readBits 4 0x1220c40880d)) (.tip (Replay.readBits 4 0x1220c40880d))) (.tip 0x22002000000000000000000) (.node (.tip (Replay.readBits 8 0x232300400410780e018020)) (.tip (Replay.readBits 5 0xda1742784e09b)) (.tip (Replay.readBits 5 0xda1742784e09b)) (.tip (Replay.readBits 5 0xda1742784e09b))) (.tip (Replay.readBits 3 0x3dc7a8e9))) (.node (.tip (Replay.readBits 8 0x2482903203405809411004)) (.node (.tip (Replay.readBits 3 0x3fc6c056)) (.tip (Replay.readBits 4 0x1d21e438869)) (.tip (Replay.readBits 4 0x1d21e438869)) (.tip (Replay.readBits 4 0x1d21e438869))) (.tip (Replay.readBits 3 0x2e44c839)) (.tip (Replay.readBits 3 0x2643c861))) (.node (.tip (Replay.readBits 4 0x1721041c829)) (.node (.tip (Replay.readBits 2 0x31d613)) (.tip (Replay.readBits 4 0x1ea1e43a835)) (.tip (Replay.readBits 4 0x1ea1e43a835)) (.tip (Replay.readBits 4 0x1ea1e43a835))) (.tip (Replay.readBits 7 0x3d06c0d51a43104a054)) (.tip (Replay.readBits 2 0x2de5a9))) (.node (.node (.tip (Replay.readBits 5 0xa914a1f42083d)) (.tip (Replay.readBits 7 0x520640680a012423044)) (.tip (Replay.readBits 7 0x520640680a012423044)) (.tip (Replay.readBits 7 0x520640680a012423044))) (.tip (Replay.readBits 4 0x1021fc38861)) (.node (.tip (Replay.readBits 4 0x1be35c3085f)) (.tip (Replay.readBits 4 0x1fe37c6b85f)) (.tip (Replay.readBits 4 0x1fe37c6b85f)) (.tip (Replay.readBits 4 0x1fe37c6b85f))) (.node (.tip (Replay.readBits 9 0x1701001f43886e0d01401802d)) (.tip (Replay.readBits 2 0x3ca781)) (.tip (Replay.readBits 2 0x3ca781)) (.tip (Replay.readBits 2 0x3ca781))))) (.node (.node (.tip 0x22000000000000000200000) (.node (.tip (Replay.readBits 7 0x4a05b8af14e1a01c030)) (.tip (Replay.readBits 4 0x1ba1842e84d)) (.tip (Replay.readBits 4 0x1ba1842e84d)) (.tip (Replay.readBits 4 0x1ba1842e84d))) (.tip (Replay.readBits 4 0x16a2a452825)) (.tip (Replay.readBits 4 0x1fe3ec5d87b))) (.node (.node (.tip (Replay.readBits 3 0x3446784c)) (.tip (Replay.readBits 7 0x4a0540680600a413024)) (.tip (Replay.readBits 7 0x4a0540680600a413024)) (.tip (Replay.readBits 7 0x4a0540680600a413024))) (.tip 0x22000000020000000200000000000) (.tip (Replay.readBits 4 0x1fa2f45a89d)) (.tip (Replay.readBits 5 0xfb1ae1ec3c857))) (.node (.node (.tip (Replay.readBits 6 0xa40c80d01602a84d)) (.tip 0x28800800000000000) (.tip 0x28800800000000000) (.tip 0x28800800000000000)) (.tip (Replay.readBits 4 0xfe1dc2b837)) (.node (.tip (Replay.readBits 6 0x7b0de1b034863056)) (.tip (Replay.readBits 3 0x3646b8d5)) (.tip (Replay.readBits 3 0x3646b8d5)) (.tip (Replay.readBits 3 0x3646b8d5))) (.tip (Replay.readBits 2 0x3085fd))) (.node (.tip (Replay.readBits 8 0x2983303605c0a01342200c)) (.node (.tip (Replay.readBits 8 0x2e03c04007f0e21a02802f)) (.tip (Replay.readBits 4 0x1922a448889)) (.tip (Replay.readBits 4 0x1922a448889)) (.tip (Replay.readBits 4 0x1922a448889))) (.node (.tip (Replay.readBits 8 0x2c41fc3e87b0cc19021022)) (.tip (Replay.readBits 3 0x39471863)) (.tip (Replay.readBits 3 0x39471863)) (.tip (Replay.readBits 3 0x39471863))) (.node (.tip (Replay.readBits 9 0x12e15c1fc3883e0600bc1300e)) (.tip (Replay.readBits 4 0x1922a448889)) (.tip (Replay.readBits 4 0x1922a448889)) (.tip (Replay.readBits 4 0x1922a448889)))))) (.node (.node (.node (.node (.tip 0x1000000000000000000000) (.tip (Replay.readBits 7 0x5c4640680b014024844)) (.tip (Replay.readBits 1 0xe2)) (.tip (Replay.readBits 1 0xe2))) (.node (.tip (Replay.readBits 7 0x4007e8e81b02d454878)) (.tip 0x222000000000000020000) (.tip 0x222000000000000020000) (.tip 0x222000000000000020000)) (.node (.tip (Replay.readBits 7 0x5c42804f0600bc1000c)) (.tip (Replay.readBits 4 0x1aa2d44c895)) (.tip (Replay.readBits 4 0x1aa2d44c895)) (.tip (Replay.readBits 4 0x1aa2d44c895))) (.tip (Replay.readBits 4 0x1fe3c4778cf))) (.node (.node (.tip 0x800000020000000) (.tip (Replay.readBits 4 0x1360ec0e81b)) (.tip (Replay.readBits 4 0x1360ec0e81b)) (.tip (Replay.readBits 4 0x1360ec0e81b))) (.tip (Replay.readBits 4 0x1be1fc2f857)) (.node (.tip (Replay.readBits 1 0xc5)) (.tip (Replay.readBits 3 0x3c460891)) (.tip (Replay.readBits 3 0x3c460891)) (.tip (Replay.readBits 3 0x3c460891))) (.tip (Replay.readBits 3 0x4047e8c1))) (.node (.node (.tip (Replay.readBits 8 0x2803004007f0820e017820)) (.tip 0x2820000020000) (.tip 0x2820000020000) (.tip 0x2820000020000)) (.tip (Replay.readBits 8 0x2e03c0400710dc1a028030)) (.node (.tip (Replay.readBits 8 0x2003a06c0d51701f43a835)) (.tip (Replay.readBits 7 0x3a06c0c918c31044048)) (.tip (Replay.readBits 7 0x3a06c0c918c31044048)) (.tip (Replay.readBits 7 0x3a06c0c918c31044048))) (.tip (Replay.readBits 4 0x1ac3202b048))) (.node (.tip (Replay.readBits 8 0x280300400410780e018020)) (.tip (Replay.readBits 8 0x2f83f04007d0f41d03605c)) (.node (.tip (Replay.readBits 6 0x800f11b83604c860)) (.tip (Replay.readBits 4 0x1be3746d89b)) (.tip (Replay.readBits 4 0x1be3746d89b)) (.tip (Replay.readBits 4 0x1be3746d89b))) (.tip (Replay.readBits 2 0x34f68b)))) (.node (.node (.node (.tip 0x20000000200000002000) (.tip 0x20000000200000022000) (.tip 0x20000000200000022000) (.tip 0x20000000200000022000)) (.node (.tip (Replay.readBits 4 0x1e23405684c)) (.tip (Replay.readBits 8 0x2ac3583b05e0b015c29016)) (.tip (Replay.readBits 8 0x2ac3583b05e0b015c29016)) (.tip (Replay.readBits 8 0x2ac3583b05e0b015c29016))) (.node (.tip (Replay.readBits 3 0x2b02680d)) (.tip (Replay.readBits 3 0x2644b889)) (.tip (Replay.readBits 3 0x2644b889)) (.tip (Replay.readBits 3 0x2644b889))) (.tip (Replay.readBits 3 0x3f47a8b5))) (.node (.node (.tip 0x20000000200000000) (.tip 0x20000000200020000) (.tip 0x20000000200020000) (.tip 0x20000000200020000)) (.node (.tip 0x40450040000040400000450000000) (.tip (Replay.readBits 4 0x1c61cc35863)) (.tip (Replay.readBits 4 0x1c61cc35863)) (.tip (Replay.readBits 4 0x1c61cc35863))) (.tip (Replay.readBits 4 0x1822e45b899)) (.tip (Replay.readBits 4 0x18226430841))) (.node (.tip (Replay.readBits 8 0x26c2d83b03e0700dc13016)) (.tip (Replay.readBits 2 0xb8949)) (.node (.tip (Replay.readBits 3 0x3c474828)) (.tip (Replay.readBits 7 0x3b86f0d019e3286304e)) (.tip (Replay.readBits 7 0x3b86f0d019e3286304e)) (.tip (Replay.readBits 7 0x3b86f0d019e3286304e))) (.tip (Replay.readBits 2 0x2b5557))) (.node (.tip 0x20002002200000000000000000) (.tip (Replay.readBits 2 0xbf919)) (.tip (Replay.readBits 3 0x37c6d8d7)) (.tip (Replay.readBits 3 0x1cb38ba67)))) (.node (.node (.node (.tip (Replay.readBits 7 0x5c42804d05a0a41000e)) (.tip (Replay.readBits 7 0x440280300400440700c)) (.tip (Replay.readBits 7 0x440280300400440700c)) (.tip (Replay.readBits 7 0x440280300400440700c))) (.node (.tip (Replay.readBits 4 0x1b026438851)) (.tip (Replay.readBits 3 0x1e430859)) (.tip (Replay.readBits 3 0x1e430859)) (.tip (Replay.readBits 3 0x1e430859))) (.node (.tip (Replay.readBits 5 0xfd19a3105684c)) (.tip (Replay.readBits 4 0x1ba2744d895)) (.tip (Replay.readBits 4 0x1ba2744d895)) (.tip (Replay.readBits 4 0x1ba2744d895))) (.tip (Replay.readBits 3 0x3dc748b9))) (.node (.tip 0x80828000000000) (.tip (Replay.readBits 4 0xf21a424829)) (.node (.tip (Replay.readBits 8 0x2803003e84107c0e018020)) (.tip (Replay.readBits 4 0x1822f45d8ad)) (.tip (Replay.readBits 4 0x1822f45d8ad)) (.tip (Replay.readBits 4 0x1822f45d8ad))) (.tip (Replay.readBits 4 0x16e1e430837))) (.node (.tip 0x22800200000000000) (.tip (Replay.readBits 4 0x1ea1f43a855)) (.tip (Replay.readBits 4 0x1fa3d46e8d5)) (.tip (Replay.readBits 3 0x1702d5a1f))) (.node (.node (.tip (Replay.readBits 3 0x1f43886d)) (.tip (Replay.readBits 2 0xa4911)) (.tip (Replay.readBits 2 0xa4911)) (.tip (Replay.readBits 2 0xa4911))) (.tip (Replay.readBits 4 0x1021f43c841)) (.tip (Replay.readBits 3 0x37c6e861)) (.node (.tip (Replay.readBits 7 0x3706c0d51a43105a854)) (.tip (Replay.readBits 4 0x1021f43c841)) (.tip (Replay.readBits 4 0x1021f43c841)) (.tip (Replay.readBits 4 0x1021f43c841))))) (.node (.node (.tip 0x8000000000000080800000) (.tip (Replay.readBits 4 0x1ba1742a84d)) (.tip (Replay.readBits 4 0x16e2bc548a7)) (.node (.tip (Replay.readBits 6 0x8c0980c215c1c037)) (.tip (Replay.readBits 4 0x1fa3d46e87d)) (.tip (Replay.readBits 4 0x1fa3d46e87d)) (.tip (Replay.readBits 4 0x1fa3d46e87d)))) (.node (.node (.tip (Replay.readBits 9 0xd61301d82f05709e12420837)) (.tip (Replay.readBits 2 0x94911)) (.tip (Replay.readBits 2 0x94911)) (.tip (Replay.readBits 2 0x94911))) (.node (.tip (Replay.readBits 12 0x2e0520640800e21b8340580aa14024830)) (.tip (Replay.readBits 4 0x1da1f43684d)) (.tip (Replay.readBits 4 0x1da1f43684d)) (.tip (Replay.readBits 4 0x1da1f43684d))) (.tip (Replay.readBits 4 0x1822fc5b8af)) (.tip (Replay.readBits 4 0x1682b01a02c))) (.node (.node (.tip (Replay.readBits 3 0x34044048)) (.tip (Replay.readBits 4 0x17e1041f837)) (.tip (Replay.readBits 4 0x17e1041f837)) (.tip (Replay.readBits 4 0x17e1041f837))) (.tip (Replay.readBits 3 0x1e43a869)) (.node (.tip (Replay.readBits 7 0x4007f8e81ae2e04c878)) (.tip (Replay.readBits 3 0x3646b899)) (.tip (Replay.readBits 3 0x3646b899)) (.tip (Replay.readBits 3 0x3646b899))) (.tip (Replay.readBits 2 0x313613))) (.node (.tip (Replay.readBits 2 0xa6941)) (.node (.tip (Replay.readBits 2 0x5088f)) (.tip (Replay.readBits 4 0x12223c46811)) (.tip (Replay.readBits 4 0x12223c46811)) (.tip (Replay.readBits 4 0x12223c46811))) (.tip (Replay.readBits 3 0x3c4748c9)) (.node (.tip (Replay.readBits 12 0x1e02b04007d0e21a02803c0600b41200c)) (.tip (Replay.readBits 4 0x12223c46811)) (.tip (Replay.readBits 4 0x12223c46811)) (.tip (Replay.readBits 4 0x12223c46811)))))) (.node (.node (.node (.node (.tip (Replay.readBits 5 0x18108408803004)) (.tip (Replay.readBits 5 0xb413025446814)) (.tip (Replay.readBits 6 0x8104204401802003)) (.tip (Replay.readBits 6 0x8104204401802003))) (.node (.tip 0x1000000000000000000) (.tip 0x20000000202000000000000020000) (.tip 0x20000000202000000000000020000) (.tip 0x20000000202000000000000020000)) (.node (.tip 0x41000000000080004100000000000181820000004000) (.tip (Replay.readBits 5 0xb41382604a814)) (.tip (Replay.readBits 5 0xb41382604a814)) (.tip (Replay.readBits 5 0xb41382604a814))) (.tip (Replay.readBits 4 0x1fe3bc6786f))) (.node (.node (.tip (Replay.readBits 5 0x14b0b40e80f01c)) (.tip (Replay.readBits 6 0x8d05a0740780e01b)) (.tip (Replay.readBits 6 0x8d05a0740780e01b)) (.tip (Replay.readBits 6 0x8d05a0740780e01b))) (.node (.tip (Replay.readBits 7 0x4a4600800820f81e038)) (.tip 0x2200000000000000200000000) (.tip 0x2200000000000000200000000) (.tip 0x2200000000000000200000000)) (.tip (Replay.readBits 4 0x17a2d459895)) (.tip (Replay.readBits 3 0x40478881))) (.node (.node (.tip (Replay.readBits 3 0x1c41882d)) (.tip 0x20002200000020000) (.tip 0x20002200000020000) (.tip 0x20002200000020000)) (.tip (Replay.readBits 8 0x2e03c0400710dc1b034050)) (.tip (Replay.readBits 7 0x3a06c0d019231862088)) (.tip (Replay.readBits 4 0x1ac3382b04e))) (.node (.tip (Replay.readBits 8 0x2803004004107c0f01c030)) (.tip (Replay.readBits 2 0xbe94d)) (.node (.tip (Replay.readBits 13 0x1001f83d8780dd1b03545c0800d014020835)) (.tip (Replay.readBits 4 0x1ba36c6a8cd)) (.tip (Replay.readBits 4 0x1ba36c6a8cd)) (.tip (Replay.readBits 4 0x1ba36c6a8cd))) (.tip (Replay.readBits 2 0x3636b3)))) (.node (.node (.node (.tip (Replay.readBits 6 0x8c0d616c2602c041)) (.tip 0x80000000000000028080) (.tip 0x80000000000000028080) (.tip 0x80000000000000028080)) (.node (.tip 0x400000004000000000000000400000418000404180004000400000) (.tip (Replay.readBits 2 0xab937)) (.tip (Replay.readBits 2 0xab937)) (.tip (Replay.readBits 2 0xab937))) (.node (.tip (Replay.readBits 7 0x400740d81701fc3b857)) (.tip (Replay.readBits 7 0x3605c0a01322584a088)) (.tip (Replay.readBits 7 0x3605c0a01322584a088)) (.tip (Replay.readBits 7 0x3605c0a01322584a088))) (.tip (Replay.readBits 3 0x3fc7b8d7))) (.node (.tip 0x20222000000000) (.node (.tip (Replay.readBits 3 0x1c434829)) (.tip (Replay.readBits 2 0xb1953)) (.tip (Replay.readBits 2 0xb1953)) (.tip (Replay.readBits 2 0xb1953))) (.tip (Replay.readBits 3 0x2e45b839)) (.tip (Replay.readBits 4 0x1922643c849))) (.node (.tip 0x202a0000000000000) (.node (.tip (Replay.readBits 4 0xbd570451022)) (.tip (Replay.readBits 2 0xb8957)) (.tip (Replay.readBits 2 0xb8957)) (.tip (Replay.readBits 2 0xb8957))) (.node (.tip (Replay.readBits 2 0x688c9)) (.tip (Replay.readBits 4 0x1e234467891)) (.tip (Replay.readBits 4 0x1e234467891)) (.tip (Replay.readBits 4 0x1e234467891))) (.tip (Replay.readBits 2 0x2c957f))) (.node (.tip 0x202020200000000000000000) (.tip (Replay.readBits 2 0xbf971)) (.tip (Replay.readBits 3 0x3fc6f8d7)) (.tip (Replay.readBits 3 0x1d0b96a6b)))) (.node (.node (.node (.tip (Replay.readBits 5 0x1710fa1541681d)) (.tip 0x2000000000000020200000) (.tip 0x2000000000000020200000) (.tip 0x2000000000000020200000)) (.tip 0x2282000000000000000000000) (.node (.tip (Replay.readBits 3 0x30450899)) (.tip (Replay.readBits 3 0x2844f891)) (.tip (Replay.readBits 3 0x2844f891)) (.tip (Replay.readBits 3 0x2844f891))) (.tip (Replay.readBits 6 0x800f41d03605c078))) (.node (.node (.tip (Replay.readBits 8 0x2502a03403806e0c014807)) (.tip 0x80028000000080) (.tip 0x80028000000080) (.tip 0x80028000000080)) (.node (.tip (Replay.readBits 4 0xb7964c4e01c)) (.tip (Replay.readBits 4 0xf61ac3182b)) (.tip (Replay.readBits 4 0xf61ac3182b)) (.tip (Replay.readBits 4 0xf61ac3182b))) (.tip (Replay.readBits 4 0x1822f45a8ad)) (.tip (Replay.readBits 6 0x7b8c91821dc24841))) (.node (.tip (Replay.readBits 4 0xfa1041e82d)) (.tip (Replay.readBits 4 0xfe1e43b857)) (.tip (Replay.readBits 7 0x3d86f0d71a43184b056)) (.tip (Replay.readBits 3 0x175ae0a23))) (.node (.tip (Replay.readBits 2 0xa492f)) (.node (.tip (Replay.readBits 4 0x1fa3705684c)) (.tip (Replay.readBits 4 0x1021e438861)) (.tip (Replay.readBits 4 0x1021e438861)) (.tip (Replay.readBits 4 0x1021e438861))) (.node (.tip (Replay.readBits 7 0x4006c0a00fe1802f857)) (.tip (Replay.readBits 3 0x4046e861)) (.tip (Replay.readBits 3 0x4046e861)) (.tip (Replay.readBits 3 0x4046e861))) (.node (.tip (Replay.readBits 9 0x13616c1d82083806e0bc14816)) (.tip (Replay.readBits 4 0x1021e438861)) (.tip (Replay.readBits 4 0x1021e438861)) (.tip (Replay.readBits 4 0x1021e438861))))) (.node (.node (.tip 0x8000000080000000800000) (.node (.tip (Replay.readBits 6 0xa40d10d01602b850)) (.tip (Replay.readBits 4 0x1ba1f42e84d)) (.tip (Replay.readBits 4 0x1ba1f42e84d)) (.tip (Replay.readBits 4 0x1ba1f42e84d))) (.tip (Replay.readBits 4 0x1d22a453829)) (.tip (Replay.readBits 7 0x4007f8f61dc3785f07e))) (.node (.tip (Replay.readBits 8 0x2582b03603c0600b41500c)) (.tip (Replay.readBits 4 0xfe1c43782f)) (.tip (Replay.readBits 4 0x1fe2fc5b8af)) (.tip (Replay.readBits 2 0x5702e))) (.node (.tip (Replay.readBits 4 0xfe1041f81f)) (.node (.tip (Replay.readBits 2 0x36369f)) (.tip (Replay.readBits 2 0xbc941)) (.tip (Replay.readBits 2 0xbc941)) (.tip (Replay.readBits 2 0xbc941))) (.tip (Replay.readBits 3 0x3646a899)) (.tip (Replay.readBits 3 0x8e85d03a))) (.node (.node (.tip (Replay.readBits 8 0x29c3383f85009e1282300e)) (.tip (Replay.readBits 8 0x29c3383705009e1282300e)) (.tip (Replay.readBits 8 0x29c3383705009e1282300e)) (.tip (Replay.readBits 8 0x29c3383705009e1282300e))) (.node (.tip (Replay.readBits 2 0x5088d)) (.tip (Replay.readBits 4 0x12223444811)) (.tip (Replay.readBits 4 0x12223444811)) (.tip (Replay.readBits 4 0x12223444811))) (.tip (Replay.readBits 3 0x3a464869)) (.node (.tip (Replay.readBits 8 0x25c2b83704f07c0c017826)) (.tip (Replay.readBits 4 0x12223444811)) (.tip (Replay.readBits 4 0x12223444811)) (.tip (Replay.readBits 4 0x12223444811)))))) (.node (.node (.node (.node (.tip 0x808080) (.tip 0x808088) (.tip 0x808088) (.tip 0x808088)) (.tip (Replay.readBits 8 0x2a83503a05c0b015422014)) (.node (.tip (Replay.readBits 8 0x1fa3d05d8b816e2d452034)) (.tip (Replay.readBits 4 0x1ae2dc4c897)) (.tip (Replay.readBits 4 0x1ae2dc4c897)) (.tip (Replay.readBits 4 0x1ae2dc4c897))) (.tip (Replay.readBits 3 0x3c4778ed))) (.node (.node (.tip (Replay.readBits 4 0x1fa3745d09e)) (.tip (Replay.readBits 8 0x2382702e03c0400740a00c)) (.tip (Replay.readBits 8 0x2382702e03c0400740a00c)) (.tip (Replay.readBits 8 0x2382702e03c0400740a00c))) (.node (.tip 0x4040000a002a40000000400000040) (.tip (Replay.readBits 2 0xb0941)) (.tip (Replay.readBits 2 0xb0941)) (.tip (Replay.readBits 2 0xb0941))) (.node (.tip (Replay.readBits 8 0x1a0324630c41101e438869)) (.tip (Replay.readBits 7 0x2f05c0b51642904a034)) (.tip (Replay.readBits 7 0x2f05c0b51642904a034)) (.tip (Replay.readBits 7 0x2f05c0b51642904a034))) (.node (.tip (Replay.readBits 2 0x54840)) (.tip (Replay.readBits 3 0x404788c1)) (.tip (Replay.readBits 3 0x404788c1)) (.tip (Replay.readBits 3 0x404788c1)))) (.node (.node (.tip (Replay.readBits 3 0x1ec1e83b)) (.tip 0x20000000000020002000000020000) (.tip 0x20000000000020002000000020000) (.tip 0x20000000000020002000000020000)) (.node (.tip (Replay.readBits 4 0xbcd6f451022)) (.tip (Replay.readBits 2 0xb891d)) (.tip (Replay.readBits 2 0xb891d)) (.tip (Replay.readBits 2 0xb891d))) (.tip (Replay.readBits 7 0x3b0680cd1943104604c)) (.tip (Replay.readBits 2 0x103006))) (.node (.tip (Replay.readBits 2 0xa0919)) (.tip (Replay.readBits 4 0xfe1ec3b83f)) (.tip (Replay.readBits 3 0x3746a85d)) (.tip (Replay.readBits 2 0x3776db)))) (.node (.node (.node (.tip (Replay.readBits 2 0x4780f)) (.tip (Replay.readBits 4 0x12223c0880f)) (.tip (Replay.readBits 4 0x12223c0880f)) (.tip (Replay.readBits 4 0x12223c0880f))) (.node (.tip (Replay.readBits 3 0x3c43085d)) (.tip 0x2028002000000000000000000) (.tip 0x2028002000000000000000000) (.tip 0x2028002000000000000000000)) (.node (.tip (Replay.readBits 2 0x6d89f)) (.tip (Replay.readBits 4 0x1b62744d81b)) (.tip (Replay.readBits 4 0x1b62744d81b)) (.tip (Replay.readBits 4 0x1b62744d81b))) (.tip (Replay.readBits 3 0x3dc6b877))) (.node (.node (.tip (Replay.readBits 8 0x2502a03403806a0c014805)) (.tip 0x20022000000020) (.tip 0x20022000000020) (.tip 0x20022000000020)) (.tip 0x20220000002000000000000000000) (.tip (Replay.readBits 3 0x3045c8a9)) (.tip (Replay.readBits 5 0xef1ae26437857))) (.node (.tip 0x20220020000000000) (.tip (Replay.readBits 4 0xfa1d439855)) (.node (.tip (Replay.readBits 1 0xeb)) (.tip (Replay.readBits 3 0x34464891)) (.tip (Replay.readBits 3 0x34464891)) (.tip (Replay.readBits 3 0x34464891))) (.tip (Replay.readBits 2 0x2d4595))) (.node (.node (.tip (Replay.readBits 8 0x290320340580ae14024807)) (.tip 0x8002800000000000000080) (.tip 0x8002800000000000000080) (.tip 0x8002800000000000000080)) (.tip (Replay.readBits 4 0x1021fc3e841)) (.tip (Replay.readBits 3 0x37c6789f)) (.tip (Replay.readBits 3 0x9c879072)))) (.node (.node (.node (.tip (Replay.readBits 2 0x648a9)) (.tip (Replay.readBits 3 0x2541a815)) (.tip (Replay.readBits 3 0x2541a815)) (.tip (Replay.readBits 3 0x2541a815))) (.node (.tip (Replay.readBits 10 0xb89001fa264388600a01342202d)) (.tip (Replay.readBits 4 0xfa1842e855)) (.tip (Replay.readBits 4 0xfa1842e855)) (.tip (Replay.readBits 4 0xfa1842e855))) (.node (.tip (Replay.readBits 2 0x578ad)) (.tip (Replay.readBits 3 0x2844c891)) (.tip (Replay.readBits 3 0x2844c891)) (.tip (Replay.readBits 3 0x2844c891))) (.tip (Replay.readBits 6 0x800f61e83a05c078))) (.node (.node (.tip (Replay.readBits 7 0x3a06c0d019231844045)) (.tip (Replay.readBits 8 0x24c2983303605c09c11006)) (.tip (Replay.readBits 8 0x24c2983303605c09c11006)) (.tip (Replay.readBits 8 0x24c2983303605c09c11006))) (.tip 0x22020000020000000000000000000) (.tip (Replay.readBits 4 0x1fa3045e8ad)) (.tip (Replay.readBits 5 0xf11921c430849))) (.node (.node (.tip (Replay.readBits 4 0x1822f43e83d)) (.tip (Replay.readBits 4 0x17a1f41e835)) (.tip (Replay.readBits 4 0x17a1f41e835)) (.tip (Replay.readBits 4 0x17a1f41e835))) (.node (.tip (Replay.readBits 2 0x34e675)) (.tip (Replay.readBits 4 0x1ee1e43b837)) (.tip (Replay.readBits 4 0x1ee1e43b837)) (.tip (Replay.readBits 4 0x1ee1e43b837))) (.node (.tip (Replay.readBits 3 0x360648a9)) (.tip (Replay.readBits 7 0x3d86f0d81ae34863096)) (.tip (Replay.readBits 7 0x3d86f0d81ae34863096)) (.tip (Replay.readBits 7 0x3d86f0d81ae34863096))) (.tip (Replay.readBits 2 0x2fd5e7))) (.node (.tip 0x8000000a8000000000000000000) (.tip (Replay.readBits 8 0x3004004087e0f81e038060)) (.tip (Replay.readBits 6 0x800de1b836050060)) (.node (.tip (Replay.readBits 8 0x2e23f84007f0ec1b82f03e)) (.tip (Replay.readBits 8 0x3004004087e0f81e038060)) (.tip (Replay.readBits 8 0x3004004087e0f81e038060)) (.tip (Replay.readBits 8 0x3004004087e0f81e038060))))) (.node (.node (.tip (Replay.readBits 3 0x2644b817)) (.node (.tip (Replay.readBits 7 0x3286307f0e21bc2702e)) (.tip 0x2808080000000000000000000) (.tip 0x2808080000000000000000000) (.tip 0x2808080000000000000000000)) (.node (.tip (Replay.readBits 2 0x568a9)) (.tip (Replay.readBits 3 0x2bc54891)) (.tip (Replay.readBits 3 0x2bc54891)) (.tip (Replay.readBits 3 0x2bc54891))) (.tip (Replay.readBits 4 0x2023fc7e8c1))) (.node (.node (.tip 0x1000001000000000100000000000000021181821000000000) (.tip 0x8000888000000000) (.tip 0x8000888000000000) (.tip 0x8000888000000000)) (.node (.tip (Replay.readBits 4 0x1d03244c888)) (.tip (Replay.readBits 4 0x1de1c43782f)) (.tip (Replay.readBits 4 0x1de1c43782f)) (.tip (Replay.readBits 4 0x1de1c43782f))) (.tip (Replay.readBits 7 0x400608be1782e050040)) (.tip (Replay.readBits 2 0x64048))) (.node (.tip (Replay.readBits 4 0x1021fc2083f)) (.tip (Replay.readBits 4 0xfe1f43d85b)) (.tip (Replay.readBits 3 0x3646a859)) (.tip (Replay.readBits 3 0x193b1ca3b))) (.node (.node (.tip (Replay.readBits 4 0x1be1fc2f856)) (.tip (Replay.readBits 4 0xfe1bc2f84f)) (.tip (Replay.readBits 4 0xfe1bc2f84f)) (.tip (Replay.readBits 4 0xfe1bc2f84f))) (.node (.tip (Replay.readBits 1 0x89)) (.tip (Replay.readBits 4 0x14224444811)) (.tip (Replay.readBits 4 0x14224444811)) (.tip (Replay.readBits 4 0x14224444811))) (.tip (Replay.readBits 4 0x1fa3c4768ad)) (.node (.tip (Replay.readBits 7 0x4604c0580aa0e01a820)) (.tip (Replay.readBits 4 0x14224444811)) (.tip (Replay.readBits 4 0x14224444811)) (.tip (Replay.readBits 4 0x14224444811))))))) (.node (.node (.node (.node (.node (.tip (Replay.readBits 5 0x64eb2a36c51022)) (.tip (Replay.readBits 1 0x222)) (.tip 0x4000000) (.tip 0x4000000)) (.node (.tip (Replay.readBits 9 0x17c1f82003e8740c21342082d)) (.tip 0x282000000000000020000) (.tip 0x282000000000000020000) (.tip 0x282000000000000020000)) (.node (.tip (Replay.readBits 2 0x5d89d)) (.tip (Replay.readBits 3 0x34448811)) (.tip (Replay.readBits 3 0x34448811)) (.tip (Replay.readBits 3 0x34448811))) (.tip (Replay.readBits 4 0x1fa3b46686d))) (.node (.node (.tip (Replay.readBits 4 0x1e21842f857)) (.tip (Replay.readBits 6 0x8c0580700800b014)) (.tip (Replay.readBits 6 0x8c0580700800b014)) (.tip (Replay.readBits 6 0x8c0580700800b014))) (.tip (Replay.readBits 4 0x1be1fc3085f)) (.node (.tip (Replay.readBits 2 0x788c1)) (.tip (Replay.readBits 3 0x3c456891)) (.tip (Replay.readBits 3 0x3c456891)) (.tip (Replay.readBits 3 0x3c456891))) (.tip (Replay.readBits 3 0x4047f8c1))) (.node (.node (.tip (Replay.readBits 4 0x1a01f43886d)) (.tip (Replay.readBits 4 0xfe1bc1f82f)) (.tip (Replay.readBits 4 0xfe1bc1f82f)) (.tip (Replay.readBits 4 0xfe1bc1f82f))) (.tip (Replay.readBits 4 0x1e22043886f)) (.node (.tip (Replay.readBits 4 0x1e21fc3886f)) (.tip (Replay.readBits 3 0x38c41843)) (.tip (Replay.readBits 3 0x38c41843)) (.tip (Replay.readBits 3 0x38c41843))) (.tip (Replay.readBits 2 0x78070))) (.node (.node (.tip (Replay.readBits 6 0x8c0b913015c1c020)) (.tip (Replay.readBits 4 0x1822042083d)) (.tip (Replay.readBits 4 0x1822042083d)) (.tip (Replay.readBits 4 0x1822042083d))) (.tip (Replay.readBits 8 0x2f83f04007d0f41b02e03c)) (.tip (Replay.readBits 3 0x36464899)) (.tip (Replay.readBits 2 0x344675)))) (.node (.node (.node (.tip (Replay.readBits 3 0x3fc78041)) (.tip 0x20000000000000022020) (.tip 0x20000000000000022020) (.tip 0x20000000000000022020)) (.tip 0x800000008800800000000000000000) (.node (.tip (Replay.readBits 10 0x780a81001fc388680a00dc17829)) (.tip (Replay.readBits 5 0xb613c2604b816)) (.tip (Replay.readBits 5 0xb613c2604b816)) (.tip (Replay.readBits 5 0xb613c2604b816))) (.tip (Replay.readBits 3 0x3c474871))) (.node (.node (.tip (Replay.readBits 6 0x800d81ae33c50060)) (.tip 0x220020000) (.tip 0x220020000) (.tip 0x220020000)) (.node (.tip (Replay.readBits 2 0x35867)) (.tip (Replay.readBits 4 0x1c61cc32863)) (.tip (Replay.readBits 4 0x1c61cc32863)) (.tip (Replay.readBits 4 0x1c61cc32863))) (.tip (Replay.readBits 7 0x3d85f0b816e2c853036)) (.tip (Replay.readBits 5 0xd717a2642b83d))) (.node (.node (.tip (Replay.readBits 6 0x7f8e81b02e05b878)) (.tip (Replay.readBits 8 0x2682d03a03c0700d419014)) (.tip (Replay.readBits 8 0x2682d03a03c0700d419014)) (.tip (Replay.readBits 8 0x2682d03a03c0700d419014))) (.node (.tip (Replay.readBits 4 0xbd16fc51022)) (.tip (Replay.readBits 2 0xb8935)) (.tip (Replay.readBits 2 0xb8935)) (.tip (Replay.readBits 2 0xb8935))) (.node (.tip 0x41000000000000004100000000004181820000004000) (.tip (Replay.readBits 7 0x3b86f0cf1943184704e)) (.tip (Replay.readBits 7 0x3b86f0cf1943184704e)) (.tip (Replay.readBits 7 0x3b86f0cf1943184704e))) (.tip (Replay.readBits 3 0x15529fa0b))) (.node (.tip 0x2022200000000000000000) (.tip (Replay.readBits 8 0x2fc3f84007f0f41d83703e)) (.node (.tip (Replay.readBits 5 0xb613c2604b837)) (.tip (Replay.readBits 4 0x1ba3546685d)) (.tip (Replay.readBits 4 0x1ba3546685d)) (.tip (Replay.readBits 4 0x1ba3546685d))) (.tip (Replay.readBits 3 0x1c6381a65)))) (.node (.node (.node (.tip (Replay.readBits 4 0x1fe30434021)) (.tip (Replay.readBits 4 0x1220c410811)) (.tip (Replay.readBits 4 0x1220c410811)) (.tip (Replay.readBits 4 0x1220c410811))) (.node (.tip (Replay.readBits 3 0x3b43684d)) (.tip (Replay.readBits 4 0x1b21642a849)) (.tip (Replay.readBits 4 0x1b21642a849)) (.tip (Replay.readBits 4 0x1b21642a849))) (.node (.tip (Replay.readBits 8 0x2e03c04007f0e21b027830)) (.tip (Replay.readBits 4 0x1422744d895)) (.tip (Replay.readBits 4 0x1422744d895)) (.tip (Replay.readBits 4 0x1422744d895))) (.node (.tip (Replay.readBits 4 0x19e1f43886d)) (.tip (Replay.readBits 3 0x3dc7a8b9)) (.tip (Replay.readBits 3 0x3dc7a8b9)) (.tip (Replay.readBits 3 0x3dc7a8b9)))) (.node (.node (.tip (Replay.readBits 7 0x4a05406806a0c014826)) (.tip 0x220022000000000) (.tip 0x220022000000000) (.tip 0x220022000000000)) (.node (.tip (Replay.readBits 3 0x3f47884c)) (.tip 0x20200000002000000020000000000) (.tip 0x20200000002000000020000000000) (.tip 0x20200000002000000020000000000)) (.node (.tip (Replay.readBits 1 0xc7)) (.tip (Replay.readBits 4 0x17a2ec5989b)) (.tip (Replay.readBits 4 0x17a2ec5989b)) (.tip (Replay.readBits 4 0x17a2ec5989b))) (.tip (Replay.readBits 6 0x6b8c116e15c20837))) (.node (.tip (Replay.readBits 3 0x1e420839)) (.tip (Replay.readBits 4 0xfa1d432855)) (.tip (Replay.readBits 7 0x3706c0d51a43104a054)) (.tip (Replay.readBits 3 0x16f2d3a1f))) (.node (.tip (Replay.readBits 7 0x520640580a012423044)) (.tip (Replay.readBits 4 0x1021fc38841)) (.tip (Replay.readBits 3 0x37c6e8d9)) (.node (.tip (Replay.readBits 6 0x7e8f11b035450060)) (.tip (Replay.readBits 2 0x3d4795)) (.tip (Replay.readBits 2 0x3d4795)) (.tip (Replay.readBits 2 0x3d4795))))) (.node (.node (.node (.tip (Replay.readBits 7 0x5c0780800fe1a02802f)) (.tip (Replay.readBits 2 0x8a903)) (.tip (Replay.readBits 2 0x8a903)) (.tip (Replay.readBits 2 0x8a903))) (.node (.tip (Replay.readBits 5 0xf11101e434829)) (.tip (Replay.readBits 4 0x1ba1f43085d)) (.tip (Replay.readBits 4 0x1ba1f43085d)) (.tip (Replay.readBits 4 0x1ba1f43085d))) (.tip (Replay.readBits 4 0x16a2b452825)) (.node (.tip (Replay.readBits 7 0x378680cf1943184f84e)) (.tip (Replay.readBits 7 0x3f07d8f21d43685d07a)) (.tip (Replay.readBits 7 0x3f07d8f21d43685d07a)) (.tip (Replay.readBits 7 0x3f07d8f21d43685d07a)))) (.node (.node (.tip 0x1000000000000000000000120000121224100004000) (.tip (Replay.readBits 7 0x4a0540380600a413024)) (.tip (Replay.readBits 7 0x4a0540380600a413024)) (.tip (Replay.readBits 7 0x4a0540380600a413024))) (.node (.tip (Replay.readBits 7 0x4007e8e81aa2e04c878)) (.tip (Replay.readBits 4 0x1da1c43684d)) (.tip (Replay.readBits 4 0x1da1c43684d)) (.tip (Replay.readBits 4 0x1da1c43684d))) (.tip (Replay.readBits 4 0x1fa2f45a83d)) (.tip 0x800000000)) (.node (.tip (Replay.readBits 4 0xfe1041f83b)) (.tip (Replay.readBits 4 0x1ee1fc3b857)) (.node (.tip (Replay.readBits 4 0x1ec3786c056)) (.tip (Replay.readBits 3 0x3646b8d5)) (.tip (Replay.readBits 3 0x3646b8d5)) (.tip (Replay.readBits 3 0x3646b8d5))) (.tip (Replay.readBits 2 0x3095ff))) (.node (.node (.tip (Replay.readBits 7 0x3d05c0a91281f42083d)) (.tip (Replay.readBits 8 0x2983303605c0a01342500c)) (.tip (Replay.readBits 8 0x2983303605c0a01342500c)) (.tip (Replay.readBits 8 0x2983303605c0a01342500c))) (.node (.tip (Replay.readBits 5 0xf10fa1b43584c)) (.tip (Replay.readBits 4 0x19a2b44888d)) (.tip (Replay.readBits 4 0x19a2b44888d)) (.tip (Replay.readBits 4 0x19a2b44888d))) (.node (.tip 0x40450000000040000000400000050) (.tip (Replay.readBits 3 0x39c71863)) (.tip (Replay.readBits 3 0x39c71863)) (.tip (Replay.readBits 3 0x39c71863))) (.node (.tip (Replay.readBits 9 0x1401802003f8410700c017820)) (.tip (Replay.readBits 4 0x19a2b44888d)) (.tip (Replay.readBits 4 0x19a2b44888d)) (.tip (Replay.readBits 4 0x19a2b44888d)))))) (.node (.node (.node (.node (.tip (Replay.readBits 1 0xd1)) (.tip (Replay.readBits 8 0x2801fc3884107c0f01c020)) (.tip 0x10000) (.tip 0x10000)) (.node (.tip (Replay.readBits 3 0x1c42884d)) (.tip 0x2000220000000000000020000) (.tip 0x2000220000000000000020000) (.tip 0x2000220000000000000020000)) (.node (.tip 0xa8000000000000040000000450000050) (.tip (Replay.readBits 4 0x1aa2644a815)) (.tip (Replay.readBits 4 0x1aa2644a815)) (.tip (Replay.readBits 4 0x1aa2644a815))) (.tip (Replay.readBits 4 0x1e23bc678af))) (.node (.node (.tip (Replay.readBits 7 0x500788800fe1041c020)) (.tip (Replay.readBits 4 0x13616c0e81b)) (.tip (Replay.readBits 4 0x13616c0e81b)) (.tip (Replay.readBits 4 0x13616c0e81b))) (.node (.tip (Replay.readBits 6 0x7e8d81a033460860)) (.tip (Replay.readBits 4 0x1be1fc2f84f)) (.tip (Replay.readBits 4 0x1be1fc2f84f)) (.tip (Replay.readBits 4 0x1be1fc2f84f))) (.tip (Replay.readBits 4 0x1762dc5a8b3)) (.tip (Replay.readBits 3 0x4047e8f1))) (.node (.node (.tip (Replay.readBits 3 0x1c41882f)) (.tip 0x20002800000020000) (.tip 0x20002800000020000) (.tip 0x20002800000020000)) (.tip (Replay.readBits 8 0x2e03c0400710dc1b028030)) (.tip (Replay.readBits 7 0x3a0680c918c31044048)) (.node (.tip (Replay.readBits 8 0x2502a01c0350600b414826)) (.tip (Replay.readBits 4 0x1a83302a04c)) (.tip (Replay.readBits 4 0x1a83302a04c)) (.tip (Replay.readBits 4 0x1a83302a04c)))) (.node (.tip (Replay.readBits 8 0x2803004004107c0e018020)) (.node (.tip (Replay.readBits 2 0x3776c7)) (.tip (Replay.readBits 2 0xbe919)) (.tip (Replay.readBits 2 0xbe919)) (.tip (Replay.readBits 2 0xbe919))) (.tip (Replay.readBits 3 0x3746d8d5)) (.tip (Replay.readBits 2 0x35869d)))) (.node (.node (.node (.tip (Replay.readBits 5 0xd011c1c43782f)) (.tip (Replay.readBits 7 0x4304604c05807006804)) (.tip (Replay.readBits 7 0x4304604c05807006804)) (.tip (Replay.readBits 7 0x4304604c05807006804))) (.tip (Replay.readBits 4 0xfe1dc2f857)) (.node (.tip (Replay.readBits 8 0x2e22003085e0b816028020)) (.tip (Replay.readBits 3 0x2e44c897)) (.tip (Replay.readBits 3 0x2e44c897)) (.tip (Replay.readBits 3 0x2e44c897))) (.tip (Replay.readBits 3 0x3f47a875))) (.node (.node (.tip 0x2000000000000000200000000) (.tip 0x2000000000000000200020000) (.tip 0x2000000000000000200020000) (.tip 0x2000000000000000200020000)) (.node (.tip (Replay.readBits 7 0x4a0540680700dc17829)) (.tip (Replay.readBits 8 0x2c41c8350660c818c21022)) (.tip (Replay.readBits 8 0x2c41c8350660c818c21022)) (.tip (Replay.readBits 8 0x2c41c8350660c818c21022))) (.tip (Replay.readBits 3 0x3045c8b7)) (.tip (Replay.readBits 4 0x1822643c841))) (.node (.node (.tip (Replay.readBits 8 0x280300400410780dc18020)) (.tip 0x28280000000000000) (.tip 0x28280000000000000) (.tip 0x28280000000000000)) (.tip (Replay.readBits 2 0xb894d)) (.node (.tip (Replay.readBits 4 0x1b01c434829)) (.tip (Replay.readBits 4 0x1fe3bc6f8cf)) (.tip (Replay.readBits 4 0x1fe3bc6f8cf)) (.tip (Replay.readBits 4 0x1fe3bc6f8cf))) (.tip (Replay.readBits 1 0x212))) (.node (.tip 0x2002200000000000000020) (.tip (Replay.readBits 2 0xbf941)) (.tip (Replay.readBits 3 0x37c6d8cf)) (.tip (Replay.readBits 3 0x1cbb8ca67)))) (.node (.node (.node (.tip 0x2000000000000) (.tip (Replay.readBits 3 0x24418811)) (.tip (Replay.readBits 3 0x24418811)) (.tip (Replay.readBits 3 0x24418811))) (.node (.tip (Replay.readBits 5 0xe81b034064899)) (.tip (Replay.readBits 3 0x1e42c849)) (.tip (Replay.readBits 3 0x1e42c849)) (.tip (Replay.readBits 3 0x1e42c849))) (.node (.tip (Replay.readBits 6 0x3265951742884f022)) (.tip (Replay.readBits 4 0x1ba2f44e89b)) (.tip (Replay.readBits 4 0x1ba2f44e89b)) (.tip (Replay.readBits 4 0x1ba2f44e89b))) (.tip (Replay.readBits 3 0x4047a8e9))) (.node (.node (.tip (Replay.readBits 9 0x5942502a01c03505e0b414804)) (.tip 0x828000000080) (.tip 0x828000000080) (.tip 0x828000000080)) (.node (.tip (Replay.readBits 9 0x14c1983045e8710b81402200c)) (.tip (Replay.readBits 4 0x1d21a424829)) (.tip (Replay.readBits 4 0x1d21a424829)) (.tip (Replay.readBits 4 0x1d21a424829))) (.tip (Replay.readBits 4 0x1fa3045e8bb)) (.tip (Replay.readBits 6 0x668c918213424841))) (.node (.tip (Replay.readBits 4 0xfa1041e83b)) (.node (.tip (Replay.readBits 4 0x1bc3404704e)) (.tip (Replay.readBits 4 0x1ea1f43a835)) (.tip (Replay.readBits 4 0x1ea1f43a835)) (.tip (Replay.readBits 4 0x1ea1f43a835))) (.node (.tip (Replay.readBits 6 0x6e0d01943104604c)) (.tip (Replay.readBits 4 0x1ee37c6b897)) (.tip (Replay.readBits 4 0x1ee37c6b897)) (.tip (Replay.readBits 4 0x1ee37c6b897))) (.tip (Replay.readBits 3 0x88851022))) (.node (.tip (Replay.readBits 2 0xa4919)) (.node (.tip (Replay.readBits 3 0x3a064899)) (.tip (Replay.readBits 4 0x1021f438861)) (.tip (Replay.readBits 4 0x1021f438861)) (.tip (Replay.readBits 4 0x1021f438861))) (.tip (Replay.readBits 3 0x4046f8d1)) (.node (.tip (Replay.readBits 9 0x12c1581b01e0350600b41480c)) (.tip (Replay.readBits 4 0x1021f438861)) (.tip (Replay.readBits 4 0x1021f438861)) (.tip (Replay.readBits 4 0x1021f438861))))) (.node (.node (.tip (Replay.readBits 3 0x25c0f817)) (.tip (Replay.readBits 4 0xfa1742a81d)) (.node (.tip (Replay.readBits 8 0x2803003e84106e0c017820)) (.tip (Replay.readBits 4 0x16e2bc53827)) (.tip (Replay.readBits 4 0x16e2bc53827)) (.tip (Replay.readBits 4 0x16e2bc53827))) (.tip (Replay.readBits 7 0x4007e8f41d83705e07c))) (.node (.tip (Replay.readBits 2 0x94919)) (.node (.tip (Replay.readBits 3 0x3c45784e)) (.tip (Replay.readBits 4 0x1da1b42682d)) (.tip (Replay.readBits 4 0x1da1b42682d)) (.tip (Replay.readBits 4 0x1da1b42682d))) (.tip (Replay.readBits 4 0x1822fc5b89f)) (.tip (Replay.readBits 2 0x5602c))) (.node (.tip 0x28000800080000000) (.tip (Replay.readBits 3 0x1e434839)) (.tip (Replay.readBits 3 0x3646b859)) (.tip (Replay.readBits 2 0x31b623))) (.node (.tip (Replay.readBits 2 0xa6949)) (.node (.tip (Replay.readBits 1 0x8f)) (.tip (Replay.readBits 4 0x14224447811)) (.tip (Replay.readBits 4 0x14224447811)) (.tip (Replay.readBits 4 0x14224447811))) (.tip (Replay.readBits 3 0x3c4748a9)) (.node (.tip (Replay.readBits 9 0x1701e02003f8710d01401802f)) (.tip (Replay.readBits 4 0x14224447811)) (.tip (Replay.readBits 4 0x14224447811)) (.tip (Replay.readBits 4 0x14224447811)))))) (.node (.node (.node (.node (.tip 0x2020000000000000000010000000040010102400200040) (.tip 0x2000200028) (.tip 0x2000200028) (.tip 0x2000200028)) (.node (.tip (Replay.readBits 3 0x3c46c048)) (.tip 0x20002000200000000000000020000) (.tip 0x20002000200000000000000020000) (.tip 0x20002000200000000000000020000)) (.node (.tip (Replay.readBits 9 0x14c1fa3743e0710aa1342482d)) (.tip (Replay.readBits 4 0x1ea3545a895)) (.tip (Replay.readBits 4 0x1ea3545a895)) (.tip (Replay.readBits 4 0x1ea3545a895))) (.tip (Replay.readBits 7 0x3f8778ea1cc3385706e))) (.node (.node (.tip (Replay.readBits 6 0x940a80d00dc17829)) (.tip (Replay.readBits 4 0x13a26c0e81b)) (.tip (Replay.readBits 4 0x13a26c0e81b)) (.tip (Replay.readBits 4 0x13a26c0e81b))) (.tip (Replay.readBits 8 0x2c02003085e0b816028020)) (.tip (Replay.readBits 7 0x3d05e0b816a2904a034)) (.tip (Replay.readBits 2 0x808c1))) (.node (.node (.tip 0x20002020000000000) (.tip 0x20000000000000002200000020000) (.tip 0x20000000000000002200000020000) (.tip 0x20000000000000002200000020000)) (.tip (Replay.readBits 8 0x2e02003886e0d81a028030)) (.tip (Replay.readBits 3 0x3a46c8c9)) (.tip (Replay.readBits 4 0x1f83503e054))) (.node (.tip (Replay.readBits 8 0x2803002083e0780e018020)) (.node (.tip (Replay.readBits 4 0x1a01fc3886f)) (.tip (Replay.readBits 2 0xbe955)) (.tip (Replay.readBits 2 0xbe955)) (.tip (Replay.readBits 2 0xbe955))) (.tip (Replay.readBits 3 0x3746a8cd)) (.tip (Replay.readBits 2 0x36c6c5)))) (.node (.node (.node (.tip 0x800080008000) (.tip 0x800080028000) (.tip 0x800080028000) (.tip 0x800080028000)) (.tip 0x2a002000000000000000000) (.tip (Replay.readBits 3 0x3645c899)) (.tip (Replay.readBits 3 0x3fc7b8b7))) (.node (.tip 0x222000000020) (.node (.tip (Replay.readBits 6 0x3a17031cc39033064)) (.tip (Replay.readBits 8 0x2cc3983b06e0d019c23026)) (.tip (Replay.readBits 8 0x2cc3983b06e0d019c23026)) (.tip (Replay.readBits 8 0x2cc3983b06e0d019c23026))) (.tip (Replay.readBits 3 0x3045c8b5)) (.tip (Replay.readBits 5 0xd519a2642a84d))) (.node (.tip 0x20280020000000000) (.tip (Replay.readBits 2 0xb8961)) (.node (.tip (Replay.readBits 3 0x3c4688c9)) (.tip (Replay.readBits 4 0x1a233464891)) (.tip (Replay.readBits 4 0x1a233464891)) (.tip (Replay.readBits 4 0x1a233464891))) (.tip (Replay.readBits 2 0x2ca581))) (.node (.tip 0x8082800000000000000000) (.tip (Replay.readBits 2 0xbf97d)) (.tip (Replay.readBits 3 0x37c6b89f)) (.node (.tip (Replay.readBits 10 0xbc0800fe1f43c8680920e01b835)) (.tip (Replay.readBits 3 0x1d1397a6b)) (.tip (Replay.readBits 3 0x1d1397a6b)) (.tip (Replay.readBits 3 0x1d1397a6b))))) (.node (.node (.node (.tip (Replay.readBits 4 0x1e23b43e86d)) (.tip 0x20000000200020) (.tip 0x20000000200020) (.tip 0x20000000200020)) (.tip 0x282020000000000000000000) (.node (.tip (Replay.readBits 2 0x50899)) (.tip (Replay.readBits 4 0x1822844e891)) (.tip (Replay.readBits 4 0x1822844e891)) (.tip (Replay.readBits 4 0x1822844e891))) (.tip (Replay.readBits 6 0x800f61d03605c078))) (.node (.tip 0x80000000000080028000000000) (.node (.tip (Replay.readBits 9 0x17c1f82003f87d0e81c43585c)) (.tip (Replay.readBits 4 0xfa1c43686b)) (.tip (Replay.readBits 4 0xfa1c43686b)) (.tip (Replay.readBits 4 0xfa1c43686b))) (.tip (Replay.readBits 4 0x1822f45a89d)) (.tip (Replay.readBits 5 0xd71821e42b841))) (.node (.tip (Replay.readBits 4 0xfa1041e81d)) (.tip (Replay.readBits 4 0xfe1e43b837)) (.tip (Replay.readBits 7 0x3d86c0d71a43184b056)) (.tip (Replay.readBits 2 0x2f35d3))) (.node (.tip (Replay.readBits 2 0xa4937)) (.node (.tip (Replay.readBits 7 0x3a06c0d0192318620a1)) (.tip (Replay.readBits 4 0x1021e438841)) (.tip (Replay.readBits 4 0x1021e438841)) (.tip (Replay.readBits 4 0x1021e438841))) (.tip (Replay.readBits 6 0x800dc1b034050060)) (.node (.tip (Replay.readBits 8 0x2e22702e03c0400740a00c)) (.tip (Replay.readBits 4 0x1021e438841)) (.tip (Replay.readBits 4 0x1021e438841)) (.tip (Replay.readBits 4 0x1021e438841))))) (.node (.node (.tip (Replay.readBits 3 0x25c1b817)) (.node (.tip (Replay.readBits 6 0x940a80d00e018024)) (.tip (Replay.readBits 8 0x2b83703005d0b41502601c)) (.tip (Replay.readBits 8 0x2b83703005d0b41502601c)) (.tip (Replay.readBits 8 0x2b83703005d0b41502601c))) (.node (.tip (Replay.readBits 6 0x800de1ae3404c860)) (.tip (Replay.readBits 7 0x3a05c0a914c29044028)) (.tip (Replay.readBits 7 0x3a05c0a914c29044028)) (.tip (Replay.readBits 7 0x3a05c0a914c29044028))) (.node (.tip (Replay.readBits 4 0x1682844a814)) (.tip (Replay.readBits 7 0x4007f8fa1ec3785f07e)) (.tip (Replay.readBits 7 0x4007f8fa1ec3785f07e)) (.tip (Replay.readBits 7 0x4007f8fa1ec3785f07e)))) (.node (.node (.tip (Replay.readBits 12 0x26a300560a81001041e03805e0b414824)) (.tip (Replay.readBits 8 0x2582b01e03005a0a81200c)) (.tip (Replay.readBits 8 0x2582b01e03005a0a81200c)) (.tip (Replay.readBits 8 0x2582b01e03005a0a81200c))) (.tip (Replay.readBits 4 0x1de1fc3886f)) (.tip (Replay.readBits 4 0x1fe2fc5b83f)) (.tip (Replay.readBits 2 0x5a034))) (.node (.tip (Replay.readBits 4 0x17e1fc2083f)) (.node (.tip (Replay.readBits 4 0xdddb146d05a)) (.tip (Replay.readBits 2 0xbc971)) (.tip (Replay.readBits 2 0xbc971)) (.tip (Replay.readBits 2 0xbc971))) (.node (.tip (Replay.readBits 2 0x78840)) (.tip (Replay.readBits 3 0x3646a8c9)) (.tip (Replay.readBits 3 0x3646a8c9)) (.tip (Replay.readBits 3 0x3646a8c9))) (.tip (Replay.readBits 2 0x326639))) (.node (.node (.tip 0x42000040400000450200040) (.tip (Replay.readBits 8 0x29c3382f05009e1282300e)) (.tip (Replay.readBits 8 0x29c3382f05009e1282300e)) (.tip (Replay.readBits 8 0x29c3382f05009e1282300e))) (.node (.tip (Replay.readBits 1 0x8d)) (.tip (Replay.readBits 4 0x14224446811)) (.tip (Replay.readBits 4 0x14224446811)) (.tip (Replay.readBits 4 0x14224446811))) (.tip (Replay.readBits 3 0x3a454869)) (.node (.tip (Replay.readBits 6 0x648b81402644b094)) (.tip (Replay.readBits 4 0x14224446811)) (.tip (Replay.readBits 4 0x14224446811)) (.tip (Replay.readBits 4 0x14224446811)))))) (.node (.node (.node (.node (.tip 0x8000800080) (.tip 0x8000800088) (.tip 0x8000800088) (.tip 0x8000800088)) (.tip (Replay.readBits 8 0x2a83503a05c0b015429044)) (.node (.tip (Replay.readBits 9 0x6ee1b42884f09c0b40880f01c)) (.tip (Replay.readBits 4 0x16e27c4b817)) (.tip (Replay.readBits 4 0x16e27c4b817)) (.tip (Replay.readBits 4 0x16e27c4b817))) (.tip (Replay.readBits 4 0x1e23bc76871))) (.node (.node (.tip (Replay.readBits 8 0x29c3383705e0ae13c2480e)) (.tip (Replay.readBits 8 0x23c2782f03e04007c0b00e)) (.tip (Replay.readBits 8 0x23c2782f03e04007c0b00e)) (.tip (Replay.readBits 8 0x23c2782f03e04007c0b00e))) (.node (.tip (Replay.readBits 7 0x400740d81ae2e05b878)) (.tip (Replay.readBits 2 0xb0949)) (.tip (Replay.readBits 2 0xb0949)) (.tip (Replay.readBits 2 0xb0949))) (.node (.tip (Replay.readBits 3 0x3704604c)) (.tip (Replay.readBits 4 0x1722dc4b837)) (.tip (Replay.readBits 4 0x1722dc4b837)) (.tip (Replay.readBits 4 0x1722dc4b837))) (.node (.tip (Replay.readBits 7 0x4007a0d81702a43c070)) (.tip (Replay.readBits 5 0xd712e1e42b817)) (.tip (Replay.readBits 5 0xd712e1e42b817)) (.tip (Replay.readBits 5 0xd712e1e42b817)))) (.node (.node (.tip (Replay.readBits 7 0x4a0540680820d416829)) (.tip 0x800000000000000a8000000000000) (.tip 0x800000000000000a8000000000000) (.tip 0x800000000000000a8000000000000)) (.node (.tip (Replay.readBits 6 0x8c0980b015c20837)) (.tip (Replay.readBits 2 0xb891f)) (.tip (Replay.readBits 2 0xb891f)) (.tip (Replay.readBits 2 0xb891f))) (.tip (Replay.readBits 7 0x370680cd1943104604c)) (.tip (Replay.readBits 2 0x29f52b))) (.node (.tip (Replay.readBits 2 0xa0929)) (.tip (Replay.readBits 4 0xfe1ec2f83f)) (.tip (Replay.readBits 3 0x3f46e8cd)) (.tip (Replay.readBits 3 0x1bbb6ca5b)))) (.node (.node (.node (.tip 0xa000) (.tip (Replay.readBits 4 0x1220440780d)) (.tip (Replay.readBits 4 0x1220440780d)) (.tip (Replay.readBits 4 0x1220440780d))) (.node (.tip (Replay.readBits 4 0x1ac2784c097)) (.tip 0x2028000000000000000000000) (.tip 0x2028000000000000000000000) (.tip 0x2028000000000000000000000)) (.node (.tip (Replay.readBits 8 0x2fc3f84007f0f41b82b83e)) (.tip (Replay.readBits 4 0x17627c4d81b)) (.tip (Replay.readBits 4 0x17627c4d81b)) (.tip (Replay.readBits 4 0x17627c4d81b))) (.tip (Replay.readBits 3 0x3dc5b877))) (.node (.node (.tip 0x404000000000400a002a400000050) (.tip 0x20000000000020022000000000) (.tip 0x20000000000020022000000000) (.tip 0x20000000000020022000000000)) (.tip 0x220000002000000020000000000) (.node (.tip (Replay.readBits 4 0x1b81f43886d)) (.tip (Replay.readBits 3 0x3045c899)) (.tip (Replay.readBits 3 0x3045c899)) (.tip (Replay.readBits 3 0x3045c899))) (.tip (Replay.readBits 5 0xf11ae26438857))) (.node (.node (.tip (Replay.readBits 7 0x4604c0580aa1041a820)) (.tip 0x20220000000000000) (.tip 0x20220000000000000) (.tip 0x20220000000000000)) (.node (.tip (Replay.readBits 2 0x3095eb)) (.tip (Replay.readBits 4 0xfa1d439835)) (.tip (Replay.readBits 4 0xfa1d439835)) (.tip (Replay.readBits 4 0xfa1d439835))) (.node (.tip (Replay.readBits 2 0x397a6b)) (.tip (Replay.readBits 4 0x1e234464891)) (.tip (Replay.readBits 4 0x1e234464891)) (.tip (Replay.readBits 4 0x1e234464891))) (.tip (Replay.readBits 3 0x16a2c9a1d))) (.node (.tip (Replay.readBits 7 0x520640680b014024844)) (.tip (Replay.readBits 4 0x1021fc3c871)) (.tip (Replay.readBits 3 0x37c6785f)) (.node (.tip (Replay.readBits 6 0x800dc1b03404c860)) (.tip (Replay.readBits 2 0x3b6759)) (.tip (Replay.readBits 2 0x3b6759)) (.tip (Replay.readBits 2 0x3b6759))))) (.node (.node (.tip (Replay.readBits 3 0x2542a815)) (.tip 0x2202000000000000020000000) (.node (.tip (Replay.readBits 2 0x578a9)) (.tip (Replay.readBits 3 0x30450891)) (.tip (Replay.readBits 3 0x30450891)) (.tip (Replay.readBits 3 0x30450891))) (.tip (Replay.readBits 6 0x800f61e83a06c078))) (.node (.node (.tip (Replay.readBits 5 0x12708408803004)) (.tip (Replay.readBits 2 0x93903)) (.tip (Replay.readBits 2 0x93903)) (.tip (Replay.readBits 2 0x93903))) (.tip (Replay.readBits 4 0xfa1c43684d)) (.tip (Replay.readBits 4 0x1822f45683d)) (.tip (Replay.readBits 4 0x1921e430849))) (.node (.node (.tip (Replay.readBits 7 0x3786c0d71a43183b856)) (.tip (Replay.readBits 4 0xfa0f41681d)) (.tip (Replay.readBits 4 0xfa0f41681d)) (.tip (Replay.readBits 4 0xfa0f41681d))) (.tip (Replay.readBits 4 0xfe1dc39837)) (.tip (Replay.readBits 3 0x37c6c8d7)) (.tip (Replay.readBits 2 0x2fe5e9))) (.node (.tip (Replay.readBits 7 0x5286506a0b413025842)) (.node (.tip (Replay.readBits 4 0xc9979c5d03a)) (.tip (Replay.readBits 2 0xc0903)) (.tip (Replay.readBits 2 0xc0903)) (.tip (Replay.readBits 2 0xc0903))) (.tip (Replay.readBits 6 0x6f0dc1b034050060)) (.node (.tip (Replay.readBits 12 0x1fc3c04007f0ec1c4370680bc1401f030)) (.tip (Replay.readBits 2 0xc0903)) (.tip (Replay.readBits 2 0xc0903)) (.tip (Replay.readBits 2 0xc0903))))) (.node (.node (.tip (Replay.readBits 6 0x8c0980b00e010014)) (.tip (Replay.readBits 4 0xfe1842f857)) (.node (.tip (Replay.readBits 2 0x608ad)) (.tip (Replay.readBits 3 0x30457891)) (.tip (Replay.readBits 3 0x30457891)) (.tip (Replay.readBits 3 0x30457891))) (.tip (Replay.readBits 3 0x4047f8f1))) (.node (.tip 0x8000000000000000888000000000) (.tip (Replay.readBits 4 0xfe1bc2782f)) (.node (.tip (Replay.readBits 1 0xd3)) (.tip (Replay.readBits 3 0x38c62883)) (.tip (Replay.readBits 3 0x38c62883)) (.tip (Replay.readBits 3 0x38c62883))) (.tip (Replay.readBits 2 0x6604c))) (.node (.tip 0x2a200000000000000) (.tip (Replay.readBits 4 0xfe1f43d83b)) (.tip (Replay.readBits 2 0x6c8c9)) (.tip (Replay.readBits 2 0x33064d))) (.node (.tip (Replay.readBits 2 0xa7919)) (.node (.tip 0x40440000000040000222400000040) (.tip (Replay.readBits 3 0x24444811)) (.tip (Replay.readBits 3 0x24444811)) (.tip (Replay.readBits 3 0x24444811))) (.tip (Replay.readBits 4 0x1fa3c47686d)) (.node (.tip (Replay.readBits 7 0x4a0540710920e014824)) (.tip (Replay.readBits 3 0x24444811)) (.tip (Replay.readBits 3 0x24444811)) (.tip (Replay.readBits 3 0x24444811))))))) (.node (.node (.node (.node (.node (.tip (Replay.readBits 3 0x37c6e8db)) (.tip (Replay.readBits 14 0xa60cc0f61b02e04d0921081d0220420780e006)) (.tip (Replay.readBits 1 0x9a)) (.tip (Replay.readBits 1 0x9a))) (.node (.tip (Replay.readBits 7 0x5043884f0600bc1000c)) (.tip 0x2000280000000000000020000) (.tip 0x2000280000000000000020000) (.tip 0x2000280000000000000020000)) (.tip (Replay.readBits 4 0x16a2744c895)) (.node (.tip (Replay.readBits 6 0x2df59313c2700f01c)) (.tip (Replay.readBits 4 0x1fa3b45686d)) (.tip (Replay.readBits 4 0x1fa3b45686d)) (.tip (Replay.readBits 4 0x1fa3b45686d)))) (.node (.node (.tip (Replay.readBits 6 0x8c8500600800700c)) (.tip (Replay.readBits 2 0x8c911)) (.tip (Replay.readBits 2 0x8c911)) (.tip (Replay.readBits 2 0x8c911))) (.tip (Replay.readBits 4 0xfe17c2b84f)) (.node (.tip (Replay.readBits 3 0x2f45d8b3)) (.tip (Replay.readBits 3 0x30454891)) (.tip (Replay.readBits 3 0x30454891)) (.tip (Replay.readBits 3 0x30454891))) (.tip (Replay.readBits 3 0x4047e8f1))) (.node (.tip (Replay.readBits 2 0x97929)) (.tip (Replay.readBits 4 0x1e22043886d)) (.tip (Replay.readBits 4 0x1d236464849)) (.tip (Replay.readBits 2 0x7e07c))) (.node (.tip (Replay.readBits 4 0x1021041c821)) (.tip (Replay.readBits 8 0x2f83f04007d0f41d02e03c)) (.tip (Replay.readBits 3 0x36464859)) (.tip (Replay.readBits 2 0x345677)))) (.node (.node (.node (.tip 0x200020002000) (.tip 0x200020022000) (.tip 0x200020022000) (.tip 0x200020022000)) (.tip 0x800000008000800000000000800000) (.tip (Replay.readBits 4 0x1b235c4c897)) (.tip (Replay.readBits 7 0x400788ee1d83a068070))) (.node (.node (.tip 0x20000000220000000) (.tip 0x20000000220020000) (.tip 0x20000000220020000) (.tip 0x20000000220020000)) (.node (.tip (Replay.readBits 10 0x788e90b0140248460700c014826)) (.tip (Replay.readBits 4 0x1c61ac33863)) (.tip (Replay.readBits 4 0x1c61ac33863)) (.tip (Replay.readBits 4 0x1c61ac33863))) (.tip (Replay.readBits 7 0x2f85c0b71642984b036)) (.tip (Replay.readBits 5 0xc918226424841))) (.node (.node (.tip (Replay.readBits 3 0x1d0c79072)) (.tip (Replay.readBits 2 0x9a929)) (.tip (Replay.readBits 2 0x9a929)) (.tip (Replay.readBits 2 0x9a929))) (.tip (Replay.readBits 2 0xb8937)) (.tip (Replay.readBits 7 0x3b8680cf1943184704e)) (.tip (Replay.readBits 3 0x155aa0a0b))) (.node (.node (.tip (Replay.readBits 5 0xff1e23404704e)) (.tip 0x20000022200000000000000000) (.tip 0x20000022200000000000000000) (.tip 0x20000022200000000000000000)) (.node (.tip (Replay.readBits 4 0xb7969c4f01e)) (.tip (Replay.readBits 8 0x2fc3f84007f0f41d83705e)) (.tip (Replay.readBits 8 0x2fc3f84007f0f41d83705e)) (.tip (Replay.readBits 8 0x2fc3f84007f0f41d83705e))) (.node (.tip (Replay.readBits 7 0x3a06c0d019231862099)) (.tip (Replay.readBits 4 0x1fa3746a85d)) (.tip (Replay.readBits 4 0x1fa3746a85d)) (.tip (Replay.readBits 4 0x1fa3746a85d))) (.tip (Replay.readBits 3 0x99873066)))) (.node (.node (.node (.tip (Replay.readBits 5 0xd01181c43682d)) (.tip (Replay.readBits 4 0x12214410811)) (.tip (Replay.readBits 4 0x12214410811)) (.tip (Replay.readBits 4 0x12214410811))) (.node (.tip (Replay.readBits 4 0x1822643f879)) (.tip (Replay.readBits 3 0x1e42c855)) (.tip (Replay.readBits 3 0x1e42c855)) (.tip (Replay.readBits 3 0x1e42c855))) (.node (.tip (Replay.readBits 5 0x1001b83404c860)) (.tip (Replay.readBits 4 0x13a26c4a88d)) (.tip (Replay.readBits 4 0x13a26c4a88d)) (.tip (Replay.readBits 4 0x13a26c4a88d))) (.node (.tip (Replay.readBits 2 0x6c048)) (.tip (Replay.readBits 3 0x3dc7a879)) (.tip (Replay.readBits 3 0x3dc7a879)) (.tip (Replay.readBits 3 0x3dc7a879)))) (.node (.node (.tip (Replay.readBits 5 0x12508408803004)) (.tip (Replay.readBits 2 0x92903)) (.tip (Replay.readBits 2 0x92903)) (.tip (Replay.readBits 2 0x92903))) (.node (.tip (Replay.readBits 2 0x2de595)) (.tip (Replay.readBits 4 0x1d21c434849)) (.tip (Replay.readBits 4 0x1d21c434849)) (.tip (Replay.readBits 4 0x1d21c434849))) (.node (.tip (Replay.readBits 1 0xcb)) (.tip (Replay.readBits 4 0x1f62f45d89b)) (.tip (Replay.readBits 4 0x1f62f45d89b)) (.tip (Replay.readBits 4 0x1f62f45d89b))) (.tip (Replay.readBits 5 0xd716e1842b837))) (.node (.tip (Replay.readBits 3 0x2e420839)) (.node (.tip (Replay.readBits 4 0xc9988c5d03a)) (.tip (Replay.readBits 4 0xfa1d432835)) (.tip (Replay.readBits 4 0xfa1d432835)) (.tip (Replay.readBits 4 0xfa1d432835))) (.tip (Replay.readBits 7 0x3d06e0d81aa34862054)) (.tip (Replay.readBits 2 0x2df5ab))) (.node (.tip (Replay.readBits 8 0x290320340580a012423044)) (.tip (Replay.readBits 4 0x1021fc30841)) (.tip (Replay.readBits 3 0x37c6e8d1)) (.node (.tip (Replay.readBits 8 0x2502a03403806e0c017829)) (.tip (Replay.readBits 1 0x7a9)) (.tip (Replay.readBits 1 0x7a9)) (.tip (Replay.readBits 1 0x7a9))))) (.node (.node (.node (.tip 0xa8000050000000000000000010800010) (.tip 0x80800080) (.tip 0x80800080) (.tip 0x80800080)) (.tip (Replay.readBits 4 0xfa1742a84d)) (.node (.tip (Replay.readBits 6 0x7f8f11b033c50060)) (.tip (Replay.readBits 6 0x720b415829451024)) (.tip (Replay.readBits 6 0x720b415829451024)) (.tip (Replay.readBits 6 0x720b415829451024))) (.tip (Replay.readBits 4 0x1fa3d4768bd))) (.node (.tip (Replay.readBits 7 0x4a0340380600a413024)) (.node (.tip (Replay.readBits 7 0x4a0540680820dc17829)) (.tip (Replay.readBits 4 0x1da1c43682d)) (.tip (Replay.readBits 4 0x1da1c43682d)) (.tip (Replay.readBits 4 0x1da1c43682d))) (.tip (Replay.readBits 7 0x3f05e8ba1682b04e03c)) (.tip (Replay.readBits 1 0xa3))) (.node (.tip 0x28080800000000000) (.tip (Replay.readBits 4 0x1ee1fc3b837)) (.tip (Replay.readBits 2 0x6c8d7)) (.tip (Replay.readBits 2 0x31160f))) (.node (.tip (Replay.readBits 8 0x2983302e05009a1282200c)) (.node (.tip (Replay.readBits 3 0x33c5788f)) (.tip (Replay.readBits 4 0x19e27c4888f)) (.tip (Replay.readBits 4 0x19e27c4888f)) (.tip (Replay.readBits 4 0x19e27c4888f))) (.node (.tip (Replay.readBits 7 0x4a0788e90700c014826)) (.tip (Replay.readBits 3 0x3ac71863)) (.tip (Replay.readBits 3 0x3ac71863)) (.tip (Replay.readBits 3 0x3ac71863))) (.node (.tip (Replay.readBits 5 0xdf19e2e84f09c)) (.tip (Replay.readBits 4 0x19e27c4888f)) (.tip (Replay.readBits 4 0x19e27c4888f)) (.tip (Replay.readBits 4 0x19e27c4888f)))))) (.node (.node (.node (.node (.tip (Replay.readBits 2 0x788d1)) (.tip (Replay.readBits 6 0x800ff1b836067860)) (.tip (Replay.readBits 1 0x90)) (.tip (Replay.readBits 1 0x90))) (.node (.tip (Replay.readBits 5 0xde1b01fc3b837)) (.tip 0x20000000220000000000000020000) (.tip 0x20000000220000000000000020000) (.tip 0x20000000220000000000000020000)) (.node (.tip (Replay.readBits 8 0x2e03c04007d0e21a02802d)) (.tip (Replay.readBits 4 0x1aa2d44a815)) (.tip (Replay.readBits 4 0x1aa2d44a815)) (.tip (Replay.readBits 4 0x1aa2d44a815))) (.tip (Replay.readBits 4 0x1e23bc5786f))) (.node (.node (.tip (Replay.readBits 2 0x74869)) (.tip (Replay.readBits 4 0x1360ec0f81b)) (.tip (Replay.readBits 4 0x1360ec0f81b)) (.tip (Replay.readBits 4 0x1360ec0f81b))) (.tip (Replay.readBits 3 0x37c3085f)) (.tip (Replay.readBits 4 0x1762dc59833)) (.tip (Replay.readBits 3 0x4047e8c1))) (.node (.node (.tip 0x100018082100001800100001000) (.tip 0x20000000000000002800000020000) (.tip 0x20000000000000002800000020000) (.tip 0x20000000000000002800000020000)) (.tip (Replay.readBits 8 0x2e03c03886e0d81a028030)) (.node (.tip (Replay.readBits 4 0x1b03244c861)) (.tip (Replay.readBits 7 0x360680c918c31044048)) (.tip (Replay.readBits 7 0x360680c918c31044048)) (.tip (Replay.readBits 7 0x360680c918c31044048))) (.node (.tip (Replay.readBits 7 0x4402804f05e0a41000c)) (.tip (Replay.readBits 4 0x1e03303804c)) (.tip (Replay.readBits 4 0x1e03303804c)) (.tip (Replay.readBits 4 0x1e03303804c)))) (.node (.tip (Replay.readBits 8 0x2803004004107c0f018020)) (.tip (Replay.readBits 2 0xbe941)) (.tip (Replay.readBits 3 0x3746d8cd)) (.tip (Replay.readBits 2 0x35969f)))) (.node (.node (.node (.tip (Replay.readBits 2 0x4680d)) (.tip (Replay.readBits 4 0x1222340880d)) (.tip (Replay.readBits 4 0x1222340880d)) (.tip (Replay.readBits 4 0x1222340880d))) (.node (.tip (Replay.readBits 3 0x3f07805d)) (.tip (Replay.readBits 4 0x1be35c2f857)) (.tip (Replay.readBits 4 0x1be35c2f857)) (.tip (Replay.readBits 4 0x1be35c2f857))) (.node (.tip (Replay.readBits 8 0x25c2b83f87106e0bc1300e)) (.tip (Replay.readBits 3 0x2644a889)) (.tip (Replay.readBits 3 0x2644a889)) (.tip (Replay.readBits 3 0x2644a889))) (.tip (Replay.readBits 3 0x3d46a8b5))) (.node (.node (.tip 0x2000000020000000200000000) (.tip 0x2000000020000000200020000) (.tip 0x2000000020000000200020000) (.tip 0x2000000020000000200020000)) (.node (.tip (Replay.readBits 2 0x2c9569)) (.tip (Replay.readBits 2 0xb1903)) (.tip (Replay.readBits 2 0xb1903)) (.tip (Replay.readBits 2 0xb1903))) (.tip (Replay.readBits 3 0x2e45b8a9)) (.tip (Replay.readBits 5 0xcd19226426849))) (.node (.node (.tip (Replay.readBits 2 0x7f856)) (.tip (Replay.readBits 4 0xfe1dc1f837)) (.tip (Replay.readBits 4 0xfe1dc1f837)) (.tip (Replay.readBits 4 0xfe1dc1f837))) (.tip (Replay.readBits 2 0xb894f)) (.node (.tip (Replay.readBits 2 0x688cd)) (.tip (Replay.readBits 4 0x1a233c66891)) (.tip (Replay.readBits 4 0x1a233c66891)) (.tip (Replay.readBits 4 0x1a233c66891))) (.tip (Replay.readBits 3 0x15fab4a13))) (.node (.node (.tip (Replay.readBits 12 0x1fc2003f8760dc1782083e0780e018020)) (.tip 0x2020200000000000000020) (.tip 0x2020200000000000000020) (.tip 0x2020200000000000000020)) (.tip (Replay.readBits 2 0xbf949)) (.tip (Replay.readBits 3 0x3fc6f8db)) (.tip (Replay.readBits 3 0x9a87506a)))) (.node (.node (.node (.tip (Replay.readBits 3 0x3fc7884e)) (.tip (Replay.readBits 4 0x1a224428811)) (.tip (Replay.readBits 4 0x1a224428811)) (.tip (Replay.readBits 4 0x1a224428811))) (.node (.tip (Replay.readBits 3 0x1ec2d84b)) (.tip (Replay.readBits 4 0xf61742d81b)) (.tip (Replay.readBits 4 0xf61742d81b)) (.tip (Replay.readBits 4 0xf61742d81b))) (.node (.tip (Replay.readBits 12 0x1f83c04007d0f41c4360680b81401e030)) (.tip (Replay.readBits 4 0x13e26c4b88f)) (.tip (Replay.readBits 4 0x13e26c4b88f)) (.tip (Replay.readBits 4 0x13e26c4b88f))) (.node (.tip (Replay.readBits 8 0x2f83d46e8d515220020835)) (.tip (Replay.readBits 3 0x4047a879)) (.tip (Replay.readBits 3 0x4047a879)) (.tip (Replay.readBits 3 0x4047a879)))) (.node (.node (.tip 0x40410000000040000828400000010) (.tip 0x80000000000000828000000000) (.tip 0x80000000000000828000000000) (.tip 0x80000000000000828000000000)) (.node (.tip (Replay.readBits 3 0x1ec3584b)) (.tip 0xa808000000000000000000000000) (.tip 0xa808000000000000000000000000) (.tip 0xa808000000000000000000000000)) (.tip (Replay.readBits 4 0x17a2ec5a8ad)) (.tip (Replay.readBits 5 0xc918218424841))) (.node (.tip 0x22020200000000000) (.node (.tip (Replay.readBits 2 0x326625)) (.tip (Replay.readBits 8 0x2e83d03c0750e41902a034)) (.tip (Replay.readBits 8 0x2e83d03c0750e41902a034)) (.tip (Replay.readBits 8 0x2e83d03c0750e41902a034))) (.node (.tip (Replay.readBits 9 0x17e1fc2003f8760dc17820837)) (.tip (Replay.readBits 4 0x1ee37c6b857)) (.tip (Replay.readBits 4 0x1ee37c6b857)) (.tip (Replay.readBits 4 0x1ee37c6b857))) (.tip (Replay.readBits 3 0x174adea23))) (.node (.tip (Replay.readBits 2 0xa4929)) (.tip (Replay.readBits 4 0x1021f438841)) (.tip (Replay.readBits 3 0x37c68861)) (.node (.tip (Replay.readBits 7 0x40c3906a0cc19021022)) (.tip (Replay.readBits 4 0x1021f438841)) (.tip (Replay.readBits 4 0x1021f438841)) (.tip (Replay.readBits 4 0x1021f438841))))) (.node (.node (.tip 0x80000000800080) (.tip (Replay.readBits 4 0x1ba1f42e855)) (.node (.tip (Replay.readBits 9 0x1401801fc388410700dc18020)) (.tip (Replay.readBits 6 0x730b615c29c51026)) (.tip (Replay.readBits 6 0x730b615c29c51026)) (.tip (Replay.readBits 6 0x730b615c29c51026))) (.tip (Replay.readBits 7 0x4007e8fa1e83b05e07c))) (.node (.node (.tip (Replay.readBits 9 0x1001fa3d0760dc1b42d44f07c)) (.tip 0x800000000000000a80000000000) (.tip 0x800000000000000a80000000000) (.tip 0x800000000000000a80000000000)) (.node (.tip 0x41000000000080004000000000000180821200000000) (.tip (Replay.readBits 4 0x1021f43886d)) (.tip (Replay.readBits 4 0x1021f43886d)) (.tip (Replay.readBits 4 0x1021f43886d))) (.tip (Replay.readBits 4 0x1fe3045f8b7)) (.node (.tip (Replay.readBits 8 0x2522b83703e0600bc1300e)) (.tip (Replay.readBits 4 0x1982b02602c)) (.tip (Replay.readBits 4 0x1982b02602c)) (.tip (Replay.readBits 4 0x1982b02602c)))) (.node (.tip (Replay.readBits 4 0xfe1041f82f)) (.node (.tip (Replay.readBits 2 0x34f677)) (.tip (Replay.readBits 8 0x2f02003c8760e81a02c038)) (.tip (Replay.readBits 8 0x2f02003c8760e81a02c038)) (.tip (Replay.readBits 8 0x2f02003c8760e81a02c038))) (.node (.tip (Replay.readBits 6 0x7e8f11b03544c860)) (.tip (Replay.readBits 3 0x3646a8c9)) (.tip (Replay.readBits 3 0x3646a8c9)) (.tip (Replay.readBits 3 0x3646a8c9))) (.tip (Replay.readBits 2 0x31c625))) (.node (.node (.tip (Replay.readBits 4 0x1a02303085d)) (.tip (Replay.readBits 8 0x29c3383705e0a013c2300e)) (.tip (Replay.readBits 8 0x29c3383705e0a013c2300e)) (.tip (Replay.readBits 8 0x29c3383705e0a013c2300e))) (.node (.tip (Replay.readBits 15 0x5f07e0800fe1f43a0710d81983205c08408803004)) (.tip (Replay.readBits 3 0x24447811)) (.tip (Replay.readBits 3 0x24447811)) (.tip (Replay.readBits 3 0x24447811))) (.tip (Replay.readBits 3 0x3c474869)) (.node (.tip (Replay.readBits 8 0x290320340580ae14027849)) (.tip (Replay.readBits 3 0x24447811)) (.tip (Replay.readBits 3 0x24447811)) (.tip (Replay.readBits 3 0x24447811)))))) (.node (.node (.node (.node (.tip (Replay.readBits 6 0xa48500600800700c)) (.tip 0x200000000000200028) (.tip 0x200000000000200028) (.tip 0x200000000000200028)) (.node (.tip (Replay.readBits 3 0x2d820839)) (.tip (Replay.readBits 7 0x548690720b415029842)) (.tip (Replay.readBits 7 0x548690720b415029842)) (.tip (Replay.readBits 7 0x548690720b415029842))) (.tip (Replay.readBits 4 0x16e27c4c897)) (.tip (Replay.readBits 7 0x3f8780ef1d43985706e))) (.node (.node (.tip 0x40000040400000450000050) (.tip (Replay.readBits 2 0x8d903)) (.tip (Replay.readBits 2 0x8d903)) (.tip (Replay.readBits 2 0x8d903))) (.node (.tip (Replay.readBits 6 0x970ae0fe13c20826)) (.tip (Replay.readBits 2 0xb0919)) (.tip (Replay.readBits 2 0xb0919)) (.tip (Replay.readBits 2 0xb0919))) (.tip (Replay.readBits 7 0x3d05e0b51642904a034)) (.tip (Replay.readBits 2 0x80881))) (.node (.node (.tip (Replay.readBits 3 0x1c418829)) (.tip 0x20002020000020000) (.tip 0x20002020000020000) (.tip 0x20002020000020000)) (.node (.tip (Replay.readBits 2 0x3e85d)) (.tip (Replay.readBits 2 0xb8911)) (.tip (Replay.readBits 2 0xb8911)) (.tip (Replay.readBits 2 0xb8911))) (.node (.tip (Replay.readBits 7 0x3f46e0d019a3105684c)) (.tip (Replay.readBits 7 0x3b06e0d019a3104604c)) (.tip (Replay.readBits 7 0x3b06e0d019a3104604c)) (.tip (Replay.readBits 7 0x3b06e0d019a3104604c))) (.tip (Replay.readBits 2 0x102004))) (.node (.tip (Replay.readBits 8 0x2802002083e0780e018020)) (.node (.tip (Replay.readBits 3 0x3a06c048)) (.tip (Replay.readBits 2 0xbe961)) (.tip (Replay.readBits 2 0xbe961)) (.tip (Replay.readBits 2 0xbe961))) (.tip (Replay.readBits 3 0x3f46e8d5)) (.tip (Replay.readBits 2 0x36d6c7)))) (.node (.node (.node (.tip (Replay.readBits 8 0x2e22782f04f07c0800f816)) (.tip 0x80000000000080028000) (.tip 0x80000000000080028000) (.tip 0x80000000000080028000)) (.tip 0x2a000000000000000000000) (.node (.tip (Replay.readBits 8 0x2903202c05009e12422007)) (.tip (Replay.readBits 4 0x13e2744d81b)) (.tip (Replay.readBits 4 0x13e2744d81b)) (.tip (Replay.readBits 4 0x13e2744d81b))) (.tip (Replay.readBits 3 0x3fc7b877))) (.node (.tip 0x20000000000000222000000000) (.tip 0x20280000002000000000000000000) (.tip (Replay.readBits 3 0x2e45a8a9)) (.tip (Replay.readBits 5 0xd719e2642b84f))) (.node (.tip 0x20280000000000000) (.node (.tip (Replay.readBits 2 0x3085e9)) (.tip (Replay.readBits 2 0xb8967)) (.tip (Replay.readBits 2 0xb8967)) (.tip (Replay.readBits 2 0xb8967))) (.node (.tip (Replay.readBits 1 0xe5)) (.tip (Replay.readBits 3 0x34466891)) (.tip (Replay.readBits 3 0x34466891)) (.tip (Replay.readBits 3 0x34466891))) (.tip (Replay.readBits 3 0x8704e01c))) (.node (.tip 0x82800000000000000080) (.node (.tip (Replay.readBits 6 0x770de19e3286304e)) (.tip (Replay.readBits 4 0x1021fc3e879)) (.tip (Replay.readBits 4 0x1021fc3e879)) (.tip (Replay.readBits 4 0x1021fc3e879))) (.tip (Replay.readBits 3 0x37c6b85f)) (.tip (Replay.readBits 2 0x3ab743)))) (.node (.node (.tip 0x2000000000000000200020) (.node (.tip (Replay.readBits 6 0x8c0980b01541c01d)) (.tip (Replay.readBits 4 0xfa1742d855)) (.tip (Replay.readBits 4 0xfa1742d855)) (.tip (Replay.readBits 4 0xfa1742d855))) (.node (.tip (Replay.readBits 2 0x608a1)) (.tip (Replay.readBits 3 0x2844e891)) (.tip (Replay.readBits 3 0x2844e891)) (.tip (Replay.readBits 3 0x2844e891))) (.tip (Replay.readBits 6 0x7b0f41d03605c078))) (.node (.tip 0x80000000000000028000000080) (.tip (Replay.readBits 4 0xfa1b43582d)) (.tip (Replay.readBits 4 0x1fa3045e8b5)) (.tip (Replay.readBits 5 0xef1821bc30841))) (.node (.tip (Replay.readBits 4 0x17a1f42083d)) (.node (.tip (Replay.readBits 2 0x33a64d)) (.tip (Replay.readBits 4 0x1ee1fc3c877)) (.tip (Replay.readBits 4 0x1ee1fc3c877)) (.tip (Replay.readBits 4 0x1ee1fc3c877))) (.tip (Replay.readBits 7 0x3786c0d71a43184b056)) (.tip (Replay.readBits 2 0x2f45d5))) (.node (.tip (Replay.readBits 2 0xa4941)) (.node (.tip (Replay.readBits 3 0x3704484c)) (.tip (Replay.readBits 4 0x1021e430841)) (.tip (Replay.readBits 4 0x1021e430841)) (.tip (Replay.readBits 4 0x1021e430841))) (.tip (Replay.readBits 6 0x800de1b034050060)) (.node (.tip (Replay.readBits 6 0x7e8d81a03043005d)) (.tip (Replay.readBits 4 0x1021e430841)) (.tip (Replay.readBits 4 0x1021e430841)) (.tip (Replay.readBits 4 0x1021e430841))))) (.node (.node (.tip (Replay.readBits 3 0x25c2b817)) (.node (.tip (Replay.readBits 7 0x3fc7a0f11d02e05b878)) (.tip (Replay.readBits 2 0xae91b)) (.tip (Replay.readBits 2 0xae91b)) (.tip (Replay.readBits 2 0xae91b))) (.tip (Replay.readBits 3 0x3b45682d)) (.tip (Replay.readBits 7 0x4007f8fa1ec3b85f07e))) (.node (.node (.tip (Replay.readBits 2 0x74048)) (.tip (Replay.readBits 2 0x96911)) (.tip (Replay.readBits 2 0x96911)) (.tip (Replay.readBits 2 0x96911))) (.tip 0x28000000080000000800000000000) (.tip (Replay.readBits 3 0x3045c841)) (.tip (Replay.readBits 2 0x5b036))) (.node (.node (.tip (Replay.readBits 9 0x17e1fc2003f87d0dc15c1d82f)) (.tip (Replay.readBits 4 0xfe0fc1d82f)) (.tip (Replay.readBits 4 0xfe0fc1d82f)) (.tip (Replay.readBits 4 0xfe0fc1d82f))) (.node (.tip (Replay.readBits 9 0x17c1f82003f87d0e61b02e055)) (.tip (Replay.readBits 4 0xfe1f43d873)) (.tip (Replay.readBits 4 0xfe1f43d873)) (.tip (Replay.readBits 4 0xfe1f43d873))) (.tip (Replay.readBits 4 0x1b235464899)) (.tip (Replay.readBits 3 0x19331ba3b))) (.node (.node (.tip (Replay.readBits 7 0x3606b8d218c2dc2b017)) (.tip (Replay.readBits 8 0x29c3383705e0a013c25046)) (.tip (Replay.readBits 8 0x29c3383705e0a013c25046)) (.tip (Replay.readBits 8 0x29c3383705e0a013c25046))) (.node (.tip (Replay.readBits 8 0x25c2b83704f07c0dc18029)) (.tip (Replay.readBits 3 0x24446811)) (.tip (Replay.readBits 3 0x24446811)) (.tip (Replay.readBits 3 0x24446811))) (.tip (Replay.readBits 7 0x3c0748e61c832054068)) (.node (.tip (Replay.readBits 7 0x4a4640680b014024846)) (.tip (Replay.readBits 3 0x24446811)) (.tip (Replay.readBits 3 0x24446811)) (.tip (Replay.readBits 3 0x24446811)))))) (.node (.node (.node (.node (.tip (Replay.readBits 4 0x1822dc4c87f)) (.tip 0x800000000000800088) (.tip 0x800000000000800088) (.tip 0x800000000000800088)) (.tip (Replay.readBits 4 0xfa1d42e855)) (.tip (Replay.readBits 4 0x1ae27c4b817)) (.tip (Replay.readBits 3 0x3c4778e9))) (.node (.node (.tip (Replay.readBits 6 0x8c0980b015c1c01f)) (.tip 0x280020000) (.tip 0x280020000) (.tip 0x280020000)) (.node (.tip (Replay.readBits 12 0x1e0200388680c21782c0550a013416820)) (.tip (Replay.readBits 2 0xb0955)) (.tip (Replay.readBits 2 0xb0955)) (.tip (Replay.readBits 2 0xb0955))) (.node (.tip (Replay.readBits 3 0x3604c848)) (.tip (Replay.readBits 4 0x17e2dc4b837)) (.tip (Replay.readBits 4 0x17e2dc4b837)) (.tip (Replay.readBits 4 0x17e2dc4b837))) (.tip (Replay.readBits 5 0xc915226424829))) (.node (.node (.tip (Replay.readBits 4 0x1fa3404604c)) (.tip (Replay.readBits 7 0x4c8590720740d819822)) (.tip (Replay.readBits 7 0x4c8590720740d819822)) (.tip (Replay.readBits 7 0x4c8590720740d819822))) (.tip (Replay.readBits 2 0xb8929)) (.node (.tip (Replay.readBits 8 0x2f83f0788800e817026841)) (.tip (Replay.readBits 7 0x3b06e0d019a3286204c)) (.tip (Replay.readBits 7 0x3b06e0d019a3286204c)) (.tip (Replay.readBits 7 0x3b06e0d019a3286204c))) (.tip (Replay.readBits 2 0x29f207))) (.node (.tip (Replay.readBits 2 0xa092f)) (.tip (Replay.readBits 8 0x2fc3f84007f0ec1b82f03e)) (.tip (Replay.readBits 3 0x3746689d)) (.tip (Replay.readBits 2 0x3816ef)))) (.node (.node (.node (.tip 0x200008000) (.tip (Replay.readBits 4 0x1220840880f)) (.tip (Replay.readBits 4 0x1220840880f)) (.tip (Replay.readBits 4 0x1220840880f))) (.node (.tip (Replay.readBits 12 0x1fc3c04007f0ec1c43405e0a01041802f)) (.tip 0x28002000000000000000000) (.tip 0x28002000000000000000000) (.tip 0x28002000000000000000000)) (.node (.tip (Replay.readBits 8 0x25c2b83703e0600bc14807)) (.tip (Replay.readBits 4 0x1b627c4d81b)) (.tip (Replay.readBits 4 0x1b627c4d81b)) (.tip (Replay.readBits 4 0x1b627c4d81b))) (.tip (Replay.readBits 4 0x1fe3dc6b8b7))) (.node (.node (.tip 0x20040000040400022450000040) (.tip 0x20000000000000022000000020) (.tip 0x20000000000000022000000020) (.tip 0x20000000000000022000000020)) (.tip (Replay.readBits 4 0xf21c434849)) (.tip (Replay.readBits 3 0x3045c839)) (.tip (Replay.readBits 4 0x1ae2643c857))) (.node (.node (.tip (Replay.readBits 7 0x4007f8f41b02e05b878)) (.tip 0x220020000000000) (.tip 0x220020000000000) (.tip 0x220020000000000)) (.tip (Replay.readBits 4 0xfa1e43a855)) (.node (.tip (Replay.readBits 7 0x3b0680cd1943105684c)) (.tip (Replay.readBits 3 0x3c468891)) (.tip (Replay.readBits 3 0x3c468891)) (.tip (Replay.readBits 3 0x3c468891))) (.tip (Replay.readBits 3 0x16aacaa1d))) (.node (.tip (Replay.readBits 7 0x520640680b014024846)) (.node (.tip (Replay.readBits 8 0x2983303885c0a01342202d)) (.tip (Replay.readBits 4 0x1021fc3c861)) (.tip (Replay.readBits 4 0x1021fc3c861)) (.tip (Replay.readBits 4 0x1021fc3c861))) (.tip (Replay.readBits 3 0x3fc6f89f)) (.node (.tip (Replay.readBits 8 0x2e03c04007f0e21a027830)) (.tip (Replay.readBits 3 0x1db3aba73)) (.tip (Replay.readBits 3 0x1db3aba73)) (.tip (Replay.readBits 3 0x1db3aba73))))) (.node (.node (.node (.tip (Replay.readBits 5 0xfd1e23604e860)) (.tip 0x2000000020000000200020) (.tip 0x2000000020000000200020) (.tip 0x2000000020000000200020)) (.node (.tip (Replay.readBits 7 0x520640680b015c27849)) (.tip (Replay.readBits 4 0x1ba1842e855)) (.tip (Replay.readBits 4 0x1ba1842e855)) (.tip (Replay.readBits 4 0x1ba1842e855))) (.node (.tip (Replay.readBits 2 0x608af)) (.tip (Replay.readBits 4 0x1c629451883)) (.tip (Replay.readBits 4 0x1c629451883)) (.tip (Replay.readBits 4 0x1c629451883))) (.tip (Replay.readBits 6 0x800f61e83a06c0b8))) (.node (.tip (Replay.readBits 7 0x4a0540680700c014824)) (.tip (Replay.readBits 4 0xfa1c43682d)) (.tip (Replay.readBits 4 0x1fa3045e89d)) (.tip (Replay.readBits 5 0xf11921e438849))) (.node (.node (.tip (Replay.readBits 3 0x1c43682d)) (.tip (Replay.readBits 4 0x17a1f41e82d)) (.tip (Replay.readBits 4 0x17a1f41e82d)) (.tip (Replay.readBits 4 0x17a1f41e82d))) (.tip (Replay.readBits 4 0xfe1dc33857)) (.tip (Replay.readBits 3 0x3dc6c8d7)) (.tip (Replay.readBits 2 0x2ff5eb))) (.node (.node (.tip (Replay.readBits 3 0x3fc2c849)) (.tip (Replay.readBits 2 0xa591b)) (.tip (Replay.readBits 2 0xa591b)) (.tip (Replay.readBits 2 0xa591b))) (.node (.tip (Replay.readBits 8 0x2803004007d0820f81b835)) (.tip (Replay.readBits 4 0x15226448889)) (.tip (Replay.readBits 4 0x15226448889)) (.tip (Replay.readBits 4 0x15226448889))) (.node (.tip (Replay.readBits 7 0x4007a0d81701c434849)) (.tip (Replay.readBits 6 0x800de1b836068060)) (.tip (Replay.readBits 6 0x800de1b836068060)) (.tip (Replay.readBits 6 0x800de1b836068060))) (.node (.tip (Replay.readBits 7 0x3f47a0f11b03245c078)) (.tip (Replay.readBits 4 0x15226448889)) (.tip (Replay.readBits 4 0x15226448889)) (.tip (Replay.readBits 4 0x15226448889))))) (.node (.node (.tip (Replay.readBits 6 0x8c0980b00e010016)) (.node (.tip (Replay.readBits 4 0x1e02b03604c)) (.tip 0x2808000000000000080000000) (.tip 0x2808000000000000080000000) (.tip 0x2808000000000000080000000)) (.node (.tip (Replay.readBits 2 0x788ad)) (.tip (Replay.readBits 3 0x3c457891)) (.tip (Replay.readBits 3 0x3c457891)) (.tip (Replay.readBits 3 0x3c457891))) (.tip (Replay.readBits 2 0x808ff))) (.node (.node (.tip (Replay.readBits 8 0x2e03c04007f0fa1b028030)) (.tip 0x8000000000000000880000008000) (.tip 0x8000000000000000880000008000) (.tip 0x8000000000000000880000008000)) (.node (.tip (Replay.readBits 4 0x1e23bc3f86f)) (.tip (Replay.readBits 4 0x1de1fc3782f)) (.tip (Replay.readBits 4 0x1de1fc3782f)) (.tip (Replay.readBits 4 0x1de1fc3782f))) (.node (.tip (Replay.readBits 3 0x344678cd)) (.tip (Replay.readBits 3 0x38c63883)) (.tip (Replay.readBits 3 0x38c63883)) (.tip (Replay.readBits 3 0x38c63883))) (.tip (Replay.readBits 2 0x6704e))) (.node (.tip (Replay.readBits 4 0x1821041f83d)) (.tip (Replay.readBits 4 0xfa1ec3a83d)) (.tip (Replay.readBits 3 0x36464899)) (.tip (Replay.readBits 2 0x33164f))) (.node (.tip (Replay.readBits 2 0xa7949)) (.node (.tip (Replay.readBits 1 0xa1)) (.tip (Replay.readBits 4 0x1a224444811)) (.tip (Replay.readBits 4 0x1a224444811)) (.tip (Replay.readBits 4 0x1a224444811))) (.tip (Replay.readBits 4 0x1e23b4668ad)) (.node (.tip (Replay.readBits 5 0x14015e2003e838)) (.tip (Replay.readBits 4 0x1a224444811)) (.tip (Replay.readBits 4 0x1a224444811)) (.tip (Replay.readBits 4 0x1a224444811)))))))), 0x2000000000000000000000000000000000000400000000000)
private def prog : ReplayFast.Prog := .seq prog1 (.seq prog2 prog3)
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem cert1 : ReplayFast.runProg 6 (ReplayFast.evenMask 16) (ReplayFast.fromStore2 store, ReplayFast.get4 (ReplayFast.fromStore2 store) 0) prog1 = state1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem cert2 : ReplayFast.runProg 6 (ReplayFast.evenMask 16) state1 prog2 = state2 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem cert3 : (ReplayFast.runProg 6 (ReplayFast.evenMask 16) state2 prog3).2 = 0 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem cert : (ReplayFast.runProg 6 (ReplayFast.evenMask 16) (ReplayFast.fromStore2 store, ReplayFast.get4 (ReplayFast.fromStore2 store) 0) prog).2 = 0 := by
  change (ReplayFast.runProg 6 (ReplayFast.evenMask 16) (ReplayFast.runProg 6 (ReplayFast.evenMask 16) (ReplayFast.runProg 6 (ReplayFast.evenMask 16) (ReplayFast.fromStore2 store, ReplayFast.get4 (ReplayFast.fromStore2 store) 0) prog1) prog2) prog3).2 = 0
  rw [cert1,cert2]
  exact cert3
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
theorem close {p : Wedge.Path} {w d : List Nat} (hs : Wedge.Sheet p 6 w d) (hc : Higher.crossings p = 6)
    (sub : C6Projection.root ⊆ d) (hf : ∀ k, cut.testBit k = true → Higher.Six.model p d w (k/2) ≠ (k%2 == 0)) : False := by
  have r := C6Projection.rowsSound hs hc sub cut rows rowsOK hf
  have claims : Replay.Claims (Higher.Six.model p d w) store :=
    C6Projection.mkClaims 10 (rows.map Prod.snd) (by decide +kernel) r
  have good := ReplayFast.good4_fromStore2 (Replay.init claims)
  obtain ⟨i,hi,_⟩ := ReplayFast.finish_target 6 16 good prog cert
  simp at hi
end Case6

end C6R7Projected
open C6R7Projected
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
theorem exactProjectedH1Part2 : ∀ (z : Fin 52 → Bool × Fin 64) (w d : List Nat), (Function.Injective z ∧
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) ∧
 (z 0).1=(z 51).1 ∧ w.Nodup ∧ d.Nodup ∧ w.length=46 ∧ d.length=6 ∧
 (∀ x,x ∈ w ↔ ∃ i,(z i).2.val=x) ∧
 (∀ x,x ∈ d ↔ ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) ∧
 (∀ x ∈ d,w.countP (fun y => [1,2,4,8,16,32].contains (x ^^^ y)) ≤ 2) ∧
 (∀ b : Bool, ((List.range 64).filter fun x => !w.contains x).countP
   (fun x => (((List.range 6).countP x.testBit % 2 == 1) == b)) = 9) ∧
 ([0,12,48,7] : List Nat) ⊆ d) →
 let f := fun n : Nat => if n ≤ 128 then
  ∃ i, (z i).2.val=(n-1)%64 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=(n-1)/64
 else if n ≤ 192 then n-129=(z 0).2.val ∨ n-129=(z 51).2.val else n-193 ∈ d
 let g := f
 ∀ m ∈ ([662247732249915130834586356385012797448 ] : List Nat), Nat.rec (motive := fun _ => Nat → Prop) (fun _ => False) (fun _ r v => if v=0 then False else (if v%2=0 then ¬g (v%2048/2) else g (v%2048/2)) → r (v/2048)) 40 m := by
  intro z w d h
  obtain ⟨w',d',hs,hc,sub⟩ := C6Projection.sheetZ z w d h
  dsimp only
  intro m hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl
  intro h4 h5 h9 h12 h66 h67 h69 h73 h88 h97 h112 h124
  have m4 : Higher.Six.model (C6Projection.ofZ z) d' w' 4 = false := Bool.eq_false_iff.mpr (fun e => h4 ((C6Projection.modelSeenZ z d' w' 4 (by decide)).mp e))
  have m5 : Higher.Six.model (C6Projection.ofZ z) d' w' 5 = false := Bool.eq_false_iff.mpr (fun e => h5 ((C6Projection.modelSeenZ z d' w' 5 (by decide)).mp e))
  have m9 : Higher.Six.model (C6Projection.ofZ z) d' w' 9 = false := Bool.eq_false_iff.mpr (fun e => h9 ((C6Projection.modelSeenZ z d' w' 9 (by decide)).mp e))
  have m12 : Higher.Six.model (C6Projection.ofZ z) d' w' 12 = true := (C6Projection.modelSeenZ z d' w' 12 (by decide)).mpr h12
  have m66 : Higher.Six.model (C6Projection.ofZ z) d' w' 66 = false := Bool.eq_false_iff.mpr (fun e => h66 ((C6Projection.modelSeenZ z d' w' 66 (by decide)).mp e))
  have m67 : Higher.Six.model (C6Projection.ofZ z) d' w' 67 = false := Bool.eq_false_iff.mpr (fun e => h67 ((C6Projection.modelSeenZ z d' w' 67 (by decide)).mp e))
  have m69 : Higher.Six.model (C6Projection.ofZ z) d' w' 69 = false := Bool.eq_false_iff.mpr (fun e => h69 ((C6Projection.modelSeenZ z d' w' 69 (by decide)).mp e))
  have m73 : Higher.Six.model (C6Projection.ofZ z) d' w' 73 = false := Bool.eq_false_iff.mpr (fun e => h73 ((C6Projection.modelSeenZ z d' w' 73 (by decide)).mp e))
  have m88 : Higher.Six.model (C6Projection.ofZ z) d' w' 88 = true := (C6Projection.modelSeenZ z d' w' 88 (by decide)).mpr h88
  have m97 : Higher.Six.model (C6Projection.ofZ z) d' w' 97 = true := (C6Projection.modelSeenZ z d' w' 97 (by decide)).mpr h97
  have m112 : Higher.Six.model (C6Projection.ofZ z) d' w' 112 = true := (C6Projection.modelSeenZ z d' w' 112 (by decide)).mpr h112
  have m124 : Higher.Six.model (C6Projection.ofZ z) d' w' 124 = true := (C6Projection.modelSeenZ z d' w' 124 (by decide)).mpr h124
  apply Case6.close hs hc sub
  intro k hk
  change (0x200000200000008000200000004045000000000000000000000000002040500 : Nat).testBit k = true at hk
  rw [show (0x200000200000008000200000004045000000000000000000000000002040500 : Nat) = (2^8) ||| ((2^10) ||| ((2^18) ||| ((2^25) ||| ((2^132) ||| ((2^134) ||| ((2^138) ||| ((2^146) ||| ((2^177) ||| ((2^195) ||| ((2^225) ||| ((2^249)))))))))))) by decide +kernel] at hk
  simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at hk
  rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [m4,m5,m9,m12,m66,m67,m69,m73,m88,m97,m112,m124]

#print axioms exactProjectedH1Part2
