import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1
import Mathlib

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

end Wedge
namespace Wedge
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
end Wedge
namespace SevenCover
def stateCount : Nat := 233
def state (i : Nat) : List Nat := if i < 233 then (if i < 116 then (if i < 58 then (if i < 29 then (if i < 14 then (if i < 7 then (if i < 3 then (if i < 1 then ([0]) else (if i < 2 then ([0,3]) else ([0,7]))) else (if i < 5 then (if i < 4 then ([0,15]) else ([0,31])) else (if i < 6 then ([0,63]) else ([0,3,5])))) else (if i < 10 then (if i < 8 then ([0,3,12]) else (if i < 9 then ([0,3,13]) else ([0,3,28]))) else (if i < 12 then (if i < 11 then ([0,3,61]) else ([0,7,25])) else (if i < 13 then ([0,7,56]) else ([0,7,57]))))) else (if i < 21 then (if i < 17 then (if i < 15 then ([0,3,5,6]) else (if i < 16 then ([0,3,5,9]) else ([0,3,5,10]))) else (if i < 19 then (if i < 18 then ([0,3,5,14]) else ([0,3,5,25])) else (if i < 20 then ([0,3,5,26]) else ([0,3,5,56])))) else (if i < 25 then (if i < 23 then (if i < 22 then ([0,3,5,62]) else ([0,3,12,15])) else (if i < 24 then ([0,3,12,21]) else ([0,3,12,31]))) else (if i < 27 then (if i < 26 then ([0,3,12,49]) else ([0,3,12,55])) else (if i < 28 then ([0,3,13,14]) else ([0,3,13,21])))))) else (if i < 43 then (if i < 36 then (if i < 32 then (if i < 30 then ([0,3,13,22]) else (if i < 31 then ([0,3,13,28]) else ([0,3,13,49]))) else (if i < 34 then (if i < 33 then ([0,3,13,50]) else ([0,3,13,52])) else (if i < 35 then ([0,3,13,61]) else ([0,3,13,62])))) else (if i < 39 then (if i < 37 then ([0,3,28,31]) else (if i < 38 then ([0,3,28,47]) else ([0,3,28,61]))) else (if i < 41 then (if i < 40 then ([0,3,61,62]) else ([0,7,25,30])) else (if i < 42 then ([0,7,25,43]) else ([0,7,25,46]))))) else (if i < 50 then (if i < 46 then (if i < 44 then ([0,7,25,63]) else (if i < 45 then ([0,7,56,63]) else ([0,7,57,62]))) else (if i < 48 then (if i < 47 then ([0,3,5,6,9]) else ([0,3,5,6,25])) else (if i < 49 then ([0,3,5,6,56]) else ([0,3,5,9,14])))) else (if i < 54 then (if i < 52 then (if i < 51 then ([0,3,5,9,17]) else ([0,3,5,9,22])) else (if i < 53 then ([0,3,5,9,49]) else ([0,3,5,9,50]))) else (if i < 56 then (if i < 55 then ([0,3,5,9,62]) else ([0,3,5,10,12])) else (if i < 57 then ([0,3,5,10,22]) else ([0,3,5,10,28]))))))) else (if i < 87 then (if i < 72 then (if i < 65 then (if i < 61 then (if i < 59 then ([0,3,5,10,49]) else (if i < 60 then ([0,3,5,10,52]) else ([0,3,5,10,61]))) else (if i < 63 then (if i < 62 then ([0,3,5,14,22]) else ([0,3,5,14,25])) else (if i < 64 then ([0,3,5,14,26]) else ([0,3,5,14,49])))) else (if i < 68 then (if i < 66 then ([0,3,5,14,50]) else (if i < 67 then ([0,3,5,14,56]) else ([0,3,5,14,62]))) else (if i < 70 then (if i < 69 then ([0,3,5,25,26]) else ([0,3,5,25,41])) else (if i < 71 then ([0,3,5,25,42]) else ([0,3,5,25,56]))))) else (if i < 79 then (if i < 75 then (if i < 73 then ([0,3,5,25,62]) else (if i < 74 then ([0,3,5,26,28]) else ([0,3,5,26,42]))) else (if i < 77 then (if i < 76 then ([0,3,5,26,44]) else ([0,3,5,26,56])) else (if i < 78 then ([0,3,5,26,61]) else ([0,3,5,26,62])))) else (if i < 83 then (if i < 81 then (if i < 80 then ([0,3,5,56,59]) else ([0,3,5,56,62])) else (if i < 82 then ([0,3,12,15,21]) else ([0,3,12,15,49]))) else (if i < 85 then (if i < 84 then ([0,3,12,21,22]) else ([0,3,12,21,26])) else (if i < 86 then ([0,3,12,21,31]) else ([0,3,12,21,37])))))) else (if i < 101 then (if i < 94 then (if i < 90 then (if i < 88 then ([0,3,12,21,38]) else (if i < 89 then ([0,3,12,21,42]) else ([0,3,12,21,47]))) else (if i < 92 then (if i < 91 then ([0,3,12,21,49]) else ([0,3,12,21,50])) else (if i < 93 then ([0,3,12,21,55]) else ([0,3,12,21,59])))) else (if i < 97 then (if i < 95 then ([0,3,12,31,47]) else (if i < 96 then ([0,3,12,31,49]) else ([0,3,12,31,55]))) else (if i < 99 then (if i < 98 then ([0,3,12,49,50]) else ([0,3,12,49,52])) else (if i < 100 then ([0,3,12,49,55]) else ([0,3,12,49,61]))))) else (if i < 108 then (if i < 104 then (if i < 102 then ([0,3,12,49,62]) else (if i < 103 then ([0,3,12,55,59]) else ([0,3,12,55,61]))) else (if i < 106 then (if i < 105 then ([0,3,5,6,9,10]) else ([0,3,5,6,9,26])) else (if i < 107 then ([0,3,5,6,9,49]) else ([0,3,5,6,9,50])))) else (if i < 112 then (if i < 110 then (if i < 109 then ([0,3,5,6,9,56]) else ([0,3,5,6,9,62])) else (if i < 111 then ([0,3,5,6,25,26]) else ([0,3,5,6,25,41]))) else (if i < 114 then (if i < 113 then ([0,3,5,6,25,42]) else ([0,3,5,6,25,56])) else (if i < 115 then ([0,3,5,6,25,62]) else ([0,3,5,6,56,59])))))))) else (if i < 174 then (if i < 145 then (if i < 130 then (if i < 123 then (if i < 119 then (if i < 117 then ([0,3,5,9,14,17]) else (if i < 118 then ([0,3,5,9,14,22]) else ([0,3,5,9,14,49]))) else (if i < 121 then (if i < 120 then ([0,3,5,9,14,50]) else ([0,3,5,9,14,62])) else (if i < 122 then ([0,3,5,9,17,33]) else ([0,3,5,9,17,38])))) else (if i < 126 then (if i < 124 then ([0,3,5,9,17,62]) else (if i < 125 then ([0,3,5,9,22,26]) else ([0,3,5,9,22,38]))) else (if i < 128 then (if i < 127 then ([0,3,5,9,22,42]) else ([0,3,5,9,22,49])) else (if i < 129 then ([0,3,5,9,22,50]) else ([0,3,5,9,22,56]))))) else (if i < 137 then (if i < 133 then (if i < 131 then ([0,3,5,9,22,62]) else (if i < 132 then ([0,3,5,9,49,50]) else ([0,3,5,9,49,62]))) else (if i < 135 then (if i < 134 then ([0,3,5,9,50,52]) else ([0,3,5,9,50,61])) else (if i < 136 then ([0,3,5,9,50,62]) else ([0,3,5,10,12,15])))) else (if i < 141 then (if i < 139 then (if i < 138 then ([0,3,5,10,12,22]) else ([0,3,5,10,12,31])) else (if i < 140 then ([0,3,5,10,12,49]) else ([0,3,5,10,12,55]))) else (if i < 143 then (if i < 142 then ([0,3,5,10,22,25]) else ([0,3,5,10,22,28])) else (if i < 144 then ([0,3,5,10,22,38]) else ([0,3,5,10,22,41])))))) else (if i < 159 then (if i < 152 then (if i < 148 then (if i < 146 then ([0,3,5,10,22,44]) else (if i < 147 then ([0,3,5,10,22,49]) else ([0,3,5,10,22,50]))) else (if i < 150 then (if i < 149 then ([0,3,5,10,22,52]) else ([0,3,5,10,22,56])) else (if i < 151 then ([0,3,5,10,22,61]) else ([0,3,5,10,22,62])))) else (if i < 155 then (if i < 153 then ([0,3,5,10,28,31]) else (if i < 154 then ([0,3,5,10,28,44]) else ([0,3,5,10,28,47]))) else (if i < 157 then (if i < 156 then ([0,3,5,10,28,49]) else ([0,3,5,10,28,52])) else (if i < 158 then ([0,3,5,10,28,55]) else ([0,3,5,10,28,61]))))) else (if i < 166 then (if i < 162 then (if i < 160 then ([0,3,5,10,49,50]) else (if i < 161 then ([0,3,5,10,49,52]) else ([0,3,5,10,49,56]))) else (if i < 164 then (if i < 163 then ([0,3,5,10,49,61]) else ([0,3,5,10,49,62])) else (if i < 165 then ([0,3,5,10,52,55]) else ([0,3,5,10,52,56])))) else (if i < 170 then (if i < 168 then (if i < 167 then ([0,3,5,10,52,59]) else ([0,3,5,10,52,61])) else (if i < 169 then ([0,3,5,10,52,62]) else ([0,3,5,10,61,62]))) else (if i < 172 then (if i < 171 then ([0,3,5,14,22,26]) else ([0,3,5,14,22,38])) else (if i < 173 then ([0,3,5,14,22,42]) else ([0,3,5,14,22,62]))))))) else (if i < 203 then (if i < 188 then (if i < 181 then (if i < 177 then (if i < 175 then ([0,3,5,14,25,26]) else (if i < 176 then ([0,3,5,14,26,28]) else ([0,3,5,14,26,42]))) else (if i < 179 then (if i < 178 then ([0,3,5,14,26,44]) else ([0,3,5,14,26,50])) else (if i < 180 then ([0,3,5,14,26,56]) else ([0,3,5,14,26,62])))) else (if i < 184 then (if i < 182 then ([0,3,5,14,50,62]) else (if i < 183 then ([0,3,5,14,56,62]) else ([0,3,5,25,26,28]))) else (if i < 186 then (if i < 185 then ([0,3,5,25,26,41]) else ([0,3,5,25,26,42])) else (if i < 187 then ([0,3,5,25,26,56]) else ([0,3,5,25,26,61]))))) else (if i < 195 then (if i < 191 then (if i < 189 then ([0,3,5,25,26,62]) else (if i < 190 then ([0,3,5,25,42,56]) else ([0,3,5,25,56,59]))) else (if i < 193 then (if i < 192 then ([0,3,5,25,56,62]) else ([0,3,5,26,28,31])) else (if i < 194 then ([0,3,5,26,28,42]) else ([0,3,5,26,28,59])))) else (if i < 199 then (if i < 197 then (if i < 196 then ([0,3,5,26,28,62]) else ([0,3,5,26,42,62])) else (if i < 198 then ([0,3,5,26,44,56]) else ([0,3,5,26,44,62]))) else (if i < 201 then (if i < 200 then ([0,3,5,26,56,61]) else ([0,3,5,26,56,62])) else (if i < 202 then ([0,3,5,26,61,62]) else ([0,3,5,56,59,61])))))) else (if i < 218 then (if i < 210 then (if i < 206 then (if i < 204 then ([0,3,5,56,59,62]) else (if i < 205 then ([0,3,12,15,21,22]) else ([0,3,12,15,21,26]))) else (if i < 208 then (if i < 207 then ([0,3,12,15,21,37]) else ([0,3,12,15,21,38])) else (if i < 209 then ([0,3,12,15,21,42]) else ([0,3,12,15,21,49])))) else (if i < 214 then (if i < 212 then (if i < 211 then ([0,3,12,15,21,50]) else ([0,3,12,15,49,50])) else (if i < 213 then ([0,3,12,15,49,52]) else ([0,3,12,15,49,61]))) else (if i < 216 then (if i < 215 then ([0,3,12,15,49,62]) else ([0,3,12,21,22,25])) else (if i < 217 then ([0,3,12,21,22,37]) else ([0,3,12,21,22,49]))))) else (if i < 225 then (if i < 221 then (if i < 219 then ([0,3,12,21,22,61]) else (if i < 220 then ([0,3,12,21,26,31]) else ([0,3,12,21,31,37]))) else (if i < 223 then (if i < 222 then ([0,3,12,21,31,47]) else ([0,3,12,21,31,49])) else (if i < 224 then ([0,3,12,21,31,59]) else ([0,3,12,21,47,55])))) else (if i < 229 then (if i < 227 then (if i < 226 then ([0,3,12,21,49,59]) else ([0,3,12,21,55,59])) else (if i < 228 then ([0,3,12,21,55,62]) else ([0,3,12,31,49,61]))) else (if i < 231 then (if i < 230 then ([0,3,12,49,50,61]) else ([0,3,12,49,52,59])) else (if i < 232 then ([0,3,12,49,55,62]) else ([0,3,12,49,61,62]))))))))) else []
def archiveData : Array (List Nat) := #[
[6,40,48],
[0,3,63],
[0,24,40,48,7,9,14],
[0,24,40,48,7,9,17],
[0,24,40,48,7,9,19],
[0,24,40,48,7,9,22],
[0,24,40,48,7,9,31],
[0,24,40,48,7,9,55],
[0,24,40,48,7,9,57],
[0,24,40,48,7,9,59],
[0,24,40,48,7,9,62],
[0,24,40,48,7,11,13],
[0,24,40,48,7,11,19],
[0,24,40,48,7,11,21],
[0,24,40,48,7,11,31],
[0,24,40,48,7,11,55],
[0,24,40,48,7,11,57],
[0,24,40,48,7,11,59],
[0,24,40,48,7,11,60],
[0,24,40,48,7,31,47],
[0,24,40,48,7,57,62],
[0,24,40,48,9,14,17],
[0,24,40,48,9,14,19],
[0,24,40,48,9,14,22],
[0,24,40,48,9,17,33],
[0,24,40,48,9,17,35],
[0,24,40,48,9,19,21],
[0,24,40,48,9,19,22],
[0,24,40,48,9,19,35],
[0,24,40,48,9,19,37],
[0,24,40,48,9,19,38],
[0,24,40,48,9,22,38],
[0,24,40,48,11,13,14],
[0,24,40,48,11,13,19],
[0,24,40,48,11,19,35],
[0,36,40,48,7,11,13],
[0,36,40,48,7,11,19],
[0,36,40,48,7,11,21],
[0,36,40,48,7,11,31],
[0,36,40,48,7,11,33],
[0,36,40,48,7,11,35],
[0,36,40,48,7,11,47],
[0,36,40,48,7,11,55],
[0,36,40,48,7,13,14],
[0,36,40,48,7,13,21],
[0,36,40,48,7,13,22],
[0,36,40,48,7,13,25],
[0,36,40,48,7,13,28],
[0,36,40,48,7,13,31],
[0,36,40,48,7,13,33],
[0,36,40,48,7,13,35],
[0,36,40,48,7,25,31],
[0,36,40,48,7,25,33],
[0,36,40,48,7,25,34],
[0,36,40,48,7,28,31],
[0,36,40,48,7,31,33],
[0,36,40,48,7,31,35],
[0,36,40,48,7,31,59],
[0,36,40,48,7,33,34],
[0,36,40,48,7,35,59],
[0,36,40,48,13,14,21],
[0,36,40,48,13,14,28],
[0,36,40,48,13,14,31],
[0,36,40,48,13,21,25],
[0,36,40,48,13,21,28],
[0,36,40,48,13,21,31],
[0,36,40,48,13,21,33],
[0,36,40,48,13,22,28],
[0,36,40,48,13,22,31],
[0,36,40,48,13,28,31],
[0,36,40,48,13,31,33],
[0,36,40,48,33,31,34],
[0,20,40,48,7,11,12],
[0,20,40,48,7,11,13],
[0,20,40,48,7,11,19],
[0,20,40,48,7,11,25],
[0,20,40,48,7,11,31],
[0,20,40,48,7,11,55],
[0,20,40,48,7,11,60],
[0,20,40,48,7,12,25],
[0,20,40,48,7,12,31],
[0,20,40,48,7,12,35],
[0,20,40,48,7,12,37],
[0,20,40,48,7,12,47],
[0,20,40,48,7,12,59],
[0,20,40,48,7,12,60],
[0,20,40,48,7,12,61],
[0,20,40,48,7,13,14],
[0,20,40,48,7,13,19],
[0,20,40,48,7,13,25],
[0,20,40,48,7,13,31],
[0,20,40,48,7,13,35],
[0,20,40,48,7,13,37],
[0,20,40,48,7,13,38],
[0,20,40,48,7,13,47],
[0,20,40,48,7,13,55],
[0,20,40,48,7,13,60],
[0,20,40,48,7,13,61],
[0,20,40,48,7,19,25],
[0,20,40,48,7,19,31],
[0,20,40,48,7,19,35],
[0,20,40,48,7,19,37],
[0,20,40,48,7,19,47],
[0,20,40,48,7,19,55],
[0,20,40,48,7,19,59],
[0,20,40,48,7,25,31],
[0,20,40,48,7,25,60],
[0,20,40,48,7,31,35],
[0,20,40,48,7,31,37],
[0,20,40,48,7,31,47],
[0,20,40,48,7,31,55],
[0,20,40,48,7,31,59],
[0,20,40,48,7,31,61],
[0,20,40,48,7,35,37],
[0,20,40,48,7,35,47],
[0,20,40,48,7,35,55],
[0,20,40,48,7,37,38],
[0,20,40,48,7,37,47],
[0,20,40,48,7,37,55],
[0,20,40,48,7,37,60],
[0,20,40,48,7,37,61],
[0,20,40,48,7,47,55],
[0,20,40,48,7,47,60],
[0,20,40,48,7,47,61],
[0,20,40,48,13,14,25],
[0,20,40,48,13,14,31],
[0,20,40,48,13,14,60],
[0,20,40,48,13,14,61],
[0,20,40,48,13,19,25],
[0,20,40,48,13,19,31],
[0,20,40,48,13,25,26],
[0,20,40,48,13,25,31],
[0,20,40,48,13,25,37],
[0,20,40,48,13,25,47],
[0,20,40,48,13,25,60],
[0,20,40,48,13,25,61],
[0,20,40,48,13,26,31],
[0,20,40,48,13,26,60],
[0,20,40,48,13,31,47],
[0,20,40,48,13,31,61],
[0,20,40,48,13,31,62],
[0,20,40,48,19,25,26],
[0,20,40,48,19,25,31],
[0,20,40,48,19,25,35],
[0,20,40,48,19,31,35],
[0,20,40,48,19,31,47],
[0,20,40,48,25,12,26],
[0,20,40,48,25,12,37],
[0,20,40,48,25,12,38],
[0,20,40,48,25,12,60],
[0,20,40,48,25,26,31],
[0,20,40,48,25,31,47],
[0,60,12,48,7,11,19],
[0,60,12,48,7,11,21],
[0,60,12,48,7,11,55],
[0,60,12,48,7,19,21],
[0,60,12,48,7,19,25],
[0,60,12,48,7,19,31],
[0,60,12,48,7,19,47],
[0,60,12,48,7,21,22],
[0,60,12,48,7,21,25],
[0,60,12,48,7,21,37],
[0,60,12,48,7,21,38],
[0,60,12,48,7,21,55],
[0,60,12,48,21,22,25],
[0,60,12,48,21,25,37]
]
def permFast (i : Nat) : Nat × Nat := if i < 720 then (if i < 360 then (if i < 180 then (if i < 90 then (if i < 45 then (if i < 22 then (if i < 11 then (if i < 5 then (if i < 2 then (if i < 1 then ((44790,44790)) else ((38310,38310))) else (if i < 3 then ((43710,43710)) else (if i < 4 then ((30750,36150)) else ((36150,30750))))) else (if i < 8 then (if i < 6 then ((29670,29670)) else (if i < 7 then ((44610,44610)) else ((38130,38130)))) else (if i < 9 then ((42450,43350)) else (if i < 10 then ((23010,35610)) else ((34890,30390)))))) else (if i < 16 then (if i < 13 then (if i < 12 then ((21930,29130)) else ((43350,42450))) else (if i < 14 then ((30390,34890)) else (if i < 15 then ((42270,42270)) else ((22830,34530))))) else (if i < 19 then (if i < 17 then ((27150,27150)) else (if i < 18 then ((20670,26970)) else ((35610,23010)))) else (if i < 20 then ((29130,21930)) else (if i < 21 then ((34530,22830)) else ((21570,21570))))))) else (if i < 33 then (if i < 27 then (if i < 24 then (if i < 23 then ((26970,20670)) else ((20490,20490))) else (if i < 25 then ((44760,44760)) else (if i < 26 then ((38280,38280)) else ((43680,43680))))) else (if i < 30 then (if i < 28 then ((30720,36120)) else (if i < 29 then ((36120,30720)) else ((29640,29640)))) else (if i < 31 then ((44400,44550)) else (if i < 32 then ((37920,38070)) else ((41160,43260)))))) else (if i < 39 then (if i < 36 then (if i < 34 then ((15240,35490)) else (if i < 35 then ((33600,30300)) else ((14160,29010)))) else (if i < 37 then ((43140,42390)) else (if i < 38 then ((30180,34830)) else ((40980,42180))))) else (if i < 42 then (if i < 40 then ((15060,34410)) else (if i < 41 then ((25860,27060)) else ((12900,26850)))) else (if i < 43 then ((35400,22950)) else (if i < 44 then ((28920,21870)) else ((33240,22740)))))))) else (if i < 67 then (if i < 56 then (if i < 50 then (if i < 47 then (if i < 46 then ((13800,21450)) else ((25680,20580))) else (if i < 48 then ((12720,20370)) else (if i < 49 then ((44550,44400)) else ((38070,37920))))) else (if i < 53 then (if i < 51 then ((42390,43140)) else (if i < 52 then ((22950,35400)) else ((34830,30180)))) else (if i < 54 then ((21870,28920)) else (if i < 55 then ((44370,44370)) else ((37890,37890)))))) else (if i < 61 then (if i < 58 then (if i < 57 then ((41130,43080)) else ((15210,35310))) else (if i < 59 then ((33570,30120)) else (if i < 60 then ((14130,28830)) else ((41850,41850))))) else (if i < 64 then (if i < 62 then ((22410,34110)) else (if i < 63 then ((40770,41820)) else ((14850,34050)))) else (if i < 65 then ((18090,26340)) else (if i < 66 then ((11610,26310)) else ((34110,22410))))))) else (if i < 78 then (if i < 72 then (if i < 69 then (if i < 68 then ((21150,21150)) else ((33030,22380))) else (if i < 70 then ((13590,21090)) else (if i < 71 then ((17910,19860)) else ((11430,19830))))) else (if i < 75 then (if i < 73 then ((43260,41160)) else (if i < 74 then ((30300,33600)) else ((42180,40980)))) else (if i < 76 then ((22740,33240)) else (if i < 77 then ((27060,25860)) else ((20580,25680)))))) else (if i < 84 then (if i < 81 then (if i < 79 then ((43080,41130)) else (if i < 80 then ((30120,33570)) else ((40920,40920)))) else (if i < 82 then ((15000,33150)) else (if i < 83 then ((25800,25800)) else ((12840,25590))))) else (if i < 87 then (if i < 85 then ((41820,40770)) else (if i < 86 then ((22380,33030)) else ((40740,40740)))) else (if i < 88 then ((14820,32970)) else (if i < 89 then ((18060,25260)) else ((11580,25230))))))))) else (if i < 135 then (if i < 112 then (if i < 101 then (if i < 95 then (if i < 92 then (if i < 91 then ((26340,18090)) else ((19860,17910))) else (if i < 93 then ((25260,18060)) else (if i < 94 then ((12300,17850)) else ((17700,17700))))) else (if i < 98 then (if i < 96 then ((11220,17670)) else (if i < 97 then ((35490,15240)) else ((29010,14160)))) else (if i < 99 then ((34410,15060)) else (if i < 100 then ((21450,13800)) else ((26850,12900)))))) else (if i < 106 then (if i < 103 then (if i < 102 then ((20370,12720)) else ((35310,15210))) else (if i < 104 then ((28830,14130)) else (if i < 105 then ((33150,15000)) else ((13710,13710))))) else (if i < 109 then (if i < 107 then ((25590,12840)) else (if i < 108 then ((12630,12630)) else ((34050,14850)))) else (if i < 110 then ((21090,13590)) else (if i < 111 then ((32970,14820)) else ((13530,13530))))))) else (if i < 123 then (if i < 117 then (if i < 114 then (if i < 113 then ((17850,12300)) else ((11370,12270))) else (if i < 115 then ((26310,11610)) else (if i < 116 then ((19830,11430)) else ((25230,11580))))) else (if i < 120 then (if i < 118 then ((12270,11370)) else (if i < 119 then ((17670,11220)) else ((11190,11190)))) else (if i < 121 then ((44785,44785)) else (if i < 122 then ((38305,38305)) else ((43705,43705)))))) else (if i < 129 then (if i < 126 then (if i < 124 then ((30745,36145)) else (if i < 125 then ((36145,30745)) else ((29665,29665)))) else (if i < 127 then ((44605,44605)) else (if i < 128 then ((38125,38125)) else ((42445,43345))))) else (if i < 132 then (if i < 130 then ((23005,35605)) else (if i < 131 then ((34885,30385)) else ((21925,29125)))) else (if i < 133 then ((43345,42445)) else (if i < 134 then ((30385,34885)) else ((42265,42265)))))))) else (if i < 157 then (if i < 146 then (if i < 140 then (if i < 137 then (if i < 136 then ((22825,34525)) else ((27145,27145))) else (if i < 138 then ((20665,26965)) else (if i < 139 then ((35605,23005)) else ((29125,21925))))) else (if i < 143 then (if i < 141 then ((34525,22825)) else (if i < 142 then ((21565,21565)) else ((26965,20665)))) else (if i < 144 then ((20485,20485)) else (if i < 145 then ((44725,44750)) else ((38245,38270)))))) else (if i < 151 then (if i < 148 then (if i < 147 then ((43645,43670)) else ((30685,36110))) else (if i < 149 then ((36085,30710)) else (if i < 150 then ((29605,29630)) else ((44185,44535))))) else (if i < 154 then (if i < 152 then ((37705,38055)) else (if i < 153 then ((39865,43240)) else ((7465,35465)))) else (if i < 155 then ((32305,30280)) else (if i < 156 then ((6385,28985)) else ((42925,42375))))))) else (if i < 168 then (if i < 162 then (if i < 159 then (if i < 158 then ((29965,34815)) else ((39685,42160))) else (if i < 160 then ((7285,34385)) else (if i < 161 then ((24565,27040)) else ((5125,26825))))) else (if i < 165 then (if i < 163 then ((35185,22935)) else (if i < 164 then ((28705,21855)) else ((31945,22720)))) else (if i < 166 then ((6025,21425)) else (if i < 167 then ((24385,20560)) else ((4945,20345)))))) else (if i < 174 then (if i < 171 then (if i < 169 then ((44515,44390)) else (if i < 170 then ((38035,37910)) else ((42355,43130)))) else (if i < 172 then ((22915,35390)) else (if i < 173 then ((34795,30170)) else ((21835,28910))))) else (if i < 177 then (if i < 175 then ((44155,44355)) else (if i < 176 then ((37675,37875)) else ((39835,43060)))) else (if i < 178 then ((7435,35285)) else (if i < 179 then ((32275,30100)) else ((6355,28805)))))))))) else (if i < 270 then (if i < 225 then (if i < 202 then (if i < 191 then (if i < 185 then (if i < 182 then (if i < 181 then ((41635,41835)) else ((22195,34095))) else (if i < 183 then ((39475,41800)) else (if i < 184 then ((7075,34025)) else ((16795,26320))))) else (if i < 188 then (if i < 186 then ((3835,26285)) else (if i < 187 then ((33895,22395)) else ((20935,21135)))) else (if i < 189 then ((31735,22360)) else (if i < 190 then ((5815,21065)) else ((16615,19840)))))) else (if i < 196 then (if i < 193 then (if i < 192 then ((3655,19805)) else ((43225,41150))) else (if i < 194 then ((30265,33590)) else (if i < 195 then ((42145,40970)) else ((22705,33230))))) else (if i < 199 then (if i < 197 then ((27025,25850)) else (if i < 198 then ((20545,25670)) else ((42865,41115)))) else (if i < 200 then ((29905,33555)) else (if i < 201 then ((39625,40900)) else ((7225,33125))))))) else (if i < 213 then (if i < 207 then (if i < 204 then (if i < 203 then ((24505,25780)) else ((5065,25565))) else (if i < 205 then ((41605,40755)) else (if i < 206 then ((22165,33015)) else ((39445,40720))))) else (if i < 210 then (if i < 208 then ((7045,32945)) else (if i < 209 then ((16765,25240)) else ((3805,25205)))) else (if i < 211 then ((26125,18075)) else (if i < 212 then ((19645,17895)) else ((23965,18040)))))) else (if i < 219 then (if i < 216 then (if i < 214 then ((4525,17825)) else (if i < 215 then ((16405,17680)) else ((3445,17645)))) else (if i < 217 then ((35455,15230)) else (if i < 218 then ((28975,14150)) else ((34375,15050))))) else (if i < 222 then (if i < 220 then ((21415,13790)) else (if i < 221 then ((26815,12890)) else ((20335,12710)))) else (if i < 223 then ((35095,15195)) else (if i < 224 then ((28615,14115)) else ((31855,14980)))))))) else (if i < 247 then (if i < 236 then (if i < 230 then (if i < 227 then (if i < 226 then ((5935,13685)) else ((24295,12820))) else (if i < 228 then ((4855,12605)) else (if i < 229 then ((33835,14835)) else ((20875,13575))))) else (if i < 233 then (if i < 231 then ((31675,14800)) else (if i < 232 then ((5755,13505)) else ((16555,12280)))) else (if i < 234 then ((3595,12245)) else (if i < 235 then ((26095,11595)) else ((19615,11415)))))) else (if i < 241 then (if i < 238 then (if i < 237 then ((23935,11560)) else ((4495,11345))) else (if i < 239 then ((16375,11200)) else (if i < 240 then ((3415,11165)) else ((44750,44725))))) else (if i < 244 then (if i < 242 then ((38270,38245)) else (if i < 243 then ((43670,43645)) else ((30710,36085)))) else (if i < 245 then ((36110,30685)) else (if i < 246 then ((29630,29605)) else ((44390,44515))))))) else (if i < 258 then (if i < 252 then (if i < 249 then (if i < 248 then ((37910,38035)) else ((41150,43225))) else (if i < 250 then ((15230,35455)) else (if i < 251 then ((33590,30265)) else ((14150,28975))))) else (if i < 255 then (if i < 253 then ((43130,42355)) else (if i < 254 then ((30170,34795)) else ((40970,42145)))) else (if i < 256 then ((15050,34375)) else (if i < 257 then ((25850,27025)) else ((12890,26815)))))) else (if i < 264 then (if i < 261 then (if i < 259 then ((35390,22915)) else (if i < 260 then ((28910,21835)) else ((33230,22705)))) else (if i < 262 then ((13790,21415)) else (if i < 263 then ((25670,20545)) else ((12710,20335))))) else (if i < 267 then (if i < 265 then ((44720,44720)) else (if i < 266 then ((38240,38240)) else ((43640,43640)))) else (if i < 268 then ((30680,36080)) else (if i < 269 then ((36080,30680)) else ((29600,29600))))))))) else (if i < 315 then (if i < 292 then (if i < 281 then (if i < 275 then (if i < 272 then (if i < 271 then ((44180,44505)) else ((37700,38025))) else (if i < 273 then ((39860,43210)) else (if i < 274 then ((7460,35435)) else ((32300,30250))))) else (if i < 278 then (if i < 276 then ((6380,28955)) else (if i < 277 then ((42920,42345)) else ((29960,34785)))) else (if i < 279 then ((39680,42130)) else (if i < 280 then ((7280,34355)) else ((24560,27010)))))) else (if i < 286 then (if i < 283 then (if i < 282 then ((5120,26795)) else ((35180,22905))) else (if i < 284 then ((28700,21825)) else (if i < 285 then ((31940,22690)) else ((6020,21395))))) else (if i < 289 then (if i < 287 then ((24380,20530)) else (if i < 288 then ((4940,20315)) else ((44300,44300)))) else (if i < 290 then ((37820,37820)) else (if i < 291 then ((41060,43010)) else ((15140,35240))))))) else (if i < 303 then (if i < 297 then (if i < 294 then (if i < 293 then ((33500,30050)) else ((14060,28760))) else (if i < 295 then ((44120,44295)) else (if i < 296 then ((37640,37815)) else ((39800,43000))))) else (if i < 300 then (if i < 298 then ((7400,35225)) else (if i < 299 then ((32240,30040)) else ((6320,28745)))) else (if i < 301 then ((40340,41715)) else (if i < 302 then ((14420,33945)) else ((39260,41710)))))) else (if i < 309 then (if i < 306 then (if i < 304 then ((6860,33935)) else (if i < 305 then ((9020,26170)) else ((2540,26165)))) else (if i < 307 then ((32600,22275)) else (if i < 308 then ((13160,20985)) else ((31520,22270))))) else (if i < 312 then (if i < 310 then ((5600,20975)) else (if i < 311 then ((8840,19690)) else ((2360,19685)))) else (if i < 313 then ((43010,41060)) else (if i < 314 then ((30050,33500)) else ((40850,40850)))))))) else (if i < 337 then (if i < 326 then (if i < 320 then (if i < 317 then (if i < 316 then ((14930,33080)) else ((25730,25730))) else (if i < 318 then ((12770,25520)) else (if i < 319 then ((42830,41055)) else ((29870,33495))))) else (if i < 323 then (if i < 321 then ((39590,40840)) else (if i < 322 then ((7190,33065)) else ((24470,25720)))) else (if i < 324 then ((5030,25505)) else (if i < 325 then ((40310,40635)) else ((14390,32865)))))) else (if i < 331 then (if i < 328 then (if i < 327 then ((39230,40630)) else ((6830,32855))) else (if i < 329 then ((8990,25090)) else (if i < 330 then ((2510,25085)) else ((24830,17955))))) else (if i < 334 then (if i < 332 then ((11870,17745)) else (if i < 333 then ((23750,17950)) else ((4310,17735)))) else (if i < 335 then ((8630,17530)) else (if i < 336 then ((2150,17525)) else ((35240,15140))))))) else (if i < 348 then (if i < 342 then (if i < 339 then (if i < 338 then ((28760,14060)) else ((33080,14930))) else (if i < 340 then ((13640,13640)) else (if i < 341 then ((25520,12770)) else ((12560,12560))))) else (if i < 345 then (if i < 343 then ((35060,15135)) else (if i < 344 then ((28580,14055)) else ((31820,14920)))) else (if i < 346 then ((5900,13625)) else (if i < 347 then ((24260,12760)) else ((4820,12545)))))) else (if i < 354 then (if i < 351 then (if i < 349 then ((32540,14715)) else (if i < 350 then ((13100,13425)) else ((31460,14710)))) else (if i < 352 then ((5540,13415)) else (if i < 353 then ((8780,12130)) else ((2300,12125))))) else (if i < 357 then (if i < 355 then ((24800,11475)) else (if i < 356 then ((11840,11265)) else ((23720,11470)))) else (if i < 358 then ((4280,11255)) else (if i < 359 then ((8600,11050)) else ((2120,11045))))))))))) else (if i < 540 then (if i < 450 then (if i < 405 then (if i < 382 then (if i < 371 then (if i < 365 then (if i < 362 then (if i < 361 then ((44535,44185)) else ((38055,37705))) else (if i < 363 then ((42375,42925)) else (if i < 364 then ((22935,35185)) else ((34815,29965))))) else (if i < 368 then (if i < 366 then ((21855,28705)) else (if i < 367 then ((44355,44155)) else ((37875,37675)))) else (if i < 369 then ((41115,42865)) else (if i < 370 then ((15195,35095)) else ((33555,29905)))))) else (if i < 376 then (if i < 373 then (if i < 372 then ((14115,28615)) else ((41835,41635))) else (if i < 374 then ((22395,33895)) else (if i < 375 then ((40755,41605)) else ((14835,33835))))) else (if i < 379 then (if i < 377 then ((18075,26125)) else (if i < 378 then ((11595,26095)) else ((34095,22195)))) else (if i < 380 then ((21135,20935)) else (if i < 381 then ((33015,22165)) else ((13575,20875))))))) else (if i < 393 then (if i < 387 then (if i < 384 then (if i < 383 then ((17895,19645)) else ((11415,19615))) else (if i < 385 then ((44505,44180)) else (if i < 386 then ((38025,37700)) else ((42345,42920))))) else (if i < 390 then (if i < 388 then ((22905,35180)) else (if i < 389 then ((34785,29960)) else ((21825,28700)))) else (if i < 391 then ((44145,44145)) else (if i < 392 then ((37665,37665)) else ((39825,42850)))))) else (if i < 399 then (if i < 396 then (if i < 394 then ((7425,35075)) else (if i < 395 then ((32265,29890)) else ((6345,28595)))) else (if i < 397 then ((41625,41625)) else (if i < 398 then ((22185,33885)) else ((39465,41590))))) else (if i < 402 then (if i < 400 then ((7065,33815)) else (if i < 401 then ((16785,26110)) else ((3825,26075)))) else (if i < 403 then ((33885,22185)) else (if i < 404 then ((20925,20925)) else ((31725,22150)))))))) else (if i < 427 then (if i < 416 then (if i < 410 then (if i < 407 then (if i < 406 then ((5805,20855)) else ((16605,19630))) else (if i < 408 then ((3645,19595)) else (if i < 409 then ((44295,44120)) else ((37815,37640))))) else (if i < 413 then (if i < 411 then ((41055,42830)) else (if i < 412 then ((15135,35060)) else ((33495,29870)))) else (if i < 414 then ((14055,28580)) else (if i < 415 then ((44115,44115)) else ((37635,37635)))))) else (if i < 421 then (if i < 418 then (if i < 417 then ((39795,42820)) else ((7395,35045))) else (if i < 419 then ((32235,29860)) else (if i < 420 then ((6315,28565)) else ((40335,41535))))) else (if i < 424 then (if i < 422 then ((14415,33765)) else (if i < 423 then ((39255,41530)) else ((6855,33755)))) else (if i < 425 then ((9015,25990)) else (if i < 426 then ((2535,25985)) else ((32595,22095))))))) else (if i < 438 then (if i < 432 then (if i < 429 then (if i < 428 then ((13155,20805)) else ((31515,22090))) else (if i < 430 then ((5595,20795)) else (if i < 431 then ((8835,19510)) else ((2355,19505))))) else (if i < 435 then (if i < 433 then ((41715,40340)) else (if i < 434 then ((22275,32600)) else ((40635,40310)))) else (if i < 436 then ((14715,32540)) else (if i < 437 then ((17955,24830)) else ((11475,24800)))))) else (if i < 444 then (if i < 441 then (if i < 439 then ((41535,40335)) else (if i < 440 then ((22095,32595)) else ((39375,40300)))) else (if i < 442 then ((6975,32525)) else (if i < 443 then ((16695,24820)) else ((3735,24785))))) else (if i < 447 then (if i < 445 then ((40275,40275)) else (if i < 446 then ((14355,32505)) else ((39195,40270)))) else (if i < 448 then ((6795,32495)) else (if i < 449 then ((8955,24730)) else ((2475,24725))))))))) else (if i < 495 then (if i < 472 then (if i < 461 then (if i < 455 then (if i < 452 then (if i < 451 then ((17055,17055)) else ((10575,17025))) else (if i < 453 then ((15975,17050)) else (if i < 454 then ((3015,17015)) else ((8415,16990))))) else (if i < 458 then (if i < 456 then ((1935,16985)) else (if i < 457 then ((33945,14420)) else ((20985,13160)))) else (if i < 459 then ((32865,14390)) else (if i < 460 then ((13425,13100)) else ((17745,11870)))))) else (if i < 466 then (if i < 463 then (if i < 462 then ((11265,11840)) else ((33765,14415))) else (if i < 464 then ((20805,13155)) else (if i < 465 then ((31605,14380)) else ((5685,13085))))) else (if i < 469 then (if i < 467 then ((16485,11860)) else (if i < 468 then ((3525,11825)) else ((32505,14355)))) else (if i < 470 then ((13065,13065)) else (if i < 471 then ((31425,14350)) else ((5505,13055))))))) else (if i < 483 then (if i < 477 then (if i < 474 then (if i < 473 then ((8745,11770)) else ((2265,11765))) else (if i < 475 then ((17025,10575)) else (if i < 476 then ((10545,10545)) else ((15945,10570))))) else (if i < 480 then (if i < 478 then ((2985,10535)) else (if i < 479 then ((8385,10510)) else ((1905,10505)))) else (if i < 481 then ((43240,39865)) else (if i < 482 then ((30280,32305)) else ((42160,39685)))))) else (if i < 489 then (if i < 486 then (if i < 484 then ((22720,31945)) else (if i < 485 then ((27040,24565)) else ((20560,24385)))) else (if i < 487 then ((43060,39835)) else (if i < 488 then ((30100,32275)) else ((40900,39625))))) else (if i < 492 then (if i < 490 then ((14980,31855)) else (if i < 491 then ((25780,24505)) else ((12820,24295)))) else (if i < 493 then ((41800,39475)) else (if i < 494 then ((22360,31735)) else ((40720,39445)))))))) else (if i < 517 then (if i < 506 then (if i < 500 then (if i < 497 then (if i < 496 then ((14800,31675)) else ((18040,23965))) else (if i < 498 then ((11560,23935)) else (if i < 499 then ((26320,16795)) else ((19840,16615))))) else (if i < 503 then (if i < 501 then ((25240,16765)) else (if i < 502 then ((12280,16555)) else ((17680,16405)))) else (if i < 504 then ((11200,16375)) else (if i < 505 then ((43210,39860)) else ((30250,32300)))))) else (if i < 511 then (if i < 508 then (if i < 507 then ((42130,39680)) else ((22690,31940))) else (if i < 509 then ((27010,24560)) else (if i < 510 then ((20530,24380)) else ((42850,39825))))) else (if i < 514 then (if i < 512 then ((29890,32265)) else (if i < 513 then ((39610,39610)) else ((7210,31835)))) else (if i < 515 then ((24490,24490)) else (if i < 516 then ((5050,24275)) else ((41590,39465))))))) else (if i < 528 then (if i < 522 then (if i < 519 then (if i < 518 then ((22150,31725)) else ((39430,39430))) else (if i < 520 then ((7030,31655)) else (if i < 521 then ((16750,23950)) else ((3790,23915))))) else (if i < 525 then (if i < 523 then ((26110,16785)) else (if i < 524 then ((19630,16605)) else ((23950,16750)))) else (if i < 526 then ((4510,16535)) else (if i < 527 then ((16390,16390)) else ((3430,16355)))))) else (if i < 534 then (if i < 531 then (if i < 529 then ((43000,39800)) else (if i < 530 then ((30040,32240)) else ((40840,39590)))) else (if i < 532 then ((14920,31820)) else (if i < 533 then ((25720,24470)) else ((12760,24260))))) else (if i < 537 then (if i < 535 then ((42820,39795)) else (if i < 536 then ((29860,32235)) else ((39580,39580)))) else (if i < 538 then ((7180,31805)) else (if i < 539 then ((24460,24460)) else ((5020,24245)))))))))) else (if i < 630 then (if i < 585 then (if i < 562 then (if i < 551 then (if i < 545 then (if i < 542 then (if i < 541 then ((40300,39375)) else ((14380,31605))) else (if i < 543 then ((39220,39370)) else (if i < 544 then ((6820,31595)) else ((8980,23830))))) else (if i < 548 then (if i < 546 then ((2500,23825)) else (if i < 547 then ((24820,16695)) else ((11860,16485)))) else (if i < 549 then ((23740,16690)) else (if i < 550 then ((4300,16475)) else ((8620,16270)))))) else (if i < 556 then (if i < 553 then (if i < 552 then ((2140,16265)) else ((41710,39260))) else (if i < 554 then ((22270,31520)) else (if i < 555 then ((40630,39230)) else ((14710,31460))))) else (if i < 559 then (if i < 557 then ((17950,23750)) else (if i < 558 then ((11470,23720)) else ((41530,39255)))) else (if i < 560 then ((22090,31515)) else (if i < 561 then ((39370,39220)) else ((6970,31445))))))) else (if i < 573 then (if i < 567 then (if i < 564 then (if i < 563 then ((16690,23740)) else ((3730,23705))) else (if i < 565 then ((40270,39195)) else (if i < 566 then ((14350,31425)) else ((39190,39190))))) else (if i < 570 then (if i < 568 then ((6790,31415)) else (if i < 569 then ((8950,23650)) else ((2470,23645)))) else (if i < 571 then ((17050,15975)) else (if i < 572 then ((10570,15945)) else ((15970,15970)))))) else (if i < 579 then (if i < 576 then (if i < 574 then ((3010,15935)) else (if i < 575 then ((8410,15910)) else ((1930,15905)))) else (if i < 577 then ((26170,9020)) else (if i < 578 then ((19690,8840)) else ((25090,8990))))) else (if i < 582 then (if i < 580 then ((12130,8780)) else (if i < 581 then ((17530,8630)) else ((11050,8600)))) else (if i < 583 then ((25990,9015)) else (if i < 584 then ((19510,8835)) else ((23830,8980)))))))) else (if i < 607 then (if i < 596 then (if i < 590 then (if i < 587 then (if i < 586 then ((4390,8765)) else ((16270,8620))) else (if i < 588 then ((3310,8585)) else (if i < 589 then ((24730,8955)) else ((11770,8745))))) else (if i < 593 then (if i < 591 then ((23650,8950)) else (if i < 592 then ((4210,8735)) else ((8530,8530)))) else (if i < 594 then ((2050,8525)) else (if i < 595 then ((16990,8415)) else ((10510,8385)))))) else (if i < 601 then (if i < 598 then (if i < 597 then ((15910,8410)) else ((2950,8375))) else (if i < 599 then ((8350,8350)) else (if i < 600 then ((1870,8345)) else ((35465,7465))))) else (if i < 604 then (if i < 602 then ((28985,6385)) else (if i < 603 then ((34385,7285)) else ((21425,6025)))) else (if i < 605 then ((26825,5125)) else (if i < 606 then ((20345,4945)) else ((35285,7435))))))) else (if i < 618 then (if i < 612 then (if i < 609 then (if i < 608 then ((28805,6355)) else ((33125,7225))) else (if i < 610 then ((13685,5935)) else (if i < 611 then ((25565,5065)) else ((12605,4855))))) else (if i < 615 then (if i < 613 then ((34025,7075)) else (if i < 614 then ((21065,5815)) else ((32945,7045)))) else (if i < 616 then ((13505,5755)) else (if i < 617 then ((17825,4525)) else ((11345,4495)))))) else (if i < 624 then (if i < 621 then (if i < 619 then ((26285,3835)) else (if i < 620 then ((19805,3655)) else ((25205,3805)))) else (if i < 622 then ((12245,3595)) else (if i < 623 then ((17645,3445)) else ((11165,3415))))) else (if i < 627 then (if i < 625 then ((35435,7460)) else (if i < 626 then ((28955,6380)) else ((34355,7280)))) else (if i < 628 then ((21395,6020)) else (if i < 629 then ((26795,5120)) else ((20315,4940))))))))) else (if i < 675 then (if i < 652 then (if i < 641 then (if i < 635 then (if i < 632 then (if i < 631 then ((35075,7425)) else ((28595,6345))) else (if i < 633 then ((31835,7210)) else (if i < 634 then ((5915,5915)) else ((24275,5050))))) else (if i < 638 then (if i < 636 then ((4835,4835)) else (if i < 637 then ((33815,7065)) else ((20855,5805)))) else (if i < 639 then ((31655,7030)) else (if i < 640 then ((5735,5735)) else ((16535,4510)))))) else (if i < 646 then (if i < 643 then (if i < 642 then ((3575,4475)) else ((26075,3825))) else (if i < 644 then ((19595,3645)) else (if i < 645 then ((23915,3790)) else ((4475,3575))))) else (if i < 649 then (if i < 647 then ((16355,3430)) else (if i < 648 then ((3395,3395)) else ((35225,7400)))) else (if i < 650 then ((28745,6320)) else (if i < 651 then ((33065,7190)) else ((13625,5900))))))) else (if i < 663 then (if i < 657 then (if i < 654 then (if i < 653 then ((25505,5030)) else ((12545,4820))) else (if i < 655 then ((35045,7395)) else (if i < 656 then ((28565,6315)) else ((31805,7180))))) else (if i < 660 then (if i < 658 then ((5885,5885)) else (if i < 659 then ((24245,5020)) else ((4805,4805)))) else (if i < 661 then ((32525,6975)) else (if i < 662 then ((13085,5685)) else ((31445,6970)))))) else (if i < 669 then (if i < 666 then (if i < 664 then ((5525,5675)) else (if i < 665 then ((8765,4390)) else ((2285,4385)))) else (if i < 667 then ((24785,3735)) else (if i < 668 then ((11825,3525)) else ((23705,3730))))) else (if i < 672 then (if i < 670 then ((4265,3515)) else (if i < 671 then ((8585,3310)) else ((2105,3305)))) else (if i < 673 then ((33935,6860)) else (if i < 674 then ((20975,5600)) else ((32855,6830)))))))) else (if i < 697 then (if i < 686 then (if i < 680 then (if i < 677 then (if i < 676 then ((13415,5540)) else ((17735,4310))) else (if i < 678 then ((11255,4280)) else (if i < 679 then ((33755,6855)) else ((20795,5595))))) else (if i < 683 then (if i < 681 then ((31595,6820)) else (if i < 682 then ((5675,5525)) else ((16475,4300)))) else (if i < 684 then ((3515,4265)) else (if i < 685 then ((32495,6795)) else ((13055,5505)))))) else (if i < 691 then (if i < 688 then (if i < 687 then ((31415,6790)) else ((5495,5495))) else (if i < 689 then ((8735,4210)) else (if i < 690 then ((2255,4205)) else ((17015,3015))))) else (if i < 694 then (if i < 692 then ((10535,2985)) else (if i < 693 then ((15935,3010)) else ((2975,2975)))) else (if i < 695 then ((8375,2950)) else (if i < 696 then ((1895,2945)) else ((26165,2540))))))) else (if i < 708 then (if i < 702 then (if i < 699 then (if i < 698 then ((19685,2360)) else ((25085,2510))) else (if i < 700 then ((12125,2300)) else (if i < 701 then ((17525,2150)) else ((11045,2120))))) else (if i < 705 then (if i < 703 then ((25985,2535)) else (if i < 704 then ((19505,2355)) else ((23825,2500)))) else (if i < 706 then ((4385,2285)) else (if i < 707 then ((16265,2140)) else ((3305,2105)))))) else (if i < 714 then (if i < 711 then (if i < 709 then ((24725,2475)) else (if i < 710 then ((11765,2265)) else ((23645,2470)))) else (if i < 712 then ((4205,2255)) else (if i < 713 then ((8525,2050)) else ((2045,2045))))) else (if i < 717 then (if i < 715 then ((16985,1935)) else (if i < 716 then ((10505,1905)) else ((15905,1930)))) else (if i < 718 then ((2945,1895)) else (if i < 719 then ((8345,1870)) else ((1865,1865)))))))))))) else (0,0)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def routeRow (i : Nat) : Array Nat := if i < 233 then (if i < 116 then (if i < 58 then (if i < 29 then (if i < 14 then (if i < 7 then (if i < 3 then (if i < 1 then (#[0,1,1,55491,1,63171,64707,109639,1,70851,72387,117319,73923,118855,119239,165071,1,78531,80067,124999,81603,126535,126919,172751,83139,128071,128455,174287,128839,174671,174799,220831,1,86211,87747,132679,89283,134215,134599,180431,90819,135751,136135,181967,136519,182351,182479,228511,92355,137287,137671,183503,138055,183887,184015,230047,138439,184271,184399,230431,184527,230559,230623,276735]) else (if i < 2 then (#[0,1,1,0,1,293957,293955,1,1,301637,301635,1,349376,377027,377024,349388,1,309317,309315,1,357056,377411,377408,357068,358592,377539,377536,358604,423552,10782768,10782760,423555,1,316997,316995,1,364736,377795,377792,364748,366272,377923,377920,366284,423936,10775088,10775080,423939,367808,378051,378048,367820,424064,10767408,10767400,424067,424128,10759728,10759720,424131,10792131,470211,470208,10792128]) else (#[0,1,1,1,1,1,1,0,1,392387,393923,395469,395459,393933,392397,1,1,400067,401603,403149,403139,401613,400077,1,451200,512640,520320,528025,528000,520345,512665,451228,1,407747,409283,410829,410819,409293,407757,1,458880,514176,521856,529561,529536,521881,514201,458908,460416,514560,522240,529945,529920,522265,514585,460444,599232,601152,608832,616519,616512,608839,601159,599288]))) else (if i < 5 then (if i < 4 then (#[0,1,1,349388,1,347852,340163,1,1,340172,347843,1,349379,1,1,0,1,10780976,10781040,543385,10780656,543001,541447,10779078,10779120,541465,542983,10780614,543367,10780998,10780934,1,1,10773296,10773360,551065,10772976,550681,549127,10771398,10771440,549145,550663,10772934,551047,10773318,10773254,1,10828995,606912,614592,9,622272,9,9,630009,629952,9,9,622329,9,614649,606969,10829055]) else (#[0,1,1,423555,1,431235,432771,451228,1,438915,440451,449692,441987,448156,446620,1,1,446595,448131,442012,449667,440476,438940,1,451203,432796,431260,1,423580,1,1,0,1,500931,502467,639559,504003,641095,641479,645369,505539,642631,643015,644985,643399,644601,644217,507133,507075,644167,644551,643449,644935,643065,642681,505597,645319,641529,641145,504061,639609,502525,500989,1])) else (if i < 6 then (#[0,1,1,10792128,1,10799808,10801344,599288,1,10807488,10809024,598904,10810560,598520,580039,10829055,1,10815168,10816704,597368,10818240,596984,587719,10827519,10819776,595448,589255,10825983,589639,10824447,10822911,1,1,10822848,10824384,589688,10825920,589304,595399,10819839,10827456,587768,596935,10818303,597319,10816767,10815231,1,10828992,580088,598471,10810623,598855,10809087,10807551,1,599239,10801407,10799871,1,10792191,1,1,0]) else (#[0,1,1,0,1,0,662598,1,1,718025,745664,1,753344,1,800581,754890,1,725705,746048,1,753728,1,800709,755274,10782912,846725,883587,10782896,891267,10782768,17,892805,1,733385,746432,1,754112,1,800837,755658,10775232,846853,883715,10775216,891395,10775088,17,892933,10767552,846917,883779,10767536,891459,10767408,17,892997,923712,17,17,931397,17,939077,985157,17])))) else (if i < 10 then (if i < 8 then (#[0,1,1,0,1,753344,754880,1,1,761024,762560,1,0,1,1,1040591,1,10780992,10780928,1,10779106,1078528,1078912,10782192,10780642,1086208,1086592,10782184,1,10782768,10782760,1132672,1,10773312,10773248,1,10771426,1078592,1078976,10774512,10772962,1086272,1086656,10774504,1,10775088,10775080,1132736,15,1152704,1160384,10810563,1171136,15,15,1206080,1178816,15,15,1206464,10792131,1224512,1224896,15]) else (if i < 9 then (#[0,1,1,0,1,1,800579,1,1,1,808259,1,1,0,1252558,1,1,862085,884352,1,1080064,1326741,1344384,1080460,1087744,1325205,1344768,1088140,1388173,1,10782760,1395868,1,869765,884736,1,1081600,1334421,1344512,1081996,1089280,1332885,1344896,1089676,1389709,1,10775080,1397404,1153728,1437891,1483968,1161411,1520960,10767408,10767400,1528643,1521344,10759728,10759720,1529027,10792131,1575107,1621187,10792128]) else (#[0,1,1,0,1,891267,892803,1,1,898947,900483,1,1,1388173,1395853,1132684,1,906627,908163,1,1,1386637,1394317,1140364,1,1385101,1392781,1141900,0,1,1,1667743,1,928320,936000,1,1174208,1521216,1528896,1206339,1181888,1521600,1529280,1206723,1613005,10775088,10775080,1713347,1189568,1521984,1529664,1207107,1611469,10767408,10767400,1713731,1609933,10759728,10759720,1713859,1,1758940,1766620,10792128]))) else (if i < 12 then (if i < 11 then (#[0,1,1,0,1,939077,985155,1,1,946757,992835,1,1224512,1575107,1621184,1224908,1,954437,1000515,1,1232192,1575491,1621568,1232588,1233728,1575619,1621696,1234124,1758940,1,10782760,1766653,1,962117,1008195,1,1239872,1575875,1621952,1240268,1241408,1576003,1622080,1241804,1757404,1,10775080,1765117,1242944,1576131,1622208,1243340,1755868,1,10767400,1763581,1754332,1,10759720,1762045,1,0,1806590,1]) else (#[0,1,1,1,1,1,1,0,1,1,1361280,1086741,1362816,1080981,10782492,1,1,1,1368960,1094421,1370496,1079445,10780956,1,1,0,10782782,1,10782910,1,1848990,1142431,1,1468611,1534784,10742593,1542464,10742529,10822897,1,1550400,10740707,15,1933547,15,1932523,1937223,10742229,1558080,10742243,15,1935083,15,1932139,1937351,10740693,10822861,1,1941063,10742583,1941191,10742647,15,2027775])) else (if i < 13 then (#[0,1,1,1,1,1,1,0,1,1499328,1500864,10810610,1502400,10809074,10807538,1,1,1507008,1508544,10818290,1510080,10816754,10815218,1,1,10822861,10824397,2027527,10825933,2027655,2027719,10819832,1,1514688,1516224,10825970,1517760,10824434,10822898,1,1,10815181,10816717,2019847,10818253,2019975,2020039,10827512,1,10807501,10809037,2012167,10810573,2012295,2012359,10829048,0,1,1,10792156,1,10799836,10801372,2073855]) else (#[0,1,1,1,1,1,1,0,1,1176771,10759912,1547469,10752232,1545933,1636557,1,1,1184451,10759528,1555149,10751848,1553613,1644237,1,1233987,1,1948743,10757958,1956423,10750278,13,1741551,1,1192131,10757992,1562829,10750312,1561293,1651917,1,1241667,1,1950279,10759494,1957959,10751814,13,1749231,1243203,1,1950663,10759878,1958343,10752198,13,1750767,1,0,10759686,1,10752006,1,2075774,10801407]))))) else (if i < 21 then (if i < 17 then (if i < 15 then (#[0,1,1,0,1,0,0,1,1,2136901,2136899,1,2136896,1,1,2136902,1,2137029,2137027,1,2137024,1,1,2137030,31,2183045,2183043,29,2183040,25,17,2183046,1,2137157,2137155,1,2137152,1,1,2137158,31,2183173,2183171,29,2183168,25,17,2183174,31,2183237,2183235,29,2183232,25,17,2183238,2229312,17,17,2229318,17,2229317,2229315,17]) else (if i < 16 then (#[0,1,1,0,1,0,2136901,1,1,0,2144581,1,2146117,1,2284745,2146505,1,2340497,10782144,1,10782528,1,2367237,10782512,10782912,1,2374917,10782896,2376453,10782768,17,2376841,1,2348177,10774464,1,10774848,1,2367301,10774832,10775232,1,2374981,10775216,2376517,10775088,17,2376905,31,2422985,2450627,29,2458307,25,17,2459849,2465987,17,17,2467529,17,2469065,2515145,17]) else (#[0,1,1,0,1,0,2136899,1,1,2144581,0,1,2561216,1,1,2553548,1,10780608,10779108,1,10782464,1,2588419,10782576,10782912,2588800,1,10782896,2634880,25,17,2634499,1,10772928,10771428,1,10774784,1,2588483,10774896,10775232,2588864,1,10775216,2634944,25,17,2634563,27,2680643,2681024,27,2719040,25,27,2726723,2727104,27,17,2719427,27,2772803,2773184,27]))) else (if i < 19 then (if i < 18 then (#[0,1,1,0,1,0,1,1,1,2284745,1,1,1,1,0,1,1,2367365,2588547,1,2596227,1,2828165,2597765,10782912,2874117,2910979,10782896,2918659,10782768,1,2920197,1,2367493,2588675,1,2596355,1,2828293,2597893,10775232,2874181,2911043,10775216,2918723,10775088,1,2920261,10767552,2966341,3003203,10767536,3010883,10767408,17,3012421,3043136,17,17,3050821,17,3058501,3104581,17]) else (#[0,1,1,0,1,0,2183045,1,1,1,2588800,1,2596480,1,2874117,2598026,1,1,2589184,1,2596864,1,2874245,2598410,1,0,3141507,1,3149187,1,17,3150725,1,2438345,2680899,1,2688579,1,2966597,2690117,10775232,3196741,3233539,10775216,3241219,10775088,17,3242757,10767552,3196869,3233667,10767536,3241347,10767408,17,3242885,3273600,1,17,3281285,17,3288965,3335045,17])) else (if i < 20 then (#[0,1,1,0,1,0,2183043,1,1,2374917,1,1,2642560,1,2910979,2644106,1,2382597,1,1,2642944,1,2911107,2644490,1,3141507,0,1,3365760,10782768,1,3373445,1,2451395,2681792,1,2720832,1,3003459,2728517,10775232,3233603,3417923,10775216,3457856,10775088,17,3465541,10767552,3233731,3418051,10767536,3457984,10767408,17,3465669,3502464,17,1,3510147,17,3556227,3602307,17]) else (#[0,1,1,0,1,0,2229312,1,1,2465987,2727104,1,2734784,1,3043136,2782021,1,2473667,2727488,1,2735168,1,3043264,2782149,1,3273600,3502464,10782896,3504000,10782768,17,3565445,1,2481347,2727872,1,2735552,1,3043392,2782277,1,3273728,3502592,10775216,3504128,10775088,17,3565573,1,3273792,3502656,10767536,3504192,10767408,17,3565637,0,1,1,3648579,1,3656259,3688512,17])))) else (if i < 25 then (if i < 23 then (if i < 22 then (#[0,1,1,0,1,0,2229315,1,1,2515145,2773184,1,2780864,1,3104581,2782410,1,2522825,2773568,1,2781248,1,3104709,2782794,10782912,3335045,3602307,10782896,3609987,10782768,1,3611525,1,2530505,2773952,1,2781632,1,3104837,2783178,10775232,3335173,3602435,10775216,3610115,10775088,1,3611653,10767552,3335237,3602499,10767536,3610179,10767408,1,3611717,3688512,17,1,3696197,1,3703877,0,1]) else (#[0,1,1,0,1,2545868,2545861,1,1,2545866,2545859,1,0,1,1,0,1,10780976,10781040,1,10780656,3759247,3759235,10782192,10779120,3759244,3759232,10782184,1,10782768,10782760,1,1,10773296,10773360,1,10772976,3759311,3759299,10774512,10771440,3759308,3759296,10774504,1,10775088,10775080,1,15,3786947,3786944,21,3805379,21,21,3805391,3805376,21,21,3805388,21,3786959,3786956,15])) else (if i < 24 then (#[0,1,1,0,1,1,2597635,1,1,2604160,2651776,1,0,1,1,3759247,1,1,10780928,1,1,0,3832576,1,10780642,3851008,3897472,10782184,1,1,10782760,3935488,1,10773312,10773248,1,10771426,3981632,4016960,10774512,10772962,4035392,4081856,10774504,1,10775088,10775080,4119808,15,4147456,4193536,10810563,4165888,1,15,4239616,4211968,15,15,4285696,10792131,4258048,4304128,15]) else (#[0,1,1,0,1,2642179,2636419,1,1,2649859,2637955,1,0,1,1,1,1,10780992,10780928,1,10779106,3935488,3935872,1,10780642,3943168,3943552,1,1,1,1,0,1,10773312,10773248,1,10771426,4119872,4120256,10774512,10772962,4127552,4127936,10774504,1,10775088,10775080,4358336,15,4378240,4385920,10810563,4396672,15,15,4431616,4404352,15,15,4432000,10792131,4450048,4450432,1]))) else (if i < 27 then (if i < 26 then (#[0,1,1,0,1,2688323,2728256,1,1,2696003,2729792,1,0,1,1,3786947,1,1,10780928,1,10779106,4147456,4201216,10782192,10780642,4147840,4201600,10782184,1,10782768,10782760,4378240,1,1,10773248,1,10771426,4147520,4201280,10774512,10772962,4147904,4201664,10774504,1,10775088,10775080,4378304,1,0,4478144,1,4534592,1,15,4562240,4542272,1,15,4562624,10792131,4608704,4654784,15]) else (#[0,1,1,0,1,2734403,2735939,1,1,2788163,2789699,1,0,1,1,3805391,1,10780992,10780928,1,10779106,4239616,4247296,1,10780642,4286080,4293760,10782184,1,10782768,10782760,4431616,1,10773312,10773248,1,10771426,4239680,4247360,1,10772962,4286144,4293824,10774504,1,10775088,10775080,4431680,15,4562240,4569920,1,4627136,1,1,0,4680896,15,15,4708544,10792131,4764992,4765376,1])) else (if i < 28 then (#[0,1,1,0,1,1,1,1,1,1,1,1,1,0,0,1,1,3142275,3142272,1,3832704,3833110,3833109,3832707,3833088,3832726,3832725,3833091,3142297,1,1,3142298,1,3142659,3142656,1,3832832,3833238,3833237,3832835,3833216,3832854,3832853,3833219,3142681,1,1,3142682,4479168,10792177,10792178,4479171,10759681,10767408,10767400,10759705,10767361,10759728,10759720,10767385,10792131,4479218,4479217,10792128]) else (#[0,1,1,0,1,1,2828163,1,1,1,2911360,1,1,0,3833110,1,1,1,2911744,1,1,0,3833494,1,3860224,2847382,10779098,3860620,2938766,1,10782760,2939162,1,3219781,3419072,1,3984704,3225833,10759105,3985100,4148096,3991909,10819817,4155779,4175445,1,10775080,4175857,4148480,3999589,10819818,4156163,4183125,1,10767400,4183537,10751452,10759728,10759720,10743805,10792131,3447018,10759129,10792128])))))) else (if i < 43 then (if i < 36 then (if i < 32 then (if i < 30 then (#[0,1,1,0,1,1,1,1,1,1,2881795,1,1,0,3833109,1,1,2889477,1,1,1,3833494,0,1,3906688,10780634,10782206,3899020,3942421,1,1,3950111,1,3234691,3234752,1,4017216,10757569,10756069,4017155,4194176,10825961,27,4201859,10757925,1,10775080,10757973,4202240,27,10825941,4194563,10757987,10767408,1,10757907,27,10759728,10759720,27,10792131,10756051,10757623,10792128]) else (if i < 31 then (#[0,1,1,0,1,1,2920195,1,1,1,2927875,1,1,0,3142297,1,1,3164547,3376512,1,1,2938766,3942421,3937420,1,2937230,3934741,3945100,0,1,1,3396508,1,3278208,3511296,1,4168960,4176981,10759461,4247555,4176640,4169301,10767141,4247939,3279577,1,10775080,4530292,4553024,10751772,10815194,4570947,4271445,10767408,10767400,10759485,4271061,10759728,10759720,10767165,1,3534554,4593265,10792128]) else (#[0,1,1,0,1,1,3003200,1,1,1,3003584,1,1,0,10792177,1,1,1,3004224,1,4043072,3999589,27,4043468,4044608,3993829,27,4045004,10751772,1,10782760,10744077,1,1,3004608,1,4050752,4007269,27,4051148,4052288,3992293,27,4052684,10750236,1,10775080,10742541,1,0,10792141,1,10752062,1,10767400,10744367,10752190,1,10759720,10744495,10792131,4377839,27,10792128]))) else (if i < 34 then (if i < 33 then (#[0,1,1,0,1,1,2966339,1,1,1,2974019,1,1,0,10792178,1,1,2981957,1,1,4089536,10819818,10825941,4075660,4091072,10818282,10827477,4083340,10815194,1,10782760,10816760,1,2989637,1,1,4097216,10827498,10818261,4077196,4098752,10825962,10819797,4084876,10822874,1,10775080,10824440,1,10792141,0,1,10801358,10767408,1,10799852,10809038,10759728,1,10807532,10792131,10829036,10810588,10792128]) else (#[0,1,1,0,1,1,3012419,1,1,1,3052352,1,1,0,10759681,1,1,3256579,3468608,1,1,4183125,10757987,4121740,4221184,10751836,27,4293891,4271445,1,10782760,10759501,1,3264259,3470144,1,1,4190805,10759523,4123276,4222720,10750300,27,4294019,4279125,1,10775080,10757965,1,10752062,10801358,4386947,0,1,1,10759735,10752254,10759728,10759720,27,1,4469727,10759919,10792128])) else (if i < 35 then (#[0,1,1,0,1,1,3104579,1,1,1,3112259,1,1,0,4479218,1,1,3304325,3603072,1,4259584,3447018,10756051,4259980,4267264,3445482,10763731,4267660,3534554,1,10782760,3536120,1,3312005,3603456,1,4261120,3454698,10756043,4261516,4268800,3453162,10763723,4269196,3542234,1,10775080,3543800,4609728,4377839,10829036,4617411,4469727,1,10767400,4469879,4469343,1,10759720,4469495,1,0,4745467,1]) else (#[0,1,1,0,1,1,3058499,1,1,1,3066179,1,1,0,4479217,1,1,3350405,3556992,1,4305664,10759129,10757623,4306060,4313344,10766809,10765303,4313740,4593265,1,1,4594807,1,3358085,3557376,1,4307200,10757593,10759159,4307596,4314880,10765273,10766839,4315276,4600945,1,1,4602487,4655808,27,10810588,4663491,10759919,10767408,1,10759839,10767599,10759728,1,10767519,1,4745467,0,1])))) else (if i < 39 then (if i < 37 then (#[0,1,1,0,1,3381125,3381123,1,1,3388805,3388803,1,1,3396508,3396506,1,1,3396485,3396483,1,1,3388828,3388826,1,1,3381148,3381146,1,0,1,1,0,1,3649731,3649728,1,4630208,10759701,10759693,4630220,4637888,10767381,10767373,4637900,4645617,10775088,10775080,4645629,4645568,10775061,10775053,4645580,4637937,10767408,10767400,4637949,4630257,10759728,10759720,4630269,1,3649787,3649784,1]) else (if i < 38 then (#[0,1,1,0,1,3473221,3473155,1,1,3480901,3480835,1,1,4530292,4528753,1,1,3579267,3580803,1,1,10759869,10759933,4398220,1,10767549,10767613,4405900,0,1,1,4645629,1,3588485,3586949,1,4399744,10759883,10759819,1,4407424,10767563,10767499,1,4653297,1,1,0,4691648,27,27,4699340,10757627,10767408,10767400,10759135,10765307,10759728,10759720,10766815,1,4780029,4787703,1]) else (#[0,1,1,0,1,3517827,3611523,1,1,3525507,3619203,1,1,3534554,4594801,4450444,1,3533187,3626883,1,1,3526874,4587121,4458124,1,3519194,4579441,4459660,0,1,1,3649787,1,3679299,3700800,1,4583744,4460511,10757935,4768460,4591424,4458975,10765615,4776140,3639386,1,10775080,4780029,4599104,4451295,10773295,4783820,3637850,1,10767400,4772349,3636314,1,10759720,4764669,1,0,3726968,1]))) else (if i < 41 then (if i < 40 then (#[0,1,1,0,1,3703877,3703875,1,1,3711557,3711555,1,4726976,4745467,4745463,4726988,1,3719237,3719235,1,4734656,4743931,4743927,4734668,4736192,4742395,4742391,4736204,3726968,1,1,3726974,1,3726917,3726915,1,4742336,4736251,4736247,4742348,4743872,4734715,4734711,4743884,3719288,1,1,3719294,4745408,4727035,4727031,4745420,3711608,1,1,3711614,3703928,1,1,3703934,1,0,0,1]) else (#[0,1,1,1,1,1,1,0,1,1,3891852,3890330,3890307,3891861,1,1,1,1,3890316,3891866,3891843,3890325,1,1,1,0,1,1,1,1,0,1,1,10822851,10742576,10742593,10742640,10742529,10822897,1,10742256,10740707,15,21,15,21,10740678,10742229,10740720,10742243,15,21,15,21,10742214,10740693,10822861,1,10742598,10742583,10742534,10742647,1,10822911])) else (if i < 42 then (#[0,1,1,1,1,1,1,0,1,1,4034051,1,10774504,4020582,10782492,1,1,1,10759536,4034790,10818243,4120725,10780956,1,1,0,10782782,1,10782910,1,21,4137711,1,4035020,4141443,1,10772968,10742529,10822897,1,4144451,1,1,0,15,10775238,10775174,1,10756072,10742243,15,10759110,15,21,21,10740693,10822861,1,10759430,1,21,10742647,15,10818303]) else (#[0,1,1,1,1,1,1,0,1,1,4218755,4220181,4220291,4218645,1,1,1,1,10744112,4320021,10744176,4318485,10780956,1,1,0,10782782,1,10782910,1,10740678,4414111,1,10773288,4326147,10742593,4327683,10742529,1,1,4421763,10740707,1,10775174,1,10775046,0,1,10740712,10742243,15,21,15,21,10743750,10740693,10822861,1,10744134,10742583,10744070,10742647,1,10815231]))))) else (if i < 50 then (if i < 46 then (if i < 44 then (#[0,1,1,1,1,1,1,0,1,1,10809024,4074730,10810560,4089706,10782492,1,1,1,10816704,4076266,10818240,4082026,10780956,1,1,0,10782782,1,10782910,1,10822911,1,1,10822848,10824384,10742593,10825920,10742529,10822897,1,10827456,10740707,15,10818303,15,10816767,10815231,1,10828992,10742243,15,10810623,15,10809087,10807551,1,10822861,1,10799871,1,10792191,1,1,0]) else (if i < 45 then (#[0,1,1,1,1,1,1,0,1,10807488,10809024,10810610,10810560,10809074,10807538,1,1,10815168,10816704,10818290,10818240,10816754,10815218,1,1,10822861,10824397,10825983,10825933,10824447,10822911,1,1,10822848,10824384,10825970,10825920,10824434,10822898,1,1,10815181,10816717,10818303,10818253,10816767,10815231,1,1,10807501,10809037,10810623,10810573,10809087,10807551,1,0,1,1,1,1,1,1,0]) else (#[0,1,1,1,1,1,1,0,1,4678851,10759912,10752217,10752232,10759897,4678897,1,1,4686531,10759528,10751833,10751848,10759513,4686577,1,4694220,1,10750327,10757958,10758007,10750278,1,4694270,1,4694211,10757992,10750297,10750312,10757977,4694257,1,4686540,1,10751863,10759494,10759543,10751814,1,4686590,4678860,1,10752247,10759878,10759927,10752198,1,4678910,1,0,1,1,1,1,0,1]))) else (if i < 48 then (if i < 47 then (#[0,1,1,0,1,0,0,1,1,0,4800707,1,4808387,1,1,4809930,1,10779072,10782144,1,10782528,1,1,10782512,31,1,4846339,29,4854019,25,17,4855557,1,10771392,10774464,1,10774848,1,1,10774832,31,1,4846403,29,4854083,25,17,4855621,51,4901701,4938563,51,4946243,51,17,4947781,4978496,17,51,4986181,51,4993861,5039941,51]) else (#[0,1,1,0,1,0,0,1,1,1,4846336,1,4854016,1,1,4855558,1,1,4846464,1,4854144,1,1,4855686,1,0,5076867,1,5084547,1,17,5086086,1,4901957,4938816,1,4946496,1,1,4948038,31,5132101,5168960,29,5176640,25,17,5178182,31,5132229,5169088,29,5176768,25,17,5178310,5208960,1,17,5216645,17,5224325,5270405,17])) else (if i < 49 then (#[0,1,1,0,1,0,0,1,1,4978496,4986176,1,4993856,1,1,5039942,1,4978624,4986304,1,4993984,1,1,5040070,1,5208960,5216640,29,5224320,25,17,5270406,1,4978752,4986432,1,4994112,1,1,5040198,1,5209088,5216768,29,5224448,25,17,5270534,1,5209152,5216832,29,5224512,25,17,5270598,0,1,1,5307459,1,5315139,5316675,17]) else (#[0,1,1,0,1,0,1,1,1,0,1,1,1,1,0,1,1,5372041,10782144,1,10782528,1,5408517,10782512,10782912,1,5416197,10782896,5417733,10782768,1,5418121,1,5372105,10774464,1,10774848,1,5408581,10774832,10775232,1,5416261,10775216,5417797,10775088,1,5418185,31,5464265,5491907,29,5499587,25,17,5501129,5507267,17,17,5508809,17,5510345,5556425,17])))) else (if i < 54 then (if i < 52 then (if i < 51 then (#[0,1,1,0,1,0,10779072,1,1,0,10780608,1,10780992,1,5372041,10780976,1,0,10782144,1,10782528,1,5379721,10782512,10782912,1,5381257,10782896,5381641,10782768,17,5381777,1,5621985,59,1,55,1,5639045,53,47,1,5646725,45,5648261,41,17,5648657,31,1,5654405,29,5655941,25,17,5656337,5657477,17,17,5657873,17,5658257,5704337,17]) else (#[0,1,1,0,1,0,1,1,1,0,4846723,1,4854403,1,5408517,4855945,1,5379721,1,1,1,1,0,1,10782912,1,5722243,10782896,5729923,10782768,1,5731465,1,5639173,10774464,1,10774848,1,5777221,10774832,10775232,1,5814467,10775216,5822147,10775088,17,5823689,31,5869317,5906179,29,5913859,25,1,5915397,5946112,17,17,5953797,17,5961477,6007557,17])) else (if i < 53 then (#[0,1,1,0,1,0,4901701,1,1,0,4909381,1,4910917,1,5464265,4911305,1,1,10782144,1,10782528,1,5869317,10782512,10782912,1,5876997,10782896,5878533,10782768,17,5878921,1,1,10774464,1,10774848,1,5869381,10774832,10775232,1,5877061,10775216,5878597,10775088,17,5878985,1,0,6044867,1,6052547,1,17,6054089,6060227,1,17,6061769,17,6063305,6109385,17]) else (#[0,1,1,0,1,0,4938563,1,1,0,4938947,1,4980416,1,5491907,4988105,1,5654405,1,1,10782528,1,5906179,10782512,10782912,1,5906563,10782896,5948032,10782768,17,5955721,1,5662085,1,1,10774848,1,5906243,10774832,10775232,1,5906627,10775216,5948096,10775088,17,5955785,1,6044867,0,1,6130496,25,1,6138181,6132032,17,1,6139717,17,6201545,6229187,17]))) else (if i < 56 then (if i < 55 then (#[0,1,1,0,1,0,5039941,1,1,0,5047621,1,5049157,1,5556425,5049545,1,5704337,10782144,1,10782528,1,6007557,10782512,10782912,1,6015237,10782896,6016773,10782768,1,6017161,1,5712017,10774464,1,10774848,1,6007621,10774832,10775232,1,6015301,10775216,6016837,10775088,1,6017225,31,6109385,6229187,29,6236867,25,1,6238409,6244547,17,1,6246089,1,6247625,0,1]) else (#[0,1,1,0,1,0,4809923,1,1,4816067,0,1,0,1,1,6293711,1,10780992,10780928,1,10782464,1,6339712,53,10782912,6331648,1,45,1,25,17,6385792,1,10773312,10773248,1,10774784,1,6339776,53,10775232,6331712,1,45,1,25,17,6385856,39,6406976,6416192,27,6423872,39,39,6453056,6431936,39,39,6462272,27,6469952,6478016,39])) else (if i < 57 then (#[0,1,1,0,1,0,1,1,1,4846723,0,1,6339712,1,1,6339340,1,10780608,1,1,1,1,0,1,10782912,6505600,1,10782896,6543616,25,1,6551299,1,10772928,10771428,1,10774784,1,6597443,10774896,10775232,6643904,1,10775216,6681856,25,17,6689539,27,6735619,6781699,27,6820096,25,1,6827779,6866176,27,17,6873859,27,6919939,6966019,27]) else (#[0,1,1,0,1,0,4855555,1,1,4861699,0,1,1,1,1,6378124,1,10780608,10779108,1,1,1,6543616,10782576,1,6551680,1,10782896,0,1,1,7012480,1,10772928,10771428,1,10774784,1,6681920,10774896,10775232,6689984,1,10775216,7058624,25,17,7104640,27,7142656,7150720,27,7188736,25,27,7234816,7196800,27,17,7242880,1,7280896,7288960,27]))))))) else (if i < 87 then (if i < 72 then (if i < 65 then (if i < 61 then (if i < 59 then (#[0,1,1,0,1,0,4938560,1,1,4909381,0,1,6406976,1,1,6414661,1,1,10779108,1,10782464,1,6735619,10782576,10782912,6782080,1,10782896,7142656,25,17,7150339,1,1,10771428,1,10774784,1,6735683,10774896,10775232,6782144,1,10775216,7142720,25,17,7150403,1,0,7335104,1,7373120,1,27,7380803,7419200,1,17,7426883,27,7472963,7519043,27]) else (if i < 60 then (#[0,1,1,0,1,0,4947779,1,1,4980032,0,1,6423872,1,1,6460741,1,10780608,10779108,1,1,1,6820096,10782576,10782912,6874240,1,10782896,7188736,25,17,7242499,1,10772928,10771428,1,1,1,6820160,10774896,10775232,6874304,1,10775216,7188800,25,17,7242563,1,7373120,7427264,27,0,1,1,7565123,7611584,27,17,7649987,1,7695680,7741760,27]) else (#[0,1,1,0,1,0,5039939,1,1,5001541,0,1,6469952,1,1,6470348,1,10780608,10779108,1,10782464,1,6919939,10782576,10782912,6966400,1,10782896,7280896,1,17,7288579,1,10772928,10771428,1,10774784,1,6920003,10774896,10775232,6966464,1,10775216,7280960,1,17,7288643,27,7472963,7519424,27,7695680,1,27,7703363,7749824,1,17,7742147,1,0,7795904,1]))) else (if i < 63 then (if i < 62 then (#[0,1,1,0,1,0,1,1,1,5408517,1,1,1,1,0,1,1,5408645,1,1,1,1,0,1,10782912,10779134,7870094,10782896,7869710,10782768,1,7869338,1,5777477,6597699,1,6605379,1,7897157,6606917,10775232,10819801,7933699,10775216,7941379,10775088,1,7942917,10767552,10819802,7933827,10767536,7941507,10767408,1,7943045,10743772,17,17,10751485,17,10759165,7989125,17]) else (#[0,1,1,0,1,0,1,1,1,1,1,1,1,1,0,1,1,1,6505984,1,6513664,1,10779134,6515210,1,0,8025859,1,8033539,1,1,8035077,1,5869573,6735875,1,6743555,1,10827481,6745093,10775232,10763713,10765285,10775216,10765669,10775088,1,10765589,10767552,10827493,51,10767536,51,10767408,17,51,10765603,1,17,10765651,17,10765267,10763767,17])) else (if i < 64 then (#[0,1,1,0,1,0,1,1,1,5416197,1,1,1,1,0,1,1,5722627,1,1,6545280,1,7870094,6552965,1,8025859,0,1,8098574,10782768,1,8098202,1,5906435,6781955,1,6821888,1,7933763,6829573,10775232,10766821,8118083,10775216,8158016,10775088,1,8165701,10767552,10818266,8210179,10767536,10744156,10767408,17,10751869,8248576,17,1,8256259,17,10766845,8302339,17]) else (#[0,1,1,0,1,0,1,1,1,5464265,1,1,1,1,0,1,1,1,6644288,1,6651968,1,10819802,6653514,10782912,10827493,10818266,10782896,10816730,10782768,1,10815224,1,1,6644672,1,6652352,1,10827482,6653898,10775232,10819813,10825946,10775216,10824410,10775088,1,10822904,1,0,10792142,1,10799822,1,17,10801388,10807502,1,17,10809068,17,10810604,10829020,17])))) else (if i < 68 then (if i < 66 then (#[0,1,1,0,1,0,1,1,1,5491907,1,1,1,1,0,1,1,5814851,1,1,6683520,1,7933827,6691205,10782912,51,8210179,10782896,10744092,10782768,1,10751757,1,5815235,1,1,6683648,1,7933955,6691333,10775232,51,8210243,10775216,10742556,10775088,1,10750221,1,10792142,0,1,10744382,10767408,1,10752047,10744510,17,1,10752175,17,51,8348483,17]) else (if i < 67 then (#[0,1,1,0,1,0,1,1,1,5507267,1,1,1,1,0,1,1,5946240,6866304,1,6867840,1,10743772,6929285,1,10765603,8248576,10782896,8250112,10782768,1,10767117,1,5946368,6866432,1,6867968,1,10742236,6929413,1,10767139,8248640,10775216,8250176,10775088,1,10765581,1,10807502,10744510,10767536,10744574,10767408,17,51,0,1,1,10767407,1,10767535,8388416,17]) else (#[0,1,1,0,1,0,1,1,1,5556425,1,1,1,1,0,1,1,6007685,6966147,1,6973827,1,7989125,6975365,10782912,10763767,8302339,10782896,8310019,10782768,1,8311557,1,6007813,6966275,1,6973955,1,7989253,6975493,10775232,10763759,8302403,10775216,8310083,10775088,1,8311621,10767552,10829020,8348483,10767536,8356163,10767408,1,8357701,8388416,17,1,8396101,1,8403781,0,1]))) else (if i < 70 then (if i < 69 then (#[0,1,1,0,1,0,5076867,1,1,1,1,1,6559360,1,8025859,6560906,1,1,1,1,6559744,1,8025987,6561290,1,0,0,1,8434585,1,1,8442268,1,6045635,7335872,1,7374912,1,10792154,7382597,10775232,8486659,8532739,10775216,10767397,10775088,17,10767421,10767552,8486787,8532867,10767536,10775077,10767408,17,10775101,8572633,1,1,8580314,17,8625027,8671107,17]) else (#[0,1,1,0,1,0,5132101,1,1,1,6597824,1,6605504,1,10763713,6607050,1,1,6782464,1,6790144,1,10829029,6791690,1,0,8486659,1,8494339,1,17,8495877,1,1,6782848,1,6790528,1,10829030,6792074,1,0,8486723,1,8494403,1,17,8495941,10767552,7925990,10756058,10767536,10748378,10767408,17,10740731,8155214,1,17,8155626,17,8156010,10763737,17])) else (if i < 71 then (#[0,1,1,0,1,0,5168960,1,1,1,1,1,6697600,1,10765285,6699146,1,1,6736384,1,6882304,1,51,6883850,1,0,8532739,1,10767525,1,17,10767573,1,5892357,1,1,7144448,1,10810582,7152133,1,8486723,0,1,10767587,10775088,1,10767507,10767552,10757594,10759166,10767536,51,10767408,17,51,8709376,1,1,8717059,17,10765259,10766831,17]) else (#[0,1,1,0,1,0,5208960,1,1,1,6828160,1,6835840,1,10765603,6975626,1,1,6828544,1,6836224,1,10773283,6976010,1,0,8572633,1,8574169,1,17,8634245,1,6075587,7419456,1,7420992,1,10822862,7482437,1,8155214,8709376,10775216,8710912,10775088,17,10765627,1,8153678,8709504,10767536,8711040,10767408,17,10773307,0,1,1,8763267,1,8770947,8803200,17]))))) else (if i < 79 then (if i < 75 then (if i < 73 then (#[0,1,1,0,1,0,5270405,1,1,1,6920320,1,6928000,1,10763767,6929546,1,1,6920704,1,6928384,1,10771447,6929930,1,0,8671107,1,8678787,1,1,8680325,1,6124745,7519299,1,7526979,1,10819804,7528517,10775232,10763737,10766831,10775216,10767215,10775088,1,10767135,10767552,10771417,10774511,10767536,10774895,10767408,1,10774815,8803200,1,1,8810885,1,8818565,0,1]) else (if i < 74 then (#[0,1,1,0,1,0,5086083,1,1,5737603,1,1,1,1,8098574,7021706,1,5745283,1,1,1,1,8090894,7022090,1,8434585,0,1,0,1,1,8864666,1,6130752,7428032,1,7435712,1,10744348,7574597,10775232,10767589,8893696,10775216,8895232,10775088,17,10767613,10767552,10775269,8893824,10767536,8895360,10767408,17,10775293,8773849,17,1,8939904,1,8941440,8987520,17]) else (#[0,1,1,0,1,0,5132099,1,1,5784901,1,1,7066304,1,8118083,7067850,1,5906947,1,1,7190400,1,8210307,7198085,1,8532739,0,1,8893696,10782768,1,8901379,1,5907331,1,1,7190528,1,8210435,7198213,1,8532803,0,1,8893760,10775088,1,8901443,10767552,10756094,8017934,10767536,10740698,10767408,17,10748411,8339854,17,1,8339482,17,10763773,9077594,17]))) else (if i < 77 then (if i < 76 then (#[0,1,1,0,1,0,5178176,1,1,5829827,1,1,1,1,8158016,7113866,1,5949184,1,1,7158784,1,10744540,7244165,1,10767397,0,1,8895232,10782768,1,10767501,1,5951104,7151488,1,1,1,10744474,7251973,1,10767523,8893760,10775216,0,1,1,10767371,10767552,51,10742234,10767536,10743806,10767408,17,51,9079616,17,1,10765579,1,10767151,9125696,17]) else (#[0,1,1,0,1,0,5216640,1,1,5921539,1,1,7204480,1,8248576,7290117,1,5929219,1,1,7204864,1,8248704,7290245,1,8572633,0,1,8773849,10782768,1,8947587,1,6135104,7381952,1,7620032,1,10742590,7705157,1,8709440,8339854,10775216,9079616,10775088,17,10765691,1,8709568,8338318,10767536,9079744,10767408,17,10773371,0,1,1,9026138,1,9170304,9256922,17])) else (if i < 78 then (#[0,1,1,0,1,0,5270403,1,1,5969157,1,1,7250560,1,10766845,7252106,1,5976837,1,1,7250944,1,10774525,7252490,1,8625027,0,1,8941440,1,1,8949125,1,6216905,7520192,1,7652291,1,51,7659978,10775232,10766795,10763773,10775216,10767151,1,17,10767199,10767552,10774475,10771453,10767536,10774831,1,17,10774879,9170304,1,1,9177987,1,0,9270147,1]) else (#[0,1,1,0,1,0,5224323,1,1,6015237,1,1,7296640,1,8302339,7298186,1,6022917,1,1,7297024,1,8302467,7298570,1,8671107,0,1,8987520,10782768,1,8995205,1,6229955,7474112,1,7743552,1,8348739,7751237,10775232,10765295,9077594,10775216,9125696,10775088,1,9133381,10767552,10772975,9076058,10767536,9125824,10767408,1,9133509,9256922,17,1,9255416,1,9270147,0,1])))) else (if i < 83 then (if i < 81 then (if i < 80 then (#[0,1,1,0,1,0,5307459,1,1,6153541,7565504,1,7757504,1,10767407,7759050,1,6161221,7565888,1,7757888,1,10775087,7759434,1,8763267,9026138,1,9171840,10782768,17,9179525,1,6168901,7566272,1,7758272,1,10782767,7759818,1,8763395,9018458,1,9171968,10775088,17,9179653,1,8763459,9010778,1,9172032,10767408,17,9179717,0,1,1,0,1,9325693,9362552,1]) else (#[0,1,1,0,1,0,5316675,1,1,6244547,7703744,1,7711424,1,8388416,7805130,1,6252227,7704128,1,7711808,1,8388544,7805514,1,8803200,9256922,10782896,9258458,10782768,1,9279365,1,6259907,7704512,1,7712192,1,8388672,7805898,1,8803328,9249242,10775216,9250778,10775088,1,9279493,1,8803392,9241562,10767536,9243098,10767408,1,9279557,0,1,1,9362552,1,9370232,0,1])) else (if i < 82 then (#[0,1,1,0,1,1,6337802,1,1,6324362,6370435,1,0,1,1,0,1,1,10781040,1,1,0,9408655,1,10779120,9427087,9473167,10782184,1,1,10782760,1,1,10773296,10773360,1,10772976,9519311,9546956,10774512,10771440,9565388,9611456,10774504,1,10775088,10775080,1,15,9638659,9684739,21,9657091,1,21,9657487,9703171,21,21,9703567,21,9639055,9685135,15]) else (#[0,1,1,0,1,6422341,6468419,1,1,6430021,6476099,1,0,1,1,0,1,1,10781040,1,10780656,9638659,9684736,10782192,10779120,9639043,9685120,10782184,1,10782768,10782760,1,1,1,10773360,1,10772976,9638723,9684800,10774512,10771440,9639107,9685184,10774504,1,10775088,10775080,1,1,0,9731267,1,9787712,1,21,9788108,9795392,1,21,9795788,21,9823439,9869516,15]))) else (if i < 85 then (if i < 84 then (#[0,1,1,0,1,1,1,1,1,6567040,6568576,1,0,1,1,9408655,1,1,1,1,1,0,0,1,10780642,9925909,9926293,10782184,1,1,1,8026394,1,10773312,10773248,1,10771426,9954581,9962261,10774512,10772962,10792169,10792170,10774504,1,10775088,10775080,10759741,15,9999957,10007637,10810563,8488089,1,1,8534170,10775041,15,15,10775065,10792131,10045696,10053376,15]) else (#[0,1,1,0,1,1,6514816,1,1,6520960,1,1,0,1,1,9473167,1,1,1,1,1,0,9926293,1,1,9933589,0,1,1,1,1,10118272,1,10773312,10773248,1,10771426,10829033,51,10774512,10772962,51,10829013,10774504,1,10775088,10775080,51,15,10772929,10771429,10810563,10773285,1,15,10773333,10773347,15,1,10773267,10792131,10771411,10772983,15])) else (if i < 86 then (#[0,1,1,0,1,1,6560515,1,1,6547075,7029376,1,0,1,1,1,1,1,10780928,1,1,0,8026394,1,10780642,8044826,10118272,1,1,1,1,0,1,10773312,10773248,1,10771426,10156288,10759893,10774512,10772962,10744461,10809080,10774504,1,10775088,10775080,10202368,15,10230016,10774869,10810563,10248448,1,15,8721656,10774861,15,15,10276096,10792131,8735416,10294528,1]) else (#[0,1,1,0,1,1,6606659,1,1,6613184,7075520,1,0,1,1,9519311,1,1,10780928,1,1,0,9954581,1,10780642,9973013,10829033,10782184,1,1,10782760,10156288,1,1,10773248,1,1,0,9954965,1,10772962,9973397,10829034,10774504,1,1,10775080,10156352,15,7971342,10763738,10810563,7970766,1,15,8247578,10748380,15,15,10740733,10792131,8248282,10756057,15])))))) else (if i < 101 then (if i < 94 then (if i < 90 then (if i < 88 then (#[0,1,1,0,1,1,1,1,1,6705280,6706880,1,0,1,1,9546956,1,1,10780928,1,1,0,9962261,1,10780642,10810601,51,10782184,1,1,10782760,10759893,1,10773312,1,1,1,9954965,0,1,10772962,51,10810581,10774504,1,10775088,1,10759827,15,10765274,10766846,10810563,10171285,1,1,10225055,51,15,15,51,10792131,10757579,10759151,15]) else (if i < 89 then (#[0,1,1,0,1,1,6653120,1,1,6659200,1,1,0,1,1,9611456,1,1,10780928,1,1,0,10792170,1,10780642,10810602,10829013,10782184,1,1,10782760,10809080,1,10773312,1,1,10771426,10829034,10810581,10774512,1,10792149,0,1,1,10775088,1,10799860,15,10825958,10819798,10810563,10822870,1,15,10824436,10816718,15,1,10815212,10792131,10827500,10818268,15]) else (#[0,1,1,0,1,1,6698755,1,1,6685315,7121536,1,0,1,1,1,1,1,10780928,1,1,0,10759741,1,10780642,10744573,51,10782184,1,1,10782760,10202368,1,10773312,10773248,1,10771426,10156352,10759827,1,10772962,10744331,10799860,1,1,1,1,0,15,10742651,51,10810563,10757947,1,15,10363639,51,15,15,10744159,10792131,10366519,10759455,1]))) else (if i < 92 then (if i < 91 then (#[0,1,1,0,1,1,6829312,1,1,6797440,7199488,1,0,1,1,9638659,1,1,10780928,1,1,0,9999957,1,10780642,8506521,10772929,10782184,1,1,10782760,10230016,1,1,10773248,1,10771426,7971342,10765274,10774512,10772962,10174613,10825958,10774504,1,10775088,10775080,10742651,1,0,10046933,1,8198158,1,15,8290714,10271701,1,15,10410353,10792131,8936218,10772953,15]) else (#[0,1,1,0,1,1,6744835,1,1,6889600,7153408,1,0,1,1,9684739,1,1,1,1,1,0,10007637,1,10780642,10774465,10771429,10782184,1,1,10782760,10774869,1,10773312,1,1,10771426,10763738,10766846,10774512,10772962,51,10819798,10774504,1,10775088,10775080,51,1,10046933,0,1,10268885,1,1,10316511,10774883,15,1,10774803,10792131,10771403,10774519,15])) else (if i < 93 then (#[0,1,1,0,1,1,6836995,1,1,6981760,7291648,1,0,1,1,9657487,1,1,10780928,1,1,0,8534170,1,10780642,10064128,10773333,10782184,1,1,10782760,8721656,1,10773312,10773248,1,10771426,8247578,10225055,1,10772962,10742539,10824436,10774504,1,10775088,10775080,10363639,15,8290714,10316511,1,8932378,1,1,0,10773325,15,15,10454903,10792131,9119096,10460416,1]) else (#[0,1,1,0,1,1,6929155,1,1,6869635,7245568,1,0,1,1,9703567,1,1,10780928,1,1,0,10775065,1,10780642,10071808,10773267,1,1,1,10782760,10276096,1,10773312,10773248,1,10771426,10740733,51,10774512,10772962,10744111,10815212,1,1,10775088,10775080,10744159,15,10410353,10774803,1,10773309,1,15,10454903,10775095,1,1,0,10792131,10478848,10775199,1])))) else (if i < 97 then (if i < 95 then (#[0,1,1,0,1,7065923,7060163,1,1,7073603,7061699,1,0,1,1,1,1,10780992,10780928,1,10779106,10202368,10202752,1,10780642,10210048,10210432,1,1,1,1,0,1,10773312,10773248,1,10771426,10202432,10202816,1,10772962,10210112,10210496,1,1,1,1,0,15,10740703,10748383,10810563,10756063,15,15,8386814,10763743,15,15,8386430,10792131,8385790,8385406,1]) else (if i < 96 then (#[0,1,1,0,1,7158019,7251715,1,1,7165699,7259395,1,0,1,1,1,1,1,10780928,1,10779106,10230016,10774805,1,10780642,10230400,10775189,1,1,1,1,0,1,1,10773248,1,10771426,10744187,51,10774512,10772962,10743803,51,10774504,1,10775088,10775080,10740703,1,0,10775099,1,10775227,1,15,10478711,10774843,1,15,10486391,10792131,10547453,10773279,1]) else (#[0,1,1,0,1,7204099,7205635,1,1,7303939,7305475,1,0,1,1,1,1,10780992,10780928,1,10779106,8721656,8713976,1,10780642,10276480,10284160,1,1,1,1,0,1,10773312,10773248,1,10771426,10355959,10354423,1,10772962,10742239,10749919,10774504,1,10775088,10775080,8386814,15,10478711,10477175,1,10550013,1,1,0,10771423,15,15,8430974,10792131,9167870,9167486,1]))) else (if i < 99 then (if i < 98 then (#[0,1,1,0,1,7374656,7382336,1,1,7376192,7383872,1,0,1,1,9731267,1,1,1,1,10779106,10046933,10054613,10782192,10780642,10047061,10054741,10782184,1,10782768,10782760,10775099,1,1,1,1,10771426,10046549,10054229,10774512,10772962,10046677,10054357,10774504,1,10775088,10775080,10782779,1,0,0,1,8625241,1,1,8671322,8625625,1,1,8671706,10792131,10553073,10560753,15]) else (#[0,1,1,0,1,7342784,7436480,1,1,7422272,7628480,1,0,1,1,9787712,1,1,10780928,1,1,8198158,10270421,10782192,10780642,10273237,10775203,10782184,1,10782768,10782760,10775227,1,1,10773248,1,1,8190478,10262741,10774512,10772962,10265557,10782883,10774504,1,10775088,10775080,10782907,1,0,8625241,1,0,1,1,8955482,8643673,1,15,10600305,1,8942042,10617152,15])) else (if i < 100 then (#[0,1,1,0,1,7388483,7574339,1,1,7488323,7706432,1,0,1,1,9788108,1,1,10780928,1,10779106,8290714,10314975,1,10780642,10411889,10775251,10782184,1,10782768,10782760,10478711,1,1,10773248,1,10771426,8283034,10307295,1,10772962,10404209,10782931,10774504,1,10775088,10775080,10478327,1,0,8671322,1,8955482,1,1,0,10601841,1,15,8813048,10792131,9187832,10661751,1]) else (#[0,1,1,0,1,7434563,7750976,1,1,7442243,7752512,1,0,1,1,9823439,1,1,10780928,1,10779106,8936218,10774483,10782192,10780642,8937754,10774475,10782184,1,1,10782760,10547453,1,1,10773248,1,10771426,8928538,10782163,10774512,10772962,8930074,10782155,10774504,1,1,10775080,10539773,1,0,10553073,1,8942042,1,15,9187832,8943578,1,15,9195512,1,0,10691325,1]))))) else (if i < 108 then (if i < 104 then (if i < 102 then (#[0,1,1,0,1,7526723,7659203,1,1,7534403,7660739,1,0,1,1,9869516,1,1,10780928,1,10779106,10772953,10771439,10782192,10780642,10771417,10772975,10782184,1,10782768,1,10773279,1,1,10773248,1,10771426,10780633,10779119,10774512,10772962,10779097,10780655,10774504,1,10775088,1,10780959,1,0,10560753,1,10617152,1,1,10661751,10624832,1,1,10669431,1,10691325,0,1]) else (if i < 103 then (#[0,1,1,0,1,7711043,7712579,1,1,7718723,7720259,1,0,1,1,9749711,1,10780992,10780928,1,10779106,10454903,10453367,1,10780642,10455287,10453751,1,1,10782768,10782760,8430974,1,10773312,10773248,1,10771426,10447223,10445687,1,10772962,10447607,10446071,1,1,10775088,10775080,8423294,15,8813048,8805368,1,10709757,1,1,0,10717437,1,1,0,10792131,9289214,9288830,1]) else (#[0,1,1,0,1,7618883,7758659,1,1,7745219,7812800,1,0,1,1,9795791,1,10780992,10780928,1,10779106,9119096,10468096,1,10780642,10486528,10774879,10782184,1,1,10782760,9167870,1,10773312,10773248,1,10771426,9111416,10468160,1,10772962,10486592,10782559,10774504,1,1,10775080,9160190,15,9187832,10660215,1,9173624,1,1,0,10670912,1,15,9289214,1,0,9270782,1]))) else (if i < 106 then (if i < 105 then (#[0,1,1,0,1,0,0,1,1,0,0,1,11873472,1,1,11873520,1,10780608,10782144,1,103,1,1,101,31,1,1,29,11917824,25,17,11917848,1,10772928,10774464,1,103,1,1,101,31,1,1,29,11919360,25,17,11919384,75,11735064,11735040,75,10897920,51,75,10897944,10905600,75,51,10905624,75,11136232,11136216,75]) else (#[0,1,1,0,1,0,0,1,1,0,1,1,11917952,1,1,11918064,1,10779072,1,1,10782528,1,1,10782512,1,1,0,1,12056000,25,1,12056168,1,10771392,10774464,1,10774848,1,1,10774832,31,1,11965464,29,12103616,25,17,12103784,51,11779608,12010008,51,12148096,51,17,12148248,10950016,17,1,10950168,51,11180776,11503320,51])) else (if i < 107 then (#[0,1,1,0,1,0,0,1,1,0,11735064,1,11735192,1,1,11735272,1,1,10782144,1,10782528,1,1,10782512,31,1,11779608,29,11779736,25,17,11779816,1,1,10774464,1,10774848,1,1,10774832,31,1,11781144,29,11781272,25,17,11781352,1,0,11827224,1,11827352,1,17,11827432,10859456,1,51,10859624,51,10859752,11689176,51]) else (#[0,1,1,0,1,0,0,1,1,0,11735040,1,10890240,1,1,10882577,1,10779072,1,1,10782528,1,1,10782512,31,1,12010008,29,12148160,25,17,12148328,1,10771392,1,1,10774848,1,1,10774832,31,1,12011544,29,12149696,25,17,12149864,1,11827224,0,1,12195776,51,1,12195944,10997632,17,1,10997784,51,11228392,11612376,51])))) else (if i < 112 then (if i < 110 then (if i < 109 then (#[0,1,1,0,1,0,0,1,1,0,10905600,1,10905728,1,1,11135936,1,10779072,10782144,1,10782528,1,1,10782512,1,1,10950016,29,10950080,25,17,11180480,1,10771392,10774464,1,10774848,1,1,10774832,1,1,10951552,29,10951616,25,17,11182016,1,10859456,10997632,51,10997696,51,17,11228096,0,1,1,11043864,1,11043992,11089856,51]) else (#[0,1,1,0,1,0,0,1,1,0,11136216,1,11136088,1,1,11135984,1,10779072,10782144,1,10782528,1,1,10782512,31,1,11503320,29,11503192,25,1,11503088,1,10771392,10774464,1,10774848,1,1,10774832,31,1,11504856,29,11504728,25,1,11504624,51,11689176,11612376,51,11612248,51,1,11612144,11089856,17,1,11090024,1,11090152,0,1])) else (if i < 111 then (#[0,1,1,0,1,0,0,1,1,1,1,1,12056256,1,1,12056304,1,1,1,1,12063936,1,1,12063984,1,0,0,1,12340416,1,1,12340464,1,11842584,11842560,1,12211392,1,1,12211440,31,12286488,12286464,29,10767397,25,17,10767421,31,12294168,12294144,29,10775077,25,17,10775101,11326464,1,1,11326488,17,11557096,11557080,17]) else (#[0,1,1,0,1,0,0,1,1,1,11965440,1,11965568,1,1,11965680,1,1,12017664,1,12017792,1,1,12017904,1,0,12286488,1,12286616,1,17,12286696,1,1,12025344,1,12025472,1,1,12025584,1,0,12288024,1,12288152,1,17,12288232,31,12257512,10756058,29,10748378,25,17,10740731,11274176,1,17,11274344,17,11274472,10763737,17]))) else (if i < 114 then (if i < 113 then (#[0,1,1,0,1,0,0,1,1,1,1,1,12103872,1,1,12102384,1,1,11787264,1,12156032,1,1,12156144,1,0,12286464,1,10767525,1,17,10767573,1,11794968,1,1,12163776,1,1,12163760,1,12288024,0,1,10767587,25,1,10767507,31,10757594,10759166,29,99,25,17,99,11366400,1,1,11364888,17,10765259,10766831,17]) else (#[0,1,1,0,1,0,0,1,1,1,10950144,1,10950272,1,1,11503040,1,1,10957824,1,10957952,1,1,11510720,1,0,11326464,1,11326592,1,17,11556800,1,10874816,11013120,1,11013248,1,1,11602880,1,11274176,11366400,29,11366528,25,17,10765627,1,11281856,11374080,29,11374208,25,17,10773307,0,1,1,11418648,1,11418776,11464640,17])) else (if i < 115 then (#[0,1,1,0,1,0,0,1,1,1,11180760,1,11180632,1,1,11180528,1,1,11188440,1,11188312,1,1,11188208,1,0,11557080,1,11556952,1,1,11556848,1,11704536,11243736,1,11243608,1,1,11243504,31,10763737,10766831,29,10767215,25,1,10767135,31,10771417,10774511,29,10774895,25,1,10774815,11464640,1,1,11464808,1,11464936,0,1]) else (#[0,1,1,0,1,0,0,1,1,11043864,11043840,1,11090112,1,1,11090160,1,11051544,11051520,1,11097792,1,1,11097840,1,11418648,11418624,1,11464896,25,17,11464944,1,11059224,11059200,1,11105472,1,1,11105520,1,11426328,11426304,1,11472576,25,17,11472624,1,11427864,11427840,1,11474112,25,17,11474160,0,1,1,0,1,11658472,11658456,1])))))))) else (if i < 174 then (if i < 145 then (if i < 130 then (if i < 123 then (if i < 119 then (if i < 117 then (#[0,1,1,0,1,0,1,1,1,0,1,1,1,1,0,1,1,0,10782144,1,10782528,1,13800384,10782512,10782912,1,13808064,10782896,13808448,10782768,1,13808432,1,13436352,91,1,87,1,13016896,85,79,1,13024576,77,13024960,73,1,13024872,31,1,13148352,29,13156032,25,17,13156016,13163712,17,17,13163696,17,13163568,13992640,17]) else (if i < 118 then (#[0,1,1,0,1,0,1,1,1,0,1,1,1,1,0,1,1,13800384,1,1,1,1,0,1,10782912,1,13723584,10782896,13723968,10782768,1,13723952,1,13015360,10774464,1,10774848,1,13593280,10774832,10775232,1,13869504,10775216,13869888,10775088,1,13869872,31,10819802,12940096,29,12940480,25,1,12940392,10743772,17,17,10751485,17,10759165,13954240,17]) else (#[0,1,1,0,1,0,1,1,1,0,1,1,1,1,0,1,1,1,10782144,1,10782528,1,10819802,10782512,10782912,1,10818266,10782896,10816730,10782768,1,10815224,1,1,10774464,1,10774848,1,10827482,10774832,10775232,1,10825946,10775216,10824410,10775088,1,10822904,1,0,10792142,1,10799822,1,17,10801388,10807502,1,17,10809068,17,10810604,10829020,17]))) else (if i < 121 then (if i < 120 then (#[0,1,1,0,1,0,1,1,1,0,1,1,1,1,0,1,1,13148352,1,1,10782528,1,12940096,10782512,10782912,1,12940224,10782896,10744092,10782768,1,10751757,1,13146816,1,1,10774848,1,12947776,10774832,10775232,1,12947904,10775216,10742556,10775088,1,10750221,1,10792142,0,1,10744382,25,1,10752047,10744510,17,1,10752175,17,99,13270464,17]) else (#[0,1,1,0,1,0,1,1,1,0,1,1,1,1,0,1,1,13992640,10782144,1,10782528,1,13954240,10782512,10782912,1,13954624,10782896,13954752,10782768,1,13954736,1,13991104,10774464,1,10774848,1,13961920,10774832,10775232,1,13962304,10775216,13962432,10775088,1,13962416,31,10829020,13270464,29,13270848,25,1,13270832,13271232,17,1,13271216,1,13271088,0,1])) else (if i < 122 then (#[0,1,1,0,1,0,115,1,1,0,107,1,103,1,13436352,101,1,0,91,1,87,1,13444032,85,79,1,13445568,77,13445952,73,17,13445936,1,0,59,1,55,1,13451712,53,47,1,13453248,45,13453632,41,17,13453616,31,1,13454784,29,13455168,25,17,13455152,13455552,17,17,13455536,17,13455408,14054592,17]) else (#[0,1,1,0,1,0,1,1,1,0,10780608,1,10780992,1,13016896,10780976,1,0,10782144,1,10782528,1,13017024,10782512,10782912,1,13147584,10782896,13155264,10782768,17,13154916,1,13451712,1,1,1,1,0,1,47,1,12548800,45,12556480,41,1,12556392,31,1,12549184,29,12556864,25,1,12556776,13225152,17,17,13225136,17,13225008,13293504,17])))) else (if i < 126 then (if i < 124 then (#[0,1,1,0,1,0,10779072,1,1,0,10780608,1,10780992,1,13992640,10780976,1,0,10782144,1,10782528,1,14000320,10782512,10782912,1,14000704,10782896,14000832,10782768,1,14000816,1,14054592,59,1,55,1,13293504,53,47,1,13301184,45,13301568,41,1,13301552,31,1,13308864,29,13309248,25,1,13309232,13309632,17,1,13309616,1,13309488,0,1]) else (if i < 125 then (#[0,1,1,0,1,0,1,1,1,0,1,1,12040640,1,13723584,12032969,1,13815744,1,1,1,1,0,1,1,1,0,1,13678272,10782768,1,13678256,1,12547264,10774464,1,10774848,1,13539136,10774832,10775232,1,13539264,10775216,10744540,10775088,17,10752253,31,10774501,12801984,29,12894400,25,1,12894312,12894784,17,1,12894696,17,10774525,13769664,17]) else (#[0,1,1,0,1,0,1,1,1,0,11957784,1,11950104,1,13593280,11942409,1,13017024,1,1,1,1,0,1,10782912,1,13539136,10782896,13539520,10782768,1,13539432,1,13015488,1,1,1,1,0,1,10775232,1,13546816,10775216,13547200,10775088,1,13547112,31,10763774,12763456,29,12763840,25,1,12763752,10740700,17,17,10748413,17,10756093,13639360,17]))) else (if i < 128 then (if i < 127 then (#[0,1,1,0,1,0,1,1,1,0,1,1,12088256,1,13869504,12080585,1,13147968,1,1,1,1,0,1,10782912,1,13539264,10782896,10744476,10782768,1,10752141,1,13146048,1,1,10774848,1,13546816,10774832,1,1,0,1,10744346,10775088,1,10752011,31,99,12855744,29,10742554,25,1,10750219,10744126,17,1,10751791,17,99,13915584,17]) else (#[0,1,1,0,1,0,1,1,1,0,11771928,1,11764248,1,10819802,11756553,1,1,1,1,1,1,0,1,10782912,1,10774501,10782896,10774885,10782768,1,10774805,1,1,10774464,1,10774848,1,10763774,10774832,10775232,1,99,10775216,99,10775088,17,99,1,0,13078336,1,13078720,1,1,13078632,10774819,1,17,10774867,17,10774483,10771439,17])) else (if i < 129 then (#[0,1,1,0,1,0,1,1,1,0,12002328,1,10934656,1,12940096,10926985,1,13032256,1,1,1,1,0,1,10782912,1,12801984,10782896,12894016,10782768,1,12893668,1,12547648,1,1,10774848,1,12763456,10774832,10775232,1,12855744,10775216,10742618,10775088,17,10750331,1,13078336,0,1,12387520,25,1,12387432,12479424,17,1,12479076,17,10772989,12986176,17]) else (#[0,1,1,0,1,0,1,1,1,0,12140416,1,12132736,1,10743772,11157705,1,13171392,1,1,1,1,0,1,1,1,12894784,10782896,12894912,10782768,1,10774797,1,13217472,10774464,1,10774848,1,10740700,10774832,1,1,10744126,10775216,10744190,10775088,17,99,1,10774819,12479424,29,12479808,25,1,10773261,0,1,1,10775087,1,10775215,13125312,17]))))) else (if i < 137 then (if i < 133 then (if i < 131 then (#[0,1,1,0,1,0,1,1,1,0,11495640,1,11487960,1,13954240,11480313,1,14000320,1,1,1,1,0,1,10782912,1,13769664,10782896,13770048,10782768,1,13770032,1,13291968,10774464,1,10774848,1,13639360,10774832,10775232,1,13915584,10775216,13915968,10775088,1,13915952,31,10771439,12986176,29,12986560,25,1,12986472,13125312,17,1,13125296,1,13125168,0,1]) else (if i < 132 then (#[0,1,1,0,1,0,11827224,1,1,0,11819544,1,10844096,1,10792142,10836425,1,1,1,1,10782528,1,13078336,10782512,10782912,1,13078464,10782896,10775075,10782768,17,10775099,1,1,1,1,10774848,1,13086016,10774832,10775232,1,13086144,10775216,10782755,10775088,17,10782779,1,0,0,1,12625600,1,1,12625512,12625984,1,1,12625896,17,13500864,13362624,17]) else (#[0,1,1,0,1,0,11689176,1,1,0,11681496,1,11673816,1,10829020,11666169,1,1,10782144,1,10782528,1,10771439,10782512,10782912,1,10772975,10782896,10773359,10782768,1,10773279,1,1,10774464,1,10774848,1,10779119,10774832,10775232,1,10780655,10775216,10781039,10775088,1,10780959,1,0,13362624,1,13363008,1,1,13362992,13363392,1,1,13363376,1,13363248,0,1]))) else (if i < 135 then (if i < 134 then (#[0,1,1,0,1,0,12195776,1,1,0,10989952,1,10982272,1,10744382,11020809,1,12571840,1,1,1,1,12387520,10782512,10782912,1,12479296,10782896,12479680,10782768,17,10775291,1,12579520,1,1,1,1,12395200,10774832,10775232,1,12486976,10775216,12487360,10775088,17,10782971,1,12625600,0,1,0,1,1,12671680,12441792,17,1,12717376,1,12717760,12533440,17]) else (#[0,1,1,0,1,0,11228392,1,1,0,11220712,1,11212736,1,99,11205065,1,13223088,1,1,10782528,1,10772989,10782512,10782912,1,10771453,10782896,10773295,1,17,10773343,1,13215408,1,1,10774848,1,10780669,10774832,10775232,1,10779133,10775216,10780975,1,17,10781023,1,13500864,0,1,12717760,1,1,12717488,12718144,1,1,12717360,1,0,13408704,1])) else (if i < 136 then (#[0,1,1,0,1,0,11612376,1,1,0,11611992,1,11074496,1,13270464,11066825,1,13308864,1,1,10782528,1,12986176,10782512,10782912,1,12986304,10782896,13124544,10782768,1,13124196,1,13316544,1,1,10774848,1,12993856,10774832,10775232,1,12993984,10775216,13132224,10775088,1,13131876,1,13362624,0,1,12533440,25,1,12533352,12533824,17,1,12533736,1,13408704,0,1]) else (#[0,1,1,0,1,0,11873496,1,1,11873505,0,1,0,1,1,0,1,115,107,1,87,1,17641152,53,79,17641212,1,45,1,25,17,1,1,115,107,1,87,1,17648832,53,79,17648892,1,45,1,25,17,1,39,14699156,14699532,69,14699660,69,69,14699772,14699712,69,69,14699696,69,14699568,14699176,39])))) else (if i < 141 then (if i < 139 then (if i < 138 then (#[0,1,1,0,1,0,1,1,1,11910272,0,1,0,1,1,17641152,1,10780992,1,1,1,1,0,1,10782912,17548992,1,45,1,25,1,16949936,1,10773312,10773248,1,10774784,1,17510592,53,10775232,17595072,1,45,1,25,17,17095856,39,14414208,14552960,27,14553344,39,1,16258416,14415552,39,39,15659696,27,15659568,16258096,39]) else (#[0,1,1,0,1,0,11918040,1,1,11910296,0,1,0,1,1,1,1,10780992,10780928,1,10782464,1,16949936,1,10782912,16949616,1,1,1,1,1,0,1,10773312,10773248,1,10774784,1,17088176,53,10775232,17087856,1,45,1,25,17,16588656,39,14736768,14737280,27,14737664,39,39,15198576,14738112,39,39,15198896,27,15198768,15198256,1])) else (if i < 140 then (#[0,1,1,0,1,0,10882560,1,1,11727512,0,1,0,1,1,14699156,1,1,10780928,1,10782464,1,14414208,53,10782912,14552448,1,45,1,25,17,14736768,1,1,10773248,1,10774784,1,14421888,53,10775232,14560128,1,45,1,25,17,14744448,1,0,14099648,1,14100032,1,39,14467968,14515392,1,39,14606080,27,14606208,14652288,39]) else (#[0,1,1,0,1,0,10882584,1,1,11128424,0,1,0,1,1,14699772,1,10780992,10780928,1,10782464,1,16258416,1,10782912,15659376,1,45,1,25,17,15198576,1,10773312,10773248,1,10774784,1,16266096,1,10775232,15667056,1,45,1,25,17,15206256,39,14467968,14606528,1,14606912,1,1,0,14653632,39,39,14376816,27,14376432,16404336,1]))) else (if i < 143 then (if i < 142 then (#[0,1,1,0,1,0,1,1,1,1,0,1,17548992,1,1,17548656,1,1,1,1,1,1,0,1,1,0,1,1,16857792,1,1,16857456,1,10772928,10771428,1,10774784,1,10829017,10774896,10775232,10829029,1,10775216,99,25,17,99,27,10771393,10772965,27,10773349,25,1,10773269,10773283,1,17,10773331,27,10772947,10771447,27]) else (#[0,1,1,0,1,0,1,1,1,12048320,0,1,1,1,1,16949952,1,10780608,1,1,1,1,0,1,1,16857792,1,10782896,0,1,1,16996032,1,10772928,10771428,1,10774784,1,16765632,10774896,10775232,10809050,1,10775216,16489152,25,17,10759933,27,10774885,16673472,27,15014144,25,1,16304496,14876352,27,17,10774909,1,16903872,16811712,27])) else (if i < 144 then (#[0,1,1,0,1,0,1,1,1,11957784,0,1,17510592,1,1,17510576,1,10780608,1,1,1,1,0,1,10782912,10829017,1,10782896,16765632,25,1,16765616,1,10772928,1,1,1,1,0,1,10775232,10829018,1,10775216,16773312,25,1,16773296,27,10763774,17280192,27,16127744,25,1,16127856,10740700,27,17,10748413,27,10756093,17694912,27]) else (#[0,1,1,0,1,0,1,1,1,1,0,1,17595072,1,1,17602416,1,10780608,1,1,1,1,0,1,10782912,10829029,1,10782896,10809050,25,1,10807544,1,1,10771428,1,10774784,1,10829018,10774896,1,0,1,1,10799830,1,17,10801396,27,10819814,10825942,27,10824406,25,1,10822900,10815182,1,17,10816748,27,10818284,10827484,27])))))) else (if i < 159 then (if i < 152 then (if i < 148 then (if i < 146 then (#[0,1,1,0,1,0,1,1,1,12095936,0,1,1,1,1,17095872,1,10780608,1,1,1,1,0,1,10782912,99,1,10782896,16489152,25,1,10759821,1,10772928,10771428,1,1,1,16773312,10774896,1,10799830,1,10775216,0,1,1,10759691,27,99,10742618,27,15067904,25,1,10757899,10744190,27,17,99,1,10759471,17049792,27]) else (if i < 147 then (#[0,1,1,0,1,0,1,1,1,11771928,0,1,14414208,1,1,14414612,1,1,1,1,1,1,0,1,10782912,10771393,1,10782896,10774885,25,1,10774805,1,1,10771428,1,10774784,1,10763774,10774896,10775232,10819814,1,10775216,99,25,17,99,1,0,17364672,1,15428864,1,1,15428976,10774819,1,17,10774867,27,10774483,10771439,27]) else (#[0,1,1,0,1,0,1,1,1,12002328,0,1,14552960,1,1,14552596,1,10780608,1,1,1,1,0,1,10782912,10772965,1,10782896,16673472,25,1,16673456,1,10772928,1,1,10774784,1,17280192,10774896,10775232,10825942,1,10775216,10742618,25,17,10750331,1,17364672,0,1,15981824,25,1,15981936,15291072,27,1,15291056,27,10772989,17318592,27]))) else (if i < 150 then (if i < 149 then (#[0,1,1,0,1,0,1,1,1,10942336,0,1,14553344,1,1,16258304,1,10780608,1,1,1,1,0,1,10782912,10773349,1,10782896,15014144,25,1,16304384,1,10772928,10771428,1,1,1,16127744,10774896,10775232,10824406,1,10775216,15067904,25,17,10758011,1,15428864,15981824,27,0,1,1,16212336,14231232,27,17,10773373,1,15751424,16166144,27]) else (#[0,1,1,0,1,0,1,1,1,12140416,0,1,14415552,1,1,15659712,1,10780608,1,1,1,1,0,1,1,10773283,1,10782896,14876352,25,1,10774797,1,10772928,10771428,1,10774784,1,10740700,10774896,1,10815182,1,10775216,10744190,25,17,99,1,10774819,15291072,27,14231232,25,1,10773261,0,1,1,10775087,1,10775215,15613632,27])) else (if i < 151 then (#[0,1,1,0,1,0,1,1,1,11173096,0,1,15659568,1,1,15659432,1,10780608,1,1,1,1,0,1,10782912,10772947,1,10782896,16903872,1,1,16903856,1,10772928,10771428,1,10774784,1,10756093,10774896,10775232,10818284,1,10775216,10759471,1,17,10759519,27,10774483,10772989,27,15751424,1,1,15751536,10775215,1,17,10775263,1,0,17733312,1]) else (#[0,1,1,0,1,0,1,1,1,11495640,0,1,16258096,1,1,16258216,1,10780608,1,1,1,1,0,1,10782912,10771447,1,10782896,16811712,25,1,16811696,1,10772928,10771428,1,10774784,1,17694912,10774896,10775232,10827484,1,10775216,17049792,25,1,17049776,27,10771439,17318592,27,16166144,25,1,16166256,15613632,27,1,15613616,1,17733312,0,1])))) else (if i < 155 then (if i < 153 then (#[0,1,1,0,1,0,12056280,1,1,12048616,0,1,1,1,1,1,1,10780608,10779108,1,1,1,16996032,1,1,16995696,1,1,0,1,1,0,1,10772928,10771428,1,10774784,1,10759693,10774896,10775232,10767381,1,10775216,16627392,25,17,16627056,27,10775061,10775053,27,15244544,25,27,15244656,15244992,27,17,15244976,1,17180016,17180352,1]) else (if i < 154 then (#[0,1,1,0,1,0,11965656,1,1,11957912,0,1,1,1,1,16588992,1,10780608,10779108,1,1,1,16489152,10782576,1,16488704,1,10782896,0,1,1,16627392,1,10772928,10771428,1,1,1,16496832,10774896,1,16496384,1,10775216,0,1,1,16635072,27,10748414,10740734,27,14791424,25,27,10756091,14791872,27,17,10763771,1,16542464,16542912,27]) else (#[0,1,1,0,1,0,12102360,1,1,12096232,0,1,1,1,1,1,1,10780608,10779108,1,1,1,10759933,10782576,1,10767549,1,10782896,0,1,1,16627056,1,10772928,10771428,1,10774784,1,10759819,1,10775232,10767563,1,1,16635072,1,1,0,27,99,99,27,10757627,25,27,10759135,10765307,27,17,10766815,1,17233776,17226432,1]))) else (if i < 157 then (if i < 156 then (#[0,1,1,0,1,0,12148288,1,1,11772056,0,1,1,1,1,14737172,1,1,10779108,1,1,1,10774885,10782576,1,16673024,1,10782896,0,1,1,10775061,1,1,10771428,1,10774784,1,99,10774896,10775232,10751450,1,10775216,10748414,25,17,99,1,0,10775075,1,14829824,1,27,10775243,14968512,1,17,10774859,1,16719104,10773359,27]) else (#[0,1,1,0,1,0,12010200,1,1,10942400,0,1,1,1,1,15198464,1,10780608,10779108,1,1,1,15014144,10782576,1,14875904,1,10782896,0,1,1,15244544,1,10772928,10771428,1,1,1,15060224,10774896,10775232,10749950,1,10775216,14791424,25,17,10757627,1,14829824,14968064,27,0,1,1,15152384,14139072,27,17,10771451,1,14921984,15106304,27])) else (if i < 158 then (#[0,1,1,0,1,0,12148440,1,1,11172968,0,1,1,1,1,14737776,1,10780608,10779108,1,1,1,16304496,1,1,10775229,1,10782896,0,1,1,15244656,1,10772928,10771428,1,10774784,1,10759435,1,10775232,99,1,10775216,10756091,25,17,10759135,27,10775243,10775179,1,15152384,1,1,0,10772987,27,17,10774495,1,15935856,16442736,1]) else (#[0,1,1,0,1,0,11503064,1,1,10942616,0,1,1,1,1,15198632,1,10780608,10779108,1,1,1,16903872,10782576,1,16811264,1,10782896,0,1,1,17180016,1,10772928,10771428,1,10774784,1,10757935,10774896,10775232,17041664,1,10775216,16542464,1,17,17233776,27,16719104,10773295,27,14921984,1,27,15935856,15106752,1,17,16443056,1,0,17134272,1]))))) else (if i < 166 then (if i < 162 then (if i < 160 then (#[0,1,1,0,1,0,11827200,1,1,11819544,0,1,14099648,1,1,14099596,1,1,1,1,10782464,1,17364672,10782576,10782912,17364336,1,10782896,10775075,25,17,10775099,1,1,1,1,10774784,1,17372352,10774896,10775232,17372016,1,10775216,10782755,25,17,10782779,1,0,0,1,15390464,1,1,15390576,15390912,1,1,15390896,27,17418096,17418432,27]) else (if i < 161 then (#[0,1,1,0,1,0,12195904,1,1,10851776,0,1,14100032,1,1,14468372,1,1,10779108,1,1,1,15428864,10782576,10782912,15290624,1,10782896,14829824,25,17,10775227,1,1,10771428,1,1,1,15436544,10774896,10775232,15298304,1,10775216,14837504,25,17,10782907,1,0,15390464,1,0,1,1,15528816,14192384,1,17,15574784,1,15344384,15482624,27]) else (#[0,1,1,0,1,0,10997760,1,1,11819672,0,1,14515392,1,1,14606476,1,1,10779108,1,10782464,1,10774819,10782576,1,15982272,1,10782896,14968512,25,17,10774843,1,1,10771428,1,10774784,1,10782499,10774896,1,15989952,1,10775216,14976192,25,17,10782523,1,0,15390912,1,14192384,1,27,15574896,0,1,1,16082112,1,16036032,15713472,27]))) else (if i < 164 then (if i < 163 then (#[0,1,1,0,1,0,11612392,1,1,10852072,0,1,14606208,1,1,14606612,1,1,10779108,1,10782464,1,10774483,10782576,10782912,17318256,1,10782896,16719104,1,17,16719216,1,1,10771428,1,10774784,1,10782163,10774896,10775232,17325936,1,10775216,16726784,1,17,16726896,1,0,17418096,1,15344384,1,27,15344496,16036032,1,17,16036016,1,0,17464176,1]) else (#[0,1,1,0,1,0,11228376,1,1,11681496,0,1,14652288,1,1,14652692,1,1,10779108,1,10782464,1,10771439,10782576,10782912,10771417,1,10782896,10773359,25,1,10773279,1,1,10771428,1,10774784,1,10779119,10774896,10775232,10779097,1,10775216,10781039,25,1,10780959,1,0,17418432,1,15482624,1,1,15482736,15713472,1,1,15713456,1,17464176,0,1])) else (if i < 165 then (#[0,1,1,0,1,0,12196056,1,1,11036184,0,1,14606912,1,1,14607080,1,10780608,10779108,1,1,1,16212336,1,10782912,10775059,1,10782896,15152384,25,17,15152496,1,10772928,10771428,1,1,1,16220016,1,10775232,10782739,1,10775216,15160064,25,17,15160176,1,15528816,16081776,1,0,1,1,0,14330624,27,17,14330736,1,15851376,16358256,1]) else (#[0,1,1,0,1,0,10997824,1,1,10990016,0,1,14100672,1,1,14377152,1,10780608,10779108,1,1,1,14231232,10782576,1,14230784,1,10782896,14139072,25,17,10774523,1,10772928,10771428,1,1,1,14238912,10774896,1,14238464,1,10775216,14146752,25,17,10782203,1,14192384,14192832,27,0,1,1,14330624,0,1,1,14331072,1,14284544,14284992,27])))) else (if i < 170 then (if i < 168 then (if i < 167 then (#[0,1,1,0,1,0,11228136,1,1,11220416,0,1,14653184,1,1,14653616,1,10780608,10779108,1,1,1,10773373,10782576,10782912,10773323,1,1,10771451,25,17,10772959,1,10772928,10771428,1,1,1,10781053,10774896,10775232,10781003,1,1,10779131,25,17,10780639,1,15574784,15575216,1,0,1,1,14330736,14331072,1,1,0,1,15897344,15897776,1]) else (#[0,1,1,0,1,0,11612120,1,1,11036312,0,1,14468864,1,1,14376872,1,10780608,10779108,1,1,1,15751424,10782576,10782912,15613184,1,10782896,14921984,1,17,15935744,1,10772928,10771428,1,1,1,15759104,10774896,10775232,15620864,1,10775216,14929664,1,17,15943424,1,15344384,15713024,27,0,1,1,15851376,14284544,1,17,15897344,1,0,15805184,1])) else (if i < 169 then (#[0,1,1,0,1,0,10997976,1,1,11082176,0,1,14607104,1,1,16404224,1,10780608,10779108,1,1,1,16166144,10782576,10782912,10774895,1,10782896,15106304,25,1,16442624,1,10772928,10771428,1,1,1,16173824,10774896,10775232,10782575,1,10775216,15113984,25,1,16450304,1,15482624,16035584,27,0,1,1,16358256,14284992,27,1,15897776,1,15805184,0,1]) else (#[0,1,1,0,1,0,11090136,1,1,11082472,0,1,14376112,1,1,14376188,1,10780608,10779108,1,10782464,1,17733312,10782576,10782912,17732976,1,10782896,17134272,1,1,17133936,1,10772928,10771428,1,10774784,1,17740992,10774896,10775232,17740656,1,10775216,17141952,1,1,17141616,27,17464176,17464512,27,15805184,1,1,15805296,15805632,1,1,15805616,1,0,0,1]))) else (if i < 172 then (if i < 171 then (#[0,1,1,0,1,0,1,1,1,13723584,1,1,1,1,0,1,1,13715904,1,1,1,1,0,1,1,10779134,0,1,13693468,10782768,1,13701133,1,12754240,17270976,1,16118144,1,17243097,16117780,10775232,115,16090597,10775216,10744540,10775088,1,10752253,10767552,115,16090981,10767536,10744156,10767408,1,10751869,10743772,17,1,10751485,17,115,12726861,17]) else (#[0,1,1,0,1,0,1,1,1,13593280,1,1,1,1,0,1,1,13591744,1,1,1,1,0,1,10782912,115,17243097,10782896,17250777,10782768,1,17252307,1,13584064,1,1,1,1,0,1,10775232,115,17242713,10775216,17250393,10775088,1,17251923,10767552,115,17242329,10767536,17250009,10767408,1,17251539,115,17,17,115,17,115,12228683,17])) else (if i < 173 then (#[0,1,1,0,1,0,1,1,1,13869504,1,1,1,1,0,1,1,12932416,1,1,1,1,0,1,10782912,99,16090597,10782896,10744476,10782768,1,10752141,1,13529920,1,1,16756288,1,17242713,16756200,1,10819801,0,1,10744346,10775088,1,10752011,10767552,99,18072213,10767536,10742620,10767408,1,10750333,10743772,17,1,10751485,17,99,14753933,17]) else (#[0,1,1,0,1,0,1,1,1,13954240,1,1,1,1,0,1,1,13946560,1,1,1,1,0,1,10782912,115,12726861,10782896,12734541,10782768,1,12736071,1,13630144,17685696,1,17685568,1,12228683,17685480,10775232,115,14753933,10775216,14761613,10775088,1,14763143,10767552,115,14754317,10767536,14761997,10767408,1,14763527,10743772,17,1,10751485,1,10759165,0,1]))))))) else (if i < 203 then (if i < 188 then (if i < 181 then (if i < 177 then (if i < 175 then (#[0,1,1,0,1,0,1,1,1,1,1,1,1,1,0,1,1,1,1,1,16849984,1,10779134,16849896,1,0,0,1,16987225,1,1,16987645,1,13069120,17355456,1,15419264,1,10827481,15418900,10775232,10763713,10765285,10775216,10765669,10775088,1,10765589,10767552,10827493,51,10767536,51,10767408,17,51,10765603,1,1,10765651,17,10765267,10763767,17]) else (if i < 176 then (#[0,1,1,0,1,0,1,1,1,13724352,1,1,1,1,0,1,1,13670592,1,1,1,1,13693468,16988136,1,16987225,0,1,0,1,1,13670029,1,12378304,15972608,1,15972224,1,10744348,16202324,10775232,115,15967333,10775216,15967717,10775088,1,10767613,10767552,115,10744092,10767536,10744156,10767408,17,115,16198501,17,1,10767229,1,10766845,12373197,17]) else (#[0,1,1,0,1,0,1,1,1,13593664,1,1,1,1,0,1,1,12794304,1,1,15006080,1,16090597,15005716,1,10765285,0,1,15967333,10782768,1,15968867,1,12792768,1,1,15004544,1,16090469,15004180,1,10766821,0,1,15967205,10775088,1,15968739,10767552,115,17656665,10767536,115,10767408,17,115,17303769,17,1,17305299,17,115,11268427,17]))) else (if i < 179 then (if i < 178 then (#[0,1,1,0,1,0,1,1,1,13870272,1,1,1,1,0,1,1,12886720,1,1,16665664,1,10744540,16296020,1,10765669,0,1,15967717,10782768,1,10767501,1,12884800,16664256,1,1,1,10744474,16294420,1,10766821,15967205,10775216,0,1,1,10767371,10767552,99,10742556,10767536,10744156,10767408,17,99,17902869,17,1,10765693,1,10766845,14124173,17]) else (#[0,1,1,0,1,0,1,1,1,12940224,1,1,1,1,0,1,1,13531584,1,1,16481344,1,16090981,16481256,1,83,0,1,10744092,10782768,1,10751757,1,12846528,1,1,15058304,1,18072597,15057940,10775232,83,17656665,10775216,10742556,10775088,1,10750221,1,10818266,0,1,10744156,10767408,1,10751869,10744510,17,1,10752175,17,83,16505485,17])) else (if i < 180 then (#[0,1,1,0,1,0,1,1,1,12940864,1,1,1,1,0,1,1,12887104,1,1,14868544,1,10743772,16895976,1,10765603,0,1,16198501,10782768,1,10767117,1,12470208,15281856,1,14221888,1,10742236,15741460,1,10766821,17303769,10775216,17902869,10775088,1,10765581,1,10818266,10744510,10767536,10744156,10767408,17,83,0,1,1,10767407,1,10766845,14907917,17]) else (#[0,1,1,0,1,0,1,1,1,13954624,1,1,1,1,0,1,1,13761984,1,1,16803904,1,12726861,16803816,1,10763767,0,1,12373197,10782768,1,12374727,1,12976960,17309376,1,16156544,1,14753997,16156180,10775232,115,11268427,10775216,14124173,10775088,1,14125703,10767552,115,16505485,10767536,10744156,10767408,1,10751869,14907917,17,1,14909447,1,10766845,0,1])))) else (if i < 184 then (if i < 182 then (#[0,1,1,0,1,0,1,1,1,13270464,1,1,1,1,0,1,1,13914048,1,1,17048128,1,14754317,17048040,10782912,51,16505485,10782896,10744092,10782768,1,10751757,1,13906368,1,1,17040448,1,14754701,17040360,10775232,51,16505869,10775216,10742556,10775088,1,10750221,1,10792142,0,1,10744382,10767408,1,10752047,10744510,17,1,10752175,1,51,0,1]) else (if i < 183 then (#[0,1,1,0,1,0,1,1,1,13271232,1,1,1,1,0,1,1,13117632,15605952,1,15605824,1,10743772,17725416,1,10765603,14907917,10782896,14908045,10782768,1,10767117,1,13116096,15604416,1,15604288,1,10742236,17723880,1,10767139,14908301,10775216,14908429,10775088,1,10765581,1,10807502,10744510,10767536,10744574,10767408,1,51,0,1,1,10767407,1,10767535,0,1]) else (#[0,1,1,0,1,0,12340416,1,1,1,1,1,1,1,16987225,16994900,1,1,1,1,1,1,16994905,16987220,1,0,0,1,0,1,1,12340451,1,12616384,15381248,1,15380864,1,115,15518804,10775232,10767589,10767525,10775216,10767397,10775088,17,115,10767552,10775269,10775205,10767536,10775077,10767408,17,115,12616419,1,1,15381267,1,15380883,15518803,17]))) else (if i < 186 then (if i < 185 then (#[0,1,1,0,1,0,12286488,1,1,1,1,1,16764800,1,10763713,16764436,1,1,1,1,16664960,1,10829029,16664596,1,0,0,1,10767589,1,1,10767509,1,1,17355120,1,15281024,1,99,15280660,1,0,18183397,1,10767397,1,17,10767421,10767552,10759130,10756058,10767536,99,10767408,17,99,15003365,1,1,15003213,17,10766795,10763737,17]) else (#[0,1,1,0,1,0,12286464,1,1,1,1,1,16488320,1,10765285,16487956,1,1,1,1,14867840,1,83,14867476,1,0,0,1,10767525,1,1,10767573,1,13069248,1,1,14820224,1,10792154,14819860,1,18183397,0,1,10767397,10775088,1,10767421,10767552,10757594,10759166,10767536,83,10767408,17,83,16799641,1,1,16800013,17,10765259,10766831,17])) else (if i < 187 then (#[0,1,1,0,1,0,11326464,1,1,1,1,1,15014464,1,10765603,16810516,1,1,1,1,15006784,1,10773283,16802836,1,0,0,1,12616419,1,1,15381347,1,12616768,15381696,1,14182784,1,115,15334420,1,15003365,16799641,10775216,10767397,10775088,17,115,1,15011045,16807321,10767536,10775077,10767408,17,115,0,1,1,11326099,1,14182675,15334291,17]) else (#[0,1,1,0,1,0,11557096,1,1,1,1,1,16304688,1,10765267,16304552,1,1,1,1,16297008,1,10772947,16296872,1,0,0,1,15380883,1,1,15380487,1,13491648,17408880,1,15565184,1,99,15564820,10775232,10766795,10765259,10775216,10767397,1,17,10767421,10767552,10774475,10772939,10767536,10775077,1,17,10775101,14182675,1,1,14182279,1,0,17776779,1]))))) else (if i < 195 then (if i < 191 then (if i < 189 then (#[0,1,1,0,1,0,11557080,1,1,1,1,1,16903040,1,10763767,16902676,1,1,1,1,16895360,1,10771447,16894996,1,0,0,1,15518803,1,1,15519223,1,13353408,17409216,1,15473024,1,10792154,15472660,10775232,10763737,10766831,10775216,10767397,10775088,1,10767421,10767552,10771417,10774511,10767536,10775077,10767408,1,10775101,15334291,1,1,15334663,1,17776779,0,1]) else (if i < 190 then (#[0,1,1,0,1,0,11366400,1,1,1,1,1,15068224,1,10765285,17048596,1,1,15421632,1,14222720,1,51,15604756,1,0,16799641,1,10767525,1,17,10767573,1,13069888,1,1,14959168,1,10810582,16709140,1,15003749,0,1,10767587,10775088,1,10767507,1,10757594,10759166,10767536,51,10767408,17,51,0,1,1,17169661,1,10765259,10766831,17]) else (#[0,1,1,0,1,0,11418648,1,1,1,16212672,1,16166464,1,115,16166376,1,1,16204992,1,16158784,1,115,16158696,1,0,11326099,1,14183059,1,17,14182923,1,12615848,16072896,1,16026688,1,115,16026600,1,12791829,17169661,1,10765643,10775088,17,10765627,1,12799509,17177341,1,10773323,10767408,17,10773307,0,1,1,0,1,12432019,15842551,1]))) else (if i < 193 then (if i < 192 then (#[0,1,1,0,1,0,11464640,1,1,1,15751872,1,15751744,1,10765603,17732180,1,1,15744192,1,15744064,1,10773283,17724500,1,0,15334291,1,15334163,1,1,17777299,1,13354176,15704256,1,15704128,1,10822862,17454164,1,10763737,10766831,10775216,10767215,10775088,1,10765627,1,10771417,10774511,10767536,10774895,10767408,1,10773307,0,1,1,15842551,1,15842423,0,1]) else (#[0,1,1,0,1,0,12340440,1,1,13677744,1,1,1,1,13670029,1,1,13670064,1,1,1,1,13677709,1,1,12340451,0,1,0,1,1,0,1,12662464,16072560,1,16072176,1,115,16071764,10775232,115,10767373,10775216,10767501,10775088,17,10767613,10767552,115,10775053,10767536,10775181,10767408,17,10775293,16071779,17,1,16072135,1,16072519,12662511,1])) else (if i < 194 then (#[0,1,1,0,1,0,12286680,1,1,13539904,1,1,1,1,15967333,16627176,1,12886464,1,1,1,1,10744476,15236116,1,10767525,0,1,0,1,1,10767373,1,12470080,1,1,14958464,1,10744348,15142420,1,10767589,0,1,18272469,10775088,1,10767613,10767552,99,10743770,10767536,10740698,10767408,17,99,16152293,17,1,10767115,1,10763773,15092301,17]) else (#[0,1,1,0,1,0,11556840,1,1,12893864,1,1,1,1,10767229,15244776,1,12886184,1,1,1,1,10774909,15237096,1,15381267,0,1,0,1,1,16072135,1,12708160,15566000,1,15703424,1,99,14320660,10775232,10767589,10767115,1,10765579,10775088,17,10767613,10767552,10775269,10774795,1,10773259,10767408,17,10775293,16025571,1,1,0,1,18007687,14274695,1])))) else (if i < 199 then (if i < 197 then (if i < 196 then (#[0,1,1,0,1,0,11326680,1,1,13770432,1,1,1,1,12373197,17180136,1,13762752,1,1,1,1,12380877,17172456,1,15518803,0,1,0,1,1,12662511,1,12524224,16026368,1,16025984,1,10744348,16348244,10775232,115,15092301,10775216,15092429,10775088,1,10767613,10767552,115,15099981,10767536,15100109,10767408,1,10775293,11417483,17,1,14274695,1,14275079,0,1]) else (#[0,1,1,0,1,0,11274456,1,1,13639744,1,1,16542784,1,11268427,16542696,1,12978624,1,1,15098240,1,16505101,15097876,1,10766831,0,1,15092301,10782768,1,15093831,1,12977088,1,1,15096704,1,16505229,15096340,1,10765295,0,1,15092685,10775088,1,15094215,10767552,115,13602957,10767536,10740698,10767408,1,10748411,12972941,17,1,12974471,1,10763773,0,1])) else (if i < 198 then (#[0,1,1,0,1,0,11366592,1,1,12856512,1,1,1,1,17902869,17232980,1,12472512,1,1,14822464,1,10744540,15927380,1,10767397,0,1,16152165,10782768,1,10767501,1,12470848,14821056,1,1,1,10744474,15925780,1,10767523,16152677,10775216,0,1,1,10767371,1,51,10742234,10767536,10743806,10767408,17,51,0,1,1,10765579,1,10767151,17120077,17]) else (#[0,1,1,0,1,0,11365080,1,1,13916352,1,1,1,1,14124173,17226216,1,13117248,1,1,16711744,1,10744540,16434260,1,10767397,0,1,15092429,10782768,1,10767501,1,13115328,16710336,1,1,1,10744474,16432660,1,10767523,15092685,10775216,0,1,1,10767371,10767552,51,10742234,10767536,10743806,10767408,1,51,17120077,17,1,10765579,1,10767151,0,1]))) else (if i < 201 then (if i < 200 then (#[0,1,1,0,1,0,11464768,1,1,12478884,1,1,15152704,1,10766845,16442792,1,12471204,1,1,15145024,1,10774525,16435112,1,14182675,0,1,16025443,1,1,18007583,1,12708928,15473856,1,14321728,1,83,15887380,1,10766795,10763773,10775216,10767151,1,17,10765691,1,10774475,10771453,10767536,10774831,1,17,10773371,0,1,1,16349383,1,0,15796103,1]) else (#[0,1,1,0,1,0,11418840,1,1,12986944,1,1,14922304,1,14907917,17134056,1,12979264,1,1,14914624,1,14915597,17126376,1,15334291,0,1,11417483,10782768,1,14274315,1,12524608,15335616,1,14275648,1,10742590,15795220,1,10765295,12972941,10775216,17120077,10775088,1,10765691,1,10772975,12980621,10767536,17127757,10767408,1,10773371,0,1,1,12523655,1,15796103,0,1])) else (if i < 202 then (#[0,1,1,0,1,0,11464920,1,1,13124784,1,1,15936048,1,10766845,15935912,1,13117104,1,1,15928368,1,10774525,15928232,1,17776779,0,1,14275079,1,1,14275231,1,13399488,17455296,1,15888432,1,51,15888296,10775232,10766795,10763773,10775216,10767151,1,1,10767199,10767552,10774475,10771453,10767536,10774831,1,1,10774879,15796103,1,1,15796255,1,0,0,1]) else (#[0,1,1,0,1,0,11658472,1,1,12441264,16358592,1,16358464,1,115,16358376,1,12439728,16357056,1,16356928,1,115,16356840,1,12432019,16349383,1,16349255,1,17,16349167,1,12432048,16349376,1,16349248,1,115,16349160,1,12439699,16357063,1,16356935,1,17,16356847,1,12441235,16358599,1,16358471,1,17,16358383,0,1,1,0,1,0,11658479,1])))))) else (if i < 218 then (if i < 210 then (if i < 206 then (if i < 204 then (#[0,1,1,0,1,0,11658456,1,1,12532904,15851712,1,15805504,1,10767407,15805416,1,12531368,15850176,1,15803968,1,10775087,15803880,1,15842551,12523655,1,15796167,10782768,1,15796335,1,12523688,15842496,1,15796288,1,10782767,15796200,1,15850231,12531335,1,15803847,10775088,1,15804015,1,15851767,12532871,1,15805383,10767408,1,15805551,0,1,1,0,1,11658479,0,1]) else (if i < 205 then (#[0,1,1,0,1,1,1,1,1,16949160,16949180,1,0,1,1,0,1,1,1,1,1,0,0,1,10779120,18378492,18378444,10782184,1,1,1,1,1,10773296,10773360,1,10772976,18331388,18331376,10774512,10771440,10792169,10792170,10774504,1,10775088,10775080,1,15,18146956,18146944,21,18194124,1,1,18194172,10775041,21,21,10775065,21,18147068,18147056,15]) else (#[0,1,1,0,1,1,17548244,1,1,17548264,1,1,0,1,1,0,1,1,1,1,1,0,18378444,1,1,18378480,0,1,1,1,1,1,1,10773296,10773360,1,10772976,10829033,99,10774512,10771440,99,10829013,10774504,1,10775088,10775080,1,15,10772929,10771429,21,10773285,1,21,10773333,10773347,21,1,10773267,21,10771411,10772983,15]))) else (if i < 208 then (if i < 207 then (#[0,1,1,0,1,1,17510440,1,1,17509864,16588924,1,0,1,1,0,1,1,10781040,1,1,0,18331388,1,10779120,18332412,10829033,10782184,1,1,10782760,1,1,1,10773360,1,1,0,18339068,1,10771440,18340092,10829034,10774504,1,1,10775080,1,15,18108556,10763738,21,18109580,1,21,18109692,10748380,21,21,10740733,21,18108668,10756057,15]) else (#[0,1,1,0,1,1,1,1,1,17095080,17087420,1,0,1,1,0,1,1,10781040,1,1,0,18331376,1,10779120,10810601,99,10782184,1,1,10782760,1,1,10773296,1,1,1,18339068,0,1,10771440,99,10810581,10774504,1,10775088,1,1,15,10765274,10766846,21,18247884,1,1,18240252,99,21,21,99,21,10757579,10759151,15])) else (if i < 209 then (#[0,1,1,0,1,1,17602004,1,1,17594344,1,1,0,1,1,0,1,1,10781040,1,1,0,10792170,1,10779120,10810602,10829013,10782184,1,1,10782760,1,1,10773296,1,1,10772976,10829034,10810581,10774512,1,10792149,0,1,1,10775088,1,1,15,10825958,10819798,21,10822870,1,21,10824436,10816718,21,1,10815212,21,10827500,10818268,15]) else (#[0,1,1,0,1,1,16257940,1,1,14553620,15197972,1,0,1,1,0,1,1,10781040,1,1,0,18146956,1,10779120,18193100,10772929,10782184,1,1,10782760,1,1,1,10773360,1,10772976,18108556,10765274,10774512,10771440,18246860,10825958,10774504,1,10775088,10775080,1,1,0,17824396,1,17917184,1,21,17917296,17963648,1,21,17963760,21,18285308,10772953,15])))) else (if i < 214 then (if i < 212 then (if i < 211 then (#[0,1,1,0,1,1,14414988,1,1,15658752,14737932,1,0,1,1,0,1,1,1,1,1,0,18146944,1,10779120,10774465,10771429,10782184,1,1,10782760,1,1,10773296,1,1,10772976,10763738,10766846,10774512,10771440,99,10819798,10774504,1,10775088,10775080,1,1,17824396,0,1,17962624,1,1,17962252,10774883,21,1,10774803,21,10771403,10774519,15]) else (#[0,1,1,0,1,14468756,14468748,1,1,14469140,14469132,1,0,1,1,0,1,1,1,1,10780656,17824396,17824384,10782192,10779120,17824460,17824448,10782184,1,10782768,10782760,1,1,1,1,1,10772976,17832076,17832064,10774512,10771440,17832140,17832128,10774504,1,10775088,10775080,1,1,0,0,1,17785984,1,1,17785996,17786048,1,1,17786060,21,17878220,17878208,15])) else (if i < 213 then (#[0,1,1,0,1,14099980,14606668,1,1,14607244,14376512,1,0,1,1,0,1,1,10781040,1,1,17917184,17962240,10782192,10779120,17963264,10775203,10782184,1,10782768,10782760,1,1,1,10773360,1,1,17924864,17969920,10774512,10771440,17970944,10782883,10774504,1,10775088,10775080,1,1,0,17785984,1,0,1,1,18016396,17787008,1,21,18062540,1,18017420,18063564,15]) else (#[0,1,1,0,1,14515248,16403860,1,1,14515220,16403900,1,0,1,1,0,1,1,10781040,1,10780656,18285308,10774483,10782192,10779120,18285260,10774475,10782184,1,1,10782760,1,1,1,10773360,1,10772976,18292988,10782163,10774512,10771440,18292940,10782155,10774504,1,1,10775080,1,1,0,17878220,1,18017420,1,21,18017532,18017408,1,21,18017520,1,0,17878268,1]))) else (if i < 216 then (if i < 215 then (#[0,1,1,0,1,14653076,14653480,1,1,14653460,14653096,1,0,1,1,0,1,1,10781040,1,10780656,10772953,10771439,10782192,10779120,10771417,10772975,10782184,1,10782768,1,1,1,1,10773360,1,10772976,10780633,10779119,10774512,10771440,10779097,10780655,10774504,1,10775088,1,1,1,0,17878208,1,18063564,1,1,18063216,18063180,1,1,18063600,1,17878268,0,1]) else (#[0,1,1,0,1,1,1,1,1,1,16857152,1,0,1,1,18378492,1,1,1,1,1,0,0,1,1,0,18378453,1,1,1,1,16857165,1,10773312,10773248,1,10771426,99,10810601,10774512,10772962,10792169,99,10774504,1,10775088,10775080,99,15,10771393,10774465,10810563,10773349,1,1,10773269,10775041,1,15,10775065,10792131,10772947,10774489,15])) else (if i < 217 then (#[0,1,1,0,1,1,1,1,1,16764672,16487808,1,0,1,1,18331388,1,1,1,1,1,0,0,1,10780642,99,10829033,10782184,1,1,1,10759829,1,1,10773248,1,1,0,18312917,1,10772962,10792169,99,10774504,1,1,10775080,10759741,15,10766810,10763738,10810563,16746265,1,1,16469389,99,15,15,99,10792131,10759115,10756057,15]) else (#[0,1,1,0,1,1,1,1,1,16672512,14875008,1,0,1,1,18146956,1,1,1,1,1,0,0,1,10780642,10771393,10772929,10782184,1,1,1,10774805,1,1,10773248,1,10771426,10766810,10765274,10774512,10772962,10792169,99,10774504,1,10775088,10775080,99,1,0,18145429,1,16671001,1,1,14873485,10775041,1,15,10775065,10792131,10774483,10772953,15]))))) else (if i < 225 then (if i < 221 then (if i < 219 then (#[0,1,1,0,1,1,1,1,1,16304304,16902528,1,0,1,1,18147068,1,1,1,1,1,0,0,1,10780642,10772947,10771411,10782184,1,1,1,15425031,1,10773312,10773248,1,10771426,10759115,10757579,10774512,10772962,10792169,99,10774504,1,1,10775080,10759741,15,10774483,10771403,10810563,15287059,1,1,14825863,10775041,1,15,10775065,1,0,17821319,1]) else (if i < 220 then (#[0,1,1,0,1,1,16857520,1,1,16856944,1,1,0,1,1,1,1,1,1,1,1,0,16857293,1,1,16857549,0,1,1,1,1,0,1,10773312,10773248,1,10771426,10829033,51,10774512,10772962,51,10829013,10774504,1,10775088,10775080,51,15,10772929,10771429,10810563,10773285,1,15,10773333,10773347,15,1,10773267,10792131,10771411,10772983,1]) else (#[0,1,1,0,1,1,16765360,1,1,16764784,16626752,1,0,1,1,1,1,1,10780928,1,1,0,10759829,1,10780642,10744333,10829033,1,1,1,1,0,1,1,10773248,1,1,0,10759893,1,10772962,10744461,99,10774504,1,1,10775080,18218631,15,10744187,99,10810563,10759483,1,15,15024839,99,15,15,10740733,10792131,15038535,10756057,1]))) else (if i < 223 then (if i < 222 then (#[0,1,1,0,1,1,16488880,1,1,16488304,16626736,1,0,1,1,1,1,1,10780928,1,1,0,10759741,1,10780642,10744573,83,1,1,1,1,0,1,10773312,10773248,1,10771426,18218631,10759893,1,10772962,10744461,10809080,1,1,1,1,0,15,10742651,83,10810563,10757947,1,15,17005471,83,15,15,10744159,10792131,17019679,10759455,1]) else (#[0,1,1,0,1,1,16303616,1,1,16672624,15243648,1,0,1,1,1,1,1,10780928,1,1,0,10774805,1,10780642,17358291,10772929,1,1,1,1,0,1,1,10773248,1,10771426,10744187,99,10774512,10772962,10744461,99,10774504,1,10775088,10775080,10742651,1,0,10774869,1,10775227,1,15,14224523,10774861,1,15,17956883,10792131,14961351,10772953,1])) else (if i < 224 then (#[0,1,1,0,1,1,16903600,1,1,14875504,15243760,1,0,1,1,1,1,1,10780928,1,1,0,10775065,1,10780642,15422791,10773267,1,1,1,1,0,1,10773312,10773248,1,10771426,10740733,83,10774512,10772962,10744461,10809080,1,1,10775088,10775080,10744159,15,17956883,10774869,1,10773309,1,15,15606047,10774861,1,1,0,10792131,16712863,10775199,1]) else (#[0,1,1,0,1,1,15067248,1,1,17048944,17232880,1,0,1,1,1,1,1,10780928,1,1,0,10759741,1,10780642,10744573,51,10782184,1,1,10782760,17005471,1,10773312,10773248,1,10771426,15025223,10759827,1,10772962,10744331,10799860,1,1,1,1,0,15,10742651,51,1,10757947,1,1,0,51,15,15,10744159,10792131,17204895,10759455,1])))) else (if i < 229 then (if i < 227 then (if i < 226 then (#[0,1,1,0,1,1,15750656,1,1,15290224,15151488,1,0,1,1,17963760,1,1,10780928,1,1,0,10775065,1,10780642,15283859,10772929,1,1,1,10782760,17956883,1,1,10773248,1,10771426,10740733,83,10774512,10772962,10744111,10825958,1,1,10775088,10775080,10742651,1,0,10774803,1,10773309,1,15,15745735,10775095,1,1,0,10792131,15146375,10772953,1]) else (#[0,1,1,0,1,1,15750768,1,1,15612784,15934960,1,0,1,1,17825532,1,1,10780928,1,1,0,10775065,1,10780642,17818759,10773333,1,1,1,10782760,15606047,1,10773312,10773248,1,10771426,10740733,83,1,10772962,10742539,10824436,1,1,10775088,10775080,10744159,15,15745735,10774803,1,10773309,1,1,0,10773325,1,1,0,10792131,15929951,10775199,1])) else (if i < 228 then (#[0,1,1,0,1,1,14230960,1,1,17732464,16442416,1,0,1,1,17962364,1,1,10780928,1,1,0,14826247,1,10780642,10774489,10773333,10782184,1,1,1,16715423,1,10773312,10773248,1,10771426,10756057,10759151,1,10772962,83,10824436,10774504,1,10775088,1,10759455,15,10772953,10774519,1,15149703,1,1,0,10773325,15,1,10775199,1,15932831,0,1]) else (#[0,1,1,0,1,14968368,16441856,1,1,14967984,16441728,1,0,1,1,1,1,1,10780928,1,10779106,14961351,10774805,1,10780642,14961735,10775189,1,1,1,1,0,1,1,10773248,1,10771426,10744187,51,10774512,10772962,10743803,51,10774504,1,1,10775080,10740703,1,0,10775099,1,10775227,1,15,16436783,10774843,1,15,16436911,1,0,10773279,1]))) else (if i < 231 then (if i < 230 then (#[0,1,1,0,1,15574400,15481856,1,1,15574272,15481728,1,0,1,1,17878220,1,1,1,1,10779106,10771403,10774483,10782192,10780642,10772939,10774475,10782184,1,1,10782760,10775099,1,1,1,1,10771426,10779083,10782163,10774512,10772962,10780619,10782155,10774504,1,1,10775080,10782779,1,0,0,1,15574419,1,1,15481863,15574291,1,1,15481735,1,0,17878215,1]) else (#[0,1,1,0,1,17417712,15712256,1,1,15574384,14329728,1,0,1,1,18062540,1,1,10780928,1,1,10773309,10774867,10782192,10780642,10773323,10775203,1,1,10782768,10782760,10775227,1,1,10773248,1,1,10780989,10782547,10774512,10772962,10781003,10782883,1,1,10775088,10775080,10782907,1,0,17418067,1,0,1,1,15712327,15574739,1,1,0,1,14329607,18062919,1])) else (if i < 232 then (#[0,1,1,0,1,15482352,14329968,1,1,17463664,15896448,1,0,1,1,18063216,1,1,10780928,1,10779106,10772953,10771439,1,10780642,10771417,10775251,10782184,1,10782768,1,10773279,1,1,10773248,1,10771426,10780633,10779119,1,10772962,10779097,10782931,10774504,1,10775088,1,10780959,1,0,15482247,1,14330631,1,1,0,18063303,1,1,17463519,1,15897119,0,1]) else (#[0,1,1,0,1,15713328,15897520,1,1,15712944,15897136,1,0,1,1,17878268,1,1,10780928,1,10779106,10772953,10774483,10782192,10780642,10771417,10774475,10782184,1,1,1,10773279,1,1,10773248,1,10771426,10780633,10782163,10774512,10772962,10779097,10782155,10774504,1,1,1,10780959,1,0,17878215,1,15712903,1,1,15897119,15713287,1,1,15897503,1,0,0,1]))))))))) else #[]
end SevenCover
namespace SevenCover
open Wedge
def archived (i : Nat) := archiveData[i]?.getD []
def route (i x : Nat) := (routeRow i)[x]?.getD 0
def rfun (p : Nat) (i : Fin 6) : Fin 6 :=
  ⟨(p / 6^i.val) % 6, Nat.mod_lt _ (by decide)⟩
def image (p v x : Nat) : Nat :=
  pack (fun j : Fin 6 => v.testBit j.val != x.testBit (rfun p j).val)
def subsetBits (code : Nat) (l : List Nat) : List Nat :=
  l.zipIdx |>.filter (fun t => code.testBit t.2) |>.map Prod.fst
def idx (code : Nat) := (code-256)/64/720
def coeff (code : Nat) := ((code-256)/64)%720
def perm (code : Nat) := permFast (coeff code)
def shift (code : Nat) := (code-256)%64
def dest (code : Nat) := if idx code < 233 then state (idx code) else archived (idx code - 233)
def check (i x : Nat) : Bool :=
  let s := state i
  let c := route i x
  let l := x :: s
  if c = 0 then s.contains x
  else if c = 1 then l.any (fun a => l.any (fun b => adjacent a b))
  else if c < 256 then
    let t := subsetBits (c-2) l
    t.all (fun x => odd6 x == odd6 (t.headD 0)) &&
      decide (2*t.length+10 < cube.countP (near t))
  else
    let (p,t) := perm c
    let v := shift c
    let ds := idx c
    let z := l.map (image p v)
    (List.range 6).all (fun n =>
      let j : Fin 6 := ⟨n%6, Nat.mod_lt _ (by decide)⟩
      rfun t (rfun p j) == j && rfun p (rfun t j) == j) &&
      decide ((ds < 233 ∧ i < ds) ∨ (233 ≤ ds ∧ ds < 399)) &&
      (dest c).all z.contains
def rowOK (i : Nat) :=
  decide ((state i).length < 7) && (List.range 64).all (check i)

theorem fromPort {s : Fin 52 → Bool} {q : Fin 52 → Word 6}
    {k : Nat} {w d : List Nat} (h : Sheet (fun i => (s i,q i)) k w d)
    (x : Nat) (hx : x ∈ d) : x < 64 ∧ Carries s q x := by
  obtain ⟨u,⟨i,j,ne,ei,ej⟩,ep⟩ := h.port x hx
  have eq : u = bits x := by
    funext a
    rw [← ep]
    exact (pack_bit u a).symm
  exact ⟨ep ▸ pack_lt u,⟨i,j,ne,ei.trans eq,ej.trans eq⟩⟩

theorem noAdjacent {s : Fin 52 → Bool} {q : Fin 52 → Word 6}
    {k : Nat} {w d : List Nat} (h : Sheet (fun i => (s i,q i)) k w d)
    {x y : Nat} (hx : x ∈ d) (hy : y ∈ d) : adjacent x y = false := by
  obtain ⟨u,pu,hu⟩ := h.port x hx
  obtain ⟨v,pv,hv⟩ := h.port y hy
  cases a : adjacent x y
  · rfl
  · exact False.elim (separate s q h.good.2 u v pu pv ((adj_pack u v).mp (by simpa [hu,hv] using a)))

theorem extra {p : Path} {k : Nat} {w d : List Nat}
    (h : Sheet p k w d) (l : List Nat) (small : l.length < k) :
    ∃ x ∈ d, x ∉ l := by
  apply Classical.byContradiction
  intro no
  have sub : d ⊆ l := by
    intro x hx
    exact Classical.byContradiction (fun bad => no ⟨x,hx,bad⟩)
  have le := h.distinct.length_le_of_subset sub
  rw [h.size] at le
  omega

theorem subsetBits_sub (code : Nat) (l : List Nat) : subsetBits code l ⊆ l := by
  intro x hx
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
  exact List.fst_mem_of_mem_zipIdx ((List.mem_filter.mp hp).1)

theorem mappedPort {s : Fin 52 → Bool} {q : Fin 52 → Word 6}
    {k : Nat} {w d : List Nat} (h : Sheet (fun i => (s i,q i)) k w d)
    (p v : Nat) (l : List Nat) (sub : l ⊆ d) (z : Nat)
    (hz : z ∈ l.map (image p v)) :
    Carries s (fun i j => v.testBit j.val != q i (rfun p j)) z := by
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hz
  obtain ⟨i,j,ne,ei,ej⟩ := (fromPort h x (sub hx)).2
  refine ⟨i,j,ne,?_,?_⟩
  · funext a
    change (v.testBit a.val != q i (rfun p a)) = _
    rw [ei]
    exact (pack_bit (fun j : Fin 6 => v.testBit j.val != x.testBit (rfun p j).val) a).symm
  · funext a
    change (v.testBit a.val != q j (rfun p a)) = _
    rw [ej]
    exact (pack_bit (fun j : Fin 6 => v.testBit j.val != x.testBit (rfun p j).val) a).symm

theorem projected (s : Fin 52 → Bool) (q : Fin 52 → Word 6)
    (g : Good (fun i => (s i,q i))) (count : jumps (List.ofFn s) = 7) :
    ∃ w d, Sheet (fun i => (s i,q i)) 7 w d := by
  let p : Path := fun i => (s i,q i)
  have eq : jumps (List.ofFn s) = changes (p 0).1 (tailSides p 0 51 rfl) := by
    rw [List.ofFn_succ,jumps]
    apply congrArg (changes (s 0))
    unfold tailSides
    apply congrArg List.ofFn
    funext i
    apply congrArg s
    exact Fin.ext (by simp)
  rw [eq] at count
  rw [←count]
  exact projection p g

theorem moveSheet {s : Fin 52 → Bool} {q : Fin 52 → Word 6} {w d : List Nat}
    (h : Sheet (fun i => (s i,q i)) 7 w d) (ct : jumps (List.ofFn s)=7)
    (p t v : Nat) (back : ∀ i : Fin 6, rfun t (rfun p i) = i)
    (forth : ∀ i : Fin 6, rfun p (rfun t i) = i)
    (l : List Nat) (sub : l ⊆ d) :
    ∃ w' d', Sheet (fun i => (s i, (fun j => v.testBit j.val != q i (rfun p j)))) 7 w' d' ∧
      l.map (image p v) ⊆ d' := by
  let q' := fun i j => v.testBit j.val != q i (rfun p j)
  let u := fun i : Fin 6 => v.testBit (rfun t i).val
  obtain ⟨inj',adj',_,_⟩ := transport s q
    (fun i j e f => h.good.1 (Prod.ext e f)) h.good.2 u (rfun p) (rfun t) back forth
  have g : Good (fun i => (s i,q' i)) := by
    constructor
    · intro i j e
      have a := congrArg Prod.fst e
      have b := congrArg Prod.snd e
      exact inj' i j a (by simpa [u,q',back] using b)
    · simpa [u,q',back,wordAdj,FlipAt] using adj'
  obtain ⟨w',d',sh⟩ := projected s q' g ct
  refine ⟨w',d',sh,?_⟩
  intro a ha
  have ca := mappedPort h p v l sub a ha
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
  exact ca.port (pack_lt _) sh

def Banned (l : List Nat) : Prop :=
  ∀ (s : Fin 52 → Bool) (q : Fin 52 → Word 6) (w d : List Nat),
    Sheet (fun i => (s i,q i)) 7 w d → s 0 ≠ s 51 → l ⊆ d → False

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
theorem noStep (all : ∀ i, i < 233 → rowOK i = true)
    (ban : ∀ b, b < 166 → Banned (archived b)) :
    ∀ n (i : Nat), 233-i ≤ n → i < 233 →
      ∀ (s : Fin 52 → Bool) (q : Fin 52 → Word 6) (w d : List Nat),
      jumps (List.ofFn s)=7 → Sheet (fun a => (s a,q a)) 7 w d → s 0 ≠ s 51 → state i ⊆ d → False := by
  intro n
  induction n with
  | zero => intro i le il; omega
  | succ n ih =>
    intro i le il s q w d ct sh side sub
    have info := Bool.and_eq_true_iff.mp (all i il)
    obtain ⟨x,hx,nx⟩ := extra sh (state i) (of_decide_eq_true info.1)
    let c := route i x
    let l := x :: state i
    have ss : l ⊆ d := by
      intro a ha
      rcases List.mem_cons.mp ha with rfl|ha
      · exact hx
      · exact sub ha
    have ok := List.all_eq_true.mp info.2 x (List.mem_range.mpr (fromPort sh x hx).1)
    change check i x = true at ok
    by_cases z : c=0
    · simp only [check,show route i x = 0 from z,if_pos rfl] at ok
      exact nx (List.contains_iff_mem.mp ok)
    by_cases a : c=1
    · simp only [check,show route i x = 1 from a,if_neg (by decide : (1:Nat) ≠ 0),if_pos rfl] at ok
      obtain ⟨u,hu,hu'⟩ := List.any_eq_true.mp ok
      obtain ⟨v,hv,vv⟩ := List.any_eq_true.mp hu'
      simp [noAdjacent sh (ss hu) (ss hv)] at vv
    by_cases lo : c < 256
    · simp only [check,if_neg (show route i x ≠ 0 from z),if_neg (show route i x ≠ 1 from a),
        if_pos (show route i x < 256 from lo),Bool.and_eq_true_iff] at ok
      let t := subsetBits (c-2) l
      have hcut := sh.cut t (fun x hx => ss (subsetBits_sub _ _ hx)) (odd6 (t.headD 0)) (by
        intro y hy
        exact beq_iff_eq.mp (List.all_eq_true.mp ok.1 y hy))
      have gt : 2*t.length+10 < cube.countP (near t) := of_decide_eq_true ok.2
      simp [cap] at hcut
      omega
    let p := (perm c).1
    let t := (perm c).2
    let v := shift c
    let k := idx c
    simp only [check,if_neg (show route i x ≠ 0 from z),if_neg (show route i x ≠ 1 from a),
        if_neg (show ¬ route i x < 256 from lo),Bool.and_eq_true_iff] at ok
    obtain ⟨⟨hp,range⟩,hmap⟩ := ok
    have back (j : Fin 6) : rfun t (rfun p j)=j := by
      have h := List.all_eq_true.mp hp j.val (List.mem_range.mpr j.isLt)
      simpa [p,t,Nat.mod_eq_of_lt j.isLt] using beq_iff_eq.mp (Bool.and_eq_true_iff.mp h).1
    have forth (j : Fin 6) : rfun p (rfun t j)=j := by
      have h := List.all_eq_true.mp hp j.val (List.mem_range.mpr j.isLt)
      simpa [p,t,Nat.mod_eq_of_lt j.isLt] using beq_iff_eq.mp (Bool.and_eq_true_iff.mp h).2
    obtain ⟨w',d',sh',mapped⟩ := moveSheet sh ct p t v back forth l ss
    have destSub : dest c ⊆ d' := by
      intro y hy
      exact mapped (List.contains_iff_mem.mp (List.all_eq_true.mp hmap y hy))
    have r : (k < 233 ∧ i < k) ∨ (233 ≤ k ∧ k < 399) := of_decide_eq_true range
    rcases r with ⟨ks,ki⟩|⟨ka,kb⟩
    · apply ih k (by omega) ks s _ w' d' ct sh' side
      simpa [dest,k,ks] using destSub
    · have notlt : ¬ idx c < 233 := by change ¬ k < 233; omega
      apply ban (k-233) (by omega) s _ w' d' sh' side
      simpa [dest,notlt,k] using destSub

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem allSeven (all : ∀ i, i < 233 → rowOK i = true)
    (ban : ∀ b, b < 166 → Banned (archived b))
    (s : Fin 52 → Bool) (q : Fin 52 → Word 6)
    (g : Good (fun i => (s i,q i))) (ct : jumps (List.ofFn s)=7) (side : s 0 ≠ s 51) : False := by
  obtain ⟨w,d,sh⟩ := projected s q g ct
  obtain ⟨x,hx,_⟩ := extra sh [] (by decide)
  let idp : Nat := 44790
  have hid : ∀ i : Fin 6, rfun idp i = i := by decide
  have back : ∀ i : Fin 6, rfun idp (rfun idp i)=i := by simp [hid]
  obtain ⟨w',d',sh',hm⟩ := moveSheet sh ct idp idp x back back [x] (by simpa)
  have eq : image idp x x = 0 := by
    unfold image
    simp only [hid]
    have f : (fun j : Fin 6 => x.testBit j.val != x.testBit j.val) = (fun _ : Fin 6 => false) := by
      funext j; cases x.testBit j.val <;> rfl
    rw [f]; decide
  have h0 : 0 ∈ d' := hm (by simp [eq])
  apply noStep all ban 233 0 (by decide) (by decide) s _ w' d' ct sh' side
  intro a ha
  have h : state 0 = [0] := rfl
  rw [h] at ha
  simpa using (List.mem_singleton.mp ha ▸ h0 : a ∈ d')
end SevenCover
namespace Wedge
def swapA (a i : Fin 7) := if i = 0 then a else if i = a then 0 else i
theorem twice : ∀ a i, swapA a (swapA a i) = i := by decide
def slice7 (p : Fin 52 → Word 7) (a : Fin 7) : Path :=
  fun i => (p i a, fun j => p i (swapA a j.succ))

theorem apart (a : Fin 7) (i : Fin 6) : swapA a i.succ ≠ a := by
  have h : ∀ a : Fin 7, ∀ i : Fin 6, swapA a i.succ ≠ a := by decide
  exact h a i

theorem allCoordinates (a : Fin 7) (x y : Word 7) (e : x a = y a)
    (r : ∀ i : Fin 6, x (swapA a i.succ) = y (swapA a i.succ)) : x = y := by
  funext i
  rw [←twice a i]
  exact Fin.cases (by simpa [swapA] using e) r (swapA a i)

theorem sliceEdge (x y : Word 7) (a : Fin 7) :
    ((x a = y a ∧ wordAdj (fun i : Fin 6 => x (swapA a i.succ)) (fun i => y (swapA a i.succ))) ∨
      (x a ≠ y a ∧ (fun i : Fin 6 => x (swapA a i.succ)) = (fun i => y (swapA a i.succ)))) ↔ wordAdj x y := by
  have inj : Function.Injective (swapA a) := fun i j e =>
    (twice a i).symm.trans ((congrArg (swapA a) e).trans (twice a j))
  constructor
  · rintro (⟨e,i,n,r⟩|⟨n,r⟩)
    · refine ⟨swapA a i.succ,n,?_⟩
      intro j
      rw [←twice a j]
      generalize swapA a j = k
      cases k using Fin.cases with
      | zero => intro _; simpa [swapA] using e
      | succ u => exact fun ne => r u (fun eq => ne (by rw [eq]))
    · refine ⟨a,n,?_⟩
      intro j
      rw [←twice a j]
      generalize swapA a j = k
      cases k using Fin.cases with
      | zero => simp [swapA]
      | succ u => exact fun _ => congrFun r u
  · rintro ⟨j,n,r⟩
    by_cases e : j = a
    · subst j; exact .inr ⟨n,funext fun i => r _ (apart a i)⟩
    refine .inl ⟨r a (Ne.symm e),?_⟩
    have q : ∃ i : Fin 6, swapA a i.succ = j := by
      have h := twice a j
      generalize swapA a j = k at h
      cases k using Fin.cases with
      | zero => exact False.elim (e (by simpa [swapA] using h.symm))
      | succ u => exact ⟨u,h⟩
    obtain ⟨i,rfl⟩ := q
    exact ⟨i,n,fun u h => r _ (fun eq => h (by simpa using inj eq))⟩

theorem walk7 (p : Fin 52 → Word 7) (inj : Function.Injective p)
    (rel : ∀ i j, wordAdj (p i) (p j) ↔ i.val+1=j.val ∨ j.val+1=i.val)
    (a : Fin 7) : Good (slice7 p a) := by
  constructor
  · intro i j e
    exact inj (allCoordinates a _ _ (congrArg Prod.fst e) (fun u => congrFun (congrArg Prod.snd e) u))
  exact fun i j => (sliceEdge (p i) (p j) a).trans (rel i j)

theorem steps7 (n : Nat) (p : Fin (n+1) → Word 7) (a : Fin 7) :
    (List.ofFn fun i : Fin n => (p i.castSucc,p i.succ)).countP (fun t => t.1 a != t.2 a) =
      changes (p 0 a) (List.ofFn fun i : Fin n => p i.succ a) := by
  induction n with
  | zero => simp [changes]
  | succ n ih =>
    rw [List.ofFn_succ,List.ofFn_succ,List.countP_cons,changes]
    have h := ih (fun i => p i.succ)
    simp only [Fin.succ_castSucc,Fin.castSucc_zero] at h ⊢
    rw [h]
    have ar (x y : Bool) (r : Nat) : r + (if (x != y) then 1 else 0) = (if x = y then 0 else 1) + r := by cases x <;> cases y <;> simp [Nat.add_comm]
    exact ar _ _ _
end Wedge

namespace SevenCover
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem checked0 : ∀ j : Fin 4, rowOK (0+j.val) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem checked1 : ∀ j : Fin 4, rowOK (4+j.val) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem checked2 : ∀ j : Fin 4, rowOK (8+j.val) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem checked3 : ∀ j : Fin 4, rowOK (12+j.val) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem checked4 : ∀ j : Fin 4, rowOK (16+j.val) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem checked5 : ∀ j : Fin 4, rowOK (20+j.val) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem checked6 : ∀ j : Fin 4, rowOK (24+j.val) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem checked7 : ∀ j : Fin 4, rowOK (28+j.val) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem checked8 : ∀ j : Fin 4, rowOK (32+j.val) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem directRow36 : rowOK 36 = true := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem directRow37 : rowOK 37 = true := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem directRow38 : rowOK 38 = true := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem directRow39 : rowOK 39 = true := rfl
theorem checked9 : ∀ j : Fin 4, rowOK (36+j.val) = true := by
  intro j
  have cases : j.val=0 ∨ j.val=1 ∨ j.val=2 ∨ j.val=3 := by have h:=j.isLt; omega
  rcases cases with h|h|h|h
  · simpa only [h] using directRow36
  · simpa only [h] using directRow37
  · simpa only [h] using directRow38
  · simpa only [h] using directRow39
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem checked10 : ∀ j : Fin 4, rowOK (40+j.val) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem checked11 : ∀ j : Fin 4, rowOK (44+j.val) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem checked12 : ∀ j : Fin 4, rowOK (48+j.val) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem checked13 : ∀ j : Fin 4, rowOK (52+j.val) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem checked14 : ∀ j : Fin 4, rowOK (56+j.val) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem checked15 : ∀ j : Fin 4, rowOK (60+j.val) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem checked16 : ∀ j : Fin 4, rowOK (64+j.val) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem checked17 : ∀ j : Fin 4, rowOK (68+j.val) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem checked18 : ∀ j : Fin 4, rowOK (72+j.val) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem checked19 : ∀ j : Fin 4, rowOK (76+j.val) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem checked20 : ∀ j : Fin 4, rowOK (80+j.val) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem checked21 : ∀ j : Fin 4, rowOK (84+j.val) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem checked22 : ∀ j : Fin 4, rowOK (88+j.val) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem checked23 : ∀ j : Fin 4, rowOK (92+j.val) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem checked24 : ∀ j : Fin 4, rowOK (96+j.val) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem checked25 : ∀ j : Fin 4, rowOK (100+j.val) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem checked26 : ∀ j : Fin 4, rowOK (104+j.val) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem checked27 : ∀ j : Fin 4, rowOK (108+j.val) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem checked28 : ∀ j : Fin 4, rowOK (112+j.val) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem checked29 : ∀ j : Fin 4, rowOK (116+j.val) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem checked30 : ∀ j : Fin 4, rowOK (120+j.val) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem checked31 : ∀ j : Fin 4, rowOK (124+j.val) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem checked32 : ∀ j : Fin 4, rowOK (128+j.val) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem checked33 : ∀ j : Fin 4, rowOK (132+j.val) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem checked34 : ∀ j : Fin 4, rowOK (136+j.val) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem checked35 : ∀ j : Fin 4, rowOK (140+j.val) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem checked36 : ∀ j : Fin 4, rowOK (144+j.val) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem checked37 : ∀ j : Fin 4, rowOK (148+j.val) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem checked38 : ∀ j : Fin 4, rowOK (152+j.val) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem checked39 : ∀ j : Fin 4, rowOK (156+j.val) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem checked40 : ∀ j : Fin 4, rowOK (160+j.val) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem checked41 : ∀ j : Fin 4, rowOK (164+j.val) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem checked42 : ∀ j : Fin 4, rowOK (168+j.val) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem checked43 : ∀ j : Fin 4, rowOK (172+j.val) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem checked44 : ∀ j : Fin 4, rowOK (176+j.val) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem checked45 : ∀ j : Fin 4, rowOK (180+j.val) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem checked46 : ∀ j : Fin 4, rowOK (184+j.val) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem checked47 : ∀ j : Fin 4, rowOK (188+j.val) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem checked48 : ∀ j : Fin 4, rowOK (192+j.val) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem checked49 : ∀ j : Fin 4, rowOK (196+j.val) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem checked50 : ∀ j : Fin 4, rowOK (200+j.val) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem checked51 : ∀ j : Fin 4, rowOK (204+j.val) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem checked52 : ∀ j : Fin 4, rowOK (208+j.val) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem checked53 : ∀ j : Fin 4, rowOK (212+j.val) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem checked54 : ∀ j : Fin 4, rowOK (216+j.val) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem checked55 : ∀ j : Fin 4, rowOK (220+j.val) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem checked56 : ∀ j : Fin 4, rowOK (224+j.val) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem checked57 : ∀ j : Fin 4, rowOK (228+j.val) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem endRow : rowOK 232 = true := rfl
theorem checked58 : ∀ j : Fin 1, rowOK (232+j.val) = true := by
  intro j
  have zero : j.val = 0 := by have h := j.isLt; omega
  simpa only [zero,Nat.add_zero] using endRow
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem allRows : ∀ i, i < 233 → rowOK i = true := by
  intro i hi
  by_cases q29 : i < 116
  ·
    by_cases q14 : i < 56
    ·
      by_cases q7 : i < 28
      ·
        by_cases q3 : i < 12
        ·
          by_cases q1 : i < 4
          ·
            let j : Fin 4 := ⟨i-0, by omega⟩
            have eq : 0+j.val=i := by dsimp [j]; omega
            simpa only [eq] using checked0 j
          ·
            by_cases q2 : i < 8
            ·
              let j : Fin 4 := ⟨i-4, by omega⟩
              have eq : 4+j.val=i := by dsimp [j]; omega
              simpa only [eq] using checked1 j
            ·
              let j : Fin 4 := ⟨i-8, by omega⟩
              have eq : 8+j.val=i := by dsimp [j]; omega
              simpa only [eq] using checked2 j
        ·
          by_cases q5 : i < 20
          ·
            by_cases q4 : i < 16
            ·
              let j : Fin 4 := ⟨i-12, by omega⟩
              have eq : 12+j.val=i := by dsimp [j]; omega
              simpa only [eq] using checked3 j
            ·
              let j : Fin 4 := ⟨i-16, by omega⟩
              have eq : 16+j.val=i := by dsimp [j]; omega
              simpa only [eq] using checked4 j
          ·
            by_cases q6 : i < 24
            ·
              let j : Fin 4 := ⟨i-20, by omega⟩
              have eq : 20+j.val=i := by dsimp [j]; omega
              simpa only [eq] using checked5 j
            ·
              let j : Fin 4 := ⟨i-24, by omega⟩
              have eq : 24+j.val=i := by dsimp [j]; omega
              simpa only [eq] using checked6 j
      ·
        by_cases q10 : i < 40
        ·
          by_cases q8 : i < 32
          ·
            let j : Fin 4 := ⟨i-28, by omega⟩
            have eq : 28+j.val=i := by dsimp [j]; omega
            simpa only [eq] using checked7 j
          ·
            by_cases q9 : i < 36
            ·
              let j : Fin 4 := ⟨i-32, by omega⟩
              have eq : 32+j.val=i := by dsimp [j]; omega
              simpa only [eq] using checked8 j
            ·
              let j : Fin 4 := ⟨i-36, by omega⟩
              have eq : 36+j.val=i := by dsimp [j]; omega
              simpa only [eq] using checked9 j
        ·
          by_cases q12 : i < 48
          ·
            by_cases q11 : i < 44
            ·
              let j : Fin 4 := ⟨i-40, by omega⟩
              have eq : 40+j.val=i := by dsimp [j]; omega
              simpa only [eq] using checked10 j
            ·
              let j : Fin 4 := ⟨i-44, by omega⟩
              have eq : 44+j.val=i := by dsimp [j]; omega
              simpa only [eq] using checked11 j
          ·
            by_cases q13 : i < 52
            ·
              let j : Fin 4 := ⟨i-48, by omega⟩
              have eq : 48+j.val=i := by dsimp [j]; omega
              simpa only [eq] using checked12 j
            ·
              let j : Fin 4 := ⟨i-52, by omega⟩
              have eq : 52+j.val=i := by dsimp [j]; omega
              simpa only [eq] using checked13 j
    ·
      by_cases q21 : i < 84
      ·
        by_cases q17 : i < 68
        ·
          by_cases q15 : i < 60
          ·
            let j : Fin 4 := ⟨i-56, by omega⟩
            have eq : 56+j.val=i := by dsimp [j]; omega
            simpa only [eq] using checked14 j
          ·
            by_cases q16 : i < 64
            ·
              let j : Fin 4 := ⟨i-60, by omega⟩
              have eq : 60+j.val=i := by dsimp [j]; omega
              simpa only [eq] using checked15 j
            ·
              let j : Fin 4 := ⟨i-64, by omega⟩
              have eq : 64+j.val=i := by dsimp [j]; omega
              simpa only [eq] using checked16 j
        ·
          by_cases q19 : i < 76
          ·
            by_cases q18 : i < 72
            ·
              let j : Fin 4 := ⟨i-68, by omega⟩
              have eq : 68+j.val=i := by dsimp [j]; omega
              simpa only [eq] using checked17 j
            ·
              let j : Fin 4 := ⟨i-72, by omega⟩
              have eq : 72+j.val=i := by dsimp [j]; omega
              simpa only [eq] using checked18 j
          ·
            by_cases q20 : i < 80
            ·
              let j : Fin 4 := ⟨i-76, by omega⟩
              have eq : 76+j.val=i := by dsimp [j]; omega
              simpa only [eq] using checked19 j
            ·
              let j : Fin 4 := ⟨i-80, by omega⟩
              have eq : 80+j.val=i := by dsimp [j]; omega
              simpa only [eq] using checked20 j
      ·
        by_cases q25 : i < 100
        ·
          by_cases q23 : i < 92
          ·
            by_cases q22 : i < 88
            ·
              let j : Fin 4 := ⟨i-84, by omega⟩
              have eq : 84+j.val=i := by dsimp [j]; omega
              simpa only [eq] using checked21 j
            ·
              let j : Fin 4 := ⟨i-88, by omega⟩
              have eq : 88+j.val=i := by dsimp [j]; omega
              simpa only [eq] using checked22 j
          ·
            by_cases q24 : i < 96
            ·
              let j : Fin 4 := ⟨i-92, by omega⟩
              have eq : 92+j.val=i := by dsimp [j]; omega
              simpa only [eq] using checked23 j
            ·
              let j : Fin 4 := ⟨i-96, by omega⟩
              have eq : 96+j.val=i := by dsimp [j]; omega
              simpa only [eq] using checked24 j
        ·
          by_cases q27 : i < 108
          ·
            by_cases q26 : i < 104
            ·
              let j : Fin 4 := ⟨i-100, by omega⟩
              have eq : 100+j.val=i := by dsimp [j]; omega
              simpa only [eq] using checked25 j
            ·
              let j : Fin 4 := ⟨i-104, by omega⟩
              have eq : 104+j.val=i := by dsimp [j]; omega
              simpa only [eq] using checked26 j
          ·
            by_cases q28 : i < 112
            ·
              let j : Fin 4 := ⟨i-108, by omega⟩
              have eq : 108+j.val=i := by dsimp [j]; omega
              simpa only [eq] using checked27 j
            ·
              let j : Fin 4 := ⟨i-112, by omega⟩
              have eq : 112+j.val=i := by dsimp [j]; omega
              simpa only [eq] using checked28 j
  ·
    by_cases q44 : i < 176
    ·
      by_cases q36 : i < 144
      ·
        by_cases q32 : i < 128
        ·
          by_cases q30 : i < 120
          ·
            let j : Fin 4 := ⟨i-116, by omega⟩
            have eq : 116+j.val=i := by dsimp [j]; omega
            simpa only [eq] using checked29 j
          ·
            by_cases q31 : i < 124
            ·
              let j : Fin 4 := ⟨i-120, by omega⟩
              have eq : 120+j.val=i := by dsimp [j]; omega
              simpa only [eq] using checked30 j
            ·
              let j : Fin 4 := ⟨i-124, by omega⟩
              have eq : 124+j.val=i := by dsimp [j]; omega
              simpa only [eq] using checked31 j
        ·
          by_cases q34 : i < 136
          ·
            by_cases q33 : i < 132
            ·
              let j : Fin 4 := ⟨i-128, by omega⟩
              have eq : 128+j.val=i := by dsimp [j]; omega
              simpa only [eq] using checked32 j
            ·
              let j : Fin 4 := ⟨i-132, by omega⟩
              have eq : 132+j.val=i := by dsimp [j]; omega
              simpa only [eq] using checked33 j
          ·
            by_cases q35 : i < 140
            ·
              let j : Fin 4 := ⟨i-136, by omega⟩
              have eq : 136+j.val=i := by dsimp [j]; omega
              simpa only [eq] using checked34 j
            ·
              let j : Fin 4 := ⟨i-140, by omega⟩
              have eq : 140+j.val=i := by dsimp [j]; omega
              simpa only [eq] using checked35 j
      ·
        by_cases q40 : i < 160
        ·
          by_cases q38 : i < 152
          ·
            by_cases q37 : i < 148
            ·
              let j : Fin 4 := ⟨i-144, by omega⟩
              have eq : 144+j.val=i := by dsimp [j]; omega
              simpa only [eq] using checked36 j
            ·
              let j : Fin 4 := ⟨i-148, by omega⟩
              have eq : 148+j.val=i := by dsimp [j]; omega
              simpa only [eq] using checked37 j
          ·
            by_cases q39 : i < 156
            ·
              let j : Fin 4 := ⟨i-152, by omega⟩
              have eq : 152+j.val=i := by dsimp [j]; omega
              simpa only [eq] using checked38 j
            ·
              let j : Fin 4 := ⟨i-156, by omega⟩
              have eq : 156+j.val=i := by dsimp [j]; omega
              simpa only [eq] using checked39 j
        ·
          by_cases q42 : i < 168
          ·
            by_cases q41 : i < 164
            ·
              let j : Fin 4 := ⟨i-160, by omega⟩
              have eq : 160+j.val=i := by dsimp [j]; omega
              simpa only [eq] using checked40 j
            ·
              let j : Fin 4 := ⟨i-164, by omega⟩
              have eq : 164+j.val=i := by dsimp [j]; omega
              simpa only [eq] using checked41 j
          ·
            by_cases q43 : i < 172
            ·
              let j : Fin 4 := ⟨i-168, by omega⟩
              have eq : 168+j.val=i := by dsimp [j]; omega
              simpa only [eq] using checked42 j
            ·
              let j : Fin 4 := ⟨i-172, by omega⟩
              have eq : 172+j.val=i := by dsimp [j]; omega
              simpa only [eq] using checked43 j
    ·
      by_cases q51 : i < 204
      ·
        by_cases q47 : i < 188
        ·
          by_cases q45 : i < 180
          ·
            let j : Fin 4 := ⟨i-176, by omega⟩
            have eq : 176+j.val=i := by dsimp [j]; omega
            simpa only [eq] using checked44 j
          ·
            by_cases q46 : i < 184
            ·
              let j : Fin 4 := ⟨i-180, by omega⟩
              have eq : 180+j.val=i := by dsimp [j]; omega
              simpa only [eq] using checked45 j
            ·
              let j : Fin 4 := ⟨i-184, by omega⟩
              have eq : 184+j.val=i := by dsimp [j]; omega
              simpa only [eq] using checked46 j
        ·
          by_cases q49 : i < 196
          ·
            by_cases q48 : i < 192
            ·
              let j : Fin 4 := ⟨i-188, by omega⟩
              have eq : 188+j.val=i := by dsimp [j]; omega
              simpa only [eq] using checked47 j
            ·
              let j : Fin 4 := ⟨i-192, by omega⟩
              have eq : 192+j.val=i := by dsimp [j]; omega
              simpa only [eq] using checked48 j
          ·
            by_cases q50 : i < 200
            ·
              let j : Fin 4 := ⟨i-196, by omega⟩
              have eq : 196+j.val=i := by dsimp [j]; omega
              simpa only [eq] using checked49 j
            ·
              let j : Fin 4 := ⟨i-200, by omega⟩
              have eq : 200+j.val=i := by dsimp [j]; omega
              simpa only [eq] using checked50 j
      ·
        by_cases q55 : i < 220
        ·
          by_cases q53 : i < 212
          ·
            by_cases q52 : i < 208
            ·
              let j : Fin 4 := ⟨i-204, by omega⟩
              have eq : 204+j.val=i := by dsimp [j]; omega
              simpa only [eq] using checked51 j
            ·
              let j : Fin 4 := ⟨i-208, by omega⟩
              have eq : 208+j.val=i := by dsimp [j]; omega
              simpa only [eq] using checked52 j
          ·
            by_cases q54 : i < 216
            ·
              let j : Fin 4 := ⟨i-212, by omega⟩
              have eq : 212+j.val=i := by dsimp [j]; omega
              simpa only [eq] using checked53 j
            ·
              let j : Fin 4 := ⟨i-216, by omega⟩
              have eq : 216+j.val=i := by dsimp [j]; omega
              simpa only [eq] using checked54 j
        ·
          by_cases q57 : i < 228
          ·
            by_cases q56 : i < 224
            ·
              let j : Fin 4 := ⟨i-220, by omega⟩
              have eq : 220+j.val=i := by dsimp [j]; omega
              simpa only [eq] using checked55 j
            ·
              let j : Fin 4 := ⟨i-224, by omega⟩
              have eq : 224+j.val=i := by dsimp [j]; omega
              simpa only [eq] using checked56 j
          ·
            by_cases q58 : i < 232
            ·
              let j : Fin 4 := ⟨i-228, by omega⟩
              have eq : 228+j.val=i := by dsimp [j]; omega
              simpa only [eq] using checked57 j
            ·
              let j : Fin 1 := ⟨i-232, by omega⟩
              have eq : 232+j.val=i := by dsimp [j]; omega
              simpa only [eq] using checked58 j
end SevenCover
namespace SevenCover
def groups : List (List Nat × List Nat) := [([0,24,40,48,7],[590,593,595,598,607,631,633,635,638,717,723,725,735,759,761,763,764,2031,3710]),([0,24,40,48,9],[913,915,918,1121,1123,1237,1238,1251,1253,1254,1446]),([0,24,40,48,11],[846,851,1251]),([0,36,40,48,7],[717,723,725,735,737,739,751,759,846,853,854,857,860,863,865,867,1631,1633,1634,1823,2017,2019,2043,2146,2299]),([0,36,40,48,13],[917,924,927,1369,1372,1375,1377,1436,1439,1823,2017]),([0,36,40,48,33],[2018]),([0,20,40,48,7],[716,717,723,729,735,759,764,793,799,803,805,815,827,828,829,846,851,857,863,867,869,870,879,887,892,893,1241,1247,1251,1253,1263,1271,1275,1631,1660,2019,2021,2031,2039,2043,2045,2277,2287,2295,2406,2415,2423,2428,2429,3063,3068,3069]),([0,20,40,48,13],[921,927,956,957,1241,1247,1626,1631,1637,1647,1660,1661,1695,1724,2031,2045,2046]),([0,20,40,48,19],[1626,1631,1635,2019,2031]),([0,20,40,48,25],[794,805,806,828,1695,2031]),([0,60,12,48,7],[723,725,759,1237,1241,1247,1263,1366,1369,1381,1382,1399]),([0,60,12,48,21],[1433,1637])]
def archiveList : List (List Nat) := [[6,40,48],[0,3,63]] ++
  groups.flatMap (fun (b,cs) => cs.map (fun k => b ++ [k/64,k%64]))
end SevenCover
namespace SevenCover
open Wedge
abbrev Z := Fin 52 → Bool × Fin 64
def ZRel (z : Z) : Prop :=
  ∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
  ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val
def ZDouble (z : Z) (x : Nat) : Prop :=
  ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1
def ZSeen (z : Z) (x b : Nat) : Prop :=
  ∃ i, (z i).2.val=x ∧ (if (z i).1=(z 0).1 then 0 else 1)=b
def ZOrient (z : Z) : Prop :=
  ∀ x ∈ [1,2,4,8,16,32], ZSeen z x 1 → ∃ y ∈ [1,2,4,8,16,32], y<x ∧ ZSeen z y 0
def ExactBan (ps : List Nat) : Prop :=
  ∀ z : Z, Function.Injective z → ZRel z → (z 0).1 ≠ (z 51).1 →
    ∀ l : List Nat, ((List.range 64).filter fun x => !l.contains x).length=19 →
    (∀ x,x ∈ l ↔ ∃ i,(z i).2.val=x) →
    (∀ x,x ∈ ps ↔ ZDouble z x) →
    ZOrient z → False
def TripleBan (ps : List Nat) : Prop :=
  ∀ z : Z, Function.Injective z → ZRel z → (z 0).1 ≠ (z 51).1 →
    ∀ l : List Nat, ((List.range 64).filter fun x => !l.contains x).length=19 →
    (∀ x,x ∈ l ↔ ∃ i,(z i).2.val=x) →
    (∀ x ∈ ps, ZDouble z x) → False

theorem packedPath {s : Fin 52 → Bool} {q : Fin 52 → Word 6} {w d : List Nat}
    (h : Sheet (fun i => (s i,q i)) 7 w d) :
    let z : Z := fun i => (s i,⟨pack (q i),pack_lt _⟩)
    Function.Injective z ∧ ZRel z ∧
      ((List.range 64).filter fun x => !w.contains x).length=19 ∧
      (∀ x,x ∈ w ↔ ∃ i,(z i).2.val=x) ∧
      (∀ x,x ∈ d ↔ ZDouble z x) := by
  intro z
  refine ⟨?_,?_,h.capacity.1,h.seen,h.ports⟩
  · intro i j e
    have es : s i = s j := congrArg (fun a : Bool × Fin 64 => a.1) e
    have ec : pack (q i) = pack (q j) := congrArg (fun a : Bool × Fin 64 => a.2.val) e
    exact h.good.1 (Prod.ext es (pack_injective ec))
  · intro i j
    change ((s i=s j ∧ adjacent (pack (q i)) (pack (q j))) ∨
      (s i≠s j ∧ (⟨pack (q i),pack_lt _⟩ : Fin 64) = ⟨pack (q j),pack_lt _⟩)) ↔ _
    rw [adj_pack,Fin.ext_iff]
    have e : pack (q i)=pack (q j) ↔ q i=q j := ⟨fun e => pack_injective e,congrArg pack⟩
    rw [e]
    exact h.good.2 i j

def back (i : Fin 52) : Fin 52 := ⟨51-i.val,by omega⟩
theorem bb (i : Fin 52) : back (back i) = i := by
  unfold back; apply Fin.ext; simp; omega
def reverseZ (z : Z) : Z := fun i => z (back i)
theorem revInj {z : Z} (h : Function.Injective z) : Function.Injective (reverseZ z) := by
  intro i j eq
  have a := h eq
  simpa [bb] using congrArg back a
theorem revRel {z : Z} (h : ZRel z) : ZRel (reverseZ z) := by
  intro i j
  change ((z (back i)).1=(z (back j)).1 ∧ [1,2,4,8,16,32].contains ((z (back i)).2.val ^^^ (z (back j)).2.val)) ∨
    ((z (back i)).1≠(z (back j)).1 ∧ (z (back i)).2=(z (back j)).2) ↔ _
  rw [h]
  unfold back
  simp only
  omega
theorem revD {z : Z} {x : Nat} (h : ZDouble z x) : ZDouble (reverseZ z) x := by
  obtain ⟨i,j,u,a,b,c⟩ := h
  exact ⟨back j,back i,by unfold back; simp only; omega,
    by unfold reverseZ; rw [bb]; exact b,
    by unfold reverseZ; rw [bb]; exact a,
    by unfold reverseZ; rw [bb,bb]; exact Ne.symm c⟩
theorem revD_iff (z : Z) (x : Nat) : ZDouble (reverseZ z) x ↔ ZDouble z x := by
  have e : reverseZ (reverseZ z)=z := by funext i; simp [reverseZ,bb]
  exact ⟨fun h => e ▸ revD h,revD⟩
theorem revSeen_iff (z : Z) (x : Nat) : (∃ i, (reverseZ z i).2.val=x) ↔ (∃ i, (z i).2.val=x) := by
  constructor
  · rintro ⟨i,e⟩; exact ⟨back i,e⟩
  · rintro ⟨i,e⟩; exact ⟨back i,by simpa [reverseZ,bb] using e⟩
theorem revSide {z : Z} (side : (z 0).1 ≠ (z 51).1) :
    (reverseZ z 0).1 ≠ (reverseZ z 51).1 := by
  change (z 51).1 ≠ (z 0).1
  exact side.symm
theorem swapLayer {z : Z} (side : (z 0).1 ≠ (z 51).1) (i : Fin 52) :
    (if (reverseZ z (back i)).1=(reverseZ z 0).1 then 0 else 1) +
    (if (z i).1=(z 0).1 then 0 else 1) = (1:Nat) := by
  unfold reverseZ
  rw [bb,show back 0 = 51 by rfl]
  cases e : (z 0).1 <;> cases f : (z 51).1 <;> cases g : (z i).1 <;> simp_all

theorem twoLayers {z : Z} (rel : ZRel z) {x : Nat} (a : ZSeen z x 0) (b : ZSeen z x 1) : ZDouble z x := by
  obtain ⟨i,ci,li⟩ := a
  obtain ⟨j,cj,lj⟩ := b
  have ne : (z i).1 ≠ (z j).1 := by intro eq; rw [eq] at li; omega
  have e : (z i).2=(z j).2 := Fin.ext (ci.trans cj.symm)
  rcases (rel i j).mp (Or.inr ⟨ne,e⟩) with k|k
  · exact ⟨i,j,k,ci,cj,ne⟩
  · exact ⟨j,i,k,cj,ci,ne.symm⟩

theorem orientExists {z : Z} (rel : ZRel z) (side : (z 0).1 ≠ (z 51).1)
    (noTwo : ∀ x ∈ [1,2,4,8,16,32], ¬ ZDouble z x) :
    ZOrient z ∨ ZOrient (reverseZ z) := by
  by_cases h : ZOrient z
  · exact Or.inl h
  right
  unfold ZOrient at h
  obtain ⟨x,h⟩ := Classical.not_forall.mp h
  obtain ⟨hx,h⟩ := Classical.not_imp.mp h
  obtain ⟨v,no⟩ := Classical.not_imp.mp h
  intro y hy py
  have yzero : ZSeen z y 0 := by
    obtain ⟨i,ci,li⟩ := py
    have t := swapLayer side (back i)
    rw [bb] at t
    exact ⟨back i,ci,by omega⟩
  have lt : x < y := by
    rcases Nat.lt_trichotomy x y with lt|eq|gt
    · exact lt
    · subst y; exact False.elim (noTwo _ hx (twoLayers rel yzero v))
    · exact False.elim (no ⟨y,hy,gt,yzero⟩)
  obtain ⟨i,ci,li⟩ := v
  have t := swapLayer side i
  exact ⟨x,hx,lt,back i,by simpa [reverseZ,bb] using ci,by omega⟩

theorem exactToBanned (ps : List Nat) (nd : ps.Nodup) (sz : ps.length=7)
    (has0 : 0 ∈ ps) (ban : ExactBan ps) : Banned ps := by
  intro s q w d sh side sub
  let z : Z := fun i => (s i,⟨pack (q i),pack_lt _⟩)
  obtain ⟨inj,rel,holes,seen,dbl⟩ := packedPath sh
  change Function.Injective z at inj
  change ZRel z at rel
  have eq : ps.Perm d := by
    apply List.perm_ext_iff_of_nodup nd sh.distinct |>.mpr
    intro x
    constructor
    · exact fun h => sub h
    · intro hx
      by_cases m : x ∈ ps
      · exact m
      have sub' : ps ⊆ d.erase x := by
        intro y hy
        exact (List.mem_erase_of_ne (a:=y) (b:=x) (fun e => m (e ▸ hy))).mpr (sub hy)
      have le := nd.length_le_of_subset sub'
      rw [List.length_erase_of_mem hx,sh.size,sz] at le
      omega
  have ports (x : Nat) : x ∈ ps ↔ ZDouble z x :=
    (eq.mem_iff).trans (dbl x)
  have no (x : Nat) (hx : x ∈ [1,2,4,8,16,32]) : ¬ ZDouble z x := by
    intro xport
    have test : adjacent 0 x = true := by
      simp [adjacent,Nat.zero_xor,List.contains_iff_mem,hx]
    have bad := noAdjacent sh (sub has0) ((dbl x).mpr xport)
    rw [test] at bad
    contradiction
  rcases orientExists rel side no with ori|ori
  · exact ban z inj rel side w holes seen ports ori
  · apply ban (reverseZ z) (revInj inj) (revRel rel) (revSide side) w holes
    · intro x; exact (seen x).trans (revSeen_iff z x).symm
    · intro x; exact (ports x).trans (revD_iff z x).symm
    · exact ori

theorem tripleToBanned (ps : List Nat) (ban : TripleBan ps) : Banned ps := by
  intro s q w d sh side sub
  let z : Z := fun i => (s i,⟨pack (q i),pack_lt _⟩)
  obtain ⟨inj,rel,holes,seen,dbl⟩ := packedPath sh
  exact ban z inj rel side w holes seen (fun x hx => (dbl x).mp (sub hx))

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem archiveValid (i : Fin 166) (h : 2 ≤ i.val) :
    (archived i.val).Nodup ∧ (archived i.val).length=7 ∧ 0∈archived i.val := by
  have a : ∀ i : Fin 166, 2 ≤ i.val →
      (archived i.val).Nodup ∧ (archived i.val).length=7 ∧ 0∈archived i.val := by decide +kernel
  exact a i h

theorem archiveBan (trip : ∀ i, i < 2 → TripleBan (archived i))
    (seven : ∀ i, 2 ≤ i → i < 166 → ExactBan (archived i)) :
    ∀ i, i < 166 → Banned (archived i) := by
  intro i hi
  by_cases small : i<2
  · exact tripleToBanned _ (trip i small)
  · obtain ⟨nd,sz,has0⟩ := archiveValid ⟨i,hi⟩ (by change 2 ≤ i; omega)
    exact exactToBanned _ nd sz has0 (seven i (by omega) hi)

end SevenCover
namespace SevenCover
def fullSeven : List (List Nat) :=
  groups.flatMap (fun (b,cs) => cs.map (fun k => b ++ [k/64,k%64]))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem archiveListEq : archiveData.toList = [[6,40,48],[0,3,63]] ++ fullSeven := by decide +kernel
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem archiveGroup (i : Nat) (lo : 2 ≤ i) (hi : i < 166) :
    ∃ b cs, (b,cs) ∈ groups ∧ ∃ k ∈ cs, archived i = b ++ [k/64,k%64] := by
  let j := i-2
  have h : fullSeven.length = 164 := by decide
  have lt : j < fullSeven.length := by omega
  have eq : archived i = fullSeven[j] := by
    unfold archived
    rw [← Array.getElem?_toList,archiveListEq]
    have il : i < ([[6,40,48],[0,3,63]] ++ fullSeven).length := by
      simp only [List.length_append,List.length_cons,List.length_nil,h]; omega
    rw [List.getElem?_eq_getElem il,Option.getD_some,List.getElem_append_right (by change 2 ≤ i; exact lo)]
    rfl
  have mem : fullSeven[j] ∈ fullSeven := List.getElem_mem lt
  unfold fullSeven at mem
  obtain ⟨⟨b,cs⟩,hb,m⟩ := List.mem_flatMap.mp mem
  obtain ⟨k,hk,e⟩ := List.mem_map.mp m
  exact ⟨b,cs,hb,k,hk,eq.trans e.symm⟩
end SevenCover
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem q7CoverageExactH3 : let g:List (List Nat × List Nat):=[([0,24,40,48,7],[590,593,595,598,607,631,633,635,638,717,723,725,735,759,761,763,764,2031,3710]),([0,24,40,48,9],[913,915,918,1121,1123,1237,1238,1251,1253,1254,1446]),([0,24,40,48,11],[846,851,1251]),([0,36,40,48,7],[717,723,725,735,737,739,751,759,846,853,854,857,860,863,865,867,1631,1633,1634,1823,2017,2019,2043,2146,2299]),([0,36,40,48,13],[917,924,927,1369,1372,1375,1377,1436,1439,1823,2017]),([0,36,40,48,33],[2018]),([0,20,40,48,7],[716,717,723,729,735,759,764,793,799,803,805,815,827,828,829,846,851,857,863,867,869,870,879,887,892,893,1241,1247,1251,1253,1263,1271,1275,1631,1660,2019,2021,2031,2039,2043,2045,2277,2287,2295,2406,2415,2423,2428,2429,3063,3068,3069]),([0,20,40,48,13],[921,927,956,957,1241,1247,1626,1631,1637,1647,1660,1661,1695,1724,2031,2045,2046]),([0,20,40,48,19],[1626,1631,1635,2019,2031]),([0,20,40,48,25],[794,805,806,828,1695,2031]),([0,60,12,48,7],[723,725,759,1237,1241,1247,1263,1366,1369,1381,1382,1399]),([0,60,12,48,21],[1433,1637])]
let P:=fun z:Fin 52→Bool × Fin 64 =>
Function.Injective z∧(∀ i j, ((z i).1=(z j).1∧[1,2,4,8,16,32].contains ((z i).2.val^^^(z j).2.val)) ∨
((z i).1≠(z j).1∧(z i).2=(z j).2)↔i.val+1=j.val∨j.val+1=i.val)∧(z 0).1≠(z 51).1
let W:=fun (z:Fin 52→Bool × Fin 64) (l:List Nat) =>
((List.range 64).filter fun x=>!l.contains x).length=19∧(∀ x,x∈l↔∃ i,(z i).2.val=x)
let D:=fun (z:Fin 52→Bool × Fin 64) x =>
∃ i j:Fin 52,i.val+1=j.val∧(z i).2.val=x∧(z j).2.val=x∧(z i).1≠(z j).1
let O:=fun z:Fin 52→Bool × Fin 64 =>
let s:=fun x (b:Nat)=>∃ i,(z i).2.val=x∧(if (z i).1=(z 0).1 then 0 else 1)=b
∀ x∈[1,2,4,8,16,32],s x 1→∃ y∈[1,2,4,8,16,32],y<x∧s y 0
∀ p:Fin 52→Fin 7→Bool, Function.Injective p→
(∀ i j,(∃ a,p i a≠p j a∧∀ b,b≠a→p i b=p j b)↔i.val+1=j.val∨j.val+1=i.val) →
(List.ofFn fun i:Fin 51=>(p i.castSucc,p i.succ)).countP (fun t=>t.1 0!=t.2 0)=7 →
p 0 0≠p 51 0→∃ q w d,P q∧W q w ∧
((d∈[[6,40,48],[0,3,63]]∧∀ x∈d,D q x) ∨
(∃ b cs,(b,cs)∈g∧∃ k∈cs,d=b++[k/64,k%64]∧(∀ x,x∈d↔D q x)∧O q)) := by
  intro g P W D O p inj rel count side
  let s := fun i => p i 0
  let q := fun i (j : Fin 6) => p i (Wedge.swapA 0 j.succ)
  have good : Wedge.Good (fun i => (s i,q i)) := Wedge.walk7 p inj rel 0
  rw [Wedge.steps7] at count
  have ce : Wedge.jumps (List.ofFn s)=7 := by
    rw [List.ofFn_succ,Wedge.jumps]
    exact count
  apply Classical.byContradiction
  intro no
  have trip : ∀ i, i < 2 → SevenCover.TripleBan (SevenCover.archived i) := by
    intro i small z inz rz sz w holes seen dbl
    have m : SevenCover.archived i ∈ [[6,40,48],[0,3,63]] := by
      have e : i=0 ∨ i=1 := by omega
      rcases e with rfl|rfl <;> decide
    exact no ⟨z,w,SevenCover.archived i,⟨inz,rz,sz⟩,⟨holes,seen⟩,Or.inl ⟨m,dbl⟩⟩
  have seven : ∀ i, 2 ≤ i → i < 166 → SevenCover.ExactBan (SevenCover.archived i) := by
    intro i lo hi z inz rz sz w holes seen dbl ori
    obtain ⟨b,cs,hb,k,hk,eq⟩ := SevenCover.archiveGroup i lo hi
    exact no ⟨z,w,SevenCover.archived i,⟨inz,rz,sz⟩,⟨holes,seen⟩,Or.inr ⟨b,cs,hb,k,hk,eq,dbl,ori⟩⟩
  have ban : ∀ i, i < 166 → SevenCover.Banned (SevenCover.archived i) :=
    SevenCover.archiveBan trip seven
  exact SevenCover.allSeven SevenCover.allRows ban s q good ce side

theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.H3 :=
  q7CoverageExactH3
