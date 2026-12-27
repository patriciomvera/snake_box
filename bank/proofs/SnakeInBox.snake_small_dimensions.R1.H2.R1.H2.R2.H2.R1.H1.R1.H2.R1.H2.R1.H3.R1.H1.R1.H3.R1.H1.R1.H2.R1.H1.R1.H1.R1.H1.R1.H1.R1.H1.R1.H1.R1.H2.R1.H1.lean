import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
import Mathlib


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
def pivot (x y : Nat) := ((x &&& (y >>> 1)) &&& ((2^562-1)/3)).log2 / 2
def combine (x y : Nat) := merge x y (pivot x y)
theorem sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) (b : Sat f y) : Sat f (combine x y) :=
  correct a b _
theorem refute {f : Nat → Bool} (h : Sat f 0) : False := by
  obtain ⟨i,a,_⟩ := h
  simp at a
end Replay
namespace Replay
inductive Store where
 | tip : Nat → Store
 | fork : Store → Store → Store
def get : Store → Nat → Nat
 | .tip v, _ => v
 | .fork a b, i => if i%2 = 0 then get a (i/2) else get b (i/2)
def put : Nat → Store → Nat → Nat → Store
 | 0,_,_,x => .tip x
 | n+1,.tip v,i,x => if i%2 = 0 then .fork (put n (.tip v) (i/2) x) (.tip v) else .fork (.tip v) (put n (.tip v) (i/2) x)
 | n+1,.fork a b,i,x => if i%2 = 0 then .fork (put n a (i/2) x) b else .fork a (put n b (i/2) x)
def Good (f : Nat → Bool) (s : Store) := ∀ i, Sat f (get s i)
theorem insert {f : Nat → Bool} (n : Nat) {s : Store} (h : Good f s) (i : Nat) {x : Nat} (a : Sat f x) :
    Good f (put n s i x) := by
  induction n generalizing s i with
  | zero => intro; exact a
  | succ n ih =>
    cases s with
    | tip v =>
      have t := ih h (i/2)
      intro k
      simp only [put]
      split <;> rw [get] <;> split <;> first | exact t (k/2) | exact h 0
    | fork l r =>
      have L : Good f l := by
        intro j
        simpa [get] using h (2*j)
      have R : Good f r := by
        intro j
        have e := h (2*j+1)
        simpa [get,show (2*j+1)%2=1 by omega, show (2*j+1)/2=j by omega] using e
      intro k
      simp only [put]
      split <;> rw [get] <;> split <;> first | exact ih L (i/2) (k/2) | exact ih R (i/2) (k/2) | exact L (k/2) | exact R (k/2)
def run : Nat → Store → Nat → Nat → Store
 | 0,s,_,_ => s
 | n+1,s,i,code => run n (put 15 s i (combine (get s (code%32768)) (get s ((code/32768)%32768)))) (i+1) (code/1073741824)
theorem safe {f : Nat → Bool} (n : Nat) {s : Store} (h : Good f s) (i code : Nat) :
    Good f (run n s i code) := by
  induction n generalizing s i code with
  | zero => exact h
  | succ n ih => exact ih (insert 15 h i (sound (h _) (h _))) _ _
end Replay
namespace Replay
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
theorem finish {s : Store} {f : Nat → Bool} (h : Good f s) {i : Nat} (e : get s i = 0) : False := by
  have v := h i
  rw [e] at v
  exact refute v
end Replay
namespace Replay
def readBits : Nat → Nat → Nat
 | 0,_ => 0
 | n+1,v => if v=0 then 0 else (2^(v%8192)) ||| readBits n (v/8192)
def val (a : Nat) := readBits 7128 (a/32768)
def fits (s : Store) (a : List Nat) := a.all fun n => get s (n%32768) == val n
def carry (s : Store) : List Nat → Store
 | [] => s
 | n::a => put 15 (carry s a) (n%32768) (val n)
theorem splice {f : Nat → Bool} {s : Store} (h : Good f s) {idx code n : Nat} {a : List Nat}
    (ok : fits (run n s idx code) a = true) : Good f (carry s a) := by
  have r := safe n h idx code
  unfold fits at ok
  induction a with
  | nil => exact h
  | cons b t ih =>
    simp only [List.all_cons,Bool.and_eq_true] at ok
    obtain ⟨p,q⟩ := ok
    apply insert 15 (ih q)
    rw [←eq_of_beq p]
    exact r _
end Replay
namespace Replay.Compact
def word (i c : Nat) : Nat :=
  if c%4 = 0 then i-1 + 32768*((c/4)%32768)
  else if c%4 = 1 then (c/4)%32768 + 32768*(i-1)
  else (c/4)%1073741824
def tailCode (c : Nat) := if c%4 < 2 then c/131072 else c/4294967296
def unpack : Nat → Nat → Nat → Nat
 | 0,_,_ => 0
 | n+1,i,c => word i c + 1073741824 * unpack n (i+1) (tailCode c)
theorem sound {s : Store} {f : Nat → Bool} (h : Good f s) (n i c : Nat) :
    Good f (run n s i (unpack n i c)) := safe n h i _
def pack (i a b t : Nat) : Nat :=
  if a=i-1 then 4*b+131072*t else if b=i-1 then 1+4*a+131072*t
  else 2+4*(a+32768*b)+4294967296*t
theorem round (i a b t : Nat) (ha : a < 32768) (hb : b < 32768) :
    word i (pack i a b t) = a+32768*b ∧ tailCode (pack i a b t) = t := by
  unfold pack
  split
  · unfold word tailCode
    constructor <;> (repeat' split) <;> omega
  · split <;> unfold word tailCode <;> constructor <;> (repeat' split) <;> omega
end Replay.Compact
namespace Replay.Compact

def leaf (v : Nat) : Replay.Store := .tip (Replay.readBits 40 v)

def revLow : Nat → Nat → Nat → Nat
 | 0,_,acc => acc
 | n+1,v,acc => revLow n (v/2) (2*acc+v%2)
def heapKey (i : Nat) : Nat := 2^(i.log2) + revLow (i.log2) i 0

def runHeap : Nat → Replay.Store → Nat → Nat → Replay.Store
 | 0,s,_,_ => s
 | n+1,s,i,c =>
   let w := word i c
   let a := Replay.get s (heapKey (w%32768))
   let b := Replay.get s (heapKey ((w/32768)%32768))
   runHeap n (Replay.put 15 s (heapKey i) (Replay.combine a b)) (i+1) (tailCode c)

theorem runHeap_sound {f : Nat → Bool} (n : Nat) {s : Replay.Store} (h : Replay.Good f s) (i c : Nat) :
    Replay.Good f (runHeap n s i c) := by
  induction n generalizing s i c with
  | zero => exact h
  | succ n ih => exact ih (Replay.insert 15 h (heapKey i) (Replay.sound (h _) (h _))) _ _

def run (s : Replay.Store) (i c n k : Nat) : Nat := Replay.get (runHeap n s i c) (heapKey k)
theorem run_sound (f : Nat → Bool) (s : Replay.Store) (i c n k : Nat) (h : Replay.Claims f s) :
    Replay.Sat f (run s i c n k) :=
  (runHeap_sound n (Replay.init h) i c) (heapKey k)
end Replay.Compact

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
  let st := stepTok depth mask st (w &&& 131071)
  let w := w >>> 17
  let st := stepTok depth mask st (w &&& 131071)
  let w := w >>> 17
  let st := stepTok depth mask st (w &&& 131071)
  stepTok depth mask st (w >>> 17)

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
  have h1 := stepTok_sound depth n hs ha (w &&& 131071)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 17) &&& 131071)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 17) >>> 17) &&& 131071)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 17) >>> 17) >>> 17)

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


-- Existing packedGroup decoder, adjusted from 60-bit words to 68-bit words, no change to Prog.
def packedGroup : Nat → Nat → Prog
  | 0, x =>
    let mask : Nat := 295147905179352825855
    .w4 (x &&& mask) ((x >>> 68) &&& mask)
      ((x >>> 136) &&& mask) (x >>> 204)
  | d + 1, x =>
    let n := 272 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast


namespace CertH5
def Valid (f : Nat → Bool) (c : Nat) : Prop :=
  ∃ k, c.testBit k ∧ f (k / 2) = (k % 2 == 0)

def pos (i : Nat) := 2^(2*i)
def neg (i : Nat) := 2^(2*i+1)

theorem resolve (f : Nat → Bool) (a b i : Nat) (u : Valid f a) (v : Valid f b) :
    Valid f ((a ^^^ pos i) ||| (b ^^^ neg i)) := by
  obtain ⟨x,hx,ex⟩ := u
  obtain ⟨y,hy,ey⟩ := v
  by_cases h : 2*i=x
  · by_cases g : 2*i+1=y
    · subst x y
      rw [show 2*i/2=i by omega,show 2*i%2=0 by omega] at ex
      rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega] at ey
      simp_all
    · exact ⟨y,by simp [Nat.testBit_or,Nat.testBit_xor,neg,g,hy],ey⟩
  · exact ⟨x,by simp [Nat.testBit_or,Nat.testBit_xor,pos,h,hx],ex⟩

theorem empty (f : Nat → Bool) (h : Valid f 0) : False := by
  obtain ⟨k,hk,_⟩ := h
  simp at hk
end CertH5
namespace Q7.OrbitH5
open Wedge
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
private theorem subsetCount (s w : List Nat) (p : Nat → Bool) (ns : s.Nodup) :
    (s.filter w.contains).countP p ≤ w.countP p := by
  simp only [List.countP_eq_length_filter]
  apply List.Nodup.length_le_of_subset
    ((ns.sublist List.filter_sublist).sublist List.filter_sublist)
  intro x hx
  simp only [List.mem_filter, List.contains_iff_mem] at hx ⊢
  exact ⟨hx.1.2,hx.2⟩


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def columns (b : Bool) := (List.range 64).filter (fun x => odd6 x == b)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def missing (w l : List Nat) := (l.filter (fun x => !w.contains x)).length

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 12 z).toNat + (adjacent 48 z).toNat + (adjacent 60 z).toNat
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def allowance : Nat := 1

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 12) +
      (l.filter w.contains).countP (adjacent 48) +
      (l.filter w.contains).countP (adjacent 60) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 0 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 12 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 48 z) with c|c <;>
      rcases Bool.eq_false_or_eq_true (adjacent 60 z) with e|e <;>

      simp only [a,b,c,e,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem geometry {p : Path} {w d} (h : Sheet p 5 w d)
    (sub : [0, 12, 48, 60] ⊆ d) (b : Bool) : PoolCut w b := by
  have nine : missing w (columns true) ≤ 9 := by
    have a := (h.capacity.2 true).2
    rw [List.countP_eq_length_filter] at a
    unfold missing columns
    rw [List.filter_filter]
    simp only [emptyCols,cube,shade,List.filter_filter] at a
    simpa only [Bool.and_comm,show cap 5 = 9 by decide] using a
  have paid := charge w (columns true)
  have total : (columns true).countP (fun z => decide (0 < mult z)) + allowance = 17 := by decide +kernel
  have bound (x : Nat) (hx : x ∈ [0, 12, 48, 60]) :
      ((columns true).filter w.contains).countP (adjacent x) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (h.degree x (sub hx))
  have h0 := bound 0 (by decide)
  have h1 := bound 12 (by decide)
  have h2 := bound 48 (by decide)
  have h3 := bound 60 (by decide)

  unfold PoolCut
  omega
end Q7.OrbitH5

namespace CertH5
open Wedge Q7.OrbitH5
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x s : Nat) := 129+x+64*s
def digit (x s i : Nat) := 257+12*s + 2*i + (x.testBit i).toNat
def ports : List Nat := [0, 12, 31, 48, 60]
def pin (x : Nat) := ports.contains x
def goodNs (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ∀ y ∈ ns, adjacent x y = true
instance (x ns) : Decidable (goodNs x ns) := by unfold goodNs; infer_instance

def present (f : Assignment) (x : Nat) := f (slot x 0) = true ∨ f (slot x 1) = true

def project (x : Nat) := (x-1)%64
def sheet (x : Nat) := (x-1)/64
def near (x y : Nat) : Bool :=
  if sheet x = sheet y then adjacent (project x) (project y) else project x == project y
def cycleOK (xs : List Nat) := xs ≠ [] ∧ xs.Nodup ∧
    ∀ x ∈ xs, 1 ≤ x ∧ x ≤ 128 ∧ 2 ≤ (xs.filter (near x)).length
instance (xs) : Decidable (cycleOK xs) := by unfold cycleOK; infer_instance

def eligible (x s : Nat) := x ∈ columns true ∧ s<2 ∧ mult x ≠ 1
instance (x s) : Decidable (eligible x s) := by unfold eligible; infer_instance
def satisfied (f : Assignment) (x s : Nat) :=
  if mult x = 0 then present f x else f (slot x s) ≠ true

structure Model (f : Assignment) : Prop where
  port : ∀ x s, x ∈ ports → s < 2 → f (slot x s) = true
  sep : ∀ x, x < 64 → x ∉ ports → f (slot x 0) = true → f (slot x 1) = true → False
  upper : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 2 else 3) → f (slot x s) = true →
    (∀ y ∈ ns, f (slot y s) = true) → False
  lower : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 6 else 5) → f (slot x s) = true →
    (f (endpoint x s) = true) ∨ ∃ y ∈ ns, f (slot y s) = true
  bit : ∀ x s i, x < 64 → s < 2 → i < 6 → f (endpoint x s) = true → f (digit x s i) = true
  conflict : ∀ k, k < 12 → f (257+2*k) = true → f (258+2*k) = true → False
  forest : ∀ xs, cycleOK xs → (∀ x ∈ xs, f x = true) → False
  unit : ∀ x s, eligible x s → allowance = 0 ∨ 3 ≤ mult x → satisfied f x s
  pair : ∀ x s y t, eligible x s → eligible y t → x ≠ y → satisfied f x s ∨ satisfied f y t

def lits (g : Nat → Nat) : List Nat → Nat
  | [] => 0
  | x::xs => g x ||| lits g xs

theorem left {f : Assignment} {a b} (h : Valid f a) : Valid f (a ||| b) := by
  obtain ⟨k,t,e⟩ := h
  exact ⟨k,by simp [Nat.testBit_or,t],e⟩
theorem right {f : Assignment} {a b} (h : Valid f b) : Valid f (a ||| b) := by
  rw [Nat.or_comm]; exact left h
theorem posOk {f : Assignment} {i} (h : f i = true) : Valid f (pos i) :=
  ⟨2*i,by simp [pos],by rw [show 2*i/2=i by omega,show 2*i%2=0 by omega];exact h⟩
theorem negOk {f : Assignment} {i} (h : f i ≠ true) : Valid f (neg i) :=
  ⟨2*i+1,by simp [neg],by rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega];exact Bool.eq_false_iff.mpr h⟩
theorem anyOk {f : Assignment} {g xs x} (mem : x ∈ xs) (h : Valid f (g x)) : Valid f (lits g xs) := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rw [lits]
    rcases List.mem_cons.mp mem with rfl|m
    · exact left h
    · exact right (ih m)

namespace Model
variable {f : Assignment} (m : Model f)
include m
theorem pinC (x s : Nat) (h : x ∈ ports ∧ s < 2) : Valid f (pos (slot x s)) :=
  posOk (m.port x s h.1 h.2)
theorem sepC (x : Nat) (h : x < 64 ∧ x ∉ ports) : Valid f (neg (slot x 0) ||| neg (slot x 1)) := by
  by_cases a : f (slot x 0)
  · exact right (negOk (m.sep x h.1 h.2 a))
  exact left (negOk a)

theorem upC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 2 else 3)) :
    Valid f (neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · apply right
    apply Classical.byContradiction
    intro no
    apply m.upper x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a
    intro y hy
    exact Classical.byContradiction (fun ne => no (anyOk (g:=fun z => neg (slot z s)) hy (negOk ne)))
  exact left (negOk a)
theorem lowC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 6 else 5)) :
    Valid f (neg (slot x s) ||| pos (endpoint x s) |||
      lits (fun y => pos (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · rcases m.lower x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a with b|⟨y,hy,b⟩
    · exact left (right (posOk b))
    · exact right (anyOk (g:=fun z => pos (slot z s)) hy (posOk b))
  exact left (left (negOk a))
theorem bitC (x s i : Nat) (h : x < 64 ∧ s < 2 ∧ i < 6) : Valid f (neg (endpoint x s) ||| pos (digit x s i)) := by
  by_cases a : f (endpoint x s)
  · exact right (posOk (m.bit x s i h.1 h.2.1 h.2.2 a))
  exact left (negOk a)
theorem conC (k : Nat) (h : k < 12) : Valid f (neg (257+2*k) ||| neg (258+2*k)) := by
  by_cases a : f (257+2*k)
  · exact right (negOk (m.conflict k h a))
  exact left (negOk a)
def both (x : Nat) := pos (slot x 0) ||| pos (slot x 1)
theorem cycleC (xs : List Nat) (h : cycleOK xs) : Valid f (lits neg xs) := by
  apply Classical.byContradiction
  intro no
  apply m.forest xs h
  intro x hx
  exact Classical.byContradiction (fun ne => no (anyOk (g:=neg) hx (negOk ne)))
def atom (x s : Nat) := if mult x = 0 then both x else neg (slot x s)
omit m in
theorem atomOk (x s : Nat) (h : satisfied f x s) : Valid f (atom x s) := by
  unfold satisfied at h
  unfold atom
  split
  · rename_i z
    rw [if_pos z] at h
    exact h.elim (fun a => left (posOk a)) (fun a => right (posOk a))
  · rename_i z
    rw [if_neg z] at h
    exact negOk h
theorem unitC (x s : Nat) (h : eligible x s ∧ (allowance = 0 ∨ 3 ≤ mult x)) :
    Valid f (atom x s) := atomOk _ _ (m.unit x s h.1 h.2)
theorem pairC (x s y t : Nat) (h : eligible x s ∧ eligible y t ∧ x ≠ y) :
    Valid f (atom x s ||| atom y t) := by
  rcases m.pair x s y t h.1 h.2.1 h.2.2 with a|a
  · exact left (atomOk _ _ a)
  · exact right (atomOk _ _ a)
end Model
end CertH5
open Wedge
namespace Q7.OrbitH5
open Wedge CertH5
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
def layer (p : Path) (i : Fin 52) : Nat := if (p i).1 = (p 0).1 then 0 else 1
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
def Seen (p : Path) (x s : Nat) := ∃ i, col p i = x ∧ layer p i = s
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
def EndAt (p : Path) (x : Nat) := col p 0 = x ∨ col p 51 = x

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
structure Physical (t : List Nat) (p : Path) : Prop where
  ord : Good p
  sh : Wedge.Sheet p 5 t ports
  ne : (p 0).1 ≠ (p 51).1
  dbl : ∀ x ∈ ports, Double p x

variable {p : Path} {t : List Nat}

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem layer_eq (p : Path) (i j : Fin 52) : layer p i = layer p j ↔ (p i).1 = (p j).1 := by
  unfold layer
  cases (p i).1 <;> cases (p j).1 <;> cases (p 0).1 <;> decide

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem layer_lt (p : Path) (i : Fin 52) : layer p i < 2 := by unfold layer; split <;> decide

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem col_lt (p : Path) (i : Fin 52) : col p i < 64 := pack_lt (p i).2
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem Physical.both (h : Physical t p) (x s : Nat) (hx : x ∈ ports) (hs : s < 2) :
    Seen p x s := by
  obtain ⟨i,j,_,a,b,c⟩ := h.dbl x hx
  have ne := mt (layer_eq p i j).mp c
  have := layer_lt p i
  have := layer_lt p j
  by_cases g : layer p i = s
  · exact ⟨i,a,g⟩
  exact ⟨j,b,by omega⟩

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem Physical.sameCol (h : Physical t p) (i j : Fin 52) (eq : col p i = col p j) (ne : i ≠ j) :
    col p i ∈ ports := by
  have dif : (p i).1 ≠ (p j).1 := fun e => ne (h.ord.1 (Prod.ext e (pack_injective eq)))

  have a : i.val+1=j.val ∨ j.val+1=i.val := (h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective eq⟩)
  apply (h.sh.ports _).mpr
  rcases a with a|a
  · exact ⟨i,j,a,rfl,eq.symm,dif⟩
  · exact ⟨j,i,a,eq.symm,rfl,Ne.symm dif⟩


set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem Physical.endLayer (h : Physical t p) : layer p 51 = 1 := by
  unfold layer; exact if_neg (Ne.symm h.ne)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
def endCol (p : Path) (s : Nat) := if s=0 then col p 0 else col p 51

open scoped Classical
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
noncomputable def assign (p : Path) (n : Nat) : Bool := by
  classical
  exact decide (if n ≤ 128 then Seen p ((n-1)%64) ((n-1)/64)
                else if n ≤ 256 then endCol p ((n-129)/64) = (n-129)%64
                else ∃ s i, s < 2 ∧ i < 6 ∧ digit (endCol p s) s i = n)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem cell {x s : Nat} (hx : x < 64) (hs : s < 2) :
    assign p (slot x s) = true ↔ Seen p x s := by
  unfold assign slot
  rw [decide_eq_true_eq,if_pos (by omega),show (1+x+64*s-1)%64 = x by omega,
    show (1+x+64*s-1)/64 = s by omega]


set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem atEnd {x s : Nat} (hx : x < 64) (hs : s < 2) :
    assign p (endpoint x s) = true ↔ endCol p s = x := by
  unfold assign endpoint
  rw [decide_eq_true_eq,if_neg (by omega),if_pos (by omega),
    show (129+x+64*s-129)/64=s by omega,show (129+x+64*s-129)%64=x by omega]

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem bits {x s i : Nat} (hx : x < 64) (hs : s < 2) (hi : i < 6)
    (a : assign p (endpoint x s) = true) : assign p (digit x s i) = true := by
  have lo : 256 < digit x s i := by unfold digit; omega
  unfold assign
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)]
  exact ⟨s,i,hs,hi,by rw [(atEnd hx hs).mp a]⟩

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem Physical.conflict (h : Physical t p) (k : Nat) (_ : k < 12)
    (a : assign p (257+2*k) = true) (b : assign p (258+2*k) = true) : False := by
  unfold assign at a b
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)] at a b
  obtain ⟨s,i,hs,hi,dx⟩ := a
  obtain ⟨u,j,hu,hj,dy⟩ := b
  unfold digit at dx dy
  have eq : s = u ∧ i = j := by
    cases bx : (endCol p s).testBit i <;> cases byy : (endCol p u).testBit j <;>
      simp only [bx,byy,Bool.toNat_false,Bool.toNat_true] at dx dy <;> omega
  rw [eq.1,eq.2] at dx
  omega

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem Physical.present_iff (h : Physical t p) {x : Nat} (hx : x<64) :
    present (assign p) x ↔ x ∈ t := by
  rw [present, cell hx (by decide),cell hx (by decide), h.sh.seen]
  constructor
  · rintro (⟨i,e,_⟩ | ⟨i,e,_⟩) <;> exact ⟨i,e⟩
  · rintro ⟨i,e⟩
    have := layer_lt p i
    by_cases a : layer p i = 0
    · exact Or.inl ⟨i,e,a⟩
    · exact Or.inr ⟨i,e,by omega⟩
end Q7.OrbitH5
namespace Q7.OrbitH5
open Wedge
open Wedge CertH5
variable {p : Path} {t : List Nat}

set_option maxHeartbeats 1000000 in
theorem adjBound {x y : Nat} (bx : x < 64) (a : adjacent x y) : y < 64 := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => decide ((i.val ^^^ k) < 64)) = true := by decide
  have g := List.all_eq_true.mp (all ⟨x,bx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp [← Nat.xor_assoc] at g
  exact g

set_option maxHeartbeats 1000000 in
theorem sixCap {x : Nat} {ys : List Nat} (nd : ys.Nodup) (ad : ∀ y ∈ ys, adjacent x y) :
    ys.length ≤ 6 := by
  apply List.Nodup.length_le_of_subset nd (l₂:=[1,2,4,8,16,32].map (fun z => x ^^^ z))
  intro y hy
  exact List.mem_map.mpr ⟨x ^^^ y,List.contains_iff_mem.mp (ad y hy),
    by rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]⟩

set_option maxHeartbeats 1000000 in
theorem Physical.upper (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 2 else 3)
    (a : assign p (slot x s)) (all : ∀ y ∈ ns, assign p (slot y s) = true) : False := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(i.val+1)%52,by omega⟩
  have close : ∀ j : Fin 52, (i.val+1=j.val ∨ j.val+1=i.val) →
      col p j ∈ [col p l,col p r] := by
    intro j e
    rcases e with e|e
    · have g : j=r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show i.val+1<52 by omega)]; omega)
      simp [g]
    · have g : j=l := Fin.ext (by simp [l]; omega)
      simp [g]
  have sub : ns ⊆ [col p l,col p r] := by
    intro y hy
    have adj := n.2 y hy
    obtain ⟨j,cj,lj⟩ := (cell (adjBound bx adj) bs).mp (all y hy)
    rw [← ci,← cj] at adj
    rw [← cj]
    exact close j ((h.ord.2 i j).mp (Or.inl ⟨(layer_eq p i j).mp (li.trans lj.symm),
      (adj_pack _ _).mp adj⟩))
  split at sz
  · rename_i hit
    have hp : x ∈ ports := List.contains_iff_mem.mp hit
    have xx : x ∉ ns := by
      intro hx
      have ad := n.2 x hx
      rw [adjacent,Nat.xor_self] at ad; contradiction
    have ox : x ∈ [col p l,col p r] := by
      obtain ⟨j,cj,lj⟩ := h.both x (1-s) hp (by omega)
      have dif : (p i).1 ≠ (p j).1 := by
        intro e
        have := (layer_eq p i j).mpr e
        omega
      rw [← cj]
      exact close j ((h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective (ci.trans cj.symm)⟩))
    have b := (List.nodup_cons.mpr ⟨xx,n.1⟩).length_le_of_subset (List.cons_subset.mpr ⟨ox,sub⟩)
    simp [sz] at b
  · have b := n.1.length_le_of_subset sub
    simp [sz] at b

set_option maxHeartbeats 1000000 in
theorem Physical.lower (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 6 else 5)
    (a : assign p (slot x s)) :
    assign p (endpoint x s) = true ∨ ∃ y ∈ ns, assign p (slot y s) = true := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  by_cases lo : i = 0
  · subst i
    exact Or.inl ((atEnd bx bs).mpr (by rw [←li]; simpa [layer,endCol] using ci))
  by_cases hi : i = 51
  · subst i
    exact Or.inl ((atEnd bx bs).mpr (by rw [←li,h.endLayer]; simpa [endCol] using ci))
  right
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨i.val+1,by omega⟩
  have le : l.val+1=i.val := by simp [l]; omega
  have re : i.val+1=r.val := rfl
  have lr : col p l ≠ col p r := by
    intro eq
    have := Wedge.close h.ord eq
    omega
  apply Classical.byContradiction
  intro no
  have near : ∀ j : Fin 52, i.val+1=j.val ∨ j.val+1=i.val →
      (col p j = x ∧ x ∈ ports) ∨ (adjacent x (col p j) = true ∧ col p j ∉ ns) := by
    intro j ij
    rcases (h.ord.2 i j).mpr ij with ⟨sl,adj⟩|⟨dif,eq⟩
    · right
      refine ⟨ci ▸ (adj_pack _ _).mpr adj,?_⟩
      intro mem
      exact no ⟨_,mem,(cell (col_lt p j) bs).mpr ⟨j,rfl,((layer_eq p i j).mpr sl).symm.trans li⟩⟩
    · have same : col p i = col p j := congrArg pack eq
      exact Or.inl ⟨same.symm.trans ci,ci ▸ h.sameCol i j same (by omega)⟩
  have six : ∀ y, adjacent x y → y ∉ ns → ns.length ≤ 5 := by
    intro y ad ny
    have b := sixCap (x:=x) (List.nodup_cons.mpr ⟨ny,n.1⟩) (by
      intro z hz
      rcases List.mem_cons.mp hz with rfl|m
      · exact ad
      exact n.2 _ m)
    simp at b
    omega
  have u := near l (Or.inr le)
  have v := near r (Or.inl re)
  simp only [pin,List.contains_iff_mem] at sz
  rcases u with ⟨u,hp⟩|⟨u,nu⟩ <;> rcases v with ⟨v,hq⟩|⟨v,nv⟩
  · exact lr (u.trans v.symm)
  · rw [if_pos hp] at sz; have := six _ v nv; omega
  · rw [if_pos hq] at sz; have := six _ u nu; omega
  · have nd : (col p l :: col p r :: ns).Nodup :=
      List.nodup_cons.mpr ⟨by simp [lr,nu],List.nodup_cons.mpr ⟨nv,n.1⟩⟩
    have b := sixCap (x:=x) nd (by
      intro z hz
      simp only [List.mem_cons] at hz
      rcases hz with rfl|rfl|m
      · exact u
      · exact v
      exact n.2 _ m)
    simp at b
    split at sz <;> omega
end Q7.OrbitH5
namespace Q7.OrbitH5
open Wedge
open Wedge CertH5
variable {p : Path} {t : List Nat}

set_option maxHeartbeats 1000000 in
theorem Physical.forest (h : Physical t p) (xs : List Nat) (ok : cycleOK xs)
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
          apply (h.ord.2 i j).mp
          unfold CertH5.near at edge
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

set_option maxHeartbeats 1000000 in
theorem Physical.failure (h : Physical t p) (x s : Nat) (hx : eligible x s)
    (no : ¬satisfied (assign p) x s) : bad t x := by
  have bx := List.mem_range.mp (List.mem_filter.mp hx.1).1
  have cond := hx.2.2
  unfold satisfied at no
  by_cases z : mult x = 0
  · rw [if_pos z] at no
    have nw := mt (h.present_iff bx).mpr no
    simp [bad,nw,z]
  · rw [if_neg z] at no
    have yes := Classical.byContradiction no
    have hit : present (assign p) x := by
      have := hx.2.1
      rcases (show s=0 ∨ s=1 by omega) with rfl|rfl
      · exact Or.inl yes
      · exact Or.inr yes
    simp [bad,(h.present_iff bx).mp hit,show 2 ≤ mult x by omega]

set_option maxHeartbeats 1000000 in
theorem Physical.model (h : Physical t p) (cut : ∀ b, PoolCut t b) :
    Model (assign p) := by
  refine ⟨?_,?_,h.upper,h.lower,fun _ _ _ => bits,h.conflict,h.forest,?_,?_⟩
  · intro x s hx hs
    have bx : x<64 := by
      simp [ports] at hx;omega
    exact (cell bx hs).mpr (h.both x s hx hs)
  · intro x bx out a b
    obtain ⟨i,ci,li⟩ := (cell bx (by decide)).mp a
    obtain ⟨j,cj,lj⟩ := (cell bx (by decide)).mp b
    apply out
    rw [← ci]
    exact h.sameCol i j (ci.trans cj.symm) (by intro e; subst j;omega)
  · intro x s hx free
    apply Classical.byContradiction
    intro no
    have cap := cut true
    unfold PoolCut at cap
    have b := h.failure x s hx no
    have pay := List.countP_pos_iff.mpr ⟨x,hx.1,b⟩
    have one : allowance ≤ 1 := by decide
    have expensive : 3 ≤ mult x := by omega
    have occ : t.contains x = true := by
      unfold bad at b
      split at b
      · assumption
      simp at b
      omega
    have e : costly t x := by rw [costly,occ]; simp [expensive]
    have more := List.countP_pos_iff.mpr ⟨x,hx.1,e⟩
    omega
  · intro x s y u hx hy ne
    by_cases a : satisfied (assign p) x s
    · exact Or.inl a
    right
    apply Classical.byContradiction
    intro no
    have cap := cut true
    unfold PoolCut at cap
    have one : allowance ≤ 1 := by decide
    have sub : [x,y] ⊆ (columns true).filter (bad t) := by
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact List.mem_filter.mpr ⟨hx.1,h.failure _ _ hx a⟩
      rw [List.mem_singleton.mp hv]
      exact List.mem_filter.mpr ⟨hy.1,h.failure _ _ hy no⟩
    have m := List.Nodup.length_le_of_subset (by simp [ne]) sub
    rw [List.countP_eq_length_filter] at cap
    simp only [List.length_cons,List.length_nil] at m
    omega
end Q7.OrbitH5


namespace C5Format
theorem layer0_iff (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool) (i : Fin 52) :
    Q7.OrbitH5.layer (fun t => (s t, q t)) i = 0 ↔ (s i == s 0) = true := by
  cases hi : s i <;> cases h0 : s 0 <;> simp [Q7.OrbitH5.layer, hi, h0]
theorem layer1_iff (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool) (i : Fin 52) :
    Q7.OrbitH5.layer (fun t => (s t, q t)) i = 1 ↔ (s i == s 0) = false := by
  cases hi : s i <;> cases h0 : s 0 <;> simp [Q7.OrbitH5.layer, hi, h0]
end C5Format

namespace C5SharedInput
def rootMap (g : Nat → Nat) : Replay.Store → Replay.Store
  | .tip i => .tip (g i)
  | .fork l r => .fork (rootMap g l) (rootMap g r)

theorem rootMap_claims {f : Nat → Bool} {bank : Replay.Store}
    (h : Replay.Good f bank) (s : Replay.Store) :
    Replay.Claims f (rootMap (Replay.get bank) s) := by
  induction s with
  | tip i => exact h i
  | fork a b ha hb => exact ⟨ha, hb⟩

def unpackIndex : Nat → Nat → Replay.Store × Nat
  | 0, _ => (.tip 0, 0)
  | d+1, x =>
    if x % 2 = 0 then (.tip ((x >>> 1) &&& 32767), x >>> 16)
    else
      let a := unpackIndex d (x >>> 1)
      let b := unpackIndex d a.2
      (.fork a.1 b.1, b.2)
end C5SharedInput


namespace Packed313Bank.R0

def H1 : Prop :=
let edge := fun x y : Fin 6 → Bool =>
    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  ∀ (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool),
    (∀ i j, s i = s j → q i = q j → i = j) →
    (∀ i j, ((s i = s j ∧ edge (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔
       i.val+1=j.val ∨ j.val+1=i.val) →
    ∀ a b c d e f : Nat, a+b+c+d+e+f = 46 → 2 ≤ b → 2 ≤ c → 2 ≤ d → 2 ≤ e →
    List.ofFn s = List.replicate (a+1) false ++ List.replicate (b+1) true ++ List.replicate (c+1) false ++ List.replicate (d+1) true ++ List.replicate (e+1) false ++ List.replicate (f+1) true →
  (∀ n ∈ ([0,12,48,60,31]:List Nat), ∃ i j, s i ≠ s j ∧
     q i = (fun h => n.testBit h.val) ∧ q j = (fun h => n.testBit h.val)) → ((∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i = s 0) ↔ False) →
((∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) ↔ False) →
((∃ i, q i = (fun h : Fin 6 => (37 : Nat).testBit h.val) ∧ s i = s 0) ↔ True) →
((∃ i, q i = (fun h : Fin 6 => (7 : Nat).testBit h.val) ∧ s i = s 0) ↔ False) →
  (∀ z ∈ ([(35,false,true),(1,true,true),(5,false,false),(31,true,true),(59,true,true),(6,false,true),(12,false,true),(37,true,true),(42,true,true),(42,false,false),(31,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

def H2 : Prop :=
let edge := fun x y : Fin 6 → Bool =>
    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  ∀ (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool),
    (∀ i j, s i = s j → q i = q j → i = j) →
    (∀ i j, ((s i = s j ∧ edge (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔
       i.val+1=j.val ∨ j.val+1=i.val) →
    ∀ a b c d e f : Nat, a+b+c+d+e+f = 46 → 2 ≤ b → 2 ≤ c → 2 ≤ d → 2 ≤ e →
    List.ofFn s = List.replicate (a+1) false ++ List.replicate (b+1) true ++ List.replicate (c+1) false ++ List.replicate (d+1) true ++ List.replicate (e+1) false ++ List.replicate (f+1) true →
  (∀ n ∈ ([0,12,48,60,31]:List Nat), ∃ i j, s i ≠ s j ∧
     q i = (fun h => n.testBit h.val) ∧ q j = (fun h => n.testBit h.val)) → ((∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i = s 0) ↔ False) →
((∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) ↔ False) →
((∃ i, q i = (fun h : Fin 6 => (37 : Nat).testBit h.val) ∧ s i = s 0) ↔ True) →
((∃ i, q i = (fun h : Fin 6 => (7 : Nat).testBit h.val) ∧ s i = s 0) ↔ False) →
  (∀ z ∈ ([(35,false,false),(1,true,true),(5,false,false),(31,true,true),(59,true,true),(6,false,true),(12,false,true),(37,true,true),(42,true,true),(42,false,false),(31,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro A B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 u2 u3 jall
  by_cases en : ∃ i, q i = (fun h : Fin 6 => (35 : Nat).testBit h.val) ∧ (s i == s 0) = false
  · exact A s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 u2 u3 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun _ => rfl, fun _ => en⟩
      · exact jall z hmem)
  · exact B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 u2 u3 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun h => False.elim (en h), fun h => by cases h⟩
      · exact jall z hmem)

end Packed313Bank.R0

namespace Packed313Bank.Shared0
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def bank : Replay.Store :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (.fork (leaf 130) (leaf 469803011))) (.fork (leaf 738238467) (.fork (leaf 2348851203) (leaf 4496334851)))) (.fork (.fork (leaf 2348900355) (.fork (leaf 4496384003) (leaf 9060786307))) (.fork (leaf 10939834499) (.fork (leaf 9866109059) (leaf 10939883651))))) (.fork (.fork (.fork (leaf 13087367299) (.fork (leaf 13087432835) (leaf 13087563907))) (.fork (leaf 955748349207967563039883952259) (.fork (leaf 1089541) (leaf 7147429601283)))) (.fork (.fork (leaf 11545476112387) (.fork (leaf 20341569134595) (leaf 37933755179011))) (.fork (leaf 11545744547843) (.fork (leaf 20341837570051) (leaf 20342374440963)))))) (.fork (.fork (.fork (.fork (leaf 37935634227203) (.fork (leaf 81922811273347) (leaf 90718904295555))) (.fork (leaf 108311895646339) (.fork (leaf 108312969388163) (leaf 39033266823171)))) (.fork (.fork (leaf 39033669476355) (.fork (leaf 21442020302851) (leaf 39035280089091))) (.fork (leaf 78624276406403) (.fork (leaf 83022322917507) (leaf 91818415939715))))) (.fork (.fork (.fork (leaf 83022725570691) (.fork (leaf 91818818592899) (leaf 109411004637315))) (.fork (leaf 109411541508227) (.fork (leaf 109412615250051) (leaf 1122313)))) (.fork (.fork (leaf 22541666164741) (.fork (leaf 40133852209157) (leaf 84122371432583))) (.fork (leaf 92918464454791) (.fork (leaf 110510650499207) (leaf 110511187370119))))))) (.fork (.fork (.fork (.fork (.fork (leaf 110512261111943) (.fork (leaf 84122371432581) (leaf 92918464454789))) (.fork (leaf 110510650499205) (.fork (leaf 110511187370117) (leaf 110512261111941)))) (.fork (.fork (leaf 92919001391241) (.fork (leaf 110511187435657) (leaf 110512261177481))) (.fork (leaf 110512261243017) (.fork (leaf 1138699) (leaf 14844279480323))))) (.fork (.fork (.fork (leaf 14844413698051) (.fork (leaf 23641312026627) (leaf 85221748859011))) (.fork (leaf 42333143932933) (.fork (leaf 42334217674757) (leaf 42334217805837)))) (.fork (.fork (leaf 1171471) (.fork (leaf 87420906365063) (leaf 96216999387271))) (.fork (leaf 113809185431687) (.fork (leaf 96217938927759) (leaf 113810124972175)))))) (.fork (.fork (.fork (.fork (leaf 113811198713999) (.fork (leaf 120295719893927177397289094) (leaf 120900256599719085723451528))) (.fork (leaf 1204243) (.fork (leaf 14844816416771) (leaf 14844950634499)))) (.fork (.fork (leaf 28039358603267) (.fork (leaf 85222151577731) (leaf 85222285795459))) (.fork (leaf 98416693764227) (.fork (leaf 1220629) (leaf 15944596496389))))) (.fork (.fork (.fork (leaf 29139004497941) (.fork (leaf 46731190542357) (leaf 29138736029701))) (.fork (leaf 46730922074117) (.fork (leaf 46732801155093) (leaf 46732801187861)))) (.fork (.fork (leaf 46732801122309) (.fork (leaf 86321931657349) (leaf 117108525703317))) (.fork (leaf 99516071190661) (.fork (leaf 117108257235077) (leaf 117110136316053)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 117110136348821) (.fork (leaf 122109330011296305306026116) (leaf 122109330011298504329281668))) (.fork (leaf 1237015) (.fork (leaf 30238650343447) (leaf 47830836387863)))) (.fork (.fork (leaf 30238247673863) (.fork (leaf 47830433718279) (leaf 47832447000599))) (.fork (leaf 47832447049751) (.fork (leaf 87421443301511) (leaf 100615582834823))))) (.fork (.fork (.fork (leaf 122713866717090412655427718) (.fork (leaf 1253401) (leaf 18143619768341))) (.fork (leaf 13745439023113) (.fork (leaf 18143619768329) (leaf 48930482233367)))) (.fork (.fork (leaf 48930482233365) (.fork (leaf 48930482233353) (leaf 84626873552489231146975240))) (.fork (leaf 84628054252200188107210772) (.fork (leaf 84628054252196339615170568) (leaf 84628054252200188107210760)))))) (.fork (.fork (.fork (.fork (leaf 84628054252200188107194376) (.fork (leaf 84122774184073) (leaf 119309428007061))) (.fork (leaf 119309428007049) (.fork (leaf 123317222723171364021371016) (leaf 123318403314792081432674440)))) (.fork (.fork (leaf 123318403422882320981606548) (.fork (leaf 123318403422882320981606536) (leaf 123318403422882320981590152))) (.fork (leaf 26) (.fork (leaf 698225385127853240133640929290) (leaf 10671595675))))) (.fork (.fork (.fork (leaf 10537361555) (.fork (leaf 12550643867) (leaf 10671579283))) (.fork (leaf 12550660251) (.fork (leaf 12550627475) (leaf 14698111123)))) (.fork (.fork (leaf 14698373275) (.fork (leaf 1015176725534081272640691126410) (leaf 1286173))) (.fork (leaf 51131384569883) (.fork (leaf 85837127663781805736230924) (leaf 103914386186389))))))) (.fork (.fork (.fork (.fork (.fork (leaf 121506572230805) (.fork (leaf 121508719730843) (leaf 124527476834463938610626700))) (.fork (leaf 1302559) (.fork (leaf 52231030431771) (leaf 86441664369572614550765582)))) (.fork (.fork (leaf 87421577519247) (.fork (leaf 122606218076311) (leaf 105014032031887))) (.fork (leaf 122606218076303) (.fork (leaf 122608365592731) (leaf 1318945))))) (.fork (.fork (.fork (leaf 35736342749209) (.fork (leaf 35736342732825) (leaf 106113677910161))) (.fork (leaf 123708011454623) (.fork (leaf 106113677893777) (leaf 123708011454621)))) (.fork (.fork (leaf 106113677861009) (.fork (leaf 123708011454617) (leaf 123708011454609))) (.fork (leaf 1335331) (.fork (leaf 54428443107331) (leaf 54429248413699)))))) (.fork (.fork (.fork (.fork (leaf 124805644050563) (.fork (leaf 124805778268291) (leaf 1351717))) (.fork (leaf 29140078370853) (.fork (leaf 24741763391493) (leaf 55528357437477)))) (.fork (.fork (leaf 29139809902597) (.fork (leaf 55528894308389) (leaf 55528088969221))) (.fork (leaf 29140078338053) (.fork (leaf 55528894341157) (leaf 99517413531813))))) (.fork (.fork (.fork (leaf 95119098552453) (.fork (leaf 99517145063557) (leaf 125906229469349))) (.fork (leaf 125905424130181) (.fork (leaf 126945623549545180858433668) (leaf 126945623585576176900653188)))) (.fork (.fork (leaf 1368103) (.fork (leaf 30239724216359) (leaf 25841275035655))) (.fork (leaf 56628003282983) (.fork (leaf 56628540153895) (leaf 56627600613383))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 88859811120685952352403462) (.fork (leaf 100617059377319) (leaf 100616656707719))) (.fork (leaf 127005875314855) (.fork (leaf 127004935774343) (leaf 100617059360903)))) (.fork (.fork (leaf 127550160255335989672951942) (.fork (leaf 1384489) (leaf 89462576903014139050622984))) (.fork (leaf 89464347826477860678582308) (.fork (leaf 89464347826474012186542088) (leaf 89464347826477860678582280))))) (.fork (.fork (.fork (leaf 89464347826477860678565896) (.fork (leaf 128154696961127348041973896) (leaf 128154696997159993552978056))) (.fork (leaf 128154696997159993552961672) (.fork (leaf 90068884532267569981440010) (leaf 128759233702949702855835786)))) (.fork (.fork (leaf 1417261) (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620))) (.fork (leaf 90673421238059478307651596) (.fork (leaf 90673421238057828838834188) (leaf 90673421238059478307602444)))))) (.fork (.fork (.fork (.fork (leaf 129361999467265690067828876) (.fork (leaf 129363770408741611182047396) (leaf 129363770408741611181998220))) (.fork (leaf 1433647) (.fork (leaf 34637770743847) (leaf 91277957943850287122169870)))) (.fork (.fork (leaf 91277957943850287122137102) (.fork (leaf 91277957943849737030778894) (leaf 131403384971431))) (.fork (leaf 129968307114532419996565670) (.fork (leaf 1450033) (leaf 35737416622125))))) (.fork (.fork (.fork (leaf 35737416622121) (.fork (leaf 35737416605737) (leaf 106114751783057))) (.fork (leaf 132504104607919) (.fork (leaf 106114751766673) (leaf 132504104607917)))) (.fork (.fork (leaf 106114751733905) (.fork (leaf 132504104607913) (leaf 132504104607889))) (.fork (leaf 92487031319405306755432466) (.fork (leaf 92487031319406406267060242) (leaf 131177380490087439629828242))))))) (.fork (.fork (.fork (.fork (.fork (leaf 131177380490088539141456018) (.fork (leaf 1482805) (leaf 93089501971846011145191444))) (.fork (leaf 93091568025198314593337380) (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436)))) (.fork (.fork (leaf 93091568025198314593222676) (.fork (leaf 131779851142528144019587220) (leaf 131781917195880447467733156))) (.fork (leaf 131781917195880447467733140) (.fork (leaf 131781917177864399489368212) (leaf 131781917195878797998850196))))) (.fork (.fork (.fork (leaf 131781917195880447467618452) (.fork (leaf 1499191) (leaf 65424633258007))) (.fork (leaf 65424633159703) (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855638)))) (.fork (.fork (leaf 93696104730989123407757334) (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251414))) (.fork (leaf 132386453874649108426571926) (.fork (leaf 132386453901671256282153110) (leaf 132386453901670706190794902)))))) (.fork (.fork (.fork (.fork (leaf 1515577) (.fork (leaf 35737953558569) (leaf 66524816023607))) (.fork (leaf 35737953542185) (.fork (leaf 66524816023605) (leaf 35737953443865)))) (.fork (.fork (leaf 66524816023593) (.fork (leaf 66524816023577) (leaf 106115288719541))) (.fork (leaf 106115288719529) (.fork (leaf 106115288719513) (leaf 106115288703145))))) (.fork (.fork (.fork (leaf 106115288703129) (.fork (leaf 136902151184565) (leaf 106115288604825))) (.fork (leaf 132990990575935767857922200) (.fork (leaf 1531963) (leaf 67624059232283)))) (.fork (.fork (leaf 67624193450011) (.fork (leaf 67623924949019) (leaf 67623924883483))) (.fork (leaf 138001394393243) (.fork (leaf 138001528610971) (leaf 138001260109979)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138001260044443) (.fork (leaf 1548349) (leaf 35738221977645))) (.fork (leaf 35738221977629) (.fork (leaf 68723839311925) (leaf 35738221912093)))) (.fork (.fork (leaf 68723839311901) (.fork (leaf 106115557138605) (leaf 106115557138589))) (.fork (leaf 139101174472885) (.fork (leaf 106115557073053) (leaf 134200063987519584241811612))))) (.fork (.fork (.fork (leaf 1564735) (.fork (leaf 35738356211759) (leaf 35738356211743))) (.fork (leaf 35738356146207) (.fork (leaf 69823350956079) (leaf 69823350956063)))) (.fork (.fork (leaf 106115691372719) (.fork (leaf 106115691372703) (leaf 140200686117047))) (.fork (leaf 4362592317) (.fork (leaf 4362592305) (leaf 4362592289)))))) (.fork (.fork (.fork (.fork (leaf 8657575999) (.fork (leaf 4362575921) (leaf 4362575905))) (.fork (leaf 8657575997) (.fork (leaf 4362477601) (leaf 8657575985)))) (.fork (.fork (leaf 8657575969) (.fork (leaf 792320313167227029817276104736) (leaf 12953575613))) (.fork (leaf 12953575609) (.fork (leaf 12953575585) (leaf 12953559225))))) (.fork (.fork (.fork (leaf 12953559217) (.fork (leaf 12953559201) (leaf 12953526449))) (.fork (leaf 12953526433) (.fork (leaf 17248559289) (leaf 12953460897)))) (.fork (.fork (leaf 17248559281) (.fork (leaf 17248559265) (leaf 1109271653573455062324326301856))) (.fork (leaf 1597507) (.fork (leaf 124807791796355) (leaf 124807926014083))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1613893) (.fork (leaf 46734412161093) (leaf 42336097181701))) (.fork (leaf 55531042086981) (.fork (leaf 46734412128261) (leaf 117111478853765)))) (.fork (.fork (leaf 136617030286625992707948676) (.fork (leaf 1630279) (leaf 47834058006599))) (.fork (leaf 56630687899719) (.fork (leaf 56630687948871) (leaf 47834057990151))))) (.fork (.fork (.fork (leaf 98531217785703672605851654) (.fork (leaf 113812943986823) (leaf 137221566992417901034094726))) (.fork (leaf 1646665) (.fork (leaf 99135754527527676485877828) (leaf 99135754527523827993837576)))) (.fork (.fork (leaf 99135754527527676485861384) (.fork (leaf 119310502125765) (leaf 137826103698209809360273604))) (.fork (leaf 137825513366366805143617672) (.fork (leaf 137826103662177163849269384) (leaf 137826103698209809360273544)))))) (.fork (.fork (.fork (.fork (leaf 137826103698209809360257160) (.fork (leaf 99740291233317385788735498) (leaf 1679437))) (.fork (leaf 100344827939109294114947140) (.fork (leaf 100344827939107644646129676) (leaf 100344827939109294114897932)))) (.fork (.fork (leaf 44535523139655) (.fork (leaf 52232238784587) (leaf 61028331806795))) (.fork (leaf 44535523139599) (.fork (leaf 44535523106831) (leaf 43435743043599))))) (.fork (.fork (.fork (leaf 61028197523471) (.fork (leaf 131406606491847) (leaf 122609439662223))) (.fork (leaf 131405532684431) (.fork (leaf 131406606491791) (leaf 44535523156041)))) (.fork (.fork (leaf 101553901350691461298454544) (.fork (leaf 132506252353737) (leaf 123709085524113))) (.fork (.fork (leaf 132505178546321) (leaf 132506252353681)) (.fork (leaf 102158438020455122562727954) (leaf 140848787191138354948751506)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1744981) (.fork (leaf 64327672045651) (leaf 51132995624981))) (.fork (leaf 64327135158341) (.fork (leaf 64327135158293) (leaf 102762974726248130400632900)))) (.fork (.fork (leaf 102762974726248130400632852) (.fork (leaf 102762974708232082422267924) (leaf 102762974726248130400518164))) (.fork (leaf 121510599237829) (.fork (leaf 119311307415701) (leaf 121510330671253))))) (.fork (.fork (.fork (leaf 141453323896928613806145684) (.fork (leaf 65426781003799) (leaf 103367511432038939215151174))) (.fork (leaf 103366625961301253300994070) (.fork (leaf 103367511432038939215151126) (leaf 103367511405016791359471638)))) (.fork (.fork (leaf 103367511432038939215052822) (.fork (leaf 1777753) (leaf 66526426882133))) (.fork (leaf 48934106603545) (.fork (leaf 48934106505241) (leaf 66526426882073)))))) (.fork (.fork (.fork (.fork (leaf 66526426865689) (.fork (leaf 66526426767385) (leaf 123709622493385))) (.fork (leaf 123709622493337) (.fork (leaf 136903762026697) (leaf 119311307448473)))) (.fork (.fork (leaf 136904298930377) (.fork (leaf 123709622395033) (leaf 142662397308512430458568856))) (.fork (leaf 67626206978075) (.fork (leaf 67626341195803) (leaf 67626072694811))))) (.fork (.fork (.fork (leaf 138003542139035) (.fork (leaf 138003676356763) (leaf 1810525))) (.fork (leaf 68725718556749) (.fork (leaf 51132995575837) (leaf 68725718491165)))) (.fork (.fork (leaf 105181121531399715726983196) (.fork (leaf 139103322218709) (leaf 123709890928797))) (.fork (leaf 139103322218653) (.fork (leaf 143871470702081848601379020) (leaf 143871470688569400049107100))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1826911) (.fork (leaf 69825364418639) (leaf 52232641437727))) (.fork (leaf 69825364418591) (.fork (leaf 140202833862863) (leaf 123710025097375)))) (.fork (.fork (leaf 140202833862815) (.fork (leaf 144476007394360208863641758) (leaf 145080544100153216969867424))) (.fork (leaf 145080544100153216701431968) (.fork (leaf 145080544100152117189804192) (leaf 98))))) (.fork (.fork (.fork (leaf 226) (.fork (leaf 6913040483) (leaf 7181475939))) (.fork (leaf 7718346851) (.fork (leaf 7181492323) (leaf 7718363235)))) (.fork (.fork (leaf 7718330435) (.fork (leaf 876496006111077417330701516834) (leaf 15504023779))) (.fork (leaf 16309330147) (.fork (leaf 16309346531) (leaf 16309379299)))))) (.fork (.fork (.fork (.fork (leaf 15772442819) (.fork (leaf 15772442787) (leaf 16309313731))) (.fork (leaf 16309313699) (.fork (leaf 1193447346517305449837751713954) (leaf 1876069)))) (.fork (.fork (leaf 59930430972003) (.fork (leaf 64328477483107) (leaf 57731139264581))) (.fork (leaf 57731139264549) (.fork (leaf 64328209031205) (leaf 130307766132963))))) (.fork (.fork (.fork (leaf 128108474425541) (.fork (leaf 128108474425509) (leaf 134706081079523))) (.fork (leaf 130307497681093) (.fork (leaf 130307497681061) (leaf 125909316706469)))) (.fork (.fork (leaf 1892455) (.fork (leaf 61029942616163) (leaf 65427989127267))) (.fork (leaf 57731273482311) (.fork (leaf 57731273482279) (leaf 65427854876711)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131407277777123) (.fork (leaf 128108608643239) (leaf 135805726941411))) (.fork (leaf 131407143526599) (.fork (leaf 131407143526567) (leaf 1908841)))) (.fork (.fork (leaf 66527500755017) (.fork (leaf 66527500754985) (leaf 66527500738633))) (.fork (leaf 66527500738601) (.fork (leaf 108807456308923179341512744) (leaf 132506789404873))))) (.fork (.fork (.fork (leaf 132506789404841) (.fork (leaf 128108608430249) (leaf 132506789388489))) (.fork (leaf 132506789388457) (.fork (leaf 128108474212521) (leaf 132506789159081)))) (.fork (.fork (leaf 1925227) (.fork (leaf 67627146567723) (leaf 138004616012003))) (.fork (leaf 138004750229731) (.fork (leaf 138004481728683) (leaf 1941613)))))) (.fork (.fork (.fork (.fork (leaf 68726792429645) (.fork (leaf 59930162339885) (leaf 68726792233005))) (.fork (leaf 110016824881924623630630956) (.fork (leaf 139104396091621) (leaf 132507057823917)))) (.fork (.fork (leaf 139104396091565) (.fork (leaf 148707174039094307952623788) (leaf 1957999))) (.fork (leaf 69826438291535) (.fork (leaf 69826438291503) (leaf 110621361578709332567834702))))) (.fork (.fork (.fork (leaf 140203907735783) (.fork (leaf 132507192058063) (leaf 132507192058031))) (.fork (leaf 140203907735759) (.fork (leaf 140203907735727) (leaf 149311710744885116767158446)))) (.fork (.fork (leaf 132507192107241) (.fork (leaf 132507057856721) (leaf 149916247450678124873580752))) (.fork (leaf 149916247450678124873384112) (.fork (leaf 149916247450678124604948656) (leaf 149916247450677025093320880))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1990771) (.fork (leaf 67627817787491) (leaf 67627952005219))) (.fork (leaf 67627683438675) (.fork (leaf 67627683438643) (leaf 138005152948451)))) (.fork (.fork (leaf 138005287166179) (.fork (leaf 138005018599603) (leaf 2007157))) (.fork (leaf 68727597867109) (.fork (leaf 68727597867093) (leaf 68727597867061))))) (.fork (.fork (.fork (leaf 66528306045013) (.fork (leaf 66528306044981) (leaf 66528305913909))) (.fork (leaf 69827109511271) (.fork (leaf 69827109511255) (leaf 69827109511223)))) (.fork (.fork (leaf 66528440279127) (.fork (leaf 66528440279095) (leaf 66528440148023))) (.fork (leaf 66528440393833) (.fork (leaf 70926621122665) (leaf 66528306077785)))))) (.fork (.fork (.fork (.fork (leaf 113643749955258445950812216) (.fork (leaf 113643491687329514818043960) (leaf 113643749955258445145505848))) (.fork (leaf 113643749955257345633878072) (.fork (leaf 152334099125940578825339064) (leaf 122)))) (.fork (.fork (leaf 250) (.fork (leaf 8523849851) (leaf 8389615731))) (.fork (leaf 8389615675) (.fork (leaf 8523833459) (leaf 8255332459))))) (.fork (.fork (.fork (leaf 8255332443) (.fork (leaf 8255332411) (leaf 935920755438411884356153589818))) (.fork (leaf 17114833147) (.fork (leaf 16980599027) (leaf 16980599019)))) (.fork (.fork (leaf 16980598971) (.fork (leaf 17114816755) (leaf 17114816699))) (.fork (leaf 16846315739) (.fork (leaf 16846315707) (leaf 1252872095844639916863203786938))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2072701) (.fork (leaf 70926889607261) (leaf 68727732084845))) (.fork (leaf 68727732084797) (.fork (leaf 68727731888189) (leaf 114852675792886373586534460)))) (.fork (.fork (leaf 139105067245805) (.fork (leaf 139105067245789) (leaf 139105067180253))) (.fork (leaf 139105067180221) (.fork (leaf 139105067049149) (leaf 2089087))))) (.fork (.fork (.fork (leaf 115457138711701987074490430) (.fork (leaf 140204578889967) (leaf 140204578889951))) (.fork (leaf 140204578824415) (.fork (leaf 140204578824383) (leaf 140204578693311)))) (.fork (.fork (leaf 70927023808577) (.fork (leaf 70926889590849) (leaf 141304358904001))) (.fork (leaf 141304358772929) (.fork (leaf 141304224686273) (leaf 141304224555201)))))) (.fork (.fork (.fork (.fork (leaf 141303419248833) (.fork (leaf 4235779) (leaf 4268551))) (.fork (leaf 4301323) (.fork (leaf 4334095) (leaf 4366867)))) (.fork (.fork (leaf 4227353) (.fork (leaf 4260121) (leaf 4276505))) (.fork (leaf 4325657) (.fork (leaf 4342041) (leaf 4210971))))) (.fork (.fork (.fork (leaf 4243739) (.fork (leaf 4292891) (leaf 4325659))) (.fork (leaf 4342043) (.fork (leaf 4227357) (leaf 4243741)))) (.fork (.fork (leaf 4292893) (.fork (leaf 4325661) (leaf 4210975))) (.fork (leaf 4210983) (.fork (leaf 4260135) (leaf 4227369))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4260137) (.fork (leaf 4276521) (leaf 4309289))) (.fork (leaf 4210987) (.fork (leaf 4292907) (leaf 4309291)))) (.fork (.fork (leaf 4227373) (.fork (leaf 4243757) (leaf 4292909))) (.fork (leaf 4309293) (.fork (leaf 4210991) (leaf 4260143))))) (.fork (.fork (.fork (leaf 4210995) (.fork (leaf 4243763) (leaf 4276531))) (.fork (leaf 4325683) (.fork (leaf 4358451) (leaf 4227381)))) (.fork (.fork (leaf 4243765) (.fork (leaf 4276533) (leaf 4358453))) (.fork (leaf 4210999) (.fork (leaf 4260151) (leaf 4227393)))))) (.fork (.fork (.fork (.fork (leaf 4292929) (.fork (leaf 4211015) (leaf 4227401))) (.fork (leaf 4309321) (.fork (leaf 4211019) (leaf 4309323)))) (.fork (.fork (leaf 4227405) (.fork (leaf 4243789) (leaf 4309325))) (.fork (leaf 4227409) (.fork (leaf 4260177) (leaf 4292945))))) (.fork (.fork (.fork (leaf 4211027) (.fork (leaf 4276563) (leaf 4342099))) (.fork (leaf 4227413) (.fork (leaf 4243797) (leaf 4276565)))) (.fork (.fork (leaf 4342101) (.fork (leaf 4211031) (leaf 4260183))) (.fork (leaf 4227421) (.fork (leaf 4243805) (leaf 4211043)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243811) (.fork (leaf 4276579) (leaf 4309347))) (.fork (leaf 4227433) (.fork (leaf 4260201) (leaf 4309353)))) (.fork (.fork (leaf 4227437) (.fork (leaf 4211055) (leaf 4227449))) (.fork (leaf 4260217) (.fork (leaf 4325753) (leaf 4358521))))) (.fork (.fork (.fork (leaf 4211067) (.fork (leaf 4243835) (leaf 4292987))) (.fork (leaf 4358523) (.fork (leaf 4227453) (leaf 4243837)))) (.fork (.fork (leaf 4292989) (.fork (leaf 4211071) (leaf 4260223))) (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451)))))) (.fork (.fork (.fork (.fork (leaf 4465183) (.fork (leaf 4473219) (leaf 4497955))) (.fork (leaf 4530727) (.fork (leaf 4538755) (leaf 4563499)))) (.fork (.fork (leaf 4407695) (.fork (leaf 4456847) (leaf 4424081))) (.fork (leaf 4456849) (.fork (leaf 4489617) (leaf 4506001))))) (.fork (.fork (.fork (leaf 4538769) (.fork (leaf 4424085) (leaf 4440469))) (.fork (leaf 4407703) (.fork (leaf 4424089) (leaf 4456857)))) (.fork (.fork (leaf 4473241) (.fork (leaf 4522393) (leaf 4407707))) (.fork (leaf 4440475) (.fork (leaf 4489627) (leaf 4538779))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4424093) (.fork (leaf 4440477) (leaf 4424101))) (.fork (leaf 4440485) (.fork (leaf 4456871) (leaf 4424105)))) (.fork (.fork (leaf 4456873) (.fork (leaf 4473257) (leaf 4407723))) (.fork (leaf 4440493) (.fork (leaf 4407727) (leaf 4407731))))) (.fork (.fork (.fork (leaf 4473267) (.fork (leaf 4424117) (leaf 4440501))) (.fork (leaf 4407735) (.fork (leaf 4456887) (leaf 4473273)))) (.fork (.fork (leaf 4440509) (.fork (leaf 4424129) (leaf 4456897))) (.fork (leaf 4489665) (.fork (leaf 4522433) (leaf 4555201)))))) (.fork (.fork (.fork (.fork (leaf 4424133) (.fork (leaf 4440517) (leaf 4407751))) (.fork (leaf 4456903) (.fork (leaf 4473287) (leaf 4424137)))) (.fork (.fork (leaf 4473289) (.fork (leaf 4506057) (leaf 4407763))) (.fork (leaf 4440533) (.fork (leaf 4473305) (leaf 4424157))))) (.fork (.fork (.fork (leaf 4440541) (.fork (leaf 4407775) (leaf 4456927))) (.fork (leaf 4489695) (.fork (leaf 4424161) (leaf 4489697)))) (.fork (.fork (leaf 4522465) (.fork (leaf 4538849) (leaf 4407779))) (.fork (.fork (leaf 4440547) (leaf 4473315)) (.fork (leaf 4555235) (leaf 4424173))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440557) (.fork (leaf 4407791) (leaf 4456943))) (.fork (leaf 4424177) (.fork (leaf 4456945) (leaf 4489713)))) (.fork (.fork (leaf 4506097) (.fork (leaf 4555249) (leaf 4473337))) (.fork (leaf 4407803) (.fork (leaf 4440571) (leaf 4489723))))) (.fork (.fork (.fork (leaf 4555259) (.fork (leaf 9663807499) (leaf 9664815120))) (.fork (leaf 1204235) (.fork (leaf 10200743947) (leaf 10201686040)))) (.fork (.fork (leaf 1335307) (.fork (leaf 1138723) (leaf 1335435))) (.fork (leaf 11274616843) (.fork (leaf 11275427880) (leaf 11543085067)))))) (.fork (.fork (.fork (.fork (leaf 11677319179) (.fork (leaf 12080021515) (leaf 12214255627))) (.fork (leaf 1531915) (.fork (leaf 1597451) (leaf 1138755)))) (.fork (.fork (leaf 1597579) (.fork (leaf 1794059) (leaf 15033171979))) (.fork (leaf 15033524320) (.fork (leaf 876555) (leaf 1925131))))) (.fork (.fork (.fork (leaf 1925259) (.fork (leaf 16107044875) (leaf 16107266160))) (.fork (leaf 942091) (.fork (leaf 1990667) (leaf 1138803)))) (.fork (.fork (leaf 1990795) (.fork (leaf 9663832080) (leaf 9866182672))) (.fork (leaf 83572547584016) (.fork (leaf 9663963152) (leaf 10939924496))))))) (.fork (.fork (.fork (.fork (.fork (leaf 92368640737296) (.fork (leaf 94567664025616) (leaf 95667175669776))) (.fork (leaf 98965710602256) (.fork (leaf 100065222246416) (leaf 9664159760)))) (.fork (.fork (leaf 12550537232) (.fork (leaf 9664225296) (leaf 13087408144))) (.fork (leaf 113259361976336) (.fork (leaf 116557896908816) (leaf 9664421904))))) (.fork (.fork (.fork (leaf 14698020880) (.fork (leaf 123154966773776) (leaf 9664552976))) (.fork (leaf 15771762704) (.fork (leaf 131951059927056) (leaf 9664618512)))) (.fork (.fork (leaf 16308633616) (.fork (leaf 10200743955) (leaf 10201751576))) (.fork (leaf 1335315) (.fork (leaf 1204259) (leaf 1335443)))))) (.fork (.fork (.fork (.fork (leaf 11275493416) (.fork (leaf 11543085075) (leaf 11543928876))) (.fork (leaf 11677319187) (.fork (leaf 11678146606) (leaf 12080021523)))) (.fork (.fork (leaf 12080799796) (.fork (leaf 12214255635) (leaf 12215017526))) (.fork (leaf 1531923) (.fork (leaf 1204283) (leaf 1532051))))) (.fork (.fork (.fork (leaf 1597459) (.fork (leaf 1204291) (leaf 1597587))) (.fork (leaf 13825630286) (.fork (leaf 14227767315) (leaf 14228283476)))) (.fork (.fork (leaf 1204315) (.fork (leaf 1794195) (leaf 15033171987))) (.fork (leaf 15033589856) (.fork (leaf 1925139) (leaf 1204331)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1925267) (.fork (leaf 16107044883) (leaf 16107331696))) (.fork (leaf 1990675) (.fork (leaf 1204339) (leaf 1990803)))) (.fork (.fork (leaf 10939990040) (.fork (leaf 92369177608216) (leaf 94568200896536))) (.fork (leaf 98966247473176) (.fork (leaf 100065759117336) (leaf 10201030680))))) (.fork (.fork (.fork (leaf 12550602776) (.fork (leaf 13087473688) (leaf 116558433779736))) (.fork (leaf 10201292824) (.fork (leaf 14698086424) (leaf 123155503644696)))) (.fork (.fork (leaf 10201423896) (.fork (leaf 15771828248) (leaf 131951596797976))) (.fork (leaf 10201489432) (.fork (leaf 16308699160) (leaf 11275624488)))))) (.fork (.fork (.fork (.fork (leaf 11543085091) (.fork (leaf 11544059948) (leaf 11677319203))) (.fork (leaf 11678277678) (.fork (leaf 12080021539) (leaf 12080930868)))) (.fork (.fork (leaf 12214255651) (.fork (leaf 12215148598) (leaf 483363))) (.fork (leaf 1531939) (.fork (leaf 1335355) (leaf 1532067))))) (.fork (.fork (.fork (leaf 1597475) (.fork (leaf 1335363) (leaf 14227767331))) (.fork (leaf 14228414548) (.fork (leaf 1335387) (leaf 1794211)))) (.fork (.fork (leaf 15033172003) (.fork (leaf 15033720928) (leaf 1925155))) (.fork (leaf 1335403) (.fork (leaf 1925283) (leaf 16107044899))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16107462768) (.fork (leaf 1990691) (leaf 1335411))) (.fork (leaf 1990819) (.fork (leaf 94569274638376) (leaf 95668786282536)))) (.fork (.fork (leaf 98967321215016) (.fork (leaf 100066832859176) (leaf 11274772520))) (.fork (leaf 12550733864) (.fork (leaf 13087604776) (leaf 116559507521576))))) (.fork (.fork (.fork (leaf 11275034664) (.fork (leaf 14698217512) (leaf 123156577386536))) (.fork (leaf 11275165736) (.fork (leaf 15771959336) (leaf 131952670539816)))) (.fork (.fork (leaf 11275231272) (.fork (leaf 16308830248) (leaf 100067101294636))) (.fork (leaf 11543207980) (.fork (leaf 13087637548) (leaf 116559775957036)))))) (.fork (.fork (.fork (.fork (leaf 123156845821996) (.fork (leaf 131952938975276) (leaf 16308863020))) (.fork (leaf 98967723868206) (.fork (leaf 11677425710) (leaf 12550783022)))) (.fork (.fork (leaf 13087653934) (.fork (leaf 116559910174766) (leaf 123156980039726))) (.fork (leaf 15772008494) (.fork (leaf 131953073193006) (leaf 11677884462))))) (.fork (.fork (.fork (leaf 16308879406) (.fork (leaf 100067638165556) (leaf 12080078900))) (.fork (leaf 12550832180) (.fork (leaf 13087703092) (leaf 116560312827956)))) (.fork (.fork (leaf 12080341044) (.fork (leaf 14698315828) (leaf 123157382692916))) (.fork (leaf 12080472116) (.fork (leaf 131953475846196) (leaf 12080537652))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16308928564) (.fork (leaf 12214296630) (leaf 12550848566))) (.fork (leaf 13087719478) (.fork (leaf 113261912113206) (leaf 116560447045686)))) (.fork (.fork (leaf 12214558774) (.fork (leaf 123157516910646) (leaf 12214689846))) (.fork (leaf 15772074038) (.fork (leaf 131953610063926) (leaf 12214755382))))) (.fork (.fork (.fork (leaf 16308944950) (.fork (leaf 548923) (leaf 1597499))) (.fork (leaf 1531971) (.fork (leaf 1597627) (leaf 14227767355)))) (.fork (.fork (leaf 14228611156) (.fork (leaf 1531995) (leaf 15033172027))) (.fork (leaf 15033917536) (.fork (leaf 876603) (leaf 1925179)))))) (.fork (.fork (.fork (.fork (leaf 1532011) (.fork (leaf 1925307) (leaf 16107044923))) (.fork (leaf 16107659376) (.fork (leaf 942139) (leaf 1990715)))) (.fork (.fork (leaf 1532019) (.fork (leaf 1990843) (leaf 14227767363))) (.fork (leaf 14228676692) (.fork (leaf 745539) (leaf 1597531))))) (.fork (.fork (.fork (leaf 1794243) (.fork (leaf 15033172035) (leaf 15033983072))) (.fork (leaf 1925187) (.fork (leaf 1597547) (leaf 1925315)))) (.fork (.fork (leaf 16107044931) (.fork (leaf 16107724912) (leaf 1990723))) (.fork (leaf 1597555) (.fork (leaf 1990851) (leaf 13825368142))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16309141582) (.fork (leaf 14227824724) (leaf 14227955796))) (.fork (leaf 131955623329876) (.fork (leaf 14228021332) (leaf 16309190740)))) (.fork (.fork (leaf 15033172059) (.fork (leaf 15034179680) (leaf 876635))) (.fork (leaf 1925211) (.fork (leaf 1794155) (leaf 16107044955))))) (.fork (.fork (.fork (leaf 16107921520) (.fork (leaf 1990747) (leaf 1794163))) (.fork (leaf 15033262176) (.fork (leaf 15772418144) (leaf 131956428636256)))) (.fork (.fork (leaf 15033327712) (.fork (leaf 16309289056) (leaf 16107044971))) (.fork (leaf 16108052592) (.fork (leaf 1990763) (leaf 1925235)))))) (.fork (.fork (.fork (.fork (leaf 16107069552) (.fork (leaf 16309420144) (leaf 113))) (.fork (leaf 97) (.fork (leaf 17) (leaf 1275109379)))) (.fork (.fork (leaf 2348867587) (.fork (leaf 4496351235) (leaf 2348965891))) (.fork (leaf 4496449539) (.fork (leaf 9866092675) (leaf 13087318147))))) (.fork (.fork (.fork (leaf 10939850883) (.fork (leaf 13087334531) (leaf 37934560485379))) (.fork (leaf 78582687194285503361908741) (.fork (leaf 108311090339971) (leaf 90719709601923)))) (.fork (.fork (leaf 117273036364967636236304517) (.fork (leaf 8246941245443) (leaf 12645390409731))) (.fork (leaf 21441483431939) (.fork (leaf 109410601984131) (leaf 91819355463811)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 40134925950981) (.fork (leaf 40134926082057) (leaf 92919001325703))) (.fork (leaf 92919001325701) (.fork (leaf 118482109704489460334379140) (leaf 118482109776547054372307076)))) (.fork (.fork (leaf 118482109776551452418818180) (.fork (leaf 118482109776551452888604806) (leaf 41233498071043))) (.fork (leaf 43433863667727) (.fork (leaf 81604190059559036492267526) (leaf 81605370651179753903570950))))) (.fork (.fork (.fork (leaf 96217938911367) (.fork (leaf 113810124955783) (leaf 113811198697607))) (.fork (leaf 113811198828687) (.fork (leaf 120294539230241169366663302) (leaf 120295719821861886777966726)))) (.fork (.fork (leaf 120295719893919480815894662) (.fork (leaf 120295719893927177464438922) (leaf 114910844559503))) (.fork (leaf 45631544647683) (.fork (leaf 116008879808643) (leaf 29139004465157)))))) (.fork (.fork (.fork (.fork (leaf 46731190509573) (.fork (leaf 99516339658901) (leaf 99516339626117))) (.fork (leaf 117108525670533) (.fork (leaf 84022336846697872777953286) (leaf 100615985504407)))) (.fork (.fork (leaf 122713866609000723063652486) (.fork (leaf 119307280507029) (leaf 119307280507017))) (.fork (leaf 119309428007063) (.fork (leaf 101715094446217) (leaf 119307280490633))))) (.fork (.fork (.fork (leaf 3959660571) (.fork (leaf 6107144219) (leaf 3959676955))) (.fork (leaf 6107160603) (.fork (leaf 3959644179) (leaf 6107127827)))) (.fork (.fork (leaf 3959644171) (.fork (leaf 6107127819) (leaf 6107389979))) (.fork (leaf 14698127515) (.fork (leaf 14698143899) (leaf 51129505521691))))))) (.fork (.fork (.fork (.fork (.fork (leaf 15944730714125) (.fork (leaf 51129237069845) (leaf 18144022454295))) (.fork (leaf 17044242358287) (.fork (leaf 34636696870935) (leaf 52228882915351)))) (.fork (.fork (leaf 105014032031895) (.fork (leaf 54428308889603) (leaf 54428711542787))) (.fork (leaf 124806046703747) (.fork (leaf 124806583574659) (leaf 55528357404677))))) (.fork (.fork (.fork (leaf 125905692598437) (.fork (leaf 125906229436549) (leaf 126945623585573977877397636))) (.fork (leaf 88859811084653856798556166) (.fork (leaf 96218610196615) (leaf 127005338443943)))) (.fork (.fork (leaf 127550160291368085226799238) (.fork (leaf 92919941079177) (leaf 128104447402149))) (.fork (leaf 128152926073696271925018760) (.fork (leaf 128154696997159993552978084) (leaf 90068884532266470469812234)))))) (.fork (.fork (.fork (.fork (leaf 128759233702948603344208010) (.fork (leaf 24741897609229) (leaf 59926403964965))) (.fork (leaf 33538124849165) (.fork (leaf 59927477723173) (leaf 90673421184014633310388236)))) (.fork (.fork (leaf 130304812884139) (.fork (leaf 130304812884133) (leaf 129363770354696766184784012))) (.fork (leaf 129363770408741611182047372) (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894))))) (.fork (.fork (.fork (leaf 91277957880799342247591950) (.fork (leaf 96218744414351) (leaf 105015105904783))) (.fork (leaf 131403384971407) (.fork (leaf 105015105872015) (leaf 131404458746023)))) (.fork (.fork (leaf 131403384938639) (.fork (leaf 131404458745999) (leaf 103915996995733))) (.fork (.fork (leaf 99517816152213) (leaf 134702322573461)) (.fork (leaf 103915996881045) (leaf 134702322458773)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 93696104730989123407855654) (.fork (leaf 105015642841255) (leaf 105015642841239))) (.fork (leaf 135802505322675) (.fork (leaf 100617327796375) (leaf 105015642742935)))) (.fork (.fork (leaf 135802505322663) (.fork (leaf 135802505322647) (leaf 132386453901671256282251430))) (.fork (leaf 35737953558581) (.fork (leaf 35737953558553) (leaf 35737953542169))))) (.fork (.fork (.fork (leaf 136902151184567) (.fork (leaf 136902151184553) (leaf 136902151184537))) (.fork (leaf 68723839311917) (.fork (leaf 139101174472877) (leaf 139101174472861)))) (.fork (.fork (leaf 69823350956087) (.fork (leaf 106115691307167) (leaf 140200686117039))) (.fork (leaf 140200686117023) (.fork (leaf 134804600693310393056346270) (leaf 4362592313)))))) (.fork (.fork (.fork (.fork (leaf 4362575929) (.fork (leaf 4362543137) (leaf 8657575993))) (.fork (leaf 12953575601) (.fork (leaf 54430456635395) (leaf 54430590853123)))) (.fork (.fork (leaf 54430859288579) (.fork (leaf 54431396159491) (leaf 124808194449539))) (.fork (leaf 124808731320451) (.fork (leaf 55530505183301) (leaf 55530505150469))))) (.fork (.fork (.fork (leaf 125908377182341) (.fork (leaf 136616439954784637960077444) (leaf 136617030250594996665729156))) (.fork (leaf 56630151028807) (.fork (leaf 43435608825863) (leaf 47833655336967)))) (.fork (.fork (leaf 127007486173319) (.fork (leaf 137220976660575446774595718) (leaf 137221566992414602499211398))) (.fork (leaf 44535120453701) (.fork (leaf 57729259986953) (leaf 57729259970569))))))) (.fork (.fork (.fork (.fork (.fork (leaf 99135164195684672269221896) (.fork (leaf 99135754491495030974873608) (leaf 99135754527527676485877768))) (.fork (leaf 58829174317131) (.fork (leaf 138430640403998419151503498) (leaf 44535388921925)))) (.fork (.fork (leaf 51132727140365) (.fork (leaf 59928820162573) (leaf 100344237589254090412032012))) (.fork (leaf 100344827885064449117683724) (.fork (leaf 100344827939109294114947084) (leaf 1695823))))) (.fork (.fork (.fork (leaf 61029271330891) (.fork (leaf 100949364644900102929465414) (leaf 100948774286038799349235726))) (.fork (leaf 100949364581849158054887438) (.fork (leaf 100949364644900102929465358) (leaf 100949364644900102929432590)))) (.fork (.fork (leaf 100949364644899552838074382) (.fork (leaf 139639713815582235803861190) (leaf 1712209))) (.fork (leaf 132506252353743) (.fork (leaf 123709085573265) (leaf 132505178595473)))))) (.fork (.fork (.fork (.fork (leaf 64327672045589) (.fork (leaf 134705007239381) (leaf 121510599237781))) (.fork (leaf 134705007206549) (.fork (leaf 141453323896930263275028676) (leaf 141452438435198677238186132)))) (.fork (.fork (leaf 141453323896930263275028628) (.fork (leaf 141453323878914215296663700) (leaf 141453323896930263274913940))) (.fork (leaf 65427317907539) (.fork (leaf 65426780905495) (leaf 103367511432038389123694614))))) (.fork (.fork (.fork (leaf 48934106603593) (.fork (leaf 66526426882121) (leaf 66526426865737))) (.fork (leaf 136904298930389) (.fork (leaf 136904298930329) (leaf 142662397308512430458568904)))) (.fork (.fork (leaf 142662397276985583665217688) (.fork (leaf 1794139) (leaf 67626072629275))) (.fork (leaf 139103053717661) (.fork (leaf 123710025212121) (leaf 123710025212113)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123710025179345) (.fork (leaf 123709890961617) (leaf 141302345441489))) (.fork (leaf 145080544100153216969932960) (.fork (leaf 6778806339) (leaf 6913024067)))) (.fork (.fork (leaf 6913024035) (.fork (leaf 7718396003) (leaf 7718330403))) (.fork (leaf 6644326435) (.fork (leaf 15369789635) (leaf 15369789603))))) (.fork (.fork (.fork (leaf 15504007363) (.fork (leaf 15504007331) (leaf 15235309731))) (.fork (leaf 64328745918563) (.fork (leaf 107598678076773038304034852) (leaf 134705812644067)))) (.fork (.fork (leaf 134705544192197) (.fork (leaf 134705544192165) (leaf 146289027247455171178430628))) (.fork (leaf 65428391780451) (.fork (leaf 65427854876743) (leaf 56631493189671)))))) (.fork (.fork (.fork (.fork (leaf 108203214782563847118569510) (.fork (leaf 135805324288227) (leaf 128108608643271))) (.fork (leaf 135805190037703) (.fork (leaf 135805190037671) (leaf 127008828350631)))) (.fork (.fork (leaf 146893563953245979992965286) (.fork (leaf 57731273269289) (leaf 57731139051561))) (.fork (leaf 66527500509225) (.fork (leaf 136905372803303) (leaf 136904835915945))))) (.fork (.fork (.fork (leaf 136905372803301) (.fork (leaf 136905372803241) (leaf 147498100659037338362216648))) (.fork (leaf 147497805479605312215908520) (.fork (leaf 147498100627510491568734376) (leaf 147498100659037338361987240)))) (.fork (.fork (leaf 67627280851043) (.fork (leaf 67627415068771) (leaf 67627146567755))) (.fork (leaf 148707174052606756505026764) (.fork (leaf 148706731317236538923385004) (leaf 61029808201775))))))) (.fork (.fork (.fork (.fork (.fork (leaf 69826438094895) (.fork (leaf 110621361578709332567834670) (leaf 132507191861423))) (.fork (leaf 149311194236051052899713198) (.fork (leaf 132507192107217) (leaf 132507192074449)))) (.fork (.fork (leaf 141303419347153) (.fork (leaf 141303419314385) (leaf 149916247450678124873580720))) (.fork (leaf 138005018599635) (.fork (leaf 112434676543674628493180980) (leaf 139104933028069))))) (.fork (.fork (.fork (leaf 139104933028021) (.fork (leaf 136905641074869) (leaf 139104664330421))) (.fork (leaf 134705544077493) (.fork (leaf 151125025727869210456785108) (leaf 151125025727869210456785076)))) (.fork (.fork (leaf 151124878140404171691163828) (.fork (leaf 151125025714356761367576756) (leaf 2023543))) (.fork (leaf 69826975031351) (.fork (leaf 140204444672183) (leaf 136905775440055)))))) (.fork (.fork (.fork (.fork (leaf 140204310323383) (.fork (leaf 151729562424653919393988822) (leaf 151729562420147570182111414))) (.fork (leaf 2039929) (.fork (leaf 66528440393785) (leaf 66528306077753)))) (.fork (.fork (leaf 113643749955258445950943320) (.fork (leaf 113643749955258445950943288) (leaf 136905775554793))) (.fork (leaf 136905775554777) (.fork (leaf 136905775456473) (leaf 136905775325369))))) (.fork (.fork (.fork (leaf 136904835801273) (.fork (leaf 152334099125940578825207992) (leaf 152334099125940578019901624))) (.fork (leaf 152334099125939478508273848) (.fork (leaf 8389615723) (leaf 8389615707)))) (.fork (.fork (leaf 8523833435) (.fork (leaf 8255266907) (leaf 8255266875))) (.fork (.fork (leaf 16980599003) (leaf 16846250203)) (.fork (leaf 16846250171) (leaf 68727732084829))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 139105067245757) (.fork (leaf 153543024963568506460930236) (leaf 70927023825007))) (.fork (leaf 140204578889919) (.fork (leaf 154147487882384119948886206) (leaf 141303956119745)))) (.fork (.fork (leaf 4227333) (.fork (leaf 4243717) (leaf 4309253))) (.fork (leaf 4210959) (.fork (leaf 4210967) (leaf 4292895))))) (.fork (.fork (.fork (leaf 4309287) (.fork (leaf 4358441) (leaf 4358445))) (.fork (leaf 4292911) (.fork (leaf 4325685) (leaf 4276535)))) (.fork (.fork (leaf 4358455) (.fork (leaf 4260169) (leaf 4276553))) (.fork (leaf 4342089) (.fork (leaf 4292939) (leaf 4292941)))))) (.fork (.fork (.fork (.fork (leaf 4342093) (.fork (leaf 4211023) (leaf 4260175))) (.fork (leaf 4292943) (.fork (leaf 4243795) (leaf 4325715)))) (.fork (.fork (leaf 4276567) (.fork (leaf 4325719) (leaf 4342103))) (.fork (leaf 4325725) (.fork (leaf 4227429) (leaf 4243813))))) (.fork (.fork (.fork (leaf 4276581) (.fork (leaf 4211047) (leaf 4276583))) (.fork (leaf 4243821) (.fork (leaf 4227445) (leaf 4243829)))) (.fork (.fork (leaf 4505987) (.fork (leaf 4424069) (leaf 4440453))) (.fork (leaf 4424073) (.fork (leaf 4456841) (leaf 4473225))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4505999) (.fork (leaf 4538767) (leaf 4456855))) (.fork (leaf 4473239) (.fork (leaf 4522395) (leaf 4522397)))) (.fork (.fork (leaf 4407719) (.fork (leaf 4506025) (leaf 4440491))) (.fork (leaf 4489643) (.fork (leaf 4506027) (leaf 4424109))))) (.fork (.fork (.fork (leaf 4489645) (.fork (leaf 4506029) (leaf 4456879))) (.fork (leaf 4440499) (.fork (leaf 4522419) (leaf 4424125)))) (.fork (.fork (leaf 4407743) (.fork (leaf 4456895) (leaf 4489663))) (.fork (leaf 4555199) (.fork (leaf 4407755) (leaf 4489675)))))) (.fork (.fork (.fork (.fork (leaf 4506059) (.fork (leaf 4407759) (leaf 4456911))) (.fork (leaf 4473299) (.fork (leaf 4522451) (leaf 4424149)))) (.fork (.fork (leaf 4424153) (.fork (leaf 4456921) (leaf 4522457))) (.fork (leaf 4522463) (.fork (leaf 4538847) (leaf 4456929))))) (.fork (.fork (.fork (leaf 4506083) (.fork (leaf 4440549) (leaf 4407783))) (.fork (leaf 4424169) (.fork (leaf 4456937) (leaf 4473321)))) (.fork (.fork (leaf 4506089) (.fork (leaf 4489709) (leaf 4555247))) (.fork (leaf 4424181) (.fork (leaf 4440565) (leaf 4473333)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407799) (.fork (leaf 4456951) (leaf 4473335))) (.fork (leaf 4424185) (.fork (leaf 4522489) (leaf 4522491)))) (.fork (.fork (leaf 4424189) (.fork (leaf 4440573) (leaf 4407807))) (.fork (leaf 4456959) (.fork (leaf 286731) (leaf 483339))))) (.fork (.fork (.fork (leaf 1138747) (.fork (leaf 1532043) (leaf 548875))) (.fork (leaf 13422362635) (.fork (leaf 13825064971) (leaf 13825564750)))) (.fork (.fork (leaf 14227767307) (.fork (leaf 1138779) (leaf 1138795))) (.fork (leaf 109960827043856) (.fork (leaf 286739) (leaf 11274616851)))))) (.fork (.fork (.fork (.fork (leaf 483347) (.fork (leaf 548883) (leaf 13422362643))) (.fork (leaf 13422977096) (.fork (leaf 13825064979) (leaf 1794067)))) (.fork (.fork (leaf 876563) (.fork (leaf 942099) (leaf 10200834072))) (.fork (leaf 95667712540696) (.fork (leaf 10201096216) (leaf 109961363914776))))) (.fork (.fork (.fork (leaf 113259898847256) (.fork (leaf 11274616867) (leaf 13422362659))) (.fork (leaf 13423108168) (.fork (leaf 13825064995) (leaf 13825761358)))) (.fork (.fork (leaf 745507) (.fork (leaf 1794083) (leaf 876579))) (.fork (leaf 942115) (.fork (leaf 11274838056) (leaf 109962437656616))))))) (.fork (.fork (.fork (.fork (.fork (leaf 113260972589096) (.fork (leaf 11543273516) (leaf 109962706092076))) (.fork (leaf 113261241024556) (.fork (leaf 11543470124) (leaf 11543601196)))) (.fork (.fork (leaf 11543666732) (.fork (leaf 109962840309806) (leaf 113261375242286))) (.fork (leaf 11677687854) (.fork (leaf 11677818926) (leaf 12080144436))))) (.fork (.fork (.fork (leaf 109963242962996) (.fork (leaf 113261777895476) (leaf 15772057652))) (.fork (leaf 12214362166) (.fork (leaf 109963377180726) (leaf 13422362683)))) (.fork (.fork (leaf 13423304776) (.fork (leaf 13825065019) (leaf 13825957966))) (.fork (leaf 1794107) (.fork (leaf 13422362691) (leaf 13423370312)))))) (.fork (.fork (.fork (.fork (leaf 13825065027) (.fork (leaf 13826023502) (leaf 1794115))) (.fork (leaf 876611) (.fork (leaf 942147) (leaf 113263120072776)))) (.fork (.fork (leaf 116561655005256) (.fork (leaf 13422518344) (leaf 14698479688))) (.fork (leaf 123158724870216) (.fork (leaf 13422649416) (leaf 15772221512))))) (.fork (.fork (.fork (leaf 131954818023496) (.fork (leaf 13422714952) (leaf 16309092424))) (.fork (leaf 116562057658446) (.fork (leaf 13825171534) (leaf 14698528846)))) (.fork (.fork (leaf 123159127523406) (.fork (leaf 13825302606) (leaf 15772270670))) (.fork (.fork (leaf 131955220676686) (leaf 123159530176596)) (.fork (leaf 1925339) (leaf 942171))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem bankLink {f : Nat → Bool} (m : CertH5.Model f) (extraU0 : Valid f (neg 56)) (extraU1 : Valid f (neg 48)) (extraU2 : Valid f (pos 38)) (extraU3 : Valid f (neg 8)) :
    Replay.Claims f bank :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)), ⟨(m.pinC 0 1 (by decide)), (m.upC 0 0 [1, 2] (by decide))⟩⟩, ⟨(m.upC 0 0 [1, 4] (by decide)), ⟨(m.upC 0 0 [1, 16] (by decide)), (m.upC 0 0 [1, 32] (by decide))⟩⟩⟩, ⟨⟨(m.upC 0 0 [4, 16] (by decide)), ⟨(m.upC 0 0 [4, 32] (by decide)), (m.upC 0 1 [1, 2] (by decide))⟩⟩, ⟨(m.upC 0 1 [1, 16] (by decide)), ⟨(m.upC 0 1 [2, 8] (by decide)), (m.upC 0 1 [4, 16] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 0 1 [4, 32] (by decide)), ⟨(m.upC 0 1 [8, 32] (by decide)), (m.upC 0 1 [16, 32] (by decide))⟩⟩, ⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)), ⟨(m.sepC 1 (by decide)), (m.upC 1 0 [0, 3, 5] (by decide))⟩⟩⟩, ⟨⟨(m.upC 1 0 [0, 3, 9] (by decide)), ⟨(m.upC 1 0 [0, 3, 17] (by decide)), (m.upC 1 0 [0, 3, 33] (by decide))⟩⟩, ⟨(m.upC 1 0 [0, 5, 9] (by decide)), ⟨(m.upC 1 0 [0, 5, 17] (by decide)), (m.upC 1 0 [0, 9, 17] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 1 0 [0, 17, 33] (by decide)), ⟨(m.upC 1 1 [0, 3, 9] (by decide)), (m.upC 1 1 [0, 3, 17] (by decide))⟩⟩, ⟨(m.upC 1 1 [0, 9, 33] (by decide)), ⟨(m.upC 1 1 [0, 17, 33] (by decide)), (m.upC 2 0 [3, 0, 34] (by decide))⟩⟩⟩, ⟨⟨(m.upC 2 0 [0, 6, 34] (by decide)), ⟨(m.upC 2 0 [0, 10, 18] (by decide)), (m.upC 2 0 [0, 18, 34] (by decide))⟩⟩, ⟨(m.upC 2 1 [3, 0, 6] (by decide)), ⟨(m.upC 2 1 [3, 0, 10] (by decide)), (m.upC 2 1 [3, 0, 18] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 2 1 [0, 6, 10] (by decide)), ⟨(m.upC 2 1 [0, 6, 18] (by decide)), (m.upC 2 1 [0, 6, 34] (by decide))⟩⟩, ⟨(m.upC 2 1 [0, 10, 34] (by decide)), ⟨(m.upC 2 1 [0, 18, 34] (by decide)), (m.sepC 3 (by decide))⟩⟩⟩, ⟨⟨(m.upC 3 0 [1, 11, 19] (by decide)), ⟨(m.upC 3 0 [1, 11, 35] (by decide)), (m.upC 3 1 [2, 7, 11] (by decide))⟩⟩, ⟨(m.upC 3 1 [2, 7, 19] (by decide)), ⟨(m.upC 3 1 [2, 7, 35] (by decide)), (m.upC 3 1 [2, 11, 35] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 3 1 [2, 19, 35] (by decide)), ⟨(m.upC 3 1 [1, 7, 11] (by decide)), (m.upC 3 1 [1, 7, 19] (by decide))⟩⟩, ⟨(m.upC 3 1 [1, 7, 35] (by decide)), ⟨(m.upC 3 1 [1, 11, 35] (by decide)), (m.upC 3 1 [1, 19, 35] (by decide))⟩⟩⟩, ⟨⟨(m.upC 3 1 [7, 11, 19] (by decide)), ⟨(m.upC 3 1 [7, 11, 35] (by decide)), (m.upC 3 1 [7, 19, 35] (by decide))⟩⟩, ⟨(m.upC 3 1 [11, 19, 35] (by decide)), ⟨(m.sepC 4 (by decide)), (m.upC 4 0 [5, 0, 12] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 4 0 [6, 0, 12] (by decide)), ⟨(m.upC 4 0 [0, 12, 20] (by decide)), (m.upC 4 1 [6, 0, 12] (by decide))⟩⟩, ⟨(m.upC 5 0 [1, 13, 37] (by decide)), ⟨(m.upC 5 0 [1, 21, 37] (by decide)), (m.upC 5 0 [13, 21, 37] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 6 (by decide)), ⟨(m.upC 6 1 [7, 2, 14] (by decide)), (m.upC 6 1 [7, 2, 22] (by decide))⟩⟩, ⟨(m.upC 6 1 [7, 2, 38] (by decide)), ⟨(m.upC 6 1 [7, 14, 22] (by decide)), (m.upC 6 1 [7, 14, 38] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 6 1 [7, 22, 38] (by decide)), ⟨(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)), (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))⟩⟩, ⟨(m.sepC 8 (by decide)), ⟨(m.upC 8 0 [9, 12, 0] (by decide)), (m.upC 8 0 [10, 12, 0] (by decide))⟩⟩⟩, ⟨⟨(m.upC 8 0 [12, 0, 24] (by decide)), ⟨(m.upC 8 1 [9, 12, 0] (by decide)), (m.upC 8 1 [10, 12, 0] (by decide))⟩⟩, ⟨(m.upC 8 1 [12, 0, 24] (by decide)), ⟨(m.sepC 9 (by decide)), (m.upC 9 0 [11, 13, 1] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 9 0 [11, 13, 25] (by decide)), ⟨(m.upC 9 0 [11, 13, 41] (by decide)), (m.upC 9 0 [11, 1, 25] (by decide))⟩⟩, ⟨(m.upC 9 0 [11, 1, 41] (by decide)), ⟨(m.upC 9 0 [11, 25, 41] (by decide)), (m.upC 9 0 [13, 25, 41] (by decide))⟩⟩⟩, ⟨⟨(m.upC 9 0 [1, 25, 41] (by decide)), ⟨(m.upC 9 1 [11, 13, 1] (by decide)), (m.upC 9 1 [11, 13, 41] (by decide))⟩⟩, ⟨(m.upC 9 1 [11, 1, 25] (by decide)), ⟨(m.upC 9 1 [11, 1, 41] (by decide)), (m.upC 9 1 [11, 25, 41] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 9 1 [13, 25, 41] (by decide)), ⟨(m.lowC 9 1 [8, 11, 1, 25, 41] (by decide)), (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))⟩⟩, ⟨(m.sepC 10 (by decide)), ⟨(m.upC 10 0 [11, 14, 26] (by decide)), (m.upC 10 0 [11, 14, 42] (by decide))⟩⟩⟩, ⟨⟨(m.upC 10 0 [11, 2, 26] (by decide)), ⟨(m.upC 10 0 [11, 2, 42] (by decide)), (m.upC 10 0 [11, 26, 42] (by decide))⟩⟩, ⟨(m.upC 10 0 [14, 26, 42] (by decide)), ⟨(m.upC 10 1 [11, 14, 2] (by decide)), (m.upC 10 1 [11, 2, 26] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 10 1 [8, 14, 2, 26, 42] (by decide)), ⟨(m.sepC 11 (by decide)), (m.upC 11 0 [10, 9, 15] (by decide))⟩⟩, ⟨(m.upC 11 0 [10, 9, 3] (by decide)), ⟨(m.upC 11 0 [10, 15, 3] (by decide)), (m.upC 11 0 [10, 15, 43] (by decide))⟩⟩⟩, ⟨⟨(m.upC 11 0 [9, 15, 43] (by decide)), ⟨(m.upC 11 0 [15, 3, 43] (by decide)), (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))⟩⟩, ⟨(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)), ⟨(m.lowC 11 0 [10, 9, 3, 27, 43] (by decide)), (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)), ⟨(m.upC 11 1 [10, 9, 3] (by decide)), (m.upC 11 1 [9, 27, 43] (by decide))⟩⟩, ⟨(m.upC 11 1 [3, 27, 43] (by decide)), ⟨(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)), (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)), ⟨(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)), (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))⟩⟩, ⟨(m.pinC 12 0 (by decide)), ⟨(m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)), (m.upC 12 1 [13, 14] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 12 1 [13, 8] (by decide)), ⟨(m.upC 12 1 [13, 28] (by decide)), (m.upC 12 1 [14, 8] (by decide))⟩⟩, ⟨(m.upC 12 1 [14, 28] (by decide)), ⟨(m.upC 12 1 [8, 28] (by decide)), (m.upC 12 1 [8, 44] (by decide))⟩⟩⟩, ⟨⟨(m.upC 12 1 [28, 44] (by decide)), ⟨(m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)), (m.sepC 13 (by decide))⟩⟩, ⟨(m.upC 13 0 [12, 29, 45] (by decide)), ⟨(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)), (m.upC 13 1 [12, 9, 29] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 13 1 [12, 9, 45] (by decide)), ⟨(m.upC 13 1 [12, 29, 45] (by decide)), (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))⟩⟩, ⟨(m.sepC 14 (by decide)), ⟨(m.upC 14 0 [12, 30, 46] (by decide)), (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))⟩⟩⟩, ⟨⟨(m.upC 14 1 [12, 10, 6] (by decide)), ⟨(m.upC 14 1 [12, 10, 46] (by decide)), (m.upC 14 1 [12, 6, 30] (by decide))⟩⟩, ⟨(m.upC 14 1 [12, 6, 46] (by decide)), ⟨(m.upC 14 1 [12, 30, 46] (by decide)), (m.sepC 15 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 15 0 [14, 11, 31] (by decide)), ⟨(m.upC 15 0 [13, 11, 31] (by decide)), (m.upC 15 1 [14, 7, 31] (by decide))⟩⟩, ⟨(m.upC 15 1 [14, 31, 47] (by decide)), ⟨(m.upC 15 1 [13, 7, 31] (by decide)), (m.upC 15 1 [13, 31, 47] (by decide))⟩⟩⟩, ⟨⟨(m.upC 15 1 [11, 7, 31] (by decide)), ⟨(m.upC 15 1 [11, 31, 47] (by decide)), (m.upC 15 1 [7, 31, 47] (by decide))⟩⟩, ⟨(m.sepC 16 (by decide)), ⟨(m.upC 16 0 [18, 0, 48] (by decide)), (m.upC 16 0 [24, 0, 48] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 16 1 [17, 0, 48] (by decide)), ⟨(m.upC 16 1 [18, 0, 48] (by decide)), (m.sepC 17 (by decide))⟩⟩, ⟨(m.upC 17 0 [19, 21, 25] (by decide)), ⟨(m.upC 17 0 [19, 21, 1] (by decide)), (m.upC 17 0 [19, 21, 49] (by decide))⟩⟩⟩, ⟨⟨(m.upC 17 0 [19, 25, 1] (by decide)), ⟨(m.upC 17 0 [19, 25, 49] (by decide)), (m.upC 17 0 [19, 1, 49] (by decide))⟩⟩, ⟨(m.upC 17 0 [21, 25, 1] (by decide)), ⟨(m.upC 17 0 [21, 25, 49] (by decide)), (m.upC 17 1 [19, 21, 25] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 17 1 [19, 21, 1] (by decide)), ⟨(m.upC 17 1 [19, 25, 1] (by decide)), (m.upC 17 1 [19, 25, 49] (by decide))⟩⟩, ⟨(m.upC 17 1 [19, 1, 49] (by decide)), ⟨(m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)), (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 18 (by decide)), ⟨(m.upC 18 0 [19, 22, 26] (by decide)), (m.upC 18 0 [19, 22, 2] (by decide))⟩⟩, ⟨(m.upC 18 0 [19, 22, 50] (by decide)), ⟨(m.upC 18 0 [19, 26, 50] (by decide)), (m.upC 18 0 [19, 2, 50] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)), ⟨(m.upC 18 1 [19, 22, 26] (by decide)), (m.upC 18 1 [19, 26, 2] (by decide))⟩⟩, ⟨(m.upC 18 1 [19, 26, 50] (by decide)), ⟨(m.upC 18 1 [19, 2, 50] (by decide)), (m.upC 18 1 [22, 26, 2] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)), ⟨(m.sepC 19 (by decide)), (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))⟩⟩, ⟨(m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)), ⟨(m.lowC 19 0 [18, 17, 27, 3, 51] (by decide)), (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)), ⟨(m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)), (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))⟩⟩, ⟨(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)), ⟨(m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)), (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 21 (by decide)), ⟨(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)), (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))⟩⟩, ⟨(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)), ⟨(m.lowC 21 0 [20, 17, 29, 5, 53] (by decide)), (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)), ⟨(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)), (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))⟩⟩, ⟨(m.sepC 22 (by decide)), ⟨(m.upC 22 0 [20, 18, 30] (by decide)), (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)), ⟨(m.lowC 22 0 [20, 18, 30, 6, 54] (by decide)), (m.upC 22 1 [20, 18, 54] (by decide))⟩⟩, ⟨(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)), ⟨(m.sepC 23 (by decide)), (m.upC 23 0 [22, 21, 31] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 23 0 [22, 19, 31] (by decide)), ⟨(m.upC 23 0 [21, 19, 31] (by decide)), (m.upC 23 1 [22, 31, 7] (by decide))⟩⟩, ⟨(m.upC 23 1 [22, 31, 55] (by decide)), ⟨(m.upC 23 1 [21, 31, 7] (by decide)), (m.upC 23 1 [21, 31, 55] (by decide))⟩⟩⟩, ⟨⟨(m.upC 23 1 [19, 31, 7] (by decide)), ⟨(m.upC 23 1 [19, 31, 55] (by decide)), (m.upC 23 1 [31, 7, 55] (by decide))⟩⟩, ⟨(m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)), ⟨(m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)), (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)), ⟨(m.sepC 25 (by decide)), (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))⟩⟩, ⟨(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)), ⟨(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)), (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)), ⟨(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)), (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))⟩⟩, ⟨(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)), ⟨(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)), (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)), ⟨(m.sepC 26 (by decide)), (m.upC 26 0 [24, 10, 58] (by decide))⟩⟩, ⟨(m.upC 26 0 [18, 10, 58] (by decide)), ⟨(m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)), (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)), ⟨(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)), (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))⟩⟩, ⟨(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)), ⟨(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)), (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.sepC 27 (by decide)), ⟨(m.upC 27 0 [26, 31, 19] (by decide)), (m.upC 27 0 [26, 31, 59] (by decide))⟩⟩, ⟨(m.upC 27 0 [25, 31, 19] (by decide)), ⟨(m.upC 27 0 [25, 31, 59] (by decide)), (m.upC 27 0 [31, 19, 11] (by decide))⟩⟩⟩, ⟨⟨(m.upC 27 0 [31, 19, 59] (by decide)), ⟨(m.upC 27 0 [31, 11, 59] (by decide)), (m.upC 27 1 [26, 25, 31] (by decide))⟩⟩, ⟨(m.upC 27 1 [26, 31, 19] (by decide)), ⟨(m.upC 27 1 [26, 31, 11] (by decide)), (m.upC 27 1 [25, 31, 19] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 27 1 [25, 31, 11] (by decide)), ⟨(m.upC 27 1 [25, 31, 59] (by decide)), (m.upC 27 1 [31, 19, 11] (by decide))⟩⟩, ⟨(m.lowC 27 1 [26, 25, 19, 11, 59] (by decide)), ⟨(m.sepC 28 (by decide)), (m.upC 28 0 [29, 12, 60] (by decide))⟩⟩⟩, ⟨⟨(m.upC 28 0 [30, 12, 60] (by decide)), ⟨(m.upC 28 0 [24, 12, 60] (by decide)), (m.upC 28 0 [20, 12, 60] (by decide))⟩⟩, ⟨(m.upC 28 1 [29, 12, 60] (by decide)), ⟨(m.upC 28 1 [30, 12, 60] (by decide)), (m.upC 28 1 [24, 12, 60] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 28 1 [20, 12, 60] (by decide)), ⟨(m.sepC 29 (by decide)), (m.upC 29 0 [31, 25, 21] (by decide))⟩⟩, ⟨(m.upC 29 0 [31, 25, 13] (by decide)), ⟨(m.upC 29 0 [31, 25, 61] (by decide)), (m.upC 29 0 [31, 21, 13] (by decide))⟩⟩⟩, ⟨⟨(m.upC 29 0 [31, 13, 61] (by decide)), ⟨(m.upC 29 1 [31, 25, 21] (by decide)), (m.upC 29 1 [31, 25, 13] (by decide))⟩⟩, ⟨(m.upC 29 1 [31, 25, 61] (by decide)), ⟨(m.upC 29 1 [31, 21, 13] (by decide)), (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.sepC 30 (by decide)), ⟨(m.upC 30 0 [31, 26, 22] (by decide)), (m.upC 30 0 [31, 26, 14] (by decide))⟩⟩, ⟨(m.upC 30 0 [31, 22, 14] (by decide)), ⟨(m.upC 30 0 [31, 22, 62] (by decide)), (m.upC 30 0 [31, 14, 62] (by decide))⟩⟩⟩, ⟨⟨(m.upC 30 1 [31, 26, 22] (by decide)), ⟨(m.upC 30 1 [31, 26, 14] (by decide)), (m.upC 30 1 [31, 26, 62] (by decide))⟩⟩, ⟨(m.upC 31 0 [30, 29] (by decide)), ⟨(m.upC 31 0 [30, 23] (by decide)), (m.upC 31 0 [30, 15] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 31 0 [30, 63] (by decide)), ⟨(m.upC 31 0 [29, 23] (by decide)), (m.upC 31 0 [29, 15] (by decide))⟩⟩, ⟨(m.upC 31 0 [29, 63] (by decide)), ⟨(m.upC 31 0 [23, 15] (by decide)), (m.upC 31 0 [23, 63] (by decide))⟩⟩⟩, ⟨⟨(m.upC 31 0 [15, 63] (by decide)), ⟨(m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)), (m.upC 31 1 [30, 29] (by decide))⟩⟩, ⟨(m.upC 31 1 [30, 27] (by decide)), ⟨(m.upC 31 1 [30, 15] (by decide)), (m.upC 31 1 [29, 27] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 31 1 [29, 23] (by decide)), ⟨(m.upC 31 1 [29, 15] (by decide)), (m.upC 31 1 [27, 23] (by decide))⟩⟩, ⟨(m.upC 31 1 [27, 15] (by decide)), ⟨(m.upC 31 1 [27, 63] (by decide)), (m.upC 31 1 [23, 15] (by decide))⟩⟩⟩, ⟨⟨(m.upC 31 1 [23, 63] (by decide)), ⟨(m.upC 31 1 [15, 63] (by decide)), (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))⟩⟩, ⟨(m.sepC 32 (by decide)), ⟨(m.upC 32 1 [33, 48, 0] (by decide)), (m.upC 32 1 [34, 48, 0] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.sepC 33 (by decide)), ⟨(m.upC 33 0 [35, 37, 41] (by decide)), (m.upC 33 0 [35, 37, 1] (by decide))⟩⟩, ⟨(m.upC 33 0 [37, 41, 49] (by decide)), ⟨(m.upC 33 0 [37, 41, 1] (by decide)), (m.upC 33 1 [35, 41, 1] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 33 1 [32, 37, 41, 49, 1] (by decide)), ⟨(m.sepC 34 (by decide)), (m.upC 34 0 [35, 38, 42] (by decide))⟩⟩, ⟨(m.upC 34 0 [35, 42, 50] (by decide)), ⟨(m.upC 34 0 [38, 42, 50] (by decide)), (m.upC 34 0 [38, 42, 2] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 34 0 [35, 32, 38, 50, 2] (by decide)), ⟨(m.upC 34 1 [35, 38, 2] (by decide)), (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))⟩⟩, ⟨(m.sepC 35 (by decide)), ⟨(m.lowC 35 0 [34, 33, 39, 43, 51] (by decide)), (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)), ⟨(m.upC 35 1 [34, 33, 43] (by decide)), (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))⟩⟩, ⟨(m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)), ⟨(m.lowC 35 1 [34, 33, 39, 51, 3] (by decide)), (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)), ⟨(m.lowC 36 0 [38, 32, 44, 52, 4] (by decide)), (m.sepC 37 (by decide))⟩⟩, ⟨(m.lowC 37 0 [36, 39, 33, 45, 53] (by decide)), ⟨(m.lowC 37 0 [36, 33, 45, 53, 5] (by decide)), (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))⟩⟩⟩, ⟨⟨(m.upC 38 0 [39, 36, 34] (by decide)), ⟨(m.upC 38 0 [39, 36, 46] (by decide)), (m.upC 38 0 [39, 36, 54] (by decide))⟩⟩, ⟨(m.upC 38 0 [39, 36, 6] (by decide)), ⟨(m.upC 38 0 [39, 34, 6] (by decide)), (m.upC 38 0 [36, 34, 6] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 38 0 [34, 54, 6] (by decide)), ⟨(m.upC 38 1 [34, 46, 54] (by decide)), (m.upC 38 1 [34, 46, 6] (by decide))⟩⟩, ⟨(m.upC 38 1 [34, 54, 6] (by decide)), ⟨(m.upC 38 1 [46, 54, 6] (by decide)), (m.upC 39 0 [38, 37, 35] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 39 0 [38, 35, 47, 55, 7] (by decide)), ⟨(m.upC 39 1 [35, 47, 55] (by decide)), (m.upC 39 1 [35, 47, 7] (by decide))⟩⟩, ⟨⟨(m.upC 39 1 [35, 55, 7] (by decide)), (m.upC 39 1 [47, 55, 7] (by decide))⟩, ⟨(m.lowC 40 0 [41, 44, 32, 56, 8] (by decide)), (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(m.sepC 41 (by decide)), ⟨(m.upC 41 0 [40, 45, 57] (by decide)), (m.upC 41 0 [40, 45, 9] (by decide))⟩⟩, ⟨(m.upC 41 0 [40, 33, 57] (by decide)), ⟨(m.upC 41 0 [40, 57, 9] (by decide)), (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)), ⟨(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)), (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))⟩⟩, ⟨(m.upC 41 1 [43, 45, 33] (by decide)), ⟨(m.upC 41 1 [43, 33, 9] (by decide)), (m.upC 41 1 [45, 33, 9] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)), ⟨(m.upC 42 0 [40, 58, 10] (by decide)), (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))⟩⟩, ⟨(m.lowC 42 0 [43, 40, 46, 34, 10] (by decide)), ⟨(m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)), (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 42 0 [43, 46, 34, 58, 10] (by decide)), ⟨(m.sepC 43 (by decide)), (m.upC 43 0 [42, 41, 59] (by decide))⟩⟩, ⟨(m.upC 43 0 [42, 41, 11] (by decide)), ⟨(m.upC 43 0 [42, 35, 11] (by decide)), (m.upC 43 0 [42, 59, 11] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 43 0 [41, 59, 11] (by decide)), ⟨(m.upC 43 0 [35, 59, 11] (by decide)), (m.upC 43 1 [41, 47, 35] (by decide))⟩⟩, ⟨(m.upC 43 1 [41, 47, 11] (by decide)), ⟨(m.upC 43 1 [41, 35, 59] (by decide)), (m.upC 43 1 [41, 35, 11] (by decide))⟩⟩⟩, ⟨⟨(m.upC 43 1 [47, 35, 59] (by decide)), ⟨(m.upC 43 1 [47, 35, 11] (by decide)), (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))⟩⟩, ⟨(m.upC 44 0 [45, 60, 12] (by decide)), ⟨(m.upC 44 0 [46, 60, 12] (by decide)), (m.upC 44 0 [40, 60, 12] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 44 1 [45, 60, 12] (by decide)), ⟨(m.upC 44 1 [46, 60, 12] (by decide)), (m.sepC 45 (by decide))⟩⟩, ⟨(m.upC 45 0 [41, 37, 61] (by decide)), ⟨(m.upC 45 0 [41, 37, 13] (by decide)), (m.upC 45 0 [37, 61, 13] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 45 0 [44, 47, 41, 61, 13] (by decide)), ⟨(m.upC 45 1 [47, 41, 61] (by decide)), (m.upC 45 1 [47, 41, 13] (by decide))⟩⟩, ⟨(m.upC 45 1 [47, 61, 13] (by decide)), ⟨(m.lowC 45 1 [44, 47, 41, 37, 61] (by decide)), (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.sepC 46 (by decide)), ⟨(m.upC 46 0 [42, 38, 62] (by decide)), (m.upC 46 0 [42, 38, 14] (by decide))⟩⟩, ⟨(m.upC 46 0 [42, 62, 14] (by decide)), ⟨(m.upC 46 1 [47, 38, 62] (by decide)), (m.upC 46 1 [47, 38, 14] (by decide))⟩⟩⟩, ⟨⟨(m.upC 46 1 [47, 62, 14] (by decide)), ⟨(m.lowC 46 1 [44, 42, 38, 62, 14] (by decide)), (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))⟩⟩, ⟨(m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)), ⟨(m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)), (m.pinC 48 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pinC 48 1 (by decide)), ⟨(m.upC 48 0 [49, 50] (by decide)), (m.upC 48 0 [49, 52] (by decide))⟩⟩, ⟨(m.upC 48 0 [49, 56] (by decide)), ⟨(m.upC 48 0 [50, 52] (by decide)), (m.upC 48 0 [50, 56] (by decide))⟩⟩⟩, ⟨⟨(m.upC 48 0 [56, 32] (by decide)), ⟨(m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)), (m.upC 48 1 [49, 50] (by decide))⟩⟩, ⟨(m.upC 48 1 [49, 56] (by decide)), ⟨(m.upC 48 1 [50, 56] (by decide)), (m.upC 48 1 [52, 56] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 48 1 [52, 32] (by decide)), ⟨(m.upC 48 1 [52, 16] (by decide)), (m.upC 48 1 [56, 32] (by decide))⟩⟩, ⟨(m.upC 48 1 [56, 16] (by decide)), ⟨(m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)), (m.sepC 49 (by decide))⟩⟩⟩, ⟨⟨(m.upC 49 0 [48, 51, 53] (by decide)), ⟨(m.upC 49 0 [48, 51, 57] (by decide)), (m.upC 49 0 [48, 51, 33] (by decide))⟩⟩, ⟨(m.upC 49 0 [48, 51, 17] (by decide)), ⟨(m.upC 49 0 [48, 57, 17] (by decide)), (m.upC 49 1 [48, 51, 53] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 49 1 [48, 51, 33] (by decide)), ⟨(m.upC 49 1 [48, 51, 17] (by decide)), (m.upC 49 1 [48, 53, 57] (by decide))⟩⟩, ⟨(m.upC 49 1 [48, 53, 33] (by decide)), ⟨(m.upC 49 1 [48, 53, 17] (by decide)), (m.upC 49 1 [48, 33, 17] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 50 (by decide)), ⟨(m.upC 50 0 [51, 48, 54] (by decide)), (m.upC 50 0 [51, 48, 58] (by decide))⟩⟩, ⟨(m.upC 50 0 [51, 48, 34] (by decide)), ⟨(m.upC 50 0 [51, 48, 18] (by decide)), (m.upC 50 0 [48, 58, 18] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 50 1 [51, 48, 54] (by decide)), ⟨(m.upC 50 1 [51, 48, 18] (by decide)), (m.upC 50 1 [48, 54, 58] (by decide))⟩⟩, ⟨(m.upC 50 1 [48, 54, 34] (by decide)), ⟨(m.upC 50 1 [48, 54, 18] (by decide)), (m.sepC 51 (by decide))⟩⟩⟩, ⟨⟨(m.upC 51 0 [50, 59, 35] (by decide)), ⟨(m.upC 51 0 [50, 59, 19] (by decide)), (m.upC 51 0 [49, 59, 35] (by decide))⟩⟩, ⟨(m.upC 51 0 [49, 59, 19] (by decide)), ⟨(m.lowC 51 0 [50, 49, 55, 35, 19] (by decide)), (m.upC 51 1 [50, 55, 35] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 51 1 [50, 55, 19] (by decide)), ⟨(m.upC 51 1 [50, 35, 19] (by decide)), (m.upC 51 1 [49, 55, 35] (by decide))⟩⟩, ⟨(m.upC 51 1 [49, 55, 19] (by decide)), ⟨(m.upC 51 1 [49, 35, 19] (by decide)), (m.upC 51 1 [55, 35, 19] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 52 (by decide)), ⟨(m.upC 52 0 [48, 60, 20] (by decide)), (m.upC 52 1 [53, 48, 60] (by decide))⟩⟩, ⟨(m.upC 52 1 [54, 48, 60] (by decide)), ⟨(m.upC 52 1 [48, 60, 20] (by decide)), (m.sepC 53 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 53 0 [49, 61, 37] (by decide)), ⟨(m.upC 53 0 [49, 37, 21] (by decide)), (m.upC 53 0 [61, 37, 21] (by decide))⟩⟩, ⟨(m.lowC 53 0 [52, 55, 49, 61, 21] (by decide)), ⟨(m.upC 53 1 [55, 49, 61] (by decide)), (m.upC 53 1 [55, 49, 21] (by decide))⟩⟩⟩, ⟨⟨(m.upC 53 1 [55, 61, 21] (by decide)), ⟨(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide)), (m.sepC 54 (by decide))⟩⟩, ⟨(m.upC 54 0 [50, 62, 38] (by decide)), ⟨(m.upC 54 0 [50, 62, 22] (by decide)), (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 54 1 [55, 50, 62] (by decide)), ⟨(m.upC 54 1 [55, 50, 38] (by decide)), (m.upC 54 1 [55, 50, 22] (by decide))⟩⟩, ⟨(m.upC 54 1 [55, 62, 38] (by decide)), ⟨(m.upC 54 1 [55, 62, 22] (by decide)), (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))⟩⟩⟩, ⟨⟨(m.upC 55 1 [54, 53, 51] (by decide)), ⟨(m.upC 55 1 [53, 51, 39] (by decide)), (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))⟩⟩, ⟨(m.lowC 55 1 [54, 53, 63, 39, 23] (by decide)), ⟨(m.lowC 55 1 [54, 51, 63, 39, 23] (by decide)), (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.sepC 56 (by decide)), ⟨(m.upC 56 0 [57, 60, 48] (by decide)), (m.upC 56 0 [58, 60, 48] (by decide))⟩⟩, ⟨(m.upC 56 0 [60, 48, 40] (by decide)), ⟨(m.upC 56 0 [60, 48, 24] (by decide)), (m.upC 56 1 [57, 60, 48] (by decide))⟩⟩⟩, ⟨⟨(m.upC 56 1 [58, 60, 48] (by decide)), ⟨(m.upC 56 1 [60, 48, 24] (by decide)), (m.sepC 57 (by decide))⟩⟩, ⟨(m.upC 57 0 [59, 61, 49] (by decide)), ⟨(m.upC 57 0 [59, 61, 41] (by decide)), (m.upC 57 0 [59, 61, 25] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 57 0 [59, 49, 41] (by decide)), ⟨(m.upC 57 0 [59, 49, 25] (by decide)), (m.upC 57 0 [59, 41, 25] (by decide))⟩⟩, ⟨(m.upC 58 0 [59, 62, 50] (by decide)), ⟨(m.upC 58 0 [59, 62, 42] (by decide)), (m.upC 58 0 [59, 62, 26] (by decide))⟩⟩⟩, ⟨⟨(m.upC 58 0 [59, 50, 42] (by decide)), ⟨(m.upC 58 0 [59, 50, 26] (by decide)), (m.upC 58 0 [59, 42, 26] (by decide))⟩⟩, ⟨(m.upC 59 0 [58, 57, 51] (by decide)), ⟨(m.upC 59 0 [57, 63, 51] (by decide)), (m.upC 59 0 [57, 51, 43] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)), ⟨(m.lowC 59 0 [58, 57, 51, 43, 27] (by decide)), (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))⟩⟩, ⟨(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)), ⟨(m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)), (m.pinC 60 0 (by decide))⟩⟩⟩, ⟨⟨(m.pinC 60 1 (by decide)), ⟨(m.upC 60 0 [61, 62] (by decide)), (m.upC 60 0 [61, 56] (by decide))⟩⟩, ⟨(m.upC 60 0 [61, 28] (by decide)), ⟨(m.upC 60 0 [62, 56] (by decide)), (m.upC 60 0 [56, 52] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 60 0 [56, 44] (by decide)), ⟨(m.upC 60 0 [56, 28] (by decide)), (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))⟩⟩, ⟨(m.upC 60 1 [61, 62] (by decide)), ⟨(m.upC 60 1 [61, 56] (by decide)), (m.upC 60 1 [61, 52] (by decide))⟩⟩⟩, ⟨⟨(m.upC 60 1 [61, 28] (by decide)), ⟨(m.upC 60 1 [62, 56] (by decide)), (m.upC 60 1 [62, 28] (by decide))⟩⟩, ⟨(m.upC 60 1 [56, 44] (by decide)), ⟨(m.upC 60 1 [56, 28] (by decide)), (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.sepC 61 (by decide)), ⟨(m.upC 61 0 [60, 63, 45] (by decide)), (m.upC 61 0 [60, 57, 53] (by decide))⟩⟩, ⟨(m.upC 61 0 [60, 57, 29] (by decide)), ⟨(m.upC 61 0 [60, 45, 29] (by decide)), (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))⟩⟩⟩, ⟨⟨(m.upC 61 1 [60, 57, 53] (by decide)), ⟨(m.upC 61 1 [60, 57, 45] (by decide)), (m.upC 61 1 [60, 53, 45] (by decide))⟩⟩, ⟨(m.upC 61 1 [60, 53, 29] (by decide)), ⟨(m.upC 61 1 [60, 45, 29] (by decide)), (m.sepC 62 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)), ⟨(m.upC 62 1 [60, 58, 54] (by decide)), (m.upC 62 1 [60, 58, 46] (by decide))⟩⟩, ⟨(m.upC 62 1 [60, 54, 46] (by decide)), ⟨(m.upC 62 1 [60, 54, 30] (by decide)), (m.upC 62 1 [60, 46, 30] (by decide))⟩⟩⟩, ⟨⟨(m.upC 63 0 [62, 59, 31] (by decide)), ⟨(m.upC 63 0 [61, 59, 31] (by decide)), (m.upC 63 1 [62, 55, 31] (by decide))⟩⟩, ⟨(m.upC 63 1 [62, 47, 31] (by decide)), ⟨(m.upC 63 1 [61, 55, 31] (by decide)), (m.upC 63 1 [61, 47, 31] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 63 1 [55, 47, 31] (by decide)), ⟨(m.conC 0 (by decide)), (m.conC 1 (by decide))⟩⟩, ⟨(m.conC 2 (by decide)), ⟨(m.conC 3 (by decide)), (m.conC 4 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 11 0 0 (by decide)), ⟨(m.bitC 11 0 1 (by decide)), (m.bitC 11 0 2 (by decide))⟩⟩, ⟨(m.bitC 11 0 3 (by decide)), ⟨(m.bitC 11 0 4 (by decide)), (m.bitC 12 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 12 0 1 (by decide)), ⟨(m.bitC 12 0 2 (by decide)), (m.bitC 12 0 3 (by decide))⟩⟩, ⟨(m.bitC 12 0 4 (by decide)), ⟨(m.bitC 13 0 0 (by decide)), (m.bitC 13 0 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 13 0 2 (by decide)), ⟨(m.bitC 13 0 3 (by decide)), (m.bitC 14 0 0 (by decide))⟩⟩, ⟨(m.bitC 18 0 0 (by decide)), ⟨(m.bitC 18 0 1 (by decide)), (m.bitC 19 0 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.bitC 19 0 1 (by decide)), ⟨(m.bitC 19 0 2 (by decide)), (m.bitC 19 0 3 (by decide))⟩⟩, ⟨(m.bitC 20 0 0 (by decide)), ⟨(m.bitC 20 0 2 (by decide)), (m.bitC 20 0 3 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 21 0 0 (by decide)), ⟨(m.bitC 21 0 1 (by decide)), (m.bitC 21 0 2 (by decide))⟩⟩, ⟨(m.bitC 21 0 3 (by decide)), ⟨(m.bitC 22 0 0 (by decide)), (m.bitC 22 0 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 24 0 0 (by decide)), ⟨(m.bitC 24 0 1 (by decide)), (m.bitC 24 0 2 (by decide))⟩⟩, ⟨(m.bitC 24 0 3 (by decide)), ⟨(m.bitC 24 0 4 (by decide)), (m.bitC 25 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 25 0 1 (by decide)), ⟨(m.bitC 25 0 2 (by decide)), (m.bitC 25 0 4 (by decide))⟩⟩, ⟨(m.bitC 26 0 0 (by decide)), ⟨(m.bitC 26 0 1 (by decide)), (m.bitC 31 0 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 31 0 2 (by decide)), ⟨(m.bitC 34 0 0 (by decide)), (m.bitC 35 0 0 (by decide))⟩⟩, ⟨(m.bitC 35 0 3 (by decide)), ⟨(m.bitC 36 0 0 (by decide)), (m.bitC 36 0 3 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 37 0 0 (by decide)), ⟨(m.bitC 37 0 1 (by decide)), (m.bitC 37 0 3 (by decide))⟩⟩, ⟨(m.bitC 39 0 0 (by decide)), ⟨(m.bitC 39 0 1 (by decide)), (m.bitC 39 0 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 40 0 0 (by decide)), ⟨(m.bitC 40 0 2 (by decide)), (m.bitC 40 0 4 (by decide))⟩⟩, ⟨(m.bitC 41 0 0 (by decide)), ⟨(m.bitC 41 0 1 (by decide)), (m.bitC 41 0 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 41 0 4 (by decide)), ⟨(m.bitC 42 0 0 (by decide)), (m.bitC 42 0 1 (by decide))⟩⟩, ⟨(m.bitC 45 0 0 (by decide)), ⟨(m.bitC 45 0 1 (by decide)), (m.bitC 48 0 0 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.bitC 48 0 1 (by decide)), ⟨(m.bitC 48 0 2 (by decide)), (m.bitC 48 0 3 (by decide))⟩⟩, ⟨(m.bitC 51 0 0 (by decide)), ⟨(m.bitC 51 0 1 (by decide)), (m.bitC 51 0 3 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 53 0 0 (by decide)), ⟨(m.bitC 54 0 0 (by decide)), (m.bitC 59 0 0 (by decide))⟩⟩, ⟨(m.bitC 59 0 1 (by decide)), ⟨(m.bitC 59 0 3 (by decide)), (m.bitC 59 0 4 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 60 0 0 (by decide)), ⟨(m.bitC 60 0 1 (by decide)), (m.bitC 60 0 2 (by decide))⟩⟩, ⟨(m.bitC 60 0 4 (by decide)), ⟨(m.bitC 61 0 0 (by decide)), (m.bitC 61 0 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 61 0 2 (by decide)), ⟨(m.bitC 62 0 0 (by decide)), (m.bitC 62 0 1 (by decide))⟩⟩, ⟨(m.bitC 0 1 0 (by decide)), ⟨(m.conC 6 (by decide)), (m.bitC 0 1 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.conC 7 (by decide)), ⟨(m.bitC 0 1 2 (by decide)), (m.conC 8 (by decide))⟩⟩, ⟨(m.conC 9 (by decide)), ⟨(m.bitC 0 1 4 (by decide)), (m.conC 10 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 6 1 0 (by decide)), ⟨(m.bitC 6 1 1 (by decide)), (m.bitC 7 1 0 (by decide))⟩⟩, ⟨(m.bitC 7 1 1 (by decide)), ⟨(m.bitC 7 1 2 (by decide)), (m.bitC 7 1 3 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 7 1 4 (by decide)), ⟨(m.bitC 9 1 0 (by decide)), (m.bitC 9 1 1 (by decide))⟩⟩, ⟨(m.bitC 10 1 0 (by decide)), ⟨(m.bitC 11 1 0 (by decide)), (m.bitC 11 1 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 11 1 2 (by decide)), ⟨(m.bitC 11 1 3 (by decide)), (m.bitC 12 1 0 (by decide))⟩⟩, ⟨(m.bitC 12 1 1 (by decide)), ⟨(m.bitC 12 1 2 (by decide)), (m.bitC 12 1 4 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.bitC 13 1 0 (by decide)), ⟨(m.bitC 13 1 1 (by decide)), (m.bitC 17 1 0 (by decide))⟩⟩, ⟨(m.bitC 17 1 1 (by decide)), ⟨(m.bitC 18 1 1 (by decide)), (m.bitC 19 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 19 1 1 (by decide)), ⟨(m.bitC 19 1 2 (by decide)), (m.bitC 20 1 0 (by decide))⟩⟩, ⟨(m.bitC 21 1 1 (by decide)), ⟨(m.bitC 22 1 0 (by decide)), (m.bitC 24 1 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 24 1 2 (by decide)), ⟨(m.bitC 25 1 0 (by decide)), (m.bitC 25 1 1 (by decide))⟩⟩, ⟨(m.bitC 26 1 0 (by decide)), ⟨(m.bitC 26 1 1 (by decide)), (m.bitC 27 1 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 29 1 1 (by decide)), ⟨(m.bitC 31 1 0 (by decide)), (m.bitC 31 1 1 (by decide))⟩⟩, ⟨(m.bitC 31 1 2 (by decide)), ⟨(m.bitC 31 1 3 (by decide)), (m.bitC 31 1 4 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 33 1 0 (by decide)), ⟨(m.bitC 33 1 1 (by decide)), (m.bitC 34 1 0 (by decide))⟩⟩, ⟨(m.bitC 34 1 1 (by decide)), ⟨(m.bitC 34 1 2 (by decide)), (m.bitC 35 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 35 1 2 (by decide)), ⟨(m.bitC 35 1 3 (by decide)), (m.bitC 40 1 0 (by decide))⟩⟩, ⟨(m.bitC 41 1 1 (by decide)), ⟨(m.bitC 43 1 2 (by decide)), (m.bitC 45 1 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 45 1 1 (by decide)), ⟨(m.bitC 46 1 0 (by decide)), (m.bitC 46 1 1 (by decide))⟩⟩, ⟨(m.bitC 46 1 2 (by decide)), ⟨(m.bitC 47 1 0 (by decide)), (m.bitC 47 1 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 47 1 3 (by decide)), ⟨(m.bitC 47 1 4 (by decide)), (m.bitC 48 1 0 (by decide))⟩⟩, ⟨⟨(m.bitC 48 1 1 (by decide)), (m.bitC 48 1 2 (by decide))⟩, ⟨(m.bitC 48 1 4 (by decide)), (m.bitC 53 1 0 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(m.bitC 53 1 1 (by decide)), ⟨(m.bitC 54 1 0 (by decide)), (m.bitC 54 1 1 (by decide))⟩⟩, ⟨(m.bitC 55 1 0 (by decide)), ⟨(m.bitC 55 1 1 (by decide)), (m.bitC 55 1 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 55 1 3 (by decide)), ⟨(m.bitC 55 1 4 (by decide)), (m.bitC 59 1 2 (by decide))⟩⟩, ⟨(m.bitC 60 1 0 (by decide)), ⟨(m.bitC 60 1 1 (by decide)), (m.bitC 60 1 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 60 1 4 (by decide)), ⟨(m.pairC 4 0 7 0 (by decide)), (m.pairC 4 1 7 0 (by decide))⟩⟩, ⟨(m.pairC 4 0 8 1 (by decide)), ⟨(m.pairC 4 0 11 0 (by decide)), (m.pairC 4 1 11 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 0 16 1 (by decide)), ⟨(m.pairC 4 1 16 0 (by decide)), (m.pairC 4 1 16 1 (by decide))⟩⟩, ⟨(m.pairC 4 0 19 0 (by decide)), ⟨(m.pairC 4 1 19 0 (by decide)), (m.pairC 4 0 21 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 4 0 22 0 (by decide)), ⟨(m.pairC 4 0 25 0 (by decide)), (m.pairC 4 0 26 0 (by decide))⟩⟩, ⟨(m.pairC 4 0 28 1 (by decide)), ⟨(m.pairC 4 0 32 1 (by decide)), (m.pairC 4 1 32 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 1 32 1 (by decide)), ⟨(m.pairC 4 0 44 1 (by decide)), (m.pairC 4 0 47 0 (by decide))⟩⟩, ⟨(m.pairC 4 1 47 0 (by decide)), ⟨(m.pairC 4 0 52 0 (by decide)), (m.pairC 4 0 52 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 4 1 52 1 (by decide)), ⟨(m.pairC 4 0 55 0 (by decide)), (m.pairC 4 1 55 0 (by decide))⟩⟩, ⟨(m.pairC 4 0 56 0 (by decide)), ⟨(m.pairC 4 0 56 1 (by decide)), (m.pairC 4 1 56 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 1 56 1 (by decide)), ⟨(m.pairC 7 0 8 0 (by decide)), (m.pairC 7 0 8 1 (by decide))⟩⟩, ⟨(m.pairC 7 0 11 0 (by decide)), ⟨(m.pairC 7 0 16 0 (by decide)), (m.pairC 7 0 16 1 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 7 0 19 0 (by decide)), ⟨(m.pairC 7 0 21 0 (by decide)), (m.pairC 7 0 22 0 (by decide))⟩⟩, ⟨(m.pairC 7 0 25 0 (by decide)), ⟨(m.pairC 7 0 26 0 (by decide)), (m.pairC 7 0 28 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 7 0 28 1 (by decide)), ⟨(m.pairC 7 0 32 0 (by decide)), (m.pairC 7 0 32 1 (by decide))⟩⟩, ⟨(m.pairC 7 0 38 0 (by decide)), ⟨(m.pairC 7 0 41 0 (by decide)), (m.pairC 7 0 44 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 7 0 44 1 (by decide)), ⟨(m.pairC 7 0 47 0 (by decide)), (m.pairC 7 0 52 0 (by decide))⟩⟩, ⟨(m.pairC 7 0 52 1 (by decide)), ⟨(m.pairC 7 0 55 0 (by decide)), (m.pairC 7 0 56 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 7 0 56 1 (by decide)), ⟨(m.pairC 8 0 11 0 (by decide)), (m.pairC 8 1 11 0 (by decide))⟩⟩, ⟨(m.pairC 8 0 16 1 (by decide)), ⟨(m.pairC 8 1 16 0 (by decide)), (m.pairC 8 1 16 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 8 1 19 0 (by decide)), ⟨(m.pairC 8 0 21 0 (by decide)), (m.pairC 8 1 21 0 (by decide))⟩⟩, ⟨(m.pairC 8 0 22 0 (by decide)), ⟨(m.pairC 8 1 22 0 (by decide)), (m.pairC 8 0 25 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 1 25 0 (by decide)), ⟨(m.pairC 8 0 26 0 (by decide)), (m.pairC 8 1 26 0 (by decide))⟩⟩, ⟨(m.pairC 8 0 28 1 (by decide)), ⟨(m.pairC 8 1 28 0 (by decide)), (m.pairC 8 1 28 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 8 0 32 1 (by decide)), ⟨(m.pairC 8 1 32 0 (by decide)), (m.pairC 8 1 32 1 (by decide))⟩⟩, ⟨(m.pairC 8 1 38 0 (by decide)), ⟨(m.pairC 8 0 41 0 (by decide)), (m.pairC 8 1 41 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 1 44 0 (by decide)), ⟨(m.pairC 8 1 44 1 (by decide)), (m.pairC 8 0 47 0 (by decide))⟩⟩, ⟨(m.pairC 8 1 47 0 (by decide)), ⟨(m.pairC 8 0 52 1 (by decide)), (m.pairC 8 1 52 0 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.pairC 8 1 52 1 (by decide)), ⟨(m.pairC 8 0 55 0 (by decide)), (m.pairC 8 1 55 0 (by decide))⟩⟩, ⟨(m.pairC 8 0 56 1 (by decide)), ⟨(m.pairC 8 1 56 0 (by decide)), (m.pairC 8 1 56 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 11 0 16 1 (by decide)), ⟨(m.pairC 11 0 19 0 (by decide)), (m.pairC 11 0 21 0 (by decide))⟩⟩, ⟨(m.pairC 11 0 25 0 (by decide)), ⟨(m.pairC 11 0 26 0 (by decide)), (m.pairC 11 0 28 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 11 0 28 1 (by decide)), ⟨(m.pairC 11 0 32 1 (by decide)), (m.pairC 11 0 41 0 (by decide))⟩⟩, ⟨(m.pairC 11 0 44 0 (by decide)), ⟨(m.pairC 11 0 44 1 (by decide)), (m.pairC 11 0 47 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 11 0 52 0 (by decide)), ⟨(m.pairC 11 0 52 1 (by decide)), (m.pairC 11 0 55 0 (by decide))⟩⟩, ⟨(m.pairC 11 0 56 0 (by decide)), ⟨(m.pairC 11 0 56 1 (by decide)), (m.pairC 16 1 19 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 16 0 21 0 (by decide)), ⟨(m.pairC 16 1 21 0 (by decide)), (m.pairC 16 0 22 0 (by decide))⟩⟩, ⟨(m.pairC 16 1 22 0 (by decide)), ⟨(m.pairC 16 0 25 0 (by decide)), (m.pairC 16 1 25 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 16 0 26 0 (by decide)), ⟨(m.pairC 16 1 26 0 (by decide)), (m.pairC 16 0 28 0 (by decide))⟩⟩, ⟨(m.pairC 16 0 28 1 (by decide)), ⟨(m.pairC 16 1 28 0 (by decide)), (m.pairC 16 1 28 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 16 0 32 1 (by decide)), ⟨(m.pairC 16 1 32 0 (by decide)), (m.pairC 16 0 41 0 (by decide))⟩⟩, ⟨(m.pairC 16 1 41 0 (by decide)), ⟨(m.pairC 16 1 44 0 (by decide)), (m.pairC 16 1 44 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 16 0 47 0 (by decide)), ⟨(m.pairC 16 1 47 0 (by decide)), (m.pairC 16 0 52 1 (by decide))⟩⟩, ⟨(m.pairC 16 1 52 0 (by decide)), ⟨(m.pairC 16 1 52 1 (by decide)), (m.pairC 16 0 55 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 16 1 55 0 (by decide)), ⟨(m.pairC 16 0 56 1 (by decide)), (m.pairC 16 1 56 0 (by decide))⟩⟩, ⟨(m.pairC 16 1 56 1 (by decide)), ⟨(m.pairC 19 0 21 0 (by decide)), (m.pairC 19 0 22 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 19 0 25 0 (by decide)), ⟨(m.pairC 19 0 26 0 (by decide)), (m.pairC 19 0 28 0 (by decide))⟩⟩, ⟨(m.pairC 19 0 28 1 (by decide)), ⟨(m.pairC 19 0 32 1 (by decide)), (m.pairC 19 0 41 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 19 0 44 0 (by decide)), ⟨(m.pairC 19 0 44 1 (by decide)), (m.pairC 19 0 47 0 (by decide))⟩⟩, ⟨(m.pairC 19 0 52 0 (by decide)), ⟨(m.pairC 19 0 52 1 (by decide)), (m.pairC 19 0 55 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 19 0 56 0 (by decide)), ⟨(m.pairC 19 0 56 1 (by decide)), (m.pairC 21 0 26 0 (by decide))⟩⟩, ⟨(m.pairC 21 0 28 0 (by decide)), ⟨(m.pairC 21 0 32 1 (by decide)), (m.pairC 21 0 41 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 21 0 47 0 (by decide)), ⟨(m.pairC 21 0 55 0 (by decide)), (m.pairC 21 0 56 1 (by decide))⟩⟩, ⟨(m.pairC 22 0 25 0 (by decide)), ⟨(m.pairC 22 0 28 0 (by decide)), (m.pairC 22 0 28 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 22 0 32 1 (by decide)), ⟨(m.pairC 22 0 41 0 (by decide)), (m.pairC 22 0 47 0 (by decide))⟩⟩, ⟨(m.pairC 22 0 52 1 (by decide)), ⟨(m.pairC 22 0 55 0 (by decide)), (m.pairC 22 0 56 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 22 0 56 1 (by decide)), ⟨(m.pairC 25 0 26 0 (by decide)), (m.pairC 25 0 28 0 (by decide))⟩⟩, ⟨(m.pairC 25 0 28 1 (by decide)), ⟨(m.pairC 25 0 32 1 (by decide)), (m.pairC 25 0 41 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 25 0 44 0 (by decide)), ⟨(m.pairC 25 0 44 1 (by decide)), (m.pairC 25 0 47 0 (by decide))⟩⟩, ⟨(m.pairC 25 0 52 0 (by decide)), ⟨(m.pairC 25 0 55 0 (by decide)), (m.pairC 25 0 56 0 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.pairC 25 0 56 1 (by decide)), ⟨(m.pairC 26 0 28 0 (by decide)), (m.pairC 26 0 28 1 (by decide))⟩⟩, ⟨(m.pairC 26 0 32 1 (by decide)), ⟨(m.pairC 26 0 38 0 (by decide)), (m.pairC 26 0 41 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 26 0 44 0 (by decide)), ⟨(m.pairC 26 0 47 0 (by decide)), (m.pairC 26 0 52 0 (by decide))⟩⟩, ⟨(m.pairC 26 0 52 1 (by decide)), ⟨(m.pairC 26 0 55 0 (by decide)), (m.pairC 26 0 56 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 26 0 56 1 (by decide)), ⟨(m.pairC 28 0 32 0 (by decide)), (m.pairC 28 0 32 1 (by decide))⟩⟩, ⟨(m.pairC 28 1 32 0 (by decide)), ⟨(m.pairC 28 1 32 1 (by decide)), (m.pairC 28 0 41 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 28 1 41 0 (by decide)), ⟨(m.pairC 28 1 44 0 (by decide)), (m.pairC 28 0 47 0 (by decide))⟩⟩, ⟨(m.pairC 28 1 47 0 (by decide)), ⟨(m.pairC 28 0 52 0 (by decide)), (m.pairC 28 0 52 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 28 1 52 0 (by decide)), ⟨(m.pairC 28 1 52 1 (by decide)), (m.pairC 28 0 55 0 (by decide))⟩⟩, ⟨(m.pairC 28 1 55 0 (by decide)), ⟨(m.pairC 28 0 56 0 (by decide)), (m.pairC 28 0 56 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 28 1 56 0 (by decide)), ⟨(m.pairC 28 1 56 1 (by decide)), (m.pairC 32 0 41 0 (by decide))⟩⟩, ⟨(m.pairC 32 1 41 0 (by decide)), ⟨(m.pairC 32 0 44 0 (by decide)), (m.pairC 32 1 44 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 32 1 44 1 (by decide)), ⟨(m.pairC 32 0 47 0 (by decide)), (m.pairC 32 1 47 0 (by decide))⟩⟩, ⟨(m.pairC 32 0 52 1 (by decide)), ⟨(m.pairC 32 1 52 0 (by decide)), (m.pairC 32 1 52 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 32 0 55 0 (by decide)), ⟨(m.pairC 32 1 55 0 (by decide)), (m.pairC 32 0 56 1 (by decide))⟩⟩, ⟨(m.pairC 32 1 56 0 (by decide)), ⟨(m.pairC 32 1 56 1 (by decide)), (m.pairC 38 0 56 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 38 0 56 1 (by decide)), ⟨(m.pairC 41 0 44 0 (by decide)), (m.pairC 41 0 52 0 (by decide))⟩⟩, ⟨(m.pairC 41 0 55 0 (by decide)), ⟨(m.pairC 41 0 56 0 (by decide)), (m.pairC 41 0 56 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 44 0 47 0 (by decide)), ⟨(m.pairC 44 1 47 0 (by decide)), (m.pairC 44 0 52 0 (by decide))⟩⟩, ⟨(m.pairC 44 0 52 1 (by decide)), ⟨(m.pairC 44 1 52 0 (by decide)), (m.pairC 44 0 55 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 44 1 55 0 (by decide)), ⟨(m.pairC 44 0 56 1 (by decide)), (m.pairC 44 1 56 0 (by decide))⟩⟩, ⟨(m.pairC 47 0 52 0 (by decide)), ⟨(m.pairC 47 0 52 1 (by decide)), (m.pairC 47 0 55 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 47 0 56 0 (by decide)), ⟨(m.pairC 47 0 56 1 (by decide)), (m.pairC 52 0 55 0 (by decide))⟩⟩, ⟨(m.pairC 52 1 55 0 (by decide)), ⟨(m.pairC 52 0 56 1 (by decide)), (m.pairC 52 1 56 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 55 0 56 0 (by decide)), ⟨(m.pairC 55 0 56 1 (by decide)), extraU0⟩⟩, ⟨extraU1, ⟨extraU3, (m.upC 0 0 [1, 8] (by decide))⟩⟩⟩, ⟨⟨(m.upC 0 0 [2, 16] (by decide)), ⟨(m.upC 0 0 [2, 32] (by decide)), (m.upC 0 0 [8, 16] (by decide))⟩⟩, ⟨(m.upC 0 0 [8, 32] (by decide)), ⟨(m.upC 0 1 [1, 8] (by decide)), (m.upC 0 1 [1, 32] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 0 1 [2, 16] (by decide)), ⟨(m.upC 0 1 [2, 32] (by decide)), (m.upC 1 0 [0, 9, 33] (by decide))⟩⟩, ⟨(m.lowC 1 0 [3, 5, 9, 17, 33] (by decide)), ⟨(m.upC 1 1 [0, 3, 33] (by decide)), (m.upC 1 1 [0, 9, 17] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)), ⟨(m.upC 2 0 [3, 0, 6] (by decide)), (m.upC 2 0 [0, 6, 10] (by decide))⟩⟩, ⟨(m.upC 2 0 [0, 6, 18] (by decide)), ⟨(m.upC 2 1 [3, 0, 34] (by decide)), (m.upC 2 1 [0, 10, 18] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 3 0 [1, 19, 35] (by decide)), ⟨(m.upC 3 0 [11, 19, 35] (by decide)), (m.upC 3 1 [2, 11, 19] (by decide))⟩⟩, ⟨(m.upC 3 1 [1, 11, 19] (by decide)), ⟨(m.lowC 3 1 [2, 1, 7, 11, 35] (by decide)), (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 3 1 [2, 1, 11, 19, 35] (by decide)), ⟨(m.lowC 3 1 [2, 7, 11, 19, 35] (by decide)), (m.upC 4 0 [0, 12, 36] (by decide))⟩⟩, ⟨(m.upC 6 0 [14, 22, 38] (by decide)), ⟨(m.lowC 6 0 [7, 4, 2, 14, 22] (by decide)), (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 6 1 [2, 14, 22] (by decide)), ⟨(m.upC 6 1 [2, 14, 38] (by decide)), (m.upC 6 1 [2, 22, 38] (by decide))⟩⟩, ⟨(m.upC 6 1 [14, 22, 38] (by decide)), ⟨(m.lowC 6 1 [7, 4, 2, 14, 22] (by decide)), (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide)), ⟨(m.lowC 6 1 [7, 4, 14, 22, 38] (by decide)), (m.upC 7 1 [6, 23, 39] (by decide))⟩⟩, ⟨(m.upC 8 0 [12, 0, 40] (by decide)), ⟨(m.upC 8 1 [12, 0, 40] (by decide)), (m.upC 9 0 [13, 1, 25] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 9 0 [13, 1, 41] (by decide)), ⟨(m.upC 9 1 [11, 13, 25] (by decide)), (m.upC 9 1 [13, 1, 25] (by decide))⟩⟩, ⟨(m.upC 9 1 [13, 1, 41] (by decide)), ⟨(m.lowC 10 0 [11, 8, 14, 2, 26] (by decide)), (m.upC 10 1 [11, 14, 26] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 10 1 [11, 8, 14, 2, 42] (by decide)), ⟨(m.upC 11 1 [10, 9, 43] (by decide)), (m.upC 11 1 [10, 3, 43] (by decide))⟩⟩, ⟨(m.upC 11 1 [10, 27, 43] (by decide)), ⟨(m.upC 11 1 [9, 3, 27] (by decide)), (m.upC 11 1 [9, 3, 43] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 12 0 [13, 28] (by decide)), ⟨(m.upC 12 0 [13, 44] (by decide)), (m.upC 12 0 [14, 28] (by decide))⟩⟩, ⟨(m.upC 12 0 [14, 44] (by decide)), ⟨(m.upC 12 0 [8, 28] (by decide)), (m.upC 12 0 [8, 44] (by decide))⟩⟩⟩, ⟨⟨(m.upC 12 0 [4, 28] (by decide)), ⟨(m.upC 12 0 [4, 44] (by decide)), (m.upC 12 0 [28, 44] (by decide))⟩⟩, ⟨(m.upC 12 1 [13, 44] (by decide)), ⟨(m.upC 12 1 [14, 44] (by decide)), (m.upC 13 0 [12, 15, 45] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 13 0 [12, 9, 5] (by decide)), ⟨(m.upC 13 0 [12, 9, 45] (by decide)), (m.upC 14 0 [15, 12, 10] (by decide))⟩⟩, ⟨(m.upC 14 0 [12, 10, 6] (by decide)), ⟨(m.upC 14 0 [12, 10, 30] (by decide)), (m.upC 14 0 [12, 10, 46] (by decide))⟩⟩⟩, ⟨⟨(m.upC 14 1 [12, 10, 30] (by decide)), ⟨(m.upC 16 0 [17, 0, 48] (by decide)), (m.upC 16 0 [20, 0, 48] (by decide))⟩⟩, ⟨(m.upC 16 1 [20, 0, 48] (by decide)), ⟨(m.upC 16 1 [24, 0, 48] (by decide)), (m.upC 17 0 [21, 1, 49] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 17 1 [19, 21, 49] (by decide)), ⟨(m.upC 17 1 [25, 1, 49] (by decide)), (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))⟩⟩, ⟨(m.lowC 18 0 [19, 16, 22, 2, 50] (by decide)), ⟨(m.upC 18 1 [19, 22, 2] (by decide)), (m.upC 18 1 [19, 22, 50] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 18 1 [16, 22, 26, 2, 50] (by decide)), ⟨(m.upC 19 1 [18, 17, 3] (by decide)), (m.upC 19 1 [18, 17, 51] (by decide))⟩⟩, ⟨(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)), ⟨(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)), (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)), ⟨(m.upC 21 0 [20, 17, 5] (by decide)), (m.upC 21 0 [20, 17, 53] (by decide))⟩⟩, ⟨(m.upC 21 0 [17, 29, 5] (by decide)), ⟨(m.upC 21 0 [17, 29, 53] (by decide)), (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))⟩⟩⟩, ⟨⟨(m.upC 21 1 [20, 29, 53] (by decide)), ⟨(m.upC 21 1 [17, 29, 53] (by decide)), (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))⟩⟩, ⟨(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)), ⟨(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)), (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)), ⟨(m.upC 22 1 [20, 18, 6] (by decide)), (m.upC 22 1 [20, 30, 6] (by decide))⟩⟩, ⟨(m.upC 22 1 [20, 6, 54] (by decide)), ⟨(m.upC 22 1 [18, 30, 6] (by decide)), (m.upC 22 1 [18, 30, 54] (by decide))⟩⟩⟩, ⟨⟨(m.upC 22 1 [18, 6, 54] (by decide)), ⟨(m.upC 22 1 [30, 6, 54] (by decide)), (m.upC 25 1 [24, 29, 9] (by decide))⟩⟩, ⟨⟨(m.upC 25 1 [24, 17, 9] (by decide)), (m.upC 25 1 [24, 9, 57] (by decide))⟩, ⟨(m.upC 25 1 [29, 17, 9] (by decide)), (m.upC 25 1 [17, 9, 57] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)), ⟨(m.upC 26 1 [24, 30, 18] (by decide)), (m.upC 26 1 [24, 30, 10] (by decide))⟩⟩, ⟨(m.upC 26 1 [24, 30, 58] (by decide)), ⟨(m.upC 26 1 [24, 18, 10] (by decide)), (m.upC 26 1 [30, 18, 10] (by decide))⟩⟩⟩, ⟨⟨(m.upC 26 1 [30, 18, 58] (by decide)), ⟨(m.upC 26 1 [30, 10, 58] (by decide)), (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))⟩⟩, ⟨(m.upC 27 0 [26, 25, 31] (by decide)), ⟨(m.upC 27 0 [26, 31, 11] (by decide)), (m.upC 27 0 [25, 31, 11] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 27 1 [26, 31, 59] (by decide)), ⟨(m.upC 27 1 [31, 19, 59] (by decide)), (m.upC 27 1 [31, 11, 59] (by decide))⟩⟩, ⟨(m.upC 29 0 [31, 21, 61] (by decide)), ⟨(m.upC 29 1 [31, 21, 61] (by decide)), (m.upC 29 1 [31, 13, 61] (by decide))⟩⟩⟩, ⟨⟨(m.upC 30 0 [31, 26, 62] (by decide)), ⟨(m.upC 30 1 [31, 22, 14] (by decide)), (m.upC 30 1 [31, 22, 62] (by decide))⟩⟩, ⟨(m.upC 30 1 [31, 14, 62] (by decide)), ⟨(m.lowC 30 1 [28, 26, 22, 14, 62] (by decide)), (m.upC 31 0 [30, 27] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 31 0 [29, 27] (by decide)), ⟨(m.upC 31 0 [27, 15] (by decide)), (m.upC 31 0 [27, 63] (by decide))⟩⟩, ⟨(m.upC 31 1 [30, 23] (by decide)), ⟨(m.upC 32 0 [33, 48, 0] (by decide)), (m.upC 32 0 [34, 48, 0] (by decide))⟩⟩⟩, ⟨⟨(m.upC 32 0 [36, 48, 0] (by decide)), ⟨(m.upC 32 0 [40, 48, 0] (by decide)), (m.upC 32 1 [36, 48, 0] (by decide))⟩⟩, ⟨(m.upC 32 1 [40, 48, 0] (by decide)), ⟨(m.upC 33 0 [35, 37, 49] (by decide)), (m.upC 33 0 [37, 49, 1] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 33 1 [41, 49, 1] (by decide)), ⟨(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide)), (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))⟩⟩, ⟨(m.upC 34 0 [35, 38, 50] (by decide)), ⟨(m.upC 34 0 [35, 38, 2] (by decide)), (m.upC 34 0 [35, 42, 2] (by decide))⟩⟩⟩, ⟨⟨(m.upC 34 1 [38, 50, 2] (by decide)), ⟨(m.lowC 34 1 [35, 32, 38, 42, 2] (by decide)), (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))⟩⟩, ⟨(m.upC 35 0 [34, 33, 39] (by decide)), ⟨(m.upC 35 0 [34, 51, 3] (by decide)), (m.upC 35 0 [33, 51, 3] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.lowC 35 0 [34, 33, 39, 43, 3] (by decide)), ⟨(m.lowC 35 0 [34, 33, 39, 51, 3] (by decide)), (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))⟩⟩, ⟨(m.upC 36 0 [37, 38, 52] (by decide)), ⟨(m.lowC 36 1 [37, 32, 44, 52, 4] (by decide)), (m.upC 37 0 [36, 39, 33] (by decide))⟩⟩⟩, ⟨⟨(m.upC 37 0 [39, 45, 5] (by decide)), ⟨(m.upC 37 0 [39, 53, 5] (by decide)), (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))⟩⟩, ⟨(m.lowC 37 0 [36, 39, 33, 53, 5] (by decide)), ⟨(m.lowC 37 0 [36, 39, 45, 53, 5] (by decide)), (m.sepC 38 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 38 0 [36, 46, 54] (by decide)), ⟨(m.lowC 38 0 [39, 36, 34, 46, 54] (by decide)), (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))⟩⟩, ⟨(m.lowC 38 0 [39, 36, 34, 54, 6] (by decide)), ⟨(m.lowC 38 0 [39, 36, 46, 54, 6] (by decide)), (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 38 0 [36, 34, 46, 54, 6] (by decide)), ⟨(m.lowC 38 1 [39, 36, 34, 46, 54] (by decide)), (m.sepC 39 (by decide))⟩⟩, ⟨(m.upC 39 1 [38, 47, 55] (by decide)), ⟨(m.upC 39 1 [38, 47, 7] (by decide)), (m.upC 39 1 [38, 55, 7] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 41 0 [45, 57, 9] (by decide)), ⟨(m.upC 41 1 [43, 45, 57] (by decide)), (m.upC 41 1 [43, 45, 9] (by decide))⟩⟩, ⟨(m.upC 41 1 [45, 57, 9] (by decide)), ⟨(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)), (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)), ⟨(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)), (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))⟩⟩, ⟨(m.upC 42 0 [40, 46, 58] (by decide)), ⟨(m.upC 42 0 [34, 58, 10] (by decide)), (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 43 0 [42, 41, 35] (by decide)), ⟨(m.upC 43 0 [42, 35, 59] (by decide)), (m.upC 43 0 [41, 35, 59] (by decide))⟩⟩, ⟨(m.upC 43 1 [41, 47, 59] (by decide)), ⟨(m.upC 43 1 [47, 59, 11] (by decide)), (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 43 1 [42, 41, 35, 59, 11] (by decide)), ⟨(m.sepC 44 (by decide)), (m.upC 44 0 [36, 60, 12] (by decide))⟩⟩, ⟨(m.upC 45 1 [41, 61, 13] (by decide)), ⟨(m.upC 47 1 [46, 45, 43] (by decide)), (m.upC 47 1 [46, 45, 39] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 47 1 [46, 43, 39] (by decide)), ⟨(m.upC 47 1 [45, 43, 39] (by decide)), (m.upC 47 1 [43, 39, 63] (by decide))⟩⟩, ⟨(m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)), ⟨(m.upC 48 0 [49, 32] (by decide)), (m.upC 48 0 [50, 32] (by decide))⟩⟩⟩, ⟨⟨(m.upC 48 0 [50, 16] (by decide)), ⟨(m.upC 48 0 [52, 56] (by decide)), (m.upC 48 0 [56, 16] (by decide))⟩⟩, ⟨(m.upC 48 0 [32, 16] (by decide)), ⟨(m.upC 48 1 [49, 32] (by decide)), (m.upC 48 1 [49, 16] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 48 1 [50, 32] (by decide)), ⟨(m.upC 48 1 [50, 16] (by decide)), (m.upC 48 1 [32, 16] (by decide))⟩⟩, ⟨(m.upC 49 0 [48, 53, 57] (by decide)), ⟨(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)), (m.upC 49 1 [48, 51, 57] (by decide))⟩⟩⟩, ⟨⟨(m.upC 49 1 [48, 57, 33] (by decide)), ⟨(m.upC 49 1 [48, 57, 17] (by decide)), (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))⟩⟩, ⟨(m.upC 50 0 [48, 54, 58] (by decide)), ⟨(m.upC 50 0 [48, 58, 34] (by decide)), (m.upC 50 0 [48, 34, 18] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 50 0 [51, 54, 58, 34, 18] (by decide)), ⟨(m.upC 50 1 [51, 48, 58] (by decide)), (m.upC 50 1 [51, 48, 34] (by decide))⟩⟩, ⟨(m.upC 50 1 [48, 58, 34] (by decide)), ⟨(m.upC 50 1 [48, 58, 18] (by decide)), (m.upC 50 1 [48, 34, 18] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 50 1 [51, 54, 58, 34, 18] (by decide)), ⟨(m.upC 51 0 [50, 35, 19] (by decide)), (m.upC 51 0 [49, 35, 19] (by decide))⟩⟩, ⟨(m.upC 51 0 [59, 35, 19] (by decide)), ⟨(m.upC 51 1 [50, 55, 59] (by decide)), (m.upC 51 1 [50, 59, 19] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 51 1 [49, 55, 59] (by decide)), ⟨(m.upC 51 1 [55, 59, 19] (by decide)), (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))⟩⟩, ⟨(m.lowC 51 1 [50, 49, 55, 35, 19] (by decide)), ⟨(m.lowC 51 1 [50, 49, 59, 35, 19] (by decide)), (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))⟩⟩⟩, ⟨⟨(m.upC 52 0 [53, 48, 60] (by decide)), ⟨(m.upC 52 0 [54, 48, 60] (by decide)), (m.upC 52 0 [48, 60, 36] (by decide))⟩⟩, ⟨(m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)), ⟨(m.lowC 53 1 [52, 55, 49, 37, 21] (by decide)), (m.upC 54 0 [50, 38, 22] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 54 0 [62, 38, 22] (by decide)), ⟨(m.lowC 54 0 [55, 52, 50, 62, 22] (by decide)), (m.upC 54 1 [55, 38, 22] (by decide))⟩⟩, ⟨(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide)), ⟨(m.upC 55 1 [54, 53, 39] (by decide)), (m.upC 55 1 [54, 51, 39] (by decide))⟩⟩⟩, ⟨⟨(m.upC 55 1 [53, 63, 39] (by decide)), ⟨(m.upC 55 1 [51, 63, 39] (by decide)), (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))⟩⟩, ⟨(m.upC 56 1 [60, 48, 40] (by decide)), ⟨(m.lowC 57 0 [56, 61, 49, 41, 25] (by decide)), (m.upC 57 1 [59, 61, 49] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 57 1 [59, 61, 25] (by decide)), ⟨(m.upC 57 1 [59, 41, 25] (by decide)), (m.upC 57 1 [61, 41, 25] (by decide))⟩⟩, ⟨(m.upC 57 1 [49, 41, 25] (by decide)), ⟨(m.lowC 57 1 [56, 59, 61, 49, 41] (by decide)), (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 57 1 [56, 59, 49, 41, 25] (by decide)), ⟨(m.lowC 57 1 [56, 61, 49, 41, 25] (by decide)), (m.sepC 58 (by decide))⟩⟩, ⟨(m.upC 58 0 [62, 42, 26] (by decide)), ⟨(m.upC 58 1 [59, 62, 26] (by decide)), (m.upC 58 1 [59, 50, 26] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 58 1 [62, 50, 26] (by decide)), ⟨(m.lowC 58 1 [59, 56, 62, 50, 42] (by decide)), (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))⟩⟩, ⟨(m.sepC 59 (by decide)), ⟨(m.upC 59 0 [58, 57, 27] (by decide)), (m.upC 59 0 [57, 51, 27] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)), ⟨(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)), (m.upC 59 1 [58, 57, 51] (by decide))⟩⟩, ⟨(m.upC 59 1 [58, 57, 43] (by decide)), ⟨(m.upC 59 1 [58, 51, 43] (by decide)), (m.upC 59 1 [58, 43, 27] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 59 1 [51, 43, 27] (by decide)), ⟨(m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)), (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))⟩⟩, ⟨(m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)), ⟨(m.upC 60 0 [61, 52] (by decide)), (m.upC 60 0 [61, 44] (by decide))⟩⟩⟩, ⟨⟨(m.upC 60 0 [62, 44] (by decide)), ⟨(m.upC 60 0 [52, 44] (by decide)), (m.upC 60 0 [52, 28] (by decide))⟩⟩, ⟨⟨(m.upC 60 1 [61, 44] (by decide)), (m.upC 60 1 [52, 44] (by decide))⟩, ⟨(m.upC 60 1 [52, 28] (by decide)), (m.upC 61 0 [60, 57, 45] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.upC 61 1 [60, 57, 29] (by decide)), ⟨(m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)), (m.upC 62 0 [63, 60, 54] (by decide))⟩⟩, ⟨(m.upC 62 1 [60, 58, 30] (by decide)), ⟨(m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)), (m.upC 63 1 [59, 47, 31] (by decide))⟩⟩⟩, ⟨⟨(m.bitC 1 0 0 (by decide)), ⟨(m.bitC 1 0 1 (by decide)), (m.bitC 1 0 3 (by decide))⟩⟩, ⟨(m.bitC 6 0 0 (by decide)), ⟨(m.bitC 10 0 0 (by decide)), (m.bitC 14 0 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 18 0 3 (by decide)), ⟨(m.bitC 19 0 4 (by decide)), (m.bitC 21 0 4 (by decide))⟩⟩, ⟨(m.bitC 22 0 2 (by decide)), ⟨(m.bitC 25 0 3 (by decide)), (m.bitC 26 0 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 26 0 4 (by decide)), ⟨(m.bitC 35 0 1 (by decide)), (m.bitC 35 0 2 (by decide))⟩⟩, ⟨(m.bitC 35 0 4 (by decide)), ⟨(m.bitC 36 0 2 (by decide)), (m.bitC 37 0 2 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 37 0 4 (by decide)), ⟨(m.bitC 38 0 0 (by decide)), (m.bitC 38 0 1 (by decide))⟩⟩, ⟨(m.bitC 38 0 2 (by decide)), ⟨(m.bitC 40 0 1 (by decide)), (m.bitC 40 0 3 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 42 0 2 (by decide)), ⟨(m.bitC 42 0 3 (by decide)), (m.bitC 42 0 4 (by decide))⟩⟩, ⟨(m.bitC 45 0 3 (by decide)), ⟨(m.bitC 49 0 0 (by decide)), (m.bitC 49 0 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 49 0 2 (by decide)), ⟨(m.bitC 50 0 0 (by decide)), (m.bitC 50 0 2 (by decide))⟩⟩, ⟨(m.bitC 53 0 1 (by decide)), ⟨(m.bitC 57 0 0 (by decide)), (m.bitC 57 0 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 0 1 3 (by decide)), ⟨(m.bitC 1 1 0 (by decide)), (m.bitC 1 1 1 (by decide))⟩⟩, ⟨(m.bitC 3 1 0 (by decide)), ⟨(m.bitC 3 1 1 (by decide)), (m.bitC 3 1 2 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.bitC 6 1 3 (by decide)), ⟨(m.bitC 6 1 4 (by decide)), (m.bitC 10 1 1 (by decide))⟩⟩, ⟨(m.bitC 10 1 2 (by decide)), ⟨(m.bitC 12 1 3 (by decide)), (m.bitC 13 1 3 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 18 1 0 (by decide)), ⟨(m.bitC 19 1 3 (by decide)), (m.bitC 20 1 1 (by decide))⟩⟩, ⟨(m.bitC 20 1 2 (by decide)), ⟨(m.bitC 20 1 3 (by decide)), (m.bitC 21 1 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 21 1 2 (by decide)), ⟨(m.bitC 21 1 3 (by decide)), (m.bitC 22 1 1 (by decide))⟩⟩, ⟨(m.bitC 24 1 1 (by decide)), ⟨(m.bitC 24 1 3 (by decide)), (m.bitC 29 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 30 1 0 (by decide)), ⟨(m.bitC 30 1 1 (by decide)), (m.bitC 30 1 2 (by decide))⟩⟩, ⟨(m.bitC 30 1 4 (by decide)), ⟨(m.bitC 36 1 0 (by decide)), (m.bitC 36 1 2 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 36 1 3 (by decide)), ⟨(m.bitC 38 1 0 (by decide)), (m.bitC 38 1 1 (by decide))⟩⟩, ⟨(m.bitC 40 1 2 (by decide)), ⟨(m.bitC 40 1 3 (by decide)), (m.bitC 41 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 43 1 0 (by decide)), ⟨(m.bitC 43 1 1 (by decide)), (m.bitC 43 1 3 (by decide))⟩⟩, ⟨(m.bitC 46 1 3 (by decide)), ⟨(m.bitC 46 1 4 (by decide)), (m.bitC 47 1 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 48 1 3 (by decide)), ⟨(m.bitC 49 1 1 (by decide)), (m.bitC 50 1 0 (by decide))⟩⟩, ⟨(m.bitC 51 1 0 (by decide)), ⟨(m.bitC 51 1 1 (by decide)), (m.bitC 51 1 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 51 1 3 (by decide)), ⟨(m.bitC 53 1 2 (by decide)), (m.bitC 54 1 4 (by decide))⟩⟩, ⟨(m.bitC 57 1 0 (by decide)), ⟨(m.bitC 57 1 1 (by decide)), (m.bitC 57 1 2 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.bitC 58 1 0 (by decide)), ⟨(m.bitC 58 1 1 (by decide)), (m.bitC 58 1 2 (by decide))⟩⟩, ⟨(m.bitC 59 1 0 (by decide)), ⟨(m.bitC 59 1 3 (by decide)), (m.bitC 60 1 3 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 61 1 0 (by decide)), ⟨(m.bitC 61 1 1 (by decide)), (m.bitC 62 1 0 (by decide))⟩⟩, ⟨(m.bitC 62 1 1 (by decide)), ⟨(m.pairC 4 0 16 0 (by decide)), (m.pairC 4 0 28 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 4 1 28 0 (by decide)), ⟨(m.pairC 4 1 28 1 (by decide)), (m.pairC 4 0 32 0 (by decide))⟩⟩, ⟨(m.pairC 4 0 35 0 (by decide)), ⟨(m.pairC 4 0 38 0 (by decide)), (m.pairC 4 1 38 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 0 41 0 (by decide)), ⟨(m.pairC 4 1 44 0 (by decide)), (m.pairC 4 1 52 0 (by decide))⟩⟩, ⟨(m.pairC 7 0 35 0 (by decide)), ⟨(m.pairC 8 0 16 0 (by decide)), (m.pairC 8 0 19 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 8 0 28 0 (by decide)), ⟨(m.pairC 8 0 32 0 (by decide)), (m.pairC 8 0 35 0 (by decide))⟩⟩, ⟨(m.pairC 8 1 35 0 (by decide)), ⟨(m.pairC 8 0 38 0 (by decide)), (m.pairC 8 0 44 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 0 52 0 (by decide)), ⟨(m.pairC 8 0 56 0 (by decide)), (m.pairC 11 0 16 0 (by decide))⟩⟩, ⟨(m.pairC 11 0 22 0 (by decide)), ⟨(m.pairC 11 0 32 0 (by decide)), (m.pairC 11 0 35 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 11 0 38 0 (by decide)), ⟨(m.pairC 16 0 19 0 (by decide)), (m.pairC 16 0 35 0 (by decide))⟩⟩, ⟨(m.pairC 16 1 35 0 (by decide)), ⟨(m.pairC 16 0 38 0 (by decide)), (m.pairC 16 1 38 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 16 0 44 0 (by decide)), ⟨(m.pairC 16 0 44 1 (by decide)), (m.pairC 16 0 52 0 (by decide))⟩⟩, ⟨(m.pairC 16 0 56 0 (by decide)), ⟨(m.pairC 19 0 32 0 (by decide)), (m.pairC 19 0 35 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 19 0 38 0 (by decide)), ⟨(m.pairC 21 0 32 0 (by decide)), (m.pairC 21 0 35 0 (by decide))⟩⟩, ⟨(m.pairC 21 0 38 0 (by decide)), ⟨(m.pairC 21 0 44 0 (by decide)), (m.pairC 21 0 52 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 21 0 56 0 (by decide)), ⟨(m.pairC 22 0 35 0 (by decide)), (m.pairC 22 0 38 0 (by decide))⟩⟩, ⟨(m.pairC 22 0 44 0 (by decide)), ⟨(m.pairC 22 0 52 0 (by decide)), (m.pairC 25 0 32 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 25 0 35 0 (by decide)), ⟨(m.pairC 25 0 38 0 (by decide)), (m.pairC 25 0 52 1 (by decide))⟩⟩, ⟨(m.pairC 26 0 32 0 (by decide)), ⟨(m.pairC 26 0 35 0 (by decide)), (m.pairC 28 0 35 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 28 1 35 0 (by decide)), ⟨(m.pairC 28 0 38 0 (by decide)), (m.pairC 28 1 38 0 (by decide))⟩⟩, ⟨(m.pairC 28 0 44 1 (by decide)), ⟨(m.pairC 32 0 35 0 (by decide)), (m.pairC 32 1 35 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 32 0 38 0 (by decide)), ⟨(m.pairC 32 1 38 0 (by decide)), (m.pairC 32 0 44 1 (by decide))⟩⟩, ⟨(m.pairC 32 0 52 0 (by decide)), ⟨(m.pairC 32 0 56 0 (by decide)), (m.pairC 35 0 38 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 35 0 41 0 (by decide)), ⟨(m.pairC 35 0 44 0 (by decide)), (m.pairC 35 0 44 1 (by decide))⟩⟩, ⟨(m.pairC 35 0 47 0 (by decide)), ⟨(m.pairC 35 0 52 0 (by decide)), (m.pairC 35 0 52 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 35 0 55 0 (by decide)), ⟨(m.pairC 35 0 56 0 (by decide)), (m.pairC 35 0 56 1 (by decide))⟩⟩, ⟨(m.pairC 38 0 41 0 (by decide)), ⟨(m.pairC 38 0 44 0 (by decide)), (m.pairC 38 0 44 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 38 0 47 0 (by decide)), ⟨(m.pairC 38 0 52 0 (by decide)), (m.pairC 38 0 52 1 (by decide))⟩⟩, ⟨⟨(m.pairC 38 0 55 0 (by decide)), (m.pairC 41 0 47 0 (by decide))⟩, ⟨(m.pairC 44 1 52 1 (by decide)), (m.pairC 44 0 56 0 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end Packed313Bank.Shared0


namespace Packed313Bank.L0Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed313Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x19a809aa18d5046a006ac3ea81eaa07541b55c16a806aa1d540d5581550655412a802abc3ca81caa06541a5582950095438a818ab81150615410a800ab0fca07ca81e506e57c1728072a1d940d958165066541328032b87a503a540d28352b054a014a8725032578125062541128012b0f8a078a81c506c57058a018a87450345605141915048a008afc3c281c2a06150d0a050ac0428382a0c140415c3028102a00141fe583f901f9437c817cbc07c83bca0de405e586790279403c83dcb83b901b9435c815cb01720e72833901397c31c811ca00e41f6583d901d9436c816cb80d9075941ac80acb0cb204b280590799783990199434c814cb01320e328319011970c320432801907e960fa407a50dd205d2fe03a41da506d281690669609a401a50f520752e06a41aa505520152c3948194a04a418a5e08a400a50f920792c0e48364a0b240325c3a481a4a052419258249004943c481c4be06241a2505120112c3848184a04241825c1048004a1fc40fc581f106f141788078bc3b881b8a05c419c58271007143d881d8b81b106b141588058b0e620662813106317e08c400c50fa283d101d161b440b4501a20ea2e0d4405450ca204a2c02883c8a0e440645e1a440a4501220e22c1888088a18440845c00883f0a0f84078586e102e1407083b0be0d8405850cc204c2c03083d0a0e840685c3508150a02841c858321012143108110bc01083e0a0f04070586c102c1406083a0b8341014143208120b00820f02838101817f868102814040a1c040c058101060141008000b87fe03fe42ff00ff30dfc05fc80fe077e7837e017e433f013f300fc0f7c83be01be70d7c057c80be073e60cf804f90c7c047cf803e07de41ef00ef30dbc05bc80de075e706bc02bc865e025e601781e79073c033cf0d3c053c809e071e60c7804790c3c043ce00781fb907dc03dcc3770177203b81db9f836e016e4337209b801b987ae03ae40d70357382ae00ae439701973025c0c5c822e002e787ce03ce40e703673059c019c874e034e7029c0c9c824e004e61e380e39031c0d1cf828e008e438701873021c0c1c820e000e70fec07ec81f606f660bd803d90eec06ecf02ec0cec8276007661ed80ed9036c0d6ce0ad802d90e6c066cc09b031b208d800d9fc3eb01eb207590dac05acc06b03ab20d580559c32b012b201581e5983960196434b014b3c04b038b20c58045986160216400b03f3383e601e643730173301cc0ecc836601667c3330133201981e9983a601a643530153380a607264193009330c4c044c802607c6783c601c6436301633018c0e8c8346014670c8c048c8046078660e1806190d0c050cfc043038320c19020c0c0cc103000321fe80fe9c0fd037d20be803e9877a037a40bd033d3c13d003d21ee80ee981ba06ba415d005d3873a033a409d031d30474007487da03da7c0ed036d20b680369875a035a40ad032d3825a005a43cd01cd303340d34829a009a7871a031a408d030d30434003487ea03ea703d40dd482ea00ea61da80da902d40cd4ff826a006a43d520ea806a986aa02aa405503953832a012a43150115300540f9483ca01ca786ca02ca406503a5306940294864a024a700940f14838a018a61a280a2901140e14f830a010a43050105300140fe483f201f270de405e480f2077260dc805c90ce404e4f00e40f6483b201b261ac80ac901640e64e0cc804c90c640464c01903e920f480749f86d202d2406921d480d49815206524129002938792039240c90349305240124871203127811206124109000930fc407c481e206e2705c401c48762036260588198904c400c4f87a203a240d1035130544014487220322702440c448222002261f080f0903840d84f058401848742034260508190904840084e1e080e0903040d04c141004121c080c09fc08103012080900040ff8c1fe02fe207f01bf1c17e007e21df00df1817c067c413e003e3c3de01de206f01af182bc00bc439e019e3813c063c411e001e30fb807b881dc06dc7c16e006e21d700d71815c065c412e002e3879c039c40ce034e305380138871c031c7811c061c410e000e30fd807d881ec06ec705d801d8876c036c605b019b104d800d8fc3d601d6206b10d580558c056039620cb004b1c3160116200b01f3183cc01cc436601663c06603a620d300531864c024c402603c63838c018c43460146301180e18830c010c7c3060106200301fd183f401f4437a017a380f4077441ba00ba30ce804e8807407b4783b401b4435a015a301680e688334013470c680468803407d460f5007510da805a8ff01a80ea8835440aa032a304a800a887940394703280d288294009461c500c5102280c28f0428002887e403e4607901b9105c801c8e1d900d9102c80cc8c132003221e900e91f03480d4882a400a461c900c9102480c48e089000910f880788c0e2036220b100311e1d100d1102880c88c122002221e100e11c0c2034220a10021187040304408203023f0408000887f841fc00fc30df005f080f80778706f002f086780278601e01ee107700370f0d70057080b8073860ce004e10c700470e00e01f6107b003b0c36c016c203601d61f06b002b086580258601601e6107300330e1a600a6101300e30c18c008c218600861e00601fa107d003d0c3740174203a01da1c1b400b4219a009a1806807a841d400d43f86a802a8405421ca00ca18128062841140014387c803c840e40364305900190874803487814806484124002430f100710818806887051001108708030860420182104100010f87f003f040f80378305e001e087700370702e00ce08270007061ec00ec103600d60f0560016087300330604c018c104600060e1f400f4103a00da0c168006821d400d41f815006504128002830f200720819006907052001208710031060440184104200020f0fc007c081e006e060b8003810ec006c0e0580198104c000c0c3d001d0206801a81f054001408720032060480188104400040e1f000f0103800d80c160006021d000d01e0500190104800080c3c001c0206001a01c140004021c000c0181000600410000003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbeb060d831ec1be20b6d076083cb414612ca984768228c11060c8314648304c1c060b6d05ee821ec4e533ea1071a4eca6180208a306f587fac12760abb07dd83bec1be20d6d05b688f2418da0a6d17e48b604167a097b06bd821ac14d60a3b05038338c1e5a0a31044083b0415aa0c3497e4c228c166a0c83049a8304c1e1a0eac91e4c228c1512091b068d82c6c10d60a6b06b5836ec1af60e0716c08220c7c1224809564ceb04190532c9876083e0245930e3504418f824429134c991a08220a49930c091484822ca519308ed04418320c1006301097a4c89441be137499b9089d2611922ea09da4cb6041c692b4987498248a66930a6b06bd48d2611063d4986418b52619fa08fd067185ff41e392949857482a9413b1214985ee82b527c930e530bf94b9261e5a2ac09b24c274c181126499cc082eac1b560e1b0544830041c223b089a24c2b5417ba08829c24c24b47711284987c58212c14a60e530495830ac5e11278987498fb42771308c3066882432671308a30fff82b141d8a0e5f06d382e3c1c8a3189844a82b6c5ba209da9744c3b941245368993088f8224d130e1b068d82eac14d6099b0635835ec4c222b509244c274c10660a5305a9820ac1e562f099ff08dc261326094306914ec2610820f809584c391471613309852983d2a461308ed045182cd41cda0c6304498f28252130a5304e94c4261f02324106d54f82611da08a306418220c3ffa0c0314084c8261d9a33f09104c294c10553c0984768228c4c220c83044187ff41e3a0f7d072e8338c1b3208071df8c2eac13352bf19f8883bca67e317ff0fff82a4412cd2df185048352479e125f186ba8255413a929f184768228c1906088305098338c180617fd078e82b5445e30a5d051a4f3c617fe17ff1c788a4c41afd38f1845182cd46ce20c531cc08bb441e9a0bab1398823241e220a91067583bac13d6086b0735835ac1d760c7b0bfd8ec8412d936718bff825fc64820c0104768228c1b560e7b04038e40415220ceb057583bac13d6086b0535839ac1ad60cdb060d8376c2ff609f116c08320c11060e1107a483e04112a0dd105098338c114a17fd047e83c72456308a306648224c112a0a1306714e2c617fe17ff1d188dcc462613f3184758874447a1373186a48a4c24e630e631d10827ec17f634c10435839ac1d760c7b0756825b252630ecd17684c4c612fe0d7f1cc082eac100e390119e84e8c617fe17ff17608e4044862097f19e8835fa486326c1054482a4415d60eeb0535839ac18360c7b07668a74257a32ec11c804cf46152223d1847582bac5ba30bab0535839ec173624d094e8c7fc463a30f8905b6487464e4239009f68c264c10c52ed1912885fc26da30eb1040c8281275a30c01059a826641b320c83057e839a464a124d193088266453020d989868c23ac15d63f5185d5829ac1b560e7b05cd8ad46180208ed04cc8366418320819078e82da41f0129518728823c262a339910750837527ca30ac304e18218c2fda0b2b04a98332a64a30d2107c04894615220c1b053582baa68a30bff1828822e415720b4e9828c2ffc3ffe0f67065c83c9a6f230e6d1920826ea77230e4b04a58294c1ca6082b06958ff84132609229cc8c3db41e460a0b07058294c1aa60f4b0495828ac7fc20aa31e0848a461c5a08629e48c2a4411d60ceb05d5821ac1c36089b062482a227e230e5306154bc461e8617ec9b88c2a44180208eb057583bac17560a6b073585fac1c360c1b063d82a2416da0f8912d0837c26c230ecd1cd04984611da0f3d055e83c72642308ed14f08228a7823099304918348c13863811872185fb250230ce31808c3df41e39201198d082e6a7fc30f6d07918cf8410c60e8304c18388a67c30e9305618248a7bc30a5307254b786187a0e3d0bf6497863fc60c5d057e4a7864dc20f1d06ee85ff416461fe3067149b8611da08a3062e83df416460b1306714b386180208ed0441828d417ba0b2107c082b5475420faa9bb0c300411da08a3059a82a4419d60aeb0775821ac14d60e6b044d83aec18360d3b06ed828d417ba0ad5079083c741efa0ce305568324c60c20c490ff2827c260c30af105c4822527f432dc107d94be8611da0e7b16c08320c110629a111d0c24d41c6a0a5d05ee83c724b43092104d84e686186a29a1869d8c68614d60aeb05484fa8614d60d3a9750c8a841ad936a187a683ab24d430ef505464ea8610d60a3a9550c220c65432a4116c048a8666020c7a9e50c3c0c11060b9d057e492861df617fb05d5835ac1b5609eb1790cf08415213721936082a224e430bab04034ec8611da08a3059a83ab418c60c13064183c0c1dba31209490c30e41db13121870d833ec15120b1107014d88610562621852982fca744308ed045183ef410fa0f029e10c300413420c6107c04908611460d1b050388e0260430b6d06418220c5f830c1304498338a4f8317fb06b5827ac152133c1952083c7247830a93044a4f70614d60b9a96e0c294c1ce535c1846183aba4b830c070435836ec11920e6c90e0c228c19c62ec185488ec04100d26c199208386a75830c1306714ab0611460e1b040382a2459830a6d06714d3061df60bab070d8a30611920a889860c89045b0223409fa0c2024112e0857060449d0610121fff04d38299c18112341860087ffc1df60dfb05d5829ac1b560d3b049a83d841f42096107138341c1f012a41873d8c906175639809120c228c1d9a2d81049a835b416da0c830441824ec11260c1305d58201c19c53b8187b682a7c10be17ec91c0c338c195a0a8896c0c23b4197a0b3d078e4e60611d60a9094c0c300411da0dab073d8d2041f020b69054883c7413d60fdd06b585fec110534818690830024903089307364e206180208ed040c830641f020f1d1b80c25ac1ad60b7a9d80c2eac11d52b0186ed8cc061cd60eeb05484f406101217ff044f82afc18113901845182ffc2ffe220104bf835fc1efe0c9f075f8364c1f260ce29100c228c17fe0b9304298314c1bfe0f9f043f833fc19c5) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2d8104414d9d61ec227c104768228c2ffe0a910475833ac1756086b04038216c676a0dcf1ea4823b41dba0903078e8217441a933b587e2838e41552353506598394c10e6081106ac829f45b020c82975ac3d84556936b584038e404756b27c104414aad6648222b4995ac369410c522b584038e40470312cb5873d82dec17560d6b0475825ac5e4120b586618218a7e6b393504a88272411e20f5305698294c1aa60f4b07598c4d26a6b0e39055482a62726b29d51b6a8c4d61eda343505d482a6415ca0b6507a18348c18560e53077982d4412f13435981a85fb2486b0ec9069883dc2506b0add04914c0d61b520b51054c8226419ca0b6506f4823c41ea608d305298394c1ae60ef304dc821e253ab08b307598294c1aa60b511eaa4db561e960ccb05298254c1ea60bd31e8083b2469ab0b51047849356147209e9064c4a3561f8a0aa906ac483561e4a08d89faac23b419060e99072e823a276ab08a314648280c19c5235591d0823b27aab09d305698f4041d9208f09caac3c8c1f8a0e39055482a6411660cb305298394c1ae6092b0779826e410c60d43063c4915618020ba1073083e0260ab08d3072983bca7f2b0c0106d0829841f01279585ac82bf2772b095305554ae564b2a361506ab8267c177e2e6517b2496561146083d114a83224158a0ec5064b824245cca0f611ec283e1449b1229584518e31411462515173288d9478420dab063582eac14d60fbb077d835b416da3a2104418dd9411260a0912104945618020f91042882d5c5c2a0f6106f84b856548a08a29b0ac30044aca2ce507c88214418a20f09044482d5c15020d09058b83e1417e21feb060d82eac14d60b6b05ad8201c13b6087b06fd835b416da36e5045183014112a0f1307098338a6dcb08a3054983e9419c60c910609825d41e052ce584518b99476ca2f65056283b141ede0f8516c24bd961ec223649bb2ce2941f0a39389db2c228c105a333905b648d966a32333915a283e1449492565877c8ab145c4a2e650437826bc46892e65845182cd4188a333906b682db4185a3da504848258c658a0adb076d8276c1756086b0535836ac1d760c1b1e1083ab41fa21ff09ed2c228c714a33390692835b416da0cad12528f0841b560c6b05d5829ac15b60efb05038225474420a9306714929644a229d09c52ca6141ada0b6d1b928f0844d822cc49b92c228c1b560c6b05d5829ac15b60efb068d8281c74420a8905368332419c60e13044a4b896180208a307c88214418a20f09044482d5c1a120917062282fc43fd6081b060d82eac10d60a6b04dd8201c1ab608fb04ed821ec1bf60d6d05b68db1419c60a93043682254124a23089b62c228c1c26081307bc4ab161f7234c49962c228c158a0ec5044a4b3165be20a889a62c228c6a8a38c58416830b418ae0b6d07dd82eac1b563c2117504ed1612420f8095a2c28246e21334587968b302468b2d451ea2c282447712d4587b0899226a8b0c0104518ba14508a0f91042883c2416ae0f611950837c4548b1feb060d82eac14d60807043d837ec60420d6c9422c9e14530a0d6d101c8d30474423ee893c2c228c158a0ec51c9c880e47b0b2b01044a4b616112a0adb1e9c8376a730b2a8507914a6161f760bab06d58f0847bd12e8585048382412120e8913824aa1611660eb305298354c12560a2b043183a4c1a4528859b8287ffc134e0f6107668dc426e0b0ecd1382c23b43ffe23b905138299c16ce0ce704838f1e454f2240506b683eec10f60c7b05d5829ac1cd60e7b069d82fec5b02088311d08320a480b08a304d68e7e416da0fbb063d82eac1cd60e7b067d8201c17f62d8104418f82411262ca906714e7e63ffe0a2d07c4822b418ce08c305e18213449123b911bbc88de44e82087b05d5832c414d60e7b05c6834ec5b020e55071a4dde646f20bab073d8c304132a3d1891bcc2cd43fd60fdb049d837c41c620bc31dc882e341caa0e35061a832f410820a54953cc30041f42096107c04f1e611460dab0635825ac17560a6b06b583eec1df60b7b06b682db45b02242104498220a47730f611b884f6e6180208ed05ff87ffc166a0f6707b083b3445420b6d07c4822b473020a9105d5833ac15d617eb0435829ac5342083b060d837c413620f21044089ce61c6a0c3507ce8295266730fbb063d8f4e617560e6b06d583bac5e41393985ff87ffc49b20ef1101c83d841ecd36399460835b24c730fc5071c82aa4153208b306598294c1ca609b3043982e6414b1303985ca82f5240730c01045185ffc3ffe0f6107d0825841b4e096705b38339c1f020dab0635825ac17560a6b06b583eec1df60d1b050382dec1ada0b6d05448b60414da2ac8926cc228c17fe17ff0fff8d464193e0d9f07cf8397c16120b6306d383b3444b13d59860082cd411d60ceb057583bac1756086b0535839ac1b560ebb069d831ec78b20f80912cc966448b13c5985b6824d418aa0eac922cc8e645d4237910600825d473020bab06d5839ec1f022d8107608d32247332f491cc082eac2fd609b092ccc2a44180208eb067582bac1dd609eb05d5821ac14d60e6b06b5839ec1d760c1b069d831ec2ff62d8105b6838d45f920f2106f84dc6617e61ff8938cc23b411fa0c83042e83d6246330803078e4f46650920ad104864d46611460bff0bff82cd470320cff0731825fc744209fb05fd8d30410d60e6b075d831ec1ada36a104b64e06617fe17ff0fff8dfa41afe23e907b34dfa62ffe1fff1cf483dfc19ce23e987668dd227bd30fbb05d58386c4e920a889cf4c5ffc3ffe264904b38fba61d9a36691c748b6041cf60d7b1974c2eac14d60fbb068d835b449d30b4905444e3a64ed20a89070d82eac1f760efb11e4835b24ed308ed055882d241ada0fbb043d831ec17560a6b0735830ec1cf60807069d82fec4591366986008eca417560dab070d839ec19f60a8916c08cea41ada087b05358306c1a760df1071a824d41d822ba9859083e0267530c011560831b414da2ca904fd837ec17f623410435829ac1cd6) (ReplayFast.packedGroup 6 0xe4b07a5824ac10960c090bf683d7411ba0b8d07d68218c1c5a0f511491c21541219312385618288a42470f6d1ce183d7458460f53052983d2c2fda0e9d054e8877258470f6d079183dc463ba09d305e9820cc14a6095305a983e2c19960f2b0bf683a74153a0c0d1ae1c38b4158608629ce1c3db461860f7107728c77413a60dd305e98294c1ca6095304158252c19960d8d046e85fb4153a0a229861c20241eda0f2307a98234c14a60e5304e98392c1e96092b0425830241b1a098d046e83eb42fda0863074e82a741c5a0c0c9d21c20241eda0f2305ff85ffc3ffe0a8307418260c1b060b8305d183e8c178e0827056b83c3c14be0c3f053f83bfc1dda0ded04d1827fc16fe08e70629838a415720af5076a89f74130a24dd175e8e5f4169a08bf19018980c4efa2e0307b883d4c1da60a5305a98274c1ce60c0b072583f2c1c560c0906c68d674175a0e490572891f411a92e038404834c456f9260386a8824b47dfa08f09901c2ffc7ffa0fb1127e824b4141a084b07298272c15420d3c9ffec200453fa26fd1e7e82004101209d306058392c18120d8d05d68370411a929fd86a8824b41ae23efd85068234c6dfb0e53042549bf61002277d127e826341c963cfd852983d4c14820d70927ec20241a620fb106048274c14a60f8b042a838324efb08091ebe8adf6181209d305298dc727afb2435069883d4c7bc2098c9cbec228c577a2455152088a841ada0b6d13e08320c11060c13044988d5419c62721049d491f610020bff0798836341eaa0bc10410838fc17fa09d91a0e4aef61b560c6b1e3c82eac14d60adb07dd83bec140e0d6d064188ac411052ebd85ff8acf41ea60ad307698294c1aa60b5305f98372c1c560d3d1ace82a841aca30dd04b7836143fde08b10bfc4acf617fe283d07a7834f4108a0b8507658272c1b96096f0ff78294c1ca60d5304e982fcc1de60a2b11ee8d6741aca08e50bfc83ec414f1283d855083dc461ba096f06c2822c43fdd27dd875b83b3445292bdd85b08ac2267bb0a071ad648f76101231dd047883dc412a2093106044a776521231dd9ff68202243bb0f5107068212c1ca608d311fa820241ea208f1070683b24511a0f8a926ec20241d9209c91cae4c37616a23d5d046983b4c1ca60b530779838ac14f208e505114f576101208f111fa83b2472bb0ee50604892b46b39215d96f083db27cbb26ad17264b9761eda0f2307418260c61392a5d864183bec2ff60bab06b5836ac13d6385d9fca82a4250bb0efb06fd8817617560a6b06d5839ec17363f9512684ae7617fe1fff068382bd41b8d2d9d8bff899326b3b0f6d079183a0c13060a2298cec3db41e460a251e4e8356412b20c3905de82e64493a09b29e4ec21cc1ca608d311fa4927614a60f5311fa4a2761e8208f0984ecca341c45209d87a9820ac5d1208f09b8ec3d4c1ea208f09d8ec228c19c617fd18f648c7611da09dd07ee8220a6a3b086b06ad494764b820ce29c8ec2b4c1aa60eb31d7a484763ffe0c5707338f5344c3b0fbb063d82eac1cd60dab07758b07648aa0a909a0ec2244115d241d879189e241245281d84d78cb141b0a0f6e9ff6c3b2413920c089bf6c2db4115a0a889df6ccfb41e452bed856e85fb267db395506518dbb27bdb31d105f84b7b617560b5a9af6c2024486a202c9cf6c21ac19d60a9098f6ce88411da0b351e504bbb674da26f49b76c3db46a6a3955045983acc730a0e9305298354c1e860f4b051585fb4198609229fb6c228c1cda0ce31646836ea76db09d305e98294c12a608b306658df326adb0f5305698294c1aa60f4b07598df327cdb08ed045182cd44bc1266d9c7a8e9b61e4608b307598294c1aa60f4b0495828ac55ea086307618ad2240db0bff0fff8e40418a60a0707b382adc14d60c6b1e104f6b61f0a0c451c9c4d6b616f63e0892d6c228c166a0adb055d83bec112a0ead05098320a4d5b3f951b8089842555b0b85042282aba455b0bff0fff83c9c15ea0b4e9256c882413a538ad87698c23416a60e930761838ac1245372d84e989cb6441209229d96c3b4c611a0b5307158cf827a5b0fbb063d82eac1cd60e7b040382fec6d11212d84518338c7812362d99a48281a4c5b0807050382eac14d6099b0635835ec56a1342d844a890b617560ada9c16c27f41b5a0d129816c2ac47611202d91fa830227f9b0fbb1fa8821ea6f9b0f6d126a828e46b992bcd843d835b2679b0ce507b848f36112a0d5b043583b6a6b9b0a9907d485fb2739b0e53042582432639b20b50bf64873611461fe904cc8266c17360bab05358296c16b6080704ed8201419c608950592836e2619b08ed045182c4c1bba0e029ba6c9f041905274d8bf18218a769b08a3059a8284c15f9234d87218348a7a9b08a30416830b412d9254d84768228c709a0fbd19268340c5c9b2a4113084d9361d260d129326c2c2c1a960b2d065a4c93617fe17ff06bf823b411ea08bd19e04e1367d1a0bab073d8201c7202338d1bc6c2ffc2ffe097f1308835fa671b08ed16c6892327b1b095305954b63611da08a305ff821f419fe0af513e083c0a7d1b08eb05ff85ffc137a0d7f047a82a42651b0a2b06a98382c71192c8d84358301a691b330d060049236117a0f1c9c46c3a846071288d85298d922611b0f2307a983b4c14a60b5307a5824ac1c5636f49986c3e0419220fab043583daa6a1b0c010476836ac1cf60f81050c83c727c1b092505348225415b609db05d5829ac1b560b9b1fca83662681b0a69044a836647b8209da9806c356412b20c3905cc4bfd61c7209a9054c49fd614a60f529dfac5ffc18de08851f7a48fd6139229509efacdb54139209510478497d63fe217f104e882f4449ea0a889f7ac5ffc61ea0c6e9b7acabd410c526f5871c8ebd61d520a98957ac3db41326092306918370c702134f585358346a49eb0ab107c04e3d614720ae9064c4c3d62ffe3f35079b830a419ea2b7493bac264c1a860d2295bacbad462ea390104038281c17560a6b06358f08473013175965a8d9d44942))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x233b046883a846676257b87b682ffc60f608c315dd8294c13a60d7318ee835c411a60e5307798cb6c12f209b904ce8baec19ba0d3c983dc3b2c1b960a5306a98274c15a63bbb98ee835c257770f6d05ff83d4c15e60ecb0415835c412f20ee504ce8288c1eba0d3c975dc3db417fe0f53046982b4c1da60a5307298354c16a60bf307798372c1c5608c304bc826741a7a0f5d0ffc835941445333b87008200246770801076a834047476213b04a78261c45b62a3a909dce1ac108a2aad05378211c45b53a3b8520820025477080107b683c8c18820e41176d8294c13a60f4b049583aac63ba0d7114cd8234c1ca6087310c583164193a0d7d0572839942fda086307ae82d741f5a0d12976dc3d4c1f660d7106728316255b72a6b05484cb6e11860a78916dc200410120f2318ad835c41ea608d307698294c1ca60b5304e9835cc17e6092b0519838ac1882295b060483a944f12345a94adc24b41b11315b87728259463ba09d306e982f4c14a60e5304a9820ac2fe60f731a2dc2f0c144617f9046183ae260b7087107d88d66c7736239b04588966a77370c4f19e8822c47cd5239b8458834c453352d9b86988c7aa6b37090104004966e130e3b2b06234a66e1002080907b683c8c17fe31eb1ba6829f44fd60a5304e9839cc1ae6090b0495830241372094107f083904125a0d890519838cc12660e5304a98354c151609cb04f98312c1116087912f582434116a39e3065a83a3c191e098f054e826d41b6a0d850492834f44a960cdd04a182a3c10c60da506ec49fae10020af30720897ac131e246b06c28a7ac1d1d25eb9c358aab453d708c304bc4c7ae10222eeb053e8dd325dd7080104048a3ac14a609d3060483904125a095906c4829cc1aa609329475c20041f662e8a9075c3db41ae20f5304698294c1ca6356b077982674153a097896b5cf9243ff1356b87b68262c1c960f4b0bf683bd445a53e6b862782e141ddd366b8608827241aa2286a9535c23b4114608eb04f582eac1ad63eaa9235cf6ac1521386b84708cf4250d7092d04788362411a60e5305194deae1ae60f7305298254c1ea60bd313554f6ae11da08a30475827ac7e620bab06b58323c7d570e7b040385fec469126ab98ee823c275570809079182d141e8a08c5066282ddc1d460d1f04c28e12c11620b6f16258b4ac1b1e3b2b847082e1467a1332b861c8a4847f420e589695c228c17fe3e4b049e828f477020f4b052983d4c1f660f8b05e5820ac10820f51042a823c41dca0ce518a58230c1d5e31cb056782df4124a3ecb122a836ac18d60bab053582b6c1df60a07044a8eecc190531cb87548204418b13ecb847682cd452960acf04928952c152208eb067582bac13d60bab0435829ac1ad60f9b073d8216c10760d3b0bfd83e644e320883078e8295417ba0a3492a5cac041f4a089494a5c20441cb1314b8511832341c193e4b86c283abc118608d1053c824f4147a0af319848ee0258970ca118c582e145315384b9b45832844b16318b05508363c108a0b85075782dbc11a20bc31ec5c29e42ff2358b931082bca4b17318b11458a62e15420d8e98c5c2a846915218b8400821cc5d170e4104ac4da2e1eda240b07ae8ac2c7915328b844988702451708451ae04f22e49160a3d1a45ccf441b1d248b851e8363c108a0b85075782dbc11a217f905b889fd417e52b0b8470828f41b1d230b845182d34432608ad07968cecc6416245506d5831ac17560a6b07dd8281c59820d6c9905c228c45420f1106b6829b44a39240b87b68d7cc1ee20f53052983d2c7702099d054e885cc1d5e093d06c78f7ce11c2084519e84d7ce1eda0ee506728b3cc2fda0f4b052983d4c1ea20b709379c3bec2ff60bab06b5836ac13d62c1c9679c3db411da089d064e82674153a36730529839cc42e60eaf049e8363c11c20845142e8220c1dfa0a11076c830bc5482231890b9c234418f2305505b84d9ce1f660af304158296418f20acf07578228c1446093d05e18363c555a0b6f04708f83454ba262d1dd9c319419fa0ce299d9cf1e41512245513604b6ce10120f6d07918228c2ffe3cd307b883d4c11a60cd307698294c1ca6095305a98274c1a66090b04c58392c12560ef3078582d2c19560e8b0715830241dea22d30bf683a74193a099d054e8f74c5fa60a2d059682f8c1dc621930571825e4169a093d051182f0c109e2aad05778238450ba262d1fe68a64c55412fd387918e78c175a0e8d1ef182ed41f6a0f349ee9c20047da60e8d14e988a4c73c529d3879185ffc55a60b2c9f69c3c8c175a0fad1cf18218c55a70be307718c94a45a73a5307b64f34e1eda0ee507b28c77413a60dd305e983f4c10660a5307298254c1aa60b5307a982c2c19160d4b0415822ac12960d8b068583cac16e20ef5192985fb474a70f5d046e8363264a70f6d045185ffc1d3a0c9d054e8fa4c145a0b2d05718864c169a093d051182f0c109e0aef047082e1450ba262d1fe68220c53270ce30449825b24327261d05b64fa4e10020f231cf185f8c10c60dad074688a4e1a820cb5055a822d269270f4b06658294c12a60f5305e98c7741ee12f1387b68848c7ac60ced074e83274153a361307b882dc463ba17f504e98294c1f1624e29f09c2eac1b5624549b09c20241ea608d306698294c1ca6095304e9834cc1816090b0725824ac1d560f0b042583a2c63ba0c0918718fb8c43c624e29ef1c252414ca0d6505d289d3273c70bff0bff87ffc71c521e39ae183c8a7dc70801079182e3449c60e2d043182e9412920bc1046a821d46c9924e387a88243271c70b75069a83cd261c70f2305ff85ffc3ffe0bad07d682dd41a6a0863071683cd27ac7080907b683c8c17fe17ff0fff8968c17ea080d0ffa82dc41ea608d306698294c1ca6095304e98242c1c960f4b049583c2c1d160c090bf683d7411ba0b8d05d683eb416ea0d3504318278c1e6925a387b68f28c1ee20ee518ee8274c17a60a5304a9820ac199617ed07ae8288a7947080907b683c8c1ea608d305298394c13a6) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x95304e5830ac18e60a2306918c0341386097d069e4a3be1186276f05298daba7edf1fff04338ecac19dd276f84e98c77410d22cfa99b7c7ffc1df2356f16b7c22c4124d356f95ee899bc70d5396f85d5829ac12760efb06bd8b9be190623550441499be1012230b161782b9c116e0f07069b83adc186e0fd7049b820dc1186084d05e18ab6c17ae0fc51357832c415a236af05298274c12560c09116382154144638491b7e830aa6d5f0af3129749abe102208091b97825941aca0ea50511820ac18560a5307298274c14660c0906688a56a6e5f0ad11c978294c125622c70511830ac1ca60ef31297c21a412f1392f87b682ffc15e60ecb0415825e41c460a23063488b1c1a7a0d2b066e8b5aa585f27c104518320c11060a7d077e8e604175633cf07c682db41ada0c1319454cf3e1cf608071daa8dcdc769e270f10e78fb3c429e0b9690e7ce13c1a7d3ecf93678d63c659e0b6e9367c347c117e0b3f12074cb3e10120f231ac783d14118a0c1f054f8217c45163aab045882f0c1c4636210bfc4ed3e100208090770827841bc20b8704238311c1f0e0fc505528ccaa429f08010404826441b220b910ff38305c1c2e0d17055282f0c1f8a08c31ec54e13e10120f2306e682f341f9a3b871f3582344118608b105e182834131a3de107c54d63e1eda0bff1947822c4791e3607120782bb413da0a6f069e8234460f5328f86f787fbc481d3c8f845882f0c611e0a6f04b78eddc462d308f84688230c781e0e2315e3835c24e1f080107b6834a4165209f7043b82edc14ee09770458823441f8a0aa505fc8d62c65b5360f84008e2b4781e08f106b88390459f53c0f87728c774495a0d229207ceddc6bee095f04e782ebc15de346707e2822c447ee38ad05a882dc247ef2db304e48254441d535f7937b82abc199e08d1046183f146f56301704dc829e24def08b105e18c56c1ee20f5307698294c16a60d7305f9824ac1c5622c705118d16c11860aa504174edde55f6257695bbc23441ae2257b07a98299414a6371892bbc200410120a41062083904128223b71c3b8922450922d1718ee835c41a6208b106048e124155d387784e782ebc15de092f061c83f141ab208b11d9683ecc53ba0d7091dbcbadc139e0baf0577824bc18720fc51523822c463ba20ea975bcaadc155e0ccf07e28f31a556f08b118ad88b6c1ae208e5053283d4c1da60a5305a9835cc17e60e2b1a2d4dcde11da2d4904514ecde1f76087b063d82eac14d60e6b073d82e6c1a760eeb05fd8320c1106235507c683b34169a3ed705c28211415221fff05138349c134e0a6706b38239c120e0927063383a9c154e08b105e18230c11a2285718ad895ec1ae208e507698cf1c14453ed78476826641b3226d7918e839741e392ad78fff8341449ae3fcd13e383c141d4d24d78fff8835c70d6098504934835e1d9a2e15172b4bd5e7a5a21171f8b8b65c46ad2b5787668b85442ad235793cb827ec1bf6086b0535820ec17360d3b132b4855e1c8a0ecd172bca74471d217f0932bc300411da0b35042083e0419aa0a35052a825741a420e98942bc7ffc108a0aa712448b45c11a23bba93cbc8f1c17560841060083e0419aa2a9696cbc2d344e2e0b6d06b682eac115a0c6d077d88f225d2f1fff05c28bc4c11620ea6954bc23b4166a0fdb049d83bec146a0e35064182974169a0a54904bc297415f93f1786008358410c20f80938bc2d34762f0b6d06b6822b45c91231792448d7b45a2f0f5307698294c16a6092b07158bc22422f0dab0635825ac17560a6b06b583bec67b932178451821b47bcd3c1785a682db2582f08eb04f582eac1ad617fb11e34c05e15e60ef305298394c13a608d313554ef9e1eda0a3d049e85fb247cf08e105484f79e19c6080705d583dec1df6097518f64c79e11460b3511e38320c17560c13055d83ab255cf0a251b354cb9e11460b3506f28384c4b5a0ead05d583aec478e086b04fd4fd9e1a223b0897b3c23b41cba0f6893b3c2eac1df53b6785ff85ffc3ffe0d7f055c8259a5acf0bff0fff83e7c15720da694b3c2ffc3ffe0d0f055c82c9a5ccf0bff0fff8341c15720dc69533caab478cd326785988e2b41ee13c6784c7836141d1d346787a58332c14a6095307a982f4c6bd93fa79e138ae9a5f4f0a5306a98274c15a635ec95d3c3db4172a315106aa8ea9c14a609d307a5824ac2fda22c71af683b4c16a60e2b13934ea9e10120f6d07a9820ac47ea2435060482f4c1066095305a98332c1e5617ed116389c9e469a3fe09d93c20247c4e23f5121a8302413a60dd31db68294c1ca608b307998889a7c4f0f5305698d5b414a60d53059983acc444f17e9044c4f09e1012215d07a58332c69260a5304a9834c41ea60bd310164df1e17c20c0093e3c3eec40ba087a95e3c3b4c678f0b53071548f1e1cf608071f044b71e11da08a306418220c19fa08fd060187ff419c6362d078e49b1e11da08a307de8a9741a9d22c793c483c8a798f0801040483db41e46320706f082ef4790e378707d8831041c82394705cc826cc17660a5306a9830cc1fa6277a9ca3c30e4548e27c10641829f41ab20a7306a9824cc4ef52a4784e98374c17a6083305298394c12a60b5307d9825cc19960f2b1543835626f0f080105208ae1a770f2ffb06274ae1e10023c8706b883d4c11a60a530729826cc1ce60f4b0495821cc17320c391543831044a0d2a878791835f4656a39069e43c259419ca31dd04e98374c17a60fd305298394c12a60d5307d9825cc19960bb305cc8e41c100208111283c39041ab1390787b6832742fda0b5d066e8284413b1360787b683c8c17da0da31d214c81e10120f231f7d837341f9a0b5f04df8313c1d42305b1bfd8bfee7be60fae9bfdc3db411a208c315dd8283414a60a4b072583d2c16a622d306f985fb4133a09789f7dc8dec10e20fb116cd83a847ef52afb86808200265f7080107208230c59f709790579827cc14a6095304e9838cc4ef53f7b840083c04198e305a93bdc34c410120c0904088a56a46f7) (ReplayFast.packedGroup 6 0xd57056b838241a120e27071482384fe220985064283b9c1d9a2e24bf88cecdcee220e4d338898842ee230ee707668ae52ce230f23072282e14108a0ee7058b8245cd74208b105e183e5c169a0b6d06b683cb4135a6e1138888244c10c60d4305a895502e22308a31fb68338c642e080713b38b71adc230d2b05958394c12a6094b06c583bd413195a1185d5829ac13360efb06bd9c882c42308a3380883e5c169a0b6d06b683cb4882208931d5a5104611463f6d10968338c4e420efab808c37d4e4c20a4305a18250c11862bef048b9ed8414a60f53061983b2c10567ee129f083d441ae153e187b683c8c17fe0ee518ee8248c1ba60833069e823741ca60b5304a5826ac1e560b8d0431836b4bcc20d96bf70c3db41e460bff0698822c4b5020b1734708fd041ba6083312448394c16a60823069e82d7413560f2b0431979841b2e0dad0689832941b4a7160b470c20041392092d0478831041b120bc5051283de4102e0d5b0534821ac1b360d98bdb0c3db41e460e4b07a5824ac1d5617ed11638218cbcc20d9706d682d5413fa0b8d0689822c4194a0da5058b9c586142e1fe904cc820145bda099aaf30c2244142e0da506fe8344c135a096d18f38cb9c13f6351d07bc5c98610120f233dd0834c4b5027fa10604824b480c20a5304959b604458e084b3cc08394c1c4a0c2b18918218a80c30f8b14915fe8613a60833052982d4c1f16082b079591604b4817ba187a895302b7432c1705485ae86170a0845058b8245cc74308b1046182344a9815da1bf5082f2410520e1505448386c1a360bab05358266c1df60c6b06bd8320c7e2e3ed6bf50c7ffc5eae7e210650833847e2e08e106d583eac18d6096b05138349c134e0ba705338359c11ce0907049382eac10d60a6b06b582b6c1f760f7b077d836ec15f60d1b050382dec190608831daa9ca046e6e0c67045382614129a2ae7399052c8618260eacb990c23b411462317174b9e4843fda0e0304498324c12da08950424896b2f24308a3059a82bf4769a0c13044a825b419922308bf10c7ffc55ae3b3715ab91704a58209a705338239c124e0c67062694882e4433ed70641548861e460bff0fff90b04a5820a27069382e9c1ace090704338319cd48265c105a18250c57de0f51183d92f041ae231dd06e9820cc49120e5305a9834f412960f2b26e052f061e460bff07a98b45c14a60d3d0725824ac9b830b550431836b4171965c187a89db028b830b4d138b82db41ada0bab0456824ec1df60c83044188f2446aa362d2d805db063ffe54c12aa08319c17860ea705c2898b44d127280a960ce1ac170a74c0a160c7ffc124e289f1c3583be4e98308451337553061eda0f23183d9550413860ac323a08294c13a60f4b04958c7742fda086306b883e541c5a39cd046951d061eda0f2305ff83d4c1f160d7118ee8f03c10660d3d05a983a741e562291048655506d2820d7107728c774495a0a22b4a0c3d4c1da60a5305a9824ac1c565a40bf20c2024f3020c0936c0820cc14a60b53041583cacb48322c705115a9063ffe0e31155f9710466de08451c358b5bab8830801040487ffc54ce3f6f144f8e1ac1d4e0aa7131689a241a627281063396a047ffe66813cc091604db020a5307a9830cc10560a23077288b1c11e20f2b062082d4c52b6083306045b606101209d3060482154125a090ca2c0c3234dd017981840483e2c18960a5304a98274c1c660c0918ee83f8452b56e818706828341f2a0e2d15f759a061686094315f79d202b5030bb107d8835445c05728185a696c046fd9628187b683c8c1e96092b0bf68390c10c57481840483db41e461fff29808294c13a60f4b049583aac181222c7074482a24b6020c6705a18250c2fda086304fe96002b60308a305a682db4668a0d6ca980c200410121fff07a9830cc1d96082b28808302463ba08f106208a56c1b120c6705168f05aa2030f6d079182ffc3ffe0dd305e9820cc1ca6095305a98252c13560d8b079588b1c483a0a9d069e82d5416ba580104318250c1dea0c67054682d34135a0d6cac00c7ffc12260dad0689832941b4a21cd06534fffe10120f6d079182ffc178a0f650472829947efe0de31a7f8302413a60dd304198294c1ca60b530765820ac13560f2b1ff08218c1f860a9d15af4d3fe3ffe0e89051282a24114e08651a064fdfe100208090fff8b1fc1446082b0615838ac14a60e5305a98274c10960ed30604823c41d12098904a082a24121a0865063382254485a2716963fc20241e4609c3056189efc14a609d30495830241c4a086293dfc200417fe1fff07a983e2c1d96082b04788348c12820d3d04208c52c113a388106338266477e22716955fc3ee466de3f6f144f820241e460d3105a889f7c13860ac31e9f8d4fc104a0c2506048218c10660b5307954f4fe1e860d4315f74d4fe10120f6d07918a0fc14a609d306b983d2c12560c0904dc85fb4458e0863053c839f41a5a09f31dca85f8a507f08010579829e412f209b907208deaa4fbf21df18ef8230c7abe0af30415829e4144609b911638f6341ee531df9c4f8cd7a43bf0809079182ffc11ca0a65041283094181209d306e9820cc14a60e5305a983b2c105609ab07958288c483a086307a18ad7e705a0d3c99afcb17c42be3d5f8529835cc125609b91163829e457e20a2290afc3db415e6082b04bc829e414460e2304ce826e41326361e962fc200417fe17ff07a18350c6c3e391f04dc8294c1ea60af305858352c1d960bcb043c82df4168208c107208d7b447ea2d9d104e8374c17a60b2d069e8394c12a608b505aa8252c1b160eb513504e27e1f8a3f1e944fc7ffc124e3b2b041b4fc7e102228ef11f783d0c1a862bef1b0f826e4723e0a530579821a410f1391f87b683c8c13160e4b07a5824ac7fdd361f87b683c8c16e60f730479833cc1ca6095306a982d4c12960b2b056582e2c7fdf08630bf683bd41b5a0b5505464afbe1eda3e51079148fbe17fe36af0529826cc1ae6092b04dc88b1c10d20a790779827cc1ca6)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xead15609f5a617560abaaeb4c3db49cd235ed07a982b4c1da60a5306a982d4c12560eb3071588b1c1932241d19f08348c15ba6280a734c3db413a60833052982d4c1166082b079583264483a3fe1116382b7470220d22ae34c202415520fc51a9a898e411660cb31db68294c1ca60c0904d9821cc1822300ca034c2024723a0ea911fa89324153177a98600992c4cf530881224451ea617fe17ff0fff839fc12fe0d7f05bf83d1c118e0a57072b87fdc113e0cdf055f8259cac520ac90bf2830541c2a0c2906e483f241e6e0a89070d8246c1a360b1b3ba482eac10d60a6b06b58373c1336095b049d83dec1df60f5b057d831ac1cb60d7b070382614190608831f048ed547cda0d2f1866830e4ec520e4f122a88d541f1a45291df383d2c14a60f53045982a841ee208f11efa838c414a20c6f057c83de419520bb9058c833a41c0945298550823b42ffe3bf517768e4741ee208f104f7838c414a20e05136b82be2ec533f951f6b558a62ffe44c90504988a494520985079b528a62ffe2bdd07428393ac4530c01045185ffc166a71c9079b8af74c7925571044083b44596a0a910475833ac15d609eb05d5821ac14d60d6b061d8201c1d760d3b0bfd8320c5f420ccd14f88f24418260aacb1e4c268478422cb506d583eac18d6211705d5821ac14d60efb07b58281ca9120882b8e4d3324bd920a4d1fd3507261cf6080729a457b26dfa26cc9073082e8448aa0dab0635825ac422e0bab0535835ac1df60a0705bd8220c76aa348cb664c2104aae14cc98bff83a84dfa20aa10727513262ffe7f4907278af741e6e098537e8983261a9a40c987508fe9afe930c01068c9f52418427e70bba4c386c1a360b1b05d5829ac1ad60efb06bd8381ca6930c831b9b8220a86933dad16f85f5261d0a17ff22a483cdc7b5a0f6116f8965228a93414904209f7c2b293525105448386c17560efb2dd092a2282930ca135449e92414920a89070d82eac1df64a8904415e9262ffe7989122a836ac1f560c6b04b582eac10d60a6b06b583bec1eb60d1b050382dec190608831daa82a2414fa3737077e834bc1b9e0a39050883d241a920e4d040485ffc10220ea918ce8302413a60dd305298394c11660fb304b982c6451aa2949067491a2418dd7989922a836ac1f560c6b04b582eac10d60a6b06b583bec15f60a0705bd8220c76aa30cca344d922413dd7a89867c94fc415f16a89908b8915295130a89048d8346c1636086b0535835ac1ed60d7b07039522676aa0c90b244c36141c0944898476954244de6088305ee9f1441212770905a683154126a093b073a95142ee130e75056a830ec1c760bab053582aec1f760bbb045182cd41612096305b183ab412da0a750736554266e9a0c0104768228c166a0a910475833ac15d60eeb04f582eac10d60a6b0735835ac14b60b5b04dd839ec100e085b06ad823ec11b60d3b06ed831ec2ff60e35051a8220c1d9a0acd052e827041d820f1d0ffe88c741bba6ff105628371412c62794b7f8c228c55b63b1d1f368ed34f2420c1305f2825b479220b492c1854fc61b0a0bb8b1f8c23249642096cbef8c3004114617ff2ab883b14138a0f77070f8327c133e0a5f05b182e3c6e9a4af105a6916441f026af1071a834ec14d60dfb0441828441dfa5cf0b578c2c8418014af1beb88220c1dfa0c0105088c424b9e30c0107b682c841a220911049083484552e0a2f05d5828e416b60cfb07018c3341aba090507b782c1415d20aa504ec839cc12e60a530729822cc119617ed07d48ef9c1e317d71860083beccae20bab06d58aea2aae364b12f38595c611da0b3504fd837ec10d60a6b041d834ec146a0a5d052a5f9c61c223720af38c9f04190608832a58838446e420d1119208296c16b60c3b079d839ec19f6080704fa8dcdc76aa30cd05488300411da08a3067582bac1dd6086b0535839ac17d6089b054d8356c107608bb075d823ec183608db069d832ec3ff60ddb17b38f9b446aa62b1051a82f741e4208a1078e8380c1efa0c9320d8822546422084905c48223413e209cca0d8c2cd43fca7ab1335882ab46ec20c31062459ac6199a08cd38185eac61b0a0a45062282ee4139a0831067c58ac611da0b35052e82954769a0d0d05868f242a96331090600592c6180208ed379883e041b560fab108b82eac10d60efb154b828ec68916f318548823ac19d60aeb0775827ac54d62c1705d5821ac14d60e6b06b58296c16b609bb073d833ec100e0a9b06ad823ec11b60d3b06ed831ec2ff60c8304418bd9c7cda3b5511aa8c3341d9a0acd07088300411da08a3059a8dc844612096d04248304c1f120ce3057e8324c14ba0895051a83c8411425831b8188361417720cf8b818c25141b720904b018c5ffc12fe3a21071489f02dfa308ed0bff87ffc1a3209bd29e88247416ae097f05b3838a44d8d53d186008228c2ffe1fff2aa8925441a8a0ac507628291c1e2e0c97067b83c7c193e099f052f8242412c60da707148238467120a3718c483414170a084507b7826bcd9a208810726822c417860a912ea88f562d9a30c01306882eac12760efb154b8220c1cea0b21167083e041faa4590b068c39ec15220aeb04f58fcc414d60d6b05c2821141a7617fb07b7826bc190608830726822c4178623552ea8c2d34163e08d1046195502aaa317ff0fff85fdc1d7e0e6707148847292a317ff0fff986441cae080f04b382384b4a20e1506e483f2415120e1b2d088346ab4a333d104228210488a1725194d0828d2a4a30883077d82eac6d697c51847682f74152208eb160b9514617560c3b056a5114653425f90bc28c3f146c1e257b049889dbcfc820a5304fc82bcc65b55f9193e08320c110632410600823b41b560e7b040383e046e6e0a91067582bac10d60a6b054d82e6c7eaa350d045088bc2cb230f211394516461b56096b05d5835ac12760efb05bd8b9bac3230c01047687ffcf5220f29045482c9c1c5208e1100883a62f5230c010fff976841d220f91042883144160e0de7044b83a5c10ae) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x56c5847a9f314162a7ac59c808201c140e0bab0535823ac18d62c1ca162c2534b9717cc5aa6283934d1896cc59cc082eac45422716aa62c2ffc181e090f058782ae4960968c5855082ffcca8a083d37a282ae413fe0f5733a25bd1617fe6d451b039ad14ce8b0b9f05ef83efc11fe7b68b5a2d0d1418be083f063f82bfcf6d14345a67c980c4b88a2454b6a2c2ffc12ae0f57066b933e2ca8b7105055c9251412ae0cd7258252516c28a0edf041f92c12c28b6e45054183bfc96095e45922a8a902dc8b59852e2289154f48a5a4506df92912f48b0e9f252256916e48a0dbd2522ca904b709724586009ac64d70a08413c2283e02b88b0dab04b582eac1ad60efb05bd8e884b7097845840082e84ad0a08ed04518a904b70a087d063e8e88417de0b2f077d83e941c320bab062d83f62b70b2d81267c5ae16100208091d369f014715a0f71047888fd412620df907a083024153209d3057289cb2b30b08ed04518210c18860c5f063f82bfc183a6285358c82004a50a5685851c8d5b411e20f41054c822cc14a609d31af654a1612220caeb142c3004d632084107c083eac10d60e9b07ad9bc14195e7f0506b795fa4103e4d0507d2836141c620c04bf82c2d44ac3208f0b782c33646ada266d048c83dc4103e0e31050282f9412094b05a67c9cc165b020e7b05bd82eac1ad608eb04b58b0729a0b6b1907b895864f20a0e391c8e5e416195e0fcf040f95fe41add710585ff827fc1eae0b9f05ef83efc11fe6b193a0282ffcf80a17ef254c82ffcc5f20c99044c838e414720da937fc5f01610023a6d1c568a27411317405bafc9efe41ee208f1045882ffc2fde0bff1a33975a410720e39051c82d44dff30bcf0797839bcaff3092507d28361495f17bf987b683d4c1da638ad1ab68294c16a60b330495838ac2fd20add120e5d7e610020f6d05ff83ba417d20fc1193383cbc69260f710bf7824e41f4a17ed0569958641aa60e6f0759836145fea0bcf049292be6112a254b1f0982b6ac5f30bff041c82ce415320ea905e7533e63ffe58f9287c82a1c1bce47790693563e63ffe0947074b91de4174d50f98fff9bde415c20907058391de2def31fff3dbc8209c15ae08e723bcc38a483d17b798fff93664144e0e2704d38299c1ace0d07074287ffc90f208a73ba49a7a4b2f20bc9041482a22b2f31fff38bc83e348d7171798fff9d1e4124e0e4d047687ffcb9720c673d1c9ca04ef320c8304418281c194208fd05358d19c1af63be72eb483c741472080306535d1e61b6268792bdc87ffc18ce7559299c5a1e63ffe77b8a43cc7ffc10b20e392d5c82b24fb720f8d33dc8249cef7343b92bdcdd564ef3167b998ee839c418e20a7104e997da414a63be704598ebd28773084d06335f6e6cd721fff30dc8319cf37209273aac95e64a67179b998ee82f4c12a60ccb05508ef9cd63161b98fff97e64ef32755904938c774d6325ae905e959ae63ffe46b9b15c82d3418cd5ab98fff9b8e418ce6cb907c698ae63ffe0ecd0493972e615427ee8b65cd10e4ee72084d0fff9fba4124e7559245c95e6441ad48b98fff83e14188a0ea705538bbb415520fc5291c8ef9aee730ca1042695e6415425338bd9cc228c14120cad042488f047ed953398fff8249c3ffe20d71ed683e14188a0a09074483a9c154e0bc314428230c77ce0f4b06658294c12a6082b059596902dc735f5907c6910e4ef321fff072693562f4730efb05fd82eac1cd60c7b138b548e61e960ccb05298254c11660fb306d982c6415d20b9918e5510e618021fff0bf2830541c2a0bc9041482a241c36091b068d82c6c1756086b0535835ac1936095b049d83dec1df60f5b057d831ac1cb60d7b07038320c11063e091daa829f47cda235506538c33419427f59336c82a9cf5120b79066082ee41f020a21071099222cdb30aa907e29d36477ce0a992e34822cc156609a505298254c1256080b116382792e9b30f4b06658294c12a608b307d987fcc16560b19052c88b1c15b209e4bfacdfe6418015f59a2ac8ef9c1e960b4d052983d4cb6b20ca127cc56d663ffe7d59070a828a48cb209271a6a82a9afab31fff3bcc8d19c9ab309273aacc80e454f20a091e3c515663ffe5f991c8e8bbb41d4e3bed055383614169a465915de9de6454f2092707b8834c480d14659860087ffc182a0a2905e4820a4124e0a8904788386c1a360a5105d5829ac1936095b049d83dec1df60d7b06418220c7cda2355057c9fe6615822f66afccc3284169a4f99b1cc9de668b82579987dd821ec18f60bab0535839ac1cf60d3b05fd8b9bac7330bc9041482a241c36396f068d5366618020e291be3907a41d220f9106288225c10ae0d5726f482a1415426919048b95a649d333be707268d19aad330e4d358c8200414027099294c92a6611662fa7075954a66153208990572992641ee208b11af68ec9c1386372cb24cc3db41da638ad05a98f89c1c562834b84cc200419520ea907a08205c11e209251c568d5b4162e0a1706c283e94479a0d78b58cc3db41dca0ce518ee8f03c13a60bd305298254c1166082b066582a641932092306ce8afb2d23357e93a0c82d441c9a30171bd5826e4ac3208f107b2836a410f1561987b683c8c1ea60ed3052982d4c1e96092b071588b1c4eea241d06918218c19862f10ba0ccef9c1e960ccb05658294c12a60d5307a982bcc17a608f318ee826e416a208f10611836a41cf157e98726822c468ce3be72eb48e2b467994be9845182cd4190608830609997a41d5a7d690403537a61dce0ecd2cf48b892cbd308a305b68bf041ad959e984428ae52d3d30fbb063d82eac1cd60bfb20e4507a64de646e8bf74cd19c77ce2316b774c228c16da0d6d0636821b4470146e986419cba411055ae984a98332c77cd4ae9850490d22e5d377a9122a8398417420dab0635825ac422e230b05d5829ac1ad60abb07dd8281c16f63b551a468228c166a0a0931f857da61e960ccb05298254c1ea60bd318ee825c2f6d334671df356da611460b3505b6835b41826) (ReplayFast.packedGroup 6 0x5e0d860082ffc2ffe1fff1be39c8341b020e57046b8389c941b0c533d7a5c8361daa0bff0bff87ffc801a0d7f040782b7c12ce5af5067a82384122a0f151c808fcc4140e0a6b06358e172801b0bff0fff9afd41e2a390106298201c1ece0bab0470823d473016bf585ff87ffcc7ea0fdf28fa58fd6fbea0f75389a5f7d6180208ed0fff82a541d2a0fa7057a838a4137a08e139285a7d6137a6e64a4fac2a24e3eb34f506bd547d61ece0e29047a975d2fdeb08d1046183f14f0a2360f04e48d9ac65f6257abd7ac23d4e2695af585ff85ffc3ffe0d7f04b3833d4dfa142f58fff922541e4d5cf58bff993d2d9eb0bff0bff837fc18a60f7eb27ad22541c9d44f5b47a922541e9e60c8b47ac32e41a9a53750fff9cdd481920a83041382b5c1e1e0a7f077f8239cc6ea0e3f06ba8b974107a3606b9bac297c81915375861f90322c6eb3e5d160b8845c70b95d7585ff87ffc13fe09c706e383d5c11ae090f068782e7c1f3e0bdf07df821fc11fe0f672c1a8346457ba0ab73cda83e34a4ea0d05206482ffc169a6ab5079f549d6130a08e1206482ffc169a0f3f2bda820f417fe398105d582a4415d630d1053585fbc17360bc304588c56c1b32099906748addcab6957b5a3da83af44a9947b5854882ffc11d60aeb186882eac14d617ef05cd82f0c11620d9904cc8c23cab6b0e6f06b4825a46a1979b585ff83b5411c226c11cc09b31417560f3f040388a8416da0d6d377483134130a6ab514608ac04f6716ab585ff82114170a0e6f31d085fba856b0c01239a8223c19020db7244a8275c188a0f6106a482a4411d60ceb057583bac1756086b0535839ac17d60c1b063d837c44e2e0a30a39adb4d4119e730520f45acd611da1fff2a9a83474163a0ce73a9a974d6119e6d35a44a9cf54aea97535847089d22aa6b0bff0fff9f8d4164e0fa707b3944d4e26b0ed537e8544d63ffe0f27244a9c0d2fc6b08c906b683eec18f60bab0735836ac1cf60eeb11f3950d4846a5035244a836dce9c94235b61a8cce4b86b575506eb5b0d61b6e48953c1a8275aa86b0f8f244a838dcf06b0f613fea560d617fe0b4f281a9c0d6dbaa5754a81ac2ffc912a0b4ea01ac2d84ffab0d49176857f561ec23610b7eac3e146e214fd5975092f54183668d505358276c10f67b3905b652f56454229d0b9eac228cdbaa0f6304718309c1dae4354b6eacdf1c17fe1fff28ea8e40418a60807046b83d9c1756206d1cc05475617fe1fff266a913541a8a0c9707cf824241b4e6ad517328ae54110a09aeb56acf6b4658a0adb06ed82eac1cd60dab07758f08464114cd58fff8315c1cce33391ea6513563ffe5f55071390d52d1ab1feb060d82eac14d60e1b0403821ecddd15f55a1aa82ffc112e4de9046b55d56166e0a37071b8221c1dce4354b5aac3db4852a0f22b9aac7ffc14520e29049350d5617fe1fff22aa82adc136e0927062983dd49609455585ff87ffce0aa0a2704d38299c1ace0f6706738241c18a60f750766933e4eab25b85041e839ec1af60bab053583a143fd60fbb068d82db41ada09ad342a83e14188a3dad075382a9c1d1239f8b42aca74449d217f0b82ac2ffc11ea6b9506ff83d841d9a2bd123ca8cce44d8224a5166251e561f0a3dad25748f6e2d72b0c53076690e541f0a3d451ed650e5666720f61176889b041a927595925282a22ab2b0bff0bff87ffc1afe0f7f04638395c193e0adf075f8259c1e6e0c29394a8e404100e0a0705d5829ac18d63c21067a8e602952b0ed11da25ca5619ea47a907b08ca82852b0a0b07058294c1aa60f4b0495828ac458e241d06918dc24168631cca44ac2ffc2ffe1fff0542928541e2a0d15230a9545412fe0d7f07bf8395c101e0c9f056f83afc12ce0dc907e482a241a360a6b06bd833d45b0247a8aa8ac2ffc3ffe0e2905e4820a41c4e0b2706d383e9c1cce0b6707b38339c15120d1b0535835ec1eea5b84a30ac5ffc3ffe0d0707148231a942b37c7040082ffc2ffe1fff27f282c041e02090705838321c148e0e4705a383d1c158e09c707e382ae418a60af5287c8b604b88a5e44a7f2c2ffc2ffe1fff3572839fc12fe0d7f05bf83dfc14ae0e570ffb8203c113e0c9f066f82b7c157e0ebf04b38ed9c19ea0aa1072685ffc68ce57e91df3827bc77ea5d6906c2838e414720dcf0697824941f4a7ac5257c5ab9617fe1fff327285fdc11be087f07338314c15ea0ab9108e5d39648aa2d812bcc59396180208ed05ff87ffcc8ca0c95054a83a54152e0997057b8287c123e0f5f04ef8377c1fbe0c3f051f83e9c18a60af5055c82a84daca0f8d05a69fba41abd6d65b732820f4858a0d5f072695fa49d8a34670477836bcbad20d85071c828e41d9e552507175b99611460835049d834ec17560a6b070d8201c10f60dfb05b6835b4e5024be937748220c19060c130449828247ed96465845182ffc3ffe42a506a283c5c192e0f77067b8387c1e3e099f06cf83e7c14be0e5f058482d8c1b4e2d67062982bd4fb4a0f8d05a6972e4163d7da5a8d282a84ed4a52a5122a836ac1f560bab043583eec1b760d6d04ba839b2a34b0aa13b528220c1df60bab06d5839ec954976a5841e8b6041cf60bab2bf493b1415b6281ca552c91545b0252a5860099ea4fbe142a585ff87ffca24a092904f382f9c11ee0ef705fb8283c1c1e0d0f07878223c164e2967062982bd415426724b792c2cd415760fbb075682db2ce4b57e90726972e41aee346706fb8ef9c9d8a5d69073b838e414720d8507db831dcaa4b092507d28225415b60bdb05d5835ac14f62716a892c2ffc3ffe402507488379c112e0e97042b8355c16ae08d7056b83b5c1c4e0c53057a82ae499f2083d072682a84afd24ec51a3382c5c122e5d692dc2836141c720a39073d8205cbd8a0a16a012c2ffc3ffe56c505138349c134e0ba705338359c16ce0f6704738339c18a60aa1274c87ffc9d8a0aa707ba87ffcafd20e4d07538d19c1b0a5d69041c838e414725b8504538329c1cf65ec5849283e9468594ec587269e6e4fe09))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd39079c950f49c7a533d0600823b411460b35153c836ac1f560c6b04b582eac10d60a6b06b587fac1fb6093b07dd83becde4a0afb068d8281c16f60bf12db48318cddd20cc116c082c0c1c061fed05ee829541069533d84768228c2fe21feb060d8286cd1aa4fed05d5829ac1cd60c63073d833ec10f60dfb059d96da45b023b49058182f741c054e3db86e9997418027a3d181682a22f47b0c01070d8346c17560a6b0ff5824ec1af61ff116c08ed24126a0f211964550f6141261dd386e9727417560dab061d839ec18022d812bee87fc453a20ed1043d996441f0157dd8600823b411460b35040d8306c143668d50435829ac1cd608fb043d837ec16760b6d06b68ed2448420cad079082b5411261fed057e82c0ac3bb68dd05d5836ac1cf608ed045182cd454f217f1040d8306c143668d50435829ac1cd608fb043d837ec16760b6d06b69dbb4195a089316c0824d4412e0b02b46ec7fac1f763decb86ec300419e20a2107ba823b411460b352db6820541e72565d06d583eac18d6096b332e82eac10d60a6b06b582824f7da093b07dd83dec1df60a3b068d8281c16f624210656835b4ddd2089316c082c0c15fa1fed052e82b541069565d9d8483002ccbb0dab1974831aaf4bb0bff20f6821fc913a4c9d378e824e411ea0f6122ce9f674e0ba0dab063582eac14d61feb07dd8346cd0aa0d6cb82ec3004873a0a89070d8246c1756086b0ff5824ec1f760f6b0ff8835b4768a0c01044083b0419220a75061a50e76605a0c00becec5fc43fd60c1b05d5829ac1c36087b1b1c5167618020a092e4e82eac1b560b6b254e85fc410360a1b346a821ac1cd6083b059d8324416420881047682cd44e714a9d860090a74d1aa0921064850a7618024a950ff8572763fd60fbb14e85327617fe0ab7281a822e4e419449d85ff87ffc11ae41ed07135227617fe791d20f693c74156e5035045c91432de3b08f52e7653c76d63a1feb060d82eac14d6087b047a8ec5ad63b0c013e8e8f0843fe217f105e88ed12fa3b0dab063582eac14d60fbb068d8281c11ea7280bc8ec228c17fe1fff07b39e874e43a0f752df68318ccbda08ad27f69d07454f22d8138fa93bb2f43b1fff049390bd41972450cb90ec228c1eea5bed0631997b4115a4fed380e9d0761b560c6b05d5829ac1f760d1b06b6829b41511701d953c87fc49dda0f0d070d824d41756093aa7f6c7fac18360bab05358ab0457997bed878d83122b7db08a332f683cb419c6080705038381c17560a6b06b587fac18d60b1b30f6597b616da0fbb043d82eac14d60dab070d8306cc3db2a792776507b615720af52e7657bb65cce2b9d2e7653bb64bea0c00bb76c28241cda3f6d04dd832b417560fbb05b652bb617fe17ff0fff833fc12fe0af505b3573b611da0bff0bff87ffcb6da0a1d070e824741d8e0b57067f825fc16ce0c5307148e8841df60bab06d59c4d41a9e4895065b8f0844f815b6d8bff87ffc9cda0f15230a925b41efe0e5704078327c15be0ebf04b39e6b48f52378d06e483f2493e9496d85ff87ffc1c52735507d383d9c19ce7135217a539b6929a64ad3cd6932b4c55a4ead06299a1b484da0cf7048f9b4d4171d426d8fff9d1b488da0997283683e9ae8db1fff05f3941b4164d446db69a944d42fce506cb436c5fdc11be6d350527541b6180263ad33d682e041d9a0f612bd69cc34d66957adb7ea9dab2cf5b0c01047692eb4152a0e952fea52eb6da6a6d0d076693432c75b7ead2e1a922541f1e41e916c082dec1ad6096b122a966b2f35b5cf52156566b6995a62ad2756970d418a6489507c79bab2fd5b0db7244a8275add5b32a1295253ab6955a0c00bb56c30041b6242ad265698ab418a66cad2556c3a0413026d3506c358ab617fe5caca156c5ffc101e5594ae56c343cf5196cad876696c32995b08ed068e82c74ba6964ad868c922b41a8e0997051f9c832915b37c705ff87ffcd69a474d37969fe341ecd6f2d84768228c17fe674d058e82a0c1f060843062183d8c11c60fc7066b83b5c161e0c5f041f831fc15fe081d060e8298c1ac60dff36e69e8b411c209bd076682d34136e0cbf04c297f34108a0b8506b798e84103d7a2db286826dc1c8a0b6107a6832fc1b2a5fcd041e8c9041b56502d078283214103e0d6f31e68374412d208f91cf68356aa05b0c0135aa897c47ece093eafe6ce60417560dab0548833ac15d609eb0435829ac1ad608fb05cd85fec75a163cd8600836ac16b636d107c05b736f71a09b7328682384137a26c11cc08261417560dab067d88a8416da0d6d13e08220c819a1fe5042282e141ade081f146082cd4115a0a91065f833ac15d67ef50435829ac1f9e085b041d82e6c1a760e35049a831d414aa0e03073483a6417b20b58a066c2a4419d60aeb0435829ac11f60b9b1d6859d36e26a5d74a3a6c5ffc1efe0e5739065ad362ffe1fff1c809b3d4100e0a0705d5829ac11d60c6b3ca68395c101e385d04b35e53617fe0c53046b9c832929b0c0105ff83e34931a538d332682e041d0e0d0f04478314ce269664d85ff87ffcd89a0dff06e38235c1f3e0fdf043f83d9c57ba0e4d055b5b136180208ed062994134152a0e9506a38265c123e08df051f9a7d2a09b37c70fff97e34ff1b0ce7389a57e361146713507b18238c1dae7b8d0726826daf71b0e4505b0900d4667226c13aca54e362ffe1fff07bf8231c1cae080f064f82b7c1d7e096715ee83cdcf58a0a4d2d7a52636a91a618d2e7a95652c31b1fff3d468314ced1a0d47254683e9aed1b1fff369a83c9c1b0e4c8cbd46c2ffc1bfe0fdf2c1a52a36180208ed264682a541d2a0f8f244a97f541c6d4c8db69a8233ca619548d860082ffc2ffe1fff05c083a1c17ce0cf70bfb8203c1a1e088f0593836dc18a6489504eb83d84d61a6b352d86d3f546e416b0d87c28dc44e61b0a09215a54c36da1a6d350bf3934341c9a0dd6b686db4d41b1d4d0d97328ae54190a0e8eb286c261489e9450d847682ffc2ffe1fff2f06838741d8e0cff04bf9283416cd) (ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x34511db3979f41a32489535be83b34124d6b7d85ff955f41a2a0b151a288ed9cbcfa0d19244a907b41d9a0ab6aabed73b495da0bff0bff87ffce2fa5c7d04b35c5f6c2fa08f53cd6585f68a1a17ff2bde83dfabcfb17ff233e825fc1efe3b6722869e6b28cfb5eed224e95ef4d8fa647d050a973b411ea0bff0fff971f61eea0f66b63ec2ffc3ffe0fdf20f683e9ac8fb0bff0fff901f4164e0da7073382d9c1ece4ebd3d0e501f617fe41ed068783e7c19fe53bd2dde55ef617fe1fff06ff907b419cd5bbd85ff87ffcf4ba7a1d07b354ef617fe0db13ade907b41bfe0d0f07ef9e972eb7b0bff0fff82c9c1b4e0fa7073382d9c1ece0ce7062993af4142a0e452e7690d5445594ebda44e83dd4b6da) (ReplayFast.packedGroup 0 0x1fff2abe83454162a)))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 2 ||| neg 32 ||| neg 38 ||| neg 43 ||| neg 60 ||| pos 70 ||| neg 71 ||| neg 77 ||| neg 96 ||| neg 100 ||| pos 107 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 2 ||| neg 32 ||| neg 38 ||| neg 43 ||| neg 60 ||| pos 70 ||| neg 71 ||| neg 77 ||| neg 96 ||| neg 100 ||| pos 107) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {f : Nat → Bool} (m : CertH5.Model f) (extraU0 : Valid f (neg 56)) (extraU1 : Valid f (neg 48)) (extraU2 : Valid f (pos 38)) (extraU3 : Valid f (neg 8)) :
    Replay.Claims f s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed313Bank.Shared0.bankLink m extraU0 extraU1 extraU2 extraU3)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 2 ||| neg 32 ||| neg 38 ||| neg 43 ||| neg 60 ||| pos 70 ||| neg 71 ||| neg 77 ||| neg 96 ||| neg 100 ||| pos 107)) (b2 : f 2 = true) (b32 : f 32 = true) (b38 : f 38 = true) (b43 : f 43 = true) (b60 : f 60 = true) (b70 : f 70 = false) (b71 : f 71 = true) (b77 : f 77 = true) (b96 : f 96 = true) (b100 : f 100 = true) (b107 : f 107 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [5, 65, 77, 87, 121, 140, 143, 155, 193, 201, 214] := by
    by_contra hno
    have : (neg 2 ||| neg 32 ||| neg 38 ||| neg 43 ||| neg 60 ||| pos 70 ||| neg 71 ||| neg 77 ||| neg 96 ||| neg 100 ||| pos 107).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 5 : Nat) ||| 2 ^ 65 ||| 2 ^ 77 ||| 2 ^ 87 ||| 2 ^ 121 ||| 2 ^ 140 ||| 2 ^ 143 ||| 2 ^ 155 ||| 2 ^ 193 ||| 2 ^ 201 ||| 2 ^ 214).testBit k = false
      have h5 : (2 ^ 5 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h77 : (2 ^ 77 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h87 : (2 ^ 87 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h121 : (2 ^ 121 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h140 : (2 ^ 140 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h143 : (2 ^ 143 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h155 : (2 ^ 155 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h201 : (2 ^ 201 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h214 : (2 ^ 214 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h5, h65, h77, h87, h121, h140, h143, h155, h193, h201, h214]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 5/2=2 by decide, show 5%2=1 by decide] at ek; simp [b2] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 77/2=38 by decide, show 77%2=1 by decide] at ek; simp [b38] at ek
  · rw [show 87/2=43 by decide, show 87%2=1 by decide] at ek; simp [b43] at ek
  · rw [show 121/2=60 by decide, show 121%2=1 by decide] at ek; simp [b60] at ek
  · rw [show 140/2=70 by decide, show 140%2=0 by decide] at ek; simp [b70] at ek
  · rw [show 143/2=71 by decide, show 143%2=1 by decide] at ek; simp [b71] at ek
  · rw [show 155/2=77 by decide, show 155%2=1 by decide] at ek; simp [b77] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 201/2=100 by decide, show 201%2=1 by decide] at ek; simp [b100] at ek
  · rw [show 214/2=107 by decide, show 214%2=0 by decide] at ek; simp [b107] at ek

end Packed313Bank.L0Data

open Wedge in
theorem coord (q : Word 6) (x : Nat) (b : x < 64) :
    pack q = x ↔ q = (fun i : Fin 6 => x.testBit i.val) := by
  constructor
  · intro e; funext i; rw [← e,pack_bit]
  intro e
  obtain ⟨v,h⟩ := recover x b
  rw [← h] at e ⊢
  simp only [pack_bit] at e
  rw [e]

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed313Bank.L0Proof : Packed313Bank.R0.H1 := by
  intro s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 u2 u3 jall
  let p : Path := fun i => (s i, q i)
  have g : Good p := by
    refine ⟨?_, adj⟩
    intro i j h
    exact inj i j (congrArg Prod.fst h) (congrArg Prod.snd h)
  obtain ⟨w, d, h⟩ := projection p g
  have cnt : jumps (List.ofFn s) = 5 := by
    rw [sh]
    simp only [List.append_assoc,jumpsRun,stepRun,lastRun]
    decide
  have eq : jumps (List.ofFn s) = changes (p 0).1 (tailSides p 0 51 rfl) := by
    rw [List.ofFn_succ,jumps]
    apply congrArg (changes (s 0))
    unfold tailSides
    apply congrArg List.ofFn
    funext i
    apply congrArg s
    exact Fin.ext (by simp)
  rw [←eq,cnt] at h
  have ne : (p 0).1 ≠ (p 51).1 := by
    have i := congrArg List.head? sh
    have j := congrArg List.getLast? sh
    rw [List.ofFn_succ] at i
    rw [List.ofFn_succ_last, List.replicate_succ' (n:=f)] at j
    simp [List.replicate_succ] at i
    simp [List.getLast?_append] at j
    simp [p, i, j]
  have dbl : ∀ x ∈ CertH5.ports, Double p x := fun x hx => by
    have lt : x < 64 := by simp [CertH5.ports] at hx; omega
    have hx' : x ∈ ([0,12,48,60,31] : List Nat) := by
      simpa [CertH5.ports, or_assoc, or_left_comm, or_comm] using hx
    exact (h.ports x).mp (Carries.port (has x hx') lt h)
  have sub : CertH5.ports ⊆ d := fun x hx => (h.ports x).mpr (dbl x hx)
  have nd : CertH5.ports.Nodup := by decide
  have r : d ⊆ CertH5.ports := by
    intro x hx
    apply Classical.byContradiction
    intro out
    have a := (List.nodup_cons.mpr ⟨out, nd⟩).length_le_of_subset (List.cons_subset.mpr ⟨hx, sub⟩)
    rw [h.size] at a
    exact (show ¬ (x :: CertH5.ports).length ≤ 5 by simp [CertH5.ports]) a
  have sh5 : Sheet p 5 w CertH5.ports :=
    ⟨g, h.nd, nd, h.seen, fun x => ⟨dbl x, fun z => r ((h.ports x).mpr z)⟩, rfl, h.area, h.balance⟩
  have ph : Physical w p := ⟨g, sh5, ne, dbl⟩
  have m := ph.model (geometry sh5 (by simp [CertH5.ports, List.subset_def]))
  have extraU0 : Valid (assign p) (neg 56) := by
    apply CertH5.negOk
    rw [show (56 : Nat) = CertH5.slot 55 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u0.mp ⟨i, (coord (q i) 55 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have extraU1 : Valid (assign p) (neg 48) := by
    apply CertH5.negOk
    rw [show (48 : Nat) = CertH5.slot 47 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u1.mp ⟨i, (coord (q i) 47 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have extraU2 : Valid (assign p) (pos 38) := by
    apply CertH5.posOk
    rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u2.mpr trivial
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have extraU3 : Valid (assign p) (neg 8) := by
    apply CertH5.negOk
    rw [show (8 : Nat) = CertH5.slot 7 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u3.mp ⟨i, (coord (q i) 7 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have result := Packed313Bank.L0Data.last (assign p) (Packed313Bank.L0Data.link m extraU0 extraU1 extraU2 extraU3)
  have b2 : assign p 2 = true := by
    rw [show (2 : Nat) = CertH5.slot 1 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (1, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 1 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b32 : assign p 32 = true := by
    rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b38 : assign p 38 = true := by
    rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (37, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b43 : assign p 43 = true := by
    rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b60 : assign p 60 = true := by
    rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b70 : assign p 70 = false := by
    rw [show (70 : Nat) = CertH5.slot 5 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (5, false, false) (by decide)).mp ⟨i, (coord (q i) 5 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b71 : assign p 71 = true := by
    rw [show (71 : Nat) = CertH5.slot 6 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (6, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 6 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b77 : assign p 77 = true := by
    rw [show (77 : Nat) = CertH5.slot 12 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (12, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 12 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b96 : assign p 96 = true := by
    rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b100 : assign p 100 = true := by
    rw [show (100 : Nat) = CertH5.slot 35 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (35, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 35 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b107 : assign p 107 = false := by
    rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (42, false, false) (by decide)).mp ⟨i, (coord (q i) 42 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact Packed313Bank.L0Data.block (assign p) result b2 b32 b38 b43 b60 b70 b71 b77 b96 b100 b107


namespace Packed313Bank.L1Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed313Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x3350135431aa08d400d50faac1ea80eaa1b5505aa01aae1d540d5502aa8655025543ffb00aa0f2a83ff41ca80cabc34a814aa02550e2a062a81156185417fd042a801507e5703fe0dfe82ff407f83bfa0dfd817f067f413fa01fc1efdf077e037e86bf415f805fa1cfd83e501e54372a0cfc0b95c07281b2a0595027e0cca8265601941e950c7e83a501a5786a5023f401fa1f7c0f7d054ac0528392a0c95024a0c4ae089400950f8a83c501c561b140b1503be874506df7e0b7c037d0ebe834501454322b048a008a878541c28342b828500854382a0c140d7d020ac0af8302a0815000a0ff2f07f20cbe81f9437c817ca03e58779025f402fa0de41e7dc0bc833ca09e50772073ec35c80cfa0ae50d3e053ef80b90339431ca027c08e50e3ec01c818fa047d0c3e07b2e087c076505b280d9075941acb02b20cb28259402c83ccbc00f83f7a0e6507de0332869960a6402650e328319011970c32043281ef400c83f4b03d20dd286ef41748074bf876903694177a03bc05a50cd2c3b781b7a05bd0cde04d2e01a41ea5075281a906a94154b01520652812943148114bc01483e4a09bd0792039286c960b2403250e928349014970c9200de87af412481d7a01258789038940c4a06bc1a25f0512011286af43848184a042582af06094104a00241fc5c1f88057a07c50de205e280f161cbc1dc506e28171032f7812f062f4338a09c401c5045ec3d881d8a06c5005e0d62e0ac402c506628631003161f3c1f4507a281d103cf7e1b440b4501a28751035140a8b0ca204a2805143c881c8b819101cf4348a0a4402450e22c1888088a184504220022f0fc207c281e143708170a03858761036140b0a19840985c0308367a1e8507420342c3508167a0a85019e0e9ef834f014f4050a1c840c850c9ec1278027a04850f1e0c42e088400850f8283c101c14360b05820182838f43a081a0bc0a08320a0905031e0d1e828f6023c01050e1e8781038170302061e868140878307b041e001e87f741fb80fbbfc1408040a1c050602020286f761804080505ee800107fe701ee0eee837740bb833ba09dd83fe007742ff207f81bf9e0bf803f90efc87b7037e41dbb036e02fc867e413f003f387be06b741df20adc02dd037cc39b819ba04dd0d7c0c6ef8237003743eba0f5c04f90c7cc11f001f21f7907bc03bce1b780b7903ae86d702d7406bb01bc0eae835e40af032f3c12f01aba055d0f3c0cae839e6095c015d033c879703977032e0d2e869e414b814f3013c0e3c831e404b808f3f0c3c0e2e821e400f03f720c5d83ee01ee437720bb803b9c3b701b72045d0c2e02dc866e609b801b90f5c83ae01ae786ae0217400ba0ab802b90fcec1f380f3a1b9d05ce0e5ce0cb804b901ce862e022e600b81f39079c81ce02ce7c3a701a7205390c9c049c804e61e380e39031c868e0767706ce051c81674047038720439866702674033a1e9c0e9de18380839001c87f601a741fb303ec0d4e82a74053837b382f6077641bb205d81c9d82760327403b21ed8049dfc3138113a009d0f8e056c80b660f1c0cd9038e813606c77058e0c6c8036406383a3a0f5981d60347416b203581d59e0558195900ac8147079641cb30c8e032c8696414b004b3831601164123a18580859002cc3f30023a0f9903cc0f0ef80e6076640b32099801990f4cc1d300d320a99014c070ee061c1a1d050e8087072641933024c0c4c822640130383bc3e301e3207190d8c058c80c660c1c1d19068c8146010770c8c048c8046430383c33040e070c818643430003bf050c010c870643fd81032001987fa03fb42fda0fe807e9c37d007d207ed0ef406f4817a619e81bed05f6827a007a787ba00fb40dd21dec0ded0d74c15d005d21ce902f60cf6e09ec0ce900f687bb03bb606ec1aed0274863a023a7c01d015da02ed0e760fb4833b6076804ed0c76823b003b70fb607b681db436d016d20369875a035a40ad21b6c0b6de036c1d6d06b6815b065b412db00b60f36839b432d012d3805a079a41cd206681a69829a019b404d21c680c69ff02340c34821a400d03f520fa981ea069b414da026c0ba9c38d818da03a90ed40236861b60da805a90cd4826a006a7821b07aa400da1fac06a90d54c15501f5a07ad01540e54e0ca804a90c54822a002a43e5303940d9482ca43758175be03ac03290ed6836b016b4335b04d60294806b43d58025383ab038a40d5a1aac06290d14c1558145202290e140156f0e560656812b4185030520829862b022b4005200ac1f2dc3f901e5a072d07e403e4c3790179203c90d960ee4fc1658065a0dc902e40ce48272601c81d2d0f64834b03b270296036482b2439901992192d813206324119200c81f49e092c012d07a4878b038b40e930da405a4818b434580693828b008b4385a1d480d49830b0652402921e480e49f03240d24810b43058105a002d87f303f34149202481c49c18903092084900240fc483e2607cc07890dc482e200e278762036240b121988098900c4c37983d120e89034405e6e03cc1dcd06e6812201736088800890ce687c203c27f04e6038486c24039816121ecd80c2074241a1205081909c1d98121206cd0d66008482b3602cc1ccd066681330633782330182434120a0802090e04c019800121ff107f80bf8e1f4c0f4d03a680fc077c4369b05a606f880d343a981a9be054c194d04a680530793439e30678072681934349809e3829300934389a18f00c4d0478c089806e2184d0eb80426f002606b887e341f180f1a1b8d82e300e341ce21d8c0671c1b180b1a1a7105380cc6c1318031a1e8d06380238fc30e01d1a08710038034686a361fb00fb1054680a307237064603d886ec4176007621db1836c016c4336201b01eb1e048c06b10d5882ac00ac4396306580c468223409603163822c0023401621f301f0d83c301c34361a0b0c1b31f05980198874c41a600a62030d864c024c402621e301d0dc1a181c6206310d180518814361c3004310c18820c000c783f401f4437a20bd003d10ee8c1ba0321a090d0ce804e8e01d01ed1008683b401b461ad00ad10168873403347f87830134431a20e0c08d10306c01a03ea20f5103a80da8e1a0c0b510506808307034181b02060c068203406a03aa3c001832a2095100a80728819461a500a510ffa83fd05fd703fa0dfa8094438a018a2045186140214400a21f900f91f03c80dc882e4407203b220d91816406644132201901e91c1d200d220bf501fa0efa837d605f419f504fa82a400a478724007d43dea0ef404910c48c0de835ea08910048057ae02f41f11078881c4073d61b100b11067a813d063d7e08f403110e88803d034443eeb02880c8883dd40ee836eb82dd004443c220e1006110508c06e804220c1102080c08f0eba06ba8204400200aea0fe181f802f8407c21de01975c1bc012ea05e10cf004f0c02e803c21ee10f3a0370f86b802b8405c21ce00ce10270c31c01cea067504700070e1a740f61053a81d806d8416c301b00eb0835840ac032c3c12c002c20e6103300d3082986027402610e30871d031d7023a0c3a8118430c010c300300fd083e8410e800ebf87ed06e84174203a01da106d0c1f680b4219a103da04d0e01a01ea1075086ed02ed4076b0eda06da816d43368136bc03680d421aa105500150872860ca004a10c5087ad03ad7035a0d5a82ad4114001421f2183c801c841242012002b5f0f100e5a8388419680c421a218708030840842182004b5c31683f820fc103e00de0822d60bc003c10ee0802d07cd7837001704338209c001c10f60c1d801e6a06c10d600560e07341cc106608130063061b3408c1059a80cd074d7e0d3405350c9a824d004d401830fa007a081d0436801683878d038d40c6a03401d4106a0c0a8032821a3504a000a0f0f200720828d40468386a0c358090010d4308208401835c0f0037020835001a05c0c07003b021fd50cc004c0f806003f543d020e80068103eac37a817aa03d50eea06eae1880088102ea867507c041e030380058080c041a000a03c320002021e0104ea00ea838061ed40ed50d0081b506b570500010082b5405a838030e6a02008600410000003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17b116c08fe045082234114e08d704682222111d2485f6452522b29198c8f5c46ae21fcc998cc9e042a6a2ee90b908e0241856162b0495828ac3c560d2b0bad87cec2bf61dab0f7d8321c58321d4d1e244b066145a16a30be687f341a1a16b116f487b8c40120c130b09857f43dfa0b65054e830943af92de98b518755412c6154d0bb88242416ca0a250b084bba6100217b1051682a8c2d463d2905468753416e217cd0fe685614170a15770ec6857d41a1a0c1f058a89dc412221fab0435829ac14561e2b0b95821ec3e0e08bb066d88aa42c9a09090f718cd242f2a17730fb98294c2ca61d8b0af982c2c4b52093d1360823543baa35a904fe82bb42ada0a1d106087c0c3c820bb49ad4ce3242d4525a9851685a8c2bfa1efd054e826f415261e7d0ab682d942f9e16dd17a448aa6145a16a30eaa8553412c60c130afe87bf4153a2f289f94c23643f312f29857585bec17e216e10ebe4aca62f620b1f043f82dc27a530b151f144b4a6145a16a30b1e878f43df929298bd885b1c2c4e0b709f14c5ec4154616a30eaa8f1242f9a1fcd0ec6857d41a1a27711f9882dc42b0a0b850abb8307c5292093d06098a6041456087b1f248244410d60a6b0f1585cac11760cdb0aa682424669217950bb987dcc14a616530ec58312c4e9209fd04de8e32615261e7d05b285f3c190a2f499b2883364131d2749851682bb44562156c99a4c5a8c18ba0b5d04fe8263c15260c8505b24a5262bfa28b1062e8d6827c9316a3043d87c1c44621ee29d24c5ec417fe089f0b3f82dc2789317b10b518a82416e216c70abb82c546ee216211c04830ac2c56092b0f95828ac3c560d2b045585d6c11f615fb055d87bac190e1e7b1e44857d43bea082d060f8293445130c4d13e04f2263f2a17730fb98294c2ca61d8b06258e784145a16a30eaa8324c2d2609630666827f43dfa0bf1062e82bb4127a156d0f5e85d1416ca22b10b588307c74130a4d04164a8262f620aa3064687a342c4e0b151bf84902614560aea9c04c30042e420ca10420480262d461eeb06438d9026fe30c010b518ddc42c4217210650821041856092b0515834ac2bf60c87167887e54730215f5062e8ebc6105a15fd04fe88bc618260c930f714b3c62ee61f7305298594c2fe615f305ea823545ee309bd15e04ddc67ce227718ffd822ac2cd6091099b8c5fcc14a609f29eb8c5ec442e23571868689e0417ca0c1f055f82dc242e326a104164f9c62f622a110afa834344f021535058a8fcc416e21577060f88ec414a617730bca8317414ba095d04fe8830461622bb185c58594c3fe523b1851685fcc3b1628b1049e8c2c413fa0c5d057685e543ee61653062588ac455632ec10ab64cac62d260b649158c287411ba2cc104c787c0c3f920cec9458c7bf4616309bd0eb0830d27e6317b10551832342d1a1e8d1e9882354127a27109e98c200413e615f305298594c11a617f30f8587dcc2faa0cf5047a87e542d821d430ee8488c62f620a2d05518e24416e209850ac282e142aee0c1f17c8824f43e7a0cbd0ab685d3c143a22d104fe8317411ba179504c785dcc3ee60ad905298594c3b160cb31660877243c3122d184de82df414fa17cf046c8d94446a20a530ec58b30412ba179504b087dcc13aa16530af948d46116617730f0c85e543d920b5d04888263c18d61ee91728c34ac123536518f7c834143e0a0c85053785cbc131e1d43064182d742d52082305cc8814619963f918529826ca5f230801051687ffc2bfa1efd062e826f4153a17950ab685dcc3ada16dd05298263c3ea617f30f858762c2c960c3516608250c3dea0c9d0f6087aa42ec138918bd882a8c2d1a1e8d0efb82afc462227118afe87bf418ba09bd16d048c46145a093d0f9e823542ada09f30ef98287414a61e530ec585c2c59821f0304da4a846105a1d8d1408488462f620b770bfb82dc2682317b104f78597c16e1281193c085ec42d46153517508ad8416e20b1514f08b7843dc6164d16e04b786110e1e2b055d8e7863b120acc94f0c5a8c19260ccd04fe82fc418ba1e09052682444183e0c6b0efa834ac2f2a08eb0bb982ec413620a53068282b443e160a6f0ea187bd256c317b1055185a8c2d1a1e8d058a8fe84122229a106358324c199a0d2b0f7e82fc411d6093d0f048293411aa09b1055f827cc15a21df5052987c2c19e93fa18b518304c189a15fd0f7e82afc18ba09bd0efa8b68617aa35a18bca896862fe639a1852985dca534316a318d0c7b8c434309111d8087c1a5d4336c105754da86162a17d49350c5ec446420b710b6382ddc13de0b1f185089e0417ca2821060f4c286180216a30b90832844f02084105f2824ac54420c1e9190c30042d4616270bfb8597c10fe34210b90832844f02084105f2824ac157e2a21869583134149a3c218f758321c4f81342193c082f94157e28218626829346d823fc18b5182bac3e0e27c185f88ef06199a1ee295e0c24f43df933c18afd88f0614560aeb16e0c762417e135c18bd885a5c12ae0b7094e0c5ec43ffe0967067382dc25d83087b1b60c28ac530126c18be68763413aa153513c048b06186a0b55051a4b3062f620c2d106082dc43f7e097f0b5648306185a0d1f054f85ab26e830a2d1aa08265418fa1e9d04fe48d062f62088d050f82dc26a831d550aaa8e904528316a30be6878d42cfa1ee11b20c7b8c2c9a0bf09d20c5a8c3e9a08cd0f7182fc4118a164d0416832c41a1128418bd885a7c2afe0b709fc0c5ec43d0a161f05b849e062f621ddf05f782dc2670317b10ff7824fc16e12d818bd887bbc18be0b709cc0c54d410a929818fd58244263030c010516830ac10f62481042082ca41222156d0b358767411561ffb04fe4920610420c009c40c3004145a08690634821042ada37018f95822ac3cf53b01851587eaa56030cdb1980c5cac14d609109e80c5ec42ffe1e1f05df82dc2720316a305ff85ffc4402177f0fbf833fc123e17bf0ec985e4c3dc522018b5182ffc17261f930629877fc193e30018f3f85bfc3dc5) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xaeb05f58342417e12ecd8b2982b2a6d9b08830b5649b3613aa17950af98594c3ee522cd8488830043f560c6b0535828ac1a56172b0ab582bac11d617bb05f8820b43c1220c504d848d3617d20c989ea6c24445a9b16a30eaa87eac10d60a6b0515878ac2e560aeb065d833ec19b60bf105668258c192616930f7e82d942e8a1ebc9426c30042ffe2fa5118685d943eee155f0baf85b7c3b021d9f0a9a82c547d1a0c8505c787fd44de9318d8add8902417e13e8d8b518a6041456156b057587c1c17e209110635829ac1a56172b04758336c2f7617cd0f048593412121eb10f7182d94104a0c309186c5ffc6fea0b7f047f8203c181e095f0bef854d4162a1ff5137a8a894781a164e9506c28b411ba16dd0ab64f036145a1d61061a826f43dfa09fd05768237455613ff585168af142d4537f58600828b472ea1d4904648332411ee1e0f0f8782bdc2a6a0b151dba87fd44dea17b71b7ac995419d126f5861682d74140a17950bb9833cc14a609530ec58272c2d963165107ac564c18460a2304a189dd61a0616ac9dbac3414190a09770bdb857443fea0b5d0ea18809272eb2d150afe827f4127a298104de828ac15d60c3b043d87c1c17e20ab51a4a8a954656924758f718e1d63e7a156c943ac5a8c12220a6b0b958336c2f7617cd0b2682424676b1ee311dac2a4c16c93db5851685a8c190a2e5505f68c6042ada16e9043e8246c3dc60d2b060982eec2f9932b59d6a854d43fea263505ae8bcd43c9e0c85172a8c6047e6b26550b744bcd6660216a3066d85eec2f9a164d048487b8c3cfa0a9305b283214176e1d8f0ea782a3c544a0b61061a498d6100217b1061682a8c2f2a17730fb9833cc14a6165304a985fcc14161f0b04e587f2c2d960c3505ea87c2419ca1e550f7a833d42ffa1643065a8798c171a0b030ac98288c2e4a0be29d6ac28b42d46159f067b87f7c147e15df1d2a855b43e7a0bed045e8ae543dc60ccf04a1879f4105e0b610ae2823645caa178f0b2e87aa4193a08590f258794c3b652e55864287ba44cab2e45048d4e9566f2a16a2952ac2004185a0a2d0b5182394162a0a95067b87f7c147e15df15ca855b46f2b087d0f718304c4df12b95861682a8c2d461d6d0f9e822f42d5a1ee306678762c2f16091305298794c2f961dcb0f3182e341606159304a282f8a692b0a2d0b518b1141a1a0a4d0aa8877b43f9a156d0edd821f43c561ee3049d85f8c3ce92d15862e88e145d8208010616828b45dca3ba51b7287be41a0a1f05064282394162a0a95067b87f7c147e15df0ab785e3c155e0bf50ea18320c10460ccb05658294c2ca61d8b062585ab43f921d6d0676855b4127a0a9d0f7e4bb966d8a0a2c9b72cee943df20d050f828c9942a6a1ff51672c5e542ee60cf305298254c139616cb0488829ac2e5617bb0be68763459e21e5518b28564c18460a230ea182c0c16dd3165861682a8c74ca1e631b32c2ff42ffa08229d32c264c2c860c229932c577c2ade0aaf05fa8320c3a8615d1041187bd419960a530f854be9610020c2d0fb28fd12774b091115d2c3004145a16a30eaa87eac10d60c6b0535828ac3c560d2b0b95855ac15d60b1b0ecd87c1c10360a9b042d833ec180e08eb066d85eec17e217cd0484878242c9a0b650f5887b8c15260a25041287bf417d20c31051c82bb41502156d0f5e82e0c11ba0c9904dc822a2544b0c2d0bf987fcc784b0a530b2985dcc171638258bca8a09614ba302584ae85ab2404b1ef50bca8e6843e1537c58bf1857b43d793bc5976282102578b25c50ab68567410fa17230bf187b8a4b8b0a2d0b51857b43e7a17230b8987b8a5d8b1fc10f584db1615ba1f5d0ab64eb161562160905b24cb167f2208b29162c30043f820c310420875ac3c56162a9462c77b43dda15fc9062c7f0418613f458bff877947a8a294506078b1142bee0be5057b4f5162ffe155f0ecf82f94470a085e94a2c5ffc670a0b15132285f7a5c8b0d2b0635824424c8b2c451d22c30542bbd2a4585f8821043dd60d2b04954b1161a1a1fcd0add876ec14561e2b0575830ec12760bf1055a85544149a167499c2c92145b09238586868f61675f21fcc96c2cb2142d462981051582bac3e0e0bf10f71859344df136858686855324d0b087b053d828ac1a5615bb100485f32590b17ff0ff285f7a490b0a2d0bff8f3e44df20b7f047f8203c182a20050f7e827f415da17df0bf287fd46d820c2d051685ffc10f615870ab6828742d3a16ad0f4982e2c3f1608250b298254c3ede088b04858750c196a08f49002c5ffc137a1e7d0f1782d8445821ff304058594c3ca6160b05c58322c196a21f90ffa85f7a43f30c2d047a8250c142a16ac937cc5f3475f333010bdd4abe63dfa09fd057687af279f336c10b5185ffc15d6087b0ac382fc412121e090488831ac14d60d2b0b95823ac19b617bb1b5c82dfc11fe080f0bef854d42fca1ff5123c826f415261e7d05b2878bc1a0a0b610fb78ee64186924798616828b42ffe1efd04fe82bb42ada0a1d046e85a742d5a164f0f4982e2c140a0ac50bd282094144a16530f5887dbc64b21e2e9b5cc7f34149a15f5121c8d8e42bbe0cf70fef828fc102a0c2d051687bf413fa0aed0ab68287411ba169d0b5685e3c3d260b8b050282b142f4a082505128594c3d62156f192c820ba6c7316a304de82a4c3cfa0b6504178341416c227990ab7490e617ca17e50afb8217c13ee15bf0f5f85d34162a39d915ecc57ec3ff60a2b0455830ac2cd625d99c048244273b32d99158089b645342164d176ccba8417e136d9851587c1a4db30c2d05168a60414560aeb043d8561c17e209090f048244418d60d2b04758d1643dfa09fd0576855b4143a08dd0b4e85ab4109e1e9305c582814158a17a50412828942ca61eb105b7828bc64b3097305688750c2d520c789a2cc5a8c137a0a930f3e82d94145e0d0505b082dbc4f3322c11dccc750c2ba2080b0f7a8794c19152d998b908e0241856162b0495828ac3c560d2b0bad87cec3b561efb06438b0626533) (ReplayFast.packedGroup 6 0x3ff504fe49cce5d420bf115c1824445c660c010fd5831ac14560d2b0615823ac10821e5105d84b8ce3f820c009b19c5dc42d123fd29d19c2f9454671535058a85e5244670a2d0b51857f4552609fc9219c5a8c3aaa1fcd1a8985f32406716130aa64ff4e17fe17ff1569857fc121e089f0faf859fc15fe1f7f0aa787b843e7e2b830afa83434137e0c3f1b69c2c5417ca1535137a4ab4e2d461d5513298314c53022b830686828ac442620d29869c5cac19b520d38ec487b841222086b0535859ac3c56172b0455822ec2f761ffb1b294954e3ed608eb0f15834ac11760bbb05fd8d94e455217cc9329c5ffc2efe36c10600828b42d460c2b043d87c1c720209110435831ac14d6166b0f15834ac2e5608ab0f2d823ac16760cdb0ffd87ac43b6234930afe827f411c21589042082d943aa22a93850987b8c198a087d045e855b269272ee51249c30047127170d05a88ac0a61271ee3065e8784a7e270bff0bff825a44ac60b090bb88b44c4f4523138fd58d90c74452d138b448944a6a2716131b424944e2d461d5514c0828ac10f61f071c808ae0c2bea0d0d1bf18bf8c44271d631694877ec2ff633c10f1585cac117617bb1ff1c55342f992fe395068b1726fc70aa305ff857fc114e0ad704878227c3ebe167f057f85bfc137e0c3f0f708b17417ca1f3f062e82c542a6a26030bca82d342ee61f7306798aab414a6165304a985a9413a609cb058585b2c74921e630bc682c0c136a0b7505e14958e4ee22da317608be8c6d822e629f31c343419a12e6385ff87c1c72022b830afa8818c121e1f5f0b3f85bfc187e2fdd1f1182c543e7d206396948bf7467052fa385ff85ffc4f47177f0fbf8a60414561f071c808988a5b470bff0bff8868472023ea30bbf8988c3efd3ea385ff8c48c121e1f5f0b3f85bfc5d420bf1048887eac18d60a6b0515834ac2e56156b04758246c2f763dc3141e8300417fe15f5061f8f88c162a1f3f0fe08baf41861312386298b4a44c453e2393618d08c18a6262384888e88e3f560c6b1911c28ac1a56087b048d8f80a68470bff057f8ba8417e221a11c808a6041456156b0488829ac2e560cdb0bdd8d70a7b870bb10f04820b26b870c011301875342f9a09090b268a68416ca0825106249b0e17fe277117ee8c7b45d8233830aff8229c15ae089f057f87ebc3e7e15351aa18317457060bff0686826fc100a0be516a1caab42f29354385ff8ba8465da0bf1067785fc413f2264315c14d90e6db239009321c2a8c17fe0d0d04df8980c3a860c8305a685d34749209d305e98294c2aa60ccb05e587f0c770715930f314ae0e7cda1db099c1c314c541a32ed1f96857f413fa2981051587c1c7b6921838b768784a7d0716a30f2882ec41a1a248304fe8a1d4192616cd0f71823145b992483851685a8c574a16cd16e6823143dc61f4d06498cc0c5a992b0384708210266070aed0f7e48c0e3fa20869067c4b40e18021d550b7487ba42bfa1ebd1081c58a455d93e03950685ba463021ee89301c2ffc2ffe15ff0eff8229c194e0ad70b6b8343c113e0c9f046f859fc3cfe16ff0fbf8553c3fca26fc95fecaab414a933fd8515834ac1856087b048d897f618020a2d0b7487ba418d208690ab682ca4108126fd861682ffc74fa09b70b028d9f412ba0a5d0b568762c1716178b0fc58294c2ca61e5304a98334c11161dd304858a5f474921f8904908e5f61322153094bec7b442f120cf50b1885e441969367d95568248418a93a7d85ff832147dba15350f9f87b845fba0ad1166e833bc65da1fd111de8bb625f7b164304a189ef63cc616ad0ee58cef63ca6178a91decdb045d793dbd86168272c3b960a530f298212c2f1616ad0e9e833b25d7b0c0105168755418561d9b062d8776c3fb6087b0420824442aaa1e510435831ac3c560d2b055582fac11d6091b05d88e4f419d22e3d04f685a742ad9393d8516823a4133a0ac10f76855b25c7b0a2d0674827b41252156d061c82a743d3a1f790f1a82e94707b16cd06844a0f6180232ed101ec5ba414420c3097eec244418021fab0635828ac1a560c2b0575823ac17e21eb10f288a77615c2084098eec21a443bb17a90f124fb7617fe2a251f4e82c242ee224dd056885f4419de2cdd85fc8750c5ad924dd962e831742f2a17730fb98aab414a616530b5285c9413a61d8b04e587f2c74920c2d055182ffc3ac21ee10b7087cfc1a5e0c350ede82ef42d5a1e630fc68340c53d92c5d9b6083004145a0c2b043d8244410d60c6b0f15834ac12d608eb048d876c43d621ee90b7483434198208410668829a41a52156c9f4ec30b417fe3e1d062e8257414ba32ed0b56833bc3b16178b0fc582fe43a860a530f298254c4cda1ef5047a8342c3ba6090b056885744196a31ed1d2487ebc10a2178d064182ed27c3b0c2d055182ffc2f2a17730fb98aab414a616530b5285c94100a0a0b0f858762c13961fcb0fd78c7b415a21ef5067a8590c128609c3065a8798c2d5a0b8d14f6c54f417c531ed94c0828ac15d60bf104a8885b24ddb0b651d76c5a4c15992aed84108210265db356d0600828b43fa229810515830ac10f608410488831ac1a56091b0f7485ba41652336d8634855b246db0c871c8082d925adb266d0f7a4d5b66d820aeb1bd682fc43ca2216d8f588f9b6122208eb0695831aa4cdb0c2d04458a6b42ca6095d052e82e2c2d59346d85ff8c1b43bb217d90aa74c1b617fe1fff0af382f6410cd37ad8600830ac108208691f9a4ceb6555a1fe50bca4f6b62d4609fd064982b346d820cba94d6c7c2c11160a530b298332c2b9631650ac98308a555b0c2d055185dcc19e60a5304a98762c139616cb18b28268c41e93f2d8b51857f413fa0c9305668b784197609bb0f71828ac11560a130bad82d6c16ca0b590f124f8b615622dcc9716c30b4605a1d4f0f478213c3a8615d105f287bd43e163c2504454e0b614ba16ac9416c34843f29302d85ae87f94185a0aa3137a85e5417fa17fd067988f36104609530b654b73612221fab0435828ac3c56))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xcdb0bdd8ac1a75cf1fff055285c9417f208050f338599c4e4e2f669c73c2bac3dd60a2b06958586c72cd2f6797338961c1456161b0bad87cec2b76216705f887bac1a5639678495829ec62cf2a0d12fe4859e3f8a1d8915834b99e180217b10fff87d9c546617730fb98294c2ca609d30be98aa9c104223a7051582bac17e20b0905b885e343cc20c51050448e9e2ed6161b0bad87ac419d216e9065c8a83416ca0c7b0ac485f143c561dab05084aa9e180208410615858ac3e560a2b0f15822ac2c361dab0f3d83044541a0ba90b7449c9e3aa209290f5885dac19d60a2b0b95821ec1a362a0d0f744a49e12d20b5d050287ffc744e0be504888239a744f1fff04888259c2ace1d67067387b9c3bce0be712f98239c555a0c41069083154112a25870515879ac2ed62ec71bdd87c143d6234c70f4885514730e096106334bb1e1a0a3e4711fd49b1e13a60bd305298554c19960bcb1663cd41c62c934c7860085a8c3aaa2587051585d6c3e7615bb05b28562417e216eb0f75878ac1a56155b04958210417c21e2504b187d347fc53e478b5187ffc4b0e0a2b0bb58326c2eb61eb10f488e61c12c20c670aa282d943f8a17c5041282fc413d615eb0b95822ac1136168705f487b8c197a1e9892c3ccc1c1801398786168ca1c19960acb05298594c3b160b530b5687f2416813287861682a8c74ca35070f318d76c3b960b410f2987f242f1616ac9783c332c144537078bad87cec2b762b07921982d92660f0c2b0575821043bc20bf09a83c564c16060a229c83c320c5c0e0a230ac98d76c47b52e0785658594c16a623da9d03c310410812a078b4f82b7c2afe1eff15568a8cc197e1ee1176c4a01e2c6a09fc9803c2004185a0ae50f37826d43a860b0b17668208a67f70c851f8948fee19a21eb09efdc30042dc20ce11522497ee2ee208f11f6d87be41a0a1f050642824446f7526fb95568a8ca75f717b1061685ffc3a9e15470f0b8263c189e0bb70ec78793c2c9e1f8f06868213c2f1e1535058a82f9442f60b7104e98774c14a61e530bb985e2c7049217b8ba68b8b27cf7282d0b5685dcc4cf70a530ec54e9ee3ca61dd305b84c9ee2ffe0d0d0bef4f1ee145a16a30eaa82b3412c60c93157c4c1ee14a609d2903dc2ccc2aa60af297ddcaab4746537bb8bff87ffc2f4e09670eb38339c2dce1ee70f338599c10ce0d0d047385d9c17ca0c8305ae8750c555a082305658594c16a60b0b069088f6c2ca21655185dc5d54176920bb84208fcee6d820c2a979dc5ffc3d9e1e2f0fb78291415b209c90b6285aa42ad21e3304998294c2ca609b30659821646c772f710b8c498ee145a16a30afe827f418fa167d123a4b0ee185a0aa3051e87afc11de09cf04978320c3a8616a9056c85b14104620510ecc48f6e1a420bc90b2882d026bb71d5305a98e76e14a6165304e582b2c62c93edb8fff8a2cc1a1a0b0d062988b6c65b7091105f348b6e18020a2d0fff875544a1609110ad385e9c12ce1d670bb38339c3dce1de7047382f9479362cb30515830ac2b561d9b062d8256c13b61ddb0fed8581c3e0e15870aaa8c16c2cfa1e35061087f84132a0a2505ce87a4a60b70c010b5187b8c118a164d0be682eec3f760d2b0455823ac15b61eb105b28794412a20841061c8da6c18421e349b4dc300412fa0c7d0f128330c10420cf89e4dc30042d461fff0b6687d3475d6087b063d829ec2cf61e7b0515878ac1a56172b045585dac3fd6161b064d85d6c2bf60a5b0aad8781c3e360c870bcd87cac3d621ee30f48879442c1209511d62821042cce0c390641820142c6a3dea9bf5c225412860c9d04118592c47d70a5306654f7ae145a1fff04fe87bf418ba0aed065e832a44dd6086718ee833a24dd709691f454ebae145a16a30fff8b52c6cd6086705ae8281452d60a2b0f8387b8c118a206b05b28236c1a5608eb0f58858d413fa1efd05768a2ac143a156c94b5c5dac2eb61eb10b04881ac7589366b851685a8c541a15fd04fe831f42ada1f3d05f687b8c3dd21f0705158586a40d70c01051685a8c3ffe086705ae828144a56372b0f718caac18fa156d0f9e857f42dda1e130f438261c14561e2b061587dac5a5532ab8516827f43dfa0aed0ab682874599628ab8fff87a4412a2166706418972a6e570c010f838321c14560d2b0bb5824ac5a571eb10f28821024a570c01051685a8c3ffe1d5505408ab2c1456176b0ff58326c11f61eb10f48825442cce0c830b1a827f43dfa0aed0ab6822a4143a0be112e587b8c3d7a0a87064c85cac11360be892e5c7ffc13c60cbd06338291413923dbd059c8c59475972ecd06394ab2e3b360c5b04ad8a32c59971eb10fb58932e3c5638cb85f58342251970a2d04a8830e42c6a09fd0f7e82bb42ada099d0b4e833e417c21e2496a5c30042d461fff0afd877ec17f617fb0515878ac1a56172b061582c6c3b360c5b04ad8581c3e0e081b054d823ac12360cdb0f7187ac4118a1e910f2882544758a08410b33830e4190608051e858219c16ba3e8a90c5c594c12653e8b85f083004145a1fff05f48789417720821067c8310c198608230f568332c159608a905298594c19320bb306398319c10720a450a9c4f42e541a16e912fe887724a1716a31c058f7cc2bf60bfb0bfd828ac1a56172b065d823ac19b617bb0f5887824758a3aed0be64e02e2d46087b063d828ac3c56176b0bad8b2cc15761eb1056685a4c75893df392b98cbcc122225f38fff85e9c12ce1d670bb38339c3dce1de7047387d9c6da608669979c5a8c541a09fd064982b3419760abb04dd828ac3c5608ab0bb58586c2eb6162b05ad87ac42dd225fd1d62855643c4925738b5187ffc122217a704b38759c2ece0ce70f738779c11ce1f670a9a82c5417ca26f504338a83413fa2cb30515830ac12b625b30f58823ac1a5608db05dd85f344012090911da496ce2d461e090be682eec3f760d2b04558246c15b616e912fe8eb142ab20a930f124b2ce2ed615bb0f58878242f9928b38bff87ffc122216e69f99cbb942bfa) (ReplayFast.packedGroup 6 0xaa304898798c13961dcb05298794c1996178b04118310c2a861e930b56821f43ada156ca200c5ec4185a0a2d19bf857d42d621f31068685f1c2f2e1ddf051f858fc107e15df0ea189b1c4bf60c83041182dc43f56166b066582b2c3d8a15d10515822ac14a61653043d87fec3ce61d8b0625831e42d5209a9041785ab43ada17c9050a855b419da0a7d15e04cdfe3ffe1767133f8777c105a1d8d05268d9fc2bbe0c831c9b8e9146f9d367f85fa8577a4cff15bb0bdd8a9fe1456172b0615829ac4bb12c7f8506880ba68ff0bff0bff87ffc7e5e16210b58822c4717e15ff04878227c193e1f5f0b3f82bfc3efe15e70aa7833bc3f5e3809061f830ac12560b5d0515834ac2b761eeb0fe682fc4119a2d9f0f9f492fe2a6a311e9c5fc28b42d4617ff0fff875544c7e0c030b01826b42ac60cff05f38328470120c2b051585b6c3c761f3b0add82454105a09750aa6498fe180215c1191f4a8fe481215ba991fc5ffc53de0ca11c04830ac2c56092b0515878ac1a561deb0ff58326c2b7608fb0afd8576c10760abb0f7582f6c190e2d29176f8593c2b1e2dc10fe64bb7e2d4617ff1eaf859dc115e172f04d782ebc10de0aaf0ed787cbc165e0b5d0fe68dd0417e216af0666854d43dc61ff504f18c87a7abf17ff1b4f82dfc3c4e1d5704078787c123e0bbf0fb785f7c17e20b5d058485ec42ffe1d611efd878bc19b216a90b6282da43c660a5304e985ccc13660b710ecc827a42fd21561179d4b67e2a6a1ff5188f4967e145a0cbd0f0987bf42bfa16ed054e855b26d3f289f0fe649a7e162a2bfc9d4fc20042f620b110f88879c414ae1df51c9b8320c2b69289f8b518b704108a16f10bb187d8c77dd271f852282b64139217690f19824cc14a616530b99832cc2bd21e18988fcc87c2b261703051185b2c12a60cf3150fc7f942ca9321f861682a8c66ee1e430aa18798c13961dcb05298794c2ee6178b0b2a85f942d593bef851687554159a163504fe87bf46bdf0aed0f5e822a4193129ef8600828b42d4617ff0fff8569c12ce1567067385b9c3dce09e70ef382e1c10ce1e670b3385d9c16ba30af0515830ac15d60b1b043d87c1c2b0e084105f887d04161232af0fe6876ec2f761d610f1585cac153617fb1fd785f8440de1ee30f3e87a4c13fa1efd0b4e82bb42ad9206f84f18aaba7f5f1fff05f48299c19320cd90b5485b1418ce0b690522827243c66093305298594c13a609b306598a70410b215611b1d4aabe3ffe34ae9957c7ffc7f8208cd04f18d2be3ece1d430ffa854d466ed30af8b55831042b413f2f8fff89f3c3d0a1d770af78587c2e3e15670ac78c4bc6a5f0b5d0bf7494be2c561e2b055d82b32625f2a2f0bf7484be2bda16ed0afe4b8be145a08bd0afe827b415312a2f8ffa8aab44cee382f040f4b0be3dea374f0ae88e3da705f0c011417c310415c220ba9017c320c17ca39371be7c5944176927cf8b5182ffc2ffe1d55156785bfc3ac6177f1694877ec2ff633c10f1585cac117617bb0fe68da142f992acf8fff8a93c2e1e169f056f855fc3dfe0be714a782d3a619f15bb051582bac41ee0bf09ba7ca6b411ea0cb505058782c14a61e5306658772c1046170318b24a53e2c7e0b5d175082fc43dc20cbf1327c7fd4749f2aad133b4a93e2ffe1fff1a5b85e9c12ce1d67067385b9c3dce0b8704338599c2ece0b5d1dc749e3e13120bf09dc7ce83c2d461fff0ffa8aab46f7626770fb38a23c17e20aeb0af5828ac11561e6b0bb5856ec2d0e09b10fe6820b43e9a1ee306268310419a1288f8fff82c24119a1fcd0add82eec14560d2b0475826c44b0e0b511c7b8239a6a1f15350ffa87f941a422aad0b2a4843e2d120bf09f07cd41c3cc52e0f856c827241a4217689d07c30042d120bf10b75878ac3ad620c49a07c30b415461fdd061e87afc167e0be50a9a8235466e208349dfbc30b415460bfd0bfe8200c3b9e15bf052282724141a09391d658208a7def17b105e48fddc1a421e610eb48cbde16e2307b0f194f3de145a09fd0afe829f470e938f7864182f944e6d30f7862687b8a41ef1d891ec24fdde17921fe50690875a4476e0b4095bbc594c16a5337796bb88dde3fca0d210b2a4b5de1546177306798294c12a609cb0b658798c5cef099306114d9de3dc20bf0933bc7f9454653a778695829ea54ef09fd193bc57f444ef0cbd045e8b1de3dc6087d0ab6491de145615ba9c3bc594c12e52877951987e3a60ef1fe506908a8cc716e0c2f05e483364576f0b410bb488ede43160b529edbca6045b6f0a2b06158bcda4b6f0c4d1fe04e6de2f620aa304c28263c14de172f0ea18320c10460acb0b2882f242ca60c73059c4d2de53020a2b185b4e2de115e26fb0b574c2de18560aeb1f9bc2fc45e6f0c011b9bc2384740d2737840085ec44d8e3937129b82dc416221f110eda494de2f1a33969c9bc342c16160a530b298272c15962cc69b1bc30b4154629271b4b8a25c18ba095d052e8db5c3df20d050f82832143d1e168f0ea78263c189e1d8f0f278213c3a860c830b568762c2f160a530f298332c3b961fc3176bc264c770536d78fff8825c3ffe32db116b4cb5e14560c2a916bc30b43ffe3f130ad38259c3ace0ce70f738779c170e08e70b5682f943b16178b05298794c13e60d0b0ee9830042f621fff1d0b87d9c2a6a3d970584876242b120b710bc68dc1c14560c2b19cb8599c4e4e0841041085ba43cc2091b04ea834ac127a0bfb0afe4ce5e19060a5105da4f65e18020bf1057585bac14561e2b0b0d876ac2dd2082104084da5e2d461fff0bc287e14133e15670ac78321416ca24978bad8c88c11b528978fff8fc5c412f091104334fc5e3ffe0c85196d87ffc67f615a704b38759c19ce1ee705c38239c17ca3ae715568a8cc742e1f66970bc2fec5ca216e8930bc569418453a1795f3828ac2eb61f3b0add857ec4fce0bf10f75857ac1a5608ab053d85a1c6fcf2a0d131d49f9e2b1208cd15834af9e15d6087b0f8382fc4541a15890466898ec3bf617fb0f1585cac1176)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc2d0f21831e42f8609a91b665eec6145a16a30eaa8258c15260a2504fe87bf417d235eeaed8c2004154616a30bff83114118a17450f7187b3c12260ad904e485da43c66093305298594c13960cb306398798c2e060b3d059c879042e316ab1843285a1411620b5d068485ffc3b1a2c7f0b5f87934156a6c20aa58c30b41546693133e885f74107a08d70b8f831fce92276510f5085c8470121fdf0615858ac12560a2b0f15834ac3bd615bb0afd8576c10761eeb05ed8321c3f9a082d1ba087534e2a21d8d052687584681d69318b518317494621df10bc287e143d2e1f1f04789d2448c621ea11a978563a8c63369704b494284d4630d051f97528c62d465ee10b5197f44e92276510f508e0241856092b0515834ac2b7615fb0f7587f34105a2d2904fe9c54419261771100457f46e82216392bd082d743f2d57d1ad5085a8acfa30c01252894b4411220c910548827c42be20cd704c082bc4112e0d050ad885dac11d60a2b0695856ac18b61f07046d82eec17f61fcd041699b442d4608f905b287c4c2c261ee2b368c5a8c2d2617c50f7185844182672d18b1a87bf2a5a316a33a4897944c9a217850fc2859bc1a0a7720aa68c7f44108164d1bb2887a842e4238090615858ac12560a2b0f15834ac3bd6175b0f9d856ec2bf61dab0aed820ec3dd60bdb064387f34105a2d291ba09c5442ee20a4d10048b7a41a0a1e6f0f3b855bc2ede1d6f05b787fd45f75715185f8904441712086506828d1fabca316a304c6899fc1059765199fd969444cfe64e1068298442b4a34111068289f3a94a30801061682ee4bb221f650472833943b2e15ef052f82d7ca9c216210b908e0242b3e0c2b0b15824ac14561e2b0695877ac2b7615fb0aed820ec3dd60bdb064387f34105a37410ea687634173e153516788e602bb2379e13a089d2442cee15af04d785ebc3e5e54e10f5085c8470120aaf0615858ac12560a2b0f15834ac3bd615bb0afd8576c10761eeb05ed8321c3f9a082d1ba09d584149a1eaf050682f94716d74918b51875543e0a267f0fe6820b42b1a4b11047885d8cb3c2175b0fad8236c14561e2b0695830ac117608eb1c04855342ea20bb0a588c5a8c8222267f0ea287f34105a164d30888e0241856092b0515834ac2eb615fb064382d945a5216930f71584467cda3dc2a088d93043f9a082d2b088e024ec232ea138f0558462d460c2b0495828ac1a56175b0afd87bac190e2d2905f88333417121ee30b0982d92e8230c010b518224419220a9104f8857c419ae0af10b8b87c142b62176b0fb5823ac14561e2b0695832ec3e0e085b067d8236c17760bfb0fe6820b4abc21ee30b4987d3416ca15451e3d557862d4616130ff1826e2f3c3163930f0567862d4617850fc282d92e3c333fb1b1982fc2c3c316a30b619ab84bdc3098d0ac68555c105a15bb0515830ac70123d84ad70c7f0410816ae18400830b4cac20b490ba48285c3aee1df70b0782c3c89c254e19a5b993862ee222cca270c2a8c2c421ea11c0482edc19ee0c2b0495875a414560d2b0f19874cc2b761eeb06438294c12a61fcd04168272c2d9675610bb882934401209f70489828347c1d75618b5188a2491816561ab5095e84e2c21f1f0ac7925863d423696b8b0da1842ee2267f041682934459a1ea10b908e024129e0c4f042785e3c1856162b04958283417ca0a2b0f15834ac3bd615fb0aed820ec3dd60bdb06438aab46e822876b430c5a8cc9821fcd04168d2dc3d42380924608253c12560c4d385055e861802089104f88335c13021f7105788245c190a1ea113b882ec42ed61f6b0475833ac14561e2b069585cac2b56087b0f838796c11b60d1b1506888cc4c760b650b74825642c2156a184b49ad04c1421f972e5056a862ed608eb0515834ac3e0e0bbb05fd8ebc43f995ca18b5185fbcc9821fcd0416820fcd9820c4d1a5b8e024125670a186958f082a1432b0105b2582862d4647210bc287e143d2e347f3b90c2d94ae43175b153f8336a8e4316a33de09e484c9821fcd041683134696e38090615824ac14560d2b0afd87bac190e2d2913e05e48618020a2d0b51822442d220957066b8575c2d02602106269b08414561f070f71970843f9a1dbb0bdd878ac2e561edb049d8301c2ff64420ae10c3484e0416c21851685b6c3c7615fb040391086b0427821a180825d2b0430a2d0eaa8a314122970218fa68b67c18ad6021851687554105a1dbb0f1587b6c12761e750b3a85fb412297bc1860085a8cd982089106488255c19ae15d70b2b8320c141a0be5101787634171a082d0add876ec177617bb0515878ac1a56172b043d87c1c2b0e0987047585fec2b6217a50432973045c1e0d1712cf87b8cac021f4d137d8315ab983510105515b306e98264c10fe65d306d182082d3260c56ec14560c2b1c048c33ad18334b72460c5a8c3aaa16210b908e0241856092b0515834ac3e761eeb0aa682fc42c260b89191f5ad062ee21f710478899fc3f9a082d0ea6876341212164d05268cdfcc88217211c04830ac2c56092b0515878ac1a561deb0afd8576c10761eeb05ed8321c5a5237410ffa8ea7ca48254411017856faa48317b1053882afc127e0be50a9a82c547e617441869588022a88348413220c5a8cfb0227710b498b4a4534148418b1085c8470120c2b0b15824ac14561e2b0695877ac2bf615db041d87bac17b60c8716948dd043fea202f125f878fafb031fff11668569c3ace0ce704f38779c170e50810ea69920483021d8d05268b1fc11cd4181855185a8c3ffe082d0add876ec2f760a2b0f1585cac10f61f0705f58261c2ff61ee304f18967c18ce630104738320c141a7100b240c7ffc3e9a1f670ffa8750c535a0b151617542063ffe1fcd0add876ec2f760a2b0f1585cac10f61f070ac382fac130e17fb3e808239c149a63018aa8834228603212f0bc15f406154616a30fff8320c141a202f0ec682e34ac021ee312cf8319ce2032e0f2880c78cc3a660a5304a98272c2d964e018f319d80613260a22ab00c30b4145a) (ReplayFast.packedGroup 6 0x40890615824ac14560d2b064d857ec3e367e59b0f485a62bcb31e7d043e820842ada1e69063d919663c560a1abd2cc34ac2c52091b24cc85ba2e4b308990b1485bf493322e16be2cc3004145a5e992ccc902243dd216e93bcc828ac2b56087b0ac3926642ada0a81043e85e743f521e930ec485842ef330c010516875543fd6165b0bad823ec2bf60ca905b287af415020cc50b7e85dc43cfa087d0b08855b48b331dab0f15831eab3330a2d0eaa9226293330c010516830ac10f608410534855b2bd330a2d0eaa8586c3c36091b0515878ac1a56087b067d82fecde3172998aa2828a4f9320b64a14ccac0c18017c998bad8236c14560d2b06158246c81121ee8a24cc7e342ac21fe504ea5a2663d4a1718a44cc30ac3e560a2b0455823ec2bf61e7b378cc7af42ada087d0b7e55c663b16178b05298794c11661f3304b09cc662e320b19046c857a286330ad90ee485da2ba3317ff0ed785fe4fc3175199f3d830b2aa3317b105909a46416e216d128445a4663f12397ca48cc2ec43b62155105a89d3a417e17e198bff983a43b5d6e198bb9833cc14a609530ec58272c2d965a19b90c8798ad4330ad9250cc57242ed1721986168564c18460a230aa189dd2b8330c2d05ff85ffc158a0a250f17833642d520b690f198294c2e6609b305d9879cc2e9609e90fec82e643f720b1d0bde59fa670121f0504888d8cc5d420c6b05f8834ac12a208eb05d85f7a6e9227650aef4c2444dbd31f41064c537a610ba156cbaf4c34ac3dd555e98b51858942d260bf1151f87f32d3d3169b046d87a64fdd20b64b0f4c5bf43cfa0be8bf74c289417d15ee9853d82c1c5dca08a2bb74c22a4153156e98b51830ac12560a2b0695877ac190e0d090f2687b8ac5d30c9b054d828ac3c560c2b0fb5953a2e9d30bd10420553a670120bb0b274c300411521f41066082ec2d1d30cd90b5482da2e1d30bc90ff282d02c1d317ff29a482adc3c926b69155691522eed315930b818288aced31655052a85f942e2a16acb5b4d8ca42ee217f12ab48e4043e0e0c872eb4c28ac1a56092b1c048a602aad34b0933a499ea457b20a2d0b5185ffc13fa1efd049e82bb42fbe156d050e917243d9e1745065e991a470120ca10b58830ac12560a2b069587fac1936175b047d87c6c190e70c905b2591a6180209110fd5821ac14561e2b061582c6c10360a9b06208210418020a810670822a4469967a9ac5489dc4b7517ba98b35897eab7530a2d0b5185ffc12221fab0435831ac14561e2b069587c1c15360987059d906a43d9e327734d4c28b4153a0b7d0ab6827b4c31141a9851682a8c2d460a45056c82724d2921e3304998294c2ca609cb0659825842e32093d059e857f43cc62ee5054e8244c2ada1ee32ed894ca4430558a98b518e0242d620cb10615824ac14560d2b0ef585d6c2a7615fb06838321c7e665db105b282a4c3dc60d092994c79342e1963298bff97724fe9238090b90832841856162b049582cac3e5617df0515878ac1a56172b04558326c2cb615fb050d8296c3df61eeb0f8d8321c2f361e7b05f88e404187264290f679a52416661ee10aa9874fc15e61535150f590a6145a17ff1efd87b8417d21d3f201495f24153a1668a014c28b42d4622330afe8b8bc197a2c76abe4c28b42d4617ff054e855b43afa24bf171785c4c15261f6f043287de2bb9359c93fa45b7263cca390138f085a1c115615eaa2e4c2b6413924d88ace4c28b42ffe38090615858ac12560b2b0f9585f7c14561e2b069585cac115615fb052d87bac190e179b0f3d82fc472020c3904fe87bf415da156d04ce85a743dc216890ac4874fc2df224bf0fb75c326f7621ee2a864c7c1c7202277104fe5fd266d825f49857587c1ce3c2390106828ab3ace93087b0f3d828ac11561fab0f9589762e6930a430f3154d26e29215910fc4854c419a616d305298254c3b161d333f24515262ffe0935150f85f7ad2930ad904e485da2e29340493bc49f922c2930d2b049582102fc930c2d392485f242ed209a50f928220c14460acb0b29831cc17220b38b924df1242d5952498bc487b44126142498f8e8308af8930bc905c885da43ad21ea50f92826a42a620cd305699a12614a6165305d9831cc10721e38a024c78cc3a660a5304a982e44b51177898ec585e2c14a61e5306698774c7a02178905c8854c2a7130a01040058e2619b21ea905b45f62619da0acb0b298312a9b1317690616878cc12660a530b298762c189616ad044185f9419d961898ba282662831316a31e7b97a263cfa1ee2b744c2e443fca16550bb9833cc14a609532d44c274c2da63d010bc4854c2a5130ab504ba58a2615460a45056c827242ed21e3304998294c2ca60bb304e5831cc10721e630b81824e2a11317890498582262ca60c72a044c30043e420aa104205bc261856092b0f95828ac1a5608ab06838321c3cf63f32a584c3004145a17ff0b619efc43b1a1e0904848af64a41209110fd5821ac18d60a2b0f15834ac2ad60c3b0f6d824ec180e08eb0bef82ec413620d05163f85afc3c9a0c31054096084156a7820a904c5a8c2ffe1ea106508e0242c9e17df0615824ac16560a2b069585cac3bd61feb064d85d6c11f61f1b0643858ecd5620b653dd887b8c3c9a2c7f0b5f5efc62ffe58f10515830ac10f61f071c048cfec2c9e27710bff85f7c4e660aa30bff82194b5e2091316e6855442d7e0a0d0641880bc171a1e632e6082f241a4209cb0bb48294c134a2f06ad78c5a8c3dc609e316e685ffc2aa216bf0488828341906086b2e60878ac5c1e098712cf87b3ab1e31fab0ef587fac1936175b0b6d878ec11f615fb0f43824442f620aa30b5185ffc2c421ea106508e0242c9e17df2c10824ac16561f2b069585cac11561f1b0643858ec3cf65db1355882d94f7620ac50f718278c4b3e1ecf052282b64139217690f19824cc2a661d3305298594c3ca6095304e982ecc3ce61d8b04e5831cc16e616cb1e808798c13261da50b8493ec410721e39049c87a4412060c830eba85afa9f63)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8050ffa91792cbcb0ba5068451796f2ca17710b5182ffcb1ca09b7297287cfc2e6a0ae104f0824443c6a0a6b0fa685cac10621ee3066d833e4118a1e2505b254b96185a0aa30a9a90b14d58a16ad04418288c132615930f3192b14139558e5860082ffc7e2617350f9f955143ed608eb0f15834ac17d6081b046d9d594174a63650420832a446060ce134f487892c6cb0c010540833042c220d09051288022eacb0c0105b285d143bd27004bcb2c30b4154616a305ff82fc43dc216890ac4876243e7e17790f49833bc3dc60b1515568750c13c62a3314d68b0bc2fca0b4d13de50996145a16a305ff878f42dfe08b52a32c9dc43df9646585ff85ffc3f56176b0ef587fac19361f9b0bad854ec2b761d7b0afd8201cb74a16ff0bbf8314c116a2d28add2c2ffc2ffe43250b7887bc4ab4a4aa50fbf8a8343cf608ab0f958bcdaab4b0a2d0b51824a48532162b049587cac2b121d890f15834ac11561d870643879ec7202156d05b282a742d3a0b450f4987b8a954b0bff3052857d412221ee1049a822d43e7e090f044f87d7c2cfe0aff0fd7830fcd14b0bff04029c296cc8a50a5ba62826dac14b0bff048885a243dc208b50ed887cfc121e089f0faf859fc15fe1faf061f826dc3ff21e0d384250c9617fe17ff2122857fc121e089f064f87d7c2cfe1e7f057f87dfca98a0c3f2b12857d4824b0bff0f0682834136e5e8504df5d89612a20bb0ab12c2a8c17fe16c304ee82874c78a16a5040282fe42c0a1faf0677826dc145209510ea28958c2b9e1eb105d8824d42e6a1dcd068687cfc16ca09bf058a859e417ca179504dc833cc12060b8304a98f6f413c616cb0f318590c178563c5860082ffc9d8a09b712b185cd43e7e664505d8876c41982160904a8832a4dc8a1fc10f4c824ac998a0d2b0b2c88db29d8b74c5049a82442ad8b15830f0959b161446159329625eb166a0e1f0329625ab163b164ac5852985dccd10952c585518f6f49c0142c58b658254c19e66884b662c78ac110d4cc5a31c83002e98b2aad34425531618020a2d05ff82fc42dd61eeb0f15834ac14b6092b053d855b42d3a0c3f0ffa97514136e16052da28e81af68b1e4316bb56d1617fe0ae1384287cfae68b0bff0f12833bc1226488534425751617fe25630b9a87cfcaa8b0c0105ff9b914cc8a080505fc87ebc19de0929042087f0446065e458f9c87ac2dc8b0c0105d8876c419825ae0b322c2ffc1a1a2fbb04df56916180208410b08833042f8a6245861887ac2848b16a30bff87b74541a0c7b053d879ec3c560d2b0455876ac3ad6159b0f7587c6c190e1f2b1c8096784f70a0bf104c6856342f7e08b50be65ee1619e263850ba287a6416ca165905f458e162ffe1de9048887cd4116a1f7d05bf8203c3c3e095f05df85f7c3a7e6e850afa87834141a0ab70b5f97a162aa20bb0b742c30042d4617ff3c4282adcf90a0ca90540833042c2267f905d282894990a1ee2be42c3004125209511de25321618020ca9066083424a6520bb0bc42c5814e109588596bb9a21612422a1ea442db86415457085858a87f946cf960858aa885c32810b17d113935fc16541a087b053d879ec14560d2b045585d6c3dd61f2b05b2875147e6d73058b1c9cfe411fa1f7d150685b7410f60c7b053d879ec14561e2b0695822ac100a176b0ff58586c1936165b0bad876ac3ad6159b0f7587c6c3e560b6520449b0142e8a0bf13902c300411c216e1042082fa42c521698b602c30042ffe0cc50ef485dc42c1267f9055b9001411d27005865485d6415021610a002c30042ffe0ce904108584417525eb90fb759fe618021eb10fe0858442eb20ba906185cfe6100a63f8a9fcc2ca455d963f9860085ffc2d866e79055b87a84b6f27c592f7c82d942eb608db3e4c828ac1a560b2906158246c97b20840af7cc3004145a62f90f7485ba417da0b29397c828ac2cb615fb371c5cbe618020c2b157658be618020a2d0b0d8786c12360d1b0515878ac1a56172b0615856ac15561e5b05fd833ac198a17710b0487ac43f8208410b0882ca43cfa0ac10ef685bf2b6f35ab906009ece416ca174524bc8586c1a360a2b0b95830ac15d60ceb0b9d82fc42d121eb11c49876c292f30c01051687ba42dd277390b148e204bcb16e79851685ffcff721621204482a8418561f2b0515822ac2c36165b0bad857ec3cf60b65303c9c1e42ada087d0b7e8226415d238810fb794ce4e67170798f14822f4f2b16079866285fc4dd117fb98bff92ae4b5725eb90fb79aee4db720b650bad8cff411b56bb98f3e82ea42dd2161b051582c6c13361de90bac5b6e618024eb90f7485ba4165208690420830ac2c560a2b0f158596c3b560cc50bb885842bd73533904909cce29d731e1b0f158796c198a17f104909ba22b5731e29045e9cd6295730c0105169f164f6720b650ba29c2e410fa156d043d879ec145608ab0b0d87cac3dd221030b745c2e6180277390f748586c14560c2b05758dcdc17e17739b92c82264145615fb0b7e5ece62eb608db3e4c828acf4b17339b48c9ba22a6730aa3066987b4c14a615530ec58272c3d965a18aa9cc3004145a4a3905158586c2cb6175b0afd87ba42dd20b65059482fb4dc730cc50b7e85dc43cfa0821231cc21042c22162b0f15876aa94730c010516830ac2b561d9b062d830e4e7b20b2905f6821048fb216fd241c82d94b7b208daa41cd9f643c360d1b0f1585cac3cb60ceb066285dc42fe21609386c59f6697b20c00a3ecc300417f65bd986958246c97b308210b745cf6618020c2d051685ffcf9321ee905b28786c12360d1b0f15834ac2e560aab0f2d82fec19d60cc50bb885fc42c121d61386c85bf43bda0ac104208208419c21fc10bbc878bc3d621f6f046c82adc13f216c525ac85ab43c3a0d1d0b0e821643b661e530ab98274418f170d98600830b42d4617ff0f3e85c4c2c2208210fe082be43d621f6f055b827e4705a4b5984909de22e6b31ee90b0d8786c12360a2b0f15834ac16360a9b05fd9f962cab31e7d05f485a62f2b3) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd1b150687ba42dd25d2d8b149b4b63c524998a696c5dcc14a61d8b04e5914b6e69216acbc96c5dac11d60a2b0695821ec17f62a0d0b7e504b6162a33acbf16d82243ee55e2d8fff8201417f216050b338799c174e40850af08aa9ad45b0a2d0b5185c4c2b3a1d7cb116c300410821e69232c858aad85b0b292616c7ea42ad9742d845a85f647b6d642d8ae49a21440f61768ac16cc34c16c9682d85418288a905b0bff0bff857fc121e089f064f87d7c2cfe1e7f36e65df3610020c2d05ff85ffc8dea0b493246857fc113e0c9f0faf859fc3cfe0aff36e6c5bfc3efe7935049a85cd4c06a1f3f2bc6935348a9a0ba50b6183004145a16a30eaa9fe3414560c2b0ad582bac1636099b0ecd8316c12b6087b0f8382fc42ada0a9d0b4e8267419d21e1b048d8346c3c560d2b0b9582fac15360cfb06038261c11b60ceb375a82fa42c221fc1064c85af4869a0cf90412830e440121ee30684822e43c25434d85ff833bc17f2734525da53536720208530f83828acff19454d8b61828b417fe7f8d0515830ac2b56156b057582c6c1336087b0f8382fc42ada0a1d054e8267419d21e1b048d8346c3c560d2b0b9582fac15360cfb06038261c11b60ceb375a82d9417d21d450b0499fe43f5e09b7040294b92ff1b0a2d0b0d875ec19d2099d04ee55e36145a638d0ab68267419d22db70b0d52e362d461ee31fe087a4ac71b0a2d043d831ec14f6167b0515878ac1a56172b0b0d85d6c2b761d7b050d8296c3df61d87064385e6c19d2390104ce827742dc2157d0b5185a2411c215890ec4879a416ca548d0f718584c168a0bcd061c8248c11f1548d8ba187a4ac91b1edd046e95c34911a688dbd8696f52911b17ff049a822d43e6a177f0f138755c12be17df250692c32ae1b17ff0bdf822d4da697b0d8bff85dfc116a7d34a586c5ffc541a087b063d829ec14561e2b069585dac3fd6161b064d8596c2eb61dab0eb58566c3dd61f1b0643833a4720259e105f88bb04116a1f7d047e82dfc11fe1e1f05df993d2941b17ff0b7887bc42ee251f50bbf9925410f60c7b053d859ec3cf60a2b0f15834ac2e5608ab0fd58586c1936165b0bad8286c14b61e070f8d8321c2f361f2b06748e404c7ea0910a5fac5a8c3aaa0a130f5e58fd62d4608fd0470856242d1216e1390282d94fe0a1e69061c8331411f2096306615c7d63e6a0910a8fac22d418a633fb2f7a5fbd63dc2173eaf7ac988c2fba0b1f05af821fc822a1eb6a37ad30d4e66a093533ba821ec3cf60a2b04558586c3e564cf506745b3d6a06a0c00a67ac300410423a06aa7ac2fc4c9eb0c010b5185ffcc31208210b0882ea412b21f6f05b282fe43a8a08c50ed787b8c12266c04b3bac3004145a0bff2c0a992542e6a08b50b61857fc121e089f064f87d7c2cfe0aff0b7f87cfc2ada0a1d054e85a74133a0ce90b0d8786c12360d1b0515878ac1a56172b0615856ac15d60b1b04cd87c1c2b0e0beb054d833ec180e0987046d82eec19d639013b5a97ad417d20d2f385a82fc42fe216110fe094ed4ef6a0c450ba28573c11b21718bbdac2ffc193215cf046c85c642e4a74c525dac26dccc8a1db0a9dac30b42ffe08b3055985acc3d660a530f298254c2aa61d8b05258562c17e616ad0ff2833b413aa1f03068182132bd6b16e1375ac2fc4f56a0c00bb5ac3004e16a0bf1245a9ead619c20841315a85d1416ca1659064c58ad62d461d550ef485af42eb20ba5051287b8c40121e13068487d4411a21f82a45ac2fa48e6970b58b5182ffc2b121d8905b287a4c3dc60b450b0987ebcd14a0bcca39ac2ffc17e209610ae785d141931733597d182ffcf26a16ff3e9ac314c4ee22d28b69ac2ffc3cfe58150629821ec48ee6834bc9ac28b453020a2b043d855b4133a36f4b09ac30b4154636650bd8830b4154617ff0b5685f9419da0d030f8187b543cc6084d0ee28264c3fe21da4be1ac22cc7f221798b61ac250c18454c35bfea980d4107e2ec13c1a510d61a060a22bc1ac2ffc541a0c3eb41ac5a8c131a158d0be6540d610421610b01ac2ffc116a0c3ebfeac5ffc2fbd5fd5851685a8c3d9208e9274a858f485aa08fd2deacbb0454196bd584598332c2e320ca5061158f563b160c15256a5f7562f620aa3064687a34116e16d520ea857ca8bab17b1055182614170a174f0f1b82c64196641d58b2987dccd1095ed58400830b43eca08e5067285e544b4217d4bd6ac27cc3d166ad584268275295ab0c2d0b56910543e067d88a16ac2ffc2ffe15ff045382b5c121e089f064f87d7c2cfe1e7f057f87dfca32a0c3f05ff92654c72a1f3f0a9a85a8c17fe1d550b619f9541456176b0bad856ec3af608fb04ee82af42d7a0a1d04b18284c18260a2905b287ebc2b12080505ff94b94136e66453722894bc17997e55851685a8c17fe1d55061582bac3b360c5b065d821ec3e0e15870ab682874153a169d3bca87ebc187208053cb29ce542ee209b72aa2999143ed608eb0f15834ac19f60bbb055e8258c18264f95856682f32ef2b0bff0eaa828a42d7a0cfb0f1587dacaa8a6114b9cac2ffca5ca1faeb1cac30043aaa173505708a60414560c2b0420824442c52086b0b5e878ac19f5499585ff87fd4187d51958eaa8e4043f261f07055e828ac11f54e95b232828ac185615ab0ab582bac1636099b0ecd8316c12b61ddb0fed821ec3e0e15871c8096054d12a649585ff85ffc2efe2a0d0fbf5a25618020a2d05ff9c05412520841057082384d82a090f044f8327c3ebe167f057f85bfc3e7e0bf10ab68751419ba169d061f854d4e22a15f50f0682834824a09b704df87dac12a20a4d12655c45617fe7e15308ac26dc822b16053a625f856aa8a09510fb5823ac3c560d2b05f58216c180e08db068482d9440120a4d0b268209417065c15851c826e2d82b0a2d0b518a834116a1e3d2a3251056185a7ac50b565605617fe0a7f1506879fae02b0a2d05ff8755484ca2a0d0ab6857fc114e0ad704878227c193e1f5f0b3f879fc15fe1faf050e82a742d3a1e9d061c85554187e) (ReplayFast.packedGroup 6 0x1ecb06115da0e3ffe0ce7043383214120a0ba70f3392a0e2f621d4304e882484c90650ed049882dc42b4a748384e988fac184564838f6994ce42aa61ecb1d325a20e16822b7705695c20e2b7647bd0bdd5820e17fe1fff21ee988f419ce15e70fb38314c119a0b353a818281468da086731818e85c174d63038fff877e43ff21e670b3387f149f7975038fff9ebf43eb20c651a3687b642bb20a67063390bf4fc0561038f71859f497197e038bb587e6c3e7615bb0fe685f342d120d210fff87554c8060ba7068687ac42a9a08e70f488278c17ca35db04b085724168164038fff95f74edfa08e70fda821d4555a4ffd1d32857242d96176904a9874ca9ffb17b1055187ffcc51216670edc87b242ed21e330499854cc3a660a530b298794c12a609d30b798762c139615f304c58312c16e616cb397e82dc412aa1e6304b0822543c8a0b3d309a5dbf617ca179104b085724576d7afd8fff973f4174e4afd8ac498bf2e5fb0d210ff283152c5fb3707217ec28ac18822586ae7ec28c42b120c01051685a8c3ffe1d553f5e93ef410ce0b2138be828ac1956175b0f9d856ec11f615fb05b287f342f9a0b450aa2855342f6a08753cbe831f42cfa1ee30643834ac12560a7b0ab6877841082172905605e5f6145a09fd0f7e82bb497e9717d860085a8c3ffe1d5504ed8776c3fb6087b0f838561c2aaa17e1053399f743cce25870540909f4168a407ca13ec5a8c16ca08db066d82b6c1a56172b045582cec160e17fb0fdd8fccc3f9a17cd3bee901f63dc6167d3c1e826543c694fbdb9de82d942eb60cdb23dec28ac2e56087b0f8385fec6fcd73bd85a2855148b7a0a2b047d857ecba7a167d04fe87bf42dba4bf4a2dec21ec3e0e2a0d131d82fec1a562587048d824a43dd17ebd8b5187ffc2cce513d04339c2f41456087b0f838a8344c761dfb05fd85fec3c560d2b0b958796c12360cdb0bdd85ba43dd20b650be68584cd17b0cc5380e9b4b2e17b16a30eaa832ac2c36165b0bad87cec2b7615fb05b287f342f9a16130aa6833142f6a08750bf0974f42cfa1de12a9e574f62d461ee31b359d4f674ee0c86aa9ec27f43dfa08dd0b6e8226415820ce91c40988b2a27b1fff05908aab4fc7b6e3d0bf08299adc7b0cd9344282e4417923ef70bb487aa412664d890b2987d5416a670e8b11edd0b4a7b9423d8b70830baf87b2aad344282e4460ee0bc91f7b87d543d524d88bc1ec230c10fa4b8cb41ec2434907b4ced0fe65c0f6145a0c1b0ecd8316c18721779047c85e742cd177dd862687c32afbb0b2133eeda3a48fbb1e330e998294c12a609d30b6995462a7bb0bff31eec7b843e7d43dd85ff87ffc2baa1535300e859fc2bce5cdd0ab28e4043e0e0c870515834ac2ed6161b0495829ec8dba66dd392e85814c83a09b6b36ec2ffcb5b946dd85ff9cb74b5bb4add28525ab7612524298a56ed9914c83972dd85ff8281417f2154f12fe833bab9bb17b1055185a8c17fe4b9d3d2e96974140a346d0aa782fe4100a1605067787ebc136e1fc52f2e83434e53209bf0ae79c57417ca0b65151982d142ee61f730f718294c2ca6091304e98272c2be61e6305b882cf48931795d8f7485ba41a5209291c405c5762eb67c990515824a418564298af2ec7c1c190e0a2b06958586c12560a7b12fe5e976e4ba5a5d85ff9c292d4bb0b65051585d6ae4bb0c2d055182ffc2d4a092505028d1b42a9e5d9d0eb685814136e0d0d04df82f945466177306798294c12a61d8b04e5820ac2d9616ad04a182f0c16061e630ade82d3416254b9da08e8762417fe4f1d36ce87f14b0395d9dafea920b2db3b0bff308a85a2418020a2d0eaa876c42ed61f6b0475833ac14561e2b069585cac18560c3b043d85bec3e0e158705558796c127608bb046d82eecb83a0d1b0fbd82d94179a154d047085b8410820b512f8e90274971a169d05ee857742c461615294450276145a0a9d0abe57c76e03a393d067453c7617fe1f591a3685b64803a0d2f04db98c742bf20cef0be892472c63b0bff228e828ac2ed61db10be8833bc2d52772d133b5147618020c2b248e82f44740d491d8ed8823ac3c220d2b2fb650476bc3a481d1a365787617fe412d050282fe42c0a154f0677826dcc83a176b0675828ac2e560c2b210ec21ec1a3625fcae0edafb42d456c1db4429ab14858a77acaa0ec78a42ad9641d85ff876c42fa2581d867782fe48259481d85028e93ae03b09290b1483312c03b0c5322b6500762f620b2106029a2142ee60cf305298254c13a616d32df6da46416e16bed846d82eec16ca161305e658fb6a7f20c00a1f6c3004145a16a3066682e247f820b65050985bf43b3a156d0ebe82ca42f520840a8f6c30042d461d550ed882ec43d120bd1042082d4419821ee90f0d8246c3c560d2b045d8236c17760b65101982f32b9db58ad0be8876c299db15bb05dd85eecc9db0a2b069585cac10f61f07058385fec7e6550ed8efc9a462c1db0c2d31c483364cf595f6d85dd87f32dedb21a114c0828ac10f63e03048d8346c1a56172b05fd85c1c7e65536d8fd5831ac2cd60a2b0695822ac10f61f07058387fec7e65456d840085ec415461fff3fd6832343d1a0ce7045a85f6480da08b70b029a2143ee60cf305798594c12a615530af985b4c16660921048888c4c189e1fe5066a9d1b612821e410bb4911b63d4a1530bc36c20043e2a17d504e087b0416d2606d8f52824c280db3f131b195feb6f75a412cafd6c2d9410b61e2b0fad5deb6910a72193da259eb62ed21fc90b565eeb62d4a09250fff8281417f216051a369bab49d5a1e67043382e9cb15a17d10ed887ac41a1a7f2d0f488239c3ee60be505c682c0c2ca60b0b05da5bab68d5a4ead845a99ab44c461fd6b356cb44c6c6546ad855187ffc3cce086705d385f44b15a7f2d0bb98294cbc5a09cb04158299c3cc6164305a682ef4162558ad8bb5833ac915b0a2b0b95830ac10f60d1b18b35fcb63ffe1db106868e8cc11cd772d85798554c1a420b3305b45ecb62ed60ceb051585cac10f6))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4db3b2d9916cc749e179eb2d9ce93c3ded45b38fff942cce3661f6724d9c54d4e16571b385ff85ffcfe663a4f065f874fc3e7e0c2f38a99ea4cdd2652b3255985cdab5670b090bb89c88a956717b1292496fb2a56752d10686878fc555a0be5062a822542b9217690f19874cc14a609530ec585b2c882970b3aa498a87aa16715992f9993cccfe673a4f062b57cce3ffe3a4f0fb353cce17fe0ce10b70940cc560259e105b282d642f8a49530a9a9514cf2a6783313b89d4cce2a60ceeba99c5a8c2ffe2d290f7e827f48aa66f13049e8558c16c609e3138f8bb04ef267633190f87dbaec6767d106868ee9478f60cbb055d85aec3d760a2b0f15834ac2e56176b0fcd858ac17360b6b05d59691414721eb8bc19c33ecb0671e2b0435824429067153f040f82fc2a06716a305ff85ffceba60cbf0a9f8207c3a7e173f0f9f9254c2f8a0b650bad87d6c19b651530515878ac2e561f07067d85fecc5a575d38b5182ffc2ffe15352a2990b4c2f8a0b650bad87d6c19b60a2b0f1585cac18561f07067d85fec70120cb7049b82adc3b6e1eb704db9454cc5a75e8922a950b4e2d4679531c04832841856092b0595828ac1a56172b0ff587e6c2eb608fb0afd8321c2f3659e105b282d64144a4d530ab18758c13c60a392ea987bf4127a1f3d378989c7c3e521eb93bc95754e17fe321f06775354e2d460bff22a9877fc6001455396949654af2a771530b1b5654e145a1d55157c5254e3ade7153ba899a862a2a7175b0fad828ac3c560c2b057582facf7260bf0ab29c28b4197a1efd0afe82a7484a616110ebe85eac115609faa129c2d643cb20b650f4c87d6ce8a71e2b054d5514e2a6a642cb229c30b4d29262890f19874ccb982099305298254c11061d8b0b6585ab414860c22bbc9c5abc165e1535190f51e4e118a7b938b2692e4ab7271efd054e857f297270c010ae082104c7271741068450e4e2d460acd0f719b31415754d93860085a8c3dfa17e3060985704105a1da10f8685d0411821574b0c9c5ec4f526524905b89ba4e13a61dd305298794c3c66178b30765ea4e19a616d305298254c3b161d33307658a4e2eb608fb0afd82d942e8a16353cbe5d24ea7c65a12aa49c2bcc2b921553059985da2b1270c0106209024c145616ab0ae08568281270c0106158570410816f13851685a8c3aaa37c4ab89d044cfa261d890fff82fe4140a1e67043387f149a2632d71b835f44eb42608cd257e5b44eea2668e8a689d7f8c180175138551878cc3a660a5304a98762c139616cb390c8798c3c862e76a089c5624efc57e1385ff87ffc72020c5306438579c136e0d2b04958e022b42716a305ff87554f7c6601305c49404c70120c2b051587cec2b7615fb0fe685f341a1a154d0eb18b664cc8a1f3ea809c7ffcffc560138fff9df8cffc75be30fb357f8e114216a1042053f8e161a483cbbf1ce02418560a2b0ec48dc1af7c717372df1c54d44d3d6be3868287c14190a347ea9f1c7ffc14626523277199b8c3df27ee322f187d9aabc7165305695978e3f121530a2f1c5b84185e49e3306187e3a93c757dd066c875bc3c0a7c3d0b575fb8e3dc253833b415bb8e145616aaa771c2ffc3ffe0c533a9159b8eda461d890fff94d8c3f4a0c651a3685f643db20bd9060287d9c14ce57dd0f33830042d461d550ae085a24174216ab0f55826ac14561e2b06958961ce07a085b045d82eec2e821f410edc87f342f9a1fe30fda85532a6c71fff0ac49758cfdea09e6aeb1c30042d461fff0ae085a249b461ee10bf08299cd8c6086705d083014afba16ab0f55826ac3cce0a2b0f15834ac3e0e703d067d8236c17760bfb05b285f342c2615450f71859f4f2f96c63b84185f34c8c60a2b2ed15918e18020a2d0b518755413b61ddb0fed821ec3e0e25870aaa8a8343e82263b05fd85fec1a56172b048d8336c15d20b650b0987b8c2cfa1e350fce82652bb4716ab0620826829b470c2d051685a8c3ffe1f673b91828ac2d56165b0bad856ec2bf60b650be6876342c261605279190224fa46092b0f95827f42bfa0d2b0455824f4190e1e7b0f71888cc10fa15450ab682b3c3ada1fe504b08d9f4112a16ad0ec585e2c14a61e5304f987bcc12aa1ed4a791c31043b4177238600830ac740d67238b3e87b8a8e471e7b131d5ec8e2d461d550bad87cec2bf60b650aa68284c2bf97d23a0448dc0454196d2385ff87ffcea4763dd0af35548e3b1616acb291c5ec42a6a68850bb9833cc14a6095304e985b4c16e21f890b028e5f2dc470c2b0515857ec5a526f08b311c30b415461d3d059e9a2149a5a2d76b911c5a8c17fe1fff0eaa99f0c10fe16ff0eb18279c18a608b50bec8b4a4fdea1dfb0bfd8cf043c56172b045d85eec3f9a17cd0aa683434f10a1eb6b3e1c7ffcc1061ef905328799481860935346198b0cf3865783326182414cb8608b525218799acb870bff2521833baf3870bff0fff9070cc9860c8504db822d4174d41c385ff91b0c116a09b7068287c1419de52c30fd751b0e3ffe0ba7068287c143cce16672961c3484623d62c385ff87ffc998615e7059a87d9a99870bff045a85cd43e7d64c385ff87ffc10ce08b50aa75a30e17fe1fff0b3f822d419cd60c3b8429fe0a818717b1055199e0ce4860a8d0b4687a342f46093f0a9a9b50c190a0905045b85dbc162a09d1067a92b143e156d4386279550ca30608b6aaa1c2ffc3ffe0b21344285dcc19e60af305298254c2aa61f530bf98762c2e9616d30599983b4f0da17610bea820d42e2a1fbca521c54d4d839724395569510cd8865c4306429d10ab88751830feb5b10e12d251833a21ce93c2e6d54438fff9c2143ece7f830fc782c84bb061d6f0f0285abcdc7a423cbfc1c241495061d6eb7c1c56442c614f83854285a143fad57838a9a90072cf071fff0f708339ced06096924c182c84a7071fff15569e60c3cce5d83b0c18750c13a209310ad29d20caa31458391f58274af3071fff0f029f8f42ccd49838fff82e9ca3071f0535185860e3da653390aa98264c3c86) (ReplayFast.packedGroup 6 0xa5304e982dc43fca15410bc4854c415a616530af982c2c131609d50eda82132e4b7080106698332c3f8615a52e2dc55042a616c5b8f298774cf915745ba1628208aa8b708010616824b41a5a439b0ff7824fcfd360a5d0ff28550418aa171d39cd8294c13a609cb19c09012c2f121ecb0a988554c3da5739b86698332c4c2e1530a1cdc20042f620aa30a9a9ba6c130a0b85052e9a2143ee60cf30aa08594c12a60cb30b699066e88da0d18bf4dc20048d3617b0b74dc20042f620a5d36759a2148d37177306798550414a6095304e985b4cc3d5629b855182ffc2ffe164f0ea382d3c122e094f0aa78563c149e64c30fc78313c191e098f0f0b8793c3a9e0c530a9a825843fca4d1b052e85c54858a6885331189b342ee60a5304e59012c14861e630af19eeca9a3717b1061682a8c2d465deb280d9c06c127a0b3d0e9e9988c2d5a0c5d0ec585e2c2bfa0a530f29857ec3bf61d530ee98772c14561e2b05a082dc43cc60aeb0f838261c1722179105848244c3dc6168f042782fc42c9a08c52b625c06ee9d6401aa80dc2644d1066918a00dc30b42ffe73eb0b5682574858a6885336287dcc1a0616530af98262cd5a973eb8bff8762cae320a5304a29eb52bbd708010bd8830b42a820c290b568762c2f160a530f298334c3ba6691930f5c54c42f120b70bf75c5cdc186e1fd7041b82d7411b20a05370551bae15b25a6abd75c5ec4154615d30659857cc12321fe505c282754191a0b70b675c24fc2a6a7dd4ba75c30b4c1d6095d0b568762cae320a5304528334c2f221530b075dab1495a940ebadc9828b2fed7164d12cf57dae145a099d0ece827f2eed71e2b042d55dae169a1e62b3b5c575417fe17ff0fff825842b9217690f19824cc2a660a530b298794c13a616f30af98262c181609550e9a9a46492d708010bd885ffc16e217890a98875042f220ad5066a82cf41099666b8b698254c3a664a18ad35c20042f620c2d25e585754cf560881064082c442e2216710f3885d5c3dae1e31066985b4c3da60a5304a98554c3b161d33067987b2c16d243190b5687c74e29567ab840085ec4185a412b0fb28239419ca0aad0f778317c3abe0cdf0580878b4165a0c550bb987dcc11e60cf305798294c2ca61e5304a98554c13a60c3304d985d2c13960cb30af98232c16e616d30b6582ccc16d2176934a4992ac3fd208190f6a9492416e21f893a65592ae2f620bff3b95964ac2ac20c1905b885e24865609310bde87c242da208893c955dcae2f620aa3059e828643cc6432b05b887e242a621d9105419d802865717b1055185e24178a09310ed285b443e120d133c95c7e643b51592b8bd883464114a1e45049887b4416e1412b840085ec4185a77cb2a1582d243e9215770efb85da43c6609330e998294c2ca6095304e9832cc2da67c8b0ab0879142c31542b861682a8cbf9609610ae485da4126616530659824643fba5e4abfe5c7efcbc955fcb861682a8c147a5e4abbe5c30b415460bfd0bfe857242ed223cd0e9952f2ea7965453045f54f2ec19669cb32e582ccc2aa60af32ae59d72e2a6a2376aae5c5bdc919565cb8400830b416d2174934655a72e100217b1061687d9411ca0ce50f778317c173e0c550a9a85dcc3ee60cf305298594c12a609d30bf9857cc2da654cb05b8855843f120cd53a65c30242a6154cb8bd885e2412621f09064485f52d19749b32465c7fbc167e093f38055832e100217b106168220419020b110b8885d5c10ae1e310a9a8334c2da60a5304a98762c3a660cf305b490c6414aa089d0b565d52e100216012f255952e162a0a54a2a5c776c3fb61f070aaa8a5029297090d3ac55c52e80960c2304e58564c14a6658aaf25db82ca5165b0b0ff28348412c215c9062a85da43c66093305298594c2de60b530af98262c1896544b05a05d12e2e3a404aaa25c5ec4185a0aa33025832343d1a1ed50e9e822542d59604b84aa97e2a80970aa3176b8308abf1717b1061682a8c2ffe0895264585ab43a7a0ced0f6a830243bc6084ca9c5c56ec2f760a2b0b95821ec3e0e17fb39455d62ea81608cd341e5962e185a1e330fa58332cd292431905b485ab4113a1f1d062a8208c17ca0a82a745c300418561f070488831ac1a5608eb1f418a772951753e339115ca2e5dca263aa945c2bcc2aa60b3339855f22ea4920b70ae45c5e243f120b70a645c30b41a4209610ae4831542ed208950f19824cc2d5a0a530b29874f42de60b530af98312c19da095505a087ad43da97b0ba98596c2e3b160a530f199cc2e1a424a18a985c30b43fca0d2104b08572418aa1769044a878cc12661d330b568294c2ca609530e9e8272c196616cb0b8c8251462c96e0b8690926ca9c1716a30add876ec2f761fbb0515878ac2e5608ab057587c1c19f617fb056d82fc43dc645530ea288ed2a8174ced22f9820b4149a0bf0ac05d53cce0165be305675c02e17fe17ff0fff82b6493660827062b87bdc2f3e0cbf0a9f8207c3a7e173f0fb387cfc2a9217d906299ddcc10ca5f7332f985cdc92a60bb92959597cef8e65ef2a2f9c2bac3dd615eb0515834ac115615fb0683829ec2d0e3f32af79c5a8c99e616af0ea282d1490660aeb0af5828ac115608fb0afd85a1c8aa61ee30f3e830bcd9e77a933fb9533cebb660aa2ba79c7c742d5954f38bff9a3cc15b249b33161874fad1e70bff0bff87ffc3d9e0c67045a8573afee76e93255957dce161217713a49988f2eee70c0105ff85ffc3ffe166133d9931cc15b249b3062b87bdc2f3e0cbf0a9f8207c3a7e173f0fb387cfcb8e67c730eb782c1499da527305b285624104a4e7304869dbf43c7d4e738b5187f34105a20090695829ec160e2ee5065187f8c872552738bad8236cc9da0cdabe39d1f74d4315c738b9b82c34a9614c7385ff85ffc3ffe08cf043b87b3c18ce15cf05e782b3c2a6a5fb3041b82c34cfa15fb3abc19a21419e609530b6994922cf675bb323d9ce93c159d7bb38ef18288ab7670ad926d98e93c1546495338a9878142d5e5db3b14487a8cc8a5)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1530b2f3c23647e5232c5068c5679e3f8617750eda5279e14a60cd30bc8878c2c3cf0825065e87b8afdcf0a0b23738782addcf0c2d0f0e824742de956e78ec585e2c8dcf0a530f298334c3ba6716704985cb9e167a0be2a973c30b415460bff0bff87ffc195a1dfd05fe85ff410060863063182a9c3d4e15d70f8787a7c2dbe1d7f04ff857fc11fe1de70629855242fb208b5051f98d9c2b6e536705ae8753aa6cf1ea119fd58d9e146216053f335f59e8112092b0f95834ac11565567864391c8acacf17b138b3854c4126215910b6882dc2e2cf5c8b0bd85459e150a6e2320449bdb2fccf0b5d0ea79e19c10de17052ac392e1c13fa446713119022412561f2b0695822ac190e1e7b131d9869c2d467299065e82a4c3dc544678b108988af0cf092138335619eab0e09fd0b3e8d9aae0cf0b9133d382b4c3da616530aa9831cc3d961539065287f0acf4f17b10a989a4642f1215a505b89160cbc7553a78ac882dc2c74f1fab0435829ac2cd60a2b0f1585cac11560aeb065d833ec2f761ffb05f88293478f617ccb0d3c2ffc2ffe1fff27e394a9c15fe0b7f0f738273c116a17d904b09571c3c9e72a785ae91baaa54f0bff0fff9e29c2bfe1de7045f8773c2fb215352b9391e1a894f1fe53ded5e29e17fe1fff3d93824d42a6a0acf0fb387cfc2fb2572704b09571c8dd66fc6ab93c2d74df8e096127635ec9e100217b1249382d74eb8e346d37e38762c2f1655c705298794cf04e0cd30ee98798412c21e410ba7987aa924f0bff0bff87ffcf44e1e1f044f8259c2e9e08b50bec82584ab8e46eb04c75e89e100217b12c13825a468da55c73c139a2142ee60cf305298254c13a616d3348c87904c3d5782784b085b3ab04f17b105519bf1cb0160a8d0f46829c42f465543049f5bf1e68da629aa7e3c20042f620c2d058885c442eae1ed7042b878c42a6a0cd30b698294c12a61d8b067999da4eb8f282506165571e9d8e1dcf0ba78273c2d9e0acf0a9a87f94e10a0c2d04ae829742d5a6b7b0ec553b1e185a0aa32f7d87f74127a0b3d0e9e9d11c17fe17ff0fff9c31c3d4e15d70f8785b7c2bfe08ff0ef3822fc18a608b50a9a91e1c18ba4b86b863c2ffc2ffe1fff2e239751c2d8e169705bb827bc3c3e0b1f044f85a7c12ce08b50629820a42e5e170525c39f48c4c455d478fff87f94f28e6885052e9d91c19ce5deabca3c5ec415461f7306798594c12a615f30b699a464fd360c8d0f4683352ec8f0bff0bff8317414ba5deb0b138255c2fee165f05df859fcd1860c5325c35711e17fe17ff0fff9611ae88f0bff0bff87ffcd40e4d872c23c24d42a6a0827065f874fc18ae173f0fb387bdc2f3e1f3f062992e1ccf0f7d232dea51e1e185a0aa305fe85ff4e8b54b878afe857ec3ff60a2b0455830ac2cd66d87a044824429b0f1fe5280d9461aab0f15fb05fd9161e14560d2b0615821ec123640891f015461e2f620c2d055194a1cea0e0c8d0f468335413e615f305298594c3b161f730b5682974d1095287861682a8c17fe17ff0fff877f417fa17fd040187a9c2bae1f0f0b6f827fc2bfe08ff0ef39d16c18a608b5062e857f42bf60bfb0515834ac1856087b048d902247c0617050437829141722093905a0859cc12a61752ba83c30b41546610705298762c139616ad0f318297414865884b083c5ec4185a0cd30bb99a21414ba16ad362d85e2acc0f0bff0fff85e1c116a0ca6b503c5ec4185a0aa305ff85ffc3ffe098505c285b1c2d2e0b7704f78787c163e089f054f85a7c12ce1fef045a8314c2a6a1fe52afd8317414ba15fd0b56857ec17f61d8b0515834ac14a60c2b043d8246c3aa6408905a08f80c172217050b97557ee2caa42c50fb98594c16a60cb3046582d042c32179105c882694d0595efb8bd8830b415466c3b367d82614170a0d1f054f87fbc1632153504599175414a6095d052e9548ad9f70c2d0551958ece6f60c3d051e8298c167e15353dbd822cc196616b30f598294c2ca609530aa98274c15a6158b05f9925aaf6f70b190f9282462d6f70a530bb99ef6ae6f717b1061682a8c3fca7cbb3cbd832343d1a097f367587b5412ba435abcbdc2a8cb0f6447b04d1822fc2a6a4a7b3e3d8334c15a61ed305298594c2aa61733065987b2ce6320ca52f1d529ee2f1215a50f52978ec5d9a7aeabe3dc5ec42a621791323d8294c13a67c8ab23dc5ffcf5a9447b86168c094e775587b8bd885ffc3b16178b05298794c3aa608b304f987a2c3ba61f330f7982d0416e273190bc895aec128a6ad4b9ddd86ec14a60cd3045985dcc19960c550b2a854d48b7608a5344c516ee1262524919c082f4c2aa60bcb0fba9012ac37717b104e985ccc2de663d505b89c06cad7717ff0a9a9492412aa0ad30b29832cc2be6098b398c92cec3da97cbb8bd8830b42ffe0d2d052e9b3acd2760a5304e985ccc2de609cb05b89ccec2a6a0955292482b4c2ca60b530659857cc13160b41398c87b542f224b3b84a282132e6770aa3344290b143ee6404b0b298290c19661e6304a29cc62ca771eeb17509e4ee1a56092b20445a4ee185a17730665831542e3a6bd504d28308abc770c2d055182ff42ffa1fc2ab1dc30b415461e45211d85c64163208d9051e857a4b7b61732a11dc32cc2ca60ad3348c5b0ee2f620c2d05519276c3f62087135ed9ff6c187a0b3f0a9a87f94d2326f5b056a5ff6ebbd608bf0a9a87f94d23216d304a9833ccf7b70b150fca56f6e14a669dab5edc30b4125a0d2d052e9a76c14a609cb0ff29a4642da61ed304a98554c19e61ecb3a2583152d3b70cd3348c5276ea8b608010bd882a8cb5b6098505c285504185220c10ec58294c19a608b320cd56b6e185a0aa30bff93d6c187a0a630ad182cfc2a6a58db0529827cc3d160ad50b6a82f94109958db840085ec413a60b710ff2855042f120ad50a989bd6eabc615f2a7adc5ec4185a0aa32ead832343d1a097f049f9b3ac2a6a095d0b6a90d6e2d5a267b04f95756e100217b1061682a8c2ffe5deb05fe85ff43ffa09a3045f854d4e4b6) (ReplayFast.packedGroup 6 0x9950ed082e743e821e930bd29e83aaf9f666b33b559f3e15d61eeb0af5828ac1a5608ab0afd829ec2d0e728aa1e7d0cdc139e1e4f056c99eaa9b9f7ccf3f678bb9410f60a7b0f3d8bb0414560d2b04558326c3e361f2b2d675fb3ee9ae15fb0efd89dc414561e2b061591b3e16360a9b2d67cd9dcd59f0c010ba282b8413c2084105f49b7a2f99f0aeb0f75828ac1a5615fb053d8bb94e9ad44cfbebb8208c19961ecb05298554c13a61ed33c33821bc2e0a1e050ea79546415dd574faaa787b8c2c9a0cbd04168784c3c4616830ab6831f49a9e08413b47858a43dd14d4f853485a5410b9554f8600859f43e9a0a253d275653e18420994b4a7c30043aaa0b653527859f43e9a0a2504fe857ec145615ab0eed87f6c2aaa7a4f8f1a830843fc16a4f8600828b4a71e7cd704fe857f41456097d063e87fac2c361f9b047d8341cde261723267b879e43af216e9057487d043d920bed0654826e43d22096105a08754c16a60a530b298274c15a64ab2a9c7c3004145a16a30afd877ec17f60a2b0f15834ac12b6087b0f8382fac12361ee30b2692e4c7a1616e90f74897f410826c2d0f125da3ec7260c00ab47c7b8c2cfa1f4d0f49878d4173a0ae104ca5ca3e145a0cbd26c9903ac12fa156d05f48b8ba991f16a30fd5821ac18d60a6b0b35828ac3c560d2b0b95822ac15d60c3b043d87c1c1536093b04d582cec2f761ffb05f882ad4d352560f26c994c3e3e9a1ee2b187cebe45d822771048887eac18d60a2b069582bac921e0b3b05f887d34ac1d490f8b5182bac3e0e091105f887b8c10d6164d12cf878ac130d560f8be687f34149a1f0cbd07c28b42d4615fb0efd82fec14561e2b06958766c13b667f7316b8216c180e0b0704128224c132a0a390b9187ab42d720842b007c7d3415c279f704329e3dccfee0a2b0afd8a01acfef0c010b51830ac15d61f073e6b8210417e21ee30efd87fec2c9a1e2b045582fac2cd60d090ba082442f3ef0c010b519b88ca6da45f304208244417e217410b1a9cbdc5dca09fd0afd877ec14561e2b0f8382fac8f261ee2b97bc21ec14f60a2b0695877acc526200932f2533de3c4a0ac30ead834ac120d44f78515857eaf1ef2ee50591829ece882082cb87bc2c242ee24a8ab07bc2b64ea9540f785ff85ffc3ffe1f7f0bec85b9aeeef0bff0fff85e1c2fb20ca6bdbbc28ac18564088b5bbc762c2f160a530f298334c3ba64ab2bebbc30b41546417705fe85ff410c67977062e94b9af2ef0823066587b2c14a6155304e987b4c956541778fff9c9dc3d8e161f0ab3967842eb60a2b0615929dc2b1e6a7785ae90cda94ef4089124b5c9de2f620aa30fff9e75c8e6e0c8d054685a343d1a1da306739fd5ce0ee0b5d0627921deab0e5b36b83bd4e24dfae0c4f306b85fa4bf6f4fb73d4999cda9f6f080105ff996dc3b166ac50529878cc2ee609f30ea58332ce5fa159526db85cf4e8da1ed4a6dbc7f24b16e1ea50bb4596de185a57370529830cc3e161fe52b5b9cbf411ea0af304a18554c2d5a0b330fe497cdaad6f08010616822542d5a1fc92f9b824cc3a66165304a9857cc2d9658b70ad28308c14461f750fb6878c4f16f1e410f6a562de10020c2d0a98824c43c821f750f6a87db410455f37b076875a42ed263370ed455cde81ae673784f0858ba8e6f4fd7219b5ecde4cda16f4ad9bd9e1c8bad6b3785298254c13a616d3255958cde13a2606ca19bc30b43fca367d044a984dc14a609d30ec58272c2d5a5d97255987b4c2aa61ecb291b584de2f620c2d06698332cd232524905b88774c17a61e530aa985e2c179616ad2ecb948de886a3164b11bc5ec4d06e6919292482dc413a615d337498294c2ca61e33051997f5ad06f0cd30b699ea4c14a609530619874ccbfaf1da90eb45bf5ecf0e53d6a7ebc5ec4eb8e1d8b0bc595b9c14a61e530f688334c3ba65beca9ebc28b42d46558725c3827f48bae78a7045e832f4b3ae2622a2ebdf59ca0ad79d78b3083002b3af4089049587cac1a5608ab0643879ec58ed7ed78616879743aba16aca76bc56ec8b0e0bbaab6bc5694126166d78f698554c3d957ad7852685d1411a20d08a56bc5ccc136609e90fcc58b5e3aaa0aeb22a55f35e10f61f07131d5b35e3ffe0b5d04335d35e145a16a30afe827f4197a08bd0b3e831f4e1af1ee33a9e855b2c1af46eb0b675035e3c6660ecbfabc24fc2a6a78a70bf487f9486ae0c5d05ae9d71c189e1d8b25c38294c127a09f3046a50d5e10020c2d05ff90b14d10a1f7306798594c12a615f305a585b4c19aa08d50f2085cf42a621f6d0ad28288adcaf17f13e455395e15d61eeb0af5828ac1a5608ab0afd829ec2d0e263b3c535495e3e0e0a87051585cac1936089b11a65315ee8a61dfaba2bc30042b820c41222bc21043b426ee306155a15e105a66d10fe65c15e3f8a0bf0a82bcbb04b0cd605785519d71c19061d8b0bc58294c3ca60ccb0be58772cbb2e1fc30b218798c171a72e6a9cbc763ca6ce1536a1cbc551ca6ce0846aecbcbb5c15456d97862794d9c116d75978616822b4a5cd659784008590419065997859c821cc14e60a530f298274c3fa61ed10bd882dc412c25e16bb4bc30b417fe449706419825c14a609d305d99c59c2c620ad30b29831ccfc2e0b39041c85db4d62e0d1d0bae5125e1296154b05298254c13a616d338b3858c2c12f0c2d05ff8334c10e6094b0665858c4167215a50bb687f0c3c3a175cb58bc30b417fe0cd3056985b4c3da60a530b298254c2aa61e7306398552c3d960c83059c85db42eba1e1d063c82c943f854117a40b82442fc2f0c830a9c5785e2f1a0a08b70bc30b42c620cd305698294c2ca66c17063985db416da0b38b90bc5d741a4a7167068e8574c70ee0c78b60bc30b414161f0b0ec585ab4196a6ee6bc0bc55843f121d912ff35205e145a16a30fd5859ac145608ab39f357f9e2f1a1531050482b4cafcf16530be959f9e176617b305298794c19a61dd32af35cf9e10f61f070ffd8a9da87cf09b30ad98294c2ca60cd30ae99579ee2ce))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17ff51008593ca6ce0ab70b02b4806ffaa92018f06b880612424736d100c3005c80215c12c7f7f00615d61eeb0af5828ac1a5608ab0afd829ec2d0eb4018afe952fc13f99401b8ff901b3c8030a050bffa4004156e71ff6800858847012513f0bef874fd10031ff50a9a82d744d3dd001a03693ffb200317ff051896ffc9ffe0b090f70874fc3c4275fea7ffda3fc17e20aeb0515857ecaafe76feadffc5ffc2c4255ff0e9f9d7fc16120bf10575828ac2bf676ff04fe5d7fe2ffe65feaaffdd8fcc3fd65ff8bef82034d6ee7ed72bc15a7fe164253caa4ffc7be4e3ff17a504329af8ac3ff17ff3a6b85f7c3dc20bf10f069395aedff0bf10b7587bac2bd61e2b0695822ac3b560a7b0b4398bfe83121610a17fc7624cafe17ccae7fc28b42d466f130bf1857b415f60b8306958281ab1ff08e1176c5a3fe13fa15fb051594322a1ff0a45395f9da5c2da245bf253f8294c2f7208733f0b59dfee2ce6f82a3bfc5a8c87261ee3391f87c1c89ee74d6a9bfc572c3b9616530f298222c3c160cb5057a5d5fe2c3616e8aabfd88fc1221657f8609855328aff16a30eaa87af497ea0c1305b285f3417123c7aa0bfd12fc2bf97e7fab3f858c42b4a716722c187f0aacff0cd30f698294c2aa609cb0f659d1fa94ff17b1343f82dc4a8fe0bd305298554c19960bcb3a3fd765c3f85547f8bd88274c16e20c150bc682ed2d0ff17b1068585c2c14a61e5304e987f4c16e271670f309785aef7f0c2d05518762c139616ad06818798ad77f0c2d05518282c3e161d8b04e58798c2d5a0cb505a682a5411e955bf86168bef4154545bf84e99c59c10525996b4dfc774c677a16acb8dfc20042f621fa1043083184168e1f47046385d1c148a16c532f351afe3f220c83365f8208ccdae1630b95fc2004c3066cbf0a98858c42c825996b65fc5694e2ce45830511552fe145a22770b51512fe145a16e90f7497dac17da156cb85fc294c2ca60cd30ae99959afe7f16a30eaa8776c3fb61f070aaa87b8c2cfa1e34bd9fc20b43f9a0a4d12db52cfe4d8e4ab3066987b4c14a6155304e587b2c598d4d3f8fff85d9cd9ae4336b29fdd0fc1882713ebc9fdca9c131d593f867b82edce54e1fb6b89fca7741801513f8615824ac3e560a2b0695822ac2bf65566bb1fc57ec14560aeb1b3b518fe2b7617bb051585cac2ff67cd6b91fc5a8c3e9a7f6eb11fc7eac2cd60a2b045587fecf9ad4c3fbae390cdae87f0a170b4b834443b2e0957046b8575c8e6e1f96b81fc2fc4d59e0910b01fc21cc18e60a530b298274c15a655e6bbefc30b42cba155d0b5651f7e1802538b33e78598418021fff26b78344411220c9105488285c2d2e1d9704ab8235c2bae168104c087dc415e21da734cf9637c18ba1edd177287d743f2e0917043d831ec14f60a2b0f15834ac2bf61dab050d8296c190e09e1058b859a4afba08970582833e42ef20923342b5637e2d4674d70afd877ec17f617fb0515878ac1a56172b058d8316c12b6087b0f838206c1536085b045d8261c160e0cdb23cf8245ce2be17cd0fa687b8c3e8a0cbd04f08784c17d21e830b419dba2e2bf16a30eaa9617c110a0b050b8b8225c13a2445f352f87b8c2a9a1f4d048687f32d4bf0aa304f1831342cae1f910f188334c14a61e7304e58798c168609c5063c5117e2d5209e1058b5617e3aaa459f0b2b85534abc217170fc887e5c13c26b773e1782c5cf52665e330c951e7e150a7d9f0b51820b42f9a1f4d0f7187d1413c24feebecfc75548b3e67af0aa69d67e197a09e105f487a628b3f16a3341e9667e189a530eb4cfc5a8c1a2e436f287782a14a6da52730fcb9addcf53e090d341e820b43e9a40eebd4fc30b42d461d550b2b82f94f23e676f33d790fbc2bf61dfb05fd82d9414561e2b06958256c10f6081b042d87b6c1176097b048d82c1c3c2a154d04b18304c3fc655e104f085c8c2e2e1e25200f87e44148a0bb90eb683074cfce08390b5687b24112a1e393f1683152f23f082d0be687d34500e0a2d0b51875542bf61dfb05fd828ac3c560d2b062d8256c10f616070f838206c3db6097b04c38246c160e1ee30f0a8244413c24fef05d28284c10260b450b919007c3d5a0c1d056187da42ef1401f8516832a4bfdf156d0bce82ba29fdf0a2d05b287894d7de1e230b418cdb419f16bef85168784c2e461f3d0fa1855b287df0c2d051685a8c3aaa676f33d7857ec3bf60bfb05b2828ac3c560d2b05628256c13b61ddb0fed821ec10b608bb0583855542a9a09630ff1957843ac209e1065185c8c2e2e0b170f1285b343f2208d90fa190f9c2ada09950eb6878d42d5a09bd068e82162a1df091729b787e5a81df0c4d3fb7c7b8c3e0e0a2b047d857ec2c6a4552b3b7c5a8c3aaa7cd70afe828ac18261f3b0aa654dbed6ee7c2f237550dbe18ba1edd0fcb91bac122d4d6f8fff9e4bc2b4e17a704b38759c19ce1ee70ef395abc18ce7a6f043382b64ecde0c5d2a1595f3aecdf6b770fff85d9cf85e5e4abd37c7ffc150a1edd3711949cc929608e73bd79e1bca8de1771046699ebc2f99546f8fff85d9c17ca7daebc37c7ffc16ca606f05f89a53c17ca1766b037c7ffc16121fc514e08799c13a257aebbd7c7914f02d57afa4f38274acf5f16a30eaa82e942c267b230aa6828ac11767cd70f15877eafb5f0c01051685a8c17e2694f0484823142f9a1f4d0f7187c1c1456161b047d857ec2bfa5d3d25fa82fb415d20bc11d0355abe18020a2d0b5187ffc3aaa1767219b83174e9ae15fb0efd82fec2ff60a2b0f15834ac2e560c2b0ad582c6c3bb61fdb043d855ec3e0e0beb054d822ec130e091b066d85554d6ee7c2f043382a149296632f05f885d14ae9e0b64b197c5a8c3aaa1771046685f842f9a0be90aa687d1418261e98bc97d459c9b9e0c010f7082fc4c01e17cd048485934149a1e0935178bb94b85e20090695824acb45f0ae11d035a8be10f626850515859f411f615fb22a95f0beeb2e7ed6ae17c3004145a167d04fe857ec17f627710515834ac13b61587316b826ac2f82) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x15310aa29860cf5260897058b878142f8a5fad0b5c7f986185a15a50f529c59cd97e09d30ee98294c3ca61e33066585e2c2ed20b690611823b4e9e5fa61ffd0a118417220c0d301f99f9c107292610a988229417921e38c930c30b415460cd30f698294c2aa61d8b04e587b2cbb2e776920258288c3cc60a431b6675186d29209c90522878ccd0920932c230ddf7c3b16178b0fc58294c3ca609530669821cc3ba61fb338b3820e4172215310ae182f243a71ffa1860682744d6ee77df6ac09860cc0d9cfa18f859c2fc1115f7a1b5bba5484162a7ed7052a79e863fce99a10afa82c341a1ae9a10b2b87e5c18ae0a0505ae82f94555a3937069085955f34217170f82af6851a820d16ded0c28b4e9ae15450afd877ec14561e2b058d82a6c10b60c0704dc85ae43fda759f05c17e686190639070b288c2eb3343a2a13a087a6862bea1f97050282d74749df1a18b51820b445e21fccc8d0f0a842beafea10602820357241fea18bd8aba842ce217e77750c2814a961aea1c7508281561418ea18bd8a28855c4274910502928c4a96276510fd8831c43fde174f0b9785884701269490615878cc14560a530add8274c6531a2a18bfc952c385430c2d0551b9c85c1420a055c90ac2851442ae21785087f74187a1663059f8273ca9621535068687afc16ba0be5151987dcc2ca615f304b082b53e143a92147106c2863c6e16b7045ba0083c14317b10b38879c42f2e17570bf3ab88410ae15350502952c41a1a0a5705ae82f94162a2d42f390c20042f620c2d05188301572420b2159c0b7484162217110bab8215c3c621535066985b4c14a609530ec5833ccfdae6768ee90c2a8d4a420a630b3182cfc2a6a0b5d5a90c2c5414aa95218bb99acdc19e5a521c710be484e8ae4116fc90de4fc2e9db92185f785e5c3bbe1fdf40106a4863c6e8a210ba782b655c421fef05f7af8849462749124d985884eca1be21868682d74183e528b1d196b886a27e38092abf638862f620aa3401083234151a1e8d05388768c2f46d221045b952c42bea1ddf05aeac8851443411758108e02364438d410b67748877842080d0eef788862b7617bb051585cac2ff6ba00de10c2ffd204217e9208b858843bbeb381049f854d4aa867ed70eae8762c14a609f30ea585cf43fca08d4cc10c54d4aa867ed70ec58294c2ee644a6d810c30ac89eede40c810c5b3c15b21ddf05ae9ff2b004380c10afd877ec17f617fb0ffd828ac3c560d2b0b95822ac185615ab057582c6c13b60cbb043d855ec3e0e158705f582a6c11760b3b066d85eec2cd6bac10518b77044ee2a2c10b10857d56701ddc1f760820b43f9a27710b10a17043b120bf10526be705dc0215df35bba7b030b831d896ce07e706101a17f50aef7670618020a2d0b5182fc42e8a0acd064987c4c2b8208410f4a858443e8286c1064c822f414b24de8cf60ddf7c967deec18afa824442c42ca814260b1e04d6ee77df6ac0833642dc2082ec360c30043e820998dd60c9dc42c423809059bb7305458215f5696085dc4ec7dd2c1b81f820dc15b29240d160c5a8c105a1fcd046687d346c81dcc18b9b854d58982082d0fe68762417e20a4d0f9b82c543bea0be5137a713062beabe40c260c30042d460bf10ba292e4c2b82164d0b66829342c221ee30f3e828945bd21e93069187c33018315fd04fead504146254b10afa83435d68238090615858aca27ede410515878ac3e7615bb047d82aed70823c7b16cc7ad062f6241172abfbd5045db217f156a08277c2bbe9d4105b88774c4d8e1e530bc59df7b3a83174d1ed68a1335a830b5d23d9a350615b25e4afaa0c5dc52801b541c220bd9043dc29941208b820dc166e0ad90ffab650616ba754acca0c58850282c14171c0856ec1456087b0f8390624166e1ff53f7570507a702ba00c0a0c57d4166ebe4185ae9ef8bbc83092b0f95834ac11560c870f3dad003ec83ba4104be9d35dbf020c37041b857d4166e0cd949206e9062e6ee24154209045c106e0b37554082b643e6e0a0d4920c2d74bc95e2418afaad1042c424117041b82cdc15b215352f25879743aba1d9505ca9d4636883e441208bb1104166de441859bbce0588830b5d2c05611077502162174206e1062d461d550bb890bfbd0830c0d6bc06a1061802a0410add828ac2b56087b0f83906256f01a0418b51820b43f9a0c13064990e4bbf0316a3231f859f4105a1fcd0609823348efdb7818ae085843af03a38163c0ace05e702ee00e3c0eb804e1ed8781b5bb9df7bf70316a30eaa820b43f9a0c130aa68ff0414561f3af9c0ff0052d01b381a89f994fba7030a2b0addb8e063b121fccd1c0c28b42d46f2810667832f4117a6b773befb560419b2082f0f3e829f4e1add5818616b860495660cd30b6987b4c14a609530aa98272c3a661ecb2ecb82da480963a65051187c74ef7de18186168274c17a60a530aa9878cc19960bcb05b49012c62ca5d970f8e89dd41445d6818ec485f332d030c0105f885d142b828e010fa0a6803750341172abf87884181aca80d540d8e9c1221ca81f7008333de5030ad935bb9df7cccd652490bd8999ac2b926919197b85da3b9030bff0bff87ffc16fe177f0fbf823fc3c4e09270eab82d5c101e1e1f04af82efc2dce9b010b328792410920a49055b82fc415d61eeb0af5bf00414560d2b045587b3c2c3615fb0495829ec2d0e16050afe827f44c7641890f1782365b602164f0bef82d743c1a69feed80d0224897d9b018bffba8042ee217f15180b4c042c0a0ab6e980c5ffca6ce0a050b2768c062ffed201055b94d9c2c9ee901208b85f7caafe0d217a806340696121daefa80f14043a8a1f051399857d416ba7772e280c5ffc3b5e99010afa82d749611990185ae9f863d20317211c0499d241856162b0495944fc14561e2b0695857ec3b560c87317f827f3bc037fd54f00c20348e6dee01ac05ab806d6ee7ed6e700c570534018e0184feae80414560c9b064c879642c220be90ed5878ac2e35ba01843d87c1d68019a01a22b83003d403) (ReplayFast.packedGroup 6 0xad704878227c3ebe0aff7d9871cc6110a09830f917ecc6101af7a0dd98c2ffd86620c530aff82b5c121e089f0faf859fc15fe0bff061f82c8560a1c331e318833dc181a1e215698774c62b8a1ed105b082a235a630bff609883175ca6217d90aff82b5df261e53185ffb44c4eb2ee9317c98c227c3ebe167f057fa1e03d263b1310b4f82b7c2afe1eff43c06c4c6107ede90e898c2ffc3eae0ad704ebb7a438263a6310bec85e5c2b3e0a3f05f78777c3fbeb631367983384105db63186008310410829a011f9d698c617fe0c3ee318c2ffc1642a2310b6c85f642bfe0ad704878227c3ebe167f057f834bc101aae013679688c610020c2d05ffa7744169217490fa48205c2aee1df705078583c121e0b0f0b87834042e5ade91062e875a43c661d3305998294c12a615530fa98274c1366174b04e585b4c2d960af338b3820342f6216a305ff87ffc2a62093157a89492413a216f705b887d843cee17f10ac8859dc8096593f18b28e9942a8a1e0506218278c2f7afdd105b285d6c14561f070ac39840bfba30ac50be28316418ed9dd18400b814412020c2d0551aa7443bfa0bfd0bfe8200c3f460863063187b5c13fede91062e82034899da9d1861682a8d3ea217dd0fee820f4187a0a3d05318598c2eae1eff0b16824b42b46de91062e83004101a952157a882cfc8fbe43cf397e83255fea20cd3056985b4c3da60a530b298254c2aa61f5304e9830cc136615f30465874cc3d960c410ff2a13441612b4d105e482ebc2a8ace0131876d3463ad2176904d28336418461d430ed4613462f621fff0fb082dc56b221e6105e487b542f1a0a8305118208c164a09a50ea187e643b520b68ffa8c7f949566307b552867d4610021e0167a86bd462a6a654ae7a8e2d4418ba7ed70ec585e2c14a61e5306698774c101a17b12924aad443f62087125596ad465652284147b062d462f620aa34628875c42b0a1d850fd8831c41746080d29c487f95daa19d51856c94a2bdaa3080155288294c13a60c330f3985bcc3b16f6516f289cbf419e60af304a98554c2da616cb0599983b542a215310aa085da4be6e09a5361a685462b4a1ea5061182da412861da8ef28c2c54112a0955166087f24d06ed650fb28c27443a860878eb28c5ffcbe6e56b70499874cc2ca6095304c585b2c109a1f0376286a94610020cd30f1985dcc19960c557e2885da42a82739b0fba878c3f8a31ea504d2824c43eea0c22f628c208c14461f752b6b631462f620aa3482883234151a168d0f46829c43b4617a304069835c2fd208010500a6084bf6e093ef828c5d143d31b0518f069a9dba0a30ae14d0064146101a4336f028c2ffc2bfe0ad7044f87d7c2cfe0aff4bc867e4615d615eb0515822ac2b7616875bc8c20b4b33e1fcccbc8f5644101aae0171c8ba64414a60cd30bb982004185a1fe50aa087f2418aa1531044e9a6fce2cde3918400830b417fe0a010ff2a548454660c550f9f82274c46e0bff0b54a86436b231e61280d756478322080d74c88294c19a61e3357008200416d21ea52e2d7a64613a61d8b3f6b82ffd2a424ab3133b9ea4c3e7ea19184f0834bb8323080d35bb9fb5d7ac21d68ef48c2004185a1fff7c48b54441692174905238791c102e0a170bd38552419ee0a057548857d4101aac90f548fb2451522cc9105eb62a471442ae21068687edc2dee09f7056c854d4162a0b5d05f2855a440f61794f648f324559238ea105eb732461642b3810b7b854d416ba1d6905998554c162a0af3052a7e24610020c2d0fff87d9411ca0ce504e38771c132e1d970f778317c3abe1d670aa48567c140a0b5d5788ad4443c1a9b10d788c57d536221537571083434173e1f9f151985dcc19e60a5304a98272c2d962cc6cd88c5ec41642b381062a82e7c2ee61f730679854d414a6165304a98274c2fe615f30b699c59ca996153105b88202418120cd4da88d52c42a6dd5118bd887ffd942217a104b8855c4170e1f87069382a9c2a9217c75088828152222080d5f08a4446a9620846f088c54d46d41a1118afa82815342208475f08c2c859c21de118a9a9ef6b3c230cd50ea6876342f99ce1185aeb6845f802b021208ba9845cc235be30fe369846e9ae15fb0efd828ac3c5646ceed08d83dc168d9a11c51082d1c15b2d940e508c30b415461fff580882ff42ffa08030fd18218c18c61ea70f6b8575c3bce1549051fbe0442bea75970502b10442b6eae211d27822fb88230a3105909133bf023f011060282c84101a759759c0822fc2a6ab520f808e3a842b6db0118fffa3d842b4e1da704b38339c3dce1787050287ffd39c20c677e00ac085c44297e106248592417e197e1d8f0857d43ffe176766f08239c17caf1e105d39b35c4be62aad1c9b9d35c46ee1dfb7cd0878ac2cce0beb0aa2b77842d9ab5e0eef0c5f34119a0bf104a8834239bc31fff0686bc784174db5e18fff8239c17ca6cd712f98aab4e9ae0d21062a831042bf60d1505159fcfc2c9a2586f8f0c2c84d4edb1e18fff95f44105a1fcd0ec6bbb84174e0c0d0fff85d9c16424d3ef770c7ffc146280e17d70829342ece0bf138ff826243b626cd74370c588545c1fae18fff8239dd5c21766cd70c5dc569c1eae186009b35df9c2c2e10b10a8b843c1215b10ee08e81b45c3571305f870b86b5663dc305f87f3863ffe1f05163f8599b39c30ad960707b38618020a2d0eaa877b411820914da70c300417e21e090484ac3842b620b65516087704110e0c870f15834ac3ad65ee905bc830c361c316a30bb885934121232b121c970387bec280e18fffbfd863fea1766dfb0c78342ecddf618fffabd84d9ae1766d7b0c7ffcea961766c7b0c30042a9279d748d08344411220a910b4b8255c11aee7a106028788596c1eb618ab087e341411cb61fd3085c5d26c2b361bbef83034d6ed93618606bf98410020a016cb0a75857ac31e33359b874cb3ac317690eb482695cac2093104e892accc46e09433a4179586185a1ed330c18554cd06e1ecb21247658610021ec90ae4855041a2e))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe7a14cd0831742bea0d0d0586ba6843f2e1657062b82f94140a93491c9b88ddce5fa0d217cd0a14241a2a1717068b87c142a8a9cc9051587e6c3af615fb0403826e42dda1ddd05c1832f481d59cc98b518755418360b1b062d8776c3fb616070f8385555e1927f3f04f0878d412c60b17063e9b44c2cd20cc3067c8225be19316a30fa687b8c197a09e10b1a82fa43dfa4c570f4c6fd26e922df4985029d9433e930bff0fff82f5c136e0cb7049b874dc3b6e15370adb878dc2fce16b7045b8311c3fce0ba704238314d8a9208b56f4883174e8aea348c9a4c30b5f2120aa2d1a4cbb045dca0a054ea485dc43feaad48cea4c7fd4b5662ed8d6a4caab44cee85090b9b820dc2e8a630ecaa4c7ffc1292154905d371526166e1fff4ca485d9b72933dc313c7876c332930bff301aac524187dc949933f8ba84c22271e0d8a4c314c19ee814950a478526c2220bf0d0a4c2fbc2c7eeea0c0a4cc9ec161a17c705f787f7c147e159f0b1f8281572420c5d72248e0242e4216b10658830ac2c56092b0515878ac1a561deb0bad87cec2b7608fb0afd876ac2bb6083b055d87bec3dd60bdb06438dd04583216cd6a2485dc478f6174506847512617e20b893bf179127ea82a8496224c2fc415d65d690f756e1263dc61f4d0be66612616ca16790b5c6a1262fe267497024834143e0a156f220082abbc0930a2d0b5189dc453020a2b065d93a2c774a0acd064987bf415da3d4cfbc4c2ffc2ffe1fff05bf87dfc11fe0cff0f138249c3aae0b5704078787c123e095f0aaf82efc2f7e16e7055b87925a3121e651c8087c1c190e0a2b0695828143f56176b04958e024e3ea1d3f0bef82d750b1215f5240e6162618020bb10ed887fd55312e9898f2896b83531317ff36e4824d43e6a412d0e9f746262ffea6890f9a85f7c3a7e0b5d7f44c28144c9dbe898b4487ac3bd130c2b0495828ac1a56175b0f759c15c16c9b6898b51820942cf255e10f7169a27b9020c5d0502a6a242ffe0d210bef66a262ffe17df0bffafc242bea5d190b1c87c156112177104a887514555aaf51428495c843d9e0b656084b9224701256e9048982094b8321f6ef244c24445b9a1fab043587ed414561e2b05758766c3e0e085b04c3a21c4b829b0898bffb8224b7c61d3ef044dd845411338090495834ac3dd63676df84c5ffd8e1271ff3b088e02412560d2b0f7587fd417e22aad57a887b843a7dc7098b5185ffc2ee217f1708487c1412a21d45317487fd4555a572105b2a14243d9e67e90615824ac3e560a2b0695822ac3f56176b0afd8321c3cf609110ad89a6a4194222c530f387bf30a130ad93d857e4262ee60cf305298254c3b1609cb0b659765c80960a231a8387c0c8a59e1098bffa34034213259f0f71704262d461d5504a899d252c1209111c04830ac14561deb064d87cec2bf6aa08cb04c5a8c3aaa086b0b35878ac11560beb054d822ec3ff6aa0986849a6a4129a0c130f7e6c82617fe17ff0fff828c4180aebf10eb28259590120b7f0fbf823fc19fe1e270eab8203c181e1e1f048f8257c2abe0bbf0bdf85b9d5012dc81062ea1fc42fbda8098bffb61c390130bff0fff855242b4e17a70fd38259c2ace1d6705b38339c15ce1ee704f38579c3bce0be705c3a5fc42ece0b21705865fc63ffede91062e85d9d0fe30b2148287efc62ffe1fff0bc385524124debf1bceb820042f620bff0bff87ffd68e217010f8087e8410c20a6104b8855c4170e1f870b2382b1c2b8e0a270f138349c164e08a7055385a9c2fb20c53045ab544418baa9f1059085f1b53e3c6f105d285f1c3c1abaf10ba287d15cc220a2d0b51875543dc20bf10b75827ac2bd61e2b0b95822ac2bb6083b0ec385f6c2d0e15552b4771bc766e215f56d78aebc7b42217c6ed78fb3c41646090d0be3933b4184e4dcf05f287f1d5ea215350bb987dcc14a616530bf9857cd3c22e110f678caab42f8eaf510fe3afdc43dc2630f2647b23c414560c2b057582c6c17e2703f7fb887a6c2e5617eae478c77ac193609e17fb882fc413d6172b044d82fa5a362d050ffb8deb5da0a1bf718eaa8309c3e1a0be50a9d874ec16760c550515878ac1a560d15061582bac16361ddb0fed87c1c15360c6b05dd85554e07e08cd14a06cdc764e217c70f06b684506e2e171061360dc617ca16a315568a8cc3f8e1ee131879323d4ce2ae710fe6a8b043e9a0aeb0f75827ac3dc60a2b069585cac2d560c9b0f1d854ec2bf60a3b053d8226c156a728ef0b8c5a8c555aaf510fe387b84c61e4c8f5338ade455ce315bb0edd828ac3c560c2b057582c6c1536703ed338c7c1c190e0a870b43828ac1a56172b04558326c1256089b0af59c0fb64e32ee50be3821ec14f6080d0515834ac2b761eeb064387f3545821d4d0fe3b84444b42af50da38c5ffd00e20b7f047f8755c101e1e1f04af82efd80e1d871849a87cd42fbe1d3f0590becc310e316a3041287f143dc60bf1065e879343c25c0718f10b780300e3d7b104468795c17ee0a1f052f831fc3afeb7b1059082f7b6f639e0105ef75ec618020bff0fffb66c42eca159705cb87ddc13de1def0b2f85d7c11be16df0f408760416ce08b50bec878850761c3b1cf008767b07631d9f0bd8820356162952157a885e7d35620a2b0575827843dc21fcf05f89ea4cdd266e56c2d8c5a8c189a17e3053a766c783621e85054b875dc2bde161f0b8f87a7d2361d1b1aef48300323631e214f0085fbb436308fb4758706c7e5621d49060b82ddc11ee17f70f0787c3c3c42aab0c758c5a8c2b7615fb041687bf418265952d358c75543e7615bb0aa6820b3756315fd78d0827f3356316ab0ed08a60355630c0d35bb930fc15edf2b185ff87ffd89620d11050b85a5c3b2e0957046b8335c2dae15d70eeb8769c18a608b50becb7a4418ba0c0d0f1090cdc3f2dc4b18fffbfcc42b4e17a704b38759c19ce1ee70ef38788566c2d0b0d858c20355c01d0b18fffa41442ecde0b18fff824d4c586fb310bb37fcc617febb31049a980d4d18662c3045a82c842bfe) (ReplayFast.packedGroup 6 0xbc90eb470966185a0bff0bf98282c3e16174b061a832d43f7a0b1d04fa7d166119a0bf10575a83a41456fb810afd9cb4308b31ef9068287c142d0a096f065782d7458fe085f06268ff043a861ff505158dd3cea260d210ebd857ec162a68e90eee85e7c3f9e097d04fe7de662b760a2b057582fc43dc2179f63ccc767d0f330b5d13277ee662ee2a39975cc834144599eb999ec2b8e6411d6cd6906958236c1776b0e1041678e6675f23dc2d1ccc58843b3e0a05574c834143e0a168504b7832bc16ba2d9f0bcfb1664105a1d8d05268b1fc10bdc5998b51856ec3b760bbb0bdd828ac3c560d2b0b9587c1c1276177b0bfd8777413fa15fd04be859f43f9e1ee33689a16c4141a085ed74ce7c642b761dbb05dd85eec3f760a2b0f15834ac2e5608ab0ad582c6c12b61fdb0f8382fac10360a9b047585fec15b60b5d0ffab0a63453315510b3a70a662d46e0996a4c87d343dc609e10b1a87f3c3dfa0cd9065e9792c119dd4998b51878d413c2167d05f487b8c2c9a08c5068482d943d2209510f12993a4195e0bb9064cb5184119de0998b519602c2e8a161105b282894aca61ee2cf8cc20b43f9a1d8d0526878241212164d042f82f9556320a2b057587c1d4582179f0efa854d4162a26f4d58cc20042d46176b0bad875ec2bf60d070ad882d942d261ee310048221c1a561e2b05b582aec3df6ee1904fe87bf543620c5d0eee824f4159a15d504f0830c43f9e52570efa82de419b21ec90f9185da412061e3304998294c2ca616f30af982c2c12aa78b705da7b8662c6a0b590ebe73866145a16a305ff87ffdebd21dfd06018280c3c0608e306718269c3bae170f0b4f82b7c2afe1eff04d682eb42ac61dff05f3b152418a6a7e9420ca70644cfe3a08ce0cd93043f9a0a0538ffb90647012092b069587bac5b81e419975089e3c5705c41990b382fc308331dbf05f2aa064c982a6b111e087f335033267f041687f343b1a2bd90502b5fa4c22238090615828ac3af60d070f918777416ba0a0d04fea4d2454661635065f75fa63e0a0c6f05ae8b1fb4fd315f50686876fc17ca0a0505aea4d24726e2a3311bb832fdf3428509063782f3c3e0a154546f48254413721f9b042d828ac3c560c2b0435897631bd3a08915037d7a6f3ae0bff0fffa67a472020c530f8385b5c2bce0a2b3f098a60333d30bff0fffb6ba595d21e850f4b875dc193e08f10ab3afba4e92254b10bfc87cbb7dd30c010afa834342fde0a0538ff83104b3c2175b066d828ac2e560c2b05358e02410821fc11b1b76ba63ffe15570573899fcd069cae985ff87ffdbf5215a70ed385e9c12ce1d67067387b9c2bce1de705c3b1525bd220c5d5fb48343501d2c0e90ffa828141a42a0e95c7482fc5c1d25ab2dc74c5544149a082d0add876ec14561e2b061d82fac156a7ad73010783a6e3fea2e0d074e7e442d45c0e98ffab01a301d31fff7f4487d9b7ed31fff047382f943beac0695c3482815269258932d59a95a58ed275cb0fb371da63ffe393711bb83105f34216670f82855159ad21db13b12b69a417e20a2b04f58326c2b7615fb0b95bee0411361efd0f4c825f417d1cd698bb5823ac14560d2b057587c1c1776a2c0d2b4c30043ffe25f31c9b9cbf446ee0c417cd0834542cce1f050aa2a91a412a2ee695b34821ec3cf60a2b045587eac3e565ae1116d7b9a62bf61ffb0515822adb4d27ba8db34c3005d4d23c9b6d34828ac3d0ec4690fe098524190dda698600830acb5c1ea6995d288b6d44d215bb0edd828ac3c567f3f04c39fdab44d30a2d0be685934fe7e0a2b064d87e6c2eb6080734d482d943dfa0aed05c188b142cf209b8d234f0ca4698dc4698b5187d342d9aa108dc34c2c342d0a2ee52676917cc9fc65273043d820b41456176b5ca4a6b850dc1c0698fff8319c15b20a052f2577ea77392c5495914a18a56c52de91062eb34a5c952bf490afa83435e7521f051b1989dc4ce929ba9f0248ee94e3c20aeb7a5485babe753f5a90502bd504e3fe5f4905f889dc4145616eb0f75823ec3c560d2b055d829ec78f63ba4fad4c5dc475f26749702487be410ca0d050f9882ac5325225fb0fd5821ac14d6166b0515878ac2e5608ab065d833ec19b61ffb1e3d8b7343b1a164d14d09654c16fa1e7d0eb0b72a52552caa9161dbf2a4148e1df70b7b827dc71ee1535058a890e42e9a2ce4e554c2004185a1f650fcf8320c600d92a98bd882a8c2b0a0b8512d48307bf953baf15910ab503b9530baf0b3b826bc2e5e08af0fa3ab503e9530a2b0f15823ec15763c7af254e6ca509520d0d6fa4612a6145a16a36d9485dc42e8a09110fd5821ac14d6166b0515878ac2e5608ab043d87c1c2b0e0beb054d8336c3ff669a90f7e82bb4197a156d0f7185a754e522d4d15d269ca63df217a53ef48eb14707a1e92ed94d27fcec219b298f829d2442a8a363313b8834358892095133a48b7342d9a3ba4e194c300417e2de8905758210414561fd10fd58d8db9a532771176082815ea827de90686be4a45db1a5298b51875542a9ab848fc94f84a55252e9297024664a677ee086ef494c21947c59a9298b26824445342086b0b3e878ac19f65952f094c3004145a16a3048885d143f560a2b04ed9243c12c61f4d3f9f87a74b29db62985ff8243c113e1f5f0b3f82bfd74518629858685a159291ba29860082ffc140a0b5d0ffa8aab44cee282f0f9f6c8a62d460bff0eaa85884194217211c04830ac2c56092b059587cac14561e2b069585cac11561deb0bad856ec11f615fb0aed820ec15761eeb05ed8321c2c761e7b0aaa82ad5e79215ff04878227c3ebe167f057f8281416ba1ff51556899dc3e7e850951608573c1a1a0cb10b58826fd45c20be50bb885d1418aa0b650684834542d9a20090549878d3e793de911ba08bb9418ba2d990502af7242ee271ff6a246f7262d460bf11e3d82b342e8a09630b4982d941a0a1f050b58822c4a9626c21060f87fd4736db9c98600828b417fe0891064882a443f0e0a170b4b8765c12ae08d70b6b8575c1302)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16b7041b858dc146e0a454f1c85cdc2a6a8d05855182c543a86412d13369d71cc0aec5058ec585e2c3f160a530f298254c19961dcb04859765c196a1fc3047a85c0caed5e105aac393b5de9725b3725c3994ec13fa093d04dea38159c0b160568dc638162b6e16b7041b85cdc2a6a0b154002824442f620a2d05518588481121f210615858ac12561f2b0515878ac1a5608ab0b0d85d6c11f61dab050d87bec190e1e7b22bf906243d5a0bed061b875f415d208d90b088244c3cd20b090bb8b3fe4124a74933ae38762c2f160a530f29827cc3ba61dcb05b8912643cc58005865d82aec14561e2b0badae4e42c564088e7fcc2fc43f8a09110b10902241542162b0f158296c3df61d611efd85a24d45a0c37057c82aa410b209b30ad98294c2ca6177305c59d71c14a983f9860082244192208d77cfc87f9c190a1ea113b887ac42ed60ceb051585cac10f60d1b1506905fbf3f316054a5c6e7e733f2ddb9041f667e62ffe79d778fc82d5d67721f96f8fcc5ffdc3f2b3b905bfb3f63c3f37fd505ff87ffd6df21d651c808314c3e0e0aff0af3828ad2472603514c06dbe617fe1fff537c8237d60f1a6f98fff8767c2fde0bdf4d7c980d42ecd9af98400830b4145a16a30fff82bdc3fbe17670aa4b78e413bed679276b9561de972f6790667b05e42d6add7904e8855bc12c209110b109f48c81126b7725c3827f517720c2b0b1587cac127a09bd0515878ac1156161b0bad823ec15761efb0f3d915fc83121ead0eb682fb4105e1d7d0b5682ba411b20a9304a182a5415520b65062287585a6f20a530669822cc2e3215410a9890f9c1a4a0858e9bcc274dbcf26bbf38b392acc13220ad32bf3bad83baf30911061685884fa46408935bb9fb9c970e0c2b0b15832d414561e2b0bad823ec1576457f0eb685ab412860a950b7a87c2c11160a530b298334c2ba64ab2e0bcc2444fa464b8767dc827f3bcf317b104e98282c3e160b71065aaaee3ecf3c0793e919a233acf31705048282abc2ade09d10ea1aa9e4199ec079062e91afd04f1aa79f03c82914185a0bff413c82e44892e7e7f370b8220ce42d8279b241b31e419960a5304e99c59c17221630e63cc5ec480960c2305e594dfc2b4a15530ba6858c417a653a6fc3cc762c2f160a530f298332c3b96776918b2621e617e275e9053d6c1e62bce1549301aab8e3c0f31f910641bfee380f34117581090223ff730a45287f9cafc3f12781732cb9da5b9f7340890f90830ac2c56092b0f95828ac3c560d2b045587cec3b560c870f3dae104c5fdabb98ba687b4419e98bb986439e4ecbcb9b3b985ffb8ee415fecfd8f1dcc7ffd6b721ee767ec60ee63ffeb20904336f6e7641264c2eedcc2ffc2ffe1fff0b7f85dfd6b7209e6fadcc5ffd9e71b5b98aa4822d5a37195b98bff82dfceb8da5b9851585cac843985b98f74ac8e42dd1b9b98fff85c14120a16674e1c8799b937317ff0fff82dfc116a1ee6e8dcc30b417fe17ff0fffa52e43e5a17dd0b938235c3c1e171f0baf831fc15fe1eff05bf87b9c2fb20c536a5c87835bc720b3f415c85c14120a0baf0477827443a860b150490af8e4fdce0be5065ab3e842de982b9fa5cb72e42c420910ee5ce54855ea20c5d048890225604261a6fa5cc7eacf6ee2312ea5cec8243c9d94b985ff85ffd8e7215651c8087c1c190e0a2b069587eac1256a0b90aaf8314c11bdb0b985ff85ffc3bfe0c53067f682e62ffe1fff479c8314c124e0b57060785b9cdb0ecf39d9048593b1e730bff0fff8329c2dae0d0f0af39b61d46b1c73985ff85ffc3ffeb3390eff8237c2dfe1f7f0af3a8d643bb2ae38d99cf8ce564121d4f490078ce617b21e0d429ca0ce63ffec5397100877f43d4e15d70f87875fc13fe1de76f1c822fc2a6a4787062e9d65b8a731e9f7100614e62dbee200fc9cc58d43f99b939851685a8c2c3608fb0f74912fc17da0c7b053d878ac1a560abb0643915fc197a089919da6f8e72a42de10ef1cd9e1d3c73623f289f9b61b5c730bff0fff857fc114e0ca7056b85b5c121e0d0f044f8327c3ebe167f0f3f82bfc2bceb35929b3b88e4136df239848482d9364730d2904949266324730bff57ac788e617fec439061f708e617fe1705048287ebc19de9c398f069290ceb8e1d8b0bc58294c3ca60cd30ee982484cacda4398690892fb88731e0d67ec610e6146254b0fc1cc28b43ffe8fd90b36879b43bfa16a704eb85c3c2d3e0adf0abf87bfc17cedfd9401cc2d3dffb3b209670ca7d23bfb383590edb830342c7ecfd98b02b88031fb30bff0fffbfb642b4e17a70fd38259c3ace0b670f738579c3bce0b8750ecad764105a1fcd2b088233413121f670bb387fd53bb24d130ed890f7418ba57d0ceecc7ffc174e16050fff85d9c12427276daecc7ffc2b760bbb0bdd828ac1a56172b0615821ec123617fb1506857f4897e1621268982e9c2ece16050f069c9db43b31fff0433ac825c6b1fed98ec487f342b760bbb0bdd828ac1a56172b06158246c14d6ccd9416cb8b641462a3595904858142f6e15470f278785c131e0bb70ec785e3c3c1a09213ebb78b6785b21ee17bac70b664cfe8f58c16cc5d943eee09ef0b2f85d7c3dc2ab590bcf7336706b2e8d90bb28571c2b2e1f7704f78597c2ebe16df0e9b858141222162161d87a36618020a2d36c38752411920cc90b238305c16ee08f70bfb8783c3e1e17d70674858142c42aab0d7acc58848e6e0c3ec7ace7d243fadf7598ea482ddc11ee17f70f0787bdc2f6eb209050285f5dfab21621440082bdb56b30b8f0502b1e6316b316a30eaa880cb66b30bff0aa7a8d65c6b3f5e94fa468d6617feb2090aa760d663d42fd598b448ae0b7ab3082d0fe6876343a9a845905aebd1642f3e153505028762417e20aeb0b75857ac14561e2b045585dac2eb61f3b0ebd823ec2bf60d070ed58566c157616875d58877742d460b1505668f1ec7a9a09132af48324c3e262de90b1082d943dfac7310f9185ad43e320caf063a856c43ac216110568856642eb20aa9612c8294c3c66) (ReplayFast.packedGroup 6 0xae3945d28777c2f8e0cf705f785e5c147e159f0fcb82f7c2fde0af729b3a7d94166d9ae58bff87ffc11fe0cff0f138755c16ae080f06078787c123e095f05df85efc2dce53674fb282adbd9cb17ff0fff8e40561721f070643828ac1a561fab0495b639416ae0c0f36c385b9bb1cb0bff0fff8314c2bfe08a7056b85b5c121e0d0f044f8327c3ebe167f0f3f8579ca6ce09b74fb2c5815e3f1ef65860082ffc3ffe15f57b32a459576ca1f8104a38343c111e1fa70629b459376cb0bff0fffa8d943bfe0ca70b6b8327c11be1e7f0af394d9c181a09b6d1b2c7ffc18a6956505e382e5c3bde1e5f0f6f82d9c3b3eb5650406874db6acb0c850f50b5e932acb79d70fffbfd842d46d16504718338c3baea9650606876db52cb0c850f50a0d644cfe2ea170a474597174abba4c8b2c5ffc3ffe0cff049382d5c181e091f0aaf85efc2dce5367055b82034ffa9f6658bffb01954ccaf5b97332fde242c9da6658fffb499418a6ca6505e382e5c3bde1e5f513282d9b94cb1fff7fec8219c3a8ee064e932c2ffc3bfe08df59ac6899618020a2d703285d942dca1ee504f2857942b8e15970fbb827bc2cbe175f0b6f87b7c3b0215ad0bd682e3d64121d377dcc8767d7ab215bb051582bac17e2e4254832c7be5ef31e065ffec82d3dcf49c065860082ffc2ffe1fff0fc08251c181e0d0f044787e9c18a68ba5057b75e97c84aeb99176c79e97ab4affd9048bab914181a1fd6ddd2c5fbc17be1f97057b94d9c181a0b36c5d2c5ec41546bea50f42856143b0a0cc7064b85a5c2aee0b770f778287c1a3e0a9f6ad294d9d2b4a1e0d0f1b75697ffb2098ecad2d4d9c3c6e16056f1c87fbd934af4b954d2824442c4253d6d4d2df48c1221c9a58482829bdeca21e7304b98294c2ca609210bb982e2ceb8eaf50df52c2004185ab9250fb28239419ca0ae505568271c132e1d97047b857bc18be0a5f0eaf8337c16020b2d7c92825a4a72e16050f06b78e4173e1535505285c14120a08af0f37a62942da21ec50bc48750c2e9aabb9064582a2c2d161e5304a98554c106616330eb9b74c42b520c78cc52c27443a8616f50f858222c14a6165306698574ccefe2d80d052d561c9daef4b97b3c87d3cca76a3257d9292e1c13fa093d04deb9c9411aa1d8d6b4079c9613e60a530bf9875843fa9fb258551831742dba7d230bca97f542ee677cd0eb08294c167a5ed504e595dab464bbd2505f8b05e4149a17ccde92c5a8daa4a3c7b0566823ec19260a2b04fe821ec5419d525865d82aec14561e2b0b15902245301f925ffec8763b724b08010bd8a989411020d110b8887c443ce20c17054b8795c2eae1ed7731294d9c2fce1e0d0b02b78e410ae4fc70b108988c120a1f17058a8750cf66de625ffec8785b4c4b0c010516bd3143a9208c9066482b242d9216470b0b85ddc2fee1ff70f0787c3c2b021dad0fd687fd53849fc258b518258c2cfa4552ce12f73142f6eb2090bebbeb142c42c424da12c5a8c3aaa0c130f5e79096161217717c1c710962d860a0505aea6094b7c61ef6cc12c5a8da38aafc50add82eec14560d2b0f8385dec3bba15fd04fe859f412fa1ee3053b832f419b2d2c4d7e2c5a8c555a8509043bbaf1415d615eb0515822ac3af616870eee857f413fa0cbd33917af162d461d557ae2877743af60b7b0515878ac13b61ddb0fed87c1c153609950aaa8a5043dc21f4d05f8a1b143dc5f5c58b51857f413fa0cbd0b3e825f43dc60a770443bf3143c560977052d8781c1a0a0cc3067c85cc5f271d1c58b51857ec3bf617fb0515878ac2e560aeb04ed87c1c153617bb04ca8aab43dc262d705f887d350a121ee3043ba1b16197af050fd62c9dc42d860a0505aeaf3143bba15fd04fe996cc2cfa92c4e962d792c10ed92c58b518aab50a120877065e8c683f98b0d2136896f3165c8a177aee62e3314190a1ea11b7a6b316116639db065963317870a17d6fa62c20042f62b1450b8087e8410c20a610ab887e1c158e0a27069382a9de28a096921cb878342c0ad5450b82824143e8efb453e919022580f20c2b049587cac14560d2b0455857ec190e1e7b0afe827f4127a09bd20c49c6fbf68b5bd5208b955fc3f8e153513b8857f413fa093d04de9c6fc2dc2c34555408309b868b0be5064182b5413e615f305298594c3b1609cb05659d71cbb2e0a22eaa2d21dcab0ef4b90fe3854d4122216213e91827f4137a269f058a9d71c57621fd4f8a2fff642a8db145c1c2bff643c9e0bb706278293c2b1e09177b22857d55c8a080d47ac6b916e9228439040285a3bec8ba3850518b4e15448a1ef90bd2821941a0a6be3421c85dc42fe267490b5887cc44bf63afb311f89dc5c252a929749468917108aae217c228e0242e420c2b0b15824ac14561e2b0695877ac2b7615fb0aed820ec3dd60bdb06438dd03f08b406d57c28bb041a1a36c10575b8124e3c18845e7c2901b44ee2af85068699d25df0a3dad04fe8bb6453020a2b0f838a1d3df0b84a94dd46be17d7327610e7c2ce0241856162b0495828ac3c560d2b0bad856ec11f615fb055d87bac5b32d4490bb8b2e162d463c7b056685d146561d385a7c19b88c70128628d1c2e3d65870b1605599c60e1610020c2d04b4a4214169217490fa48285c3aee0bf76f1c99e1c145a16a3603c87eddd90ada852ac393b5c970e09fd0488824f4137a80052044830ac2c56092b0f95828ac3c560d2b045585d6c11f61efb0643879ec8afe41890f56831dc3afa08d9054982d94188a1d613e1a87863b50b17050482859dc3cee0a450488902241856092b0f95828ac1a5608ab0afd8321c3cf615fd4c42827f3d90b1fab0b35bd2e4145608ab0b828241410f61f070ffd859dc3cee15fd04fe82915310b093d04de9062418ee08d90b6287864658a0b98c842c7fd5be0ad7050f4b8587c92c2ce05049b77c16111a1557063f9a0d49dae1ef90642a0ce4196dd705d5828255c3f7e097f36cb94d9c2c0ade3933c3b01e4124278a6d582e0fe4a6ce6787603cb84143df217050482ad6e42b6e)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x38cad93ac77ac3f36175b0ebd857ec100e09e1068482d943bba1fcf0eb085934158a09fd066c82e0c137a1db90f6485da43c660a53256b7e1d617e20aeb0af5828ac11561f3b0add875ec2bf616870eeea94a4197a15fcd03afee64631abd58c03ac7be42d62fb997bccaf5633f6b0b090bb8bded5c84a90655eac7ded62f620d0d042f8281416ba2aad05f289b1d4769fbb58bd8b76d58b6ae42505848343410be0a0505ae8aab417ca26c70690a8ed616e272fd062887984112a3986eedac7be41a0a1f0504b7832bc16bafcc5521c87f3c13c2179ef2daf46d53369a5b5fadca8ad38b6b17ff50dab46d5336af5b9055b666d78e6a8eb570daa3d6418a6b20905c7a5cd3a36b17b7590485f5bc36beeb50600686d618020a31515ab1cd51d6a0c537b5abbad6170217817fec8751b1d6b0bff6e5a7dad7c56a17650fbb827bc2cbe175f05c78767d056a0caf0bfc8bb65d7320d0d042f82f9416ba2aad1c9bbe68446ede2b5cb9aab8e3456b17ff0607b9993056b0bff639aa72d5b96b0d0f6932672d618020a2d4b9a85d943dca09e50ae387ddc13de165f0baf85b7c171e1d9f7b9a855145db2eb9904a88343412222dcd042f87eac14d616cd050282d741456172b49a482bac3fb61f070bdd899dc5282179efb9ac233c15b20a05492065cd7174a0af77fec85e3b8e6b0a2d0b36879b50071bb358600828b417fe17ff0fff825a55f2a176504b68571c178e159705cb87ddc13de1def0b2f8797c2abe175f046f85b7c3dbe1e810ec0856b42f5a0b670629b7e557f2a1ea10ecfa155418ba1edd55eaad0d412de0bf91556b84d51faa8358f09af18d4145215454b1a82fc415d616eb0515878ac2c36175b050d833a416ca09590f34658d7d73209510686a80d38c6b2ed90ea2bae6412a20d0d042f82f945466179f7a1ab08d416ca09e10f12bb0d44ee2a928e11ac5d6c11b60a2b0695855ac11d66244f61ac5a8c12c61f4d270585f33e86b36c104ad6d0d79faa17710ea28254412221fab0435831ac14d60a2b0f15834ac2e561f07042d823ac19b61eb105b2ada245b99a0358514824445b9a086b0b26878ac10b60c0705c1876e39fab97d5048863f563dc20d0d0bcf8e8cc10bd97d58fd5821ac14d60a2b0f1585cac15d608bb066d85eed8831abd58657820152aaad3d513b8b0b53a7ab096f74eabae641a1a085f06418e3dc3a8608230ae887b1419960a530f39831e4155299d50488821ac18d61e2b06958206c12360ca906746675703aa0910f4eac2fc415d616eb0515878ac3cd6176b0eb5830c457063e630f58607562d461fab0435831ac14d60a2b0f15834ac2e56156b057587c1c180e0987047585eec17e2eb990ba28343410be1f83061882f9526921eb11519878242f3e17cd0fa68c24b85ab16a34c6a824443f56086b0535828ac3c56172b057582c6c3e0e0a9b066d82fc42e8a0b65041285f143dc60be9436266356119e0a45048887eac10d60c6b0535828ac3c560d2b0b9582bac3e0e081b067d8301c130e08eb048d8336c17e20ca9067482ea54eaa08d90fe769d562d46eb9906868217c3f060be50641a4d24726ef879151985e7d5252fc250f718278c118aacc505b28784c2af2093d0f5887a44176a08290b8c92b542eaa089519d665556161283591c7b8343410bd8555ebd283434161a085f05f2b6954195e0805064189dc42d4615fd04fe89954127a09bd0b7487ba415521ec914c0828ac3e0ec655046782264197a09110f71829ac1526582ce32ac2914c0ae37eb7c3c92b53b4abd25513b8827f44caa16e91b608306c3ab21e68e92ac9dc42bfa09fd132a85ba43dd20ba90514973fdf0aa2ed914c085f443f8a0a2b0f708316c2df66a2d0ec4823e44aa65e44fc2ac751412a2e05505b287d6c11b61e2b06958216c11d609b904bc87ac3c0ab1579053c87ac41372776b0fb56fe573eca1d36efcac7be4190ab9f90e9b6be56f3ae0bff0fff87555d9ca9ae5400a8569c3b4e17a70fd38259c2ace1d67067382b9c3dce15e70ef382f9c170e1767480aac055642a4d13754a8317411ba2a0d2d59821ec18f60a7b5aec828ac3c560d2b0fd585dac3bd6175b047d857ec3ad615db041d82aec3dd60bdb617082fc42aaa0d0d1f6d8239c16620be56b4a87d9d970a2a330be689a152692090905fc82d94104a1e66eb4ae6a543fa209957d4a859f43e9a1e34fd4ad74f4401208c5068466a56418a0c00f54ac3004145a1fff6e8aa22542bf60bfb0515834ac2ad6087b04758246c2ada25fd0b7487ba414d21e6724cc824a4198216290b3382ec43d620c6704fc829141a1a08e7061882c242ee260573041622562bfa09fd658a828ac3f56161b0bad856ec11f616e9225f831ec14f61e2b06958556c3dd60c875d58ae4e4e9aefc2504be92fd5684a0b650be682e2417e21e250abc8fb6b962b0cbb043d9f35d740244bf0f0d8246c3c560d2b5aec833ec11b6457eee8ac28b43d5aea150515821ec2df61f074a8aad765022995158600877ec17f61ffb0f15834ac1156096b04758246c2cd616e90f7482ca41a5208410510876c43d6225fb1f31604562d461d550afe827f4f9aebab1225f87cf483121d7d06868786c12360c930549878ac1a5617cd045d8236de472154cf50ac28b42c3615fb0f7482fb42bf9b215851685a8c1856162b049587cac14561e2b0695822ac2eb615bb047d857ec15761efb0643879ec541a513f5810857f413fa418922bf87ab43afa0c93054985f3416ca09091b836c0563ffec38505d3640563ffe1ef90642acce4174d8015851685a8c17feeee50f36877f418060a030f018238c19c616a704eb8775c2e1e169f056f855fc3dfe09ad0ab1877fd7dca163f61c2876dc190a1ea10686876fc17caf9e5062e8db041856e5e505fc820142dde0c6f50f287544125215b92c198216bcbcb0c0149a48a8ccb45e0cbefcf2ca60414560c2b0488821ac18d6166b0f15834ac11560cfb048d87fec5a05a1e58600830ac18b6230304206fb9752ca1db761c2858fbddcb) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe0ad4856c58857459e0adfb9682fc415d61eeb0515834ac2ed6161b0495829ec17622a0d57a67dcb615461fff058490f74b9da75c70f338762c2f160bf9058a8750c14a61e53166e8332c3b960b4d2ecb8798c16061fc2d196fa4b43b62176b0fb5823ac19d67b2d0515878ac1a56172b061582bac10f616fb067d8236c17760bfb068d8a8342dd2af0d0f747a4b63ffe1621268985a841856092b0515834ac3cd6176b0f9d856ec3dd60c870ad882fc419a2a62d6f448799c17f2de11209685dcc4cf675c6d316c5a8d16b20b451de082f33745b0c010fff874c43b829fcd049a98b0c166a1767050682f95739a346d04339344c1856162b0495828ac3c560d2b0fcd85d6c3e7615bb055d87bac190ed82d05f887a241312c5f505b2760b63ffe1771501682fe4100a1e670b338751416cab689041293e53405bffcd3ae3a4d242ca9ffcd8ec58294c2ee6de10cfe6e0bd417b287cd0615824ac14560d2b0add87bac190e0bf55160897cb0f9b3a0706007ef3617fe83f50aff8229c15ae090f044f87d7c2cfe1e7f057fb5534137e834d46e68d1b413b20a050ae7830fc141a0b5d4ea8a14231b9b0bff68fa824d4c5861735301a8283417ca99cd0aa7ae736140a0b5d6cfa6673618020a2d04b487a85d19a17714766830ac1456176b0b0d85d6c17621db10b048794416ca1fc126628256544998ecd8600828b5719a176b0fb5833ac14561e2b0b95856ac10f60aab068dbcb342dd21ee91240b1333e59b0c01051683174bb3a09ed067489205199982cd8600828b5699a0c5d2ece827b419d20a214666c21043ca2393cda66c3004145a16e90f7482885899b08410594930b42c21b8cd860082ec5d3121db0f466c3004145ab64d6ba682fc415d60a2b0bb58586c17621db157a683174bb3a09ed067482884740daf4d860085ba43dd20a21066082103ae9b0bff058490f7418ba75c70ec585e2c14a61e5306858774c749225370fd7a8d3419d6172b068d9ab743dd1a34d8ed882624a3d9834d85ff826dd46b216050b06825a43bb2f1f8e6a6c2ffc3ffe16d741fa8769baa9b0bff78c6a0fd42bfe08a7056b8243c113e1f5f0b3f82bfd829a09b751ac8581412d21dd95cfcb47d43c1a6034e0a6f4e3412d21dd90f5094d9c126a62c30b9a980d5809afa4d5b26c30ac12560a2b069585dac3dd6210f0ed87e93618020a2d5e26bb7d417621db10ffa82bac16a20a2b04208586c1442a24d8b74833a418ba09ed2ece6f1362d46176b0fb5823ac19d60a2b0f15834ac2e560aeb0f838796c11b60bbb068d82fc416121d8905e6831343dc6162505b2a413418ba1ff52e6e641362dd21ee9356e9a2f3809b0a2d0b5185dc4149a155105d885dac3ed608eb0515878ac1a560c3b065d824ec180e08db05dd82f34159a09630b4982d94156a1d45514c879d42fda1782e9c6c2ffc2a9e0a0576c685dac11d60a2b069582eedb31a7b3ef6c6c3005ab1a380905d8876c416a25ae0eac6c30ac12560a2b0695856ec3dd60c8774c6b6636c5868799301a7a63617fea2c10f9fa1e64187df18d85ff87ffc2b4e17a704b38759c19ce1ee70af38779c170e9a8d6946befd59d1b0bd91506b47d414f61e7b0fbe823f41a5608ab3c9687bac3e564d1376fa66a363ffe0ba741dc8581412d20bd95fb0ae7e3a51b1fff43fa82f65a3ea0935316182cd42ecea70d0bb587dac11d60ceb0515878ac1a56172b061582bac10f616fb05f5833ec11b60bbb05fd8346c9a2625fd0b7487ba4f65a1e67063382fe55e1a0a4d0aa883424188a1d450b3387fd51a09af0d851682fc487da63ed05e6855b5684a1d9d0b7e69c361802f30d268982ec43b62edf505a882bac10820a2b05109d5fbe61b1fff0615858ac12560b2b0f95828ac3c560d2b0b95822ac2c360c9b0fcd8596c2eb616db0f1d856ec2bf60abb0f7d8761c3dd61f1b064385e6c2c761e7b508682fc5ec1a0bf904028799c2cce17d15afa684362d461771052685544179a0bb105668324c156a16fd7670a8a63ec1b16a305f8bffd42d42860d0b1282e251be9860d851685a8c3ffe1d5505b283115301a0c675a0687b8c189a0a13040982d142dfa1667055a87fd414ea8d05048a820743cce1ead057482ea43af9b40d8b518258cb3320cc50ec185d441a5215b10adc85f441471980d851685a8c3e8a1ee30666a80343d2616fd045e82264bfdda00d8516821f4a83af5f4fffac28b42d460bb10ed887ba42ea21e8904c482d94b83a0cc50f71878a42ada087d3b9c61fd63ffefbf584338281527ea82f50aec8319c3ffe1767366bacfd73aa2d3f58ffaa142327eb1fff316185d9cd9ae264ec1fac5f64116ad1f4defaddddccc0ed1f4cefac203573f1edf5a48c830035beb17ff33038249b1beb30f705e67d7d62efa6558dafac5d442b61d5f58b5182ec43c123aed05e6717d716b20bccc2fac2c542e9a15d10f7a767d726922376ccfac34344be5e9f585ff85ffc3ffe16ff0bbf822d413cdd1f5851685a8c17fe17ff0fffa0bd410da0c6d053685f7415c616e3059387c9c3eae0cd70b0782c7c16be087f0b7f85dfc13ce0c530aa48b4a42bf60a2b0615b8bd4129eb2090f5b8e0244ee1e2f5a9b387add870a083ec17ac5ffc3ffebf750eb2befc571ea0cff05ab8303c123e155f0bdf85b9d4b6adc81324a8212414928878dc7ac2ffc3ffe154904a4a55242b4e17a704b38759c19ce15e70ef382e1c2ece1e0d0b02b8ee37eebef655d9aa96d58e6a8eb570da8314de6eaa7750bbb877bdffb2158ed3bac7ffdb6eaab7505cba4dd416cddb758fff8585d26ea1fa6d5bafff6543b2091749ba7cdd63fee1e5f7fec8293b26eb0c0172daa0dd43f029734c1bac3004145a16a34b9a85d942dca1ee504f2857942b8e15970fbb827bc2cbe175f0b6f876042b5a17ad05c78767df76a16214fdaa01d540ea0b0d0686832c410be0a0505aea4d2417ca3937133b88ddc2f3e85097cd08233c195e15457c3aac9d414560aeb058d87f6c3e0ef0c90f1a8a5042cfa1dbb0f71878ac2c9a) (ReplayFast.packedGroup 6 0x40850f5882d9410821739041085de3dfbb0aa30b5187ffc3cce0a390ea187f0c12060b030f5c8798c168aca6cfdeec30042d46e31d0f64824a414520841347982f443c8a1561398c87ac4127a0ab9065c85bf43c2633b4eeeec30043ffee31d0f7485ba4f2ba092905548799c10821d430bd487ee42d8a0a66fceec28b43ffee31d0615824ac3e560a2b0695822ac2c3615fb0f75879ec17e22a0d0584915b43dd216e93ae387b243b16178b05298794c11660d0b0ee987ccc538225370b33834a41452156d3479876743c8a1561398c824f42df9b2dd8bd8828b417fe1fff718e857fc114e0ad704878227c193e1f5f0f3f82bfc2bce0c3f04df87a84162a0be51512ae175c4ba6645062e9d71c3b160b8b0bc587e2c14a616530f298254c1a160ccb04b98774c3b961fb32ecba8d741856092b0f95828ac1a5608ab0b0d87bac3cf61ee90b7482fc415520b0905b8894dc3f5e1fd93cae834a419de156d0ea187ea43f7216c5069768d779aba0a2b0575b797417e20ceb0b958346d22ba1ee8e6aec2a8c17fee31d0b0d87ba42dd20aa948ae82fc43dd60d2b053d897f419de1d430fe18320c16061fd90f31827143f71915d8bd882ffdc63a0b09356e82dc44a6e1faeef2ec5ec417fee31d05758766c17e20b0905b8894dc3f5e85b905ffb8c743c361e2b042d9ab7524ba1eb10be8828e419de15b90ea18240c3f85925df18eb1173c4bb0bff718e82fe4100a0cef0fd7a1174f2ba161b068d828ac2e560c2b0575833ac17e217d10f58b11763aa24298c22ef8c7418ba725cdc2ec28b417fee31d0bf8bbe7417f20805067787ebc12a21d454fce9e57418ba5d9d0b76827b5f0aa0ce8cfcec932c3c35ef9d8bd8828b417fee31d33228317412ba75c70ec582e2c2f161f8b05298594c3ca6095304398342c1996088b0ee98772c3f660b712ecb85d35133a0cef041ca667418561f2b0515822ac2c361e7b0f7485ba4f2ba1ec9063487ebd8b3b156d0641824e43c520a45347966677c63af19d0bb5a96e419d5899d8ea1a17d3e33b0bff434e828ac3e0e1587774e82b443d621e9104a89679c19061faef74ec5a8c17fe2d6d166e8310cab7e0cef04f187b8c104a30b10f4961a7618020bff718e8586c3dd216e90f64aa7b43d620ad105108b5b459ba08410f61820e4125216290fd79a3cc148a0938f64ec2ffc3ffee31d788e879942aca39010629b47d43e0e0887064385a1c2bfe08a7056b8243c1a1e089f064f87d7c2cfe1e7f057f85bfc2bce0a2b0f15834ac115660350b9a832ac2ed6161b0ed5824ac14f615eb658e8e0243fea0bb10ed8b55b42a9eaf4d062e96acd059a0bf0e58ec2ffc136ebdb90b028783412d2b9f8f18ec5ffd71da155ee18ec2ffc3ffeb51d73b685524129268c30ad385e9c12ce1d6779b66d4762ffe1fff047f833fc3c4e1d5704078787c12be0bbf0b73a96d4ffaa1e4904b4b87b3e23b0bff0bff87ffd1dda0b7f0bbf87dfc11fe0cff0f138249c3aae0b5704078303c3c3e091f04af8557c177e17bf0b73903dd4b6a7fd568fa825a4126a1f350e9fa07b5c3da1ea16e0e82fe4100a1f6f0ed7973b4b15a38e73b1282fc3b83bfbed5b26828b42d469fed0bb587dac11d60ceb3d96828ac3c560d2b0b9582bac10f61e5b046d82fec1a360bf1150687ba42dd24299356e82ca42ada15890ece82d942dfa0a13066267fb617621db10ffaa5fb55e9a161b051582bac421d97ed8bff831759d1a16bf05f2b2ab3f7db17710bf8b77b418ba6495047e85b743efa087b0f3d97f54f25a0a2b045582ec42c361f2b54f6833a3bbdb17ff44f6828ac1856b5ed0fb7bd7b63feac5ecdaf6c3004b15a0bb10ed887944a9a1c5ed8bd8904b43a8695b9133685e2d0bea3a7ad4f6c30043ca22aecc4f6c5dac17621db10f28858253ad9e1ed8bff82adc2c0a9df4c0f6c5ffc3df20c85048285c14156e1f6f4e1c876bb1ddbbdf566a6b9db571daa8ed0f7c82995a3eae9f5346198b0df9da1fff0ad385e9c12ce1d670f738779c170e1767417682e9d7372bdb8c176c28c5c2d9fced85ffa0fd4c06a15ff045382b5c121e0d0f044f8327c3ebe0aff7c76826dc190a996d0aa77e3b78472a358dc76c2ffc3ffe08df41fa82d9b51db0bff0fffb3db42b4e17a70fd38259c2ace1d67067382b9c3dce09e70af38779c170e8a6d4d4673db617fe83f506878327c2dfe936d7db679db617fe1fff0effa0fd417cdfb6d85ff87ffdbada15a70bd38259c3ace0ce779b6c579c3bce0b874d4664db617fe0a3170b6a0fd43bfe0d0f046fb75b62d86fbccceb6c30042c36175b0b7482d943f8209592662755b618020bff4cb6857e42ff20cef0fd787f443aa20840ccb6c2d742d86b16d0ab2b47d46a1e62c2d8b6fef3414cad98d68fa785b617fe1fff0ad385e9c3f4e09670ab38759c16ce0ce7057387b9c13ce15e70ef382f9c170e0c53453687be414ca0c8568fa9930cc586879962a4729b612261ee2c536c7ffc2d86d54d0473bb1b505ea346d0aec8281418ce1fff0bb382d7567e9ec6d8b5187ffc126a62c3059a85d9c141a0be55ce68d1b410cef0ad0bb8ba6b5ff5a4d130615858ac14561e2b0bb585d6c2b760abb0ad8878242c1226ed05e67feb6180216a30fff876c42ed61f6b0475833acf65a58ad0515878ac1a56172b06338799c1856095b043d82fac19f608db05dd82fec1a360bf9150687ba5db5a0bcd62d6879442c12084105b285a4c7a15edad851685a8c3aaa20090b268242416ca0a930b7e82fb43d79c5ad8fff87b341a120c450ea2a34142ccde9ad8600a42b5155aa6ad0515855ac1976087b1506a7ab417620ceb2c5685cac1a36203ccf56c58255e9a091b068d834ac2e5608db05dd833adabea0b64d356c7ffc2ed6161b05d89d8955e9a1667062e82015955b9349151962ab6145a16a30615858ac12561f2b0515878ac1a5608ab0bb58586c2eb615bb0afd8556c190e1e7b05d88a8343c1216090b7482f3416ca16930abc878943dc61fa90aac855b43e7a16fcf856e8cb415a2))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x92915767e7f6145a16a30bff87555c63a0c2b0b15824ac3e560a2b0f15834ac1156161b0bad854ec11f615fb0aad87bec190e1e7b1c808a835e23a1ee90b74b73f43eded2fd0ed7834a41452156d0fd4876742dfa4bf50f5e82d9412c615890f1274bf615460b1520968750c2e1a75c7133685ad58a09dcfd851685a8c2ffee31d3cae831a417521daf0ab6875b417da1e290b7e9a3cc3afa091304b182094aa727304d47ec5ffdc63a0bf9040287dbc3b5e58ad1c73abdf418561f2b0515822ac2c361e7b15069e5735efbe31d5ebe8317415fa6495047e85b743efa087b063d829ecbfaa0a2b0f15834ac3fd6161b064d8596c2eb61dab0eb58566c3e360c8706748e204810a54f4debef8c74bcba795d1c808786c12361e2b069582fac10b608db6cbe8751412a20b650684ada243d61d97df18e82fc4810a4298d4bef8c742a7648ad0b9d7c5f617fe17ff0aff8229c15ae090f044f87d7c2cfe1f7f301abb275963a15f5673ec343574f98e7d85ffa8d651eb2154f0686ae734137da67d85ff87ffc1a1e83f50fd36e9f617fe1fff04b48d1b5a3ea093574fa98b0cd1861dcd0ae6827342baabc7d0687822d43f4dbc7d8b5187ffdc63ab2dd64dc822d42b4e17a704b38559c3ace0ae70ef382e1c2ece08e705f2af6f42c424d130450832c5bc220c2b0b15824ac3e5617730515878ac1a5608ab0529877ac2c360c9b0afd876ac2b361d870f7587c6c190e1e7b0ec58a834eb8e269f05fc820143cce16677ede82fc5bd121fc54c0682d1418221de90f7182ea43cfa1758fedec75141a11bdbd8fffb8c75967a17f1535e830ac3e560a2b04558586c3cf62a0d0f7485ba43d92a9bd05fc820143cce795d0b336a6f6145a1fff718e89beceb8e1d8b05c585e2c3f160a530b298794c12a6087304458774c3f6629c144ce8799c1072795d0634b16742ccda6bd840087ffdc63ae0bd137d8317412ba75c70ec582e2c2f161f8b05298594c3ca609530bb98342c1996097304458774c3b961fb36f088a704bb2e899d0f33820e4b15a98bd0b338320c3f8655bf05c682904176998bd8600b8c7412a21d456eee87ac43fa2fb3d049482103c17b0c010fffb8c7417f208050f338599cb15a09510ea287ac43fa208410494becf43dd20ce91506855e4d4ba087afd9ec786c12361e2b06958216c11b69848e59ec7ffdc63af9dd629e82fe43cce58ad1c7382fc41612456d0be89d71c3b861eb10ec585e2c3d220a530f298342c3ba60bb50bc68a7038a7bf93d062e89bebf27b1fff718eb18f417e20aeb1c73828ac3cce161b20968750ceb8e266d0ec582e2c2f161f8b42fa8294c2ca61e5304a98342c12e61dd30fd98a7044a6e16670fecb77738c7b0c010fffb8c741612456d3ae38762c1716178b0fc58294c2ca61e5304a9822cc1a160ccb04b98774c3e661dcb0fd98a704bb2e25370b3387f65bbba161b0f0d8246c1a360a2b0f15834ac2e561d9b062d87c1c10b60987046d82fec19d6fbdd77ee85f443f8a) (ReplayFast.packedGroup 4 0x9a8d5441ae20d9cf9f283cc41af6e533ea8f58c941c2ffd510698835c41b920d4b6ab8f53461980d507eaec9d0aff8243c113e1f5f057f857d51cf9e483d441a620d71060969618ea220b710717ff66a682d5b310717ff533e8303b510717ff73b6833fb110717ff0b61bc5f5937283f50f9a823fc3c4e1d5704078787c123e095f05df85efc2fbe1d3f70f687a843feae31d547ebe7f532060c5d057e9925411fa16dd046e87df4f25a087b063d829ec2cf65fd50515878ac1a56172b0ff58586c1936165b0bad876ac3ad60a1b0acd8296c3c0e1eeb0f8d8321c2f360ce92a7ab8c742ee263f4cc81c5ffdc63ae6031c80833f43e0e0a870b43979741456172b045587dbc2c360c9b044d857ad07fa95fd05f8876bdebda164546829c814d1e5e6038600b8c75e23a9ffd2c568e39d52fabffd0bb8982143d621fc10b8682105a8061ee93e4c8586c3c360a2b0f15856ac15561611056082ea42f8a161505b285d153005d4038516b8c74165216294c01831a41752156d22cc9b3d330070a2d718e85ba42c360a2b0ad582c6c1336087b0b08877a42ada17c5053e85d637ffb0bf10be8b6ff33ffb17ff0fb7b0ff43b5eebfd0b0d8346c1456172b0575833ac2e7683fd05f885a25b7fb1eb1718e8924bd7fb1ee90b74acff41456153b697e6cff7c63af5ed0b22a3414ba5a68f2e1feff7f507fb17f17af67f7f72bfa161b068d828ac2e560aeb067585cec17e2170d0ba8afa232bfb0c01718e87ba42dd2)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x1f591a36a110c2f4e09670eb38339c3dce15e70ef38576418cec0430bb36110e17febf830fac8d1b481ee83f504ec857fc121e089f0faf859fc15fe15cf061fb010e140a0b5d2945b4fd37f070bff4c41b47d4126ae9f556faafa0c3df216650f32bc4742beaa38352daaf6e51eb262c33461834342baa25f3301aa0fd42bfe090f044f87d7c15fe8e7cd1c1c5ffd510609690642b560c11fe1e270eab8203c3c3e095f05dfae7e4156dd58385ff98b0cd186f183301aa0fd42bfe08a7056b8243c113e1f5f057fbe3b4136df1838fffaa20c2b4e17a704b38759c3bce0b875cfc82e9b7d070bff0bff87ffd5106b88349418569c2f4e09670eb38339c2dce15e70ef382e1d71eaec9d059a857d5e506) (ReplayFast.packedGroup 0 0x5ff87ffd7f06))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 2 ||| neg 32 ||| neg 38 ||| neg 43 ||| neg 60 ||| pos 70 ||| neg 71 ||| neg 77 ||| neg 96 ||| pos 100 ||| pos 107 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 2 ||| neg 32 ||| neg 38 ||| neg 43 ||| neg 60 ||| pos 70 ||| neg 71 ||| neg 77 ||| neg 96 ||| pos 100 ||| pos 107) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {f : Nat → Bool} (m : CertH5.Model f) (extraU0 : Valid f (neg 56)) (extraU1 : Valid f (neg 48)) (extraU2 : Valid f (pos 38)) (extraU3 : Valid f (neg 8)) :
    Replay.Claims f s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed313Bank.Shared0.bankLink m extraU0 extraU1 extraU2 extraU3)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 2 ||| neg 32 ||| neg 38 ||| neg 43 ||| neg 60 ||| pos 70 ||| neg 71 ||| neg 77 ||| neg 96 ||| pos 100 ||| pos 107)) (b2 : f 2 = true) (b32 : f 32 = true) (b38 : f 38 = true) (b43 : f 43 = true) (b60 : f 60 = true) (b70 : f 70 = false) (b71 : f 71 = true) (b77 : f 77 = true) (b96 : f 96 = true) (b100 : f 100 = false) (b107 : f 107 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [5, 65, 77, 87, 121, 140, 143, 155, 193, 200, 214] := by
    by_contra hno
    have : (neg 2 ||| neg 32 ||| neg 38 ||| neg 43 ||| neg 60 ||| pos 70 ||| neg 71 ||| neg 77 ||| neg 96 ||| pos 100 ||| pos 107).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 5 : Nat) ||| 2 ^ 65 ||| 2 ^ 77 ||| 2 ^ 87 ||| 2 ^ 121 ||| 2 ^ 140 ||| 2 ^ 143 ||| 2 ^ 155 ||| 2 ^ 193 ||| 2 ^ 200 ||| 2 ^ 214).testBit k = false
      have h5 : (2 ^ 5 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h77 : (2 ^ 77 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h87 : (2 ^ 87 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h121 : (2 ^ 121 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h140 : (2 ^ 140 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h143 : (2 ^ 143 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h155 : (2 ^ 155 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h200 : (2 ^ 200 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h214 : (2 ^ 214 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h5, h65, h77, h87, h121, h140, h143, h155, h193, h200, h214]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 5/2=2 by decide, show 5%2=1 by decide] at ek; simp [b2] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 77/2=38 by decide, show 77%2=1 by decide] at ek; simp [b38] at ek
  · rw [show 87/2=43 by decide, show 87%2=1 by decide] at ek; simp [b43] at ek
  · rw [show 121/2=60 by decide, show 121%2=1 by decide] at ek; simp [b60] at ek
  · rw [show 140/2=70 by decide, show 140%2=0 by decide] at ek; simp [b70] at ek
  · rw [show 143/2=71 by decide, show 143%2=1 by decide] at ek; simp [b71] at ek
  · rw [show 155/2=77 by decide, show 155%2=1 by decide] at ek; simp [b77] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 200/2=100 by decide, show 200%2=0 by decide] at ek; simp [b100] at ek
  · rw [show 214/2=107 by decide, show 214%2=0 by decide] at ek; simp [b107] at ek

end Packed313Bank.L1Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed313Bank.L1Proof : Packed313Bank.R0.H2 := by
  intro s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 u2 u3 jall
  let p : Path := fun i => (s i, q i)
  have g : Good p := by
    refine ⟨?_, adj⟩
    intro i j h
    exact inj i j (congrArg Prod.fst h) (congrArg Prod.snd h)
  obtain ⟨w, d, h⟩ := projection p g
  have cnt : jumps (List.ofFn s) = 5 := by
    rw [sh]
    simp only [List.append_assoc,jumpsRun,stepRun,lastRun]
    decide
  have eq : jumps (List.ofFn s) = changes (p 0).1 (tailSides p 0 51 rfl) := by
    rw [List.ofFn_succ,jumps]
    apply congrArg (changes (s 0))
    unfold tailSides
    apply congrArg List.ofFn
    funext i
    apply congrArg s
    exact Fin.ext (by simp)
  rw [←eq,cnt] at h
  have ne : (p 0).1 ≠ (p 51).1 := by
    have i := congrArg List.head? sh
    have j := congrArg List.getLast? sh
    rw [List.ofFn_succ] at i
    rw [List.ofFn_succ_last, List.replicate_succ' (n:=f)] at j
    simp [List.replicate_succ] at i
    simp [List.getLast?_append] at j
    simp [p, i, j]
  have dbl : ∀ x ∈ CertH5.ports, Double p x := fun x hx => by
    have lt : x < 64 := by simp [CertH5.ports] at hx; omega
    have hx' : x ∈ ([0,12,48,60,31] : List Nat) := by
      simpa [CertH5.ports, or_assoc, or_left_comm, or_comm] using hx
    exact (h.ports x).mp (Carries.port (has x hx') lt h)
  have sub : CertH5.ports ⊆ d := fun x hx => (h.ports x).mpr (dbl x hx)
  have nd : CertH5.ports.Nodup := by decide
  have r : d ⊆ CertH5.ports := by
    intro x hx
    apply Classical.byContradiction
    intro out
    have a := (List.nodup_cons.mpr ⟨out, nd⟩).length_le_of_subset (List.cons_subset.mpr ⟨hx, sub⟩)
    rw [h.size] at a
    exact (show ¬ (x :: CertH5.ports).length ≤ 5 by simp [CertH5.ports]) a
  have sh5 : Sheet p 5 w CertH5.ports :=
    ⟨g, h.nd, nd, h.seen, fun x => ⟨dbl x, fun z => r ((h.ports x).mpr z)⟩, rfl, h.area, h.balance⟩
  have ph : Physical w p := ⟨g, sh5, ne, dbl⟩
  have m := ph.model (geometry sh5 (by simp [CertH5.ports, List.subset_def]))
  have extraU0 : Valid (assign p) (neg 56) := by
    apply CertH5.negOk
    rw [show (56 : Nat) = CertH5.slot 55 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u0.mp ⟨i, (coord (q i) 55 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have extraU1 : Valid (assign p) (neg 48) := by
    apply CertH5.negOk
    rw [show (48 : Nat) = CertH5.slot 47 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u1.mp ⟨i, (coord (q i) 47 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have extraU2 : Valid (assign p) (pos 38) := by
    apply CertH5.posOk
    rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u2.mpr trivial
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have extraU3 : Valid (assign p) (neg 8) := by
    apply CertH5.negOk
    rw [show (8 : Nat) = CertH5.slot 7 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u3.mp ⟨i, (coord (q i) 7 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have result := Packed313Bank.L1Data.last (assign p) (Packed313Bank.L1Data.link m extraU0 extraU1 extraU2 extraU3)
  have b2 : assign p 2 = true := by
    rw [show (2 : Nat) = CertH5.slot 1 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (1, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 1 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b32 : assign p 32 = true := by
    rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b38 : assign p 38 = true := by
    rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (37, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b43 : assign p 43 = true := by
    rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b60 : assign p 60 = true := by
    rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b70 : assign p 70 = false := by
    rw [show (70 : Nat) = CertH5.slot 5 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (5, false, false) (by decide)).mp ⟨i, (coord (q i) 5 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b71 : assign p 71 = true := by
    rw [show (71 : Nat) = CertH5.slot 6 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (6, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 6 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b77 : assign p 77 = true := by
    rw [show (77 : Nat) = CertH5.slot 12 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (12, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 12 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b96 : assign p 96 = true := by
    rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b100 : assign p 100 = false := by
    rw [show (100 : Nat) = CertH5.slot 35 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (35, false, false) (by decide)).mp ⟨i, (coord (q i) 35 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b107 : assign p 107 = false := by
    rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (42, false, false) (by decide)).mp ⟨i, (coord (q i) 42 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact Packed313Bank.L1Data.block (assign p) result b2 b32 b38 b43 b60 b70 b71 b77 b96 b100 b107


theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 :=
  (Packed313Bank.R0.main Packed313Bank.L0Proof Packed313Bank.L1Proof)
