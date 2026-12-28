import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
def pivot (x y : Nat) := ((x &&& (y >>> 1)) &&& ((2^1004-1)/3)).log2 / 2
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

namespace CertH5.Sinz
open Wedge Q7.OrbitH5 CertH5
def badCols : List Nat := [3, 5, 6, 9, 10, 17, 18, 20, 24, 33, 34, 36, 39, 40, 43, 45, 46, 51, 53, 54, 57, 58]
def kCap : Nat := 5
def holeVar (i : Nat) : Nat := 281 + i
def sVar (i j : Nat) : Nat := 303 + 5 * i + j
def multE1 (z : Nat) : Nat := (adjacent 31 z).toNat

theorem chargeE1 (w l : List Nat) :
    l.countP (fun z => decide (0 < multE1 z)) +
    l.countP (fun z => !w.contains z && decide (multE1 z = 0)) ≤
      missing w l + (l.filter w.contains).countP (adjacent 31) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,multE1,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 31 z) with a|a <;>
      simp only [a,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false,
        if_pos (by decide : (0 : Nat) < 1),
        if_neg (by decide : ¬ (0 : Nat) < 0),
        if_pos (by decide : (0 : Nat) = 0),
        if_neg (by decide : ¬ (1 : Nat) = 0)] <;> omega

theorem badCols_bound {p : Path} {w d} (h : Sheet p 5 w d) (hp0 : 31 ∈ d) :
    badCols.countP (fun x => !w.contains x) ≤ kCap := by
  have nine : missing w (columns false) ≤ 9 := by
    have a := (h.capacity.2 false).2
    rw [List.countP_eq_length_filter] at a
    unfold missing columns; rw [List.filter_filter]
    simp only [emptyCols,cube,shade,List.filter_filter] at a
    simpa only [Bool.and_comm,show cap 5 = 9 by decide] using a
  have paid := chargeE1 w (columns false)
  have cov : (columns false).countP (fun z => decide (0 < multE1 z)) = 6 := by decide +kernel
  have deg : ((columns false).filter w.contains).countP (adjacent 31) ≤ 2 :=
    Nat.le_trans (Wedge.subsetCount _ _ _ (by decide)) (h.degree 31 hp0)
  have sub : badCols.filter (fun x => !w.contains x) ⊆
      (columns false).filter (fun z => !w.contains z && decide (multE1 z = 0)) := by
    intro x hx
    simp only [List.mem_filter, Bool.and_eq_true] at hx ⊢
    have hm : x ∈ columns false ∧ multE1 x = 0 := by
      have : ∀ y ∈ badCols, y ∈ columns false ∧ multE1 y = 0 := by decide
      exact this x hx.1
    exact ⟨hm.1, hx.2, decide_eq_true hm.2⟩
  have nd : (badCols.filter (fun x => !w.contains x)).Nodup :=
    (show badCols.Nodup by decide).sublist List.filter_sublist
  have le1 := List.Nodup.length_le_of_subset nd sub
  rw [← List.countP_eq_length_filter, ← List.countP_eq_length_filter] at le1
  unfold kCap; omega

def prefCount (w : List Nat) (i : Nat) : Nat :=
  (badCols.take (i + 1)).countP (fun x => !w.contains x)

theorem prefCount_succ (w : List Nat) (i : Nat) (hi : i + 1 < badCols.length) :
    prefCount w (i + 1) = prefCount w i + (if !w.contains (badCols.getD (i + 1) 0) then 1 else 0) := by
  unfold prefCount
  rw [List.take_succ_eq_append_getElem hi, List.countP_append, List.countP_singleton]
  have hg : badCols.getD (i + 1) 0 = badCols[i + 1] := by simp [List.getD_eq_getElem?_getD, hi]
  rw [hg]

theorem prefCount_le_total (w : List Nat) (i : Nat) :
    prefCount w i ≤ badCols.countP (fun x => !w.contains x) := by
  unfold prefCount
  have hsub := (List.take_sublist (i + 1) badCols).filter (fun x => !w.contains x)
  simpa only [List.countP_eq_length_filter] using hsub.length_le

noncomputable def extAssign (p : Path) (w : List Nat) (n : Nat) : Bool :=
  if n ≤ 280 then assign p n
  else if n < 303 then !w.contains (badCols.getD (n - 281) 0)
  else decide (((n - 303) % 5) + 1 ≤ prefCount w ((n - 303) / 5))

theorem ext_hole (p : Path) (w : List Nat) (i : Nat) (hi : i < 22) :
    extAssign p w (holeVar i) = !w.contains (badCols.getD i 0) := by
  unfold extAssign holeVar; rw [if_neg (by omega), if_pos (by omega), show 281 + i - 281 = i by omega]

theorem ext_s (p : Path) (w : List Nat) (i j : Nat) (hj : j < 5) :
    extAssign p w (sVar i j) = decide (j + 1 ≤ prefCount w i) := by
  unfold extAssign sVar
  rw [if_neg (by omega), if_neg (by omega)]
  have h1 : (303 + 5 * i + j - 303) % 5 = j := by omega
  have h2 : (303 + 5 * i + j - 303) / 5 = i := by omega
  rw [h1, h2]

structure SinzModel (p : Path) (w : List Nat) : Prop where
  ph : Physical w p
  bound : badCols.countP (fun x => !w.contains x) ≤ kCap

namespace SinzModel
variable {p : Path} {w : List Nat} (sz : SinzModel p w)
include sz

set_option maxRecDepth 32768 in
theorem lift {c : Nat} (hlt : c < 2 ^ 562) (hc : Valid (assign p) c) :
    Valid (extAssign p w) c := by
  obtain ⟨k, tk, ek⟩ := hc
  have hk : k < 562 := by
    by_contra hge
    have h1 : 2 ^ 562 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
    have h2 : c.testBit k = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt h1)
    exact Bool.noConfusion (h2.symm.trans tk)
  refine ⟨k, tk, ?_⟩
  unfold extAssign; rw [if_pos (by omega)]; exact ek

theorem holeEC (i : Nat) (hi : i < 22) :
    Valid (extAssign p w) (pos (slot (badCols.getD i 0) 0) ||| pos (slot (badCols.getD i 0) 1) ||| pos (holeVar i)) := by
  by_cases hw : w.contains (badCols.getD i 0) = true
  · have hlt : badCols.getD i 0 < 64 := by
      have : ∀ idx < 22, badCols.getD idx 0 < 64 := by decide
      exact this i hi
    have hpr : present (assign p) (badCols.getD i 0) :=
      (sz.ph.present_iff hlt).mpr (List.contains_iff_mem.mp hw)
    rcases hpr with h0 | h1
    · apply left; apply left; apply posOk; unfold extAssign slot; rw [if_pos (by omega)]; exact h0
    · apply left; apply right; apply posOk; unfold extAssign slot; rw [if_pos (by omega)]; exact h1
  · apply right; apply posOk; rw [ext_hole p w i hi]
    rcases Bool.eq_false_or_eq_true (w.contains (badCols.getD i 0)) with ht | hf
    · exact (hw ht).elim
    · simp only [hf, Bool.not_false]

theorem scInitC : Valid (extAssign p w) (neg (holeVar 0) ||| pos (sVar 0 0)) := by
  by_cases h0 : (!w.contains (badCols.getD 0 0)) = true
  · apply right; apply posOk; rw [ext_s p w 0 0 (by decide)]
    have hp : prefCount w 0 = 1 := by
      unfold prefCount
      rw [show badCols.take (0 + 1) = [badCols.getD 0 0] by decide, List.countP_singleton]
      simp only [h0, if_true]
    simp [hp]
  · apply left; apply negOk; rw [ext_hole p w 0 (by decide)]; exact h0

theorem scZeroC (j : Nat) (hj : 1 ≤ j ∧ j < 5) : Valid (extAssign p w) (neg (sVar 0 j)) := by
  apply negOk; rw [ext_s p w 0 j hj.2]
  have hp : prefCount w 0 ≤ 1 := by
    unfold prefCount
    rw [show badCols.take (0 + 1) = [badCols.getD 0 0] by decide, List.countP_singleton]
    split <;> omega
  simp; omega

theorem scStep1C (i : Nat) (hi : 1 ≤ i ∧ i < 21) :
    Valid (extAssign p w) (neg (holeVar i) ||| pos (sVar i 0)) := by
  by_cases hb : (!w.contains (badCols.getD i 0)) = true
  · apply right; apply posOk; rw [ext_s p w i 0 (by decide)]
    have hs := prefCount_succ w (i - 1) (by simp [badCols]; omega)
    rw [show i - 1 + 1 = i by omega, hb, if_pos rfl] at hs
    simp; omega
  · apply left; apply negOk; rw [ext_hole p w i (by omega)]; exact hb

theorem scPropC (i j : Nat) (h : 1 ≤ i ∧ i < 21 ∧ j < 5) :
    Valid (extAssign p w) (neg (sVar (i - 1) j) ||| pos (sVar i j)) := by
  by_cases hs : j + 1 ≤ prefCount w (i - 1)
  · apply right; apply posOk; rw [ext_s p w i j h.2.2]
    have hsucc := prefCount_succ w (i - 1) (by simp [badCols]; omega)
    rw [show i - 1 + 1 = i by omega] at hsucc
    simp; omega
  · apply left; apply negOk; rw [ext_s p w (i - 1) j h.2.2]; simp [hs]

theorem scIncC (i j : Nat) (h : 1 ≤ i ∧ i < 21 ∧ 1 ≤ j ∧ j < 5) :
    Valid (extAssign p w) (neg (holeVar i) ||| neg (sVar (i - 1) (j - 1)) ||| pos (sVar i j)) := by
  by_cases hb : (!w.contains (badCols.getD i 0)) = true
  · by_cases hs : j ≤ prefCount w (i - 1)
    · apply right; apply posOk; rw [ext_s p w i j h.2.2.2]
      have hsucc := prefCount_succ w (i - 1) (by simp [badCols]; omega)
      rw [show i - 1 + 1 = i by omega, hb, if_pos rfl] at hsucc
      simp; omega
    · apply left; apply right; apply negOk; rw [ext_s p w (i - 1) (j - 1) (by omega)]
      rw [show j - 1 + 1 = j by omega]; simp [hs]
  · apply left; apply left; apply negOk; rw [ext_hole p w i (by omega)]; exact hb

theorem scCapC (i : Nat) (hi : 1 ≤ i ∧ i < 22) :
    Valid (extAssign p w) (neg (holeVar i) ||| neg (sVar (i - 1) 4)) := by
  by_cases hb : (!w.contains (badCols.getD i 0)) = true
  · apply right; apply negOk; rw [ext_s p w (i - 1) 4 (by decide)]
    have hsucc := prefCount_succ w (i - 1) (by simp [badCols]; omega)
    rw [show i - 1 + 1 = i by omega, hb, if_pos rfl] at hsucc
    have hle := (prefCount_le_total w i).trans sz.bound
    unfold kCap at hle; simp; omega
  · apply left; apply negOk; rw [ext_hole p w i (by omega)]; exact hb
end SinzModel
end CertH5.Sinz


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


namespace Packed33Bank.R0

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
     q i = (fun h => n.testBit h.val) ∧ q j = (fun h => n.testBit h.val)) → ((∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i = s 0) ↔ True) →
((∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) ↔ False) →
  (∀ z ∈ ([(55,true,true),(35,true,true),(3,false,true),(39,false,false),(31,false,true),(37,true,false),(41,false,true),(41,true,false),(19,false,true),(38,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
     q i = (fun h => n.testBit h.val) ∧ q j = (fun h => n.testBit h.val)) → ((∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i = s 0) ↔ True) →
((∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) ↔ False) →
  (∀ z ∈ ([(55,true,false),(35,true,true),(3,false,true),(39,false,false),(31,false,true),(37,true,false),(41,false,true),(41,true,false),(19,false,true),(38,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro A B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
  by_cases en : ∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ (s i == s 0) = true
  · exact A s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun _ => rfl, fun _ => en⟩
      · exact jall z hmem)
  · exact B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun h => False.elim (en h), fun h => by cases h⟩
      · exact jall z hmem)

end Packed33Bank.R0


namespace Packed33Bank.R1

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
     q i = (fun h => n.testBit h.val) ∧ q j = (fun h => n.testBit h.val)) → ((∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i = s 0) ↔ True) →
((∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) ↔ False) →
  (∀ z ∈ ([(31,true,true),(55,true,true),(35,true,true),(3,false,true),(39,false,false),(31,false,true),(37,true,false),(41,false,true),(41,true,false),(19,false,true),(38,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
     q i = (fun h => n.testBit h.val) ∧ q j = (fun h => n.testBit h.val)) → ((∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i = s 0) ↔ True) →
((∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) ↔ False) →
  (∀ z ∈ ([(31,true,false),(55,true,true),(35,true,true),(3,false,true),(39,false,false),(31,false,true),(37,true,false),(41,false,true),(41,true,false),(19,false,true),(38,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → Packed33Bank.R0.H1 := by
  intro A B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
  by_cases en : ∃ i, q i = (fun h : Fin 6 => (31 : Nat).testBit h.val) ∧ (s i == s 0) = true
  · exact A s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun _ => rfl, fun _ => en⟩
      · exact jall z hmem)
  · exact B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun h => False.elim (en h), fun h => by cases h⟩
      · exact jall z hmem)

end Packed33Bank.R1


namespace Packed33Bank.R2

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
     q i = (fun h => n.testBit h.val) ∧ q j = (fun h => n.testBit h.val)) → ((∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i = s 0) ↔ True) →
((∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) ↔ False) →
  (∀ z ∈ ([(7,true,true),(31,true,true),(55,true,true),(35,true,true),(3,false,true),(39,false,false),(31,false,true),(37,true,false),(41,false,true),(41,true,false),(19,false,true),(38,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
     q i = (fun h => n.testBit h.val) ∧ q j = (fun h => n.testBit h.val)) → ((∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i = s 0) ↔ True) →
((∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) ↔ False) →
  (∀ z ∈ ([(7,true,false),(31,true,true),(55,true,true),(35,true,true),(3,false,true),(39,false,false),(31,false,true),(37,true,false),(41,false,true),(41,true,false),(19,false,true),(38,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → Packed33Bank.R1.H1 := by
  intro A B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
  by_cases en : ∃ i, q i = (fun h : Fin 6 => (7 : Nat).testBit h.val) ∧ (s i == s 0) = true
  · exact A s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun _ => rfl, fun _ => en⟩
      · exact jall z hmem)
  · exact B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun h => False.elim (en h), fun h => by cases h⟩
      · exact jall z hmem)

end Packed33Bank.R2

namespace Packed33Bank.Shared0
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def bank : Replay.Store :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 2348851203)))) (.fork (.fork (leaf 4496334851) (.fork (leaf 738254851) (leaf 1275125763))) (.fork (leaf 4496351235) (.fork (leaf 2348900355) (leaf 4496384003))))) (.fork (.fork (.fork (leaf 4496449539) (leaf 4496580611)) (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9329221763) (leaf 10939834499)))) (.fork (.fork (leaf 13087318147) (.fork (leaf 9329238147) (leaf 10939850883))) (.fork (leaf 13087334531) (.fork (leaf 9866141827) (leaf 10939883651)))))) (.fork (.fork (.fork (.fork (leaf 13087367299) (leaf 13087432835)) (.fork (leaf 955748349207967563039883952259) (.fork (leaf 11545744547843) (leaf 20341837570051)))) (.fork (.fork (leaf 37934023614467) (.fork (leaf 37934560485379) (leaf 37935634227203))) (.fork (leaf 77524764762243) (.fork (leaf 81922811273347) (leaf 90718904295555))))) (.fork (.fork (.fork (leaf 108311358775427) (.fork (leaf 12645390409731) (leaf 21441483431939))) (.fork (leaf 39033669476355) (.fork (leaf 39034206347267) (leaf 39035280089091)))) (.fork (.fork (leaf 78624276406403) (.fork (leaf 83022322917507) (leaf 91818415939715))) (.fork (leaf 83022725570691) (.fork (leaf 91819355463811) (leaf 109411541508227))))))) (.fork (.fork (.fork (.fork (.fork (leaf 109412615250051) (leaf 1122313)) (.fork (leaf 13745036271623) (.fork (leaf 22541129293831) (leaf 40133315338247)))) (.fork (.fork (leaf 40133852209159) (.fork (leaf 40134925950983) (leaf 13745036271621))) (.fork (leaf 22541129293829) (.fork (leaf 40133315338245) (leaf 40133852209157))))) (.fork (.fork (.fork (leaf 40134925950981) (.fork (leaf 40133852274697) (leaf 92918464454791))) (.fork (leaf 92919001325703) (.fork (leaf 110512261111943) (leaf 92918464454789)))) (.fork (.fork (leaf 92919001325701) (.fork (leaf 110512261111941) (leaf 110512261243017))) (.fork (leaf 118482109704489460334379140) (.fork (leaf 1138699) (leaf 14844279480323)))))) (.fork (.fork (.fork (.fork (leaf 14844413698051) (leaf 23641312026627)) (.fork (leaf 85221614641283) (.fork (leaf 85221748859011) (leaf 94018647187587)))) (.fork (.fork (leaf 111610833232003) (.fork (leaf 1155085) (leaf 15944059559941))) (.fork (leaf 24740152582149) (.fork (leaf 24740957921293) (leaf 81000834017453136196747268))))) (.fork (.fork (.fork (leaf 112710479126669) (.fork (leaf 112711552868493) (leaf 112710479093893))) (.fork (leaf 112711552835717) (.fork (leaf 112711552966797) (leaf 119690002524450360552145028)))) (.fork (.fork (leaf 1171471) (.fork (leaf 17043571204103) (leaf 25839664226311))) (.fork (leaf 43431850270727) (.fork (leaf 25840603766799) (leaf 43432789811215)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 43433863553039) (leaf 81605370723245044522893318)) (.fork (leaf 96217938927759) (.fork (leaf 113810124972175) (leaf 113811198713999)))) (.fork (.fork (leaf 113810124955783) (.fork (leaf 113811198697607) (leaf 113811198828687))) (.fork (leaf 1187857) (.fork (leaf 82208726765350394861289480) (leaf 82209907429028706310520840))))) (.fork (.fork (.fork (leaf 82209907429036952849072140) (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752))) (.fork (leaf 120900256599719085723467916) (.fork (leaf 1204243) (leaf 14844816416771)))) (.fork (.fork (leaf 14844950634499) (.fork (leaf 28039358603267) (leaf 85222151577731))) (.fork (leaf 85222285795459) (.fork (leaf 98416693764227) (leaf 116008879808643)))))) (.fork (.fork (.fork (.fork (leaf 1220629) (leaf 15944596496389)) (.fork (leaf 29139004497941) (.fork (leaf 29138736029701) (leaf 83418980840616371454885892)))) (.fork (.fork (leaf 99516339658901) (.fork (leaf 117108525703317) (leaf 99516071190661))) (.fork (leaf 117108257235077) (.fork (leaf 117110136316053) (leaf 117108525670533))))) (.fork (.fork (.fork (leaf 117110136348821) (.fork (leaf 122108149311589196837830788) (leaf 1237015))) (.fork (leaf 17044108140551) (.fork (leaf 30238650343447) (leaf 47830836387863)))) (.fork (.fork (leaf 30238247673863) (.fork (leaf 47830433718279) (leaf 47832447000599))) (.fork (leaf 118208171548823) (.fork (leaf 100615582834823) (leaf 118207768879239))))))) (.fork (.fork (.fork (.fork (.fork (leaf 118209782210711) (leaf 122712686017380005652349062)) (.fork (leaf 122713866609000723063652486) (.fork (leaf 122713866717090412655427718) (leaf 1253401)))) (.fork (.fork (leaf 18143619751945) (.fork (leaf 84626873552489231146975240) (leaf 84628054144109948558278664))) (.fork (leaf 84628054252200188107210772) (.fork (leaf 84628054252196339615170568) (leaf 84628054252200188107210760))))) (.fork (.fork (.fork (leaf 84628054252200188107194376) (.fork (leaf 84122774184073) (leaf 119307280507017))) (.fork (leaf 119307280490633) (.fork (leaf 123318403422882320981606548) (leaf 26)))) (.fork (.fork (leaf 154) (.fork (leaf 2080612379) (leaf 1812094987))) (.fork (leaf 3959644179) (.fork (leaf 6107127827) (leaf 3959644171)))))) (.fork (.fork (.fork (.fork (leaf 6107127819) (leaf 698225385127853240133640929290)) (.fork (leaf 10671595675) (.fork (leaf 14698127515) (leaf 10671579275)))) (.fork (.fork (leaf 12550627475) (.fork (leaf 14698111123) (leaf 12550627467))) (.fork (leaf 14698111115) (.fork (leaf 1015176725534081272640691126410) (leaf 1286173))))) (.fork (.fork (.fork (leaf 15944730714125) (.fork (leaf 33537051025429) (leaf 86322065875085))) (.fork (leaf 121506572230797) (.fork (leaf 121508719730843) (leaf 124527476834463938610626700)))) (.fork (.fork (leaf 1302559) (.fork (leaf 18144022454295) (leaf 17044242358287))) (.fork (leaf 34636696870935) (.fork (leaf 34636696870927) (leaf 52228882915343))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 86441664369572614550765582) (leaf 88521357615255)) (.fork (leaf 87421577519247) (.fork (leaf 122608365592731) (leaf 125132013540254747425161358)))) (.fork (.fork (leaf 1318945) (.fork (leaf 35736342749209) (leaf 35736342749201))) (.fork (leaf 35736342732825) (.fork (leaf 35736342732817) (leaf 35736342700049))))) (.fork (.fork (.fork (leaf 106113677910169) (leaf 106113677910161)) (.fork (leaf 123708011454623) (.fork (leaf 106113677893785) (leaf 106113677893777)))) (.fork (.fork (leaf 123708011454621) (.fork (leaf 123708011454617) (leaf 123708011454609))) (.fork (leaf 1335331) (.fork (leaf 54428308889603) (leaf 54428443107331)))))) (.fork (.fork (.fork (.fork (leaf 54428711542787) (leaf 54429248413699)) (.fork (leaf 124805644050563) (.fork (leaf 124805778268291) (leaf 124806046703747)))) (.fork (.fork (leaf 124806583574659) (.fork (leaf 55528088969221) (leaf 88255274414894044227608610))) (.fork (leaf 88255274378863047984037892) (.fork (leaf 99517413531813) (leaf 125906229469349))))) (.fork (.fork (.fork (leaf 25841275035655) (.fork (leaf 56628003282983) (leaf 30239321546759))) (.fork (leaf 56628540153895) (.fork (leaf 56627600613383) (leaf 88859811120685952419553314)))) (.fork (.fork (leaf 88859811084653856798556166) (.fork (leaf 88859811120682653817520134) (leaf 88859811120685952352403462))) (.fork (leaf 100617059377319) (.fork (leaf 96218610196615) (leaf 127005338443943))))))) (.fork (.fork (.fork (.fork (.fork (leaf 100616656707719) (leaf 127005875314855)) (.fork (leaf 1384489) (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896)))) (.fork (.fork (leaf 92919941079177) (.fork (leaf 101716168335497) (leaf 101716168319113))) (.fork (leaf 128154696997159993552978084) (.fork (leaf 90068884532267569981440010) (leaf 128759233702948603344208010))))) (.fork (.fork (.fork (leaf 128759233702949702855835786) (.fork (leaf 1417261) (leaf 59927477723149))) (.fork (leaf 90671650296583557193433100) (.fork (leaf 90673421238059478307651620) (leaf 90673421238059478307651596)))) (.fork (.fork (leaf 103915460059301) (.fork (leaf 129361999467265690067828876) (leaf 129363770408741611182047372))) (.fork (leaf 129363770408741611181998220) (.fork (leaf 1433647) (leaf 61027123585067)))))) (.fork (.fork (.fork (.fork (leaf 61026049810447) (leaf 61027123585063)) (.fork (leaf 61026049777679) (.fork (leaf 61027123585039) (leaf 91276186993368266130636814)))) (.fork (.fork (leaf 91277957943850287122169894) (.fork (leaf 91277957880799342247591950) (leaf 91277957943850287122169870))) (.fork (leaf 129966536164050399005032590) (.fork (leaf 129968307114532419996565670) (leaf 129968307051481475121987726))))) (.fork (.fork (.fork (leaf 129968307114532419996565646) (.fork (leaf 129968307114532419996532878) (leaf 129968307114531869905174670))) (.fork (leaf 1450033) (.fork (leaf 62126769446959) (leaf 62126769446953)))) (.fork (.fork (leaf 62126769446929) (.fork (leaf 106114751783085) (leaf 106114751783081))) (.fork (leaf 106114751766697) (.fork (leaf 106114751733905) (leaf 92487031319406406267060242)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131177380490087439629828242) (leaf 131177380490088539141456018)) (.fork (leaf 1482805) (.fork (leaf 64325524299797) (leaf 93089501971846011145191444)))) (.fork (.fork (leaf 93091568025198314593337380) (.fork (leaf 93091568025198314593222676) (leaf 103915996995749))) (.fork (leaf 131779851142528144019587220) (.fork (leaf 131781917195880447467733156) (leaf 131781917195880447467618452))))) (.fork (.fork (.fork (leaf 1499191) (.fork (leaf 65425170161687) (leaf 93694038668630720082395158))) (.fork (leaf 93696104730989123407855654) (.fork (leaf 93696104730989123407855638) (leaf 93696104703966975552176150)))) (.fork (.fork (leaf 93696104730988573316399126) (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430))) (.fork (leaf 132386453901671256282251414) (.fork (leaf 132386453901671256282153110) (leaf 1515577)))))) (.fork (.fork (.fork (.fork (leaf 35737953558581) (leaf 35737953558553)) (.fork (leaf 66524816023607) (.fork (leaf 35737953542169) (leaf 66524816023605)))) (.fork (.fork (leaf 66524816023577) (.fork (leaf 106115288719529) (leaf 106115288703145))) (.fork (leaf 106115288604825) (.fork (leaf 136902151184553) (leaf 136902151184537))))) (.fork (.fork (.fork (leaf 1531963) (.fork (leaf 67624059232283) (leaf 67624193450011))) (.fork (leaf 67623924949019) (.fork (leaf 138001394393243) (leaf 138001528610971)))) (.fork (.fork (leaf 138001260109979) (.fork (leaf 138001260044443) (leaf 1548349))) (.fork (leaf 35738221977645) (.fork (leaf 35738221977629) (leaf 68723839311925))))))) (.fork (.fork (.fork (.fork (.fork (leaf 35738221912093) (leaf 68723839311917)) (.fork (leaf 68723839311901) (.fork (leaf 95509714816837451367415836) (leaf 106115557138605)))) (.fork (.fork (leaf 106115557138589) (.fork (leaf 139101174472885) (leaf 106115557073053))) (.fork (leaf 139101174472877) (.fork (leaf 139101174472861) (leaf 134200063987519584241811612))))) (.fork (.fork (.fork (leaf 1564735) (.fork (leaf 35738356211743) (leaf 69823350956087))) (.fork (leaf 35738356146207) (.fork (leaf 69823350956079) (leaf 69823350956063)))) (.fork (.fork (leaf 96114251522628260181950494) (.fork (leaf 106115691372719) (leaf 106115691372703))) (.fork (leaf 140200686117047) (.fork (leaf 106115691307167) (leaf 140200686117039)))))) (.fork (.fork (.fork (.fork (leaf 140200686117023) (leaf 134804600693310393056346270)) (.fork (leaf 4362592317) (.fork (leaf 4362592313) (leaf 4362592289)))) (.fork (.fork (leaf 8657575999) (.fork (leaf 4362575929) (leaf 4362575921))) (.fork (leaf 4362575905) (.fork (leaf 8657575997) (leaf 4362543153))))) (.fork (.fork (.fork (leaf 4362543137) (.fork (leaf 8657575993) (leaf 8657575969))) (.fork (leaf 792320313167227029817276104736) (.fork (leaf 12953575613) (leaf 12953575609)))) (.fork (.fork (leaf 12953575601) (.fork (leaf 12953575585) (leaf 17248559295))) (.fork (leaf 12953559225) (.fork (leaf 12953559217) (leaf 12953559201)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 17248559293) (leaf 12953526449)) (.fork (leaf 12953526433) (.fork (leaf 17248559289) (leaf 12953460897)))) (.fork (.fork (leaf 17248559281) (.fork (leaf 17248559265) (leaf 1109271653573455062324326301856))) (.fork (leaf 1597507) (.fork (leaf 54430456635395) (leaf 54430590853123))))) (.fork (.fork (.fork (leaf 54430859288579) (leaf 54431396159491)) (.fork (leaf 124807791796355) (.fork (leaf 124807926014083) (leaf 124808194449539)))) (.fork (.fork (leaf 124808731320451) (.fork (leaf 1613893) (leaf 55530236715013))) (.fork (leaf 97926681115943859833552900) (.fork (leaf 117111747322053) (leaf 125908377247941)))))) (.fork (.fork (.fork (.fork (leaf 117111747289221) (leaf 125907840311429)) (.fork (leaf 136617030250594996665729156) (.fork (leaf 56630151028807) (leaf 43435608825863)))) (.fork (.fork (leaf 56630687899719) (.fork (leaf 47833655336967) (leaf 56629748359175))) (.fork (leaf 98531217821735768159698950) (.fork (leaf 127008023109831) (leaf 118211393151111))))) (.fork (.fork (.fork (leaf 127007486173319) (.fork (leaf 137221566992414602499211398) (leaf 1646665))) (.fork (leaf 99135754527527676485877828) (.fork (leaf 99135164195684672269221896) (leaf 99135754491495030974873608)))) (.fork (.fork (leaf 99135754527523827993837576) (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384))) (.fork (leaf 128106595147913) (.fork (leaf 137826103698209809360273604) (leaf 99740291233316286277107722))))))) (.fork (.fork (.fork (.fork (.fork (leaf 138430640403998419151503498) (leaf 130305886871693)) (.fork (leaf 139035177109791426989342916) (.fork (leaf 139034586759936223286427788) (leaf 139035177109791426989342860)))) (.fork (.fork (leaf 139035177109791426989293708) (.fork (leaf 100949364581849158054887438) (leaf 100949364644900102929465358))) (.fork (leaf 131405532717199) (.fork (leaf 139639713815582235803861190) (leaf 139639123456720932223631502))))) (.fork (.fork (.fork (leaf 139639713752531290929283214) (.fork (leaf 139639713815582235803861134) (leaf 139639713815582235803828366))) (.fork (leaf 62127843434569) (.fork (leaf 62127843434513) (leaf 62127843385361)))) (.fork (.fork (leaf 140848787191138354948751506) (.fork (leaf 134704470319301) (leaf 134705007206549))) (.fork (leaf 134704470204565) (.fork (leaf 141453323896930263275028676) (leaf 141452438435198677238186132)))))) (.fork (.fork (.fork (.fork (leaf 141453323896930263275028628) (leaf 141453323896930263274913940)) (.fork (leaf 1761367) (.fork (leaf 103367511432038939215151174) (leaf 103366625961301253300994070)))) (.fork (.fork (leaf 103367511405016791359471638) (.fork (leaf 135804116164807) (leaf 135804116066455))) (.fork (leaf 142057860602721072089546950) (.fork (leaf 142056975131983386175389846) (leaf 142057860602721072089546902))))) (.fork (.fork (.fork (leaf 142057860602721072089448598) (.fork (leaf 1777753) (leaf 66526426882121))) (.fork (leaf 48934106505241) (.fork (leaf 66526426882073) (leaf 66526426767385)))) (.fork (.fork (leaf 123709622509781) (.fork (leaf 136904298930391) (leaf 123709622509721))) (.fork (leaf 123709622493385) (.fork (leaf 136904298930389) (leaf 123709622493337)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136903762026649) (leaf 136904298930377)) (.fork (leaf 136904298930329) (.fork (leaf 1794139) (leaf 138003542139035)))) (.fork (.fork (leaf 138003676356763) (.fork (leaf 138003407855771) (leaf 138003407790235))) (.fork (leaf 123709890928845) (.fork (leaf 139103322218709) (leaf 123709890928797))))) (.fork (.fork (.fork (leaf 139103322218701) (.fork (leaf 123709890863261) (leaf 139103322218653))) (.fork (leaf 139103053717709) (.fork (leaf 121510330736797) (leaf 139103053652125)))) (.fork (.fork (leaf 1826911) (.fork (leaf 69825364353055) (leaf 123710025162959))) (.fork (leaf 140202833862871) (.fork (leaf 123710025162911) (leaf 140202833862863)))))) (.fork (.fork (.fork (.fork (leaf 123710025097375) (leaf 140202833862815)) (.fork (leaf 140202699579599) (.fork (leaf 122609976598687) (leaf 140202699514015)))) (.fork (.fork (leaf 145080544100153216969933008) (.fork (leaf 145079400388508748315492512) (leaf 145080544100153216969932960))) (.fork (leaf 145080544100153216969867424) (.fork (leaf 145080544100153216701431968) (leaf 145080544100152117189804192))))) (.fork (.fork (.fork (leaf 98) (.fork (leaf 226) (leaf 6913040483))) (.fork (leaf 7181475939) (.fork (leaf 7718346851) (leaf 6778806339)))) (.fork (.fork (leaf 6778806307) (.fork (leaf 7181492323) (leaf 7718363235))) (.fork (leaf 6913024067) (.fork (leaf 6913024035) (leaf 7718396003))))))) (.fork (.fork (.fork (.fork (.fork (leaf 7181459523) (leaf 7181459491)) (.fork (leaf 7718330435) (.fork (leaf 7718330403) (leaf 876496006111077417330701516834)))) (.fork (.fork (leaf 15369789635) (.fork (leaf 15369789603) (leaf 15504007363))) (.fork (leaf 15504007331) (.fork (leaf 16309379299) (leaf 15772442819))))) (.fork (.fork (.fork (leaf 15772442787) (.fork (leaf 16309313731) (leaf 16309313699))) (.fork (leaf 15235309731) (.fork (leaf 1193447346517305449837751713954) (leaf 64328745918563)))) (.fork (.fork (leaf 59930162520133) (.fork (leaf 64328209031237) (leaf 55531981545509))) (.fork (leaf 130307766132963) (.fork (leaf 134705812644067) (leaf 134706081079523)))))) (.fork (.fork (.fork (.fork (leaf 130307497681093) (leaf 134705544192197)) (.fork (leaf 57731273482279) (.fork (leaf 65428391780451) (leaf 61029808365639)))) (.fork (.fork (leaf 61029808365607) (.fork (leaf 65427854876743) (leaf 65427854876711))) (.fork (leaf 56631493189671) (.fork (leaf 135805324288227) (leaf 135805726941411))))) (.fork (.fork (.fork (leaf 135805190037703) (.fork (leaf 135805190037671) (leaf 127008828350631))) (.fork (leaf 1908841) (.fork (leaf 66528037642343) (leaf 62129454243913)))) (.fork (.fork (leaf 66528037642341) (.fork (leaf 62129454227529) (leaf 66528037642313))) (.fork (leaf 62129453998121) (.fork (leaf 136904835915977) (leaf 136904835915945))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136904835899593) (leaf 136904835899561)) (.fork (leaf 136904835670185) (.fork (leaf 147498100659037338362216648) (leaf 1925227)))) (.fork (.fork (leaf 67627280851043) (.fork (leaf 67627415068771) (leaf 67627146567723))) (.fork (leaf 138004616012003) (.fork (leaf 138004750229731) (leaf 138004481728715))))) (.fork (.fork (.fork (leaf 138004481728683) (leaf 1941613)) (.fork (leaf 68727060930661) (.fork (leaf 62129722662957) (leaf 68727060930605)))) (.fork (.fork (leaf 110016824868412175078228012) (.fork (leaf 139104127590605) (leaf 130307497500845))) (.fork (leaf 139104127393965) (.fork (leaf 148707174052606756505026732) (leaf 1957999)))))) (.fork (.fork (.fork (.fork (leaf 69826572574823) (leaf 62129856897103)) (.fork (leaf 62129856897071) (.fork (leaf 69826572574799) (leaf 69826572574767)))) (.fork (.fork (leaf 62129856700463) (.fork (leaf 110621361574202983892762670) (leaf 140203773452495))) (.fork (leaf 140203773452463) (.fork (leaf 131407143362735) (leaf 140203773255855))))) (.fork (.fork (.fork (leaf 149311710749391465442230446) (.fork (leaf 1974385) (leaf 70926084202605))) (.fork (leaf 70926084153425) (.fork (leaf 111225898279995991999184944) (leaf 111225344864161882050265136)))) (.fork (.fork (leaf 111225898279995991998988336) (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104))) (.fork (leaf 1990771) (.fork (leaf 67627817787491) (leaf 67627952005219))))))) (.fork (.fork (.fork (.fork (.fork (leaf 67627683438675) (leaf 67627683438643)) (.fork (leaf 138005152948451) (.fork (leaf 138005287166179) (leaf 138005018599635)))) (.fork (.fork (leaf 138005018599603) (.fork (leaf 2007157) (leaf 68727597867109))) (.fork (leaf 68727597867061) (.fork (leaf 66528306044981) (leaf 112434676543674628493180980))))) (.fork (.fork (.fork (leaf 139104933028069) (.fork (leaf 139104933028053) (leaf 139104933028021))) (.fork (leaf 136905641205973) (.fork (leaf 136905641205941) (leaf 136905641074869)))) (.fork (.fork (leaf 139104664461493) (.fork (leaf 2023543) (leaf 69827109511271))) (.fork (leaf 69827109511255) (.fork (leaf 69827109511223) (leaf 66528440279095)))))) (.fork (.fork (.fork (.fork (leaf 66528440148023) (leaf 113039213249465437307715638)) (.fork (leaf 140204444672231) (.fork (leaf 140204444672215) (leaf 140204444672183)))) (.fork (.fork (leaf 136905775440087) (.fork (leaf 136905775440055) (leaf 136905775308983))) (.fork (leaf 140204310323415) (.fork (leaf 151729562424653919393988822) (leaf 151729562424653919393988790))))) (.fork (.fork (.fork (leaf 151729562420147570182111414) (.fork (leaf 2039929) (leaf 113643749955258445950943320))) (.fork (leaf 113643749955258445950943288) (.fork (leaf 113643491687329514818043960) (leaf 113643749955258445145505848)))) (.fork (.fork (leaf 113643749955257345633878072) (.fork (leaf 136905775554793) (leaf 152334099125940578825207992))) (.fork (leaf 152333840858011647692439736) (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 122) (leaf 250)) (.fork (leaf 8523849851) (.fork (leaf 8389615731) (leaf 8389615723)))) (.fork (.fork (leaf 8523833459) (.fork (leaf 8523833451) (leaf 8255332459))) (.fork (leaf 8255332443) (.fork (leaf 8255332411) (leaf 8255266907))))) (.fork (.fork (.fork (leaf 8255266875) (.fork (leaf 935920755438411884356153589818) (leaf 17114833147))) (.fork (leaf 16980598971) (.fork (leaf 17114816699) (leaf 16846315739)))) (.fork (.fork (leaf 16846315707) (.fork (leaf 16846250203) (leaf 16846250171))) (.fork (leaf 1252872095844639916863203786938) (.fork (leaf 2072701) (leaf 68727732084845)))))) (.fork (.fork (.fork (.fork (leaf 68727732084797) (leaf 68727732019261)) (.fork (leaf 139105067245805) (.fork (leaf 139105067245789) (leaf 139105067180221)))) (.fork (.fork (leaf 139105067049149) (.fork (leaf 153543024963568506460930236) (leaf 2089087))) (.fork (leaf 69827243729007) (.fork (leaf 69827243728959) (leaf 69827243663455))))) (.fork (.fork (.fork (leaf 69827243663423) (.fork (leaf 140204578889967) (leaf 140204578889951))) (.fork (leaf 140204578824415) (.fork (leaf 140204578693311) (leaf 154147487882384119948886206)))) (.fork (.fork (leaf 2105473) (.fork (leaf 70927023743041) (leaf 70926889525313))) (.fork (leaf 70926621089857) (.fork (leaf 141304358969537) (leaf 141304358772929))))))) (.fork (.fork (.fork (.fork (.fork (leaf 141304224751809) (leaf 141304224555201)) (.fork (leaf 141303956119745) (.fork (leaf 4210947) (leaf 4235779)))) (.fork (.fork (leaf 4243715) (.fork (leaf 4268551) (leaf 4276483))) (.fork (leaf 4301323) (.fork (leaf 4334095) (leaf 4342019))))) (.fork (.fork (.fork (leaf 4366867) (.fork (leaf 4227341) (leaf 4243725))) (.fork (leaf 4210959) (.fork (leaf 4260111) (leaf 4292879)))) (.fork (.fork (leaf 4227345) (.fork (leaf 4260113) (leaf 4292881))) (.fork (leaf 4309265) (.fork (leaf 4342033) (leaf 4227349)))))) (.fork (.fork (.fork (.fork (leaf 4227353) (leaf 4260121)) (.fork (leaf 4276505) (.fork (leaf 4325657) (leaf 4342041)))) (.fork (.fork (leaf 4210971) (.fork (leaf 4243739) (leaf 4292891))) (.fork (leaf 4342043) (.fork (leaf 4210975) (leaf 4227365))))) (.fork (.fork (.fork (leaf 4210983) (.fork (leaf 4260135) (leaf 4227369))) (.fork (leaf 4292907) (.fork (leaf 4227373) (leaf 4243757)))) (.fork (.fork (leaf 4210991) (.fork (leaf 4260143) (leaf 4325683))) (.fork (leaf 4227381) (.fork (leaf 4243765) (leaf 4210999))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4260151) (leaf 4243773)) (.fork (leaf 4211007) (.fork (leaf 4260159) (leaf 4227393)))) (.fork (.fork (leaf 4260161) (.fork (leaf 4292929) (leaf 4325697))) (.fork (leaf 4227397) (.fork (leaf 4243781) (leaf 4211015))))) (.fork (.fork (.fork (leaf 4260167) (leaf 4227401)) (.fork (leaf 4260169) (.fork (leaf 4276553) (leaf 4309321)))) (.fork (.fork (leaf 4309323) (.fork (leaf 4211023) (leaf 4211031))) (.fork (leaf 4211043) (.fork (leaf 4243811) (leaf 4276579)))))) (.fork (.fork (.fork (.fork (leaf 4309347) (leaf 4358499)) (.fork (leaf 4227437) (.fork (leaf 4243821) (leaf 4292973)))) (.fork (.fork (leaf 4211055) (.fork (leaf 4260207) (leaf 4292975))) (.fork (leaf 4227441) (.fork (leaf 4260209) (leaf 4292977))))) (.fork (.fork (.fork (leaf 4309361) (.fork (leaf 4358513) (leaf 4227445))) (.fork (leaf 4243829) (.fork (leaf 4211063) (leaf 4260215)))) (.fork (.fork (leaf 4227449) (.fork (leaf 4260217) (leaf 4276601))) (.fork (leaf 4325753) (.fork (leaf 4358521) (leaf 4211067))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4243835) (leaf 4292987)) (.fork (leaf 4325755) (.fork (leaf 4358523) (leaf 4407683)))) (.fork (.fork (leaf 4432411) (.fork (leaf 4440451) (leaf 4465183))) (.fork (leaf 4473219) (.fork (leaf 4497955) (leaf 4505987))))) (.fork (.fork (.fork (leaf 4530727) (.fork (leaf 4538755) (leaf 4563499))) (.fork (leaf 4424073) (.fork (leaf 4456841) (leaf 4473225)))) (.fork (.fork (leaf 4440461) (.fork (leaf 4424081) (leaf 4506001))) (.fork (leaf 4473237) (.fork (leaf 4456855) (leaf 4473239)))))) (.fork (.fork (.fork (.fork (leaf 4424089) (leaf 4473241)) (.fork (leaf 4407707) (.fork (leaf 4440475) (leaf 4489627)))) (.fork (.fork (leaf 4522395) (.fork (leaf 4538779) (leaf 4424093))) (.fork (leaf 4440477) (.fork (leaf 4489629) (leaf 4407711))))) (.fork (.fork (.fork (leaf 4456863) (.fork (leaf 4424105) (leaf 4473257))) (.fork (leaf 4506025) (.fork (leaf 4407723) (leaf 4489643)))) (.fork (.fork (leaf 4506027) (.fork (leaf 4424109) (leaf 4440493))) (.fork (leaf 4489645) (.fork (leaf 4407727) (leaf 4456879)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489647) (leaf 4407731)) (.fork (leaf 4473267) (.fork (leaf 4522419) (leaf 4424117)))) (.fork (.fork (leaf 4440501) (.fork (leaf 4473269) (leaf 4407735))) (.fork (leaf 4456887) (.fork (leaf 4473271) (leaf 4440509))))) (.fork (.fork (.fork (leaf 4407743) (.fork (leaf 4456895) (leaf 4424129))) (.fork (leaf 4456897) (.fork (leaf 4489665) (leaf 4555201)))) (.fork (.fork (leaf 4473285) (.fork (leaf 4456903) (leaf 4473287))) (.fork (leaf 4424137) (.fork (leaf 4407755) (leaf 4424141)))))) (.fork (.fork (.fork (.fork (leaf 4440525) (leaf 4489677)) (.fork (leaf 4407759) (.fork (leaf 4456911) (leaf 4489679)))) (.fork (.fork (leaf 4407763) (.fork (leaf 4473299) (leaf 4424149))) (.fork (leaf 4440533) (.fork (leaf 4473301) (leaf 4407767))))) (.fork (.fork (.fork (leaf 4473303) (.fork (leaf 4424161) (leaf 4456929))) (.fork (leaf 4489697) (.fork (leaf 4522465) (leaf 4538849)))) (.fork (.fork (leaf 4407779) (.fork (leaf 4440547) (leaf 4473315))) (.fork (leaf 4555235) (.fork (leaf 4473321) (leaf 4440557))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4407791) (leaf 4456951)) (.fork (leaf 4473335) (.fork (leaf 4424185) (leaf 4456953)))) (.fork (.fork (leaf 4473337) (.fork (leaf 4522489) (leaf 4407803))) (.fork (leaf 4440571) (.fork (leaf 4489723) (leaf 4522491))))) (.fork (.fork (.fork (leaf 4555259) (.fork (leaf 4424189) (leaf 4440573))) (.fork (leaf 4489725) (.fork (leaf 4407807) (leaf 4456959)))) (.fork (.fork (leaf 4489727) (.fork (leaf 1204235) (leaf 1138707))) (.fork (leaf 10200743947) (.fork (leaf 10201686040) (leaf 286731)))))) (.fork (.fork (.fork (.fork (leaf 1335307) (leaf 1138723)) (.fork (leaf 1335435) (.fork (leaf 11543863340) (leaf 11677319179)))) (.fork (.fork (leaf 11678081070) (.fork (leaf 12214951990) (leaf 483339))) (.fork (leaf 1531915) (.fork (leaf 1138747) (leaf 1532043))))) (.fork (.fork (.fork (leaf 548875) (.fork (leaf 1597451) (leaf 1138755))) (.fork (leaf 1597579) (.fork (leaf 13691347020) (leaf 14362001419)))) (.fork (.fork (leaf 14362435670) (.fork (leaf 745483) (leaf 1794059))) (.fork (leaf 1138779) (.fork (leaf 1794187) (leaf 15033171979))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 15033524320) (leaf 876555)) (.fork (leaf 1925131) (.fork (leaf 1138795) (leaf 1925259)))) (.fork (.fork (leaf 942091) (.fork (leaf 1990667) (leaf 1138803))) (.fork (leaf 1990795) (.fork (leaf 16643981323) (leaf 16644137080))))) (.fork (.fork (.fork (leaf 10200743955) (leaf 10201751576)) (.fork (leaf 286739) (.fork (leaf 1335315) (leaf 1204259)))) (.fork (.fork (leaf 1335443) (.fork (leaf 11677319187) (leaf 11678146606))) (.fork (leaf 12214255635) (.fork (leaf 12215017526) (leaf 483347)))))) (.fork (.fork (.fork (.fork (leaf 1531923) (leaf 1204283)) (.fork (leaf 1532051) (.fork (leaf 548883) (leaf 1597459)))) (.fork (.fork (leaf 1204291) (.fork (leaf 1597587) (leaf 13691412556))) (.fork (leaf 14362001427) (.fork (leaf 14362501206) (leaf 745491))))) (.fork (.fork (.fork (leaf 1794067) (.fork (leaf 1204315) (leaf 1794195))) (.fork (leaf 15033171987) (.fork (leaf 15033589856) (leaf 876563)))) (.fork (.fork (leaf 1925139) (.fork (leaf 1204331) (leaf 1925267))) (.fork (leaf 942099) (.fork (leaf 1990675) (leaf 1204339))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1990803) (leaf 16643981331)) (.fork (leaf 16644202616) (.fork (leaf 10200834072) (leaf 10939990040)))) (.fork (.fork (leaf 94568200896536) (.fork (leaf 95667712540696) (leaf 98966247473176))) (.fork (leaf 100065759117336) (.fork (leaf 10201030680) (leaf 12550602776))))) (.fork (.fork (.fork (leaf 10201096216) (.fork (leaf 13087473688) (leaf 112160387203096))) (.fork (leaf 117657945423896) (.fork (leaf 10201292824) (leaf 14698086424)))) (.fork (.fork (leaf 123155503644696) (.fork (leaf 10201423896) (leaf 15771828248))) (.fork (leaf 10201489432) (.fork (leaf 16308699160) (leaf 136349643374616)))))) (.fork (.fork (.fork (.fork (leaf 11543085091) (leaf 11544059948)) (.fork (leaf 11677319203) (.fork (leaf 11678277678) (leaf 12080021539)))) (.fork (.fork (leaf 12080930868) (.fork (leaf 12214255651) (leaf 12215148598))) (.fork (leaf 483363) (.fork (leaf 1531939) (leaf 1335355))))) (.fork (.fork (.fork (leaf 1532067) (.fork (leaf 1597475) (leaf 1335363))) (.fork (leaf 13690830883) (.fork (leaf 13691543628) (leaf 14362001443)))) (.fork (.fork (leaf 14362632278) (.fork (leaf 745507) (leaf 1794083))) (.fork (leaf 1335387) (.fork (leaf 1794211) (leaf 15033172003)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 15033720928) (leaf 876579)) (.fork (leaf 1925155) (.fork (leaf 1335403) (leaf 1925283)))) (.fork (.fork (leaf 942115) (.fork (leaf 1990691) (leaf 1335411))) (.fork (leaf 1990819) (.fork (leaf 16643981347) (leaf 16644333688))))) (.fork (.fork (.fork (leaf 95669054717996) (.fork (leaf 11543207980) (leaf 12550766636))) (.fork (leaf 11543273516) (.fork (leaf 13087637548) (leaf 112161729380396)))) (.fork (.fork (leaf 123156845821996) (.fork (leaf 11543601196) (leaf 15771992108))) (.fork (leaf 11543666732) (.fork (leaf 136350985551916) (leaf 11677425710)))))) (.fork (.fork (.fork (.fork (leaf 12550783022) (leaf 11677491246)) (.fork (leaf 13087653934) (.fork (leaf 112161863598126) (leaf 11677687854)))) (.fork (.fork (leaf 14698266670) (.fork (leaf 123156980039726) (leaf 11677818926))) (.fork (leaf 15772008494) (.fork (leaf 11677884462) (leaf 16308879406))))) (.fork (.fork (.fork (leaf 136351119769646) (.fork (leaf 12080078900) (leaf 12550832180))) (.fork (leaf 12080144436) (.fork (leaf 112162266251316) (leaf 123157382692916)))) (.fork (.fork (leaf 12080472116) (.fork (leaf 15772057652) (leaf 12080537652))) (.fork (leaf 16308928564) (.fork (leaf 136351522422836) (leaf 12550848566))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12214362166) (leaf 112162400469046)) (.fork (leaf 123157516910646) (.fork (leaf 15772074038) (leaf 12214755382)))) (.fork (.fork (leaf 16308944950) (.fork (leaf 136351656640566) (leaf 548923))) (.fork (leaf 1597499) (.fork (leaf 1531971) (leaf 1597627))))) (.fork (.fork (.fork (leaf 13690830907) (.fork (leaf 13691740236) (leaf 14362001467))) (.fork (leaf 14362828886) (.fork (leaf 1794107) (leaf 1531995)))) (.fork (.fork (leaf 15033172027) (.fork (leaf 15033917536) (leaf 876603))) (.fork (leaf 1925179) (.fork (leaf 1532011) (leaf 1925307)))))) (.fork (.fork (.fork (.fork (leaf 942139) (leaf 1990715)) (.fork (leaf 1532019) (.fork (leaf 1990843) (leaf 16643981371)))) (.fork (.fork (leaf 16644530296) (.fork (leaf 13690830915) (leaf 13691805772))) (.fork (leaf 14362001475) (.fork (leaf 14362894422) (leaf 745539))))) (.fork (.fork (.fork (leaf 1794115) (.fork (leaf 1597531) (leaf 1794243))) (.fork (leaf 15033172035) (.fork (leaf 15033983072) (leaf 876611)))) (.fork (.fork (leaf 1925187) (.fork (leaf 1597547) (leaf 1925315))) (.fork (leaf 942147) (.fork (leaf 1990723) (leaf 1597555)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1990851) (leaf 16643981379)) (.fork (leaf 16644595832) (.fork (leaf 117661435084876) (leaf 13690953804)))) (.fork (.fork (leaf 14698512460) (.fork (leaf 123158993305676) (leaf 13691084876))) (.fork (leaf 15772254284) (.fork (leaf 13691150412) (leaf 16309125196))))) (.fork (.fork (.fork (leaf 136353133035596) (leaf 14362042454)) (.fork (leaf 123159664394326) (.fork (leaf 14362173526) (leaf 15772336214)))) (.fork (.fork (leaf 14362239062) (.fork (leaf 16309207126) (leaf 136353804124246))) (.fork (leaf 15033172059) (.fork (leaf 15034179680) (leaf 876635)))))) (.fork (.fork (.fork (.fork (leaf 1925211) (leaf 1794155)) (.fork (leaf 1925339) (.fork (leaf 942171) (leaf 1990747)))) (.fork (.fork (leaf 1794163) (.fork (leaf 1990875) (leaf 16643981403))) (.fork (leaf 16644792440) (.fork (leaf 15033262176) (leaf 15772418144))))) (.fork (.fork (.fork (leaf 15033327712) (.fork (leaf 16309289056) (leaf 136354475212896))) (.fork (leaf 1990763) (.fork (leaf 1925235) (leaf 16643981419)))) (.fork (.fork (leaf 16644923512) (.fork (leaf 16643981427) (leaf 16644989048))) (.fork (leaf 38387613732) (.fork (leaf 38521847846) (leaf 38656098346))))))) (.fork (.fork (.fork (.fork (.fork (leaf 38790381618) (leaf 39327498320)) (.fork (leaf 39595999320) (.fork (leaf 5374525) (leaf 44834103871)))) (.fork (.fork (leaf 45639508545) (.fork (leaf 46444913219) (leaf 5751477))) (.fork (leaf 5833407) (.fork (leaf 5915337) (leaf 49263829579))))) (.fork (.fork (.fork (leaf 6095583) (.fork (leaf 6103631) (leaf 97))) (.fork (leaf 2348867587) (.fork (leaf 2348965891) (leaf 9866092675)))) (.fork (.fork (leaf 10939949187) (.fork (leaf 13087563907) (leaf 1089541))) (.fork (leaf 7147429601283) (.fork (leaf 11545476112387) (leaf 37933755179011)))))) (.fork (.fork (.fork (.fork (leaf 20342374440963) (leaf 78582687194285503361908741)) (.fork (leaf 108311090339971) (.fork (leaf 1105927) (leaf 8246941245443)))) (.fork (.fork (leaf 21441080778755) (.fork (leaf 39033266823171) (leaf 21442020302851))) (.fork (leaf 79187223900077411688054791) (.fork (leaf 109410601984131) (leaf 22541666164743))))) (.fork (.fork (.fork (leaf 22541666164741) (.fork (leaf 40134926082057) (leaf 84122371432583))) (.fork (leaf 84122371432581) (.fork (leaf 92919001391241) (leaf 110512261177481)))) (.fork (.fork (leaf 41233498071043) (.fork (leaf 81000833945388945089052676) (leaf 81000834017446539126980612))) (.fork (leaf 81000834017453136398098442) (.fork (leaf 112709673787525) (leaf 95118293082253)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 81605370651179753903570950) (leaf 87420906365063)) (.fork (leaf 113809185431687) (.fork (leaf 79724190736521) (leaf 88520417992841)))) (.fork (.fork (leaf 84023517546408279781031942) (.fork (leaf 18143619768341) (leaf 13745439023113))) (.fork (leaf 18143619768329) (.fork (leaf 119309428007049) (leaf 1946378251))))) (.fork (.fork (.fork (leaf 3959660571) (.fork (leaf 6107144219) (leaf 2080595979))) (.fork (leaf 3959676955) (.fork (leaf 6107160603) (leaf 6107389979)))) (.fork (.fork (leaf 14698143899) (.fork (leaf 51129237069845) (leaf 33537051025421))) (.fork (leaf 85837127663781805736230924) (.fork (leaf 103914386186389) (leaf 52228882915351)))))) (.fork (.fork (.fork (.fork (leaf 105014032031895) (leaf 105014032031887)) (.fork (leaf 106113677861009) (.fork (leaf 29139809902597) (leaf 29140078338053)))) (.fork (.fork (leaf 55528357404677) (.fork (leaf 88255274414891845003001860) (leaf 88255274414894044026257412))) (.fork (leaf 125905692598437) (.fork (leaf 99517145063557) (leaf 126945623585576176900653188))))) (.fork (.fork (.fork (leaf 30239724199943) (.fork (leaf 56628540203047) (leaf 56628003266567))) (.fork (leaf 56628540137479) (.fork (leaf 88858040197222780681601030) (leaf 100617059360903)))) (.fork (.fork (leaf 127550160291368085226799238) (.fork (leaf 128104447402121) (leaf 128104447385737))) (.fork (leaf 90068884532266470469812234) (.fork (leaf 33538124898341) (leaf 59926403964965))))))) (.fork (.fork (.fork (.fork (.fork (leaf 59927477723179) (leaf 59926403964941)) (.fork (leaf 59927477723173) (.fork (leaf 90673421184014633310388236) (leaf 90673421238059478307602444)))) (.fork (.fork (leaf 129363770354696766184784012) (.fork (leaf 34637770743847) (leaf 91277957943850287122137102))) (.fork (leaf 62126769446957) (.fork (leaf 106114751783057) (leaf 106114751766673))))) (.fork (.fork (.fork (leaf 92487031319405306755432466) (.fork (leaf 33538661834773) (leaf 64325524299827))) (.fork (leaf 64324987412501) (.fork (leaf 64324987297813) (leaf 93091568007182266614972436)))) (.fork (.fork (leaf 134702859460773) (.fork (leaf 131781917195880447467733140) (leaf 131781917177864399489368212))) (.fork (leaf 34638307680295) (.fork (leaf 34638307680279) (leaf 30239992635415)))))) (.fork (.fork (.fork (.fork (leaf 65424633258007) (leaf 34638307581975)) (.fork (leaf 65425170161703) (.fork (leaf 65424633159703) (leaf 93696104730989123407757334)))) (.fork (.fork (leaf 135802505322663) (.fork (leaf 132386453874649108426571926) (leaf 35737953443865))) (.fork (leaf 66524816023593) (.fork (leaf 106115288719541) (leaf 136902151184567))))) (.fork (.fork (.fork (leaf 136902151184565) (.fork (leaf 67623924883483) (leaf 35738356211759))) (.fork (leaf 4362592305) (.fork (leaf 4362477601) (leaf 8657575985)))) (.fork (.fork (leaf 1630279) (.fork (leaf 44535120453701) (leaf 44535120453641))) (.fork (leaf 130305886871749) (.fork (leaf 112713566560397) (leaf 121509793849485))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 121509793800333) (leaf 1695823)) (.fork (leaf 52232238784583) (.fork (leaf 52232238784527) (leaf 131405532717255)))) (.fork (.fork (leaf 122609439694991) (.fork (leaf 102158438020455122562727954) (leaf 134705007239381))) (.fork (leaf 134704738771141) (.fork (leaf 119311307415701) (leaf 134704738771093))))) (.fork (.fork (.fork (leaf 141453323878914215296663700) (.fork (leaf 141453323896928613806145684) (leaf 65426780905495))) (.fork (leaf 103367511432038939215151126) (.fork (leaf 135804653084887) (leaf 135804250415303)))) (.fork (.fork (leaf 142057860575698924233867414) (.fork (leaf 67626341195803) (leaf 67626072694811))) (.fork (leaf 105180088500219139439820828) (.fork (leaf 69825364418591) (leaf 105784551419033653416149022)))))) (.fork (.fork (.fork (.fork (leaf 105785658228184424664121374) (leaf 6644326435)) (.fork (leaf 15504023779) (.fork (leaf 15772475619) (leaf 16309346531)))) (.fork (.fork (leaf 1876069) (.fork (leaf 64328209031205) (leaf 107598678076773038304034852))) (.fork (leaf 128108474425541) (.fork (leaf 130307497681061) (leaf 134705544192165))))) (.fork (.fork (.fork (leaf 146289027247455171178430628) (.fork (leaf 1892455) (leaf 108203214782563847118569510))) (.fork (leaf 131407277777123) (.fork (leaf 128108608643271) (leaf 128108608643239)))) (.fork (.fork (leaf 131407143526567) (.fork (leaf 62129454243881) (leaf 62129454227497))) (.fork (leaf 66528037642281) (.fork (leaf 128108608430249) (leaf 128108474212521))))))) (.fork (.fork (.fork (.fork (.fork (leaf 62129856946257) (leaf 62129856716849)) (.fork (leaf 70926084186193) (.fork (leaf 62129722499121) (leaf 111225898279995991999184976)))) (.fork (.fork (leaf 139104664330421) (.fork (leaf 134705544077493) (leaf 66528440279127))) (.fork (leaf 69826975162455) (.fork (leaf 140204310192311) (leaf 136905775554777))))) (.fork (.fork (.fork (leaf 136905775456473) (.fork (leaf 152334099125940578825339064) (leaf 8389615707))) (.fork (leaf 8389615675) (.fork (leaf 8523833435) (leaf 8523833403)))) (.fork (.fork (leaf 8255135803) (.fork (leaf 16980599003) (leaf 17114816731))) (.fork (leaf 16846119099) (.fork (leaf 68727732084829) (leaf 114852675792886373586534460)))))) (.fork (.fork (.fork (.fork (leaf 141304224768245) (leaf 139105067245757)) (.fork (leaf 69827243728991) (.fork (leaf 115457138711701987074490430) (leaf 140204578889919)))) (.fork (.fork (leaf 4227333) (.fork (leaf 4243717) (leaf 4210951))) (.fork (leaf 4243733) (.fork (leaf 4210967) (leaf 4260119))))) (.fork (.fork (.fork (leaf 4276503) (.fork (leaf 4227357) (leaf 4243741))) (.fork (leaf 4260127) (.fork (leaf 4243749) (leaf 4260137)))) (.fork (.fork (leaf 4276521) (.fork (leaf 4309289) (leaf 4358441))) (.fork (leaf 4210987) (.fork (leaf 4243755) (leaf 4309291)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4292909) (leaf 4292911)) (.fork (leaf 4210995) (.fork (leaf 4276531) (leaf 4276535)))) (.fork (.fork (leaf 4227389) (.fork (leaf 4276549) (leaf 4276551))) (.fork (leaf 4342089) (.fork (leaf 4211027) (leaf 4260183))))) (.fork (.fork (.fork (leaf 4227421) (.fork (leaf 4243805) (leaf 4211039))) (.fork (leaf 4260191) (.fork (leaf 4243813) (leaf 4211047)))) (.fork (.fork (leaf 4276599) (.fork (leaf 4227453) (leaf 4243837))) (.fork (leaf 4211071) (.fork (leaf 4456849) (leaf 4489617)))))) (.fork (.fork (.fork (.fork (leaf 4424085) (leaf 4456857)) (.fork (leaf 4538777) (.fork (leaf 4538781) (leaf 4489631)))) (.fork (.fork (leaf 4424101) (.fork (leaf 4456871) (leaf 4456873))) (.fork (leaf 4424125) (.fork (leaf 4522433) (leaf 4506059))))) (.fork (.fork (.fork (leaf 4522451) (.fork (leaf 4456919) (leaf 4424165))) (.fork (leaf 4424169) (.fork (leaf 4424173) (leaf 4456943)))) (.fork (.fork (leaf 4407799) (.fork (leaf 4555257) (leaf 4555261))) (.fork (leaf 9663807499) (.fork (leaf 9664815120) (leaf 11543085067))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12080021515) (leaf 12080734260)) (.fork (leaf 12214255627) (.fork (leaf 13690830859) (leaf 9663832080)))) (.fork (.fork (leaf 9866182672) (.fork (leaf 83572547584016) (leaf 9663963152))) (.fork (leaf 10939924496) (.fork (leaf 94567664025616) (leaf 95667175669776))))) (.fork (.fork (.fork (leaf 98965710602256) (.fork (leaf 100065222246416) (leaf 9664159760))) (.fork (leaf 12550537232) (.fork (leaf 9664225296) (leaf 13087408144)))) (.fork (.fork (leaf 112159850332176) (.fork (leaf 117657408552976) (leaf 9664421904))) (.fork (leaf 14698020880) (.fork (leaf 123154966773776) (leaf 9664552976)))))) (.fork (.fork (.fork (.fork (leaf 15771762704) (leaf 9664618512)) (.fork (leaf 16308633616) (.fork (leaf 136349106503696) (leaf 11543928876)))) (.fork (.fork (leaf 12080021523) (.fork (leaf 12080799796) (leaf 13690830867))) (.fork (leaf 117659287601196) (.fork (leaf 11543470124) (leaf 14698250284))))) (.fork (.fork (.fork (leaf 16308863020) (.fork (leaf 117659421818926) (leaf 100067638165556))) (.fork (leaf 13087703092) (.fork (leaf 12080341044) (leaf 14698315828)))) (.fork (.fork (leaf 12214558774) (.fork (leaf 14698332214) (leaf 12214689846))) (.fork (leaf 14698594390) (.fork (leaf 64) (leaf 112))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem bankLink {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) bank :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.sepC 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), (sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 6 (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 22, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 7 (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 9 (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))), (sz.lift (by decide) (m.sepC 10 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.sepC 11 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 0 [9, 15, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 3] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 3, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 11 1 [9, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.pinC 12 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.sepC 13 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 14 (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 10] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [15, 12, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 15 (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 7, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [13, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [13, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [11, 7, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [7, 31, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 19 (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [18, 27, 3] (by decide))), (sz.lift (by decide) (m.upC 19 1 [17, 27, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.sepC 21 (by decide))), (sz.lift (by decide) (m.upC 21 0 [29, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.sepC 22 (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 22 0 [20, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [18, 30, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 25 (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 29, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 26 (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.sepC 27 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 28 (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.sepC 29 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 30 (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [38, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [38, 42, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.sepC 35 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [34, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.upC 37 1 [36, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [36, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [38, 35, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [38, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 0 [35, 55, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [40, 33, 57] (by decide))), (sz.lift (by decide) (m.upC 41 1 [45, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 42 (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [40, 34, 58] (by decide))), (sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 35, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 11] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.sepC 44 (by decide))), (sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 46 (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [38, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 38, 62] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))), (sz.lift (by decide) (m.sepC 52 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.sepC 53 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))), (sz.lift (by decide) (m.sepC 54 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.sepC 55 (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [51, 63, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.sepC 59 (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 51] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [52, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 63 (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 0 [59, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), (sz.lift (by decide) (m.conC 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 1 (by decide))), (sz.lift (by decide) (m.bitC 0 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), (sz.lift (by decide) (m.bitC 5 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), (sz.lift (by decide) (m.bitC 6 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 4 (by decide))), (sz.lift (by decide) (m.bitC 9 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), (sz.lift (by decide) (m.bitC 11 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), (sz.lift (by decide) (m.bitC 12 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), (sz.lift (by decide) (m.bitC 17 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), (sz.lift (by decide) (m.bitC 21 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), (sz.lift (by decide) (m.bitC 24 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), (sz.lift (by decide) (m.bitC 26 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), (sz.lift (by decide) (m.bitC 29 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), (sz.lift (by decide) (m.bitC 31 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), (sz.lift (by decide) (m.bitC 34 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), (sz.lift (by decide) (m.bitC 35 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), (sz.lift (by decide) (m.bitC 42 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), (sz.lift (by decide) (m.bitC 48 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), (sz.lift (by decide) (m.bitC 53 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 1 (by decide))), (sz.lift (by decide) (m.bitC 54 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), (sz.lift (by decide) (m.bitC 55 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 55 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 4 (by decide))), (sz.lift (by decide) (m.bitC 57 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), (sz.lift (by decide) (m.bitC 58 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), (sz.lift (by decide) (m.bitC 60 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), (sz.lift (by decide) (m.bitC 0 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 6 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), (sz.lift (by decide) (m.conC 7 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 8 (by decide))), (sz.lift (by decide) (m.bitC 0 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 9 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), (sz.lift (by decide) (m.conC 10 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 3 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 1 1 (by decide))), (sz.lift (by decide) (m.bitC 3 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), (sz.lift (by decide) (m.bitC 7 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 9 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), (sz.lift (by decide) (m.bitC 10 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), (sz.lift (by decide) (m.bitC 11 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), (sz.lift (by decide) (m.bitC 12 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), (sz.lift (by decide) (m.bitC 13 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 2 (by decide))), (sz.lift (by decide) (m.bitC 14 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), (sz.lift (by decide) (m.bitC 19 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), (sz.lift (by decide) (m.bitC 20 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), (sz.lift (by decide) (m.bitC 21 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), (sz.lift (by decide) (m.bitC 22 1 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), (sz.lift (by decide) (m.bitC 25 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), (sz.lift (by decide) (m.bitC 26 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), (sz.lift (by decide) (m.bitC 29 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), (sz.lift (by decide) (m.bitC 31 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 33 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 1 (by decide))), (sz.lift (by decide) (m.bitC 34 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), (sz.lift (by decide) (m.bitC 37 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 1 (by decide))), (sz.lift (by decide) (m.bitC 38 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), (sz.lift (by decide) (m.bitC 41 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 2 (by decide))), (sz.lift (by decide) (m.bitC 42 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 42 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 0 (by decide))), (sz.lift (by decide) (m.bitC 47 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 3 (by decide))), (sz.lift (by decide) (m.bitC 47 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 2 (by decide))), (sz.lift (by decide) (m.bitC 53 1 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), (sz.lift (by decide) (m.bitC 58 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), (sz.lift (by decide) (m.bitC 60 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), (sz.lift (by decide) (m.bitC 61 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), (sz.lift (by decide) (m.bitC 62 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 1 2 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 8 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 47 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 11 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 59 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 47 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 42 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 52 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 44 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 47 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 47 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 52 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 1 59 0 (by decide)))⟩⟩, ⟨(sz.holeEC 5 (by decide)), ⟨(sz.holeEC 6 (by decide)), (sz.holeEC 7 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.holeEC 8 (by decide)), (sz.holeEC 12 (by decide))⟩, ⟨(sz.holeEC 14 (by decide)), ⟨(sz.scStep1C 5 (by decide)), (sz.scIncC 6 1 (by decide))⟩⟩⟩, ⟨⟨(sz.scIncC 7 2 (by decide)), ⟨(sz.scIncC 8 3 (by decide)), (sz.scPropC 9 3 (by decide))⟩⟩, ⟨(sz.scPropC 10 3 (by decide)), ⟨(sz.scPropC 11 3 (by decide)), (sz.scIncC 12 4 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scPropC 13 4 (by decide)), ⟨(sz.scCapC 14 (by decide)), extraU1⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide))), (sz.lift (by decide) (m.sepC 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide))), ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 3] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 3, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 15] (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [10, 15, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [3, 27, 43] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [14, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [21, 25, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [18, 3, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [17, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 29] (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 17, 53] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 53] (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 30] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 29, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [24, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 1 [29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 18, 10] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 26 0 [24, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 34 (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 39] (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 39, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [36, 33, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [36, 33, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [36, 45, 5] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 37 1 [33, 45, 5] (by decide))), (sz.lift (by decide) (m.sepC 38 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [39, 34, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [39, 46, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 34, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 1 [36, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.upC 41 1 [43, 45, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [43, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [43, 33, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [43, 57, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 42 0 [34, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [43, 46, 58] (by decide))), (sz.lift (by decide) (m.upC 42 1 [43, 34, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [40, 60, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [42, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 49 (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), (sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 39] (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [53, 63, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [53, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 59 1 [58, 57, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 59 1 [58, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [44, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 63, 57] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 1 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 0 1 (by decide))), (sz.lift (by decide) (m.bitC 2 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), (sz.lift (by decide) (m.bitC 10 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 10 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), (sz.lift (by decide) (m.bitC 13 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), (sz.lift (by decide) (m.bitC 19 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 1 (by decide))), (sz.lift (by decide) (m.bitC 20 0 3 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 21 0 2 (by decide))), (sz.lift (by decide) (m.bitC 22 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), (sz.lift (by decide) (m.bitC 26 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 29 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 2 (by decide))), (sz.lift (by decide) (m.bitC 34 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), (sz.lift (by decide) (m.bitC 42 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), (sz.lift (by decide) (m.bitC 46 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 46 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), (sz.lift (by decide) (m.bitC 50 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 58 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), (sz.lift (by decide) (m.bitC 61 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 1 (by decide))), (sz.lift (by decide) (m.bitC 7 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), (sz.lift (by decide) (m.bitC 11 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 4 (by decide))), (sz.lift (by decide) (m.bitC 14 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), (sz.lift (by decide) (m.bitC 19 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 29 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), (sz.lift (by decide) (m.bitC 36 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), (sz.lift (by decide) (m.bitC 49 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), (sz.lift (by decide) (m.bitC 54 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), (sz.lift (by decide) (m.bitC 61 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 7 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 7 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 21 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 8 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 8 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 16 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 22 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 52 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pinC 31 0 (by decide))), extraU0⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end Packed33Bank.Shared0


namespace Packed33Bank.L0Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed33Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0xca604a6805343c981c9b03260d26829340498389b831301134109a004c1f8d83e301e343718171bc07183b1a0d8d02c60cc6c1318031a1e8c0e8dc0d18351a0a8d01460e46c1918091a088c008df0f86078681c343618161b01860e8683430143704860086878341c180c1b0d060506808307037830301034101a000c1ff583fd01fd437e817eb80fd077d41bea05f419f5827d007d43de81debf037a0d7a82bd405e839eb067a027a823d003d70fba07ba81dd436e816eb01ba0eba835d015d7865d025d402ea1e740e75819d069d414e804eb871d031d408ea0874007587ed03ed40f68376be0bb403b50eda836d016d619b409b500da0f5ae0eb406b50d5a82ad00ad61cb40cb5025a045af005a0f9a83cd40e68366b059a019a874d034d7029a0c9a824d402683c6b071a031a868d028d7f011a0e1a830d40868106b001a0fea83f540fa837ab82f500f543baa0dd405d586750275403a83dabc1da80daa1ad5056a016ac39a819aa04d408d5c01a83eaa0f5503aa0daac16a806aa1d540d55f02aa0caa8255402a83cab072a032a869502957012a0e2a8315408a810ab002a0fca83e501e5786e502e54072a1d940d958165066541328032b87a503a540d2a1a940a9580a5072541928092bf044a004a87c541e280e2b0d8a058a80c507457068a028a8245402283c2b070a030a868502857808507054182a04140815800507f941fc80fcb86f902f9407ca1de40de581790679413c803cbe1ee40ee5037286b902b9602e41ce506720272e08e400e50fb283d901d961b640b6501b20eb2f06b202b28659412c802cb0f320732819906997053201328719418c808cb0432003287e903e97f81e906e94174a03a41da5836901694334a09a401a5c3d481d4a06a50d520552c0548394a0ca404a5e08a400a50f9283c901c961b240b2501920e92e0d2405250c928249004961e240e2503120d12f828900894384a0c2404258209000943f881f8b81f106f14178a03c41dc58371017143388138bc03883d8a0ec503620d62c1588058a1cc40cc5c0988118a00c50fa207a2c0e88368a0b440345f8751035140a8a194409458051079141c880c8b869102914048a1c440c4581110211400883f0bc1f080f0a1b8505c201c2c3b081b0a05841985c1308030a1e8507420342c3508150a02841c85f064202428221401083e0b0782038286c102c1701820e82834140a08120b00820f02838101817868102814040a1c040c0581010201400083ff383fe01fe437f20bf803f9877e037e40bf033f3f827e007e43df20ef806f986be02be405f039f3833e013e411f200f81f7983de01de436f016f3c06f03af20d7902bc0cbcc12f002f21e780e79c0cf034f20a79013c0e3cc18f008f208780079f0fdc07dc81ee43770177301dc0edc836e016e70cdc04dc806e43d701d73035c0d5c82ae00ae7872e032e4097208b800b987ce03ce40e70367382ce00ce43a720d380539864e024e402703c73f071c031c868e4147004730e1c061c810e020e7001c0fec83f640fb037b305ec01ec87760376781760676413b201d81ed983b601b6435b015b380b60736419b204d808d9803607d641eb00eb3e1b580b5901ac8756035660558195904ac00ace1e580e59032c86960296602581c59062c022cf042c002c87e641f300f330dcc05cc80e60766706cc02cc86664133003330f4c074c81a606a67fc153005321c99064c024cc113001321f19078c038ce1b180b19018c87460346605180919008c0f0cf070c030c86864143004330e0c060c810602067000c0ff483fa40fd037d305f401f4877a037a7c0bd033d209e900f40f74c1dd00dd21ae80ae9c05d039d20ce902740474c01d03ed20f680769e1b680b6901b4875a035a60568196904b400b4e1e680e690334869a029a602681c6906340234fc10d000d21fa907d403d4c3750175203a81da9c1b500b5219a904d400d4c3d501d5206a81aa9e0aa802a90e54832a012a608a800a90f940794e07281b29059480ca074a60d2805290c940494f804a078a41c5206281a29828a008a438501853810a020a400521fc80fc981f206f2417900793c3b901b9205c90ce404e4c03903d920ec806c9c3590159202c90e640664c0990119200c81f49fc1e900e921b4905a401a4c3a901a9205481949c129002921e4907240324c3490149202481c49e0c4804490424801207e260f8807890dc405c4e03881d8906c4816206626098801890f440744f81a206a24151202881c898322012241110011387c203c240e121b080b0980c2074241a100a13c121002121e0907040304c3410141202081c09c18100812080900040ff8c1fe00fe21bf00bf1f80fc077c41be205f019f1827c007c43de01de381bc06bc415e202f01cf1833c013c411e001e3c3ee01ee207710db805b8c06e03ae20d700571c32e012e201710f380738c0ce034e20a700271f0e380638811c410e000e30fd807d881ec06ec705d801d8876c41b600b630cd804d8806c07ac783ac01ac435620ab002b1872c032c409601163802c07cc41e6207301b3182cc00cc43a601a63fc0a603262093100980f18c1c600c621a3105180118e1c300c310218820c000c61fd00fd103e80de8f05e801e8877441ba00ba30ce804e8807407b470768036886b4415a005a30e680668813402347c01a03ea20f5103a80da8c16a006a21d500d51c0aa032a2095100a80f28c1ca00ca21a500a51e02501c51062881140214600501f9107c803c8e1b900b9101c88764036460590199104c800c8fc3d201d2206910d480548c052039220c900491c112001221f1107880388c3620162203101d11e0d10051104888044078460e1006110d080508e02101c11060881040204600101fe107f003f0f86f802f8407c21de00de181780678413c003c387b803b840dc21ae00ae180b80738419c009c3c11c001c21f6107b003b0c36c016c203601d61c1ac00ac2196104b000b0c3cc01cc206601a61fc14c004c21c6106300230c10c000c21fa00fa1c0f4037420ba101d00ed0c1b400b4219a009a1e01a01ea1075081a806a860aa002a10e500650e04a008a1005087c803c8607201b2105900190f8748034840a42192009218048078841c400c4386880288404421c200c2181080208400403f83c1f800f821bc105e001e0c3b801b8205c019c1c138003821ec107600360c3580158202c01cc1f833001304118200c01f4183d001d043680168380d0075041a82054019418250005043c801c83c0c8034820a4101200e20c1880088208400041c3f001f0207810dc005c0c07003b020d800581f0cc004c0806043d001d0303400d4082a000a070e40064081204110001030f80078081c006c0782c000c043a020d0005018240004043c001c03818006804140202001c0183000100410000003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe4505fc828e41d493ca985318b2a61b5634a985998312c16a938a984998a2a610960b549854c35c416e209229f94c200412da17d50610828741c120acb1194c24cc1ae53d29845887d0a5a531fc1049c4d4a63e860a629294c222417fa32f10f8187f244f220b2a9714c5d2416820c9b1d14c33ac11d52a2991148322264532c01074a488a63e36179b0ba482ab412a217289c14c25b43ec60c630531833743f860d3904858342c12660b331724831ac70e12dc98fb1838cc2e6609330f99826ac5c920a6b16384bb2612da1f6306c18215c14c633b104d58f32612660e329664c20041112096d07768bd243fa20ae717b8828225e93096d12a482d7418c609ab0fd5824cc15660cf304798a5224a933e7113b88a52652e20e0898a4c20a41bc9214984c0829c43f112e4984b6824ac13561f031524c2d7418c532498499821aa44931f63049582cac12661f33043582eac14261fc306314fe263f920b3897c4c260412e217310fc44ee263ec60e330b99824cc3e66092b04d5829ac3e06298986318c6261ca60a1290c4c7d8c411209330679821ac52e20a13070485dcc11e61f33055982cac3f561f0307298318a41131f6306b9824ac13560e090f818318c52e20e5304f98284c1566096a9284c222412da1f63050e82b2c13960bcb049987ccc15660d7306c58212c129608ab04d583bcc19660a6314b88cec41c1209091c7887e2410520de504c985de43e853df1865282ff412da0b3904858342c12660b330495826ac1d961f031d78c298c55e30d9d050e4cbc6194a0bfd0f8182ce4125624f184998242a71e308010b988260416aa0c210f9a4bdc650e209fd13b8c7d8c1ae617730479824cc3e660ab3043582cac3f563c7094b8c2224155208a90fc44f9c63ec60cf304f9824cc1566092b04d5825ac78e31f031638c318c14c61fc31c38c3a4c1425287184b6835cc40a2096d04798b6c415660d9d0fd58298a6763080106d08318413012db184b687d8c1ae617730479824cc3e660ab30565821ac16561fab050e87c0c14c60bfd1658c350c142534b186b688684100637909458c2004154217a104c04fcc613520ef5073083824196a2b318fb9822cc2e95233185cf85cfc1cce087f0707827bc2f7e095717288333a7c6309a9077a8398415060e091dc882caa64630d6d04718f7441c2a1fb904ac8ef44133a34d1064987f342efa0c7504ae8314a77a30d6d0501823d42fba0eb89ee8c35b41d2a31d10501823d42fba0ab898e8c30041ada08e304ce8d3441926365107128335412b20b410b9085ce269a30c010701823d415a61f210f86838d27ea30b9f0b9f8399c10fe0e0f04f785efc12ae2a5106674b546122209809aa8c20d419192551877a8398457222d91065a485462f163e518f9982eaa5ca30ef515284d94611c61fcd0fc9831d254a33d4116608fb0478a31fb30739824cc15660acb043587cac51412051850e8fe4612660aca97c8ca8441755379186ee82b4a4f230c091dc8c7ccc2ee52b9184d4839841dea09d09ec8cd6442ee52d9185a58d6463e660c7292c8c24cc1355399184d58a6461266088a98c8c35b41bba09dd06ba4ba4611c60d0318d049a4611fa0c529d48c39b43f9a22109948c238c1ad608eb05b5833ac19f60a8710f08db82612308e30f8d83a6c16d60deb059d833ec130e0e950736829b43f9a2be09a88c3224165233e1074a87f3411760e6d06f5827ea6c2308b51308c2cac3e660b4a9508c7ccc16553211988085d2244230cad06494f046191208e3064d87cec2df60a871b7085d2414da0b29075683a5477c3085306494af8619a60c9299f0c322411c60ead05948324c1d2a088705b582cea63c30ceb0b7d4878614da1fcd1770c3ab4192536e18b7d82a1c58020e6c9570c35b411c617bd063e8263c2e9e1fcf0b97822642fd21fc504d2837643e720b5b1db0c2dac11b52b61867587f6a66c30ceb062d48d8618020d6d0736833ec15f616fb05b587dac19d60dfb05bd85c1c2ec60963076e8267410aa0e550ffa4b18612c2176105a0491861002088904f08378415a120618fb188c0458420e829bd0c8c04142527a19c9085eea77431f630509821ac126617cb05be4b686152a2c010fd68e686110e29a185b5833ea63430b93067e48686195a0803047a4ba8615260c929b50c25b43ec60cf31ea0824cc137a0dbd11004b2861ada085d052e85d8a71430ca5049c4a286460231209850c7dc410ca17289f90c2004680208889b90c7ccc2e6527218fea85cd27643080104d08e40266433f0105b148c86100208810fd38c4826a430b550b9a4948610320b989c90c7dac15f5292186b582d026243096d0fb18e8841b7a342115808284a7443096d0fb18220c150609bd1610c374c1425342184b687d8c1b7a3c409410c25b43ec6098304338315c101e0cef049f836fc7a822cc11f6087ecc1ce60933055982b2c10d61f2b13204fb06100208891da082604172209a104e88da041d521f889660c25b43ec60e330b99832cc12661f330559824ac14d60bcb13204ed06111208611d408da043f113d4184b687d8c19e60ef304f9824cc3e660ab304958272c12d6264191808284c1ba62b0105418f10613fa0a1c9620c22243ffe0e6f05ef87e225083172d06e687eb240830aad0ba44fe067e020a5897c0c5cb414d937818536839b477030aad041685d2267030c890bd4831a42e912d818f8d8326c16d60ceb068385fec43033f010bb14fa06111227010fb14da0619521f9104e84ea061d520e1106e84ca061636171b05b5833ac110e16fb1c40cb00414d9288184e882594780120818761826727e030d6d045e85cf4133927018bf187f8c3f112b0186e9839f41d05230184e982ff415052d0186e6839b26a03086106aa832d27203086104c04a40616660d2a9880c2dac3e352101850e82604179636018559832ca4c03093304d58318a54030da50ba44c80616d60d6a9100c24ac11053c0186dc838e25803300104714d00613021f890b9987ccc1de530018fe9830cc1925) (ReplayFast.packedGroup 6 0x2035850982ff471412fd58fb187e4419520e3904858342c12660b33075987ecc12560c6b076883a0c46020a1306be82c426dab1f630679827cc12660ab30495825ac1d062301053e8284c1afa1f3704bb82a4413b12f558fb18379447ca09389daac7d8c1d0a0ac505318318c1bca0b4304a98284a72ab0db7148a8388c73220c049f2aca4541c4636a504d54995611121f6306be8284c10d6096b049982acc141609f30fc483444138a1f589fcac2d2c19692f9585ae828726f2b080104d582eac2f5609330f99822cc76292d958400824ac16561f2b049987ccc15660e33067982d2c1ce63d149d4ac2fa419f12a9585b78cf942e9d22958fa885ca2792b09ab05d585eac12661f330459838cc1596086b059585d2c4e2b3b2113124ec561c660cf3063985d2c7a2b09811d908bee4116a082104e84a456190a0e2306314845614da0e9504fd837ac1175261584a582d2c12661f33043582cac40c12c15877a8f612682b0c890471823ac61b20ceb0f968326c150e36e11fdc85d2277cb080105308fa9267cb093d152848f9617fa0bc505094b79611121f630522827bc17a60de498f2c5dc41c463ee587048f2e418c536e5840083a843f4209809572c200411120e3306798b396440a09809a72cd41454a124e59d028200271cb1f2505094a3961ce217250bfc483961afa08d89fb2c200411123a810464826041ae21ff099b2c99943f6608730739824cc16660ab31f928382c3e56091110928239419b1266586e88344445092a6585358c3e264cb085b062d8296c16d60ceb07758221c2df636e10f8389a927f4b096d06ae82c626f4b1fb30539824cc1166086b0fc58c3e41bc92da586b6827ac754a0deb0f9e82cf43ff6099c9f52c2e8413012ea5867987e226d4b29910ffc49a964cf20a6c9d52c35ac11d630d905b5833ac1a0e0a87133c8db82714b17490f968fee2614b0d7905b583b6a7e4b3b2504004bc96167a1f3d04ce49c961386099c9d92c38cc677209809992c200412da0c191290828744d7209809c92c25f41439292585598c49617960a1c9092c25b43ec609bd06de8320a4c4b096d1a828c3e4196a08b5074182e745a09342584008222412da0d9505ca87e54104e0c1705578307c1bae1fef04d483984166a094b05a5824cc3e660cf30665831cc3f1209d104b8828a41a193ac586b98ab167f2235049962c2004111209a91ea2824cc3f66097306b98252c57220dd1065a822d4104208c11f9087f24196208089ea2c222412da0e33067982b2c10d61f89187c8a11418e60e731e0287ccc15660b4b0f95832d4116a0a831222c2e742eba0a1c9422c200411122b9106e8836443f920981046085d04196a2b3104044f616128e0d671ac2ca9444b0b20051a824e6163f660c730739824cc3e660ab31f1c85dcc3e560e0907728320a450b09d106e88da04172209111f904e21611121f631b5087e246d021fb307398f01412660ab306be821ac3e5637a09682c37541439350584b6838f4187a0a1c9482c200415960bcb049982acc3f660cb31d02c27441ba20b9116a8488161b221f889e02c7ecc1ce609330559821ac3e5622f89802c214413a1200585658272c179609330f9982acc3f660ef306598fb027bf3221104364b7e66e420a6a9afcc24cc3f660dd09cfcce56419e529f9849987eca63f30d6d047185c8c114636f9864982674150e2af9867585fea65f3172d044648be661f20e829e7cc33ac150d2cf984438324a69f30c0106b6823a41dd216f8987cc7d8c13a62c209fbcc2dac10f60b749bbcc22642e7127799c9c87c0a76f30a7104c04ade613aa098099bcc238c3e360e9b05b5837ac16760cfb04c383a5414da0c25173cc7cb4192536799d48829b24cf308e30bb182d8c2f2622798fa98324a78f309330f99821ac16560a1306be83a0a60f31f3305d58318a7f730c2d06494bee611120ea9065487e22777332810f844aee63f9a0c9299dcc200412da1f63048582b2c143a342105de8b4a4167121b984b687d8c137a0dbd0f8149ae613d217989d5cc20041c120909185489ce279731fab0559823ca69730c8904758c36419d60aad064d8db842f9a17489b9ccd8441d0527399e948260276730e6d1cd08324a66730a6d045685d227a7336e115b0827e26a730cad0536494e616d608869c9cc35f41425293994808382a627317790531484e62f8209809f1cc222419e6090b056587e24684208a51fc4488e617b617db05b587dac3e3608870b9d8c0e667023228901cc7d8c47b20a13065282ff41bca093912788362a47b308890435825ac12660ab306c5827cc3f1208a506f24fb6612e23b58976cc35cc115609090f9887d0a55b30889059587cac3e660ab30bb9839cc121208c906e84c3661ad608eb05b5833ac19f60a871c404ed663ec60a130491831ac16660eaa96acc2acc3e553559865a898441d0539598499824aa52b309ab0fd5824cc15660cf304798a5c412113a598400825b413520ef50730899a41b2a31e91b4c82b1c196e0e4f05a787d3c2f1e0ae712848b7245992299904c08fca42f8208b516c88ae425333080106608230412123d9106e84da6610020889178c8cc641bc20be105c485e24134e1fa7123089ba418e609fd1f288e0a25e330801050082e44572234a904394cc6612da1f6317f48318c14c60b83140c824241ae61773049987ccc1596086b059582a0c1d06230106de8d0841d2617b70fbb8284a50330801044487f4419823b6897f4c200411120bab0fd587ccc15660c730479837441c1209090460820c476d131e984b685e74173a2ee985318dba65f220e829374c20041112088106f082f841712178904d3891847be21fb30739824cc15660acb043587cac46413b699c548200411120e330679826042f6e1f7705aa8312c166608731b408374411921f889334c200411121f631f9889544196a1fc906f08252c1a960b4b0ba5824cc16661f33045983a2c13660c730bc582cac3ee617ab06e882a0c1d0609090631823241ca61741058885d641bca)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x94307298314c14fa1f029091c7d8c1426086b0499822ac135635289511c7d8c19c60a931c9a83adc104a25c30bb28364c1326349d0531826ac175609330f99830ac16561f031d2c82f6415ea1ffc92e1c22241ada08e30bdc89e0c1b6e30431921824cc19e60e8b14b887e247c860de50592822941d2a0cb7059d8226416d60e5b046d837ec110e0c931ca185fa43fd2095904ce8300c3e71394386508ef7414c6094314214f90e1716178b059987ccc1c160bab1e214c90e141609ab1e21c839414c61f3704a185fa450871fb104fc4c10e11c60bdb111c82dac174a2cf893c1cba0c12660a0b04d58839414c629150f9b8250c16ee17e90be6821343f623d389741c222419e6088b1d41ca3943f112a839a4182a1a65070e95059d8c80471052c838bdc8cc0a69070ceb04758e20e58c20c009441c32841c113083847187cec150e2f0390e683a526e0709db051d825e412092b0386508f6f266071f6315be89df468061f6505328880c126631fd0509825ac1b0a0b850559836dc1d6e09f317fe4880e3ec6086b12fe8284a680736fd0fb18284c63fa093314fe87c945df92ffd844482994158a39b50fc4824cc1ce20d7304d58c4e4181125fd98fe824cc53fb39b5177e4c7f613560c6306118bbf61b0a0db69b7ec222410d60c6b04b5824cc16660ab30b858322c13e60d8505c2836dc1d6e28e50fbc87cc43f11277d9c9a82e141d6d2b7d9d2c8322417b2275d0650884f47b7a23bd04628a1f418c60c230411836dc16ee09a5074a82cec16d61f1b0bcd85d2415e208ad114a4a1f611120c8904d58a56412660cc906798fab43f123735074a48ef61dea22bc9edec7d8c1426086b0635825ac12660b330559835cc13560c8b04f98298c18c62971104e48af63ec6333d14b88d4741266086b05098ac741bca178b0fc587ccc11660bab0b958bcb2667b1f630679827cc12660ab30495826ac12d629890541484f63ec60ce31c9a83adc1dea349d114e824cc19e60e8b14b888b7441ca1f370fe285fa477ba0a631ace888e4109a260c9deec222417561fab14ac87ccc15660b310bc5823cc1bca0e090592820a41d2a2239075282cec2df20df9185248b7611120a0b0705824cc16660e8b05b982e2c1b560e0906f28f27418c5275d8fb18a27419c63935075b8f04419d61fdb19ce8917412ee38ad046287f143e6e08d905058382c12660b330615821ac1a560cf51be649176693a229d0741824cc16560cf30f998a5c417560ca11ace8298a673b0d7d0f9b825dc3f8a38ac9acec7d8c12860e9307418c4b416561f370f9987f142fd2177304fc82cc41211229d9a6687d8a793b0bf9041483a92693b1f6306c98264c5dd1289d9d8e823144359209d84448bb641c121f8914728fb62763b221d10d64ac763ec6095305a98318c5f220a829a8ec22243ec60d7306c5824ac13560e0906f282a0c18c6082905fc8394c6459221d864487d8c11c60be51e08833ac13b60a3b15b68a5c459da093304358284c14a62eed075b830941926088704c382dac1bd60cfb074d8810414d92eed84448322468da0bcd0736833ec16d61f1b19d64b3b61ae60d8b04d58379414c60ca117b6483b651ca3d2d06db4bdb611122ed90704820a43f112b6d864487d8c19e609f3049982acc1356096b06318284c2f860c230411836dc16ee0899048282c1412f20af119bc85d2268db0889064487d8c11c60cf304358284c14a60c9304c3837ac1d3633ad8ba482f243f121f310fbc87c2c16660b8b06d58ed52435b38ad04bb4fab6164a09a51cda836da4d5b08e3059d822ec16d60deb0443827ec19260bcd07364e2b6191230910ba485e946a2221149796c318c1ca60a829396ca5c42fe20cf31d1a87de2465b0cfb16804f4b6113209049696c7d8c1216086b101a4e4b610d60a129496ce5641505312d87418a4e411b13e2d90a8837925c5b088904d58a56412661f3117524c8b63ec60a130435831ac12660b3306c58262c1d4a0de49016c24cc3f6609d097e6c23f4192537cd8fb187ff44ef13bcd86f28318c12a60ea491e6c7c6c1d360b6b06f5833ec130e29cd9b3c8238a639b20cd1766487361c4a0c929f66c2a2458992ecd864488d3411d60ceb064d82a1c2e922c0106a68c332699b092b04d583a0c519b0e9305314c336652209769066c322410921f491aa689d3658023b4d85438ad3619d6334d847588d3618021f6106b082d026a9b344d04dc83bd411120c79043c87cdc196e2c4d0fc4833cc786a093306be824ac1d052c4d84528bf52689b348d065b836e41a9a0ef517c648136150e3fb91b704be3618020c89047187d841ac20b4106b5823ac16d60ceb05ad82cec19f6095b054383564551a0e9504e4824947bf12a8d844482c9417ca2fd51b6a87e22691b3a0d0bdc8353418020ef50fb08358416820d6b0bb5823ac15d60b6b0fb5833ac1dd60b1b059d833ec1b0e0c3b05438376c3e120ab11cba49836616a0b769d06c31c45e6a0b090bdc83bd468192c0d84e483a52681b0c01047187d8416820d6b0bb5823ac16d61f6b067582cec19f6091b066d8256c150e29f50fd28ba8461e929f586448238c1d2a09c904928289445e926f587418298c18c60e531c3848bd612b20c93175a821b411a60df1044c87ce261eb1f630592826941b6e39b50bfc824cc1916092b04d582ccc15060c6306358c62272eb0c89047183adc12f239351c3a82f9413920925175a821b419260b770fa98cad41a0a0db69c3ac238c1d2a0b250fd28269419260db706168e6d41266092b04d583a0c14c60a7d04a18314a736b1f630445821ac3ff20c2305094bad6191208e304e4824945cf2086c995ac7d8c1c46291504d5824cc1116086b1c7287fe2616b0b2504d28f9541b6d2f3584788ecd26e6b0b3b05e48c842766b0db706788321416ee0c7104788e5526a6b0e95129ac30941925393585a18a8d414c60dab059987c2a5c6b1f3306c985e2c1bc93a35849985c2a546b0e8505a183b1411f13c358fb182bcc13e60b3305598342c12d6) (ReplayFast.packedGroup 6 0x2f2505b14a4ee2e0e223b059e82d8a7c7736e505cc4b8ee2f220b910ffe498ee3ee217489d1dc7e1412ad2a3b9bed87d8a647731e10536488ee1ada17fb0b838267416c60c5d04b14a0ee16d60dfa981dc28141cca0c049fedc3984135208089bedcaf6c19c63f9b04b64af6e5336279a99edc29ac142523db84008bee45b2a08c106e84976e2f460a6306428248a63b7096d0fb185d7416ba16fd045a8284c2e960e93045985eac2f452cdb8435829ac12661f3304a5824ac13963f5b904d82a0a5eb70e330b9989d6e12661f3304958956a66b73b21043085ccc5b2a1f3312adca9941d05395b87198e96c2e65315b84b6839f4173a0d9d065a8ca6c78b53a5b849987ccc12560a6b182d4f16e12960b4b049987ccc10d60b2b182dcc3e41505205b912489e2a7f370a1d15858a4b41595279b84b687d8c1426229d049982b2c7ee60a1d05318be445601299b84b6821ac14d609330f99824ac135609cb1d7883a0a65371f6304a585d2c126608b3043585eac14260e530bd14826e12da0cb51222822d26e370801065a8efac118235f9056548c6e12da1f631c0d8b6541d060a8304be835f46436094b049982b2c10d60a1d0b7e8284a6437096d065a822d416aa175d10288212a7037091106e887ecc18e609330f9982b2c16963beb8400825b4196a08b51a8082304143a0dd10bae8a7ae1ce62d590541487ae58d617371775ceb2c10c222eb0499833cc5f7224ea9175c252c1256229d1a8089e2a49d7096d0fb182b2c4ad60cb505a585d2c3e6608b3059585eac15060c6305318394c16ba3f7292b5c200412da31e90460828741ba20c73073987ccc15660b4b0f95822d42eba0a829635c20041112096d0fb1826a41cc235cb16ca83a0c1506332b1655824cc1c660e8b0565821ac7a8a098105448caac173a3f29050e822d42dfa0b4b050983a945c6932ab8400895442f823f309655c200411121fb306b98252c785609d106e882424116a0c290410823247e41332b84b68a4ac196a08b505ce85d74715237ca9495c252c1696174b049987ccc11660e331ea2831cc3ee63f6506e84f0ae11120eb30fd9835cc1b160dd10484837942eb208c905884df2e1002096d071982b2c13020a1d06b882e747e6135cb94cc832d412960b4b049987ccc7a8a2ecb86398ea026d9708d704c28e9627597096d0fb18de545b2a0a63074182a0c1d260d9d15854a32e130a0c85056b4832e4a960a829fa5c241453160ea29ba5cf2545229274b8fa885ce276970aad04364ad2e19d616fb073648d2e1ada08e304218290c1819254b84b687d8c1bfa1efd05098ac0414392e4b870c828726c973f79067d4992e1b9a08d504064a92e1ada3c4b04714892e3ea60da29e25c210c188609629a25c28d4140617749c25caee418d9284b867585fec7e01204b8fc6836343fad2f8b86ca82e541a69278b958582a0a7717096d0fb18360c1706087f043182f4c6dd1258b9a588d34273171f6b0bb54a62e11c61fa50ba987d4c3e720a6d14d08236a751708e304d285c8c5e05228b84b6828f4107a0a1c9a45c9bcc1acd248b8f8885c441a49288b84008a5641c122e2d04588ede26e170cfb073649c2e195a0e030fba4ac2e12da1f631f058284c10d60a6b049987ccc135609cb17ca8318a7c17096d0fb185bf41ca60a1d12058318a64171f630565821ac66e52c0b8b968213414d9240b92c882b2a701708890fb1825141cf1200b844485f2462912ff384b6823cc4ee20ab305ae87eac18c523f384b687d8c1ae617730479824cc3e660ab3056582cac3f562373063149bce100208890fe8820c4181122f386b9823cc12660ab31fb987eac4bc528f38536839b4115a38a49fb9c25b43ec60acb04358b1ca76e70c2317394adce17b23a5899b9cd1cc14252373872987f0c55e21f029ab9c25b43ec60e9306a18be543e0521739a0a822b461b12e7384b687d8c1de609f30f9982acc1396096b1639cb2c41439347384b68298c18c617430fe18287240e71f25061189804736937b38400822241912096d0fb1825a416d217690fb482d1c2ece0a7704fb833b41bda2c83042487d2449660d8505c2836dc1d6e2e831c9a8824a49672a23044487d8c71260eb70be685ee44da6329311a982314124a0a2519198284c7b7a086b04b589cb412660ab30fd98362c13e60de50fc4830a45721323384718294c19260887064382a1c1d0e0b6b0fb5833ac1dd60cfb048d8336c187609db06ad825e412b239d306db8924c5d0539d38600822641c0a17390590827c4109a0e6c9369c2224196e3c3516968e78c52e21f8904998bff4198a0d730be5826ac14c60c630bbc8302412e23b5905be894a246a71f6304718ca4c1d2a0b3b0b9d87cec16d61f6b067583b6c1076088705c3825e45b260a1305298324c6646093306798ba0c52e20db7044c8dc0c1c0a17c306388318c3f560ab304798a20a5b2708890435831ac12d60933059982acc13560c8b04f98318c3f1217c310764ca4e11121f6304d28cf8c4e260db69249c24cc6bc5389385bc820942f7235129049c24cc13560c63061189c4e14260c6b04b582ccc15660c8b04f98ea0a6a2731e31cf1832dc5606088904718294c67c60e95059d85cec16d61f6b041d8221c170e0c9306168cc8c12660cf317418a5c43f120db70552822647c5a28a299f1ccd8c134a093306db8d78e135625e386118318a73c73c3514b8880e263c71f6505328848c14a63d6319b1824cc13560c63041182ddc12ee082d04718dd8c66460c93044382dac19f62b629bb1c2e1c3ed60afb15b1c5cb418d933639f568b4b4196d3d638444835b411c60e95059d85cec11760b6b0fb5837ac1cb608db041d837ec110e0b8704fd8324c185a33230499833cc1be639b5169687e241b6e0cb7044c8a28c1b560bab059987ccc15160b2b0be282d6412b217390f9c8264415fa1f03053e8314c18da0bc30696826741c5209dd063882c1251470a6306318250c2f860c530582829f418e20ca110c44cc8e3ec6092b04d58298c18c6))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17c11016833ca6a9f21390ff84953e11d630d906758326c150e24071b704b93e11121f630509821ac12d60933055987ecc125609f306e883a0c3f120d111dd04813e19d63f8f84758cbda5f1f288f1e4782fc41352298f05f74ce3e19e6333d049988a725b1f0a510fec828e418722f5494c7c5cd41296093304358c3e4651e0b9f1d47cc7ec7e02330e9947c26143f1a26689e47c375c17de234d0475833ac6fed288f8fee82fbc127a0b9f1d878375c754a234c9d87c2fc41352330f98fd8dfdc19d6170705b185d8c701e3e0f05c68c51c3fdd3e0f844482cd41696174b0f99822cc18e61f7306e882424119231471a124e03e1ada08850542824bc139e08a313924dfde193616fb05438bf1c6dc133f79ebb83144405a08ca96fbc2614127a297a92fbc222419e60af3049982ccc3f660d7305d98274474ee0e08957bc9ddc65ef0c0105b08238416812cf7853e8320a69ef0ceb18a3493de2fd21fc512bb4a3de10a209d114fc8815a7eef0ceb17bbc5bec6a72237693bbc23ac61b20ceb065688dde5d0e3c109ebbc31442ffa0a749abbced2c2e912577844c826941d2a0b3b0f9d82dac19d60dfb062d8fe0274ef1fc905284a9de53220d72993bc7d8c7b7a22bd103b8318c2f860e530582831c47c6120778444836ac52b20b33066482a2c2f892bb7875b825e4726a3dbd1039836dc11323703070285f0c18e23ee49f5bcf32412552eb78400825b41c660acb15eb4aade670232b78f8d8326c1d360b6b0675837ac1a0e17fb04c38e15a416f096d04a582d2c2e9609330f99822cc15960b2b0bd58287454920a82929bcd75c710539378bdc839844a0d3137864c82d02426f0c5b040382af414b136378b96832324c6f0c89047183514168a0e94911bc3824686e0908961bc2264460d34378400822243e6208b110a44c0de179a0cc305064ff5e2ff63f0118a34df5e1002088905b88be2257af0a1d0bea8260247af284b1d234f75e1042098096ebc8d346baf0d6b0475827ac16d60ceb06f58341c150e1ffb1c2b49b5e46ae2fb9067983bcc12661f3304a5824ac139632ba9c6bc279461f2086b0535824cc3e661fb30b998ec8413a12b57868387fec592d23579473827427aaf255716abcbaec1cfa2f5a92abccec478ad395784a582d2c78b609330f9982b2c10d60b2b12a54e95e10020909065a8330451513c578400832d4116a0d5515bc4e15e129a29e6942bc3b5442013057876a8287240af1f630465821ac14260b2d06fe839d2572f0801044487ffc11020c810770827841bc20b89052385d1c178e0c270f9382a9c1b4e0867070082c042f723096964bcfc04798d34978f888899a492f1f2d0fd282c8c15a530979ad38328442ce236704b689b9c63ce0e67051987e1448c21fb30439831cc1ce63c05049982ccc3e660ab3052582b2c10d60c4b05a587cac1506254b13f38251c171a3fe705b682e744e413fe784b6828742eba352093f3c8d34669a0d6b04f5833ac16d60deb05438979e1a0e1ffb14f3cfc045e8d31e786c687e341a4e09471b73c85cc469926e794738918275cf388306b5823ac16d60ceb067d8326c150e2c0112e34a39e3f660c7307398f01412661f33055982b2c16961f2b1fad48d9e61f2086b049987ecc48c1256784f5837ac3ff63f011d524859e131a0d4d04a38e99c17a62c669d33cf19c129a340707334899e1aa20bd09e33cd19c58cf094d07334d19e130a273b151d88a741266086b04b688e9c78b60a83045a82cac11ba307891d3c25b463b6175d1b9c4d69e3e520a69054a85c54670209470f8d8326c1d360ed105b5833ac1bd61fb30639839cc780a0d070bfd8261c12661f33055982b2c1856086b05a582eac3e5630f9145082a0c4a96262707338fc0419422e2704c68826a5c4f2d8111a382d8a4c4f096d0fb182614684e0a1d05ae85bf46f8d342784b687d8c16da0d9d0ffe8394c3f453fc787368bf1e480e0a6c9be3c284c1d261fa29de3c24cc3e661fb307798faea7b8f0dcd0b9685eb26b8f31fb1a634971e19120a6d065682ab45d0e17489f63c5cb414da0cfb0b7d82dac19d608870b838f31e16c627470bb14d31e5a023ffb067d833ac16d6170704438bd1e16c623470bb149d1e1ada08e3059187c8c5af5234786b68238c1d860cc304ce8348c19252947866189a42628f0d6d0bfd85c1c16c617630f9188202748f08e31ffd8b02c19d60cfb0b8382dac16c61763044382c8c19860c929fc3c8e1c1d2a0c8904718249413923b3899c3ce6841cd92387847182cec11760b6b06f58221c13f60c930616839b27d0f0e7107044ba1e409a08e29b43c330c179a1ff49d43c322419360adb0ba485e941ca20cb89a43c2e645c96080105cc89ae471f5208791808e5641002096d05b485da45a592b07950083a52660f09a90ff848c1e134a0e049e83c8d3411d60ceb1ffd4941e1ace210717038c41e1dca35fa9083c202415ca0a089703c35cc2ee61f73049987ccc11660acb059585d2c6575340784c28a01a480f0c89167d8238a500f31e918ad8d562400f3b7b0bb14ffee191208e3064d85bec150e36e1053682f342f9a24fa96fdc3ab42e9135fb84f28c3e410d623291a454c7ee191208e306fd85fec16d60ceb067d8326c150e36e105368b3ee105a1fcd127dcbb842e9138fb850c8260251f71f6304098304c134e0d9710dc8e7e452e13b7b9792835b256f70d6d04718228c2e462d7b84ce8230c1925257b84d48a2c41c11297b8400825b43ec60d9505ca82abc183e171f069a8f16c12960b4b0ba5824cc3e6608b3043582cac2f5626f49fddc5ca461420da504d149eee764230049dddc22441b912bbb84b687d8c1b060b830fd14b6ee16660bb29addc35b418ca08b905ee8cc8263770ac304fc486ee53420d6a9f5dcbee41ba12ebb8fb185ccc72b61f3306fe8cf6a65773f5b074148aee15220e2d06e44b2ee11c61f1b074d82dac1bd60cfb04c3829b41cda0cad1df049cee40b62a3a9d9dcec846e352b3b86b6835ac13d60b6b06f58341c3ff6) (ReplayFast.packedGroup 6 0x17b904d4832841dea724104999df0410fe3b8b0431836ac17560b330f9987f2c18e667c0bbe0d81041abd57c1a4a0820bacf833f2f05be51f061112299912a88fcc4196a1fc905a587e243e662ecabee0c25b43ec641c104de836f41c6e17b904d4839841dea088305958b6543e6629991fca50706e1820bd70bdc9530413ca30f90435829ac12661f330fd98252c2e660ca1316054b065b4a32f6b160c20041dea38d706e8832d4116a74c184608f75aa98358c10b9b91306c08217d6bc60cbafc1b4558c185d183bd45ca221eab860c32842f727e40b060c288c45e540c19fc385d22fe8308890fc48384475020cd1057a82942ce8308890fb1833cc1d161f8906649790418e60a730f99822cc17561f8b1de6535061ae608f317f9824cc15661fab053188fcc7ee549419ffd8370c19d661418bfd85c1c43017e4184d499902bc8308010444823242e6221390668599065ca20ef53920824cc10d630f916355c906100208890fd9835cc1ba209d1048483824119217410be087f247e4178418fa885d22b083092b0f95824cc15660e731f975810663f6281f06758b4fabf030af506288f14413a17781843c8313aaf030879052759e0618020d6d0474833a415d20ee90fb3821dc19ee0bf7060782e0410820b1d0bab85ee4135243012cc05e6061c061f38acc0c3284b602470104878ccfc17a63d5f043c826dcfe020be506128209478220ceb062d828ec11f60907052c82ad4d902177718f28fd2c176d6c8186448238c66f217490456829b419f60b6b046d8221c2e720c9306948a62c1d197f01b7808fddc3fb56f018f7c8d3e412860b31194f8298a8e030cbd29809cc02b6030ae106bb8887c3fd57301993282962a6030879172882ada86030ee5044282edc1dea2e51073088d5c1aee0ab704c88f9bcd203087917ff524061aa23cbeb880c5e14a2031f850b9b58406690e096ca080c39b414da0bcd173c5b8061ad608eb04f582dac19d60deb068382a1c3ff63f013900c5d8c56f60b62b100c382454ee0804be00ca77ca8015c0186e0827e2d80332cf074a530063f320ad90b9c550061912086905d485d22f0030c8904438261c16d60deb067d83a6c14da3d9f07364bffe134a37789bffca0ec19f527ff8600824841a420b0499ffc2534121d23ff84a68259a7bff092105a04b7fe3f9a26909affc21143e1125ff8f848b07c2e3529ff8fe6823f410e921ff94208277a7dff0ab30f7e8c4926dff22ef064449bfe54960c7e9d7fc29e43f0a3282997fc22d478ae30569e7fc28941db12cff8400825b419ea3957135f8f55c50ae08b49fbfc30041ada0c55072a8cbe276ff09470fa68399a66ff09570fa68359a7aff0d4d06b34b5fe52fe096d06598b7245249297f84b6838cc196609330559824ac13560bcb06318298c6ae60d9d1dc44b1fe17a628fb10dc824ac1a560b2b049982ccc3e660e330555832ac2ee60bab19d88318c75720a629adfcfadc110525bf86128c6ea737f0d51155f4a6fe113231bf84d282412437f0e5b046d88e7a5d7f0cad0701823d24d7f0cf51cab8fd7a557f38830bb08c77c487d3cbf8b9c8ed8419120c1b059d833ec17a20e950736829b41d922cbb10204ecfe2e5a364b13af4ccfe121e0bd31d2c4f4fe2e5a2da0969fc5c1c639d353f84718340c17ca086506498240c19861f7505da8314a4c7f0d510b9c82f4417ca17111c564f0fe19120e6d11e68a3ba487f0c890471835ac11d60b6b06758306c1936095b054382f44692e171104ac85d24750e0aad07018e12a53bf3483064d4c77e18020cfb136f82dac12422920936fc322419f61efb05b583bac3e360a1b05e885c442e9217a515144c37e1ae6094b1d2b4fd7e19ea09d5045a4dd7e4a9e388293afc31345f013b5f86448238c189a28f291afcdf5c1c113d5f8fb18817c455e0a631a3982d0c1426320b0535825ac12661f330559835cc2e6609f3111b4f17e12da081d060e87e9c10ae2bbb069b8817e13561fab1716824cc156608a90719823cc5115239f84ac85ce27b3f17cd10204b67e1d3623cd06f58261c5801299f86448238c193616fb19c083334159a17ac9d4fc2a0c15fa0cb8994fc26ac52b23c9f8499838cc5161349f84b687d8c19e60af30779827cc12660b330f9982acc2f96092b04d5828ac1396096b054183a0c65de254b1f0f4c47e1596086b12a54f87e684e0b7d050e83a4c16ba1fa2950fc7d043f820980910fc33ac503d3c1f857e82ae2583f0ceb1a0fc5bec150e381f96008a732503f0a87100f4c07e19423fee900fcb0046fed3fef92f785efc17a62125049587cac12660ab30679839cc5f723f2e92f7c87bc4cca290519978f14243df0ea917dc8e2141de61f3304e58ccba55df0e831977ccdbc3ec522ef86b5823ac16d60ceb067d8326c6f0128ef9dc0829b261df087b063d82dac3ed60cfb06438a73276df226f16b74adbe62de338099b7c89bc7271236f845c87f941d712d6f8fb187ecc780a093306be8e4b262df204f064d485be197a0eb49f37c236c19b60b6b0fb5833ec11360c871fe3489be12da0a83074185bf47249246f8535825ac3e660ab30b99827cc5b5d2faf86e88b6bc13a127af84e582f2c3e660ab30779832cc5b5f080104448344412222ce494d7c2004111209cb05e587ccc15660ef306598aabe3f123a8104c048abe159609cb05e5824cc3e660ab306b983bcc196622369f97c374413a20d1104888ab92765f08011f17825b2665f3505049e82e7a7a5f0d6d047183b0c198636f89c97c238c2ec60b630661889e27c5f0d9505ca8be3a6c5f0d6d04718df3c2ec60b6307618330c133a31f906fd82fec16d61f6b067d8381c4496086c9be7c35b41a0e0b0705b587dac1cf60dfb05bd827d4133a0ec30faa87fd2639f0dcd19c38e15a7d9f1f8505c68b33c3f3d26cf86e68ad2c2e0d2acf8fc28358a659f08e3041985f4c19252ccf9a7b8ffea699f08eb067582a1c58023ffa9867c31d46e9e0bbb129c8b0026e9f0e6d13d0831d2769f0801048483824686e)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x26cf15255282617a60d8d15288dd2cef2208cf045785c141d0a0c2f05d88a6fc46964161041d5602612f6177b04fa83032e01308890bc48269c3f4e2b96bff8c36c44c955ff1864482bec2df61f6b06758366c2e3663f12df8c3ac4f7216bf1864483a5464620a2537b058fc64c761f08a1f8c326c2df60a871daf5b7c6cbe2096304568c8ec2e0d65f186448258c1a0e170705b5833ac3e3616fb0ba485f341cd97ef1841b87e342e7d6ef1875888aea9de30ef317dc94642ade30e2516ff59bc63f1a0b8d06ef5ebc6f9e20e950512838942e920c930fa88962c2e517cf1847182f943f4a38ad115d8324c15222691047e85fd46e9d68f1bcc0894d291e30e03124b5c3c61002096d0fae82b741232395b1e2d85cd415820980abb8c24ac1396096b15775edc651625390adb8d5d4497a228b121e85cdc67c7662910bcc58dc6ca620ed31600828cc190e0a870fb5833ac18f608eb077a825b43ec6727106c182e0c17c617e30ff18215c3eda0ae3043f85e8c13560933067985ee45f720ca129c85c9c610020889243887f441062098906c487d9c142e0d9704ab85ee4d0e2234d06b35a1c6135256a0a438d76c419ee0e1f0fef85cfc2f726fb0afd8d8b84cf616fb1865098b84cf62234d041b59ec6130a09a91947956c4e6a231e9054183a0c126620b705658826abb631f6322d88304c2f725c50aad8c261451624f60a2d8c5ee4bd6208770757827bc469a0ed704d482614f2227160af58c3284da6264b1147389b5cc5c27d5117dc9cd44aca2093305a58f16c1596086b0f9982cac1d0650d10b9b8243cc6a164b184d498b845c0e79210542927829163098515b98b5fc9a8279113920895ec7abe4f6133f082424126667412db082a0c1d060acb0615821ac401632ef13138d27440ed6d318600835b418aa0a552818594c618020d6d04689b24497220ef52e188f41c19d20ae90fb3821dc19ee0bf70bdc832841aee3e6f17289834451ce26d7317082adc13227d513be888dbab8630c0106b68315414aa0a1707578387c113e17b90bf78c3bc19425031b0688a39c4dae62e104c89f5442eea77d197dc95f4615fa3c5b2b2851f4614fa0afd0bda8901c1ae94bd1aa70825b2e7a37ad12ba89e38487a3080104b697e0413a2179104288a6bceda20933049582a0c4a961efd0635825ac143a0b3305598b55c176609f334685db4610020e3306d9833ccd1a17ad184008374c13ca30f9175d97e0410d60c6b04b5824cc16660ab30fd982ecc13e609d10bc882144d1a37f4104c05234617e6170b1d4a54346d6a2096cb068c279461f2086b0535824cc3e66173339a855d463f660e73049982acc3e565b60b5a8cc76c62b60a1cb9a8c7ecc12965650b1a8c5d7c4a9e234cbea8c200412da0cf3057983bcc13e60933059987ccc1566094b04958392c1396096b045a9df844c4a0a830bae820843fa95651865a9a64411694651871985ccc19662f5b049987ccc1566092b053582f2c65dd5c5184b687d8c137a0dbd06cb8220c12560b2b0f958b65412661f3305598218419e60b4b073988f6c19694f91843c8343aef230bd3177555e4619260cad0701835d2f7230a910416828941b914b9186078267cf321539184d5836ac17560933059987ccc3f960c7305958fcbcb921459192b388d32f3230d5f2cc8cdbfc46996991840083744e98209d0a8c8c20042f660c730779820ac1c560b2b06e8827447d822daf05be8220c5c761ffd04c089eecfe816291840083744543e09d0ae48c2df41d056c9184b687d8cfcc217053b888360c2fc61fe3042b834dc3f0a0b85043f820bc17a60a631e2f8f27c135577118bdc83bd412da1f633688826f41b7a0d97071b8220ca02209a904958f3249ec16d11b48882f9c1dae09a93c8887e14e2c1791186c58f27cfac16911ba089f844106e411105e994402822358c128805f8461352721107309584498c24c10ab08dc90412660e330565821ac9ec228a116355c84617a67c1114588b7e4b8217c11a6089cb82b8230bd3187c930463f0a173eba08c200411121fd10418836241ace310704d495a847475501184b687d8c137a0dbd071b85ee46b7e28b0bbf0ccbfc12d957e1990082ceacfc3080104449978412120e0906b8839c4130217310fc4833cc126609ab06318298c14463b72b2f0c23cc15661fab06319830414c549e184009c90412120e0904999568419e60c7323e087ccc13020b4b0610822d2f5c30a851da7897dc446d4ae191ed8d562e5c330f919249c902c5c30e330659824cc1566094b049582f2c657554e186598e56c5aae3efebc70cbee419e60ef304f9824cc3e660ab304958272c12d620cab7b0c5ca42e914f61859587cac3e660ab30bb9839ccb2c15b61988f82a0ad6c3088905958ab643e661f890bb98fa1afac30d8b0bc587e2c12661f330459838cc2ee60a732cb0c3824ab420908a4b0d610455dd7161844487d8c1c8a2de4a0b0c2dac1af57e61b3c09a184e3421f17070f87f7c1c7e08370bdc826a4a4c26260a530c5fec2e0e2006a930d810410bd62618b9f82f4c130a0e61077a93186651e299918f48a2a4416e0933175b822d2d0c308890fb1829141c8a0be7075783b5c2f7209a92cd0827bc17a6098506f28362c2f161f8b049987ccc11660e330bb9829cc5162257b048483bd4ab43080106e8827442e822138acd0d8104175d69a1860082704b80171a18400822248d421fd104188365c10ae0d673b50c3bd4726d56a184c293504181146a1b5108339415ca0ee53990834dc1c6e0bd7226085cdc51960ef50beb8b0547cde08d704d2821e411320ca111ab8264415720afd05418f16c72b63b3b16ca53c863e7616fb1b70829b4191208e311bb8f04419a62c0cb990c2614150a0ca136908267caf82087eb690dd484113e7920ba90d94842f7e7920b290de484928217cebc90c200411120ef5136b8b94451ce2e0719628374415123a8104648b3fc7fb617c104c0829445b760d32b510c25b43ec67dc106c182e0c17c6099f0fb682b8c1a6e) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe2f04bf835fc2dfe17e9053f8226415fe1f7f073f833fc11fd5739b19c8300415ee0b8104209ace615c21feb067582534a2b1633986448238cb4720ccd0566827343f0a094d329cc35b42f5a0cfb057d85bec16d61f6b0675821ec1bf617bb0b838fc042ec60b6318c8826745942095d0bda568e6129a4e59067585fec2e0e3f010fc29f0e65e8e088704c382dac1bd60cfb074d8ce04787d783986bb85fbc2f5e0c5f04af8293cb5b20a3304a687e14fbb268591a8295764159609cb05e58323c12661f33055987ecc1de60cb317d75f766171a1f9f195b9a964670223d6aaecc7f746a0a0acb05e5824cc15660d73065990764556e3ecea0ecdc904f5c2088506e7834bc2fd20899127b8296466c2299ead6cd2d642ebd6ad98f9c8264415fa29eb15c858b6696b2090ea16cc32247efe36371d9f8328c12520ef0aa6cc35b411c617bd0fde821f43e2608930fdf828cca2b23a2939ac5fd661c060ad2afacd61041d056f598fc482c443f921741198359d663f66092b04e882a0c13223c1ea5acc24f4a0b17359860082e3415be172d06e685eb419f60afb05b587dac10f617bb06ba821d42f6a0c3505e082d02a2b30c89064d99e6282b30c8904718a67cf4b24f20a72cca67c503d7659844a821e43f1e094f30205e966199a0e6cad2ccf71c10dd6a598bd78317c67022f76a92cdee64b6e1625986b2823941dca30f91bd2829ac12d61f33055985ccc13e628b117d75a1665c0e62e13d709e482a0b31f8d24585816619120a3304b18341c2e0e0b6b067587c6ccf3316fb14cf8de02f733350505e58d804ca314b99867593c82e7330c8906d487ea42e91439986c69de42fb3308890fb19610415060e8305a9825f41afa2d6f1727830a413a1499986c587e2c126608b30565821ac2e562aeeb74cc33cc1de609f3049987ccc1566092b04e5825ac45162aeeb94cc2dac11d609eb159d8341c19d60deb0bb182a1c3ff62346b24cc7ffc117e0abf074b8d6141a9d48998fff90264112e5e19074b502663ffe5319100295c64187e5e19045f55c663ffe5b191a7293464e6315b198fff9f46454a27319af0c82afaa6331fff06a78253cbc317d19861f834fc54a2094ea68cc30fc1a7e258504a759466159609cb049987ccc3f660ef317dc9cca2a2333ec11d908bee45f5e0d0eaf0cd6864178e0da73804824f41cce710105198b75ab43308e3280c87edc3ede091306899e0641bde0bd32c0c87c54192a17af06e690ba4ced17819851996066469a0d6b05b588cb42f5d5019b4f490062c0330e332778500666dce53e93bf4828cc108a2dd6bbf4c383c17a6178504bb83734add20c950fe9830ccfed153e98bc2997a41da60c95051987f4c186679e906e699da2cbd356e916eb9e7a63f3e48690baf5a7a61ada08e3075e87ef4172e0df705b7820fc177e5ae93b74c28ccf5d156e986e6981a2cdd30dd113d782742f5d3599104af56ba63f7e0bd3049e8257c1b9a6ce92174c5cb4f9d3234d10dd87eb2d9d30adf341483634192a0ca114738a944ef22374b057283a1446360dd105088ab82fed308e33bb499da43f6e5068bbb4c238c135e5068b3b4c322411c60ca128b4831143e8a17e7053785dbc15de086f06f7824f41b1a2a511ba589b5c3f1e0e2f04c88bffc469a398b066d545a618020c8904718324c110e0a8704c382dac19d60deb058d835ec11d6097b074d827d4ffe20b41049087c241d62204116d0531a6132a0c27053b836bc123e0c9f040f85e7c90d3093d06c698dc2a0d33b4d0649581a6d0521fdd3bd4824f418fe710135045dea618020c8939548390412820ee10ff0820441a920b49072387d1c2f8e0a27045382e9c2f4e0c67049e8d414e202096705658272c1796362f049987ccc15661fb30779832cc7d820ec7043c82a645a020a03067d8ed84117172a986b68238c99521f1d044e87c4c11265990a654d4ca4132a0c27050b829dc1d5e0daf070f8247c113e099f0bc2824f46a0a179f05658272c179609330f9982acc3f660ef306598fb0486117329a21482742a6530c0106b6824f4e2026d4904b4823a419d217470fb3821dc18ee0e77067b82bdc17ee0c0f04878d414159609cb05e5824cc3e660ab30fd983bcc19665229052c821e47d820ab6a914c216c18b60a5b05b5833ac1dd608870b7d87c1c725e086ca214c9eec2f2229aeac14d352410d9682986008322411c67009236482334159a0ecd04e68329c112e08f7057b831bc143e091f061f828fc1a7e0b3f0624821b419f60afb05b587dac1ad6087b06fd8206c2f760b7b3ff882d041ada08d115288253c2ea2344b04ce87d543f6a17b50fbe83a428d930c01064490d241c8209410bf087f8410220c1106a48391c3e8e17c705138229c174e17a706338299cd1930d6d152883b1c5a0230ef1b70833ec15f60ceb05b587dac2ff608db0bdd821d43f6a0e5d04ce8280c2eea17dd11b750d26ca920c7706d79b5261cda4d49867d9d52616d60d6b11a65952618020d6d0471961242e3a1f1d044e83af43f7a087d063e82e5c1bee0b6f0f8f820fc177e2a510ba78b4046dfe0cfb057d82dac3ed608db043d839ec16f609f53ff882d042ea2236f045085dd2b093704904b4829dcb3217049b9c4826541cee0aaf060f85c7c153e0e9f0ff792e242e0a084505cf82f4c1b1a297aa5c4c3284765d7389a88498dc4db12758906078267cb3216d8985fb8227cb3217589b74485e14a31259910fb3833dc2eee768906c68243aa3130a17070f8207ced120d8d0bcf5ba2610ee0eaf2cc85da2618020d6d152890c24b3220ce9057483ba410820b1d055b88f34f00236e11f37833ac1a36171b051d8241c2e0e08e3043c93c241c060c9306619602412c60d09161b8368a9e130c89045c87ce43ea209a50ba4837c41d621f08a584c3224b7e27cf113a585d2286130c0106b68238c18aa0a55074e83874189e30ef3c0088d8419865790a484d2f44764273d0a884c35b411c6098306218390c18ae0cef049f836fc13be4a09063f82114d413) (ReplayFast.packedGroup 6 0x6370bfcac813c150d5f958400825b43ec61fff29f28294c19c6791504b4835a416d217690fb482d1c2ece0a77047b85bdc1bee090106008222419120ef51043832dc8e2a0b5704c28decc1cc209a9115e8ce3c40e633e30f8a8b004651e09c50662836dc110e0c8707438261c12ee09550fc483adc11320b6b0fb583bac1bd60bc93e8a82eec19b60d5b074d85d2412b2082d17ff87ce42ea2097505a083b043f694715ad8a9ec562f0a31ccad8ac5c14190a0e8506db83adc134a431591a69f45611c60d6b047582dac19d60b3b05438b0046a6979158400825b43ec61fff260a82654172a1f95073b8287c1a3e1f1f077a9799452f62df71e2d8252c2e0a0dd707298354c12660ccb048687fbc149a49a4a60ac7ffc882a0aa7074b91f92882b57e5340a960561dea7008b40ac200411120ef5374c91944d7ca1fd104188225cd0e23d7f31b855f961b4e0b9723f2c3bd4dd32465135f2cbee476426fc5360254f969bca0b9706fb87c7cdaca0ef528b253796cbca0ef5273297992cbcb080104b687d8ce1ca0a130435831ac1cd6096b049982ccc11660ab30495828ac3e9609f33472835a416d2176905a385d9c12020ded044483bd45f720e83054189954136a0a89162687ff4194228f6b472c3bd4a2ca0e82b872c35f41b8a6f652bb28225c11ee6d64b7b2c7ffc1d2e16f736b255d961002096d25b2835a42ed20ef5189652d961002088936b287f44106268713cb28359adacb0ef538048b5bc1d066e9919ad92b82f2cb0ef5380493994bcca716586a698dc2a2cb1f6306be8284c19422cdaaf32c20045f16096ca732c7d8c12963c7905a559996134a089937a25e996e012093d07335a99618020c8904d882ac45c516265af0c8359a84cb0ceb1feb5f19619f616fb05b5833ac1bf608870b838b25a88cb35051fc887ecab0cb0ab306598ec84ca317065856589d6c139560658435831ac14d60933059987ccc10161ff304e585e64173233252d1287c62974b17b915c85ce962ede26370bdc821e46b0a1f8eaed2c348416816da58f8b912929b4b0c8904438261c16d60deb067d83a6c667169a5877a97862934b0a27070b82abc2e3e0ef513a692e22bd4b0c01064487f84102217c705d38271c1dea33e507638249c10f22fff046d8336c16d61f6b067d8321c703d74a58b8d833ac683e0d16a252c7ffc119a172704538325c19ee0a6f060f8387c17be1fdf041f838fc127e5124ab92c322411c61fb93e7883a541c4a0a25064985d243ea22ebea192c2a54409e299eae92c5ee413525960a692c7c6c19360e9b05b5833ac1bd60d070bfd8261c798d7125847e85ed2a24b7a25041b829a4fc4b17b92f12c3bd4dc4b0d4d2f0c5389679f2762586b5827ac16d60deb15ab5e89617e24224ad12c200412da0a21048c85cd43f3a0a1ca112c5ee41dea0e61281282634171a7ef10faf828cc3f0a32b719c0920967fae7025867590fc2a04b47c50b9f828cc3f0a44c5042f5bf1615960bcb049982acc19667350a3e2c2f4c127a5fb0ade2c25b43ec67ac505f683af417ee176f044f830fc2eda0aed07718378c1cbe71c50bdf82614127a1f8d163f5c71614661f8522625871612561f2b049982acc1c660cf307398fb02ad8b62010ffc835c47f497ac584b687d8ccc8a0c0f05778267c1a7e0bbf0fb682b8c1abe6945043f828ccc28a44c584a69d512f18b099d04e19a682d18b09a5044c97d1419d60c9b19c0893dcde895f458bfd96d12de8b08e304ad82b6c3e760a8704ac9a3c41d295b458600835b43fd60c5b051d829641b821fe9057082674114627febaa2d396419d617fb0b838cadc670231ceb4a2c2f4c130a093d29c88aeeac28b17050fc282e1410fe082f05e9824f43f1a3c5eb322c20041112358532428359411ca0ee5187c9896471ae37a50435831ac14d6096b06e8824cc16661f33055983acc1ae60bb304e5827cc6a0a73d133c282a2411920a512bc2c5f04660d678584009bd6411117b85b7429b2142f3e0b8f337885cb41b9a17ad067d82bec13f60b6b0fb5837ac3e36179b072d8236c10f608870fc38366c2f760b87045d8ce04f9f16e858600835b49cb20ceb0ff58346c11f617fb0b839b214a90a0c55052a83954188242d9040f5b21618020b81042082b82a90b3f013e1c59216a4b24f05064a82c54e10a08790ba75c21610f20c4f055b8293cde0a094d3b2c5bc1696b20ccea782c322411c678393abc92d64199e1f3f06f787efcc5b2179f2e7c82634cde2172d06e68b684a2b217ad0675833ec15f609fb047583aec2ff60b6b0fb5837ac3e36179b072d8236c10f608870fc38366c2eb617bb05c3822ec670279f91a8291014d80a7af105c75b016b0822aef1db782744c80b246f06e8510162fca0a15042c83164ceb2093304359ffe492c20b8ebffcc300419127df907398f01415660a7d0f958376415060ec1054882bf41682174905a882ae2fbf308e304e88374413220a11055c837641c062fccbcfcc2b2c13960bcb049987ccc15661fb3049583bcc196609d106e88264414222daf05c79f3e42fca0a15042c8316415720dd9057e8b3daf9f37cf135f8573e6d0b21fdd1a8282b2c13960bcb049987ccc15661fb306b99c9041de60cb304e883744f5c2170504428b6bc145e0caf05c782264134a1fc50bf48296410b60c5b05b5833ac3e3608870f9d8c0e2eaf30c0105d1828cce2f20daf048f85e0418826b38b8bcc35b411c66479044e87ef4129a54d9342c8d414159609cb05e5824cc3e660ab30fd9835cce4820ef30659827441ba27ae10442828445b5e2ae0b23cc322411c657390ba287d1418ee1f8f06cc87e14129a57b905c69d6e4b4b237ff1f8055ee6d0b2350505658272c179609330f9982acc3f660ef30659827441ba22daf3cdc85c3aeb730b8d04379696469ee16fabcdcda1642efe3505071e830f42ffe0acb07658272c1b960bcb05ff824cc16661f33045982acc1bfe0d7305f99c9043fe60c0b0585832cc13fe7ae10442834641cb2380b0f7f83b3c1bd2))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4d4906365d9b6130a1f8d3bc8599b6b61a4b8d3d32922b4e15a1f29040a8245467020a69111c87c6c11360a9b074d82dac3ed60eeb06f582d6c19f60cdb061d8356c130e406d8400825b4127a49ad0740835a416d217690fb485d9c13ee1ff70480833b41bda0b5704c287e341cc23a5915b982264651e59ad04ac9ab645ffd59ad85ac9795464ed49ad84b687d8cad5a081d05f18215c3eda0ae3069b82614e61956ada3569c5341bad46adb556971443f1a0e36b556d0ab4131a1f8d10259c0d42fad42adb4568359c2fae3d8529ba8db2c3eae08990bf48328451ce7df8b456c26149b9948ad870794532e15b08013ea6924b41d0217670ffb824f4f65a0bf104c287e34135244d4bd96c2d5c839a234d06b0835ac11d6097705b5833ac13360b3b064d964b43f8a69cd074a83694d4c9592dafca87cdad25b17c10ff8524b612da1f63049e908b4103a0d8305c18215c3eda0eed05718278c8c5b794d0bd1826ac17563795049987ccc10c26018a116c25b4879a08ed04f69c5341bae0bef3c16826349349782d8fb19799412960d4b05a585d2c12660b330f99822cc15561fcb059585eac1d06494d05ac82df419c60e9312ed838341a9a56e8a1e6de73417e209850fc693736a8aa75cd8400822243fa208313b505e736c39a7ecd06b35a73619121fc53dc88ac1aa39b098d34d258736fd9a52cca0e6c2634b4317ecd86a68f41abd9b6c55057295944e6a26fc505a58f16c12661f33043582caca1a20e82a966ca94411ae17d7044c82694ee9a098d29ba9b1543eae0ca1057287f144dae28e73170959441d2a09911e2d82cec15fa0b6b376a5dd36191223cd1e1f833ec13f60b6b06f5822ec1d2a1fc504129e104437d7d4d84b685fb43fda093d2e28826343f1a5a19071b5e536131a1f8d34a6d78641a6d494dafca87c3ae29b1f8d16fb5453612ae0b9f0733821fc2f7e578d04688d614199e09a527c685cdcff1a0b8f22268bee419e60ef304f9824cc3e660ab304958272c12d63505157751136c81a332f056582f2c12660ab30fd9832cc764266e8bfc6c7f141d2a6f8dabf088d329f1b0bf104d496e32af1b1f290734829a42e6e5b8d87309ae36f58a0b7ea5c6c2f4c1aca08e507728279412ae0b9f0733821fc2f7e0e0f1bd28c3e414d61f330b998272c6a0a448d19c0839a414d21f1b044d8326c4662173705b587dac19d638d71d9098344c4b20dd10baf82e3417d60abb047585fec1322098d05089ee12891b38d71d90983447ea2099106e885d7c131a089904d2891bc7cde0b8f055c87f141c060e9511c38e2b2b61b3f8f067585bec8619730d95dd826ac79927b70a186c393482b17d0db9e892f4451616d0d8fff8b9441dea490906a78297c3f0a6f75057299034151e1fb92006824541a2a0be50fe282f3c150a1f05051b82cbc1132234d06b585dac11d66e0105b587dac19d60b09059d830ec150e3a8b0582590368ca23b21360282b2c139609330f9987ecc1de62faea006d4bd4efe97ff5864d87cec150e739936005dfd63ffe0ca13cfa833ac11d617fb0b8388d347e020a37342c82e34110a0a8504c68237c165e0bcf06e18328c559d79f58fff8326c3eb60adb0f9d82a1c659e0e9539cc828dcd0b20b8d044282a14131a08df059782f3cec4a08990bf49ffe2a5eb1fff0bd2826943f4a0b2f044287c14146e0bcf0bf48238c469a0d6106b5823acd4ca0b6b067582f6c150e25bf06495bdd63ffe5d7504c691dd41cc27374a3bac7ffcc5c228e7170397494e6eb0b4d051b54dd68ca23b2135f29f5444dad5d758fff9a6d4182a0d15064a82a54659e0887064382a1c1d0e098705b587dac19d60eeb06f58266c16b60cdb04758356c1d367db504d483984f76a7c75054782564b0823a9ebe3ac200411120b5933da824ac1a560b2b0f95824cc16661f330559833cc136617730739827441ba26785054482324af0a76d0b3dac2a0c15fa73b4bddac300419121f510ba8998d2e76b0c0136da82ae419223136bedac7ffc469a0a36b6dac30041d060a83053e82bf41bb20ab906e097692d36b5ab50f9482054122a0ca10fff9dad4146e6eb5b9cc8ad34193576b5847187ffcc66a08df2d1a8ff5ab56b0c89047187ffc10f2673505f285e943f4a5b35046f984d47fae0a370675826a41cc20c9b0f9d82a1c2f0e17492f1a8324c125a0a8f06619b01418a60a7d383259cd63ffe4335046f96cd63ffe633513f3828dae66b0b6b06f58979ac66b0b8d163550cd63ffe6135051b826a41cc23fd7067587cec188e0e953d1a82314151e49993ecc83792c26b334d271288d32fc6b0cdb055c578d6191208e3074a85e943f4a5834b31ac2d04ffaa1748bd1ade0d461055a35867582a1c2f0e0c473c1a8324c145a0cc314a38314c151e0a7d2fac550d6f06a64358649828b4528d783585919bf52b06b17490649838b4528d703586e685cb4afa96035aa2a8f71c40957fd5871685ec477756fd584d69fd629fab1703312c5df56197a0deeabeac7eb4152a17aca3eac2614e7a97bd5a5ea9cb52b7ab0dcd0baa87ed297ab08952b6a5cf563ffe099505138385c1cee09af050f8347c3e3e0e9f34ea829a41bae1f8d2e2a5a7561dea5c550fc6826341bae5ed50bc292e22bdab1f1524d25bb5611b60ab8a76ac85cc65ed76d5857a8cfdaadab58153d6a821e474b17ad5aa2a8200412da09693c2a5cb5694aa0bf104d493354148e08e7070b9515299ab5c552c0a9515412d244d58400825b43ec60d6905b485da43ed209010676837b46f660c15068a87c5458020ef50730888e4190e0a8719c78adcc4cd230df1d2c87dac19d60933061d8276c576e086b05bc939541b6e089920aa8338c64ee0b592fca505563ec60a132f2acd2746b3a3ca8a72ac7d8cd6c20e832d2a8284c595228ccad2ac7d8c19c62072a52ad095412d21747073b9515284ab5815362a971561dea297ab62add15411ce5454ba2ad9154a8ab0ef53bc8591561002096d3c2ac35a416d217690fb4829dc12027b1505ab501561c9a) (ReplayFast.packedGroup 6 0x44c50fcf5c08e159609cb05e5824cc3e660ab3075987ecc1ae60ef3065992e941ba23f6513d799e1297871fff045f82afc154e0e970bdc83bd414be58c3076983054659e6d0d054387f746a0a0ceb05658272c179608eb049987ccc15660ca111a683acc3f660d730779832cc146e4ba517dc91d0c1ba20b8d13d78237cc9860b2f04428fd94cf0964c3844c93bf419463702ac61c7ffcc6860ceb047585fec7e020ca111a6828dc1352474304c682e34628e08dea3a1c7ffcd8067f03054282cbc179e09a5277e58d0e3ffe0c9b05cd8256c15b61f3b054385e1c188e5483046282f94a30676430730826a4fe066c03059782a14179e1fc533325d90e3ffe0a370444832243ec61fff065088d34f2060d6b0fee838f4187a350505b582b2c1d9609cb05e58216c12660b330f9982acc3f66092b051583bcc14d60cb317dc8c3e4ca3209d106e8826444f5e0a8f0fe28289461064c0105e785d2414a60a5905e48284c3ffa089916208320c165e3a81046483a4c3e0a48d0a8c1c7ffc131a7683051b88d341ad6733504f55da0e3ffe0e6104d482e3411be52831a829b434c4b27482a941c7ffc159609330fd992e941ba227af3a41de8d4151d548386448238c3ffe0e9504d287e942f4a0b2f064985d24125a4f02bf81c398413520885360153c0e3ffe0ca12481828dc469a0d6b04f582dac1bd60d070ffd8fc04b20669030b8483724142279031a8282b2c778e09cabc81d8344da19590384c69a40e19861762a481c30043ffe09a904429b00c131a0b8d046f8330c528e7fd53b128314c12b20a8f05a0829f4b082625906908388419060afd045c5b00ee5c2724115629b432a8070a85111b5900e12da0e8f06c782872b0071fff04b487d1c11ce1fb7053b823dc2dee0df704078383c14661f8524fe59ff6191208e304928214c6aed6bfd860083a544aee0b3b0f9d82dac19d60d6b076d820ec9dfa097906e08f7fc586d79fd8fa69b804469969fdbaa48341a93fb44c504bb5c7f63e9a5e18a8feda314113209a5127b8fc0455f26f44a77ec2264be8976fd8400825b43ffe0ba305e9824f4f77a096906b482da42ed21f6905a387d1c2ece08e70bdb87edc14ee1f77047b85bdc13ee0df70ffb8203c12020ced06f6929f43e520815048a85c54112a0a6919c0888e416ae1f1b044d8326c15360e9b0bdc83bd41cc209850fc682dac3ed60ceb0775837ac671e3a59194782d6c19f60cdb061d8276c1ab60987186f8aedc12660b792036821ac9caa0db6a53edf1f416ae09850fc685ee4f7a97c7d85f885ee41dea41cd3d8a85c1416ca0c850742836dc1d6e407d3d9683054c0fb1fd3218a501f611120c79043c87cdc196e312d06be8821c7d9a2654bddec25b43ec61fff36d2972f413060d8305c182f8c3fc61fa706338215c14ae0c0f04cf834fc3eda0eed05718278c157e4ebd069b829a42f720ef5231653af6130a1f8d17648aeec13560bab0fd5824cc3e660ab30719831cc11e60ef52e92572f612da1f630fff92cf4182609a705d38365c2f2e0bf7044f830fc1b7e176d057683b8c1bc608bf3d9e838dc130a1f8d0bdc8b1faf67b0a690bdc83bd4fa994b3d864487ffceaba5d5d31ae998f4ea7a09493f2e8265aea7b513d0f9385ee41dea33e52d6e85e14131a0d8d2d1e544f63ffe7e5d055385ee41dea33e52d6e85e141b1a7c3cb31ec7ffc146e0c373f2e568f6f87a7e5d065382bdc123e094f043c990f2f87b1fff075387bdc163e0d4f043c980f2c87b0c89047185e14c07a7e5d053483334159a7ce8b01ec32243ffe0cbf075f825bc2fbe0d4f052f8237cdd6a234d06b585dac11d60b6b0fb5833ac13361f9b07038211c193661dd05479c774dde217490bd2836b43ee22294b8eec345417ca7edcb0eedba645f72444cbf6ec3224144a30830ba482eb4dfaa0aa30fb887d447f755add8fff9857415ca0c8537ae83a9c132e1ef7058f828dc165e0d4f044c8269410f20ca1386e98b8451ce57d0b86ec3284469a26d70bb5826443ed67e34b7aec322411c67e5d066682b34194e0a97057b8247c186e0d4d26a495f52c6bb1fff06379f9741cdd5d5d8fff8225cfcba0e96baaec2fc4130a1f8d0bdc83bd413520e613d328b81c691647c4b0aec3bd4f4ca7790bf2edc174152a1715044a829a4128e0d67059b8351c1dae09370bab82d9c17ae09d719c085ee41dea1f1b0beb82dac19f6585d3bc882634c069585d87428a32c9ada0cd6b82ed3e743f8e0817063b836bc1dde7e2504eb53e762f72771d04a38359c166e0d47076b824dc2eae0b6705eb9d674131a0ef506508a39cc5c25eccbaced8dc440960ef5172885f5c11ae2173140f837345b3e172d06758f4fc3f5a08790bfd8c3bc7cde7801057d827ec3ed60deb06cd85d6c170e08bb364e82b94693e2fb8b64ec30041ada640d0fab90274ae4a0c35041a82d04133a0c91046a87df46e9d409d8bf28285419420c59042c9ffe2ee3b0c0106449e474883a17d10518838c4148e1fe70fcb8395c1a9a551d06c685c5c2e5a17851ddc554761a2e54550b82897faf23b0c0106448390412820ee10bf087f8410220c11072385f1c2f4e0a67077a83534d43a5455064297a92d43b0d8d05938249c1b9a3d3f34645087617a27c1d84718306c14360b6b07758221c3df64100a20ed63b4b02a701d050b83abcdfd9701db00e821dcbc49601db7f687d9c172e51cd38b25bfb618020d6d2af68215418aa0e55064f9c5942fde098d140f931a419d6172d06e685dec11f60c8d068482032abdb0ef53d76826346b0a5e190600835b41a0608e9067485fdc123a0b1d06bb82adc2f0a281f043c833ac426d7aedb8b2835b411c61fbd2bf28263c552a35852a2a87ee415ca0c8507428ab8414220ca1147383742b1db0d6d047183274153a0c4307218219c18ae0cef077a835342f0a2821046782d7c469a0d6b0bb582dac3ed60cfb061d8a6fc115e0c8521cc887fa9adb0c890471999b4199a0acd0f938225c11ee0a1f061f834fc3e7e093d3b36830dc14d2)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17372b2983bd49f19630b8fff90c2eb4a609bebe85c25b43ec678d305d19582c103a0c1d05f187e9c10ae760b38855242ee5320d6ab885c24d41dea7e0b3b69834dafc170bf12f05c26a4dc170e612b299ae32ec17375f06af5582eb006620b04ca839dc155e171f0bdc9594c1dea4b88b105c5ee4f815420b85fb9a0caf8170c0106b69c74ccbe60855062a829541d3a0c27050b8227c1a3a0ef52b298d6142fde0c4f27908f9bc787e2d9f1877833ac19f60afb06508241c2e0e0b6b0fb58396c110e17bb342990e4c111e095922a99d14acbe70c0106b696ccc11d20ce9057483ba42e8e1f6705fb82e041082091d058e93c8419d61feb070d8346c3fb60a3b065d85dec11f617073ad982fc4bb6608e339809b2143fba637105c685ddcc1667c1d3939925ccd4a60c9307368330c19f60afb36f882dac3ed60ca30f8d85e6c11b6093b06dd821ec140e0b87068185cb4d2e609033e39931cc12a2421d047a8d4fc3e1a1728b4b9c98fcaf65497384718384c3e5a6db30591829b412c60cfb057d8370c16d61f6b0f8d85d6c1c760c072239835dae4e7088726d282dac2f9a370abe39c32242e920c651fc3531ce15aa0db51b4385c341ae94473864483734bf660ef10ba482a342e220df518678f3fc5d215fb38432825441d2a248b210e55ece15aa08e33c00924041aa20be50fd29087419260cc3181b87be4c4a55db3865e9cc02db67172305d282412eb6717572b2983bd46b0a0ab706bb8b67c787e3e6f0650833ec15f6730105b587dac3fba088706cd82e1ca96608b739598274c13ca4452b959d594cc81a2fb9067983bcc13e609330f9982accaee154b3b4598258cadd25ff105fa92c22d16708e307318a62cade20c92b059c3224167608bb135682dac1bd61f1b04fd839b414da17cd16fd56cce126a0ef53b6994ccae66749d30bcc54cce194225372c919d4cc134e7009223289182ea67096d0fb19594ceba60d3d061e838f4fba665d32419826f41b7a0bbd06cb8337cc2c6683330e2884941aca0ee53920824cc1c660cf30bf98242c67723f251f60824e418e639850b8c87ccc2e6217710bb98841ad0674b5305a7520ce100208892b298d414159609cb05e5824cc3e660ab306b983bcc19664bd30fe8820c4ba454bd3ab298a5c4a80644c524a08373afba75653071b8359c4b0a6922bae9d8dc4a24665d3ab2982e34162e09a92de282dfa93a770f130325c74e1b8e0be7043b83abc1ade0ef5326995b4ceda70bf1371255b4e1dae09a9256994b4c171a59230fd752b4e150a4941056754b4ec6e23505056582f2c12660ab30fd9835cc19665960b269c398489a76e25076b5e34e19425e53286982abcb4a609eea869d4d4c173e0e0f07338255c2f3e17bf043f85ee4aca62af7077a8d614199e4b53ab2983664d325535384b69f54c103a5a52bea9c25b49aa617ed2d295354e9ca65a530bdc83bd482a54553864482264134a2fff3cc087d4481815153840082a04b4a54153ab298ecbafca7235f04845794e1cee6e53ad298243a9ca709952d2985e7aaca71f170fbb912928ca75a532c015e94ea5265a53849a9dbf2d4a708e305e685f349b4a0c92b129c322415920870be29c5ee4921235052c3282f2ae8a7679332068274c88a730f91c6b8b5bcc809685384719014c1c060c930fe69c49280a70c890bba835d43ea224070ba482a443f6967938fee8d41416c60acb049987ecc13a209911d9f9e302872709e517dc833cc1de609330f99824ac13963505054191f441d0569938fff94a4c2e2a1f150bc287e14e20209570733821fc2f7e09bf394985ee41dea0e6104d49991416fd72939cdf85d7aa5271fff2b898255c1cce17bf04df823442f720ef527c69e24a8927692d05285e24e2e6e589385349b892d1270cf30779827cc12661f3305598252c1256173304e5825ac4e2957138fff95d8c3e520a95040a82454556e08bf055f82a9c1d2e7c010bdc83bd414be4513051b8ad34ffe94513847187ffc17e20e613d7182634171a08df1feb833ac150e178706239f78ce4260b2f38118d414da1a62592a1a82a3ae42708e30fff8226419465413368698964151e6fd5321a5504e3ffe1fdd1a8282d8c159609cb05e58341c3e0e09330f9982acc16d60eeb0fd983bcc19660edb041d8296c974a0dd116d78c6fc14b20a8f0bf4825e2fbc708e30fff83b94110a6d0d05978d41419460acb04e582f2cdfaa09330f9982acc19261fb30779832cc145a294725d2837445b5e0a8ebd71c7ffcd80679033f8182a143fba3505059782f3c8e860acb04e582f2c11320ceb049987ccc15661f5b056d82a1c3f660ef3065992e941ba22daf054785fa4fbf1576384008222411a24bc305199e58c1bc209a70fd385ee41dea70091a8282b2c12661fb325d28251c76fe5e18bcb1da98c2f720ef52b31971443fba5e62b0b1c27945f7239f910925798e129a35c7072f5398e19be7c6513af5598e131a5a6305c69648c19bd5a63af0c838dad4c7096d0fb19128c170617830fc18215c1dda17b9077a9618c131a694d05c69648c1dbd5863b25182fc41cc209a9365182534e4826371049987f7419e617f304458332ccb461f2f2b6285c947d021f4936d183b7cf8ca4d2526d28ed7adb47177105868c0ec17aa0b18b2d1c238c113209a535fe91a8c2e4608a3195b8f4bc2ec60d070b8382dac19d608870b7d99ff4192546a385b18341c3e0e0b6b077583b6c10760a5b18df8296415f20978b651c2214150a1f2f28fe820bac94771fd069b5128e100208893c9187f4410620c310b8085ee41dea75232e918359c66fe63710fee8d414d3fa79fd076582d8c13ce0b330be187fcc19163fa5181d5748e17e23fdb1d629d732ea47098d313282e34b2460b16bc91c5ee4d2455923a13293c82d2470ef530919c7f4a24744c50beb5848e17e20e6104d49088cac46490930689a162ac473505056582f2c12660ab33920832cc1dca6519278282dfa8447098d05c692e642ff63f010bfd85c1c5e8e088705b5833ec4ebe) (ReplayFast.packedGroup 6 0x23310b9a828cc12960d4b05a58f16c12660b330f9982c0c17fa0db30485821ac13660c730bc593994974a0dd11b4082c445b1e170504a69016af2775653074f8b942d277463b389d524ee3e3e2e50b89dc200412da56533b1d83654172a0ef5130a85cd2ec7756531728558ee16be1f85302c518ee10027a3b87409194ab477565305e991f5294770a690fa6897faa4771fff3c75950ec197e0ebf04b782c7c2fbe7b0aaa1dc35b411c67ddb04218310c16261713063f82d7c3f0a094d302c5ff6e2e9a785aafedcb0dc10760c3b05b587dac1a0e0bfb06439c802b7b70c01064482904169217a7352d58f6e126a7ddaa1edd3d6cc6e17ddbad29823442f720ef538049e3acc3b60daf048f8327c9eb67f5b31b8829a417ad61db847196b6c3e2608930fdf8257c14667f5b049b829a43e9a5990ad6dc322411c678db226d83334159a09cd062f87cfc14661f85329c9fd6c3e9a0c36a26dd3d6cbeb578db86f7828cc3f0a7f5b04eb829a4c1b7565337c69ce92feb70bf12d2d57d6ec6e2171532cd53d6e131a475b2d298253413dd475b8bdc98d6af6b70c01047585fec16823f01074c96d12c6b756532d299356c134e0ef52e285356e1002088904689a56cfcb60de122558edfad2b7080104449594c3fa208312e918cdfafcb778eb3b2d825341bde5e9abb2dd394c3e9a5a5b05eb5196e11ae087929495696e1352542ab52dc300419121fff0720825041a920ea706338299ca8b6745bad2988ffaa8b717b92d299a16c12cd785b997b90c946971685b8fc297e6a90b7505b0fc2995aaa0b7096704ab9866a80b70e1732b582e7abf370ba322cd5be6eaca60d65047283b9461f237a50435831ac14d6096b049982ccc3e660ab30759835cc1766173304f99706aab370ba331a55966ec336459b8519995aaf337087905a75666e191208e3066682b34afa9519b85198ebfac3370c7f0bcf87efcf1355e9bab2992a6c61f20a6b0f9985ccc13963505077a8ec84c1a14a9bab29823441dea358506679ac2c149a0ddf34498bee4889a0b8f0fdc92d4af13756532f8d8ce04193617b90675823ac65ee0ef52bc657c6ed636571b1d7398d44d615571bab29826e41b720bb934c98333ad63734cf197b52c6eaca60ed306b2823941dca09e5187c8de9410d60c6b0535825ac12660b330f9982acc1d660d7304058252c1766173304e5827ccd8361fbf063f83bd4aca65c1b0b9b829a4e20278d3043c831e4199e301f05c75706ec5d6481ab60dc35b4bfd61f1d320d5506e6dca7370b20dc3bd46a0a481b049b829a4e035481b945898faae0373b2104af98fac6dfe234d049b57fae1ada4beb064e9efac166e084534fe89bfaf7d728b1077a98bacc7d54beb9a829a7ac17e259eab1f5c2004111256533e86989641ba209d133c296d2c8bd70a8904649124ab3d708d12a155a7ae126a56eb38809582cc3d75653077a8ec845ca238d706e8891bcb89556ebab2985c54112a0a6905eb83bd45ca24f6b3d298235ac5d7080104449594c9faa28b106e882744cf0a08c91d408d53af1d71fff04638339c18ee0af70f7b85fdc141e6e530fc2825348ed54f6bab298ef9417326101399951daeb6d60a33372956daedca60ba30bdc9594c11a20ef51ac282adc10f27c0b0f94829a4a8561756b2b5c30041912565304689a6ac1dc217e10ff08204418220e470fa385f1c144e0ba706c087e041492506b05348351c1dea0b7f31a59b72c6b0a0ec7049382b8411c60beb0bf582dac3ed6087b044385eec4e16504b0649541ae1ada5653049a83bd46b0a0b7f07638249c8856087918778d07cff16270b06758321c2ff609070b8387dac7e020cdb069d82d8c7d8e690106d19ae2c13ba35bab4d5d48acac1642ab345582f9c2f6e0aaf06b7821e418f2178f058783bd4c9a644d304d48a4146a0a637105c6920943f5d42ab84008222411020c8106f08269c8b2209472255c3bd4974a446538045a2aeb0067b2b2395825b41dea5f2b0bf6900aabe57565325c49594c6b0a087922c88235a8e57459106b35ecae100208892b2982fc413520935077a839848a560a810fe8820c41b2e5d2324129974a8a57096d0fb19594c8c5617ed04de82ef42eda0aed043c831e4169e0e8f27318cd941cca764aa315c200412da542b06ca82e54751e0beea915cce04533e0e9b0675837ac2ff6170704c38a79aa8570935077a9b82a885708d136e59c404805657cb07238359c14d24590a015d594c174e0e3705349f42c10f24898abe5d594c6b0a2d8130a0833ac2df60a873ee58351c124e0a6914e65f72e9cb257813e255b72e17e20e6104d487e14899608952a659272c174e64caa4e5c3004191208e32b298d614f58a081106088249c1d8e6141067582b6c3f760a7b05439a4044e1609c706498221453fe702306638d414c4b2640caa65c391cc9972d813e255132e100208892b299bd2c3fa2083107238365cba46614138129974ade9756532ba582e9cb789574bab299eb14124e2c1f30a056d2e100208892b298da0417222aaeb1a5c7e14d895434b9a8287e145b020acb05e59f12c12660ab3063c821e43f660cb30587893942f1d514b876b9852e14d276d2a0a5c300419120a3107188d7fc16cd764bab29826a41cc20b8d13329c90418e609330f99838cc19e617733f295f12e6702560aae25c31e49f216c4b8600832243ffe668b0bf087f8418220d490753828cc197a638aa825c238c2f260b93043a5fe2e11c630ef14e689c2c15f60c930fb585e4c172617bb043a5ae2e1ada270b0b9c82f741b45638b84719062c1bf60bfb0bfd82dac3ed60ceb0683831ec150e0b630bb18e4bc19860c930ba987dd283175e8b2dea8249abd170bbb0fdd82dac19d608872f8559a2e11c61fff3145828cc106617d304b79fe541925628bbb8593c2cefaa32f706b5827ac56760b6b06f5826ec1a0e1ffb0bb1835b41d86099d06ee885bc2eaa17aeaf85ca4ec468e4a60a785cadbca581770b8fff825bc197a490b197b5ec2eaca66d0d31855ac2eb4a6))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x60578fff9b65c117e0abf075f83a9c12de0d1f058f91e5e2f724987069e92e5ad72f0bf1314b52e5eaca609352d2983bd44b0a6499043c9a64adb2f61972acb9d65e1d3e5296aacbc35b411c6529704218310c2e260dbf2d29958eca0b56197860082504144e0c67053385ee4b4a64c6704b359a5e3ffe0ee1052385d1c154e0da7043394a5e2f7254a6b14bd225cf7ce4c970fc29694c1aad4c978fc29925cb4a61f3eb24bd8c2cb12e5a5306f75625eb4a617bf282d5225e2f72096d0fb187ffcf7ce5b17238b83af4137a0bbd05d385e5cd7cd4717a4c387f74d62d5b17851f9639ad62f0c01064487ffcaa2e0d410718824c41c9209970fcb8395cd34d55178fff9245c197e69172d2987efad22f0a3323f35245e11c61fff2b2993f9c8fce0c15068a83254146608330be983afc1d4e096f058f8324c110e0a8705b5833ac17b617fb049a8d41413960bcb0f9982acc1de60cb314b88cec4a02e0ef52fd35405e3ffe0a8504428aa0c179e5f87059753f9e3ffe430b2d298259ce6f547e785d196f9af7cf0bf73c7556f9e1dea53e6b5f3c5dbc113e0dbf303354f9e1ada1fff32f385c741d7a17a70fcb832fc11a25a5ab2f3d639cfdce0dbf24c39839caca62971077987ccc13963504bf73c300419121fff3973835041c62093107248265c2f2e49870fee9a69ae5cf1fff2b299939c117e49871a828272c3e660ef314b89839ac9cf0c012a538250498cd58e78fff8329c152e17df059f9529ac1cf1fff3bb38389c122e0b1f06cf9b89aeecf08e30fff90d9c2e260a67072b83afc4dfe170706759456416bd43678600832243ffe5653049a83984c8ce49871a828d6143fba0d3d05658272c179609330f9982acc3f660ef30659827441ba22daf2e259499c1c62093107249a69c132d52678fff9594c98ce0ea704b795c4cc9314c6786449b89c1a92685ab233c25b43ec61fff04de82ef4174e17970bb79819e2eda0aed27e3822fabf4f080104449594c930e35053e298d61415960ecb04e582f2c12660b330f9982acc1d661fb306b982ecc1de60cb304e8837445b5e45eb33c25a69eaca65a531a828355c13960bcb051987e143e660ab30779832ccb94e33b114b8825341dea5653100283b9cbfb60de704429c08ab94f0b67053487d34e94a414aaa53c322411c65327066682b343e4e0897047b8287c123e0c3f2d2987cfc14664727061b829a43e9a5828a393c2534b3360cfb05b5835ac71067f5aa993c2004f476096d0fb19b89c103a0be30fd38215c15de099f049a9694c10fe51272513834daa24f0bf13f1383bd4bc157e27873482534ec156e27840082224e44e0c8106f08309c134e44ab04a39289e1dea614ab913c25b43ec645c70bf6826f4177a0d970bb78227c2eda0aed27e3838dc14d25a530bdf828cc3e9a08453e0583bd4aca60879204c53f1e126a5a530bdf828ccaca60ef504d4839843f0a65c7100298714424a0d6519b29900c18f22ab704a69f02acb8f799b21055171e191208e3356383514168a17e704d7836bc9d8e5a5306f7985ecfeb54ec784eb829a4b4a60def3880828cc1dea60dab563d594c126a604728a39d51c930e5a531a82834f4159609cb05e59c40412661f33055987ecc1de60a6b06598c3e4f68e179f05eb828cc3e9a0a69310583bd46b0a7780bda3d211c14660ef52b299b51c14d21f4d3e85821e418f25118b6a3d594c6b0a465abaa3d594c132a0dd72bc3829a4127a0b9f388087d34934951478400825b417e2504704ca83654172a5787049e82e7c14661f85252383984e48d4a4784c69016ae48f0ef504d482cd416961f33063983744c88e342506269016ac88f0d110f8782534656e0c793e255211ea0b6098d254d5411e11a27f5ab023c285ca2a6698704ab57e1e1ada5f453dad82664f1895787b4c382e7c17a6717b28bd832141d0a170507328375c125e09cf05349561c182a0c95303e5561eaca60ef52116821e4a0f6084eb4c3c2534d0b549878600832243ffe56532ded82344a60e0d410be8828c41c620d31072482524148e08e704cb87e5c1cae763b2d2983bd4f8a60ee706ab8345c1466730705b3826a41cc26f9b342c82634171a171706e685cb4afaa0cfb057d82dac3ed61f7b0fc382dec6aa248f11e9783032e60f0845251d54c1e8ca60d6d047187ffc9c0e171d0f8e87c4c11260da705cb832fc126a7ddb04c69694ca0b6095f3fad828cca2b22b4d049b5381e3ffe4bfb075f82a9c1d2e096f058f85f7cfcf60bd937fd9f01cab36630abe03d594cf6165a53077a8359411ca0ee504f28c3e46f4a086b0535824cc3e66080b0b999506cc3d66992b7fdd594c131a630b3d8583bd461f2790305358dc8476414bfb86448238cc3f60ccd0566827343e4e0897048f82cfc8bf6098d31ed517eeb4a61f3f062f828ccfeb60c370422994e2c3f70889357d83a242fce0a17062b99beca2a60956b37dc2e8c1466485b04c69a56ad5f70d6d047194decb02a5a5339bd828cca9f60843062185c4cac7554fbac7d92c6c1b5e0ef53c6d563eec1f60daf077a9fd6cb12609d6b07dd594c1dea3585395995decfeb671012fcd55dee111e0c4f0fdc9fd6c17ae084505349582ae6f70def30cd54dee131a4d7b04339f76c2e9a5a530733535ee126a5a53291d9f76c13ca0c7f077a87d34df360b36b8bdc2f4c82f5517b84c2905eac2f70e6928cd505ee88f65a52bf3dc7ffc1a9e787b231d8200412da763b06ca82e541dea0ca12b2985cd412960b4b1e2d824cc3e6608390bec828e412160c731440511eeaca673d4bc3dd3aec90f6080f3c9d521eeaca67abb283dc2004f476080104b687d8c3ffe56533b1d826541b2a0b95073b826bc143e0d1f06eb83bd414d20ca10b9a8252c16963c5b049987ccc17fa0cf3043585e2c16560a1317dc8c3e440c20d9306f285c141a9a49a4a75dc26a419425653349d96aecf5770df7249d56aee10027a3b0400825b43ffe56533c9d9d8ec132a0d9505ca85e541cee09af050f8347c1a021f012d1d83bd4edaa) (ReplayFast.packedGroup 3 0x6957376b839dc3dee5a5319ff5bb5e3ffe66d705139d16c1d4d66d78fff9cb5c1c2e09972d29825341aad72d78fff9b35c143e17df2d29825343e7d6cd78fff9935c163e094d27295935e12da1fff2aab93d5c103a0983057782afca94e09b906dc82ee496ae1f4ea7abc7ffcd6ae08bf075f82a9c12de0d1f23cb5ad5eeb2e6356a5abd594c126a5a5334c958d5efaae0eef294b5f55e126a094d2d29831fcae3654a6aaabc7ffc3e3e0cbf2d29825343f7d695786b68238c3ffe6697292b87c74113a1f13044985e9c3f2e1f1f05df832fcd72e093705349694cedd21fbea92bdf15c15ee17b92c735f15e98ae0e7706079ef9a98af0c890fff9815c1c920e1704cb8295c1cae6b972d299729c1aad)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xcef3deb9694c13de0a330bdc9df5c6a0a1f85056582f2c12660ab30fd9835cc19660ef51d9091f5ca29609a92e9282a14159e094d06e190d2aefaf1f85155b90f6c8faf098d32b55ef5e19c20ed715b794f5cffb609eea9ebc2e8cfbae228b32eb5f75e1596093306c5826142f7209a916f25975e80aa098d067083b5c2f1a4ed50fd75c75e3ffe) (ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xe470fb385f9c142e0897074b82e5c18ae54a704dc836e417724b570573564de11121f630fff9c75c188a0e4506e385f1c3fce0877055783abc18de0e6f06b782dbc11de) (ReplayFast.packedGroup 0 0x10027a3b0400822243ffe5937054085f441312))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 8 ||| neg 32 ||| neg 36 ||| pos 38 ||| pos 42 ||| neg 56 ||| neg 68 ||| neg 84 ||| neg 96 ||| neg 103 ||| pos 104 ||| neg 106 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| neg 32 ||| neg 36 ||| pos 38 ||| pos 42 ||| neg 56 ||| neg 68 ||| neg 84 ||| neg 96 ||| neg 103 ||| pos 104 ||| neg 106) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed33Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| neg 32 ||| neg 36 ||| pos 38 ||| pos 42 ||| neg 56 ||| neg 68 ||| neg 84 ||| neg 96 ||| neg 103 ||| pos 104 ||| neg 106)) (b8 : f 8 = true) (b32 : f 32 = true) (b36 : f 36 = true) (b38 : f 38 = false) (b42 : f 42 = false) (b56 : f 56 = true) (b68 : f 68 = true) (b84 : f 84 = true) (b96 : f 96 = true) (b103 : f 103 = true) (b104 : f 104 = false) (b106 : f 106 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 65, 73, 76, 84, 113, 137, 169, 193, 207, 208, 213] := by
    by_contra hno
    have : (neg 8 ||| neg 32 ||| neg 36 ||| pos 38 ||| pos 42 ||| neg 56 ||| neg 68 ||| neg 84 ||| neg 96 ||| neg 103 ||| pos 104 ||| neg 106).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 17 : Nat) ||| 2 ^ 65 ||| 2 ^ 73 ||| 2 ^ 76 ||| 2 ^ 84 ||| 2 ^ 113 ||| 2 ^ 137 ||| 2 ^ 169 ||| 2 ^ 193 ||| 2 ^ 207 ||| 2 ^ 208 ||| 2 ^ 213).testBit k = false
      have h17 : (2 ^ 17 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h73 : (2 ^ 73 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h76 : (2 ^ 76 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h84 : (2 ^ 84 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h137 : (2 ^ 137 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h169 : (2 ^ 169 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h207 : (2 ^ 207 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h208 : (2 ^ 208 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h213 : (2 ^ 213 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h17, h65, h73, h76, h84, h113, h137, h169, h193, h207, h208, h213]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 73/2=36 by decide, show 73%2=1 by decide] at ek; simp [b36] at ek
  · rw [show 76/2=38 by decide, show 76%2=0 by decide] at ek; simp [b38] at ek
  · rw [show 84/2=42 by decide, show 84%2=0 by decide] at ek; simp [b42] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 137/2=68 by decide, show 137%2=1 by decide] at ek; simp [b68] at ek
  · rw [show 169/2=84 by decide, show 169%2=1 by decide] at ek; simp [b84] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 207/2=103 by decide, show 207%2=1 by decide] at ek; simp [b103] at ek
  · rw [show 208/2=104 by decide, show 208%2=0 by decide] at ek; simp [b104] at ek
  · rw [show 213/2=106 by decide, show 213%2=1 by decide] at ek; simp [b106] at ek

end Packed33Bank.L0Data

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
theorem Packed33Bank.L0Proof : Packed33Bank.R2.H1 := by
  intro s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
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
  have sz : CertH5.Sinz.SinzModel p w := ⟨ph, CertH5.Sinz.badCols_bound sh5 (by simp [CertH5.ports])⟩
  have extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56) := by
    apply CertH5.posOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u0.mpr trivial
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48) := by
    apply CertH5.negOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u1.mp ⟨i, (coord (q i) 47 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have result := Packed33Bank.L0Data.last (CertH5.Sinz.extAssign p w) (Packed33Bank.L0Data.link m sz extraU0 extraU1)
  have b8 : CertH5.Sinz.extAssign p w 8 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b36 : CertH5.Sinz.extAssign p w 36 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (36 : Nat) = CertH5.slot 35 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (35, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 35 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b38 : CertH5.Sinz.extAssign p w 38 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (37, true, false) (by decide)).mp ⟨i, (coord (q i) 37 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b42 : CertH5.Sinz.extAssign p w 42 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (41, true, false) (by decide)).mp ⟨i, (coord (q i) 41 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b68 : CertH5.Sinz.extAssign p w 68 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (68 : Nat) = CertH5.slot 3 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (3, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 3 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b84 : CertH5.Sinz.extAssign p w 84 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b104 : CertH5.Sinz.extAssign p w 104 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (104 : Nat) = CertH5.slot 39 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (39, false, false) (by decide)).mp ⟨i, (coord (q i) 39 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b106 : CertH5.Sinz.extAssign p w 106 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact Packed33Bank.L0Data.block (CertH5.Sinz.extAssign p w) result b8 b32 b36 b38 b42 b56 b68 b84 b96 b103 b104 b106


namespace Packed33Bank.L1Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed33Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x194c1b8d05c680e3076341b1b02c60cc68263403183d1b83a301a34351a0a8c028d872303234091a088c008de1f0c0f0d038686c302c36030c1d0d0686814301ff704860086878341c180c1b0d060506808343818181be040c080d000687fd03fd40feb0dfa05fa80fd43be81beb817d067d413ea01f41ef583bd01bd435ea0af402f5e1cf40cf5027a823d003d61f740f7503ba82dd00dd70eba06ba815d432e812eb00ba0f3a839d40ce834ebf053a013a871d418e837fa047582ff00ff410ea00740fb5c0f68176a03b50eda0efec1bf81b6a05fd02da0cdaf04da0cfe806d43d681d6b035a0d5a82ad40568396b827f032d4096a08b400b587cd03cd403fa1b340b35f019a0f7e83bf40df83a6b069a029a864d41268026b878d038d40c6a1a340a35808d070d4186a04340835e00341fd507ea81f506f560bd403d50eea8375017570cea04ea807543da81dab036a0d6a82b5405a839abf83350135411aa00d41f5507aac0ea836aa0b5501aa0eaae0d5405550caa8255005561e540e55052a80950715783150115410aa00541f9583e501e54372a0b940395c3b281b2a05950cca04cac03283d2a0e95034a0d4af86bf02a54052a1c940c95812502254012a1f140f15c0e2815fa02fd0d8a058ac39f8062a1d15068a028af048a008a833f409f811fb007e0fbe83df40ef836fb82df00df43afa0d7c057d865f025f402fa1e7c0e7df819f069f414fa027c1c7d0f0ac1c280c2a1a15050a010ae1c140c15020a8205000561fe40fe503f286f902f9780f9077941bca0c7c05e586790279403ca1ee40ee5c0dc835ca0ae5023e043ec00f805ca1ce506720fdef81390239401ca1f640f6581d906d9416ca0fbc07bdc3ac81aca1bbd0cb204b2c02c83cca0e6503320d32f05de05328099438c818cb043201de876f400c83f4b836f03e940b7a19bc07a586e902e94074a1da40da5fe05a419a504d28069026f43d4b0752035286a940378154b872903294094a00a41f2587af03c94364a0b240325e1d240ebd0692814906496092401250f1281af0389703120d12828940448384b061202128209400483f8be0fc407c50de282f100f161dc40dc502e2867106af704e2055e80af43978038b0f62065e83b140d88358bc1588398a0cc50262025ec1188117a00c50fa207a2e074400bd0da287cf03cf60b441d450ca2825100517e1e440e450322869102914048b0e22039e86cf41678188b811102114008a1f840f8581e106e14170a0384033de1d840d8502c28661006161e840e85034282a100a1706420242874f41a78110b00420f8283c140e080a7be193c093d009e878f06c160e3c0b05031e87410341702820482868f402083c0b051e0702818143408140bc0408380a0c0502020402c0478387a00050ffc07fce07f81bf9061e810f020f60bf803f9001e877e037e7f0fee02fc83f740fb837ba0bdd80f70777433f209f801f9c1bb83df205dd077c0ceec13b80df21af9057c017cf0e7c067c813e411f001f300ee0f6e83b740db83ef3875e035e40af21978097986b702b7405ba01781e79f073c033c869e414f004f30e3c063c811e410f000f387ee03ee40f721bb80bb980ee076e41b721cdc19b9e09b80cdd00dc83ae0137606b81ab9055c80ae02377065c025c803743eb81173005c07ae87ce41e700e73f03ae0d9c82ce406703a720d3986d7014e416ba19380939c06b802721e39071c031cc3ab81aba0a3902ae0caef0e1c021c820e400703fb307ec0dec8257402b83cbb82f600f643bb205d809d9807607b641db20e5c1ad9f056c016c8736419b009b3046c032e803643eb034bb83d601d6436b20b580a5d809700d643ab20d580559e1958095900ac87960396606581a59052c809607167062c022c87e641f300f330dcc05cc8366438b818bbfe045c085d002e8266006643d33074c034c86a6415300533872603264093200981f1983c601c6436320b180319e1d180d19028c8246004661e180e19030c868602867010c0e0c8306408303f3b040c07ce87fa40f3837d3e1b9c0be901f482e7077a41bd302f40cf4827a403d0073b87ba076741b3a0ee8059d866701ba435d20ae802e9e1ce80ce904ce806707a7608e80e9d007487da01a7707b403b486a7436d0153b05b401b4875a405381ad3f02b40cb4825a402d03cd2066987270327414d20268049dc38d0113a0c6902340034c3f501f5207a90dd405d4f01d40ed4836a40b50335304d400d487aa41d500d5386aa02aa405521ca80ca9822a002a43e520f280729f0d94004e87c741e3806530e940694864a412500253878a038a40c52071c1a29808a070a4363a0b1c0c29e042808290fe483f202f2603c81dc902e486720272700e4018e87b241d900d930d640564874741a380593f8147073241992191c04c90464c1238023a00c90fa407a4e1e1c0e1d030e868702d2603480a1d02a48652025278052079241c920648021d870702924183a041c081dc049038920c490224000ec10903fda0fed03f60024f86e202e24071205881bed82fb0662413121e880e89c0d1035120a8901440644c07d8091200890f840384f0d84058480c243a101a1302840484878241c100c1386820282404120c0804098202000241fe21bf00bf1f877c037c40be219f01ded06f6c13e003e21ef107780378e1af00af10178873c017b60cf004f10478803c07dc783dc01dc436e20b700371875c035c40ae219700971c33d802e21e7107380338c34e014e202710e380638f811c021c400e21fb00fb181ec06ec4176203b01db1c1b6013da05b10cd804d8c03603d620eb1035800f6f0d580f7682ac41dd8056303760d76872c419600963822c002c43e620f300aed81cc06cc4166202ec1cedfe1d300d310298864c033b4126302760476803b43ed81edb81db004c43c621b6c0b6d838c018c406da0a301d6de02301c3106b6830c015b6196c096d0218820c000c70fe800b683f443cd80fa307360de8877440cd81ba3e05d009d100e883b401b461a6c1ad1056880b40734704680fa8829b41ea036a3013605a8871b43aa018dbc1aa00aa2046d04360036c3f581f5a095100a80f28e0e5007ad032886eb069460bac0a510128871403147e045003ad0ed6821407e441f2303c80dc882e4407203b23836b016b4335a09ac01ad836401644332201901eade1e900ead035683a406ab60aac06910156872b02a470656014887244192009230448004887c441e200e23e1b100b11025680c4074460510091103088284008470e080608822b40158002307f00f9681f8437c007c3c3bc01bc205e107960cf0c0e58365a0b2d04f000f0e1ee00ee1037086b802b8602e0032d02708238074b7f00700fb083d840ec01a5a052d864b024b4025a1e2c0b61c06c03ac20d61071602b0c32c012c201610f300730f03300d30809840c58345b05160e308118410c000c3808b06e84174203a01da1836801684334209a001a1f0f50035082a843940194302500450802843e401e4381c806c84164203201d21834801484385a0c2c1a21e0a201c2106108108010b6082c002d01e083700670704e000e087f341f980f9b0de605e682b0405803983f0660026080f34118001821f4183d001d043b9a0dcc0b41c06803a8205cd06a002a0c3280339a09cd0f2000e6f01200f66821040f001d9b0dc005c080e040d983b03836006b340b021980098182b300b34399a0ccc04cdf0f40074081a04119835030540006680a043900190387d303d340e9a1b4c048182d302204069a00801f01e0f0007010d808740075360500090100808353078070700030081534140004030e0006008100410000003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc2b06b587db473520a6b0b35879ac1ba617d30fe982bac10960ccb12244e6a6100216ad06d182c8c2e460a1d0f0e85a0c11c61f7d0ba18280c3d5617d3046587f5417aa0a750f9087d52415308010bb88368c3d16178b0ba582aac1b560c6b10e885c8c11e20aa50498858c417ca1e8106dc8784c3d82082506c187f5417aa17bd053a87d5414060d4b0fbe8374c60530b6b0471480a63ffe0d97048b8325c152e1e97044b8231c2fce1e17068b85a5c132e15e7060b8a5c44e122a511b2888b2462622749173887b4c42e122c98b568368c10e60a730b3987b4c2fa60c330555831ac2c5608eb17c849d26100217710b56831c414e20a3105688ee2418d60a6b0b35879ac3da60dd30be987f4c10e6094b0615835ac15d6084b066587db4489323d10604824c42c621e810f608be263faa0bd5053a87d52771316ad06d182c8c2e460d4305418ea243da60c2b06b587db42d0608e305a685d0c7ae21f169d44c20042e9621d10498858c43e2e1e810f6082f54169a1e8d0f2a827d43e1a35c1057d49c262d5a0da304d682df45c6231311ad8898246ca216d305e987b4c2fa60aab063585dac586126098638829c415a234090b6987b4c18d637709a04c20042ee216ad11f887b4c1496174b06358a3c416460c09062e858c4496123f18bb8877cc2c1637710535859ac3cd60dd30be987f4c2c96084b0f558332c140628f1060482a9418920be50b6c8e3c6133217189478c20042da21e81042a8bdc63e420bd49bb8c2c8c2e4608c3054187c5c169a3d718f468eb0413ea0b2d1aa085bea52e3303105be8ecc242e30c7116d8887425ce316ad06d1821cc18560d6b189887db418e20a711fd882c8c2e461683047185d0c51613fb18bb8829ac2cd60dd30be982bac109623d106048b6c6126228b09ad8c200416fa2e3118988c2c46ca20c7105388dcc416461e6b0fe98332c3f9a1f1705988355449631e810f6082f5251631fcd0f8b4c2c62da61ed3063582c8c6e631fcd046187c5a76630da304d982ecc3f661ed30be9830cc1ad61eab04b58b0c26263177105648332418112e3186d1821cc2ce61ed3061982aac18d608eb1618c280c68630b230b9182d0c50630a1304714c0c62d5a09b31e8885ab43f66239106198287412d6172291e8c5dc41b460c89054482f942d4a08e30b418b98243a308010b56826cc2f160a4b0ba5831ac1646172317a885f4c1696162b0fb6878743faa0bd5053a8b2425ea308010bb88368c14e6176b060482b2414e20c890b6882f943d0216a50f908238c17aa1683042a4d94610021fa1063087a0254a316ad06d185b4c17a608330f6985f4c18660aab063585dac12562f918b9187db44f230a1d0b418ae46140633918fbe8238a472316ad06d1826cc17661fb30f6985f4c18660c2b06b587aac12d61f6d050185c8c3efa22918b418238a792317d304254b2463e4234918efa87d52492308dd063a4e2463d5a0a9d10484c2463fa60cca9048c7a7415253f11846a834325e23080105e987bcc5a821e809588c20e4182d3311842585f4c2cd53d118fb687b4c1855351185018944651c2166a9c88c230c3ed92911840082f4c17661e810598821c26c231fb10be982eca7423168d053082c8c58220c189e08c7f4c13e52c1184f987f4c3cd524118f69831aa70231ed306454a04617461dfd1660480462cfa0a929ff0c5fac2f3617089bf0c2ab4119a20e09df0c2e8c1b361f9b04f58286c13760bfb0f2387c54155a0cad04668c1827dc31f710ba4881843e2a08cd0fdd82ab414360c069e70c7aac2fa608ca9a70c5a8449c3162d0fa44e38618320ae89470c5f4c3d5530e1984085c2241c30a2d04094fd8614be1f110f674dd863ee20ba30bcd82eec3ff60a47195085c24195a17490f1687c5462c30c93040948586185e1f11049f4b986177a0d129b30ca9843e2926618565830cc2be52a6184328204a64c30c010f5687a541b2a0a5f066682ab443820b349830c294c102520618fb882e8c3c5a1749040987c54108e33a184f5826ea474335a10fb84f6862fd61ffa96d0c78b4102535a185fd8201c180e09eb040d8286c1b360b1b0fdd85c242ca20b490f8a4ca863ff60a47160082ab259431ead0f0382e1c103a16a306ae8268a414309eb0fed4fc862fd60b3a9790c2b4c424137218fb88346c2f362d010b284cc8616f2093b059d827ac2fd616db0bed832642cb131218670821da42430c010f5682ab417f617fb0ffd827ac3bd617eb050385bec170e09a30b5183574103a1e9505ca823d25f830801045087c843bf13bc18f9287c142ff133c18f3088f062ec209409ee0c24345b830bfb1ae0c27ac13f525c18fe682d34758129c192408e104107d21c19aa0835ea7d830dd30f05833626d83162b1360c5f4c2ed53ac18b8a8b0042e5a22c184238f30613d60bfa9660c5c4c3cf934c18b84858b418e938c18f5685c74193a09a29060c5a9419b13f418b5687db43eaa348105154ed06100234010bb84cd062fa60bd291a0ce80410f93d4185e2821f25a830c69040c4d5063bd617fa92a0c7bac1281394186a98238a528316ad06d1822f416fa1f6c9720c5dc4153e087f06044e9062ee21fff044f82efc18113c418fe68b106169a172c9a20c58b42e11244190c082c6270831fcd06564a106195a0aad1020c58b4199a170897c0c7dc43d920dc90b844ee06430209a295c0c5dc46d020da291c0c2a6c3d3609eb0bf58211c3ff629819600832b263030843040e486063d5a1e3d051e820726d03096306b1830227503177106d1877c417e208e29e40c254c3efa16029a40c374c1a95248185a682ab271030dd30b554a2063c36308184f58366a41031ed3063582c8a5e0309eb0f754dc063d0a0c3d060c4ec061b8a170505f24cc06107208d89180c5a947a031f7d0f6c4b406172217089a80c5ab43db208d905be85c643eda17bd052c4b8063e4a1e650f9c85ee274030c390bcc4a806109a1f1f043f879fc5803300105d14d0063d020c0905e985f4c14e530018fa98334c1025) (ReplayFast.packedGroup 6 0x1fd3055985ecc3cd60c7105918230c3e6133f5840085ab465ea0bd50ba58332c3da61fd30b05830ac2f661f6d14a0831c416d20921056c4cbd6100216ad0baa87c843eda0c7106158a3d63da609b2987ac2004676a0d650f92885d45aea0c2b0f69826cc2e962f7106384b5d62d5a1f6d14a085d54140631759e7082f5242eb16ad183a8374c14561f6d14a08d3e414061ed30f5582acc2fa60bb30465859ac6f6930758b59836cc3e960a6b1bdac31c417aa0b230efa87cc2676b08010b568f9543da609b3057985d2c15560c6b1a7c82f544cd20b230fb6828ac12560dd3061985ccc19e61e0b04198e5547e8216910f4082b0c3bea08d9043882ba42d820c18999ac7d543bea1e8104388d4d613a20d82929ac200414021fa1121a8582c12161ed30be985d2c18d6168b043582f5416460b5517e087b0a486b08011caa82f543e960ccb06e987f4c196617b30f3585c8c130638d491eac20042d5a28d50f0e834743f2a17230635829ac12d61ed306e9830cc2da6160b06598222c3f6636510f4087ee471ab0dd115aa4a3567caa1ed30f858292c1b560c6b0b918f55410a92b558438824842e4208d89eaac20043d8209c10bdc8360a72ab080105908228411b121558690833627cab16ad05998582c18561f6d14a085b6419b20b69052e85a441646251113344a1562d5a2e950f6985b4c2c160c2b1b288a6543eda294105ea8336419960a5d0fe9879ac164529958b5687db45282165d066c4ba56100216ad0ba582aac18d62669059185c8c143a3d15062e87db41456092b06e9830cc2e6608331b2887f5417fa38e9059085a427a2b0bd506ea87e846ca20bfd04e98374c2e661e0b0b4885b626c2b16a50fbe8280c155609ab0f6987f4c10e60c4b189882f92702b0da30ef987fcc3da61fd3055587dac572127e586c185c8a77cb09990b8c821f43be61ed30b954b7961b461e130be28e7962e461719063587b4c3be53ee58f418238a5dcb0ba306cd87e6c13d60a1b04a38791c58020813046682a4a49cb17710fbe8a5a414060c491b0887aaa5ecb0da30439859cc3da60c330555831ac11d60a030b91895963efa1e1304714a59611b215f90574485963c620c089f32c9c943ee12e65853082f5411960acb0be9830cc3d5615f3050187d6410312465960087c5270cb0da3056888e9417aa174b0fa587b4c1ba60d6b047182e14794923a586d1826c4170a31a506e982dac794a08e298d2c7ffc1b96082b0b5587eac14d62669059185f34454b17f50f614f2962ee20c73060582bac18121f991b6287b442d9e0a8310e2831ba4e4b0d9b0f2d85c242c5a0b910fa44f49610b208249692c35941992313106398374c2e661e0b0b488cc025c4b1771055287c9418121f310f84857d43bea27c50fcc877dc1a721f111b9085fac7f8b08fb0f7d879d43de927c586058282c1ba617d30fa58792c10aa0bd49ae2c34cc12e60c0b0f4487e643c2121c58f88830941b5233209b62c5dc4154a1665060482a241a2522c58bb882b6419b21e490b48493162d5a0da3059185c8c14ba0b43056c8582c3c161ed306e98d3e416d628309ea2c368c2da60bd30f6985f4c18d634f90bb58d0c27c8b16ad06d18340c2d6e17231b28831ac3da616d29e22cc1142e452c4594b8821c2688b16ad1dc285e74164630458635825ac3da60c33043987ecc67093b8597188ecc4670b3131063848e161b4616d30439835ac2dd6313115fc8ecc414e234310bb88368c14d6166b0f358374c2fa61fd30b258212c199628f10604829242c920be504898238c168617929d82c20042d5a0da3068182eb418da09af0b91831ac14d6166b0f35825ac3da60dd30be987f4c186616d304398252c2c961eab066587ecc6262266905388a3c4570209310b1887d5449612bf9840085dc42d5a1f9d0bce82c8c14d61e6b04b58374c3fa60c330b258332c3f660bd5053887b0451e23cf98f40858c4181134f98b5682aac18d60a030bce82c8a41f316ad06d18b5e41406179d06be82c8c66f308e306358f5e63da60d6a96bcc368c15561eab0f6985f4c1ad6166b047182d0c164536798bb885ab41b461f3d045e832f41ace1f3706d685abc14060aab0b5587aac3da60dd30be985b4c10e6160b0b2582ecc119636511898831c414e228f10604829247d730c490b6c4bae63d020931135cc5b4418113ab9840085ab41b461683050e87874123a09831c9c8d944587222390f4087c8417aa174b04658332c3da617d30fe9835ac3d561e6b1d1c4e4e61b4616d305e987b4c2fa60aab063585dac74730a03059187a4c11c5223984008280455b12c3986d18b7643da6087306b58c4c411c60c7105d987ecc2fa60c330f55825ac14061e9305914b7661b4609b30555831ac18e20a0305918c4c43d2616730471830cc11d52ad986d18916452b237590f6985d2c15560c6b0fea82f5414060b23053a886626eb3177104398252c62620c090524824c417ca084b0be98232c5f11295986d182b242da20a7104d982ecc3da617d306b58212c3d5608e305f282e4c140524598bb88239477320c890b44829c41b820db306e9858ca77330da31b8c8280c3c060a75154c87b4c2e960c6b05ea82c8c43331df50f4987d5411c60d4b06e982daa5533177106d1821cc129608ab0604833f412621e930faa82c8c17aa2f199848879aa6e330801055585aac3d561ed306e985f4c3be60c0b04c582ecc3e32082505388230410b12e198bb885ab41b461f6d0615858ac12561ed30be9830cc1366178b052585d2c1b560c6b0539820cc2e4631311b28831c414e228f106048292417ca1e1306dc8360a63d316a50fbe8e3a27dd30bbd0b91829ac1ba617cb0575835341a2522e99e8087d0c15d12ce98b5689e441b4524e984c18374271d316ad0b6c8582c3c161ed306e982aac18d60a2b050185c8c46d30a1d0fb64f5a62d5a0da3050e85a0c11c629698b5287df4140616d905558d9a63da6160a9334c23f414ea16029534c20042ee216ad18988d94418e20a71105487b4c1296)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2a629169c200418021f710635829ac2cd61e6b04b587b4c1ba617d30fe9830cc2da60b330479877cc2c16094b04e5858cc1a660c0b069587aac13e60ccb0fd987a044cd21fd505ea835042d221f550afa8ca4c2e3217bd055482c74150609830f378798412821eeb05f587fac13d617eb040d82bec17f6179b0523833ec58021e75045687bd42c5a08310b844ca4e559a1ff50b9885bbc51260a7106b28d08a512708010b608274418321e6f057483614167222c505fe82c741506384c9689c20042ee20da30fff8c70c3c8a094506a282d142e8a1727045385b5c183e171f044f82a7c1b3e0af104f88798c3f9225351a3182b446ec60c6b0b35879ac12d61ed30be987f4c186616d30599823cc2c16094b0f658272c3f96084b0f55827cc19961fb30f4082f944cd20bd50f5885a442f9a1f550b3a8ab343fe937638fb885c8c150609830fd782d34475a1e8d1fe285fac2f360a5b0ffd8291c580208ad0b1685c242e222a63851287e2264c7080b0fcc8333c167221c49a31c5ab459461ed304d98202c2e960c6b174a821c417aa0b230b91877d415060983048e8347c3f5e1f990fe687a34169a0ccf11d68eb042e5a0b390fc287c44184a083111d04b28e100216ad0b6982ccc11e6160b04a585eac3d023423059185c8c143a091d17118e88c10e20db306e9858cc1a660c0b06e087e6412212e23846c8336411fa16909d11c57e43d860ae90efa830644cc20bd49a11c59ac3cd6096b0be987f4c18661eab04f98332c3f66266905ea821c42d221f5519808ab342e620ae904548e842638708010bb88368c3ffe2a5111648c0c454d215e10ef0858041a020cf118f48850c14e2087106b28239471d208fd19a18f5a47dd208e299a1c35ac16d61ed306e985d2c18d60d4b14a1c2f5469220b2290a1ce90c3da62e438459831ac4c8724e90b914e90e1b460d6b1eb48238c2e460bbd05358374c196617cb05758810e3ffe0dd106a6837141a25278395c18931471d12b8386d187df452823d839b608238a5b07160b06158a5042db139838b568f0b43da60c2b0fb68a5047d3a24c49341c5ab41b46283d1c4182db41a06096306b18ec1478893883860085dc43ee20da30fff89bf4109a0c4d052687d8c14ce09370f478363c3e3e0b5f05df87efc10fe1e7f0af88218c49da1fc905be8dbf41842175505b48e67411860cc30f9f85bbc3f9a176104a087bac2bd60beb04f5877ac2fd60bfb04ad85e6c148e2c010456833342e1208b105c882e943e9136fd994e8bab24dfb08010b5687ffc657a0c290514858a42f8e0a570f078243c2e1e098f0bc78213c189e094f0f0082c043f92327d12be829c45c5a0db292becc4c45a4a08731334885f63da60aaa9f3ec31ac12d61ed30619821cc3f66285c993ec2b44785a1ed3059982acc10e6160b06b58c4c47d3a0da3059185c8c150608550b2582d341ba623ad06d985aac3d1a0c71133482a3c2e860931047185a4414261e13171282362657b0da3165e85d8c6cf12cbd840085ab4427a1ec11e1687b4c2da6160b061587a0452821f6d05b4894f4770a238505018b8b42d55253d8bb88368c1a8a1745066c484f62ee20da3126e8b86416fa245c9d1ec20042ee20c8104a8835443be20bf10f9b85adc5889283d840085dc42d5a09ad06d682eb43f5a1e1d0fca8ce742e461ed50635825ac3da60c330b69821cc13961fb31d6e825441aa208709d6ec20042ee20da30f40830846eba2a69126ec25141a8a0b450ba282bc413e20c6311ea4dd761802177106d187ffc109a0c4d05268299c126e0d8f0f8f82d7c177e087f0f3f87f242ec20b4d04a082fac2fd632a10f4687cfc166217f4922ecb8c47662285d9898829c260bb0c6b0b3587b4c2fa6087311c287aac57f20a0299cec5ab43c3a161d16cec5c8c4a221e0292cecccd41001399d85918797418d61ed305954fa765c5a0a6a974ec200414e2087106b2824843db1329d8400884b410021ec10560827046c3a09b306d982ecc3f661ed306e985f4c18661df306858222c17561eab04b585c6414060b230b918266419861f391eaa4d87614e2087106b2823947bda0b230635859ac3da617d3059982acc2c1609cb0f55899a42c0616910f6a87b6467db0bf506b487cc27bdb16ad06618230c14ba1f31055985acc3d661ed306e985f4c10160aab05f9828ac3e66090b133485a446a0124ed840085ab43eda0c2b0f15824ac3da61fd30619826cc3e160dab063585c2c10660b230b918e9b43d021ec10538821c411ca3d55057c87ce274db080105008e8b264db09b30bd987ecc3da61fd306198342c191617ab0665825ac17aa172305aa8260c3d86173917e048eb6654209f50bf587bea6b5b1df50f9f87f343d1a1f0d195085fac3bf52ead840085ab4135a312d0f6082b041382232d0538826cc1b661fb30f698374c18660d0b1f2a8222c1756096b0b328b8044fc9232d86b2823947caa1ed3040585cac468234f89896c2004425b1e81111685b4a5c5b0dd30b25821524c5b0d6506384e8b62d5a1f6d0615888b63da63c2d852582152585b0d311b664d0b610020d650f928b73417aa1f2105aa831c413661fb30f69830cc2f56096b1ee6c7b0c16452dcd8ba58332c3da61fd30bd585ecc3cd60c7105918db3616621ec29366c2ce43f0a384c9566c200415861df50638821c41aca16c11c708cc02519b16f30b55830644cd22d8c97a6c20042d5a0a330499826cc15e6080b0ba582aac18d60bd5133482c8c2e460a83050e8260c123a1e6f060c82ce43f0a384d0f408274c1ba61e0b16c64e136771a0bcf048887c441b520c2506e082b4466413b8d8400821643f3208c10472829c25b1b173306798352c2d221f5505618c1d415d20d65046c4da362d5a230d0fd08d9442da609d3041987b4c1ba60c330555831ac2e661e0b0495899a4164616910fb68a50414ba0ad89186c5ab461ea285506b287c9467ea307506e9828ac3eda29411c0682f5418ba165d04aa82c8c18d61ed305998582c4589380d8ba58332c3da6) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x33f30ba58232c19961f3d0f6985f4c3fa60d6b0f55879ac790228310b914b99e2d5a09ad06d682eb42f5a1fad1d1e8c49c60620c7105388ca9c760e08010bb88340416620d311293832247d4e17230635829ac2cd61ed306e985f4c1ad60aeb042588f427d4f16ad0b4182874690e361511c382c8a654f16ad06d1878742c3a17230635829ac2cd61ed306e985f4c1ad60cb30be582bac10961eab11e88280c3efa204304714949e10020d010b188ed2a624f08010bb885ab41b4608670b788598c798e1e1d068e85c8c18d60a6b04b587b4c1ba60c330b69877cc2c160d0b06598222c3f661e810638829c42e420d31049087ce4758e0dd098e3c7bac17d609eb0bf582fec148e29809d63c7ee42cca1ec50b8c8cc02798f39871663c2004418e0c710f90834c45b9a0bd49063c7ecc1866096b05918d0b464d93b47840085dc42d5a0da31818831c414e216d10b608ed2c154a0c490f18824c4788e0a1d05de8dc6c648f172318f48cde2788f3a870b418d21c164623870fbe8280c15561eab0f6985f4c11e6160b0f798306445d1238786d18238c3d860b6b06e987eaa730f08010f4085b4c3da608b304d9831ac4c860a709d43c20042e463f0704b585b04186622b29a43c31ac2cd61ed30be9835ac3d562ce89f83c5c8c163a0a6b06e9834aa760f177111198b41c2fe21ff118e14b41e100216ad0fff8e52c15a2334b13bd83504118216c104e885b4454f6286b04d982ecc2f661fb304268299c126e0d8f0f8f82d7c177e1e7f044b830fc3cde1ed30be987f4c18661fc905a68252c3d560ccb04b582f542e461e550faa82a0c143a0b390afa8280c12fa3a5b0fb885c444c763fc5062885fac2f361f7b1a6049dee10021e810b698274c3da60dd3045985d2c18d60d4b05ea82c8c2e461f5504c182b0c1ba20ac9183a4a9ee1002177106d187ffc1a8208c10b60827442da2286b042683134149a1f630533824dc1b1e1f1f05af82efc10fe1e7f0b318225c187e1e6f0fe482d345636371b14cd82c8c2e460d4305418db6c18e208e512ed82f543caa2b3b0f698202c14b20bcf059c87e1443892b3b8ef98252c2e321f55052c857d418160dd30b558280c12fa0b39181d8e96c4c770c010b88828d45876223b8bf582fac43a52c3b8fb885e6c3ef6170905c887ed260770c010fb88ff143cc217eb04a085e6c3ff60a471f698b0042e2235db9a20822b24bb7174b0fa587b4c1ba61df30605829642e3136db8fb8828c473360bd50ba587d2c11961ed306e985f4c15661df3060587aac2e320a03052c825f42d8a0b390fc289e6c2bea3a5b0b888a96c7f8a17eb0bcd87fec148e17091600858b411593a5b98e98300254b70c010fb8828d42e220c510f30825042bd60beb0ef585fac2ef6179b1a20821d24f371f3f0f9887a342ef232a10bf5858ec16760cb904bc4e66e3caa35ac94cdc30042cd61e6b0be987f4c3d560ccb050182f5412fa1e55059c88b4c3cc209410af58fb4c3bd60a35062885dec3f69371b8b56828742f7a39e4958dc5ab45e9a1ed30599823cc2c16094b04e585eac2d22321b050e85c8c3cd629eb0fe98332c3fa9321b99f98a7ac1646172305418f7ac3d623a23198087c9460ea16ef06e9836142c660d33060582ce470993deb86388359411ca16d904be8b3aa53d70a6b0f358374c3fa6163306998302c1a5609f3066582f5465261f549675c2c8c2e460a8313b582f543e960dd30b19834cc181626cc93b5c30043caa1f551466857d41ba60c0b062c82f3c1a721f1106128fb4c128209910b288786c12360d1b04f5877ac2fd616db05bd82f6c75963fc49435c5dc41b461fff1da587914128a0d4505a285d14114e16d706878307c2e3e089f054f8798c3c2e1e1f0fd787f245a260b4d11658e2ac3da60c6b174a85c8c15061f8519314e2ae2d5a0b3304798582c19161691171185b6412fa352b050e82ff42e462f190fea4d4ae4c561e6b0fe9827cc19960c1905ea82ba440563bc09315c2c8c2e460a83101582f543e960dd306058316416721f8510e28333a40570c010f2a8a3341ba60c0b062c8333c1a721f1106128fb4c128209910b288786c123609eb0ef585b6c16f60bdb1d65c32643f6a0c3504ac48b2e3d620be50bc58212c3da617d30599823cc2c1617ab0b358b88c74460b229da5c5dc445920c0899a5c5dc413e215f111648a94460622a689ca5c20042ee22b730f4083504649609f10af88332460620a709925c5dc41b462a8b0635825ac3da60c330599821cc11e6160b04a587ecc14e20871046482394159226b31d208b9042e8a375904268299c126e0d8f0f8f82d7c3cfe3cb3044b4aa2e2ee216ad06d187ffc1646172306a185a0c13060a1d048e8802c13660bb30f6985f4c1ad61eab050187df4581608e304268299c126e0d8f0f8f82d7c177e087f0f3f85bc4112e0c3f0fe482d3462e52c0b8bb88368c128a0d450ba282bc45945200b8538821c411920d65047282b2445e63df299f9c7f5479c21e029ef9c5dc41b4629f30ba288b2454d129f386d18dbcc3da637590f318b28a6de70a3304998202c1b823b8d048848bce3ffe084d0533824dc1b1e1f1f05af82efc10fe1e7f0f378225c187e0b4d19194adce2da609d30f698374c1366174b06358352c5286087098b9c5ab41a823cb317a687b4c166608f30b058252c4d660b230b918350c13060a1d048e879bc6466087106d985ecc1ba61fd30b19834cc181609f306658370418320bd5048887d543f320ac30b3282ba45c4526b384b58d08c18660d651159c7ecc14e13cb38600830fc169a25330635829ac3da60dd30ef9858cc1a5617190bde82aa4163a0dc104c18284453a61e6e9299c30042d5a0b230b918350c1306091d0f378c8cc10e22dd306d94c8ce146234329119c29d44cd23ce10fea4d0ce18022bd30f9f87f343d1a32a10bf582fac3bf60941066a87c3257a70c010efa82f543e962dd386e9858cc1b820a1114e9c2ce463a73ed310e9c798412813ed38f7582fac13d617eb042d8dc841062) (ReplayFast.packedGroup 6 0x1f251b66831c2ce0308010b56826b4143a371b0b0e85c8c187e0c6b0f698582c13963b070610828045cce0d65044b8e5546eb95901840085dc42d5a0da3179f8359411ca0ac9115f8edfc110209e10af0877841ace160106808a5c4c8027c0104d682874177a3246be00c368c5b061ed3063585c8c14262782b200c5ab452d22eff16c187b4c1166177305798202c15560c6b1a7c8316414060b230b9187db457061e8305158374413520dd304388306419e61e0b14b24bbfe2d5a09ad1fbf87b4c1ad63d690b918b53c14d60dd30be58c3fa71ff0aad11608204a61ff1fff06a6483fe2c7a081c9fbfc5ab418d617230f0e8ec1a76ff16ad1898821cc14e616730f6985f4c1866174b0555831ac2c5608eb059185c8c54fe0dad16744a9fe100216ad06d18defc3e7a0a13047182d0c677e1f6c983fc32b440ff0c2d0b844fefe65423f2105bc4defe100216ad05018a504677f0c95054a82f527b7f0a2d06564b6fe13d608469adfc5cec3e7608bb04f5877ac2fd6093b06238ca8416f22c010fa6828546ec122bf840085ab41452162906e382c045a4a3131047e8fb0418e52f3f840085ab47a7e1e01058087eb42cda28ce9e9fc5ab41b4630df11ef8e0fc56be08bd065e836b410da0a031e3782aac3d561ed30be982ecc18e20a710b6888cba707f08010bb8857843bc20d670b00834045cce28cf05be8d444498923df840085dc42d5a0da30f9e8ad7c2bc21de10b00834045cce28cf05be8931418d61e6b0f6987f4c2c160ccb056c8597473060bd4986fc20042d5a0c95048085c042f5a0a6d16ab4ad7e1002177114b8831c414e2269f0b6887b4411120c8917338f1bc16fa3d450f4085c843e4209211cce82d0c473e305f0f698582c6f3e0ad8982fc368c18d6172305098a39a6f3f0da30ef9835ac2e32339f8fde8238a473f34f9050187b4c2d561eab0b058374c2fa60ad90fb98bc443d522f1e934fc20041b462f6f100f8f47c61ae361504718c4bc2d062b57046085b046e5e2f1f8ef9830ac2e322941052c8280c463f388106054f47e100217710b56859945bca2f65107c8e4e4702a0c09129385c6418921e31049887a042d321ec11e238ae0c3eda0a0310be830aa403f0da31b8d897bc122609991c78877cc3da61e8b0635820946bdf0db90b91497be2ee216ad06d18c35c7ade1ed30439877cc2c160c2b0b75830242e321f6d14a082a94189216490fde87b6411c60a5d0bc94bdbe4f5e316f186b8f5bc3da6232f05de8b1ba7adf0da30bc5831ac17ca17230b528a0c262df16ad06d18244c58de1ed306d5831ac2e460db91137c28741b053c6f96178b79a58df17710b568368c10e60d6b11978302411c609ad06248c7a24f5f08010bb885ab4495e2f650604858c418921e3104988a5a4555e1ed30b6988cbc3d0209ad0f608ed1a555f0da306358d3e4164617230f0988e1a495f0da3186b8d85411c6312f0b4188cbc6e5f1ed30bc58d3e417ca0aa51da548cbe2ee208730b05830ac1812294105528fae2625f17230635829ac2cd61ed306e985f4c10e60aeb04258db1417c92c2f840085ab41b460b010b808e73c3e7a08bd05318280c15561eab0f6985f4c2f560bb30b35831c4585a0b229ce7c20042d5a1f6d14b8830ac14560c710f698374c2e420b3106988248418d61e0b0fd588c047b9928cf840085ab4749e0c950bca8f53c100217710b568368c3e0221569ea7cd93c5bcd2d4f86d185c8c18d60a6b0f698374c1ad60aeb1727c344c11c5364f84478e20c40513a4f840085dc42d5a1fff16ab820a418520a290b148371c2f8e0a57048785c3c131e178f04278313c129e3fb7047887c2458ee3a770b9285a943e4a0a0f184787b4c1366080b0635829c42e460ad10f68822241506080f1d0087e1463ed308f8bb88368c16660ab30b05835ac11c63e0f0b91829ac7cfa0dd3054482bac1a262f6705fe888cc45893e0f86d182a0c142616130f418203c1b0a240f0538836cc1ba635c49207c300415a239f70638836cc1ba60c0b0fcc877dc111e17e7049c82d343f921e610f888fb4c478139f78518893dc3e6131f78efb8309412720da905bc89bde12760d3b04f5877ac1b36084706dd8be0448c924f786008f9dc2fa60a0b0fcc85f9c3bee088f0fe4834e4184a0b4d0f888f9947da6332104f587f043c36094104c8859427cef08cb0b3582c8c3bea0bd49d3bc2f942f161ed305998582c5c452c778bb88368c2cca0c890fe2829c4666e09b29fdbc5dc4636e17230635825ac3da60c3304398582c3f660c09063882a94189208d898dbc5dc41b460a83105b829c413660bb30f6985f4c10e6160b06b58212c18120aa5066c8959417c920b786d182b4456ae32d70b62859946a6e33378f698582c1ad63391066c4d4de2ee20da304d982aac18e22c37047182dac11d60dd306198782c2ce608d9062483022586f17710fb882e8c2d261f7d0501833641b7a1e0b04478374c5dca0c7317c08302410921709066685f9c2e221f89042d8596c13d60a1b042382d1c58022ad785498204a65af0da3186b8238c2d4a1f7d05f2833646cd2178a986bc5dc41ad608eb0f69830cc2f1616731a734ad5e1b461e130f4189b9c1ba12d57840085dc42d5a0da317cb8220442af15e10ef08359c19e21f6d14b88c7a41856162b053887b4c2fa608b3063585dac2e4608e30f41837425f2f08010bb885ab41b462de7054a85a543d4e1f0f050f8337c15be0bd50ba587d2c11960ccb05658345c18be1ed306e985f4c3fa60c330439823cc2c1617ab0fb98262c1756084b0f5585ecc3cd615f30638829c416461723160b83024154a1e3104988312417ca1ec30f09836e43efa22e904128280c17320c18960bc5dc41b4608f10f68832241b060be50bd18284c3e4a0a031732833bc2eb21ea9059c8e1925bcf08010b568368c3d0216d3152887b4c3e7a08bd05558280a4dcf17710459832cc3da60dd3043987e2c69cf0c09055282f9271cf093111c34a39e13660dab053887b441b052f678b568368c3faa)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x57d1060c532c63f7a1f98ba58c7d6c19b60adb04f585fac103608470ffd8ca842f0e5730b058c274c81630dd306795fcc678220c18af98c838411596f318439830229e63381105fc5dcc6155a5731aea8832b2ce631eeb05f58c71c13d617eb04c38291cbaa232a0b198c78e41a7208cebe98c342c191617390efc534c6197209eb051d554c615161df8b298c5a5c3c7216aebc98c345c3c720d2eb498c200414561e2b04958374c3fa60c33054585c2c10661e810b9c834c43bf14631862182072f4631fc3040e568c63eda294105b487b62e46317710b568368c10e60d6b0b7583024626244d1049882a9418e20bb30be98212c3d560be50be28238c1b9a1f7d0bc98280c2d8617bd0fb655f462d5a1ddd3e6851f462ee20c2b0b1587b4c2fa609b305399f742c7a30c33049587db2fba30c091898824c418e14dd184f99434418e155d18b5685f742bba1f6cbce8cf5e42e9559d18fe682ac2d3a333410bb55274642fa0872b8e8c7ab417460bc30fe18204c103a0a470bf58781aeda30ba30f7582fac13d617eb04a38291c55ad4ad1864d822ec140a1605041182ac2f9a31fdd0fb6573462fd60a46b668c211c10254cd185238204c3ff63dbeb268c2f4c3d0144d186d18254c728158d18f7482762d1a3339f0501523465b7e0812b868c58c43d0150d18fe985ecac1a31711059a5034610c217a116f38f5143d014f51ac8082cbaeea30ba306cd87e6c13d60a1b04dd82fec3c8e1f1506568589486a3082d04095f5466fc20cacaea8c2e8c13461ea30f899554610a60812b2a8c286c120d45518f75827ac127559518fb885e6c1ab67151927085c22a2a31f1530a8c5e941025415185d187e24115a0d25107053946159a0812bb28c7dc41b220da50b849e946144a1f14ad28c5e441a5d6a518670823da94a30ce10b7b5c94619c21e76a928c338419ed62518670827da84a3238105b85f14619c20d76ae28c233410256c518400885542db174518b568368c3e7a08bd05015e1462d5a09ad38285a146183217d30f795c14647aa25351d83581462ee20da30fff96404109a0c4d05268219c14ce09370f478363c3e3e095f05af82efc3f7e087f0f3f85bc42be208630b3198b848fc20b7d047e91c44f52169918400831c414e22c2d2d205864612d60c330fd95fa463ee20beb18e385fac2c5a179b195087d342e117a91844b830fcbe22283d040085ab417aa2d070ba587d2c19960a011a1687b4c1ba61fd316638582c1a661e6b0472890d42c221723048e8976abe2316ad0fb6893b418560bd50f6985d2a8e236b11044b5ec463da609b305385ac463f9265110591831ac2cd61ed30be9830ac3d5629410f0187b54b2216511af08964443daa339cac88c3004760e0c2105aa87cfc3f9a1e8d18e388f02bc2308010b5687db418560a2b0b15824ac3da60dd30be9830cc126609b30bb982bcc10160aab06d5831ac1a9617f304198780c2e461ed512ce8da3414021f2104508cbd42e32161104388206411ca0a5905dc87aa28fc316ad050182aac2d561eab0f698374c2fa6160b04e5830ac2f560cb305d98232c2cd60b230b919db8418ba1f6d0f0e8260c760e0801050087c84c1020dd1174e5db862d5a4ae104d68225c17aa17951c41830fa95c316ad0fb68787417a962e186de99c04e7020b9d05be953843f920896aa70c20049d420c21050082da4e8c20a310f9082cc41a6209211cce87cfc2dde0d43044b830043d5a5ba10f698582c3db217250fe6830fcccc2268305ea8332c3fa61e6b0b9182a0c170a176104a087bac2bd60c1b04f5877ac14360d070f9d8241c1a0a081d050c878641b39666186008208412821eeb05f5827ac2fd60bfb05238b004167208ad0666824d46e41746184009fe841646399d0635825ac16421ed306198582c3f66262d0f6c5fe862d5a0c5d04618330c3e7e16ef044b92e843da65ba18ba58f0b417a94ba1860087dc43c660ca1054887f34187e0b390bb0825043dd615eb05f5827ac3bd617eb0f0d8256c2f3616510b8885c24174a08b10fa453a86112e08010b5697b04d7827421269082c8c2e460a5d0661942843da609b30555836ac18e2087106b28d4d43db21e8104e98374c2e6626690b4854286100216d30599877cc1a161e810b8c8e3c43e720d990f4c992043db20d650638836cc1ba61633044582eac6a6a3d5506e053486100216ad0635829ac12d61ed306e9830cc2da60b330ef98272c18560c0b0fd987a042e3238f10638835041b321e9906b2830fc169a4221052e992046a014221860087fd43e7e1e8d111d8ca82e84308010b569d70419b20a5d0591831ac14d6096b0f698374c186616d3060587cac3f661e810638821c411ca16c1046088d02d78308010b058782c3da60dd304d9836ac18d609d332a0821c2eb8316ad06b2831c413661fb30f69830cc1666160b04b582c8c14ba08b5116257b062d5a45411df295d04f9820b23052e8230c19861f310f5985f4c3e66090b324087b62f98308010635829ac2cd6096b0f698374c2fa60c330b69877cc2c66084b0fd987a042e320be506cc87a643d62361d06e055d061aca1f2505ac9cd043e6208c306aa8e672e6830801055985acc3da60dd304d9836ac18d609d3053899506b4821722a2a0c2004d082166506b287c94d4820b230b918230c3e620ab30b5987b4c1ba609b306d58274c14e25a419a9a87a02d48308010635829ac12d61ed306e9830cc2da60c0b0f9587ecc3d02087d053885b0411823a00b420dde0416460c6b0f6982acc2c1609cb061583364532a33ecbbc0c5ab414ba08c30661833643e62090b0be987acae70308010b5687db418560a2b0b15824ac3da60dd30be9830cc146609b3057985d2c1b560c6b0b99833cc3c160dcb0fd585fcc10660b230b91912043d0235350538821c41aca6c811711857e415d20c190f948360ad903171906cc87a6449da0dc0b240c22d42d214481840093c0474da2c2d304097c0416420bd4b040c200411420969115257c063db20bfd0fea53c061aca) (ReplayFast.packedGroup 6 0x9cd040e825243eba0a310682512662e460b2305418350c15260d0506de828c417422c38bf8cc368c15560c6b0b9182c8c15061e930549836f414055b1986d18238c1ad61ed306d5831ac4fc9431986d185e8c182659710407828949c321f6504728784c2e460c6b0f6996ba4141e6e1906d285fdc174228ceb70cd33a42fcd4e198bb887ab4174652e924f48283ccbd263e90f69821cc1b16313106049efa417ca1725055287c542fee09bb0f74827ac2db61fdb05038211c102677e906d487ea41132081d0b7e83762efd30ba1356485c8c150655e8bdf4c7e2c10960dd30be98302c2cd67de8b1f4c202c18d67de9a65885c8c3bee0a8306d4957a610620b78b2f4c2e8c127626f704f585e94d9a149e9ad7487b4c10160c6b265885c8ca0e21df7054182a3c1b521f4d0f46820c47f7d5ae98bb8821cc191672e9b8d883022a5d30ba3041c85fdcced217e6ae74c204cd9d355690523533a63e2a09bb2a74cbc048ad164e985d19bea410720c3904f2825943eca17f70efb85f9cf8d253690609965c4101e0c2533b4d15a43dd60beb04f585fac13760a471b3054da61b4679690f69835ac901208e30b499d5a6f4d255698bf5995a617d6456999e083002f2d309b3063582c8c1a8642690b4987d0c141e1ee906d29e9a42fd608bb0682828c48cd30ba106385e9a617460bbb0523973c43e2972698b1d822ec11721604a134c2e84c4517c6986d182e143f0a0a0f0407965c4e6e21ed30f85831ac2f720b230fa18238cc4520b6b04d897ea61ba65530b7d4c368cbe5240a932d4823942cca4da90f699aaa411c608eb05c287e1418660a0f0407859cca3514da986d1835ac8d5208e2b2d4d8aa41b4608e3355487b4cb5520ca52954546a62ee2166504e29cdc418121ed30f18826cc18d635ef0fd851aa6d5521ed32d54dcdc4a5516aa9863582c8c3e8652a985c28283ac553177106b582dac11d61ed306e9830cc3e160a8b0b3982e143f0a0a0f04079c6c42f721ed10604502a6b2e21f85040757ca6a65217f705d098142ee530813063287c52ce531f7104dd87eec13d60a1b06cd8301c60fd53298fb883564fc920ba13364988a4a05216c53b1482c8c3e861743050782a3c1b4a1f1504dd827ac1b361e5b0b84822c4185a7070bb14c5dc43ee20c6b1f3e87b4c19120873240483024aae21f14b114c368c11c60d6b05b5823ac3da60dd30619826cc18d60a8b0b3985c8c1646313138c4540a61b4663c90f69824cc1016178b0b9582aac18d60b2306c987a4c17ca0a030564821f4a79316110bcc58f262ee20da304398c4c49d920a6b0b358f9f41ba617d3060587cac10961eab05f287a9417260c09050182224dd931799043e53b26164617430f4682a3acd930da30bd1965c4a192080eb564c5dc42cd6096b1f3e85f4c18660ad1042587ecc17ca0c710b92829243e2a26f704d2826ec2cf217792698543262fce6f490b6285f1496921df6b7a4d1d24626208730f698202cf6914749baa49ed2699621df7061292d263d1a0a8f2eb88223c3e2a17910f8885eecef621650baa4c5dc410160c0b0f698374c1b160db30fc5829ac18e20be52ac482c8afc930da334c485e8cb2e2080f1bb085fac16764f893c248223c8fe216c50612877dc3f32080b060587b4c1ba608ab06b585aac14ea46f0bc24d1624eb121e030f6987aac10e617d31898859ac174247890b9153e263f7a1df70447830948fe1478986d182a0c14261e0332f887aac3bee17d30612836a417660b790568829c2eb136cf106d15562613f20a4904d2516261b4609130f098b672d3135e890b629a022e31317711473831c4181271b11c7357a26d0121f7106d182e8c2fca37610bf5858ec11767d0918989dc243da60d6b047185a4ce112080f0b128204c108e1e4704f58286c17f61f9b1a20832b2e11317710fb8958242e9a0aad05fd827ac1b365c08bb84c26cc2f160c6b05f285c8c17427308b584dc6c4dbe20a0eb984c5dc451ce0c71052483022fa131f7106d1821cc2ce61ed30619831ac11d60b2304718350c3e861743050782a3c3dd216050682822e4116277510b84558262ee21f7106d182e8c10e60d6b047185a4c10261e47050d87e6cb81317090424830243da217b904458374c3f160a6b31385a0268fe2088ea404c5c941b4a7371050758026174609bb0fdd827ac1436084706038204c2e9a0aaca3f8c7dc477c217090fd28fb84ff6173f1b7d8832b2a7e3313105d8821ccfce217b8aef8c2fec49016df18f74858129be30da30b05835ac94e165f18f0188c7c3f3179f1998882f92b3e3177106358f9f43da61ed13798587c61b4608e306b582dac3da60dd30bc582e2c134a0be4a378c368c19fa68d0ad78c594c10256af186cd87e6c13d60a1b05fd8791cf9e37d5105d1573c6124a0812b678c2aac18d61e03050985c8ac9e30a470bf59e3c617d658f1860087d8412c20940b878c2ce42fcd50f1852393944654140f18fb887bac17d609eb0bf5826ec654267718bc487c528ee30ce10bf35edc63c061723059187a4c5061737186d18322c1ad60bf93eb8c7d0c11c55d718b9283694c8e20a0ebab8c36442e11557184dd8212461c145718f8a85894102559718f41979c4c2e21722b8b8c5c8c10f2617185358374c11157e718f6987c2abce30a850f41837143f71767186d1831cc2ce60dd306198782c11d64a71847187df44181527185a6822b2c4e30da30542827142e460b2305f287a0c1b2608e2b238d41c415867871a798831aab0e3179d0fb65a1c611c636c10fb65c1c610a21f48a838c221415860b22a038c32343e2d7fb1865687c54df630c07050d87eeaef63081b058d55ec67a8a2a50b3d8c77ac11b547b18fb882e8c17d631c70bf5820b42f360a471950939442e115db1a06882002db630b23063587b4c1a160c8b0b9c82fe2f36317310561831c4c3220b22b8d8c78c4114a1df8b0d8c30043ee21ead0b848366c2f3609eb0bf5824ec17d60941049485ca414861e78b958c21cc14e61ed30be982bcc2c56)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc33068587ecc3e721e310fd85dd968aca43650fa194e94194a0b230f698322c100a1e3105d0967c286cb0cef0f9c8342c2e161ed30fe9831ac3c565504a2b2c368cbcca1f39068582c2c3da617d3063585dac7dca1722af32c20042ee216ad06d194e943da60c8b0615835ac11c61e830b91829ac2cd61e6b06e985f4c3fa60cb3044585f2c15d6084b0665831e43da209d10604822943c623b0104028330c8f4a0c95054a8375410062042a3d2c5ab4f74b1f6d2dd2c2ef440856ba585d18211c2e8e5af0a9d2c26cc18d617230591826e415f21fb0a6d2c368c10e60a730b3987b4c2fa60c33063582c2c11d61723059187ce43d067d70af52c5ab412da0a4f0b6f857bc16de42a5056196a96157e16972552c7a34e54b45692952d1ec4185a31c6a152c2c8c18d6166b0f6985f4c2da60c8b0f559d14412ca08050f188d944b3e170a58b568368c9b0a09e504b287d94cc4a096d052785b7c1b5a1fa30af782dbc2d2e53253c3882c8aa64b1771056182afc3d1a7e250f6987c2c1b561fb90bdc87b446a6a612506048ed0418e60d312fd458496109247b122b45f896b5d21ed10bdc8222c1ba60db3363c59896100216ad2ea2963142f5e0c6f36d88330cbf8a17230635825ac3da60c330b69830ac2f5673713e9887ecc3eda2c2d05de8fc1c3d021f410f60829c2bf8b16ad3e629ef143da60c2b39b885a0c3ed97bc5840085dc42d5a0da304d9879ccc38a1f6d0515858acd2620dd30be982a2c2ed671b10471830242c2649c58b6887a2416820a70b0e2c20042ee20da30b418238c16d6176b06e985f4c15161fab05e99c6c43bf20c09161687a042da26c78be62c5ab41b460a730b3985f4c1866162b04759e31645221f6cac62c20042ee20da32cb88238c1ad60b6b0bb5823ac3da60dd30be9830cc13661f0b054582f4c2ce617b90f6882744181271b1067797c12ba8b08010bb88368c2f466a05067785ebc888a099305a198914aa0a0c2b0515858ac12561ed306e985f4c186609b30f8582dcc14e608330bdc87b4413a25d050604589162d5a0c6b053587b4c1ba60c2b044587db413061fb8a222c20042ee216ad0591831ac14d6096b0f698374c186616d30439830ac1656088b0fd987ee42f7209830f68827443eda0c090f40835f42c621e5d0f10831c29b0b177106d194814f00a17a33502833bc2f5e69050f6985b4c10e60d73061585bac626255050535859ac12d60dd30be9830cc1116084b0fd993c14990a17b905f287b443d4a0c08a642c5dc42d5a166504e283024810a71710fd88260c2c921f6d06be85e4a810b080104e897c163d021631233453c16100217710b568368c1b26099305a182f943eda09c504c183024e2e209d12e82c7a042c620c71051082522aa0b16ad0b9182c8c13060b430fb65a4162d5a0da304d985e2c18d6172305918260c1b260b430fb6858ac2fa60a731898971e417c96a05865287d0c41027370a902dd1442bde0b6f055585aac3da60dd32d748222c138a1ed10bdc5e016100216ad06d19c7e43da616d304398322c18560d6b18988238cb2e217af063796ba43f8a55f90fb68330c16461ff904b5834c418661e810fd985b446ca20a70aafcc5dc42d060bbd0b918b53c151236511f3e5c7e62d5a0da304d987c2c2f160aab063585c8c164668f90b41965c43c267589050985ebc18de34f9050187db41456162b06e985f4c19560a73189882f943e4a0a75067e5a3e62ee20da3047182dac2ed61f6b04758374c2fa61fd3061985ccc3c160a8b05e982c2c3fe6167318989a9e4181255790bd79e9e4138a1ed1170082f92aaf3717905f2877e4178a0d310b8c8b88c82f171798f92905e2a2f30983066187db282f31771353c83024f4f2667905f2827e48cd166798bb883224d8f17a79b0f8827142f5d6a79b8d8833bc2f5e09832e3c82f946ca27308ae3cc36e4d8f30ba10538531e6100217710fb885ab41b4608290514858a43c520dc7042b85c3c109e1e01058087eb42cda64e9050487c24c7720b850fc28283c101e5ae92cb896362c773431906d194b64101e1f4d33ec982e4bfb26d390b62834943c4a1df72f5c8238c1ad61ed304998202ca7915eb985d185a4c1026084706238291c2c8e09eb0ef585fac10360bfb044d820ec3e76163b04ed822e4113244b9050795764b5d144b9860087ba4140a09d906d082ac43d1a0aacb05cc5dc42fee767126f89996462620c090f69946a43d8a09b30b95831ac2e460b2306dc87ec412622387043e89392da730da305d197f643e2a09bb06dd82eec13d61deb0bf5828ec2e76084706a3822e4e87208e30b498204cfe321ed3043996ba462620a0f0f749c9a4140a0d43051882c8c12d60c330fd9919a2e873177106b582dac11d61ed306e9830cc18d60a8b0b3982c8c18120d43358457f662ee20da306d29f964a1b20a0eb3ecc368c10720c390fb285fdc3bee17e70f1282c44cbb208e30b499d5a41b4a6e592404557663da67658b2ecc5dc41ad60b6b047587b4c1ba60c330f85831ac151616730bdc82c8c18120ad106a19c6c43f120a0f052d836943dd217eb393454b662ee20da3055c82894eeb208390bfb85f9c99d20da524048283cb1b31ed3063582c8c3e8650d9847182dac11d60dd3061982a2c2ce672e8bbacde964ccb217f7213485dc4174616933f2c87c5413760dbb04f5877ac2e76084706a38204c159a7f190f69821ccb5d2313106048283c3d4a1ee93cf891262fcb37f9906d29b9663da60a0f3b2cc31acacb31f43059159966ece23131196b5e96611ca16652d8c85a4cdf327f990f69831ac1646174305478223c199a0ba3382c9fc641026084704f582fec80b1705986a3877ac2ff640598fe6822b2ff33480926f885fdadf3317710f5682e8c3e2a09bb06dd87eec13d61deb050d85b6c3fb6173b05038211c1a8e0c07040982b34fe321ed30439835cce6e24df106048283c2fee1ee9224c829ac2cd60dd30be98262c3d560825054c8226413b20dd90548825f414060dbd0549822b42c86) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa3904f29bad2b85b080106d187fa4979a3131375a8356412d22de70f928ad7c3e820be50ba082c743f620bbd1c78857e43c6208e318f487df479021691055a85e4a979b08010bb88368c2bc21de106809315419d20d5918f487c94b20208e31d808371417620c78a4e6c20042ee2095105a899952839b08010bb8936d4921a6f4d04a88354416a21f372a6682d5c1b0a1f570b3490b3414c20870a166c26cc3f661ed306199cc3412d65658aa66c368c3d0660d50bdc823943f6209b30fd987b4c18660c2b06b5825ac97c96f4d840099134b69a74513e8687aac2c426850ada6c2004e89a6c4d2d269d53462620a73395885f4c2c42086132685d5361002594d0b1085c849ba20c18aca6c2004dc9a1ed305798dc0410c25db10f40982c42dd16e4d840085b4c11e61e810b74821841ab23d3ead26c20042d5a0a5d1ea2879a416461e810f3582184fe616c4d8693836143c4d744d8f41945549719644d8534859a4fa1a504d0f418260cc1aa5174a826dce341aca5f8d0f699ae32bf1b0d0b06459cc342e721f43059185fe43cd60db13f985ae3615e64b8d85d08dc02e71b08010bb885ab41b46748d04f0877842c020cf1374682c8c2bf21f430f7c9cc343da609b30bc587ec417ca2e430f099a1c2dd1b16ad06d1831ac14d6166b0f698374c2fa60c2b39868302c1316084b0fb685e8c194a0be5050e8f492e91b0801284682c8c18d61e6b0f6987f4c2da609f32c865423610020da30afc87d0c3df2730d0f69826cc2f160c7105f2821843c261e8134e88238ae61b16ad06d1830ac1ad678c4be86c20041ace7451055587aac3da617d30b6987bccb21b1e8104308dc02921b51f5262a914d48caa5e0d0fc282dbabc1b16ad35068c4c410e61ed3063582c8c14ba1f433e625a836100216ad27fa829742bf21f4322068356452e209691e9f8b79c2e821fb0a206c20042d5a0da3359a85a0c143a08e3161c82dac2c420dd30679833a29feb16ad06d182c8c18d60a6b0b3587b4c1ba617d306b582eac10961eab22fa832943e4a08e3375a8284c10ba0a02a2fac368c17ca1e1304719a8d459d20d82a8fac5ab41b461e8304c1981d4c1aa5175207a993d414ba20f90591831ac14d6166b34ea87b4c1ba617d306b587cac109608e30b52953d6a0ea0be4b27ac20042d5a1f6d05158374c19e608e9057485884585d40f5840085ab41aca08e524ba9b5d43da60c6b0591829743eda0a2b0b158374c2fa60cf3053982ba41a023130b6bac20042ee2087304798c4c42bc21de106808b60c3ed149758400991d42ee15175840085dc42d5a0da32ff28238c194a1f430591831ac14d6166b0f698374c2fa6087306158302c3e56084b0fb6883e4a0ea0be53c3a991d612a20b510bdc5e1d6100217711898827843bc26ec8a83ac7b1410f9607586b387cdce8a20b85055587aac135615ef0f6985f4c3fa6087305d9859ac18963131059187be42bf25db585f2836e43f614db58b56820e4147209e504b287d94ceaa6ab5052785b7c10da0b850af79bad4a0e25aa4b75ac200418d6096b0f69830cc11e61fb3376a833a2d56b08010bb885ab41b4655350f4185a0c2c264c55229a9acd416460c6b0535825ac3da60dd3061985b4c10e60d0b0645830ac12e61fb30b9c87db42ff217690f1887a04a7ca0c08b59ac20042d5a0a5d0afc87db418560a2b0f698374c13660cf33d1a554d6d06a5935229ac2e143f0a17aeac9ac20042d5a0da3351a8238c1ad60b6b0f698374c13660c6b067982c8c14ba15f93d1ac33a42c420c70b51ac5ab43e860b230635829ac3da60dd304798342c19160bab0b9c85fe41a620ce904d68360ad06b0da3306a9af5411c65bd50fa182c8c12d60c330fd991f5419f209b90fd851f562f7209d136ea56f56ebaa16acb5eac5ab416d65fe506e99a75419e60b23052e823a2dbab16ad3b6a9d756d3aa0b232a8282974145640b104745a75610020c6b04b587b4c186608f30fd987da4ddab16210b90831c2edab08010bb885ab43ffe1f430591831acc48a1ed3042e85da42cba16d3064585b2c3f9616eb0f4085fe42f2615e105f087bc42e620bcd053a85ad2c1ab0da30f858222c3da60dd30615835ac14d64be4b3aac20042ee2095106a882d443f621f8506d982d5c1ba6088b0bdc57556100217713d2a82a0416a21f372b2a91954170a1f57350297f947501515586d182bcc13e61ed30fe9830ac1ad61e6b25f255956b2e24654b32adc5c48cab1f8505ab5e9561002177138f2822041ace16010680833c43de26be53a2a931563f0a1e26ba2ac5ab4bfca52952cb887a0c1b8a17230635829ac2cd61e6b04b587b4c1ba617d30fe9830cc19160c2b06598222c2c9617cb05758212c3d560ccb0fd9831e4932a09652aca8330cf74955958402826c4b74a20430401821543fa94995add285ab43eda0cc3254a82f9411f20c71102185ab410aa5a9505fe87e741ba95a958b018275473394a9586b287ac4100952958b568368c3ffe08e30fa19a814194a0b230635829ac2cd61e6b04b587b4c1ba617d30fe9830cc1916094b0fe5830ac2dd6088b0f958212c3d560ccb0fd9820142e6279150472827943d620c7904c187db41afa399d0bc98580c196a0bccbc8ac5ab4b02a621504d69045417ca16b9363c504563eca0c7904d8998542ffa177d0faa85f52cc2b1fff0bc982f34942a0a750601528562d5a08030b0e87f52c42b16ad0fff87db41afa399d0bc982f34196a0c030b01830e410f958158b5687ffc13061f6d06be8e6742f26095505e657f962d5a0d6b0bb587b4c2fa60c6b0b1585c8ca2f20b22b5f2c2e141a4d4be5aa828238ae7cb3cc106cd54f96938a0800b1f2c5c8c164655e504719b7963d260b4311b48280aabcb16ad06d18284c2d06587105015a79619de0d8506375c7962d5a0da305c287e14e14a5ea5267285ebc18de1739068582c2c2e161ed30be987f4c18d6176b0f1585c8c16460cc30fa19e31299cb177126d28c4c4eeca1eb90b5c827142e460c090635825ac3da6) (ReplayFast.packedGroup 6 0x179b219e52bf65f0272fd86cd85e6c3f3609eb0bf58286c130e1e070f239d2f2a9fb0a453c7e593f6cf620d3aa27ed7344580178fdad5e915a2b1fb661d0bdc5a3f65b7e1e1aa47edb3a4580170fd84a182072a1fb7e9122b4583f618021ead0efe9fa44b5ba45690bf5824a41a520aed04f68336c2e0e0b3d058c5cdf6a9d20986a9bec7fec8679637d8fb882e8c3e8a08c50f8a5b5f63ee20ba30b26879342cce0b8f0baf8325cd2fb1f2d24bed53a417f5717d8bed917743c4a0b1104ac5f9f62fd617daaf3ec31c484fa0a70a73ec7dc418e20a710568931f484fa08ef0612933a48ad21fa51ff082faa84fb08010bb887b4413a23cf8a63ec5dc43e121e250fa682c4418121f890f188316c3fde1deb06d2836ec3e297fbd8ba685e0c13e96fbd8f0388604b47977bd86e1820b4121967bd840085dc416622eb8addec9ae43d016bbd8f5682e8c3e06088304df87f34131a3dc1288e5b6f63ee20ba30fa282314163e085f0f8a87f34131a73f0a4dec30043ee21f5106688779c146e17b70fe4836343f9a0ad3288e8b7041a197abdac7896af63dd60beb060d827ac2fd60a1b04c38291c120e74bcb65ec261c120e54bcba5ec3634897954bd90c09d4f2c97b1f113b9e512f64302513cbc5ed4a94b1e158bda2b487bac17d609eb0bf582fec2f360a47160090cf2de7b1f110f0d9dcf62f221650ab9ec5fac17d66b3ca39ec2ab4f67b46dd065656cf62fd608bab59ec30042cc20b6104a054cf62f0a08450bd750cf63ee20cad0516858b4ebba1708ba9ec7a8c827a09a2b29ec9204b5ba0bfb0bf5827ac170e0847289ec7a8c9c7a09a2a09ec7ab417460dc30be19b5729c7b1ead05d18210c2f06081d04e18204ab47b1ead0f0382e1c3d4609a30be18c602847b0ccd0b88822b42e6a09b50b285d0f62c6a0874aa1ed9cc48ad1643d8bb8830ac2c561ed30be985e2c14e631311a73580f6afba1f153feec7dc417460d250bc48e3faefbb22c1055655f76174609bb0fdd827ac1436084706038204c159a0aacb1eec7f0c120943dd849591f44bbbb0c3336eec20cc6ca14ddd8f18831c2ebbb50f105d1557762f06174d047a517763ee2179b061d85c243f4a0d9105ec5477618366551040e507762c720b39060b57b76b1e20beb276ec5facb5b976dd8f7293372adbb17b10b72821c28dbb1f713bae82e8ab5bb1f7105d185e6c3ff60a471950832b42e9a1f4d33ae5b3763c5a1708a66ec779489a20d6b147a9827289bb0cad0666881fab1bb1f7105d18281c3c0e09eb0bf582fec2f360a471950832b4eebb0ccd046699d765b421708a3aec368c16c6176306b387cdce8a249d1189858d763d5a0ba30fe182f0cdabb081d05c18204aeabb0c8d0b2f55576191a1ebeb2aec3234157d455d840085ab41b460c95054a8207c12be0cdf06ea9d6742e9608cb066587b4c2fa61fd306b587aac3cd67b70b52ec368c2e460b233a4e87a0c2e863d82be2ec227413455c5d844887e22d8bb16ad06d18340c16060d22b22ec7ab43f861ea30bae82412d0bb3cc10f755217610261f8304bc54176192216cd0fc45017617460d9b0fcd827ac14360bfb0f23832b4155a0a2d18b056e76127a20feb5cec2e8c17760a473b9454e761b520c250f3c50e76184a0da90b3c576767b420cacb6cec5a4c11c54d9dbe2882c5aeb3b174b046587b4c2fa60d6b0f55913442c05499d8bf587fec1559519d85a68295419e9419d8f569ea7417455e9d8f5682e8c134616a306ae87c0c10a61e22bd4ec5c0c3e0616a2b54ec20d42f694a9d8b1683194a53b5c51045658a7614fa081ca14ec5a34191a1776ae4ec273c184a166ea64ec230ce619749d8b56962742e460b2304c18e442b13b709d0b565a2762d5a5505384ec2f7413ba1f6cb04edeab42f2d409d8f8885c4416495f1d84008f9f418e259f104e89c342ce3b0bfb055651c76145a09fd043a56c762d5a0da33a8e8238c1ad6176b0f6985f4c18d6162b2c3882c8aea3b16ad06d1835f43d261f6d2b0e82c8ad23b0da30615835ac97c9511d8fe687a341959411d8f56877f4103a0b3d0503827ac160d561d9208830aacc3b177106d182d143e715a1d8b5687ecc76620c330bce825ac1645421d8612933a2f83b226f0501570762d5a0da304d982ecc3f661ed30be9830cc18561eab04b59b7941645501d840085ab41b465d55363682a9c13ae0cdf0b8085eb414da4eed047282794626208730639829cc2ce61ed306e985f4c18660c6b067982c2c11d617230591907b43e8608e30f4187e1418dd41edb4f285ba43e7253f11dbf53bb6adda0b85067755bb61b46566d207685c8c18d60a6b0b3587b4c1ba617d30479835ac3e56084b0f5587fa419d21f850f92831bc17ca3b010f628238c3efa087d0501503b63fd20da30fc2831bc3d06616d0f92995b416460c6b0535859ac3da60dd30be9835ac3e56084b0f558238c17ca1f7d283a8280acadb0da30fa1857e411c60d6b0f69826cc2f165db4b0b6c368c19d26eb5067982c8c1ba61f431814559b61b460839051c833a4dd6a0cf30fc285c8c16460dd3063787d0c16d63ee4b636c5ab4839a17230635829ac2cd6096b0f698374c2fa60c330b6982ccc10e608f30ef98342c3d9609cb0615835ac2dd6088b069587cac10961eab0fd9996b41ace1f3704369d14462620839051c9bad2cb5b74ad39569eab43e7271ad35f2986b2e35b0839051c9a752c35b08012356914d4d3aa717106ac8274456be16210f4051ab6b49a754cbd56c20042ee2095106a887ec2e55b08e52e56925d43eae0d8505ab572b63e7231310fdc9b132e95b16ad24e6928b4135a085d052e859742ed2612d05019acb411ca313105e385a9c98aa08c7063c87ac42cea080d255285e9ad65b08010bb88368c8a5a1e81231685d043f6216f90f1882f94181209131ea0514b61b464c5538968238c194a54f4b896cec043ef25970b096c27943eca762d262a87ee419f24668bb16c20043d0236512316c5dc47cfa0c710b6888592945b16ad0fb6970b41072))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x780322b4588ce10020c59066087e62b867098d1c205b0ce79220be4a619c7dc4c97a1e1b048d827ac3bd61fdb05ed859642fca1e253ab88276280670daf325e828babfa709232ac19868ccfa6098532a959f4e2d5a76d306b682db4120608e70b5b8353c12fe09ff362e87bdc8ad20c6b04b58f9f417d61ed3061985fac2da608730fd98291c62620c71160099ef4b5ba4ed38f4687afaeda708010fb885ab417466ea32aa983254152a0aa704eb87c3c1abe0adf0aef824042f5a097705ea915a42e961f4b066587bac17d61ed306e987f4c13d617eb0439832cc175617b30f3582fec2f360a471898829c42e462c0106e88360c3e120c130b848204c3c5a5271062f5554edca665538b7b827dc11ee087722b487bac17d60b7704f585fac169a749337815b94e3d5a0ba334299464c3bda0abd0b5e87af4137a08b722b487bac17d6093f04f585fac169a097b0b9a885842e220c3922ee964043d5d68538fb882e8c2c9a1e4d0633878dc171e0c7f0b04825bc8ad21f850f75857ac13d61deb05fd8226c3e76172d045687a34182a08bf05589de8cab257593b3de831c2ab270b23283894e8c1a861eef041c834143dd20caea8c9d8a4c149e1eff22b487bac17d609eb0bf58786c10b6097b05fd85e6c148e2c012d6e92e0c3c7d6293ae319224cc6260bc706739324eccc64568ba49c786c10b6097b05fd85e6c148e2c0139c15224e1002177104a88354418ae1eb72b6e915a413661fb33c0187b4c18661e8d04b5830dc2e460b230ba193272c62756e3041c830e413ca49e3280985c8c16460a833e09915a43dd61feb3c01827ac10360afb067d82d34ebc61e8d0ba18230c3cea730d0f69826cc2e960c710538877d415a20bd50bca87bd2f8270c010f56824a416521729060782fdc3f0a539d061287c4416767e7d0b2c5404e18d6096b1f3e87b4c18660ad10b69821cc3f660c7133de830043d5a75e322b485ca4181e168f05fb87e14873a1e8d304182ceaebc71eeb3c01827ac3d1a1e1b0f97992f41b9d49e38f5682e8c2fda1703064187dbc145e45690fc291544a73956e38fb887ab4174677630bf685c0c19061f6f22b482d343f0a1eeb05f5827ac2fd6093b05fd85e6c91c609790b0a828946bb548e38fb882b4410623e7d0b8494e8c137e1e8d061685cb2eec70c010f569998c8ad209290b948303c3f0a5563060a858544dee1e790b3c82a0c15a23e7d0b915558e9cc60c6b04b58f9f43da60c330b69821cc3f6660fd1898831c43d1a67bd0b475398ea746168f0f46983f2ccc71eeb05f59e00c13d617eb0f0d8216c12f60bfb0bcd8291cd7055c638feb8323c167e0da70b37915a43f0a1eeb05f5827ac2fd609bb05238b004b5ba1e8d041f9968c9f4753a33bd1c31ac12d63e7d0f69830cc2da608730fd999ef4670953a38b9182c8c2e8608c33e628b86462623ab906ac8ad7acb470839061c827942e5e5c9d3cd887c541b4a0aeeb0d1c2a14fb867aa33d919ba8e1052098f06278253c3f6e48fd32fe5ea8e100217710b5683254152a0aa704eb87c3c1abe0adf0aef825dc17aa45690ba58332c17d61ed30fe985fac10e617b305238c4c418e20a71160087b44b5ba0c090f46824c42cbd7b23ba918293c8ad21eeb04f58786c3c7e45c3041c830e42d5e64bd04175d48e8b860839061c82794ef86562320919d08c178e0a2737118209a82470877063b829dcdc4745690f75827acde795623862b878dc116e1eb7304e915a413661fb33c0187b4c18661e8d0615825ace93a0c36ba11c368cd50669030b91954143d0608e3348e85dac11d61ed30be9830cc13660bd30b39979f2ef870b770feb8323c167e0da7051f824fcd5064569352e820fc3d1a52a4bee1c5ab41ada0b6d047385adcd8ba6a830f7b5170e100216ad2761820a41852098f06278253c3f6e4569263c913f417d54ec38b568368ca186096d06b387cdc1b5a086d0fd18298ce8a20af723ae82aac2d561eab354187b4c1ba617d30b9182c8c2da617ab05d582eccd32150c3b321915a43dd615eb04f5877ac12f60bfb0bbd9c60cd6860d5f056f9d10ad6871f7105d19150ce886164d0f268319c3c6e08f70b969aa0c3d1a6a5d045f5150e3d5a0ba3055e85af43d7a0b67045b85bdc169a6a830b9a9a97418a216bf0fe6821d2cc870bc7062b87c3c10ee6a830b9187a0c13065b1d2121cb8647a8a245d1a228b8c484f974438f7582fac13d617eb0f0d8216c12f60bfb0bcd8291cb7060ce70f5b8577c13ee0b4d35419a974137e1e8d0fe685cb2b7076f0335c1cb00497070b4d39c1c22b4a7071f710b1685c242e22165120a8826d42eea60d0aac1c22342d1a429d0b7b827dc11ee087739525c60e3fae0c5f064782cfc1b4e0a3f049f833848ad20b773f4887a34107e6a5d3541c31ac12d659f10f69830cc199216d30fd997c72d9071f4d1a205320e3f366af1050d8791c580144838fb882e8c2f361ffb17c0859343c9a0b2cb041c5facde0540838ffd8291c58027cf0b781c291cee054f03a8ee82502ee072c012ffe55c0e3dd60beb04f585fac17f66b038bcd8a1029607204106565cc0e16f6177b04f5877ac17f60c473e785b40e8c6209a2a681c7f6c107609eb0ef582fec17360c47239e5a40e1856162b049587b4c2fa60c3304d9829cc10665e7ca701c7dc42f361ffb226e82ab28c070ba304d187a8c2f065550a501c2d34efba74bca901c2d34933a0b86a101c2e8c11a6175304095b00e3e6a640304bd8b6fc580164038556887043e69780385f58c71c2fd6179b052391b74654160038f69822ac19f97ffd8fe1918c2bffb179b0ffd8291cf67a32a0abfec2614107a455ca3fec2e3412ed7bfdb5fe83002b7fb09c3040e5aff61ac208e104a05cff62fd65a3ca9fec36a4184a69fca1fec2fec13d6167b05bd9aa729bfb4cd105d15d7f6ebba3760aafec5e6ca6f965fd840085ab418524c790ba75a7f63dd20da50f8a826ec177609eb0bf58281c19b62440a77ec3634a1f976fdb59e95bf63dd60beb04f585fac17f6) (ReplayFast.packedGroup 6 0x991043a5f66ecb360db70bdb93e8c146e559b85a69726acb37799b05a694a6af3370c010fb882e8c3e9e17ff04098211c188e0a470f23827ac3bd617eb050d8786c12b60beb0fcd82504132216a1368d54a6e9f464c9b05a785a3cb9371e8d0fe68eb0299370c010f5682e8cbe361f030441826fc3d1a1fcd0b9682fec13d61eeb04fd9d9cabe370c010fb882e8c1026666304238311c3c8e094104f5877ac143609910b508786c12b61f9b368dc59442e227150ba8dc3004123e0837059f8297c147e173f05d3824fc58024fa306238591c107e1deb040d87f342ef61e7b2ac59662af4371ead05d1967ac2bda1ded055e85af43d7a0be30bf187d9c156e093f2ff583004169a0d8d055682fec13d61eeb05bd82504132209a10fda57fae18021f710eff82d349f4616bf0f4682ab49c060bfb0bfd85fac13d61deb05f58366c16f60d7b04a085cd42e2217090f48830b410e959eb860087dc4f9d617e10ff083424161216e70b288786c163609eb040d8211c100e0ba721758279c169a0aad0f4693e8c3f4d42eb86c69f3c2f9d751cb047283324626208730639829cc2ce61ed306e985f4c186609b30f8582aac18d616b30585858ac11d673cb3cb5955ace0960c010fb8979ac148216410484836dc86d70a4506c69020c2fd61e073ab5c2e1c9405556b842f87f7c2f6e7faabcb5c5ab41b46172305918edfcabca08e305a19f9ae75721f6caf35c30043d5a7fab0f4a826541b2a0b950ff685d7c17be1781067682d34a0d60d8d05228bc84bffa7a73052185fac2ff61f1b0f7d877ac19ea0d7b3068830c2a0d71fdf27a894e8cf5157fab86009faacaf560b812fe987d3aaf571f7105d192eac2c9a1e4d35d5d25f411594bab85a6966aca46663aba2b487bac17d609eb0bf58786c10b6097b05fd85e6c148e7382acd5c5ffca7463b7f04df836bca23a179120595faae3d5a77cb2b5585fb4ed570b4d333955aae18021f710f5691f2c12520d29059485ca417020aed04f682d341b1a248105229340cbffa6af1398182fec2ff60807060385fac13d61deb040d8286c19360cdb059d823ec3df61dfb05c385aec190e0847062d82f6c1af6088706a382c6c3f760b1934b9978ac2ca217110b84858b4cee63e65051895b7415a209d106079f8ae14860d78af15c7dc417220c510b849e0ac2bea1fcd36f985f942cb21f8905fb82b4410620871060787cc419520c790bbc82a0c14ca0dc30b515e0ae2d1e1e753779859643f120bf70568820c410e20c0f0b98832a4b1f977cb86c69b5f2af9758dd10c0950f28f970b4d06c689204fd6643b320595cf2e123e0837064782cfc14be0a3f060093bf42e7e53a31dbf820fc2e5e1e8d295285e448f160940a8e5c30043ee2754b0520859042ea21f5106688782412120db7041b97d2c3d5a0ba305a683634490232a105fd85fac13d61efb0f0382e1c108e0af5271e8210c2f06081d0409828b415fa6ba50ff29280abe971ead0bdb9d08cfa661757051b82d343f9a511d0f4682fec2ff609eb0ef5827ec140e16fb1f889c3f415e9754b860087dc41746564b0b2687934129a0b8f0baf822b417f609eb0f7582dec1282099104d085ed2ac970c010fb882e8cdf1608c5056282c3c2c3e091f38258217cfa660b1f288e82fec13d61eeb0fed8250413221ea104ec8bcfc125d704b86c689204180e0a1b0fdd82914c6f96f8bb4c58323c167e0a5f277e9ae2a8f171fcd288e8335487f96b8b86009162c3f9a511d0f4682fecfd2209eb04a0859ec16f6558b84c882684d539458b8b9f9f4cc107d598bafe985cfad3170c010f5698c2c3d2a099506ca82e5417be1781067692a2c3fbe4f513e999ea2e2f221e5f0f4699c2a95171dfd05a68363449026f030bfd85fac3bd61efb06bd8221c11ea0b35069a85e0c3e221e7ca445c59443c36091b04f5877ac1b360b7b0423835ec2f6a46dd059a59c2ef4e66f03398195ccc2fd617b5064d858b4b3a1630b860087ab4fce60929069482ca42e520b4f05c082bb413da590b85a6905cc1b1a0aad37819340cd5e2730305fd85fec100e0c070bf5827ac3bd6081b050d8326c19b608bb053d823ec3df61dfb06438211c18b60bdb06bd8221c1a8e0b1b0fdd87dc4148a0b1934b987fdca9e60b91062885c243e1261f30fe69b7cc2e4a17e50b2c87e2417ee0ad10418829c4181e0bb30f629b0cadbe71dfd0f8a92b44c07a1e250692832c41b861e7d35d287c343d6a1734b0f9c5a3c3cea43dd2b799bbce2fca7fdd05169abcaade716590fc482fdc15a27b1139185abce3ee21dfd0f8a878941a4a0d890f3e82bd42e6a1f2306da9ae92a9e71f7105d1877f42ca217110b84858b4cee63e6521b987c94cae6160f056a8581418ea1f930afe59dce17461dfd0bf283194102615fd0bc1821d43c6a0a92a1b9c7dc414620d49063887c54176616c53619595ce2e4a1f251f32822c42c1d69738bc8827642ca217e50b8891fc282e777330fa75f9ce80e60b4d33399dccc2ffd767384a085a841619667386c6925f415597a738fb882ab4d5e24b02a539c7dc417461eeb05f5827ac2fd61e1b0bcd87b6c148e1651325e85c441132170922ee858b413fa529ca839c27643e220898a039c2d34876654e933d95bece3e1a0c750fc987d742bf967b38fb88786c17f61651045685c442c5a170931d9d55a42f3543b3860082644172209412c9987bac17d678033330827ac2fd61e1b042d825ec17f6179b052394e0afd670c010fb887ab43bfa0b4d06c69e00cb1ba0aad35789cc0c12820bfb0403826442d4209a104f58206c190e0b1b0b2885c442e123e650b1687f9418ca0c75329e825742bf940b3860082fecae6609eb0b5089502ee677423318955cce3ee20bfb0403827ac10360d9b058d859442e2217090fd28f992fa6753a32e99c31ac12d63e7d0f69830cc2da608730fd99d64ab2671f710f7582fac13d617eb0f0d825ec17f6179b2b1985c229c6709bf04c690672ac6717110666983442ca209b504565a8ce3e224c33144085942a467)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x77a7223387e343fbe17ff0fa7877fcc8cf0b3930a35119e18021ead3fd390d1c132a0d950f6f82f7cab8d40678f1c9a5caff4f57030fb857e9e833a17feb7d3d4d1c130d4fa7bc019acf2ef4f1f712dd382e8acf4f1f7105d19f69cb74f1f45046282c3c2c3e085f31d3c2ce4874f0a4526745f69ea78e75a731c3836342bed75a7aa538779489a20d6b0bb5823ac3da617d30619826cc17a616730f569da9c3bda497d12405da9e914e0c010f56824a42e520b4f043b87d3cde060c710538909f42fd60ad1060782cec108a7e2aaa53c2ce4f14d64a79c608a044594178a78f569fc9c3bda48a78fb8915a417d6497d0bf59ac0afe4f0c010f5692f1c12520d29059485ca4169e0b810576827b410ee1f4f26819320cf4e6467b0bfd8201c3bd6081b05ed82c6c148a69730ffb85ab43ffe590b06b282394199231310564821cc18e616731da0990f43da60dd30619824cc10160a4b0ba582f2c19d61e0b0475858441a9a48270f8882fdcef8e1f6d042a85d5417a948278fb885ab42ca20a9105c885c24d78e0bf72d189df1e2d5a0da30bde829646c2a091d17275af1e3c4a1658a5e3d48cced5617fea9e3c30043d5a099506ca87b7c17be0d7731c39571ec5761f7126419cc0c2e120b910b1685ed2e38f0c010f568248c16a6504706709531cc58e5cc704ca836541bae1edf05ef85e041aee4f510f1c9bf6ac58f63870b7b82ce4d28d5cc7859c9331ad98f74c73d395331e3cc25fd2ba63c5e44fa0d54c784008300415ae0b0f0b0f879dc9f46467b2d6d82c7c3d021e390bc89447418420bfb0403827ac10361eeb058d9611ad68f0b4d25a3c2ab417f6534784f587bacd679434798909acf2fa8f0c010f5687a541b2a0b950676834d4166a08f50f888a042d28f3121242382e34a28f0d773abd5851e3ee26b3d04b8879c43dd60beb04f585fac3c36085b05fd85e6c148e5c4705c8831442e120ccd29dd87e22b88f1f7105d1859442e221709254e96542888f0bb70fc685e5ab08f09413423c34442ca1484785c6827dae08f0b8d0fcb5411ebf0e16ad04198f514c7a15f878b5685b4c10661ed3061982aac18d6092b059185c8cabca0a1d1c9c54e1e171a1676b1c3c5ac4e30e1e450b6b8343c183e171f054f8367c1672757b0f0f5661e3c5e7851165e8da32e30f7a87052b8243c3d1e098f06278793c129e70f106c685d3c16a665fcbd43c5ab41b4667070f36825b41ace1f3706d6821b43f460a632a43836342bfd548785a991d74e8a20aab0b5587aac3da60dd30be985b4c2f560bab05d9859ac6ca20b2334c885c8ace0f5507056382f1c3e4e16a7063382d9c19ce4e7b06d350c1e2f227dbabe83c201c8166081b06889d41e16361650aa83c5ab41b464a0706b68258c2d6e51073883c363417fd510785a99b1747c8a0c6b04b58f9f43da60c330b69821cc3f663131063899ef49da54a0786c69101c109a093706c787c7c16be087f0f3f9501ae80f605104575501e1672757b061f5101ee7f64007280397fec3e1e0a1f2afd5401e18ae0ad72afd5001e3e9e085f2afd57fee16a64dfb343d93e8cc2f61e8d051b826fc3cbe168f058f929eae7f708b7056f877fc16a64dfb27d187a342d7d4dfb9b2895ec4b8f555fba87d87e8418c244fb3f7d8225417ae0d5f0aef82ce4eaf60c5ebf7dc20043d0216d305e9820cc3da617d30619831ac2ed6092b2268933ec3fbe17b70bff85dfc1672757b0b9f533ee2d5a57b11ea29f9ac2e4544fb8f288375c3c6e1eb7059c9d5ec3fad50fb84009a1ec96f60a810f288375c3c6e1eb705db9db74747a095705a6878e4c7554b7baabd8225417ae0d5f0aef85f7c16a6447b3c989d5ee169a63aaaabdd19ececf6417b27d1985ec3d1a0a3704df8797c94f5617b8f46822fa82f71fdf0bdb85ffc2efe4e7b85a69a9eaecf70b5326dd87a341b7d467b8400828041a8244bab53dc2ce4c7554a7b85a993e8c88f64c930f1c87a343e5d5c7b8b698f5143da62e1906359e1ec2e45447b86ac96402f0f716ad04d68eae2d0f70c5f0b9f87f5c16a64fa30f46820faff770a1d050157eee3dd20da50b0253eee10021e8106a09e86acf77081d0ef498f72f7771fa90621835e2d7771deb06c352eee71220c7d0f9a54eee3ee20ccd06c490542fb7745690bb0902cc94e54dbb8ef2913441ad6176b047587b4c2fa60c3304d982f4c522216733ac9506ee13b220a13b5d57aee162a2c01347e85942ed771f710f0d826ec17f616510f8a82ab4195a0b89202e8d102c5771711193050aeeb2020caebe5dc30ac2c561ed30be9826cc14e6285cb25dc2d4cb20144bb840085dc42d5a16d53d6d8794c16a60b6506728779489a20d6b05b585dac3ed608eb0f698374c2fa61fd30619826cc1016174b0f058352c17a6162b0ff9859cc14e20c710568827442d8216d1046087b04cf7a0c090fea82f5410920c490f18829d43ffa1e550faa914d414b249bd0b2e82ce46a026dbd2f6d910ec13ce1fdf0bbf87d3c2c5e4e7d05d7510ee18021ead35de9df2c9fb60d9504d387b7c2f020b2f06c69bf6e2f22670aa7edc300497b608410fb38309c2c4e092729fe82c9a97b70c010fb882d341b1a0aad05fd85fec100e09eb0ef58206c3dd60d9b062d82c6c2e1217110b2887e2415421e2505fb82502bdb70c8f059f8297c147e0ba7049f93bf42e7d7adb859c92b6ab5b7085f2c80824ba95b70c010fb887ab417467a1b060a8345415a61f5306699d46ceab60cc5065387b5c161e161f0bcf8217c9f460b1f05a687a343f9a172d05fd827ac3dd6173b05bd827ec2d0e094104c88335418ea16a10f50828143e1a1f5d0b115d56e18021f7105d19f96cccb617e10ff082c243ece16e70b289a3f410257e5b8baf87b7c17be1fdf27d19566c3cbd665b860087dc41746705b3ecd859343c9a094d069b82e3c2efe4fa3045f87a342e5a0bfb04f587bac16f6094104c8833542f69705b860087ab417461ded0b5e87af4156e1dff27d185afc169a1e8d0fe685cb417f609eb0f7582dec1282) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xad33aa790d3c2fd60bbb05239bd3c999e1e3d062187ea4f776093b069d827ac3bd6173b06c39e3dc15460bc30602915c2999f1ead040e8281c2c0e09eb0ef5824ec3e7640cf0f0287c542c4a71d0a067c2e8c2fca17a5242e5bd3e17461de90fe1828f4120a173b04f587d6c130e0b19055187e0c14f25150a1a7c7ab4167608bb0f039eeeccf75754f8f569020c2fd608bb0f0382e1cc8ba218136815c53eb49e0ca705878587cf49e085f0569915a43dd609eb04dd82ce4c6f97a4f84c29c942b49f1ead05d192e3c2bda1ded055e85af43d7a0be30fb385bb4889e1dff04c292942889f0ad3059c915a43cc21eeb0af582fac13d61deb0bf58786c12f60bfb063d9ee3c2d7e098d27015ee3e2bea0ad5211e8b0ea971f1ead05d19e23c17da17ed0b8187c0c190615e30b7387bb4c91e0ad33a47827dc3e0a0c850bf787dbc8ad21e610f75857ac17d609eb0ef585fac12760987044d87cec18f6177b054385e6c9c660aa32fdd857d41a321e1932fb5d23e3f1a6fa720ce5923e2ffe098531285e23efa1e0ad30fa98334c811e1fdf04c29f142811f0c010fb882e8cc61e0813052385fac17d66b0f0bf087f84bd756b0f8670915a410ee09850fa758c3e2efe098535285f43e3ee20ba33c87859343c9a166705c785d7cd755790f86709383c10ee0d7704e382ce4dc1d610f860085a848c1e5b3d2ca85b83ea28e48a6a707c26143e0a0c85059c9a83a8c1f0c010b5087a841a096a0fa67b92bdcde067803268185fac19360cdb059d822ec14f60b8726419cc0cf4e60bfb0403827ac10360c87042382c6c8dee4ff70fa79229a9fef0c010f5682e8c8ad20929069482ca42e520b8104f68303c2c1e0b192033997dc104616a30b0287e0cc2a165f78fb8877f415aa5ef70b8482e941722162d0b02831d4178615fcaf7bc7dc414120a250558879e43e460904a37bc30043d5a099506ca9571a95ef0c010fb882104188217e10ff08279cb66e1650a67bd53dc1b1a1fdeaa7bd03dceaf644f786c687d3af1ef090505028228c194617e5058c993f43cf140f786c68279afeef1ee1056382f1c3e4e16a7063382d9c19ce4e7704c293bf43dcd4b77b0a393e9ae6ef1771253b87b842fe21ff1056382f1c3e4e16a7063382d9c19ce5e770fec820e418720a270413985de2f221f112f5d9f6eabcef0ba13b3b939de19c21ec6bb3bc5ac4a46671870f2982c5415a64cc70f73529de18021f71329b9ab5c148216410f2885d443ea208d1066887824121216d7049b82adc1b6e09812adb8794c182a0d15058a82b4c3ea60cd3160085edc108e09eb049d94edc1742755b395b54ede187209e50f2b83384873a1f970bab82e84e84555b7a1b585edc16a674b7059c92adc19c21f97215b87ab49f460a37204182d343f9a17eb0f7d877ec3c0e0cf51f888315410394ab7a95b9cade19c21f96a95bcd944a08e42b7841c830e41aae1e570f889d4dae96f0ba1059c91cdc10720c3904f28355c3cae17910f888594412361deb069d833843f2e74230bab87e1487394737b1c39c11af66f164505b856cde3c360d1b058d827ac2fd6081b05038211c170e080710c09dcc2ea6f1791231b85942ca6f0c010fb882104188217e10ff08204418220d09058485b1c114e0a670fb385b9cbd760b39291b518de3c360b1b04f58206c108e08073e78548de2ca21e1b048d8346c163609eb0ef585fac10360b7b05038211c17b60d7b05c38201cc3ae0c27061c90f5c2c4e47d72deb8279c16a6590129eb51f5ed7ae09e72debc2914e9796bd785a99411c6ca253d784e382e34f9e143d785d182e8419c209c7233d9f3c48e3a08130466822b43f9a0d8d0fd38279cecf64fa2b0ebc7ab4174666d704099eb5c103a0a2d057e821d2cdaf08cd0b3e85cd2f5af0a7d05d487962d5af0c010f569b25c3fb20839061c827942bca50d70f4a826541b2a161f0baf87b7c17be0b2f1fb085e44911550d7860087ab492ae0929069482ca41a1e0b0f06c782e3c1b021ff705fb87c4417420ce1266387d3c15a66a332619836441b3609eb0b8d8376c2cb26bc72cabc309418624bdaa4abc7ab417464997332b82af42d7a09bd0bf19395e3d5e0c2f2ab49c5f2ccaf1f7105d182e8480ae1e450fa282b1415ae1f1f0567915a419c21f110f75879dc13d60ddb04dd859641b520919043798df4e8460ad3042f5015e8ad20ce10f7582fac13d617eb0f0d8291c80662c0136cb90e5cc97a1e2f04579331c175d439785e78333c998e162eb6cbc2914b5794d978b69820cc3da60c330635824ac2e46689d1f725265e3ee20ba30b2687934129a0a7f06bf832bc2f9e1f110f5685e442ca21e1b048d827ac3bd60b7b0503835ec10ea17350f7e98a72d92f1f7105d19545c109a164d0f2687f8c3c6e0b8f0b8f85d7c15c61ee335d58794c182a0b15056985dfc17426b170b969a9449f46617ab58bc2fec100e09eb040d87bac16366b3d047b90aeceab6179134235545e180217710fb88368cd7ce08090f22825141a8a0b450ba28335c1a1e0c1f054f8367c15e209f106318798c174247e70b3b99f9c3ca60c15058a82b4c58021f9f04238311c148e1e472cc3827ac3bd617eb050d85e443c36095b05f587e6c2ca20d110b888250469c21708b3f3d8e1c914d47e78b589acf4a70e7802b5f3da59c3ca60c15058a82b4c3ea60cd305d082e8cb9ce69e7062b82b5c1bae08b70f5b973a2d3cf7ae705878587c10be0ce122b4879dc3dd64fa304f582c7c17f61fcd0f468b102f5cf72e706709f96c1aed4ae786709331ae5cf0ce121739331c3bfd42e7a6639f39e2ec2799aae73c58dc1b1e1f1f05af821fc3cfe2a0105bf8211c188e0a470f23827ac3bd617eb050d8786c12b60beb0fcd87dc4c6ce6b3d0b1687ddc2e1274070b8885e44bd756367860087dc4d67a1f773a0385e442ca20d110b88825042e1216a10fa45a59e9cce0d8f0f8f82d7c10fe1e7f291998e1cc8ce1f76a733c2e84e38e5267062b82b5c1bae08b70f5b948ccc70e4446a933d9e9c2d62) (ReplayFast.packedGroup 6 0x50472bbf8305cb5ba17eb05f5822ec1282d2011898821cc14e616730f6985f4c18660aab06d5831ac2c5608eb0b9182c8cabca08e3344e87a4cf839d2018b568368ce8460a7106388285c2da20a317400821cc14e616730f6985f4c18660aab06d5831ac2c5608eb0b9182c8cabca08e31a9a87a4cff75e8018bb887dc4cf7a0c090f8b821243c62161706d282fa41a0a0c2320ee9dd44c07a1708a7ffc2c5c100216ad06d182e5c16a6447b28238305c3d020c212bbf927fc626208730539859cc3da617d3061982aac18d6162b047598f9293ff0c013a11829c418e20a170568828c416620d310f8b8585ca54a0da504a0907742f521ee92a7f830ac3da60c6b0b9182c8c15060d431adf83412a9ff16ad0f5696b742fd60cdb045d8781c16320d052f3f835741a86411d05918307460ba1f6cabbfc26cc3f665a1d0f69830cc12d617232e0e9cc32a6ff0b172afe85fac3c0e0b873d179d2f29aff597f0b8b5d5feb5ba0a430bf5915fe3c0e0b871dc0565feb1ba6f030bf59d5aae2ff74b1058c545fece521f14b0bfc5e448375417f8622829142bed5e7fadce87ab2dcff0aad273fc32b42e9a4350ab3fc2f4c4d8277cea33fc7ef4db397a7f85f585facebfa37610432903c2a4ff0da30fff85b54ed7e090304b18358c11ce0ae70b5b826dc1a9e0b9f0eef825fc13fe0cff0fe49c6fc160a77bf2f5f82614e20d77bfbcdf916fc130a1f0505ff82fbcd77f45690f7582fac183609eb0bf58286c130e0a470483886041346635d0f51516feedfa1ef6bcdfc2b4c17fe0985067087bdae37f48fd2a7e82ffcdd7e51072f5fc2e343ded6ebfab7e915a29d7f0ad32a7e5dafe2d5a0da30fff980fc2e7a1f3d045e832f416c6176306b385d9c3e6e0cb7052785a7c2dbe0c7f0f7f836b410da1fa3053187dfc3f92773f0fec820e4187216af0417985dc3c7d773fa51f994c42d5e413f058287b942eca74510b558374c3ee60c0b067082bdc130a16850f82832142bfe15ef05b782b4c1b4a513f210e820baa27f1f99311987aa2827f663f0aff9521c15ee503f3b1fcb004ae7a0a46b31fc2b4c19c20af73d439b31c3c7d4a3f86ac9f0fc3ca60b532a7e857faf87f7451055587b4c11e6160b067082bdc6cf21e650b4287c1419b26c510574540fe96ee1e3eb01fc7ffca15e08ff057f8799c12ce0b370b9b87e3c113e0c9f046f82efc2f7e6aaf059c9477ac7bf6a8327e785c8c6262787b0f418b864b63a2e30b2efc30043d5a1fa90bd493c0ad3bf1efd0bae85f62e3bf63b334575477e3ee21ead05d187ffc1742163f30b782abcd03e599f0670879842ec24569067b87bac2bd60beb0ff58306c923e09eb0ef585fac10360a1b052285c6c16b61f5b065d826ec12f60afb0f838261c2eb60c7b0bbd82a1c3e8e179b0523833ec120e68af2101886043e2a659f31cf9b97c1546089304099257c103a0afd0b29834b42e1217112a0f5257e3ee21ead064e87a7418860b25204e94e7adcbf1f7105d1877f41146425f0be18370c181a0a0d0afe8204c18ea0d2516805097e3d5a0ba30f3a9417c10260c930b128349418621ef5062a8207410d20add058c5417e3ee21ead05d182f0c13861f9304298207415aa17e9062a831d416320c510b4e8dc84a73f17890f9a58e7e3d5a0ba30f518268c1126635d04099707cb7f9659f8f88878946e41799f8fe082de2b33f17e50ff282054182a1f710f5687ffc19c21e610bb0915a419ee1eeb0af582fac183609eb0ef585fac1436085b05ad87d6c12f61f0704c38251c2eb61ebb0bbd82a1c2f360a4704839247c4302791f062887c442e221709063285d24d73a731f040e9347c3f060aa30fae8337418e9731f8f56877f411da0b83063e857f4e87a76d0a68fc7ab4103a0869058c85b744921791f8fb88dc841412511ea48fc7ffcc97616fea88fc7ab4174621813d0f8204c14ca1ecd25dd820742f061fc305515e87e17460ce30bd28314c3d460aa32e0f9507c3eea505cae0fc7ab411da099d0bf482c62a83f1dfd0f3e82dd41aea1f34ac0fc290c1545681f8f5682e8c3ffe0b052f7785f94182a0ce1067b82614190a1f050b7f835bc13de1e610bb0915a4174a17a530d887bac17d60c1b0b88827ac2fd60a1b04bd8261c128e0a4704838204c43021f830f6682a8c97767a30af77dd3bc14a20c510fff833848ad20cf70f7582fac130a0c8504f585fac2dfe0d6f04dd8291c6e4242033d285d3be3ee21ead05d187ffc19c24569067b87bac2bd60beb060d82614190a1f0504f5877ac2fd60a1b0b7f835bc13de1e1b04dd8261c3e8e179b05238241cd15e420310c0859443e2a17110b1285c2410260bc306968594c15460afd2318585be3ffe0ce122b4833dc3dd615eb05f587fac183609eb0ef585fac10360a1b0f0d824ec13760d07041d85e6c3db60a470f1d8241cd15e706f0ff285864ee7a0c5128395c1be3ee21ead05d187ffcc97a08992f579dcf418a21711241785c248bba0cb90fd2825f413b21e190af482864103a0c1d04fe8204c18fa51af0f298585484060b130f3c85bfc84860d6ea8d7c2e8c3e2a0893062a83672bd5f1fff04c2832143e0a16ff06b7827bc8406765124175aabe3ffe1fd9041c830e4155e1fcf22b487bac17d6163f04f585fac3e221e1b0bcd9dcf4d15f1f7104e485b242e1150af8fe495f3c106e0c3f06d38297c167e1fd706478247c127e0a3f0f0f82e9cf05e0b050f0a83454148a173f05a99c4bc13ca0c450fc282e1416ee166f057793f3cbfca77ceb897d411c17425e2f359e835c4adf95e2f860082ddca1f6447b201793eecadfa5c2ebd17c7dc4108e1e4704f58286c17f61f9b06569b20c15595c2f86108201c2e5e0941040d85e4417827506bc17c2ce4e05e0ad33c7e520be1b4a58d0b817c5cfc16a6602f85d092b9a805f16b11b28957ec9f4629c0a7e7cd944e84577cfa6cb8368aaf9f0c010fb89cddc160a714f0520859042ea21f5104688782412120ab706db82ce417460ce10fcb826143e0a0c850bdb8235c2eae)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x92d7a30679863ffe52510fff82a34197ef661b7dead9862fd6926122b46598618021f710f0d8216c2ca20b9104c8b8983b4c31fff0b8a82f24d15e0cf70bcd82a342fd66fbd065f64986148ea720f130c250538c21708e130f2505b9421f1705a687f3598c19c618b6687f44b8b9ac61bffe87a8b98c3172d0b8a82cb3e8c30c01055087a8413b2fd40f230c30048c1ec38104a0611863ffe16d552d0baa8520c1986185d187bac17d609eb0bf5826ec148e2c0122b864186100216ad0fffbb684112a0c95054a8275c3e1e0d5f0faf82b7c18020d17062fa3a8412ee098505d082f5488f60ccb2d28834bc3fa643070f35830541a2a2c012f5d82c8c148e171106888350c3e8617eb067782facc21e0940f6d0c7ffd5282e8216ad0bd6861b4e57cf046375687b882527f064bb0a834b431fff6cd08313c15bee821047f76686100216ad06d187ffdb5420895064a82a5413ae1f0f06af87d7c14da0d17062fa3a85ed421fbd05d08238cf3a20bd4c750dd8fc96edf6a184bb82614affa0a7505d082f5462ea447b0ba59800c1405daa18fffa2a85d543170f0bc7980bc2fcd8aa1ee2087ffca4fe0a97293f8325c118ec2a1f8a0a0a86171a1e8d0f8bb728617ce098528238d9449f45cca185c6bc503194317eb37de7d28612560c3336ee9f2eb29434569046379286b47afc21040e85f0d9241f8a184118290c2d45d8a18fb88211c3c8e09eb050d82fec3f36307ed850c7a6c2fd64083041b782863ffe084d0533824dc1b1e1f1f04af82d7c177e1fbf043f859fc3cfe16d55d9087ddc19c20896d390c7bac183609eb050d9b2f3764308970fe4aac8596420b7ed590c20f59a81cb218569a4c843dba0a4506c6950f3264350af044682a34e54a1f3ec190c2915fa430d8d4a9085fac3c0e0b87397e8be0494058d21860083604170216e0ea90da77c3d599521a2419bc0bca431f71056985a8c130e0b8704f585fac1b361ffb22418a10392430b5d0b86624861746f621048787a7c2dc609e34f10bb8841a2a091f05a6a108520419e218569bb886b1e21eeb04f5977c4123df621ce109e2f52c41d621a9529acf32c43aa21431082b4c2c8a7abcc310c3114111e0b4d7a1087d4c19a6a820d510c3115c4420ad30fa98334d84420b4d481078887e8427abd6110c20fd7b82173efe10c7ab410867c5d0b7a670862e7a0c4f04ffb508518430ad35a107d086169aedc0da10fc104127dd4218eff820f5c843093f05a6b608508431fcd2c789a1742e59d8218b5f83235d04350af0f4b6a0861746b02148108243d3b81b02185d18287d3b819021cfe085a7c173e0b1f042f820f4191adfc1a8578245b3f830c010fb882e8c1026084705238791c13d617eb050d82a6c15f60beb047d87e6c3ceae34104a085a8416e20bd11a208eb03678308950b5385c3c2c3e175f0f6f8797c3fbebdc1841e83235e2819dc1b2788204bdb83e6c10f6eb5704107a17ff20bfa2d03ab83e5c106708331bcb831ead05d1a67042bda1ded05f185f8de08199c1d4e083384162da9c1860087ab4107a417f5460824a41a520b0f05c787d3dbd820b19059c87f9bbd831f5b066d82b6c13d617eb040d8211c3ff61787230187cb3cd83bac10b3382e3c2ebe4b47064b6eb0618021f716c6082104188217e10ff0830441a1217c70f5387d9c2dce1fa70663949fc155a32a1064685fec100e17eb04f3877ac10360b870b22835ec110e0b1b0b9a859441a7264a6ec60ec304161e161f5460c2ab417f609eb0f75963c361831ead0b6aa83043bdaa340d060ffd041052170f78207fd07de8208950f8792d1c1a2def41dda0a1d04162e6f03055685fac2ff61efb0ef5835ec110e7d46c3a0fc105f68331210ff36ed0612061eff04dfbcd042ffe164545a0d480c8339f3418646acd06a15e0d96e9a0d557417fd9341b2ae857fbc68317d128ce68d063d5a15ed35a387a5bfa830c010f5682e8c3bfa16a104d09becb9a83168d3b5f635072a8216a3061697674170d95418fb885a8c130e0b8704f585fac1b361ffb0b8487d341559a941a93f82a5b92830be70b4682e5be283e8410f298585458020ad304238291c3c8e09eb0bf58286c10b60beb0fcdae105b8829a41061c8279415ca527f0f0b87f9c172e1697044b8265dd8819a41ec20a71057882527f05cb8225c3c2e984104c29411c2e2e365127d1897043e2dbc41a93f8265bb883527f0af367106a4fe1696f620c205c2e2e0ba12c7882f9ce8460a170fb882d347582162d0b84820c4a0b9b841a93f82c5bb083527f0ff366106b1e20be6f420d49fd60820b170ff397b73e0837fa72c786c10727020b0504cbade0413ca15e50f0b8579c17ce08970b4b829143f0a0b97050bbde06acfe4fcedbc0c2f9c2d2e15e70f0b8225d6702cb81052287e14172e0a172823911ecc7bdcb81852282e5ca08e3650d9c0c2d4c148a0b96c9c0c7f9c3c2e08975ec070e06180217c13ccf7f6063e264dfcdec0c579d8302a58105f37b60617761ffb1950832b43ee20ba33afe8dd8414a66770d2c0c26143e0a0c85058b82e5c2c2e0a170b8b96374de0621810bf582e1c13461ea3062187e0ce3a1c18184cb85a5c17ce0ba1548087f64187209e50af28ac44f4fe0817058ba9a049afe0b96d340c248ce8460a1706d4830957e02c4810538831c415a2bc810f69831ac2e460a8305bc82cec4dee17eb04329d7f3790308010bb885b4c10e61e8133de858c41a621f1706048585c3e120da528bf7120610020c0104d987ecc3da60c330b69825ac3d0217230591830841506db0104a08585c1b4a26f70be082de37e030c0106a08250413d2a5010f69821cd16021fb30619825ac2e460b2306a1b6c042c2e16a14d8076c06198642cccd80c36941a0a1f1519d085ceb160317710f56829c418e20ad10b68828c418125add0f1885fac2c2e0cdb059d822ec1b4a0b1905bc83414f7fa0d5d0f8e904734a0309b30635829c42e460ad1054182de49dba0b3ad480c30042d5a0da329bf93ffc1a820b1705cb82d4c88f6) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa4506c6ab4c3da631fc95f186b4c71a620ad35f28634c77ca21fe70fe482ce587a19531ab988ca83ca63f9310663ba4c43f92a930fc98d2bf57263a931059ca0c842e2de931859c8331b5263b631257b8331b12630c010fb885d443ea27b370fcb784c6de9e0d872667877ac1a767bbadf18c2ce56c61de31852282ce546a1ee31edb0b38c35c638e5105cb738c63ffe8e31c72885bfbec635233069f6d8c77522b431044a87c3c1a2e57cb062f618c718629a312be5aa5442e5d9a31860087ab412520d29059483604191e1ff705fb8c484de066a330f8885ac42fd60d91261987c6c77c21e252cab630c63fce8050fa18c2a3526a1b431860087ab5caa2dbd10f4a82654172a16a706eb85b7da062f14126cebb6042fd61efb0efdb1943a0631edd76c085fac3df61dfb05c38268caba20c2b0b15824ac3da617d30619826cc14e608330521829bc9b3aee5163288d9446262be90ede8c30043d5aa3510494834a41652172905e38360417020aed04f6b0f47db0217eb0b0d87c6c19360b3b045d821ec3df61dfb05c3bed042d62975105d19c5fd1a421edd78a082a342d1ec7517970b334555a28a51040982ab42f060bfb0bfda350413d61deb04118366c3cb61fdb0b5d859ec16f60c8706a3877f43f9aead10afeb534549a20b914570831d4cee61e0d0fa47ab46d2e680d0d568c2e8c19c6082d73a88370c195a16a305fd85fec148609eb0ef58366c17b60abb0443ae344191dccd18423b628413d61f4d338e753463ee217090532980f349a31655041a957742c1a0bb4dc68c7dc4169a90d1065885c24161a171104ba9b00cd78e2810c868c319417221f15204ea2b8301a3165505d19e8bcc2fe17910bf28219515c208130bc19fef43cf29250cba8c34f4e2fde75185e185e942c09c7518fb8826ec3f76600904f58286c1b360c070556832b43e9a6cdcd9a8fb9441ab2e850c9a8fb944eb267cbad1a8fb6042fd60beb0f0382e1d2942f55178a087b74134685510f517d546f1e2955122b482f9b2aa345697028795461a1e0c1f3c7e8785b0aa37a2f271e7e547fca289510fef82e5caad2ed80d4a8fb9443fd2a250c4a8f79451ca20c5f3c01915a41a2de1518400822051ca1c151840082a051ca1fe518f87af9471ca21f4eef28c22551ca21fdef728c7a3dc141ae51c728aea439ca3ac514728c5b550521f651840085dc5e9420c710f18834c4b779c65185d182a343cbe77bd452882ab411ea0bfb0bc19234314a30ba30ba687d35b1420812c928c7dc413120c30d128c7ffd58a20915068a829142dfe0b97218385cfb58a31fff742885bfc172e1fc9622875146a4fe55d1049597774d205c4518b9f85e44fb76b851860a87d4c19a67ce6f428c7ffd60a21715257e9c77c152db051dfc8bfe4415a68050f028c2a343e2e8ca176c060147fa421716ffc8c7ffc152dbf918fb887ffccad217eb0bcd82eec148e42037d4887dfc19fe1e67059b8338419ee0ba122b487bac183609eb050d8261c120e21817f48949fc2fba55d10615858ac12561ed30be9830cc136617730405829cc2fe6176b04198c4c43e32be9106b7b26443e2a0da50fd2827bc2e121f050f84b7a4393230da305d187ffc2d8a0c250b1287f3c10260c39233f944fbfd23088d289e6fa46190a5e7cef48d49fcaba20c2b0b15824ac3da617d30619826cc14e608331d208c4c46ca24ddcfd48c3634abf9ba918fff820a42f8e0a57048785c3c131e178f06278253c2e9e0ad30522bf484111d82918fff8248c16a6083d744885f1c14ae1e0f048785c3c3d1e178f0f27b12443f9217e6e248d1dc43f6e09850b4685f9ce1e26ea2f448c368c3ffee0a17d888240c1ac608e7057385adc136e0d4f05cf8777c12fe09ff067fa5c443dee17c904cb949fc111ad62169a065c46130a168d2883bc5043f920996fd88c7ffd3a22173d0bb3832dc149e169f0b6f831fc3dfe1f7f618882bdd56421696e188c5f242d2e527f0446b588526819d11d288b54451a220ce1064b634463ffeede15a88c3384152dd5118fff833dc11eeede0d288c5ac4130a168d559087ffc2bce08c7054b8325c122e0d9706638785c3d2e1de76f08a0a85e282171717c09cf9584c1de118fff87f64187209e55590ae104152e0c9715888205c122e0d970ef38331c3c2e1e970ff3bde042e2e0a170fc2830941b520b4d6bf0bc5043d1a1f170f5682e84f36216170f74836944deec0110fa98b00530c2084706238291c3c8e09eb0ef585fac1436085b0fad820ec3e761e870f0387e6c1632eb616a908207414461f1d72307004617461f1504dd836ec3f7609eb0ef58286c108e0d470603a7784be61d7e185d185c54102a2f8106cd82e6c3f3609eb0ef58286c17f609470fa38791c17429de10409827f4145a165305968350c3d1a0b232e9987c5b3bc31e4310087b7871bc2ade18fe485f2417cd8de1caf0879dc19c20916eaf0ebb843f2d95e1d8f087b1c13ee09c70b7b821dc3f2e0d7764f082234a15e0be6e4f0fc504853a72a505f36c78618021f715b70a0b842ea21f51055b836dc171af6e10646b3b84146daee186708779b9dc31fcd062290943edc350af0ef36db8618021f710bf087f843ece16e705c6b6b84a15e0cc6ed70c32343f4e0cc72f5d82ce515c316517970c2e8c3c360b1b04f58206c108e0807373f60b873ec2b4e105e385a9c16cef5a106d382234f0066b3d04636d38618021ead507087a54132a0b950f6fb328414be088d3781acf042fd61fcd05a687bec3bf60d0d0b38833d3c1c31fe7449068386171afb417210bc504f17a0ce1203867d863d5a0bed0bf682e341b2eb341359e832343dd609bf04f582fec78820b3efdb0e11842d9dbb618fe482e5bb6c31fff79b082a5bd6c30c010fb8821443f22e260f9b0c7ffca4fe088d0b1f82915b4c20b39060087dc43ffe9e61060a858548406084706238291c2c8e1e4704f5877ac2fd6081b050d820ec2ef615fb054382fac13b61f9b359e833dc151a0cbf4b3087c441a221711044c825042e12) (ReplayFast.packedGroup 6 0x17d30b1595743ba930c010fb887ffd0a9216410ba887d4411a21e090b9b832ddba121edd5124615263ffeee51532487dfc12ce0c9f046fb74243dba55d10615858ac12561ed30be9830cc13660a7304198c4c46ca20a970fffb5925e8620cbf5b30968f3ac931fff0f829aefc13dda6498600abe241882aa48fd24c7ffc2cce0d370bdf835fd5f11aa498fb8bb6241a1296b0f924f66243efdb249a1ce8290c1a766bbb04d168927dca28e512ae885edc1856162b049582b4c148a1ed30be9830cc13660a730419afe246ca2313106c68779c3f920b396024832143e0a1757046bbee24869e17eb05dd8291dc2629530e024fd0c4146e73fd53586fe263f2e17c90fc6ac2851261af89f9c48357c2ebe8e510bbf8363595620bfb04f587bac8ad20c96fdc4c7ab417f61ffb04f585fac140e0b875630915fbe7130801423885ab5db120d6d05cf8777d1ca20bff04cb87f241b1af630f6c4c20058b1208810f93a39443dce0ad305228231c1b1aed30e2c4c5ab59312096d0b4fb66271ca215ff0569a3c242d2dc9898fb882e8dfd121f4504628287c2c3e8e51042fa0dc4122dfe898b6aa5c25a512da894728a5a243fbe0d77056987e35de620b16cb44ea22415a68f0905f385f2417ce1f8d707076a26112a09774984820f42fbe0ad30fc6bbcc41a2dd289de44822552612083d0bef82b4ca9fa0d16de44fb945ba128e512ae8830ac2c56092b0f6985f4c186609b30539820cc62623651744487f7c15a68f09058b7a2279112a889e158b9ac391130ad37f84bd0c521120a456b8464227dca26903765894cf51e12df08ff84c2c14190aaf08ef84c7c5c131abab0f784f1c241745af09eb98bdc251e130d8d77987dc26142e0d8d3abf75c26111abab0cb84c375d82a2bd0905db71c262f4a08130fc1879848ad21eeb04f587d6c130e0aa3060287f0ccbbe0b18c984ef4242fbe0b5370f8825dc19c20d16de84c36352d61dd09e3d8af8243bceae510f4b87ffd60e20c970f5682e8d62128e51788482b4dd21217030f818778d48e1e909848b82c5d7562091557987c42610be92b0d884c223502120ce74dd885e351ca21ee6c084c5b551ca2a870df04c30043ee21fff7728affc43ca60b53226885dac2fa6162b4104859043c120909052b85cdc156e0db70bdb87f25e412088d293f7c826a4fe0a456af082a35c4130a3737de85fad4d618209dd48949fc111ae8090fe4a302410be177f495863027a812161f0bafa12c3a8131f7105d1be0250962164d0f269a5f3f0131f7105d187d14118ad2b0f404c7ffc11fe0aff064f8237c2f7e16ff0fff949443ffe0a8d065f82915ecc1bff1860087dc43ffea1f10b2085d443ea208d106688782412120a570b9b82adc1b6e1fc90b6aa3944a15e17b7044682b4db3e21f974498859141536169b0f4d8266c13d61deb0bf58286c2e760a070b4385bec3ff61f8742f882ab4195a5c3305d1bf604bd3985f18f5699175f842081cecf8c2a34146e1ead535885fac3df61dfb0f0382e1c148ae4a0f0f8c26152ce1a1f18f5682e8c3ffedaf10af682f8c189e08ff0b6aa3944a15e1dff044682b4d4de20b05647869bc694a20a8d0b5fb23c4e6fa8eb0ed78c7dc417461fff6e78859343c9a098f0baf85efc3f9216d54728942bc2efe088d05699a5f3b9e3c8f15728ba3c43f927f770570a394550e2088d50d887dc41746b8f10fa2823153561b8f1c95882b4dfe62de30f478c7ffc15fee7b0e478f43c4121e0c4f4728bf5c3a1e380f106eb8587c3dbe96717eb8603c7bee2088d6b38be1c3bee3af71045bb59c542e1af7185d187ffd2ce29b717c3885f8c11fe1dff0fe482b4c94a20a8d5db8c5afd2162093ecdb8f2dc410520bc7723872dc63ee20ba30fffbf5c43e8a08c50b0f8327c10be83718fe4b4ac3fae31fff4eb882bfdece19d718fe4ad5c4112a170f05efab9c43fbdb571fcb88253c2bbe17ff7c3882b4c111aff30fcb8c5ab562e2176d0bef82b4dde62088d0fc69ea1c12edb1718b6aaea457b62e171f758a4ac342e308010fff8320415020ad7059b87adc176eae71fc3882b4c111aef30fb38c5e3c3ebea7b0eb38f05452ce31fff47288225417ae0a1f06af87d7c15be15df068b87f2524e2088d0b469d575ac420976c938c317d04e20977059ca3a8304e3ee51059cbed843e220ba14638911ecb4a25ebac638fb9441742447b06979e4c4860de4718f87b1cc348e30b3f0522b948308e3168157287e1c63ffe16d57bd8aa1c5edc21736d438c7ffd8e62a071047fac1c615fe0c9f046f85efddc61a0718f5682e8d376217030f818578c3bc617ff059f829141b1ae520fbd8c7ffc158e1e670673a6ec3cf630c9f53d8c237ddc61c7b1860087dc43f020b090fb3b56c337638e512857ae105bf821fe70463ba084192ec3b0c9d8c7f641072a951158870ec77b62f141048abaac37b63088d4728a7104a15e08c7639882c5c1b1a085f6158756c618021f710fff8210418820d0904b382b9c2dce91b174d8e394481eda9b1866387f24bd768e5104f38291495ed91b1c728a5ac413cda1b184d385f5c2c3e175f05efb7944162eeeb18569bbcc35d63177f05699b5f31d630c850f8285dbdf1421deecb58c29157561e6b184f3a4ac34d630ba30ffd8291c9cfe32a0dd58c248d5561dab18fe498e9b3563d2b1042f7aac72562aab18569b94c395631f7105d1859343c9acc60e958c2b4cc74d92b18bff87f7c3bfef4b0e158eed84172e0b3956586f2c7dca231311b28bb2c7dca28cb0d658c5cfd70a2757ac658c7c15eca1f4b1ddb0962f55c61d4b1f72887f6410720a39512882ebb09631ead7058857b43d2e1fc92ae8929442daae821054685afc92fa511cc858d55a49c05e0b18f56a3cc417da0d977f98c2914e6fa5fa6ef98c7f24c662b630f798c2915da61af31858b8291572618f318522bb4c4162ee530eb98c24543f922f81058b9cbf38e630c010f5687ffc3c820929069482ca42e521fc70b2b82c3c171e1f8f0b2782d3c1b020b810576827b57ca2))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x1f7105d1a1ea43e8a08c50bcfabe243fb209170fe4a394410be0ad321d361ea61b1a8e510bffb52c55f119ba98fff82b7c11fe8e5106c6877fbe7531ead05d187ffd4e5295a90af6877b417c617e30fb382adc15be09ff047fa38a42dee17c94728a30843bfd95a98fffa66a41a6e0d5f0bdf825fd1c52ade15014666a7c8e21f710fffa06a43c120bd70b9b826dc1b6e8e294728afe242f6d81a98fffabaa419fe1f5f4714ad44419edaea9e9548331c1a2e1ead05d1beaa42e061f030ef1a394548e2e6b0fd54ebe243fb20839061c8265c162e0917595485f250551b2a9e19482f9ba5531fc97e5482b9c19c2c32904e360aa74c52d728fe54c7fa41672f4a9044a8587c3bbe0bdf4728b85c3e95308010b56b82a4192a0a95050f8277c2bbe09010bd6abe24187215e50572b42a491faf9510491bbcc3a1530c457094825dbc1531f7105d1b7ca43e8a08c56958b98a3be53a6294794a3945cd620ad37f9863ca75f120839061cb5ca71ca2d4b10569a18c34e5308010fff822043dc20ac705e387c9c2d4e0c670f3382d9c19ceaf890fec820e4144ee15154a870ca6100216ad0fffa38a4112a0c95054a87a9c17ae1f0f050f8357c3ebe0adf0aef824042f5ac5890fec820e418720a390af282b941a2e1fc97094923f5f2a209236f98784a7dca20a450bef820f42d1a501d0b5487dcc1ba61f4b05d082f531c53fa296398a98a4148a8e510bdb798a71ca2f108d314c2915a9928e510bbf7e8a618021ead0fffb07243fb20839061c828e413ca0ae54a148790412520d29059485ca43f8e1657058782e3c3f1e164f05a78360417020aed04f6ab4c328531ead05d1a20a42bda0abd0b5e826f417c617e30fb382adc9cae1e96c414c7ffd80520d370bdf8325c3f92a029c728abac380531fff7728a2725ef920aff04b385cdc193e08df672882abbef930c010fb8a8f242c8217510468878241b6e1e570ef387f251ca217b70569b8825dca20a8d293fb51443dbab2490bab68f2618021f7176e485f843fc20d090b73aa6c3db9395c90b0f82f7c162e8e516f2882b4dda6195c98fb882e8d1ca2f1090569ba7243e8a08c56d588245bd393c9c906cba4ec39393ff316f9862727dca21767065b85a7c2dbe1eff672885abb83931fff6398a3b255d92173d0bb3832dd0991aec9ee8487b75ed918ec9853fbe923ed930c010fb887ffdd59216410ba887d4411a21e090b9b82adc1b6ea248f564c7ffda59208ff5964a39443bfdb2c98569b1323a5930ba30fffb532589920ad3046985d4c15fe0967064f8237c10260a470bf582fac8ad20a96ea64c7ffd1c628e5104f3bc423899309235c64613262d3e1eff79246e3263d5a0ba30fffbb945369215ed0b9e82f8c2fc61f67055b823fdba121edd61a4957441856162b049587b4c2fa60c3304d9829cc106636510f4b87f24e6fa09a35da4bd0c576e1bb4986428290c2edd9b498f56be925ba920bed0b73836dcbf4e098704f587bac8ad20d96e1a4cc4c414e6) (ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x8b698fffa4da43d4ee9b104b364da63ffebd6905eb85cdd1ca20d8d0bdb6f5a63ffe8d6906af85efd1ca20d8d0bbf635a63ffe9569046f83635bca195698b5687ffd3752f16906b68240c173e0cff57c487f6410720a397fd4826bbe2d31fff7c3487dfc15fe1e67064f87d7c3fd21fff67188291588d2b3510557820e5ba121edd2ae882a5c1856162b049587b4c2fa60c3304d9829cc106671df05d187ffddca20ba10670915a419ee1eeb05f58c4c57962be9104f585fac13de0d6f04dd8261c148e4203778487c542c4a081305e19607b88d31fff059c82a5bf0d3dfa9050f8577d5f121fd90af28345c3f9216d523fe85ac540d24ebf0bef681a6107aee5105d09331bff53ee514728a8943bf53) (ReplayFast.packedGroup 2 0x10028471040085dc43ffebf690540879443be216c7062b82b5c1bae1e37059b822dc3d6eaf890fec820e41472ffa904ab6fda63ffefb690f228229c2dae081f0b8f8227c153e099f06cfa39443f3e0ad347848785bf6d31fff79d48223516d21f0f0fc7a394489ed))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = pos 8 ||| neg 32 ||| neg 36 ||| pos 38 ||| pos 42 ||| neg 56 ||| neg 68 ||| neg 84 ||| neg 96 ||| neg 103 ||| pos 104 ||| neg 106 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 8 ||| neg 32 ||| neg 36 ||| pos 38 ||| pos 42 ||| neg 56 ||| neg 68 ||| neg 84 ||| neg 96 ||| neg 103 ||| pos 104 ||| neg 106) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed33Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 8 ||| neg 32 ||| neg 36 ||| pos 38 ||| pos 42 ||| neg 56 ||| neg 68 ||| neg 84 ||| neg 96 ||| neg 103 ||| pos 104 ||| neg 106)) (b8 : f 8 = false) (b32 : f 32 = true) (b36 : f 36 = true) (b38 : f 38 = false) (b42 : f 42 = false) (b56 : f 56 = true) (b68 : f 68 = true) (b84 : f 84 = true) (b96 : f 96 = true) (b103 : f 103 = true) (b104 : f 104 = false) (b106 : f 106 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [16, 65, 73, 76, 84, 113, 137, 169, 193, 207, 208, 213] := by
    by_contra hno
    have : (pos 8 ||| neg 32 ||| neg 36 ||| pos 38 ||| pos 42 ||| neg 56 ||| neg 68 ||| neg 84 ||| neg 96 ||| neg 103 ||| pos 104 ||| neg 106).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 16 : Nat) ||| 2 ^ 65 ||| 2 ^ 73 ||| 2 ^ 76 ||| 2 ^ 84 ||| 2 ^ 113 ||| 2 ^ 137 ||| 2 ^ 169 ||| 2 ^ 193 ||| 2 ^ 207 ||| 2 ^ 208 ||| 2 ^ 213).testBit k = false
      have h16 : (2 ^ 16 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h73 : (2 ^ 73 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h76 : (2 ^ 76 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h84 : (2 ^ 84 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h137 : (2 ^ 137 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h169 : (2 ^ 169 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h207 : (2 ^ 207 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h208 : (2 ^ 208 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h213 : (2 ^ 213 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h16, h65, h73, h76, h84, h113, h137, h169, h193, h207, h208, h213]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 16/2=8 by decide, show 16%2=0 by decide] at ek; simp [b8] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 73/2=36 by decide, show 73%2=1 by decide] at ek; simp [b36] at ek
  · rw [show 76/2=38 by decide, show 76%2=0 by decide] at ek; simp [b38] at ek
  · rw [show 84/2=42 by decide, show 84%2=0 by decide] at ek; simp [b42] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 137/2=68 by decide, show 137%2=1 by decide] at ek; simp [b68] at ek
  · rw [show 169/2=84 by decide, show 169%2=1 by decide] at ek; simp [b84] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 207/2=103 by decide, show 207%2=1 by decide] at ek; simp [b103] at ek
  · rw [show 208/2=104 by decide, show 208%2=0 by decide] at ek; simp [b104] at ek
  · rw [show 213/2=106 by decide, show 213%2=1 by decide] at ek; simp [b106] at ek

end Packed33Bank.L1Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed33Bank.L1Proof : Packed33Bank.R2.H2 := by
  intro s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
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
  have sz : CertH5.Sinz.SinzModel p w := ⟨ph, CertH5.Sinz.badCols_bound sh5 (by simp [CertH5.ports])⟩
  have extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56) := by
    apply CertH5.posOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u0.mpr trivial
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48) := by
    apply CertH5.negOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u1.mp ⟨i, (coord (q i) 47 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have result := Packed33Bank.L1Data.last (CertH5.Sinz.extAssign p w) (Packed33Bank.L1Data.link m sz extraU0 extraU1)
  have b8 : CertH5.Sinz.extAssign p w 8 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (7, true, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b36 : CertH5.Sinz.extAssign p w 36 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (36 : Nat) = CertH5.slot 35 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (35, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 35 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b38 : CertH5.Sinz.extAssign p w 38 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (37, true, false) (by decide)).mp ⟨i, (coord (q i) 37 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b42 : CertH5.Sinz.extAssign p w 42 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (41, true, false) (by decide)).mp ⟨i, (coord (q i) 41 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b68 : CertH5.Sinz.extAssign p w 68 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (68 : Nat) = CertH5.slot 3 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (3, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 3 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b84 : CertH5.Sinz.extAssign p w 84 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b104 : CertH5.Sinz.extAssign p w 104 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (104 : Nat) = CertH5.slot 39 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (39, false, false) (by decide)).mp ⟨i, (coord (q i) 39 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b106 : CertH5.Sinz.extAssign p w 106 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact Packed33Bank.L1Data.block (CertH5.Sinz.extAssign p w) result b8 b32 b36 b38 b42 b56 b68 b84 b96 b103 b104 b106


namespace Packed33Bank.L2Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed33Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x7fe).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x0

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 2 code 0 1 == pos 32 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 32) := by
  have hr := Replay.Compact.run_sound f s0 2 code 0 1 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed33Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 32)) (b32 : f 32 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [64] := by
    by_contra hno
    have : (pos 32).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change (2 ^ 64).testBit k = false
      exact Nat.testBit_two_pow_of_ne (by omega)
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl
  · rw [show 64/2=32 by decide, show 64%2=0 by decide] at ek; simp [b32] at ek

end Packed33Bank.L2Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed33Bank.L2Proof : Packed33Bank.R1.H2 := by
  intro s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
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
  have sz : CertH5.Sinz.SinzModel p w := ⟨ph, CertH5.Sinz.badCols_bound sh5 (by simp [CertH5.ports])⟩
  have extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56) := by
    apply CertH5.posOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u0.mpr trivial
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48) := by
    apply CertH5.negOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u1.mp ⟨i, (coord (q i) 47 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have result := Packed33Bank.L2Data.last (CertH5.Sinz.extAssign p w) (Packed33Bank.L2Data.link m sz extraU0 extraU1)
  have b32 : CertH5.Sinz.extAssign p w 32 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (31, true, false) (by decide)).mp ⟨i, (coord (q i) 31 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  exact Packed33Bank.L2Data.block (CertH5.Sinz.extAssign p w) result b32


namespace Packed33Bank.L3Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed33Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0xffe).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x0

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 2 code 0 1 == pos 56 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 56) := by
  have hr := Replay.Compact.run_sound f s0 2 code 0 1 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed33Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 56)) (b56 : f 56 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [112] := by
    by_contra hno
    have : (pos 56).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change (2 ^ 112).testBit k = false
      exact Nat.testBit_two_pow_of_ne (by omega)
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl
  · rw [show 112/2=56 by decide, show 112%2=0 by decide] at ek; simp [b56] at ek

end Packed33Bank.L3Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed33Bank.L3Proof : Packed33Bank.R0.H2 := by
  intro s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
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
  have sz : CertH5.Sinz.SinzModel p w := ⟨ph, CertH5.Sinz.badCols_bound sh5 (by simp [CertH5.ports])⟩
  have extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56) := by
    apply CertH5.posOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u0.mpr trivial
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48) := by
    apply CertH5.negOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u1.mp ⟨i, (coord (q i) 47 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have result := Packed33Bank.L3Data.last (CertH5.Sinz.extAssign p w) (Packed33Bank.L3Data.link m sz extraU0 extraU1)
  have b56 : CertH5.Sinz.extAssign p w 56 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (55, true, false) (by decide)).mp ⟨i, (coord (q i) 55 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  exact Packed33Bank.L3Data.block (CertH5.Sinz.extAssign p w) result b56


theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 :=
  (Packed33Bank.R0.main (Packed33Bank.R1.main (Packed33Bank.R2.main Packed33Bank.L0Proof Packed33Bank.L1Proof) Packed33Bank.L2Proof) Packed33Bank.L3Proof)
