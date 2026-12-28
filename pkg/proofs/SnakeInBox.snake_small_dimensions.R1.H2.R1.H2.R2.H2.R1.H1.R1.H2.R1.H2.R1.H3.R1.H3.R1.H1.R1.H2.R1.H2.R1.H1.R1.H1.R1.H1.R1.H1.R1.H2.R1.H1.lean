import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
  (∀ z ∈ ([(31,true,true),(7,true,true),(7,false,false),(55,true,true),(37,true,true),(42,false,true),(19,true,true),(42,true,false),(19,false,false),(38,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
  (∀ z ∈ ([(31,true,false),(7,true,true),(7,false,false),(55,true,true),(37,true,true),(42,false,true),(19,true,true),(42,true,false),(19,false,false),(38,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  (∀ z ∈ ([(48,true,true),(31,true,true),(7,true,true),(7,false,false),(55,true,true),(37,true,true),(42,false,true),(19,true,true),(42,true,false),(19,false,false),(38,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
  (∀ z ∈ ([(48,true,false),(31,true,true),(7,true,true),(7,false,false),(55,true,true),(37,true,true),(42,false,true),(19,true,true),(42,true,false),(19,false,false),(38,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → Packed33Bank.R0.H1 := by
  intro A B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
  by_cases en : ∃ i, q i = (fun h : Fin 6 => (48 : Nat).testBit h.val) ∧ (s i == s 0) = true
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
  (∀ z ∈ ([(3,true,true),(48,true,true),(31,true,true),(7,true,true),(7,false,false),(55,true,true),(37,true,true),(42,false,true),(19,true,true),(42,true,false),(19,false,false),(38,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
  (∀ z ∈ ([(3,true,false),(48,true,true),(31,true,true),(7,true,true),(7,false,false),(55,true,true),(37,true,true),(42,false,true),(19,true,true),(42,true,false),(19,false,false),(38,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → Packed33Bank.R1.H1 := by
  intro A B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
  by_cases en : ∃ i, q i = (fun h : Fin 6 => (3 : Nat).testBit h.val) ∧ (s i == s 0) = true
  · exact A s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun _ => rfl, fun _ => en⟩
      · exact jall z hmem)
  · exact B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun h => False.elim (en h), fun h => by cases h⟩
      · exact jall z hmem)

end Packed33Bank.R2


namespace Packed33Bank.R3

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
  (∀ z ∈ ([(59,true,true),(3,true,false),(48,true,true),(31,true,true),(7,true,true),(7,false,false),(55,true,true),(37,true,true),(42,false,true),(19,true,true),(42,true,false),(19,false,false),(38,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
  (∀ z ∈ ([(59,true,false),(3,true,false),(48,true,true),(31,true,true),(7,true,true),(7,false,false),(55,true,true),(37,true,true),(42,false,true),(19,true,true),(42,true,false),(19,false,false),(38,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → Packed33Bank.R2.H2 := by
  intro A B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
  by_cases en : ∃ i, q i = (fun h : Fin 6 => (59 : Nat).testBit h.val) ∧ (s i == s 0) = true
  · exact A s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun _ => rfl, fun _ => en⟩
      · exact jall z hmem)
  · exact B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun h => False.elim (en h), fun h => by cases h⟩
      · exact jall z hmem)

end Packed33Bank.R3

namespace Packed33Bank.Shared0
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def bank : Replay.Store :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 738238467) (.fork (leaf 1275109379) (leaf 1275125763)))) (.fork (.fork (leaf 1275158531) (leaf 2348900355)) (.fork (leaf 4496384003) (.fork (leaf 2348965891) (leaf 4496449539))))) (.fork (.fork (.fork (leaf 4496580611) (leaf 638797008801739530532833755139)) (.fork (leaf 9060786307) (.fork (leaf 955748349207967563039883952259) (leaf 1089541)))) (.fork (.fork (leaf 11545476112387) (.fork (leaf 20341569134595) (leaf 81923079708803))) (.fork (leaf 108311358775427) (.fork (leaf 90719709601923) (leaf 108311895646339)))))) (.fork (.fork (.fork (.fork (leaf 108312969388163) (leaf 117273036364967636236304517)) (.fork (leaf 1105927) (.fork (leaf 8246941245443) (leaf 39033266823171)))) (.fork (.fork (leaf 39034206347267) (.fork (leaf 83022725570691) (leaf 91819355463811))) (.fork (leaf 109411541508227) (.fork (leaf 109412615250051) (leaf 117877573070759544562450567))))) (.fork (.fork (.fork (leaf 1122313) (leaf 13745036271623)) (.fork (leaf 22541129293831) (.fork (leaf 40133315338247) (leaf 40134925950983)))) (.fork (.fork (leaf 13745036271621) (.fork (leaf 22541129293829) (leaf 40133315338245))) (.fork (leaf 40134925950981) (.fork (leaf 22541666230281) (leaf 40133852274697))))))) (.fork (.fork (.fork (.fork (.fork (leaf 40134926016521) (leaf 40134926082057)) (.fork (leaf 110511187370119) (.fork (leaf 110511187370117) (leaf 1138699)))) (.fork (.fork (leaf 14844279480323) (leaf 14844413698051)) (.fork (leaf 41233498071043) (.fork (leaf 1155085) (leaf 42333143965709))))) (.fork (.fork (.fork (leaf 42334217707533) (leaf 95118293049477)) (.fork (leaf 119691183188135269272494218) (.fork (leaf 17043571204103) (leaf 25840603766799)))) (.fork (.fork (leaf 81605370723245044522893318) (.fork (leaf 113810124955783) (leaf 113811198697607))) (.fork (leaf 120294539230241169366663302) (.fork (leaf 82209907429036952849072140) (leaf 1204243)))))) (.fork (.fork (.fork (.fork (leaf 14844816416771) (leaf 14844950634499)) (.fork (leaf 28039358603267) (.fork (leaf 45631544647683) (leaf 1220629)))) (.fork (.fork (leaf 83418980732527781374738436) (.fork (leaf 86321931657349) (leaf 99516339658901))) (.fork (leaf 117108525703317) (.fork (leaf 99516071190661) (leaf 117108257235077))))) (.fork (.fork (.fork (leaf 117110136316053) (leaf 1237015)) (.fork (leaf 84023517438318590189256710) (.fork (leaf 87421443301511) (leaf 100615985504407)))) (.fork (.fork (leaf 118208171548823) (.fork (leaf 100615582834823) (leaf 118207768879239))) (.fork (leaf 118209782161559) (.fork (leaf 1253401) (leaf 18143619751945)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 84628054252200188107210772) (leaf 123318403422882320981606548)) (.fork (leaf 123318403422882320981606536) (.fork (leaf 123318403422882320981590152) (leaf 26)))) (.fork (.fork (leaf 154) (leaf 2080612379)) (.fork (leaf 1946378251) (.fork (leaf 3959660571) (leaf 2080595979))))) (.fork (.fork (.fork (leaf 1812094987) (leaf 3959644179)) (.fork (leaf 6107127827) (.fork (leaf 3959644171) (leaf 6107127819)))) (.fork (.fork (leaf 698225385127853240133640929290) (.fork (leaf 10671595675) (leaf 1015176725534081272640691126410))) (.fork (leaf 1286173) (.fork (leaf 86322065875085) (leaf 103914386186389)))))) (.fork (.fork (.fork (.fork (leaf 121506572230805) (leaf 103914386186381)) (.fork (leaf 121506572230797) (.fork (leaf 121508719730843) (leaf 124527476834463938610626700)))) (.fork (.fork (leaf 1302559) (.fork (leaf 105014032031895) (leaf 122606218076311))) (.fork (leaf 122608365592731) (.fork (leaf 125132013540254747425161358) (leaf 1318945))))) (.fork (.fork (.fork (leaf 35736342749201) (leaf 35736342732817)) (.fork (leaf 35736342700049) (.fork (leaf 123708011454623) (leaf 123708011454621)))) (.fork (.fork (leaf 123708011454617) (.fork (leaf 1335331) (leaf 54428308889603))) (.fork (leaf 54428443107331) (.fork (leaf 54428711542787) (leaf 54429248413699))))))) (.fork (.fork (.fork (.fork (.fork (leaf 124805778268291) (leaf 124806583574659)) (.fork (leaf 1351717) (.fork (leaf 29140078370853) (leaf 29139809902597)))) (.fork (.fork (leaf 55528894308389) (.fork (leaf 55528894341157) (leaf 88255274414894044026257412))) (.fork (leaf 125905692565637) (.fork (leaf 125906229436549) (leaf 126945623549545180858433668))))) (.fork (.fork (.fork (leaf 126945623585573977877397636) (leaf 56628540153895)) (.fork (leaf 56628540203047) (.fork (leaf 127005338427527) (leaf 127005875298439)))) (.fork (.fork (leaf 127550160291364786691915910) (.fork (leaf 22542605918217) (leaf 89464347826477860678582308))) (.fork (leaf 90068884532266470469812234) (.fork (leaf 90068884532267569981440010) (leaf 128759233702948603344208010)))))) (.fork (.fork (.fork (.fork (leaf 128759233702949702855835786) (leaf 90673421238059478307651620)) (.fork (leaf 90673421184014633310388236) (.fork (leaf 90673421238059478307651596) (leaf 130303739076749)))) (.fork (.fork (leaf 130304812884109) (.fork (leaf 129361999467265690067828876) (leaf 129363770408741611182047396))) (.fork (leaf 129363770408741611182047372) (.fork (leaf 129363770408741611181998220) (leaf 1433647))))) (.fork (.fork (.fork (leaf 91277957943850287122169894) (leaf 91277957943850287122169870)) (.fork (leaf 91277957943850287122137102) (.fork (leaf 131404458745999) (leaf 129968307114532419996565670)))) (.fork (.fork (leaf 129968307051481475121987726) (.fork (leaf 129968307114532419996565646) (leaf 1450033))) (.fork (leaf 62126769446959) (.fork (leaf 62126769446957) (leaf 62126769446953))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 62126769446929) (leaf 106114751783085)) (.fork (leaf 92487031319405306755432466) (.fork (leaf 92487031319406406267060242) (leaf 131177380490087439629828242)))) (.fork (.fork (leaf 131177380490088539141456018) (leaf 93089501971846011145191444)) (.fork (leaf 93091568025198314593337380) (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436))))) (.fork (.fork (.fork (leaf 93091568025198314593222676) (leaf 134702859460787)) (.fork (leaf 131779851142528144019587220) (.fork (leaf 131781917195880447467733140) (leaf 131781917195880447467618452)))) (.fork (.fork (leaf 1499191) (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654))) (.fork (leaf 93696104730989123407855638) (.fork (leaf 93696104703966975552176150) (leaf 93696104730989123407757334)))))) (.fork (.fork (.fork (.fork (leaf 93696104730988573316399126) (leaf 135802505322663)) (.fork (leaf 132386453901671256282251430) (.fork (leaf 132386453901671256282251414) (leaf 132386453874649108426571926)))) (.fork (.fork (leaf 132386453901671256282153110) (.fork (leaf 1515577) (leaf 35737953558581))) (.fork (leaf 35737953558569) (.fork (leaf 35737953558553) (leaf 66524816023607))))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 66524816023605)) (.fork (leaf 35737953443865) (.fork (leaf 66524816023593) (leaf 66524816023577)))) (.fork (.fork (leaf 106115288719541) (.fork (leaf 106115288719513) (leaf 136902151184567))) (.fork (leaf 106115288703129) (.fork (leaf 136902151184565) (leaf 136902151184537))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1531963) (leaf 67624059232283)) (.fork (leaf 67624193450011) (.fork (leaf 67623924949019) (leaf 67623924883483)))) (.fork (.fork (leaf 35738221977645) (.fork (leaf 35738221977629) (leaf 68723839311925))) (.fork (leaf 95509714816837451367415836) (.fork (leaf 106115557138589) (leaf 139101174472885))))) (.fork (.fork (.fork (leaf 106115557073053) (leaf 139101174472877)) (.fork (leaf 139101174472861) (.fork (leaf 134200063987519584241811612) (leaf 1564735)))) (.fork (.fork (leaf 35738356211743) (.fork (leaf 69823350956087) (leaf 69823350956079))) (.fork (leaf 106115691372719) (.fork (leaf 106115691372703) (leaf 140200686117047)))))) (.fork (.fork (.fork (.fork (leaf 140200686117039) (leaf 140200686117023)) (.fork (leaf 134804600693310393056346270) (.fork (leaf 192) (leaf 4362592313)))) (.fork (.fork (leaf 4362592289) (.fork (leaf 8657575999) (leaf 4362575921))) (.fork (leaf 4362575905) (.fork (leaf 8657575997) (leaf 4362543137))))) (.fork (.fork (.fork (leaf 8657575993) (leaf 8657575985)) (.fork (leaf 8657575969) (.fork (leaf 792320313167227029817276104736) (leaf 12953575613)))) (.fork (.fork (leaf 17248559295) (.fork (leaf 12953559225) (leaf 17248559293))) (.fork (leaf 12953526449) (.fork (leaf 12953526433) (leaf 17248559289)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12953460897) (leaf 17248559281)) (.fork (leaf 17248559265) (.fork (leaf 1109271653573455062324326301856) (leaf 1597507)))) (.fork (.fork (leaf 54430456635395) (leaf 54430590853123)) (.fork (leaf 54430859288579) (.fork (leaf 54431396159491) (leaf 124807791796355))))) (.fork (.fork (.fork (leaf 124807926014083) (leaf 1613893)) (.fork (leaf 46734412161093) (.fork (leaf 55531042054213) (leaf 55531042086981)))) (.fork (.fork (leaf 97926681115941660810297348) (.fork (leaf 117111747322053) (leaf 125907840344261))) (.fork (leaf 125908377215173) (.fork (leaf 117111478853765) (leaf 125907571875973)))))) (.fork (.fork (.fork (.fork (leaf 136617030286625992707948676) (leaf 98531217821735768159698950)) (.fork (leaf 118211393167559) (.fork (leaf 127007486189767) (leaf 113812943986823)))) (.fork (.fork (leaf 127008023060679) (.fork (leaf 118210990497927) (leaf 127007083520135))) (.fork (leaf 118211393151111) (.fork (leaf 127007486173319) (leaf 127008023044231))))) (.fork (.fork (.fork (leaf 1646665) (leaf 99135754527527676485877828)) (.fork (leaf 137826103698209809360273604) (.fork (leaf 137825513366366805143617672) (leaf 137826103698205960868233352)))) (.fork (.fork (leaf 137826103698209809360273544) (.fork (leaf 137826103698209809360257160) (leaf 99740291233317385788735498))) (.fork (leaf 138430640403998419151503498) (.fork (leaf 1679437) (leaf 51132727140421))))))) (.fork (.fork (.fork (.fork (.fork (leaf 59928820162629) (leaf 59929625501773)) (.fork (leaf 59929625468997) (.fork (leaf 100344827939109294114947140) (leaf 100344237589254090412032012)))) (.fork (.fork (leaf 100344827885064449117683724) (.fork (leaf 100344827939109294114947084) (leaf 100344827939109294114897932))) (.fork (leaf 114912724033677) (.fork (leaf 130306155323533) (leaf 131405666967751))))) (.fork (.fork (.fork (leaf 114912858267791) (leaf 122609573945487)) (.fork (leaf 131405666967695) (.fork (leaf 139639713815582235803861190) (leaf 139639123456720932223631502)))) (.fork (.fork (leaf 139639713815582235803828366) (.fork (leaf 139639713815581685712470158) (leaf 1712209))) (.fork (leaf 62127843418185) (.fork (leaf 62127843418129) (leaf 62127843385361)))))) (.fork (.fork (.fork (.fork (leaf 123709085573325) (leaf 123709085573321)) (.fork (leaf 123709085556937) (.fork (leaf 102158438020456222074355730) (leaf 140848787191137255437123730)))) (.fork (.fork (leaf 1744981) (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852))) (.fork (leaf 102762974708232082422267924) (.fork (leaf 102762974726248130400518164) (leaf 121510330785989))))) (.fork (.fork (.fork (leaf 134705007206611) (leaf 121510330671253)) (.fork (leaf 134705007206549) (.fork (leaf 141453323896930263274913940) (leaf 135804653068487)))) (.fork (.fork (leaf 122609976533143) (.fork (leaf 135804653068439) (leaf 135804116066455))) (.fork (leaf 142057860602721072089546950) (.fork (leaf 142056975131983386175389846) (leaf 142057860602721072089546902)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 142057860575698924233867414) (leaf 142057860602721072089448598)) (.fork (leaf 1777753) (.fork (leaf 66526426865737) (leaf 66526426865689)))) (.fork (.fork (leaf 66526426767385) (leaf 103971162662587912732344344)) (.fork (leaf 103972048137830297584074776) (.fork (leaf 123709622509781) (leaf 119311441764505))))) (.fork (.fork (.fork (leaf 123709622509769) (leaf 136904298930391)) (.fork (leaf 123709622509721) (.fork (leaf 119311441666201) (leaf 136903762043033)))) (.fork (.fork (leaf 123709622493385) (.fork (leaf 123709622493337) (leaf 136904298930377))) (.fork (leaf 123709622395033) (.fork (leaf 136904298930329) (leaf 1794139)))))) (.fork (.fork (.fork (.fork (leaf 67626206978075) (leaf 67626072694811)) (.fork (leaf 67626072629275) (.fork (leaf 138003542139035) (leaf 138003676356763)))) (.fork (.fork (leaf 138003407855771) (.fork (leaf 1810525) (leaf 68725718491165))) (.fork (leaf 105181121531399715726983196) (.fork (leaf 123709890928845) (leaf 139103322218709))))) (.fork (.fork (.fork (leaf 123709890928797) (leaf 123709890863261)) (.fork (leaf 139103322218653) (.fork (leaf 139103053717661) (leaf 143871470688569400049107100)))) (.fork (.fork (leaf 1826911) (.fork (leaf 123710025162959) (leaf 140202833862871))) (.fork (leaf 123710025162911) (.fork (leaf 140202833862863) (leaf 123710025097375))))))) (.fork (.fork (.fork (.fork (.fork (leaf 140202833862815) (leaf 140202699579599)) (.fork (leaf 123710025212113) (.fork (leaf 145080544100153216969933008) (leaf 145079400388508748315492512)))) (.fork (.fork (leaf 145080544100153216969932960) (.fork (leaf 145080544100153216701431968) (leaf 145080544100152117189804192))) (.fork (leaf 226) (.fork (leaf 6913040483) (leaf 7181459523))))) (.fork (.fork (.fork (leaf 7181459491) (leaf 7718330435)) (.fork (leaf 7718330403) (.fork (leaf 876496006111077417330701516834) (leaf 15504023779)))) (.fork (.fork (leaf 15772459235) (.fork (leaf 15369789603) (leaf 15504007331))) (.fork (leaf 16309379299) (.fork (leaf 15772442787) (leaf 16309313699)))))) (.fork (.fork (.fork (.fork (leaf 1193447346517305449837751713954) (leaf 1876069)) (.fork (leaf 64328745918563) (.fork (leaf 59930162520133) (leaf 64328209031237)))) (.fork (.fork (leaf 64328209031205) (.fork (leaf 55531981545509) (leaf 107598678076773038304034852))) (.fork (leaf 130307766132963) (.fork (leaf 134705812644067) (leaf 128108474425541))))) (.fork (.fork (.fork (leaf 128108474425509) (leaf 134706081079523)) (.fork (leaf 130307497681093) (.fork (leaf 130307497681061) (leaf 134705544192197)))) (.fork (.fork (leaf 134705544192165) (.fork (leaf 146289027247455171178430628) (leaf 1892455))) (.fork (leaf 65428391780451) (.fork (leaf 61029808365607) (leaf 65427854876743)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 65427854876711) (leaf 108203214782563847118569510)) (.fork (leaf 131407277777123) (.fork (leaf 135805324288227) (leaf 128108608643271)))) (.fork (.fork (leaf 128108608643239) (leaf 135805726941411)) (.fork (leaf 135805190037703) (.fork (leaf 135805190037671) (leaf 146893563953245979992965286))))) (.fork (.fork (.fork (leaf 1908841) (leaf 66528037642343)) (.fork (leaf 62129454243913) (.fork (leaf 62129454243881) (leaf 66528037642341)))) (.fork (.fork (leaf 62129454227529) (.fork (leaf 62129454227497) (leaf 66528037642313))) (.fork (leaf 66528037642281) (.fork (leaf 62129453998121) (leaf 136904835915977)))))) (.fork (.fork (.fork (.fork (leaf 136904835899593) (leaf 147498100659037338362216616)) (.fork (leaf 147498100659037338361987240) (.fork (leaf 147498100659037338227769512) (leaf 1925227)))) (.fork (.fork (leaf 67627280851043) (.fork (leaf 67627415068771) (leaf 138004616012003))) (.fork (leaf 138004481728683) (.fork (leaf 1941613) (leaf 68727060930661))))) (.fork (.fork (.fork (leaf 62129722662989) (leaf 68727060930637)) (.fork (leaf 68727060930605) (.fork (leaf 62129722466349) (leaf 139104127393965)))) (.fork (.fork (leaf 148707174052606756505026764) (.fork (leaf 1957999) (leaf 69826572574823))) (.fork (leaf 62129856897103) (.fork (leaf 62129856897071) (leaf 69826572574799))))))) (.fork (.fork (.fork (.fork (.fork (leaf 69826572574767) (leaf 140203773452495)) (.fork (leaf 140203773255855) (.fork (leaf 1974385) (leaf 111225898279995991999184976)))) (.fork (.fork (leaf 111225898279995991999184944) (.fork (leaf 111225344864161882050265136) (leaf 111225898279995991998988336))) (.fork (leaf 111225898279995991730552880) (.fork (leaf 111225898279994892218925104) (leaf 1990771))))) (.fork (.fork (.fork (leaf 67627817787491) (leaf 67627952005219)) (.fork (leaf 67627683438675) (.fork (leaf 67627683438643) (leaf 138005152948451)))) (.fork (.fork (leaf 138005287166179) (.fork (leaf 138005018599635) (leaf 138005018599603))) (.fork (leaf 2007157) (.fork (leaf 68727597867109) (leaf 68727597867093)))))) (.fork (.fork (.fork (.fork (leaf 68727597867061) (leaf 66528306045013)) (.fork (leaf 66528306044981) (.fork (leaf 66528305913909) (leaf 64328208916533)))) (.fork (.fork (leaf 112434676557187077582389332) (.fork (leaf 139104933028069) (leaf 139104933028053))) (.fork (leaf 139104933028021) (.fork (leaf 136905641074869) (leaf 139104664461525))))) (.fork (.fork (.fork (leaf 139104664330421) (leaf 134705544077493)) (.fork (leaf 151124878140404171691163828) (.fork (leaf 151125025714356761367576756) (leaf 2023543)))) (.fork (.fork (leaf 69827109511271) (.fork (leaf 69827109511223) (leaf 66528440279095))) (.fork (leaf 69826975162423) (.fork (leaf 113039213253971786519593046) (leaf 113039213253971786519593014))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 113039213249465437307715638) (leaf 140204444672231)) (.fork (leaf 140204444672215) (.fork (leaf 136905775440087) (leaf 136905775440055)))) (.fork (.fork (leaf 136905775308983) (leaf 140204310323415)) (.fork (leaf 140204310192311) (.fork (leaf 135805189939383) (leaf 151729562424653919393988790))))) (.fork (.fork (.fork (leaf 2039929) (leaf 113643749955258445950943320)) (.fork (leaf 113643749955258445950943288) (.fork (leaf 113643491687329514818043960) (leaf 113643749955258445145505848)))) (.fork (.fork (leaf 113643749955257345633878072) (.fork (leaf 136905775554793) (leaf 152334099125940578825207992))) (.fork (leaf 152334099125940578019901624) (.fork (leaf 152334099125939478508273848) (leaf 122)))))) (.fork (.fork (.fork (.fork (leaf 250) (leaf 8523849851)) (.fork (leaf 8389615731) (.fork (leaf 8255332459) (leaf 8255332443)))) (.fork (.fork (leaf 8255332411) (.fork (leaf 8255135803) (leaf 935920755438411884356153589818))) (.fork (leaf 17114833147) (.fork (leaf 16980599019) (leaf 16980599003))))) (.fork (.fork (.fork (leaf 16846315739) (leaf 16846250203)) (.fork (leaf 1252872095844639916863203786938) (.fork (leaf 2072701) (leaf 68727732084845)))) (.fork (.fork (leaf 68727732084797) (.fork (leaf 68727732019293) (leaf 68727732019261))) (.fork (leaf 114852675792886373586534460) (.fork (leaf 139105067245805) (leaf 139105067245789))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139105067180253) (leaf 139105067049149)) (.fork (leaf 153543024963568506460930236) (.fork (leaf 2089087) (leaf 69827243729007)))) (.fork (.fork (leaf 69827243663455) (.fork (leaf 69827243663423) (leaf 115457138711701987074490430))) (.fork (leaf 141304358985951) (.fork (leaf 140204578889951) (leaf 140204578889919))))) (.fork (.fork (.fork (leaf 140204578824383) (leaf 140204578693311)) (.fork (leaf 154147487882384119948886206) (.fork (leaf 2105473) (leaf 70927023743041)))) (.fork (.fork (leaf 70926889525313) (.fork (leaf 70926621089857) (leaf 141304358969537))) (.fork (leaf 141304358772929) (.fork (leaf 141304224751809) (leaf 141304224555201)))))) (.fork (.fork (.fork (.fork (leaf 141303956119745) (leaf 4210947)) (.fork (leaf 4235779) (.fork (leaf 4243715) (leaf 4268551)))) (.fork (.fork (leaf 4276483) (.fork (leaf 4301323) (leaf 4334095))) (.fork (leaf 4342019) (.fork (leaf 4366867) (leaf 4210959))))) (.fork (.fork (.fork (leaf 4227345) (leaf 4292881)) (.fork (leaf 4342033) (.fork (leaf 4227349) (leaf 4243733)))) (.fork (.fork (leaf 4210967) (.fork (leaf 4227353) (leaf 4276505))) (.fork (leaf 4342041) (.fork (leaf 4210971) (leaf 4292891)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4342043) (leaf 4243749)) (.fork (leaf 4227369) (.fork (leaf 4260137) (leaf 4276521)))) (.fork (.fork (leaf 4309289) (leaf 4210987)) (.fork (leaf 4243757) (.fork (leaf 4210991) (leaf 4210995))))) (.fork (.fork (.fork (leaf 4227381) (leaf 4243765)) (.fork (leaf 4325685) (.fork (leaf 4210999) (leaf 4260151)))) (.fork (.fork (leaf 4243773) (.fork (leaf 4227393) (leaf 4292929))) (.fork (leaf 4325697) (.fork (leaf 4227397) (leaf 4211015)))))) (.fork (.fork (.fork (.fork (leaf 4227401) (leaf 4276553)) (.fork (leaf 4309321) (.fork (leaf 4211019) (leaf 4227405)))) (.fork (.fork (leaf 4243789) (.fork (leaf 4211027) (leaf 4227413))) (.fork (leaf 4243797) (.fork (leaf 4227417) (leaf 4260185))))) (.fork (.fork (.fork (leaf 4276569) (leaf 4342105)) (.fork (leaf 4227421) (.fork (leaf 4243805) (leaf 4211043)))) (.fork (.fork (leaf 4243811) (.fork (leaf 4276579) (leaf 4358499))) (.fork (leaf 4227429) (.fork (leaf 4243813) (leaf 4309349))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4211047) (leaf 4227441)) (.fork (leaf 4260209) (.fork (leaf 4292977) (leaf 4309361)))) (.fork (.fork (leaf 4358513) (.fork (leaf 4227445) (leaf 4260215))) (.fork (leaf 4227449) (.fork (leaf 4260217) (leaf 4276601))))) (.fork (.fork (.fork (leaf 4325753) (leaf 4358521)) (.fork (leaf 4211067) (.fork (leaf 4243835) (leaf 4292987)))) (.fork (.fork (leaf 4358523) (.fork (leaf 4243837) (leaf 4211071))) (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451)))))) (.fork (.fork (.fork (.fork (leaf 4465183) (leaf 4473219)) (.fork (leaf 4497955) (.fork (leaf 4505987) (leaf 4530727)))) (.fork (.fork (leaf 4538755) (.fork (leaf 4563499) (leaf 4440453))) (.fork (leaf 4407687) (.fork (leaf 4489613) (leaf 4407695))))) (.fork (.fork (.fork (leaf 4424089) (leaf 4456857)) (.fork (leaf 4473241) (.fork (leaf 4522393) (leaf 4538777)))) (.fork (.fork (leaf 4407707) (.fork (leaf 4489627) (leaf 4538779))) (.fork (leaf 4440477) (.fork (leaf 4407711) (leaf 4489631))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4424101) (leaf 4440485)) (.fork (leaf 4407719) (.fork (leaf 4407723) (leaf 4489643)))) (.fork (.fork (leaf 4424109) (leaf 4440493)) (.fork (leaf 4407727) (.fork (leaf 4456879) (leaf 4407731))))) (.fork (.fork (.fork (leaf 4440501) (leaf 4407735)) (.fork (leaf 4456887) (.fork (leaf 4424125) (leaf 4440509)))) (.fork (.fork (leaf 4489661) (.fork (leaf 4407743) (leaf 4456895))) (.fork (leaf 4424129) (.fork (leaf 4456897) (leaf 4489665)))))) (.fork (.fork (.fork (.fork (leaf 4555201) (leaf 4424133)) (.fork (leaf 4440517) (.fork (leaf 4473285) (leaf 4424137)))) (.fork (.fork (leaf 4473289) (.fork (leaf 4506057) (leaf 4407755))) (.fork (leaf 4506059) (.fork (leaf 4407759) (leaf 4456911))))) (.fork (.fork (.fork (leaf 4407763) (leaf 4522451)) (.fork (leaf 4440533) (.fork (leaf 4407767) (leaf 4456919)))) (.fork (.fork (leaf 4424157) (.fork (leaf 4440541) (leaf 4424161))) (.fork (leaf 4456929) (.fork (leaf 4489697) (leaf 4538849))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4407779) (leaf 4473315)) (.fork (leaf 4555235) (.fork (leaf 4440549) (leaf 4407783)))) (.fork (.fork (leaf 4473321) (leaf 4506089)) (.fork (leaf 4440557) (.fork (leaf 4424181) (leaf 4440565))))) (.fork (.fork (.fork (leaf 4473333) (leaf 4407799)) (.fork (leaf 4456951) (.fork (leaf 4424185) (leaf 4456953)))) (.fork (.fork (leaf 4473337) (.fork (leaf 4522489) (leaf 4555257))) (.fork (leaf 4407803) (.fork (leaf 4440571) (leaf 4489723)))))) (.fork (.fork (.fork (.fork (leaf 4522491) (leaf 4555259)) (.fork (leaf 4424189) (.fork (leaf 4440573) (leaf 4407807)))) (.fork (.fork (leaf 4489727) (.fork (leaf 1204235) (leaf 1138707))) (.fork (leaf 10200743947) (.fork (leaf 1335307) (leaf 1138723))))) (.fork (.fork (.fork (leaf 11543085067) (leaf 11677319179)) (.fork (leaf 12080021515) (.fork (leaf 12214255627) (leaf 483339)))) (.fork (.fork (leaf 1531915) (.fork (leaf 1138747) (leaf 1597451))) (.fork (leaf 1138755) (.fork (leaf 13422362635) (leaf 14227767307)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 745483) (leaf 1794059)) (.fork (leaf 1138779) (.fork (leaf 15033171979) (leaf 876555)))) (.fork (.fork (leaf 1925131) (leaf 1138795)) (.fork (leaf 942091) (.fork (leaf 1990667) (leaf 1138803))))) (.fork (.fork (.fork (leaf 16643981323) (leaf 10200743955)) (.fork (leaf 286739) (.fork (leaf 1335315) (leaf 1204259)))) (.fork (.fork (leaf 1335443) (.fork (leaf 12080021523) (leaf 12214255635))) (.fork (leaf 483347) (.fork (leaf 1531923) (leaf 1204283)))))) (.fork (.fork (.fork (.fork (leaf 548883) (leaf 1597459)) (.fork (leaf 1204291) (.fork (leaf 13422362643) (leaf 13422977096)))) (.fork (.fork (leaf 14227767315) (.fork (leaf 745491) (leaf 1794067))) (.fork (leaf 1204315) (.fork (leaf 15033171987) (leaf 876563))))) (.fork (.fork (.fork (leaf 1925139) (leaf 1204331)) (.fork (leaf 942099) (.fork (leaf 1990675) (leaf 1204339)))) (.fork (.fork (leaf 16643981331) (.fork (leaf 10200834072) (leaf 10939990040))) (.fork (leaf 10201030680) (.fork (leaf 10201096216) (leaf 13087473688))))))) (.fork (.fork (.fork (.fork (.fork (leaf 109961363914776) (leaf 10201292824)) (.fork (leaf 10201423896) (.fork (leaf 10201489432) (leaf 11543085091)))) (.fork (.fork (leaf 11677319203) (.fork (leaf 12080021539) (leaf 12214255651))) (.fork (leaf 12215148598) (.fork (leaf 483363) (leaf 1531939))))) (.fork (.fork (.fork (leaf 1335355) (leaf 1597475)) (.fork (leaf 1335363) (.fork (leaf 13422362659) (leaf 13423108168)))) (.fork (.fork (leaf 14227767331) (.fork (leaf 745507) (leaf 1794083))) (.fork (leaf 1335387) (.fork (leaf 1794211) (leaf 15033172003)))))) (.fork (.fork (.fork (.fork (leaf 15033720928) (leaf 876579)) (.fork (leaf 1925155) (.fork (leaf 1335403) (leaf 942115)))) (.fork (.fork (leaf 1990691) (.fork (leaf 1335411) (leaf 16643981347))) (.fork (leaf 16644333688) (.fork (leaf 11543207980) (leaf 11543273516))))) (.fork (.fork (.fork (leaf 109962706092076) (leaf 116559775957036)) (.fork (leaf 11543470124) (.fork (leaf 123156845821996) (leaf 15771992108)))) (.fork (.fork (leaf 11543666732) (.fork (leaf 136350985551916) (leaf 11677491246))) (.fork (leaf 109962840309806) (.fork (leaf 116559910174766) (leaf 123156980039726))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 15772008494) (leaf 136351119769646)) (.fork (leaf 100067638165556) (.fork (leaf 12080078900) (leaf 12080144436)))) (.fork (.fork (leaf 109963242962996) (leaf 116560312827956)) (.fork (leaf 12080341044) (.fork (leaf 123157382692916) (leaf 12080472116))))) (.fork (.fork (.fork (leaf 15772057652) (leaf 12080537652)) (.fork (leaf 12214296630) (.fork (leaf 12214362166) (leaf 109963377180726)))) (.fork (.fork (leaf 12214558774) (.fork (leaf 14698332214) (leaf 123157516910646))) (.fork (leaf 15772074038) (.fork (leaf 16308944950) (leaf 136351656640566)))))) (.fork (.fork (.fork (.fork (leaf 548923) (leaf 1597499)) (.fork (leaf 1531971) (.fork (leaf 13422362683) (leaf 13423304776)))) (.fork (.fork (leaf 14227767355) (.fork (leaf 1794107) (leaf 1531995))) (.fork (leaf 15033172027) (.fork (leaf 876603) (leaf 1925179))))) (.fork (.fork (.fork (leaf 1532011) (leaf 1990715)) (.fork (leaf 1532019) (.fork (leaf 16643981371) (leaf 13422362691)))) (.fork (.fork (leaf 13423370312) (.fork (leaf 14227767363) (leaf 745539))) (.fork (leaf 1794115) (.fork (leaf 1597531) (leaf 15033172035))))))) (.fork (.fork (.fork (.fork (.fork (leaf 876611) (leaf 1925187)) (.fork (leaf 1597547) (.fork (leaf 942147) (leaf 1990723)))) (.fork (.fork (leaf 1597555) (.fork (leaf 16643981379) (leaf 16644595832))) (.fork (leaf 116561655005256) (.fork (leaf 13422518344) (leaf 14698479688))))) (.fork (.fork (.fork (leaf 123158724870216) (leaf 13422649416)) (.fork (leaf 15772221512) (.fork (leaf 13422714952) (leaf 16309092424)))) (.fork (.fork (leaf 136352864600136) (.fork (leaf 14227824724) (leaf 123159530176596))) (.fork (leaf 14227955796) (.fork (leaf 15772319828) (leaf 14228021332)))))) (.fork (.fork (.fork (.fork (leaf 15033172059) (leaf 15034179680)) (.fork (leaf 876635) (.fork (leaf 1925211) (leaf 1794155)))) (.fork (.fork (leaf 942171) (.fork (leaf 1990747) (leaf 1794163))) (.fork (leaf 16643981403) (.fork (leaf 16644792440) (leaf 15033262176))))) (.fork (.fork (.fork (leaf 15772418144) (leaf 15033327712)) (.fork (leaf 16309289056) (.fork (leaf 136354475212896) (leaf 1990763)))) (.fork (.fork (leaf 1925235) (.fork (leaf 16643981419) (leaf 16644923512))) (.fork (leaf 16643981427) (.fork (leaf 16644989048) (leaf 97)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 469803011) (leaf 2348851203)) (.fork (leaf 4496334851) (.fork (leaf 738254851) (leaf 2348867587)))) (.fork (.fork (leaf 4496351235) (leaf 11545744547843)) (.fork (leaf 20341837570051) (.fork (leaf 37934023614467) (leaf 20342374440963))))) (.fork (.fork (.fork (leaf 37934560485379) (leaf 37935634227203)) (.fork (leaf 78582687194285503361908741) (.fork (leaf 77524764762243) (leaf 81922811273347)))) (.fork (.fork (leaf 90718904295555) (.fork (leaf 90719172731011) (leaf 12645390409731))) (.fork (leaf 21441483431939) (.fork (leaf 39033669476355) (leaf 21442020302851)))))) (.fork (.fork (.fork (.fork (leaf 39035280089091) (leaf 79187223900077411688054791)) (.fork (leaf 78624276406403) (.fork (leaf 83022322917507) (leaf 91818415939715)))) (.fork (.fork (leaf 109410601984131) (.fork (leaf 118480929112868742923075716) (leaf 118482109776547054372307076))) (.fork (leaf 8247209713667) (.fork (leaf 23641312026627) (leaf 15944059559941))))) (.fork (.fork (.fork (leaf 24740152582149) (leaf 42332338626565)) (.fork (leaf 24740957921293) (.fork (leaf 42334217674757) (leaf 112711552835717)))) (.fork (.fork (leaf 112711552966797) (.fork (leaf 119691183116071077963448452) (leaf 1171471))) (.fork (leaf 25839664226311) (.fork (leaf 43431850270727) (leaf 43432789811215))))))) (.fork (.fork (.fork (.fork (.fork (leaf 43433863553039) (leaf 96217938911367)) (.fork (leaf 113811198828687) (.fork (leaf 82208726765350394861289480) (leaf 82209907429028706310520840)))) (.fork (.fork (leaf 82209907429036952849072136) (.fork (leaf 82209907429036952849055752) (leaf 85222151577731))) (.fork (leaf 85222285795459) (.fork (leaf 98416693764227) (leaf 15944596496389))))) (.fork (.fork (.fork (leaf 29139004497941) (leaf 46731190542357)) (.fork (leaf 29138736029701) (.fork (leaf 46730922074117) (leaf 46732801187861)))) (.fork (.fork (leaf 83418980840614172431630340) (.fork (leaf 83418980840616371454885892) (leaf 122108149311589196837830788))) (.fork (leaf 122109329903209914249134212) (.fork (leaf 17044108140551) (leaf 30238650343447)))))) (.fork (.fork (.fork (.fork (leaf 30238247673863) (leaf 84023517546408279781031942)) (.fork (leaf 118209782210711) (.fork (leaf 122712686017380005652349062) (leaf 84626873552489231146975240)))) (.fork (.fork (leaf 84628054144109948558278664) (.fork (leaf 84628054252196339615170568) (leaf 84628054252200188107210760))) (.fork (leaf 84628054252200188107194376) (.fork (leaf 1946378259) (leaf 6107144219))))) (.fork (.fork (.fork (leaf 2080595987) (leaf 6107160603)) (.fork (leaf 15944730714125) (.fork (leaf 33537051025429) (leaf 51129237069845)))) (.fork (.fork (leaf 51131384569883) (.fork (leaf 85837127663781805736230924) (leaf 17044242358287))) (.fork (leaf 52228882915351) (.fork (leaf 34636696870927) (leaf 86441664369572614550765582)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 35736342749209) (leaf 35736342732825)) (.fork (leaf 24741763391493) (.fork (leaf 55528357437477) (leaf 55528088969221)))) (.fork (.fork (leaf 1368103) (leaf 30239724216359)) (.fork (leaf 25841275035655) (.fork (leaf 56628003282983) (leaf 30239321546759))))) (.fork (.fork (.fork (leaf 56627600613383) (leaf 88859811120685952352403462)) (.fork (leaf 31338833174565) (.fork (leaf 89464347790445215167578120) (leaf 89464347826477860678582280)))) (.fork (.fork (leaf 89464347826477860678565896) (.fork (leaf 1417261) (leaf 33538124898341))) (.fork (leaf 59926403964965) (.fork (leaf 59927477723179) (leaf 59926403964941)))))) (.fork (.fork (.fork (.fork (leaf 59927477723173) (leaf 90673421238059478307602444)) (.fork (leaf 61027123585063) (.fork (leaf 61026049777679) (leaf 61027123585039)))) (.fork (.fork (leaf 91276186993368266130636814) (.fork (leaf 91277957880799342247591950) (leaf 131403384971407))) (.fork (leaf 129968307114532419996532878) (.fork (leaf 130572843752768134553338000) (leaf 1482805))))) (.fork (.fork (.fork (leaf 33538661834789) (leaf 64325524299813)) (.fork (leaf 64325524299797) (.fork (leaf 64324987297813) (leaf 34638307680295)))) (.fork (.fork (leaf 65425170161715) (.fork (leaf 34638307581975) (leaf 65425170161703))) (.fork (leaf 65424633159703) (.fork (leaf 135802505322675) (leaf 132384387839312852956790934))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1548349) (leaf 35738221912093)) (.fork (leaf 68723839311917) (.fork (leaf 68723839311901) (leaf 106115557138605)))) (.fork (.fork (leaf 35738356211759) (.fork (leaf 35738356146207) (leaf 69823350956063))) (.fork (leaf 106115691307167) (.fork (leaf 4362592317) (leaf 4362575929))))) (.fork (.fork (.fork (leaf 4362543153) (leaf 12953575601)) (.fork (leaf 12953575585) (.fork (leaf 12953559201) (leaf 55530505183301)))) (.fork (.fork (leaf 42336097181701) (.fork (leaf 46734143692805) (leaf 55530236715013))) (.fork (leaf 117111747289221) (.fork (leaf 56630151028807) (leaf 43435608825863)))))) (.fork (.fork (.fork (.fork (leaf 56629748359175) (leaf 48933166964805)) (.fork (leaf 99135754491495030974873608) (.fork (leaf 99135754527523827993837576) (leaf 99135754527527676485877768)))) (.fork (.fork (leaf 99135754527527676485861384) (.fork (leaf 51132458639373) (leaf 59928551661581))) (.fork (leaf 100344827939107644646129676) (.fork (leaf 139035177109791426989293708) (leaf 1695823))))) (.fork (.fork (.fork (leaf 100949364644900102929465414) (leaf 100948774286038799349235726)) (.fork (leaf 100949364644900102929465358) (.fork (leaf 62127843434573) (leaf 62127843434569)))) (.fork (.fork (leaf 64327672078421) (.fork (leaf 64327403610181) (leaf 64327135043605))) (.fork (leaf 102762974726248130400632900) (.fork (leaf 121510330785941) (leaf 134704470319253)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141452438435198677238186132) (leaf 135804116164759)) (.fork (leaf 67626341195803) (.fork (leaf 68725718556749) (leaf 139103322218701)))) (.fork (.fork (leaf 105784551419033653416149022) (leaf 145080544100153216969867424)) (.fork (leaf 7181475939) (.fork (leaf 7718346851) (leaf 6778806339))))) (.fork (.fork (.fork (leaf 6778806307) (leaf 7181492323)) (.fork (leaf 7718363235) (.fork (leaf 6913024067) (leaf 6913024035)))) (.fork (.fork (leaf 7718396003) (.fork (leaf 6644326435) (leaf 59930162520101))) (.fork (leaf 61029942616163) (.fork (leaf 61029808365639) (leaf 56631493189671)))))) (.fork (.fork (.fork (.fork (leaf 131407143526599) (leaf 61030211084387)) (.fork (leaf 67627146567755) (.fork (leaf 67627146567723) (leaf 62129722662957)))) (.fork (.fork (leaf 139104127590605) (.fork (leaf 62129856700463) (leaf 110621361574202983892762670))) (.fork (leaf 131407143362735) (.fork (leaf 70926084202605) (leaf 68727329169461))))) (.fork (.fork (.fork (leaf 112434676543674628493180980) (leaf 136905641205973)) (.fork (leaf 139104664461493) (.fork (leaf 66528440393817) (leaf 8389615723)))) (.fork (.fork (leaf 8389615707) (.fork (leaf 8523833451) (leaf 8523833435))) (.fork (leaf 8523833403) (.fork (leaf 8255266907) (leaf 8255266875))))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727732084829) (leaf 68727731888189)) (.fork (leaf 69827243728991) (.fork (leaf 69827243728959) (leaf 140204578889967)))) (.fork (.fork (leaf 4243717) (.fork (leaf 4210951) (leaf 4260111))) (.fork (leaf 4260113) (.fork (leaf 4309265) (leaf 4260121))))) (.fork (.fork (.fork (leaf 4325657) (leaf 4243739)) (.fork (leaf 4227357) (.fork (leaf 4260127) (leaf 4227365)))) (.fork (.fork (leaf 4210983) (.fork (leaf 4260135) (leaf 4358441))) (.fork (leaf 4309291) (.fork (leaf 4227373) (leaf 4260143)))))) (.fork (.fork (.fork (.fork (leaf 4276531) (leaf 4227389)) (.fork (leaf 4260161) (.fork (leaf 4243781) (leaf 4260167)))) (.fork (.fork (leaf 4260169) (.fork (leaf 4342089) (leaf 4292941))) (.fork (leaf 4211023) (.fork (leaf 4260175) (leaf 4276565))))) (.fork (.fork (.fork (leaf 4211039) (leaf 4211055)) (.fork (leaf 4260207) (.fork (leaf 4243829) (leaf 4211063)))) (.fork (.fork (leaf 4325755) (.fork (leaf 4227453) (leaf 4424073))) (.fork (leaf 4473225) (.fork (leaf 4424077) (leaf 4456847))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4424085) (leaf 4473237)) (.fork (leaf 4473239) (.fork (leaf 4440475) (leaf 4522395)))) (.fork (.fork (leaf 4456863) (leaf 4522399)) (.fork (leaf 4473255) (.fork (leaf 4506027) (leaf 4506031))))) (.fork (.fork (.fork (leaf 4489649) (leaf 4473267)) (.fork (leaf 4424117) (.fork (leaf 4473269) (leaf 4473271)))) (.fork (.fork (leaf 4424141) (.fork (leaf 4440525) (leaf 4473299))) (.fork (leaf 4424149) (.fork (leaf 4473301) (leaf 4473303)))))) (.fork (.fork (.fork (.fork (leaf 4424165) (leaf 4473317)) (.fork (leaf 4424169) (.fork (leaf 4424173) (leaf 4456959)))) (.fork (.fork (leaf 286731) (.fork (leaf 1532043) (leaf 548875))) (.fork (leaf 10201751576) (.fork (leaf 11543085075) (leaf 11677319187))))) (.fork (.fork (.fork (leaf 11678146606) (leaf 12080799796)) (.fork (leaf 12215017526) (.fork (leaf 1532051) (leaf 14228283476)))) (.fork (.fork (leaf 12550602776) (.fork (leaf 1532067) (leaf 11543601196))) (.fork (leaf 11677425710) (.fork (leaf 13087653934) (leaf 11677687854))))))) (.fork (.fork (.fork (.fork (.fork (leaf 11677818926) (leaf 11677884462)) (.fork (leaf 12214689846) (.fork (leaf 1597627) (leaf 14228611156)))) (.fork (.fork (leaf 942139) (.fork (leaf 1990843) (leaf 13087318147))) (.fork (leaf 108311090339971) (.fork (leaf 118482109776551452888604806) (leaf 118482109776551452888604804))))) (.fork (.fork (.fork (leaf 119691183188128672001376388) (leaf 116008879808643)) (.fork (leaf 46732801155093) (.fork (leaf 99516339626117) (leaf 122109330011298504329281668)))) (.fork (.fork (leaf 118209782145159) (.fork (leaf 48929945346069) (leaf 84122774184073))) (.fork (leaf 3959676955) (.fork (leaf 33537051025421) (leaf 87421577519247)))))) (.fork (.fork (.fork (.fork (leaf 106113677910169) (leaf 106113677893785)) (.fork (leaf 21442960056323) (.fork (leaf 124805644050563) (leaf 99517413499013)))) (.fork (.fork (leaf 127005875364007) (.fork (leaf 57727112241189) (leaf 89462576903014139050622984))) (.fork (leaf 59926403915789) (.fork (leaf 59927477723149) (leaf 90671650296583557193433100))))) (.fork (.fork (.fork (leaf 130304007577765) (leaf 129363770408739961713229964)) (.fork (leaf 105015105904783) (.fork (leaf 131404458746027) (leaf 131177380472073041120346258)))) (.fork (.fork (leaf 29140480991253) (.fork (leaf 33538661720085) (leaf 134702322573477))) (.fork (leaf 131781917195880447467733156) (.fork (leaf 35737953542169) (leaf 138001394393243)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138001528610971) (leaf 96114251522628260181950494)) (.fork (leaf 4362477601) (.fork (leaf 12953559217) (leaf 124808731320451)))) (.fork (.fork (leaf 136617030286625992909299906) (leaf 1630279)) (.fork (leaf 127008023109831) (.fork (leaf 128107132035209) (leaf 59928551710789))))) (.fork (.fork (.fork (leaf 59929625468941) (leaf 61028197556295)) (.fork (leaf 61028197523471) (.fork (leaf 139639713752531290929283214) (leaf 62127843434513)))) (.fork (.fork (leaf 51133264076821) (.fork (leaf 102762974726246480931749908) (leaf 141453323896930263275028676))) (.fork (leaf 141453323878914215296663700) (.fork (leaf 135804653068499) (leaf 48933972287513)))))) (.fork (.fork (.fork (.fork (leaf 103972048137830297584173128) (leaf 103972048137830297584173080)) (.fork (leaf 123710025113761) (.fork (leaf 123709890896033) (leaf 15369789635)))) (.fork (.fork (leaf 15772475619) (.fork (leaf 15504007363) (leaf 147497805479605312215908520))) (.fork (leaf 148706731317236538923385004) (.fork (leaf 140203773452463) (leaf 62129856946257))))) (.fork (.fork (.fork (leaf 70926084186217) (leaf 70926084153425)) (.fork (leaf 68727329300533) (.fork (leaf 112434676557187077582389300) (leaf 112434528969722038816768052)))) (.fork (.fork (leaf 136905641205941) (.fork (leaf 140204444672183) (leaf 152334099125940578825339064))) (.fork (leaf 8389615675) (.fork (leaf 8523833459) (leaf 4260119))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4325659) (leaf 4210975)) (.fork (leaf 4276517) (.fork (leaf 4276519) (leaf 4276535)))) (.fork (.fork (leaf 4211007) (.fork (leaf 4276551) (leaf 4292939))) (.fork (leaf 4325721) (.fork (leaf 4260191) (leaf 4292989))))) (.fork (.fork (.fork (leaf 4260223) (leaf 4473221)) (.fork (leaf 4505993) (.fork (leaf 4440461) (leaf 4489615)))) (.fork (.fork (leaf 4456871) (.fork (leaf 4489645) (leaf 4489675))) (.fork (leaf 4489679) (.fork (leaf 4489693) (leaf 4440547)))))) (.fork (.fork (.fork (.fork (leaf 4506083) (leaf 4489709)) (.fork (leaf 4489725) (.fork (leaf 1794187) (leaf 1794195)))) (.fork (.fork (leaf 98966247473176) (.fork (leaf 100065759117336) (leaf 14698086424))) (.fork (leaf 136349643374616) (.fork (leaf 13087637548) (leaf 16308879406))))) (.fork (.fork (.fork (leaf 136351522422836) (leaf 12550848566)) (.fork (leaf 116560447045686) (.fork (leaf 12214755382) (leaf 1925307)))) (.fork (.fork (leaf 16644530296) (.fork (leaf 1794243) (leaf 1925339))) (.fork (leaf 1990875) (.fork (leaf 98) (leaf 64))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem bankLink {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) bank :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.sepC 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 3 (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.sepC 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.sepC 8 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.sepC 9 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.sepC 10 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.sepC 11 (by decide))), (sz.lift (by decide) (m.upC 11 0 [9, 15, 3] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.pinC 12 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), (sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 14 (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.sepC 15 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 0 [14, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 7, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [11, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), (sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [17, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 1 [29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.sepC 22 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.sepC 23 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 29, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 26 (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.sepC 27 (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 28 (by decide))), (sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.sepC 30 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.pinC 31 1 (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.sepC 32 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.sepC 33 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [38, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 35 (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.sepC 37 (by decide))), (sz.lift (by decide) (m.upC 37 0 [39, 33, 45] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 37 0 [39, 33, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [39, 45, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [39, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 38 1 [39, 34, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 38 1 [39, 34, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [39, 46, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [39, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.sepC 39 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [37, 35, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [37, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 0 [35, 55, 7] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 47] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 35, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 41 (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 45, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 57] (by decide))), (sz.lift (by decide) (m.upC 41 1 [45, 33, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 34, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [46, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 59, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 47] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide))), (sz.lift (by decide) (m.sepC 44 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [40, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.sepC 45 (by decide))), (sz.lift (by decide) (m.upC 45 0 [37, 61, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 37] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 46 (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 38] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 38, 14] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 38, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.sepC 49 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.sepC 50 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 51 (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))), (sz.lift (by decide) (m.sepC 52 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.sepC 54 (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.sepC 55 (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.sepC 56 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.sepC 58 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 59 (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 51] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.pinC 60 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [44, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.sepC 62 (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [63, 60, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.sepC 63 (by decide))), (sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [59, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), (sz.lift (by decide) (m.conC 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.conC 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 6 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), (sz.lift (by decide) (m.bitC 7 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), (sz.lift (by decide) (m.bitC 9 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), (sz.lift (by decide) (m.bitC 12 0 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), (sz.lift (by decide) (m.bitC 17 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), (sz.lift (by decide) (m.bitC 20 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), (sz.lift (by decide) (m.bitC 24 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), (sz.lift (by decide) (m.bitC 25 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), (sz.lift (by decide) (m.bitC 26 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 29 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), (sz.lift (by decide) (m.bitC 34 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), (sz.lift (by decide) (m.bitC 37 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), (sz.lift (by decide) (m.bitC 41 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 0 0 (by decide))), (sz.lift (by decide) (m.bitC 43 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 43 0 2 (by decide))), (sz.lift (by decide) (m.bitC 43 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 49 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), (sz.lift (by decide) (m.bitC 49 0 3 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), (sz.lift (by decide) (m.bitC 55 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), (sz.lift (by decide) (m.bitC 55 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), (sz.lift (by decide) (m.bitC 58 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), (sz.lift (by decide) (m.bitC 59 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), (sz.lift (by decide) (m.bitC 62 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.conC 7 (by decide))), (sz.lift (by decide) (m.bitC 0 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 8 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), (sz.lift (by decide) (m.conC 9 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.bitC 1 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 2 (by decide))), (sz.lift (by decide) (m.bitC 6 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), (sz.lift (by decide) (m.bitC 11 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), (sz.lift (by decide) (m.bitC 11 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 14 1 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), (sz.lift (by decide) (m.bitC 17 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), (sz.lift (by decide) (m.bitC 20 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), (sz.lift (by decide) (m.bitC 21 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), (sz.lift (by decide) (m.bitC 24 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), (sz.lift (by decide) (m.bitC 26 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 1 0 (by decide))), (sz.lift (by decide) (m.bitC 29 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 29 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), (sz.lift (by decide) (m.bitC 30 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 4 (by decide))), (sz.lift (by decide) (m.bitC 33 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), (sz.lift (by decide) (m.bitC 36 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), (sz.lift (by decide) (m.bitC 38 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), (sz.lift (by decide) (m.bitC 40 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), (sz.lift (by decide) (m.bitC 42 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), (sz.lift (by decide) (m.bitC 47 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 2 (by decide))), (sz.lift (by decide) (m.bitC 47 1 4 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 1 1 (by decide))), (sz.lift (by decide) (m.bitC 50 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 51 1 2 (by decide))), (sz.lift (by decide) (m.bitC 51 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), (sz.lift (by decide) (m.bitC 57 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 57 1 2 (by decide))), (sz.lift (by decide) (m.bitC 58 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), (sz.lift (by decide) (m.bitC 59 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), (sz.lift (by decide) (m.bitC 60 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), (sz.lift (by decide) (m.bitC 60 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), (sz.lift (by decide) (m.bitC 62 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 1 2 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 8 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 41 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 11 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 47 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 47 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 59 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 47 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 44 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 47 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), extraU1⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))), (sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [5, 6, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [1, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))), (sz.lift (by decide) (m.sepC 6 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 0 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 11, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 18 (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.sepC 21 (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 17, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 53] (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 5, 53] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 21 0 [17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [18, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))), (sz.lift (by decide) (m.sepC 25 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 17] (by decide))), (sz.lift (by decide) (m.upC 25 0 [29, 17, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide))), (sz.lift (by decide) (m.upC 26 0 [30, 18, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 29 (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 33, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [33, 45, 5] (by decide))), (sz.lift (by decide) (m.upC 37 0 [33, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.sepC 38 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [38, 37, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 35, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 0 [43, 45, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [43, 33, 57] (by decide))), (sz.lift (by decide) (m.upC 41 0 [33, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 57, 9] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [41, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 52 0 [53, 54, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 63] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 43] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [52, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 1 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 0 0 (by decide))), (sz.lift (by decide) (m.bitC 6 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), (sz.lift (by decide) (m.bitC 11 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), (sz.lift (by decide) (m.bitC 12 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), (sz.lift (by decide) (m.bitC 17 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), (sz.lift (by decide) (m.bitC 22 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), (sz.lift (by decide) (m.bitC 29 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), (sz.lift (by decide) (m.bitC 34 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 4 (by decide))), (sz.lift (by decide) (m.bitC 37 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), (sz.lift (by decide) (m.bitC 41 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), (sz.lift (by decide) (m.bitC 54 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), (sz.lift (by decide) (m.bitC 58 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), (sz.lift (by decide) (m.bitC 3 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 3 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), (sz.lift (by decide) (m.bitC 6 1 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), (sz.lift (by decide) (m.bitC 9 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 10 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), (sz.lift (by decide) (m.bitC 12 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), (sz.lift (by decide) (m.bitC 14 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), (sz.lift (by decide) (m.bitC 22 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 23 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), (sz.lift (by decide) (m.bitC 26 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), (sz.lift (by decide) (m.bitC 40 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 2 (by decide))), (sz.lift (by decide) (m.bitC 42 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 49 1 0 (by decide))), (sz.lift (by decide) (m.bitC 49 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), (sz.lift (by decide) (m.bitC 62 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 22 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 25] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 9, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [17, 18, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 21 1 [23, 17, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 0 [24, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [29, 17, 9] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 17, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))), (sz.lift (by decide) (m.sepC 34 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [38, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [39, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 33, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 37 0 [45, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 34, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 55, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 0 [43, 45, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 58] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 35, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))), (sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 1 [46, 39, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [45, 39, 15] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 55 0 [53, 51, 63] (by decide))), (sz.lift (by decide) (m.upC 55 0 [51, 63, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide))), (sz.lift (by decide) (m.bitC 10 0 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), (sz.lift (by decide) (m.bitC 14 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 2 (by decide))), (sz.lift (by decide) (m.bitC 26 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 2 (by decide))), (sz.lift (by decide) (m.bitC 36 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 43 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 0 1 (by decide))), (sz.lift (by decide) (m.bitC 61 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), (sz.lift (by decide) (m.bitC 1 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 3 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), (sz.lift (by decide) (m.bitC 6 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), (sz.lift (by decide) (m.bitC 36 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 38 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 3 (by decide))), (sz.lift (by decide) (m.bitC 53 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 2 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), (sz.lift (by decide) (m.pinC 31 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end Packed33Bank.Shared0


namespace Packed33Bank.L0Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed33Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x3fa81faa07d41bd582f500f543ba81bab81750275403a83dab076a036a86b57056a016a87350335604d408d5006a0faae0f5407550daa05aac06a83aaa0d55e0554095500aa0f2ac1ca80caa1a540a55c04a838aa0c5404558215001543f2b83e501e543728172b01ca0eca83650165704ca00ca87a503a5606941a95054af80a5072541928092b044a004a87c503c57038a0d8a82c500c561d140d15028ae091401150f0a070ac0c28142a02141c15c1828082a0814001587f903f940fcbc37c817ca03e41de583790179413c803cb87b903b940dc835cb0572017287397067202728239003961f640f6503b20db2e0b6403650eb206b2c0ac812ca0165f8799039940cc834cb0532013287190319702320432801907e960fa407a50dd2e0ba403a50ed206d2c0b48134a01a41ea5c1d480d4a1aa40aa580a907294194bc0948114a00a41f2583c901c943648164b80c9074941a480a4b0492009287897071203128289008961c240c2502120412e00241fc507e203e2c3788178a03c5f0ee206e281710271601c41ec507620362e1ac40ac501620e62c1988098a08c5c01883e8a0f44074586d102d1406883a8b8351015141288028b0f220722819178291009143888188b02220422801107e1707c203c286e102e1603841d8506c2e0584098500c20f42c1d080d0a1a8582a100a143908190b0242044280217f0f82078281c106c160b0403050e820682e0504090500820f02c1c080c0a0a05c0408380a0c0404058201000143ff01ff381fe06fe417f007f30efc06fc817e7827e007e43df01df3037c0d7c82be00be70e7c067c813e023e600f81f7907bce07781b7905bc01bcc3af01af205780979c02f03cf20e780679869e029e404f3e1c780c79023c043cc00f03f720fb807b9c3770177203b81db9836e016e41373806e07ae41d700d730d5c055c80ae072e7065c025c822e002e61f380f39039cf0d9c059c80ce074e60d380539049c009ce1e380e39031c051cc047038720c39c0870107200381fd983f601f6437b017b380f6077641bb00bb304ec00ec87b67e0ed806d90d6c056cc05b039b20cd804d9c11b001b21f580f5981d606d6416b380d6075641ab00ab304ac00ac879603967032c0d2c8296009661c580c59022cf042c002c87e603e6607981b9905cc01cce1d980d9902cc04ccc03303d320e99c0d3035320a98029987260326409301133802607c641e300e330d8c058c80c67c3a301a32051809198046078641c300c3382860086438301833020c040c800670ff407f481fa06fa60be803e90ef406f4e05e809e900f40f74c1dd00dd21ae9e0ae802e90e740674c09d011d200e81f69c1ed00ed21b680b6980da075a41ad3815a025a402d03cd307340334869a60a6802690e340634c08d010d20069fe1fa80fa903d40dd4c175007521da80da9c0b50135201a81ea983aa01aa4355382aa00aa43950195302540454802a07ca70794039486ca02ca603281d290694f02940494804a078a60e28062905140114e1c280c2902140414c00503f920fc9c0f9037920bc803c98772037240b901393807207b241d900d930d64056480b27c3990199204c808c9803207d241e900e9386d202d2406903a9306a402a48252700a40f248392019261a480a4901240e24e0c48044904240024c3f101f120789e1b880b8901c40ec4c1b100b1209880189c3d101d1206881a8982a200a243913832201224111001130f84078481c206c2705840184874203426050809090084fc3c101c1206080a09808207024181008138202000243fe01fe303f80df882fc701f80ef8837c017c609f001f10f780778e06f01af105780178c39e019e204f1e08f000f10fb807b8c0ee036e20b700371c3ae01ae205700971805c079c41ce3819c069c414e004e30e380638811c021c700380fd883ec01ec61bb00bb101d8f876c036c40b60136300d80f5883ac01ac70d58055880ac072c60cb004b10458e00b01f3107980398c3660166203301d31c1a600a6209300131878c038c40c63c146004621c300c31810c020c400603fa383f401f4437a017a301e80ee88374702e804e8807407b460ed006d10d68c15a005a21cd00cd181340234401a3f87d403d440ea036a305a801a887540354702a804a88054079460e5006510d28e0a5002510e280628c08a010a200501f91c1f200f221b900b9180e4076441b23c0b20132201901e9183a401a443520152380a407244192009230448004887c470788038886c402c4603101d1106880288e091001110f080708c0c2014220211f0e08060881040204600101fe107f003f0e1be00be101f00ef0c1bc00bc209e1c03c03dc20ee006e186b802b8405c039c383380138411c001c30fb007b081d8786d802d8406c03ac306b002b08258005870f3007308198069860a6002610e30e0c60046104300030c3f401f4207a186e802e8407403b4306d002d082687e01a01ea107500350c3540154202a01ca1c1940094208a000a187c803c840e4386c802c8406403a43069002908248004870f10071081880288602201c210610f02100410800807f060fc007c10de005e0e03c01dc106e002e0c138003821ec1c1d800d821ac00ac180b007304198009838230003043e801e8303a00da082d07c06803a820d4005418250005043c801c8381900290404803883062002208210700200fc083e001e061b800b8101c00ec0e0d80058104c000c0c3d001d020681e1a800a8101400e40c1900090208800081c3e001e0207001b0182c000c043a03834001404120002030f000700818060a0002010e000600c080010020001ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x905078983dc41ef21be88fd2c2a441b220ef705ec858923b4b0a0107e8810c413221e248f52c28041e260e0d08fc83e04132204310afc82f6c35820acd022d83f343ad11525850883882324b09c504bc8354a3c4b0cd107c04589613861a25820983464384b0d1b05798332a304b08f30465440961ea20fb08fe2c2f6419860479070c44f16172604030bb04571617aa0aac8ce2c2df41d0511c5850083f4408620d51088044b161f3a0e6c8e62c6314123514c584f58631611e611448862c2c4c13d60beb0479827cc19360b1b08e882e4a228b0f730cd04791613960af3067987ee2248b0cf50e8c47116118e0cdb0203461161ab6043b07a883f422f0b09ad050a85614123a0eec8ac2c26b417ca0f5d050a47a1614620b13048d82c6c11e609f307458252c16960c9b07e587ca41b620429084082f84172604030234468161c620f9b04ad8116c1ab60bdb06a3834ec086213590756477e6153a0afc8afcc10c431a21b1088fcc38c41e26095b0f248356c1f9a0d3b05d386c443d520fb08bbcc10041342175889bcc3f8c123608f307a583b2c1bd20d988b3cc3e84153d1a79869e8568224f30a31058982ae4193e0473022247ee608020b2105508360227731f510741476e617b6043b071d8116c1ab60cdb06638269c1e8e0ea70fcc462e608020a3107b983a2c26320d80899cc341c160e0f07022d8356c1eb60cc704d383d1c154e1f988a1cc3754153d1839874d859a220730f73077982fcc11e609f307f9827ac1d360f6b0b34843422db30fbd078146b66135a08db0eac8336c197a08bd0facc3b1c1dd9175984508360236b30f49044c44d6612e20fb08eacc3e6c12b61e49022d8356c1e4e0ba7093486c4238b30fb107e687aa230b308f306d5441661b420d768fccc26b4111a0ead0556849a42b3308bd065e83bb223330a8d07c8810c22d33043d0fb446a661fe6129987b5839b239330461072b4526616260bbd07de8120a3e331419071e83f741cd9131986f0836c23a330e37058b85684145d111985058242c11e60ff3064d8106c26d1141987b583fcc17e619a08ff4c3f541d3d17e987a3863a237d30d5307e6832b23bd3045b06a3863a233d30f1307cd8256c08b60d5b053382e9c269114e9871a839d231d30bcd0656443a63e920d068fb4c24f41cd9176987c082d24153113698b3483a0a3ad309a706a9455a6174e0d5307a3843223cd30b1d0660459a616260bb30dd0449a61e260d1304898374c11660d528fd4c23cc13e60c9b05f582e4c2b530f7d0741466a613920ce5071047aa6159a0d528b54c387411d60ceb047982bcc19360deb095847ca61462040907f8836c226530bdb022d82dea2a531ac107e8464a616260bbd07de82c0a2c530ac3079a468a61faa0dee8914c38c412b61e4906ad838b41a761b11046683ec227930b0d06d282f922b93040d053283dd4088e0a47022d8396c1a8e0da70fa046326085a0fb08864c28b415591f49822d8269a2e93104106a546d2616fa0b9289a4c10cc1aa51d498200857841b01194987ea82a7a22930fe906ac479261f36095b022d8356c1a8e0ba70fa04612615e60e1a8824c2bcc19d51f8987ff832fc1faa0ede89c4c2bcc19551d89847283dd22b1308f304f5466261fda0bed0f44c104c2d1319d1074146a2611e6088a8944c23cc12951c89866182e4a29130d5b04ad4622616260f730779823cc13e6091b0b0483a6c23611909847983dca22130b93055182cca2c1309eb048d82c0c1f3a0fe28a04c2c4c33e20b0307ce827f41fc60b93048d823cc193519f18589827ac17d608f304f98326c16360b93055183f8a21e30b1307b983bcc11e609f304f58246c1d360b0307f1838cc17251a718209849c61bda0e6c8e38c2c4c11160c8b0545823cc13e60ff3064d82fac11360b0308d8c3f8c08260aa30d58c3d4c172512b185818100c172514b187a182e4a316309ad064e840c23e630f3d059e838fa366304010690832841b011531846f829fc14ae0dff04a78327c1dfe0bb7071f86f441a5d1031874e810ca3fa30b4906a4823e237a30dd50ad044f4612d60e6c8ee8c39b42ba308f304b5467463ea20b1a88e8c230c08251ed18e688346a2da308f3048d46b46123608f307654734615e609aa8a68c33f4086518d186ad810ea21a31a41073647d4613e60bea8ba8c7e041f611b5185168354a26a30e31048283c4c1a760ffb07a382e9c36220fb10556827c4125a09c507e98354a2f230d5b07fd827122723040506a9476462a220d5b0d88466461d660d5288c8c38c4120a0f130496827c41aa609c504d38116c1bf51f1186ad83d1a2e23092d06a946c461e8e0ba70e0083ab22a2309ad05638329c1dda1611870982d741a2512118670836c238231b61048245046120a0ec50e00822b4134e1be1822d8351a27c30a2d0501823522bc30b1307b984b843d411ee1858983a2c364212e1847982ef41f7a18808c70c26b4123a089d068945d8613f20fa88db0c3d44140a0df08eb0c10041e020b970b304458608b60f9b07c0459861626186107de84e8432820b928c30c2c4c1e060a8305de86e861f660b9289d0c2c4c1f7a17c08ad0c7a8433430401075085d023d430b1307b983bcc17e608f304f983fcc13d60e9b07b58708236430b1307458262c1b1608f304f983fcc13d60b6b04cd870863c820b9307d986504150617c185fe839b237830a31068f826fc1b6115c1871683ec233830e3104828382412120fb08d60c2f6c0876045b06ad8269c1e8e1f418e0082ab22e830f2106c046d0614620b13065882ac41725194187d9825f41d051e4185d98100c15051a4186be83a0a24830fd10218833443083045107c04410615e60dea8fc0c116c127517818736836041ed60ff305f94560612e20eac8cc0c3e0423030cd107e847a061afa0e6c8b40c280412b6043b07c0823441fa1188184f583c0a21030479066c811122e030a0104ad810ec1fa204310468844061f220f808f00c3a34143e09bf07df87006120a0f130739835cc1aa5) (ReplayFast.packedGroup 6 0xea70776832f41225102b864d83a6c11e609f304f582dac258a0a828ce5c26b41f3608db022d8336c1e4e0ec70acc8244a31970da30dc54432e194e11a3045e8244a36970a0107188269c174e0467022d8356c19b60bdb04ad82cec08620fd10825c3e041ea2178b84c883ec237170b1307368462c12d60e33088a4462e1cda0ba30c24835aa351709a307368458c1ed60f170845c3fcc17e61fb88b85c38c41f36095b022d8356c17b60d3b021883f44172210248905c2414162608d9045c824e4167217730736825ac1ad60f6b047982bcc1fe609eb070d82fcc15060e3305d18458c1e2e1fb88bb9c3e74150609eb05f5823cc13e60f73064d82c6c38e60a570fdc471ce162609a305518104c12de1c89059746ece08020a31048283ffc16220f11044882ac41aae0d37079b832dc136e090107d0810dc081a16e3046c870cc1172093905db8335c22c609a308f1470ce120a0e570cc984d4c1f3a0e5d0541827ac17d608f304f983b2c19160b1b0c818266419ae0d39071c82edc11ae111d06618104a26a7090507368458c12d60d6b05db823cc15e60d39079c8222c119609cb066b8235c2eea19030f6a82f242a05199384828478c176e0d39079c8335c11ae19130736825ac1ad608f305798222c1396190305cc4644e16260cc907cc83b2c139608f305798222c119609eb054d85dd41d060a830542827f43562091888f1c780c2d120fe28b71c24143cc60b730e0082edc08ce0cdb059d84d8c1faa108289b1c395c147211630d9a8518a22c71c0305894798e22460a8305f5827cc191615a28a31c28242ee91863850084ce43b720be507e8810c41e821e248ad1c690c25860e5688d1c26b4158e0ca70d51c3bb412260d1d07094528e135a0a6505e682f94082a0aad058e8351c2a470eed022d8331a22470efd0d218488c1cad1a2384b283e0224470fd50f61839b4173a0bcd05328630c155a0d47022d8121c1d0e091505aa47b0e12d608f3044584b0e14120fd90bba4530e141209108c61c26b4179a0a6505568351c1e8e045b06ad8331c160e0eed075282f9234870fd50921c2f3431051c4385898334c1ea60b348821c3ff436911f838482822e439311b838711829441c26043107538336c1c751e83852c834141f311a8387ba83f4439070447022d82f6a310713550841c38c4179a1529066883d443d4a0fb08a81c3b6413311903868282c142ee91e0385898236433ca18030e01c617411261e1c8c01c2c4c223a109507be83d4c08260d1b058d82bcc13e60b8b066582fac12320a8304a4811741f9110fd858984af430ba0a3304498787433121ebd07f18104c1d460ac307618335c1c6e08d705fa83c4c17420e570b808356c1e8e0ba70e768354a3d7b091b078d87ab436b912bd8589836b4223a089305a982df4120a0f13074185bd417d60e3704f982c6c1fc6041306518268c19860cd7046b82fd417420e57056885c041fa20d5b05ed82e9c1ace045b06a98111c1f9a0ff907ba854a414aa09b28daec23cc1be60e2b05958119413c9115d8736825ac11e609eb0541810e4312a15748c2ec77b42439105d874d82e4a3f3b14c5078145e7615860e1c8dcec5de4273b0f730779823cc13e609eb0c1c83a0a2d3b0f730e4e83bca253b0b2504f24727611e609f304f583a6c32391f1d8495834ac11e609f3064d82fac323b166905414447633e21bf48f0ec39b42aea111504b54487616260b930c4a823cc12d614d507368104c33a219408ef6c326c1d3608f304f9827ac12360b6b0d3883a0a39db0f4d0c74453b61402090504d6810c417b60fdb021d8116c1cb60d5b07cd8331c15b60cfb07fd83e041dda09c50fe8833023f5b0b130e628531408260e83054183d4c1bda15748f56c246c163608f304f9825ac19360beb0d6682a0a3e5b0a01049d834ec08b60d5b05ed8256c2481112d850083f441be20bdb020884582385b0e2d0656450b6140209ad048183e041dda0fe904de847341c0a09c905ac447361d920e21073482772359b0b1307fe837f4172619410736443361c621f8d07d8824ec1676045b066d8351c08ce0ead0556858341e25124d84d6866341e25144d871883c9c3d1a17508fc6c280412b6043b07e8810c41aa218408cc6c290c1c860e128f46c38c4194e0ea706ad8336c1e8e0e3b055683bc41fa1170d8ac0810c2361b0e31053882dc408620ead0f88810ea3c1b091507aa458361e9a09b506a9822cc1c25140d847e858541d06041d0ee8827aa37eb1575054144fd616260d8305c1837fc17c604730b4445bd608e610c5074144bd61d060a290944827aa31eb08a30709443d6147a0bdd073645dd627aa0e568dbac351c1d591375848283de4372915758589841d417260c9b074d823cc13e6091b05b584b141fc510758589827f41c660e6d0c5a83f8a3b6b0ead055683d3436a111b58200828c416220891048c44ad608261c25048c452d62d520b128c5ac5b4412d510b5851882c4c13720be88d9ac2a2c38e20ff307ce8226c1fc5113585898222c19160a8b0479827cc1fe6096b05f58226c2aaa0fe28deac4f241f0113d58200828c416220f1106e84475614ca0be48f6ac2a1413a20a188d6ac2ab41d5a1cd582168716229ab0b1304b58326c2f291f558761868922eab0d4d065283a5226ab0aad0df0824ea2aab0e330551849c416051e55858983d4c1e8612c50581471561e2609a704b38485220ab11f90216879222f2b14b1073646e56159a043289cac2c4c13d6091b020983f8c16860e330219839f416051c9586a982814138918958c0a82c4a212b0b1305698234c3d111b15871982a0a262b0b1305a58326c27891915847e85852222b1589054147856304a0c9a8b0ac3a0c2e920d28890ac26cc1aa51c158574827542bc9181584f58246c1d060f53020946f96174e13e58f5486c423bcb0f7104e2457961f9219e5858983e2c14960e4b0479827cc1be60c9b05f583c6c1506176587418104c1fc60e330d58455961bf60ffb022d8356c1f36043b0ed2449961c62)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x907058382b1c124e0fd105f2810541b760a7b077d83a1c134e0e6705e082c746d820fa5077683c8c1c5213e10a688354a5b830e310482839c41af20431071482f6c08b60dba9760c2994082936c184d682f94082a0b1d077684f841aba34009660c3c4c74820fd516208706c1ab60ffb07a382e9c66820d5305a9810e45401334187188241414660a2d065683dc4119a09c5056f83fe4283609d9150082df42de93a4187188ee041f620d3b1e20c356c58830fd50e0d8fe041fc62a011820c2c6c16fa13b89fc0c276417b2141b0b80832ba77030905067883f5417aa1c1b134082d4c540209d905ec8506c195e163f05fc825e42f212681848287f7c148a1845051882c4c1e260ba706b38b8041aa60e4d0596828cc13660efd0541827ac1bd608f3057983a2c1e560c9b0655836c41c2a0b93067082df41b292e01878983d1c174e171106564a806223a11629900c28042fd20d5b04ad8789268030a01046883f041ad20e049800c3c4c17b6043b0d608116c1ab60eb304d384f9233ff0e310218825c41d5a0d47022d824ec355514ff871883fec080e0d5b066d810ec118e170c8ebfc38c41ce20f710afc445fe1c621dbf06ad84bac12e208cd021883f6c1c760e5b066d8389c1d4e18f48edfc10ec124e0ca702188693c1c2516bf871882414267e0d5b021d83f4415e20ef104e2871141959133f8718824141ff60f4704e2827c41959163f84ad810ec1fa211c505a882cba307f08fd09ce87ee23fbf0e310482846442ebe0d5b021d87e341fa20af104e282fec080e0e5b066d8251c118e09cd065645d7e120a0f1307fd82e9c3929155f87188468c2ad60d5b0218825c425d5125f8500838c4120a09ad058983c4c1ffe0ca30905840ac2bce08ed0676811f414fa095304cb826fc1ada045306bf8643c1ede1beb0c65827fc17260a8d05b98573c279e1b6f073c86e0c3dde0f51066883ec412760d3b022d8356c17b6095b08cc83e023ddf0e3107e882f6c08b6093b06c38111c1f620e350216835d236df0e3105d7868bc1ab60d3b07a384abc1f620f5107e882f6c1fb60e3b022d8396c19b60447071383a9c1c261eaf0451446be169a1c2c8f57c10b41aea0ab5065644abe146209050238835e4139e0f7d0741827ac1fd608f306f983a2c08560db1057c8543a345f0a0104ad810ec124e0ca7021883f441c26136b0f1244f3e120a124f04e24573e14020e3106fd82fec1ff6045b072d8356c1f36093b0713810ec194e043107e88384c26d60f8106a883ec41b221a4f85c88228a249f0cf90dc583e741cba0a8304f583fac11e60df3074583d2c1d96042b0a8782ebc1bd21b83098783f4417b6045b06c38111c1c6a17ba8987c394415b209988a87c7ca42101190f8718824141d320e0d0b5b83b8c16e61c6b07ce83974150609eb047983a2c169618f706ad834ec1ff61d570482829143cee0ad109bb463de08760927065385a0436d6043089bbc3f4417b6045b04bd82dec22911e778718824142e020e7906ad834ec1f620b5107e882f6c1c76045b066d82dec1d4e0d59078c8384a2d6f090504ff8515c1f420fdf0deb829141c620905056883f4417b6043b022d8356c1276097b05bd83d1c1ab20fe9073c83ec4085a0fd5055646f5e1c62090508ae83e741cba0a8304f582b4411e60fd1074582d2c17b6043b022d8356c12760ffb0eabc271419f20bf906fc83ec4125e0471053482f8437811457848282c4c1c8a0d4508ae83e741cba0aa3054182e4c17d60ad104f983f4414960b1b05ed83f6c08b60e5b04bd82dec08f60d7b06ac83fa437ce09cf07be810e42dea0413079f82d0c14a20a9905c483f2237cf0ea905c4810e41f9115e7848283ffc31f60e4506a287fec20ce0e8d0647832fc3c020b7304d382e9c08ce0a7f022d8356c19b61beb05ed82cec12de0e0d021884f1c1fa110678718824141e260fff0cd587c9c089a0a4d055f870ec16e60e7f0df5835bc15a20fd10e41835d23e4f0a010482826b41ffe1fc704c483624131e0b730e008353c1b4e1beb072d837dc1ef609588fe3c481c3b8e1bc78b8387002278f1a0707184771e1ffe1c87047f86fac16de115d0500826b416260f1305ce82a8c17260ad105a983f4417b60fdb022d8396c1f36097b05bd8361c088e0cc704d3835ec1ab20f5907768354c1fd20f3306ba83dd41c6a0a210591829442ed11c87848283c4c12e60a7306a985c1e134e0ba702338116c1ab60cdb05ed8256c16761aaa8d03c72ac2d011207870683ffc152e090d0803c5de41bbd1ffb8482826b41e260fff06a183dfc16e60bff0df5823bc1c1a0ad107e884ca41ab118fb84d683c4c1ffe12bb05768250c1ca60f7f0b5d86eec249a0bff0df5823bc15a20fd105ed8116c088e17bb85e6835d237770f2707538116c19b60f9b049d838ec355516bb864683e84147d12bb8c1d842ec1ffe0e0d065f442ee1ffe0e0d099d8343411fd133b87ff845741f3a0a5d0f8e824341fea0ddf094e834fa38770fff070682afa30770e31078983ffc23360e8d07c681134112e0a8f055f8294c33560cad06a382d1c1e8e045b072d8356c1f360e27021d8329c08620fd10b2d82b441add165b820082804135a1beb073f8468c21960e1304b68277c26d60f810560826841b01119b8e4d8339c191e1f1a8d4dc36c415f210808e4dc3ffc2e360a97065f87c6e33561fb88b8dc2c4c27d60e6d04b5835ac11e60af304f58386c15060e330ff54706e1f420e3e8a0dc3e841cdd181b856683f5436211feb823186e2c37d709d90d4544fae1f3a0a8304f5823cc1ee61fb907d08690c1a2d12eb848283c4c1ff60f4705d38271433220cac8db5c384c26d7045107c88228a2ad709ad05ed838ec08b60cdb066383a9c35451c6b8589839b412d60d6b047982bcc13d60e1b0541838cc1f4519ab85f985a741fe60f9d094c46aae086212ab8a5583f4239570b510bc5452ae14020e3106688412a3e570e3b0c958336c117a0ea70489454ae1fa609cc8c95c26b417b60e3b022d8336c198e) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3f798500824141e260fd105ed810ec08b60d5b07cd83b6c1df609a707fd83d1c1f020d5304e282b34195a0ce504aa8388433520ec907024f1e612c6287907098108c1c69387986728549250f30963057282dd240f309ad07768bee6198e0ac707638116c1ab60cdb05ed834ec11b61aaa9adcc26b412da34b91ecc83f0c159a3eb990ac86384086619e905338399c08b60e5b049d83f6c355534b98718824141e260f930aaf832cc116609c507fd8101c1ab60cdb021d8231c0862097106564d4e6120a14ff0d0282714600219fe909cc24141ffe097f05bf82a5c1e6e0e8f070f8117c197e0ae913ec827141bf60ffb022d8356c1f36093b021d86aaa4fb30e3111748264412e22ed9066382b1c1d8e045b06ad8336c17b60d3b046d84aaa5db30f131acc8c9641f26375904b183ffc69b208bd1b944d36612260f2707538116c19b60f9b049d838ec2555375984d683bb41f8621590c70810cc33d20a6707338116c1cb6093b07ed84aaa42b30a01079383a9c08b60cdb07cd838ec330132598500824141e260fff1ecc8101419663b9907178377c33960f81056082a843a913b99848283ffc080a15a107174f6661402209907894d6661ffe0ad51f0c886641daa0dde90ccc26b41e263c99045e8cc6419660add06a9843a408293c998500826b41e260eed065e8cc641966209986a98269c174e045b06ad82f6c12b61980998cc28043e5609130ce583f44154e0f81021083d6c1e0e04149f0cc2804135a0fff076a8377c40320a6707338116c1cb60f9b045383e0445522ee9077648066140209ad12f483bb4117a2ee907c083e6c3396045b056e8341c082925e9865e88aa431620aa7050a83d6c1e0d2ee987b2822f4082a0f0707ad828ec230122e984d683c4c1ffe043105ed83f6c14760e3b022d8396c1eb60cdb06638269c1e76047b07038399c1e0e0ea7193482b541daa0ddf0f95832cc1aa622a9077682b7416ba04149934c3c4c4e520d530718826b41e260fff1ed482dc41ba60bd307098344c16ba0eed078e8cea61b52183f07674f6a6140209ad04788bca43e5622a9077682b7416ba0415068983f945952042306a083e9245530fc3065e8344a595309ad07ca8115408660fc3050983bb415ba0fe49794c3ffc6e530fa106ef49ca6120a0f1307ff8101419660e2f0f9587a84200d25298479827cc12d60c9b05f5859827c5309051f88810c417b60fdb021d8116c1cb60d5b07cd836ec12f60cc704d383cec08f60d7b07c38109c1cce0ffb07a38271419f23ec9021c88cc26b9308fd074185d241e5129c9847e83a0c47a20d949f64c100459920f09024482fdc1e1e0d8f022787054129d2cc987ff88cc44d12097f05bf83cdc1c3e045f065f82ba413aa0f1307ff8a144135e384906a982d4c54020dad0cc4861745892338907668374c1c5e0d3f054c82b0c1afa0b890a5a4b12611e2139504708aac27093090507ff828cc1ff204050c2e82dbc1c5e09a3056484de2671309050789810141bf20d53020c8374c1931298984d683c4c120609a9055482f4c3bf12689980082b5415d20401104482f141f8a042505778367c14be0d5f1b184822616262a0906c18110c1d26099305cb83adc192613f50209839f412360d1b047982bcc1ee60dcb047e8373c73a20a7916484a82614620905058983c4c75e2227104c682e34126e0ebf0c7482b34119a0ccd06a9824fc080a0929129882b3c11fa0e8306f582fac15e609f3065582c6c152a0fe304528497a75e30a31058982ae41b720fe7056b8247c7ae208f109758c54408260b431fa8810cc1e5e0a9905c4822a4322a0b4e9eb8c24141e260acd06668354c1ff2040518a8811bc1252041307f18268c4a62140d05a7489c661a2090507898e6c4159a0d530519810141966185d06d686ecc24be2a0107d083f8c312a0b1b0f56823cc13e626509cd8c23c425d608e105a98a8041b5a19890c2e84e54556308f307958100414620fff06be83a0c57a20deb07b08385415e61ead0655839ac08260b9505618353246630fff047f8c0041faa1c1a9298c38c4135a0903056682dc465a21df905544d8c61e2628310566823341aa6099f051985bd41cfa08fd196883d3a506308f109758238457a20e7d021982d0c7ba2041295e8c3a0c132a23d189c4837aa7ba30f1b06f982cac13ca19489ce8c1004140232d1047883b841f020ac106c0829041c821a249968c38c4120a0f13056682dc41aa609a90202824a261a30fa11068c3f5417bd3f5184d682d0c13860ec3021983fbc1cfa0db50741862c413d60eed047982e7427a13151848d823cc1ee60fd50cd0837ba4ca32cc104b58326c17d61d6104f34f1461626096b064d82e6c22120e6c9428c3ffc12fe0b7f079b8387c08be0cbf07748ca4412360b1b0479827cc12d60beb074182a0c1afa0905078983ffc540213a105a984e441c5d3291820983f8c1d86125e9648c246c163608f304f983a2c1f961f2902224fc461c620fff0548826441b22097105c88ff8412fe0b7f07478387c08be0cbf047f826bc1a7e0bd904e18104c163609f305f58275470213c11823c85024112a0f15045a4e04660220ae90d204c04615d219c515004ff8608023f2112b08f58417b22f6118f088584178a0a2504cf89786138604130f6883cd263c30b1306c183e0c088608bf02098346c16360af304f98332c13560beb048c83cd4166a0485058a832541d052f61859f8270c08260b1b04f982fac1dd219289eb0c3ebc1b5e08af10b04958608020f09074487e94161d21619d508490c1faa2a6105ec83e84195d2a6190d08ce8440c20ee9150086ecc24be0b5307d08f10425d52061851882c4c157209b907f783cbc138612b499d0c28c41626098d06c6824fc1d5e09c3020987b44166921a1877483e845d430caf0761835f43d113aa185008241415aa14ff0d02827141f02300108c04e2861c3a0b190575837cc15953f21850082414135a0f130e0d83f5429fe1a05075686c44138a0f8106a382d1c1ab6300104b28116c1cb6) (ReplayFast.packedGroup 6 0x12eb06ba823341c69319d87898867619663a849f4ec28bc085e0cf5069749a76140209ad078983ffc12fe0b7f054b83cdc1d1e0e1f022f832fc11fe381d06ef833d41a7e0b91170e832cc1aa60ecd04788a2341dda0ce3056e8381468da2d2d07c04b876120a0fff110e81014543b0e2f047486f42443b0f1306a98d3341d9a346d04784e0761dca24ed1ff68cb5469993fed878983ffc08820991053282dd41eea0e350759824d41b4a0d5304fa82f941d9a0dab07d582b5411e208f304f9823841d160e0b0774862e43e5209109276c3c4c19660d5317d68264448da0e351a36823c417a60a650500826b412ea326d07768338c16ba0cdd076e838141fca04150460825541b520e2906b44c9b6135a0ba5066083c741fc9346d87748fb1248db09ad07668a2341b4a0eed06b28b3325f5b0a0104d6884b41fa20bdb07ed828ec08b60e5b07ad83e6c1db60efb06c38111c1a4e0f87078383e0416ca20ad04ba838d417220ecd144683bb419c60edd1c3c83812415b09ad16968381419c60e5907768388412aa0be5058e810525a5b090504d6837e414220ae3076e83882425b0a010718826b41ffe0cd10568829d41f020b6f07cd8296c2e1609d9022d8396c1a7e0bdb05038341c144e0b27021882b8c15220d9104b8825b416ba09af07f28270c5d6a0fa490e6c280414ce0e67022d8396c1f360fdb0cc04cb3614020cd1023a8efe2599b0b5d07f24d33614020f131bba83f4417b60fdb021d828ec08b60e5b06ad83d6c1f360edb04bd82dec1df6044706e38269c1e760d7b07c38399c1e8e0f0707e383e041aa60b53182688fe41ffe0b7f022f8fe3411fd304d87ff88fe412fd3f8d87ff89e3447f20e8e93c6c3ffc671a23f9070f4ce36120a09ad07ff8fc3447f20a97079b832fc1bbe0cf5069f82e441d9a288d077682b941dd20ed50a16869e4411a0e2f06fc81062511b18b10491836d2411b0d23064c4fc36146209ad058983ffc1dca0b6514f283dd4126a0b910766827d411e20dab05d583eac08d608e1047982bcc13e60ff304b58326c19560beb044d8afd4131a0b8d065f86c34446a0ad5077683654173a1e8095fac2c4c1ffe0b931cfa8abd413b20bcd05b74e7d6120a0fff06fc82f341c5e08e907ff838bc13aa1e40957ac26b41ffe0e0505e682dbc1d460a1106f18388416860ec906da826941dd937758500838c41e260fff066882b441f021b4b07cd85c2c1aa6045b05a982f6c1a8e043106c8825c431d2097f05bf83a3c1c3e045f065f823fc1a7e0b6f04d7833d413b209c310da8377a4f6b0b13171a8378c12360b1b0479827cc193639d505f582e4c12660a8290dac2ba46e693eb586b283bb25d6b09ad07ff8349431620eed079182e7433d214d1073e83b3c1f120bb91c5082c641cda15d104654dcd613aa353506be82924114a2335874185e7420920dea9a9acb8d41bc6091b04798299473aa0dcd168a4b8d616260ea3081582e4a746b0b1306c182e0c1bc5223584d6862c41fca0d1d048e84dd2706b099f067a82a7a606b0b0f067a8243a7fab0a7f049f833d41dbd27d586ff822fc19ea043e99eac327c1fde0cf506f74b7561dfe0bdf067a82cfa73ab0b1304b58326c17360e6d05c9827f416663c510c65833ba65ab0f13065982804120a0f1311aa83f4417b6043b022d8356c1f36044707fd83e04138a0eb30ec448d5614020e3107ff833441f020f9b0b858116c70aa0bdb06a383ed4086209710656823fc1a7e0cf505328377a68ab0d3f067a8377a70ab0a01048283c4c53ca045b05ed837ec1fa209c5066883acc5a2a0f809ecac2804120a09ad078983ffc568a097f05bf82a5c1e6e0e8f070f8117c197e0ae91a928b1945f7221591f0a83e4c1cc609130709834741dda15cf07ae827141d662d1507c08334435052d15852d82d6c2e160e5b07ad8291c170e14e89f0ac26b47b322a6504898384c1a3a0eed0718826b41e260fff13fc8244c580a09d30511823741eba0d5d14f28116c17b60abb07dd810c475ca08c905388f864675129e5850083e6c1b0e044707c0838d419a20b749d72c28041c620905021883f4414e20cd1056883e041f360a5b04ad82d6c08b60e5b06ad83d6c15760fbb06fd839ec13f60a4705dd82e1c119209c5071a836a41c0a0e750714825541ad12a6584d68258c1dda0fc31f5c4b19614020e310482825c416e2043105ed83f6c08760e3b022d8396c1ab60cdb07cd8361c088e0cc704d3811ec1ff60ea707c082714135a0f1307ff833444e4a0d5306e982f4c78f20d13077688aa41e3a0ddf06d483b541d9e08fd0dce49c96135a0f13065983acc2ad6091307ae83dd26a4b090504d683c4c1322043105ed83f6c08760e3b022d8396c1ab60cdb06c38111c198e09a7056d83cec1ff60ea704e28fb1411e239c506e98354c19660eb30ab58244c1eba0e75055a838d2738b09ad068989fe4758a0eec9f62c3ffc1dc20ecf04ea860fa758b0f1d0f344ab16135a0fd11fbc8f3162a460bda9662c2a141fe20a310589836c413720aef048f83cbc51f20a1893a2cf8a442722b45850082414550a0b8104c8810c417b6043b071d8116c1ab60cdb06ed8121c1d0e09a707fd83d1c1d4e09c5102289a12688b0a31058982634171a29c9056748116120a09ad078983e4c69720a63075982acc080a12eb0489833341eba0915070883352630b04010518835841ec229c9077349a161e263a8591fc8354a550b0e31048283c4c6a7235b9110283e4c69720a630ae7845fc138a0d9107fc8101408620bdb07ed810ec08b60e5b06ad836ec12f60ebb023d835ec084e12eb04948106416e20ccd14c486d62440b20791a028fde2580b04231ecc4d0161e262ff90b408356c174e0d53056685fa25ff33ef916fc4dfe61faa043693fcc584413593bf987c0832b437c20f9a91fcc2b3431d13df984528e2825bf30a0104b18334422fe0f810566877a41f353ef987898364408620bdb07ed8116c1cb6097b04d3835ec08320d5305118326251f304010524811242f01)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x232b9915810527a570eed05d28688a6a570cc905e4839b41b860b189895c26b4645610cb068981054142a0add074e83bb26457159904d6488ae1dda0fc306a94b0ae167a0dfe9a15c2cf411bd242b8d218c0ac15aa12429815c28041c620905182582edc193e0dff077f8253c14ae08df053f85c1c7f163c4b07d8824ec1a76045b06ad82f6c1f7608fb06fd8391c1a8e095b021883f4419a20f8107c8825041682394b052282ba4120a0f130a98810141aa6183f05e7836a417a618e89ca5c2414138a364b0789823e41fa618e89b25c24141e260b7919898354c1f9a15c49e25c3d44085a0fd10a9482f6c08b63cd29825c11cc4de63f8b871889e2c3e5a0fb093c5c24141e261f8d06ad8276c19760afb07a382e9c1ace135108d78a44c148a2fb90b8583d44085a310b06f8832b417b60fdb051d83d3408b60e5b07ad8354c088e09c707e38842c11f20a5106aa810441caa09e104d9825d41ec60cb50a764c42e24820a009085c26b41206112d06aa810441caa04510e2a825d41ec60ab5065a83bb429da1fd1065483af41b393ff3820082c4c178a0fc505778367c14be0a9f04f287c7412560d2b0595823cc13e60df3064d82fac1e3617649379c10041626299310b9811b414da0d8305c183e0c172e043f045f89f5413c6091b068d83c6c11e60af306f983dcc13560b2b059283cd413ca09c105208360242e70401021c8f1cc1e12048905fb83c3c1b1e30350e0a4f1ce15d22cd30b838490c08020a0107188f34c08b60bdb07dd837ec1c8e0d47021883f4415220f510568833441f620d3b06ad8256c1f020f9104a082d0449660bc5051282a7c133e08af067a8978249673bd316ea8ff5442660cf5058b82abc17aa33130789869e4179a0cad1e8982f4c1b520ccf05dc823f425ea3e129099c32bc1cde0adf04e1824141e260bd505e68cc4c195a3d1305a982f4c138a0da9067c8233c4f6a0bb9047e839247bf13bd399d083e84195e0adf05ef8ca4412360d1b058d823cc15e609f30555826ac17d60a35054183a0c5d421c430aba4f34e7ea60e309669c38c467aa365313a983f4417b6045b1fa9c24ec1176385307d849d4e14020e3107a8833441f62093b069d8116c1ab60bdb04ad810c41f020a9107c8881826ca70a0109a8841541ab6043b021883f4415220cd108808818270a709ad07a8810b41fa21eef05ed8116c1b0e04470693838d412ea0add072a824141be21c1112894a64e08020a31054083a0419620ab1045b83adc1a020437071b833d408720ae9087e4924e14020e31022887e341f020fb10210824ec17ca045b075a86dd266270f1304e686fa27a270e4706a38e44a6a270cc90f414944e17f20ae29c89c844c195929138fef83d342d7d21138a9583c4a7c270ae11ae44b84e1c620b1305d8811c440c60bb307d9811cc5cc63be305db8327c1bfe0eff04a78295c11be0a7f123182e4a77c7306317dc838c4135a0f130b838559465c6099106c8825c41ce235b907768258c22fe0f9319008ab1265c709050789810c417b6043b071d8116c1ab60cdb06ed8121c1d0e044707a383a9c24ca09c51cb182b341aa6272506688811272c723f909754a58e116e08d708da8785436812e6387ff825fc16fe0a97079b83a3c1c3e045f065f8d18e2cd22463874d827cc1de61fb89831c75fc6a7120638718824141e263c430522839c41cf20d7907bc835c45b82043105ed83f6c08760a3b071d8116c1cb60d5b07ad8336c1f3609bb053d8361c088e0cc704d382b6c1e8e0f0707538354c146620c3077283ba413aa2523175e8a48c1ffe3123070f4948e1ffe126505bf4a48e4246312387ea875fa42470a0104d683ffc12fe0f3707478117c1d9e09af1d6189f0c3e560a630776832f41a260e9d04ce83f9419821a2293e1c3ffc11fe0bd918e18ca4430ba0b1b06d6827cc54020beb0ad44c70e1ffe0d2d0532827d445860935071a4eb0e16260dab0fd483eaa45870a0104d6839d412ea0f63066883bb464da0f809061c3ffc24ca097f05bf82a5c1e6e0e8f070f8117c197e0ecf06ef833a41daa0fff0696856841c5e0e030e2a82da412d20f630471828441b913c4393a28f6541402090507ff8bee42e0e3d5d066882b442aca09c5067c88a0c12fe0b7f054b83cdc1d1e0e1f022f832fc11fe0b6f04ec8aa0c1f022dbd0b858d15255070ae904ea8ac0a45073f0304c8810c408760d5b07a38faf41e26219d135e4fc0e1e2632d51a668354c159a32cc9581c3c4c1ffe0991021882f6c1fb60a3b022d8396c1eb60efb06c38111c1e760f87073383c1c77fa0e2f0702828cc19660eb3135e83b946ffa09f5049a838d47b7937fd86d5894a41f553bfd848283c4c1ffe040506a9887f41bbe346d067a823c41d9a0d3e90fec3ffc6dfa26fd069f4dbf648da221c937ec24141e260fff067c8b6f408820991021882f6c1fb6045b072d825ec1df60d87022383cec08f60d7b071a89ef41c5e040506a982d4c1ffe327d0767823f41d0609eb047983a2c31721f2918de4c9f61e260fff0770823c417a6338906d4826bc171209c313da822941afa233493dec3c4c17520e05065983acc7b7b0a65073a4b6f61e2632d510e68354c5f5a34cc98dec23f415c23bdc9f5ec3f543d492ebd9a2282b84159d26bd8718824141e2621dd07c98101465aa044104c8810c417b60fdb021d8116c1cb60d5b06dd811ec084e092915ee8c00425d60ad5072682dc4119a0ccd14c48cf545baa27d51fea8fa7411d231850a988c0d4706a04010f7084914086e08cf057087ca43a9208fd07608ef762232091095eec3ffc12fe0b7f054b83cdc1d1e0e1f022f832fc543a0dde90eec3c4c1ffe0d531a668264408620fdb021d8396c1ab60f3b07a388fe412fe0b7f054b83cdc1d1e0e1f022f832fc11fe0ddf110e833d41a7d3d5d848283c4c1fa20bdb07ed810ec1476045b072d8356c1eb60f9b076d836ec14f60efb06c38111c1a4e0adb079d811ec1f0e0e6707fd83d1c1e0e09c5067c89a74633a3a85078983e4c1d66) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xca71ccd4f35e1a760f4705d38b85a49af0fa1076f4e35e1b420a76946bc3e841bdd30d7851c8a55c1ba13f5787fd83d1c36220aad0718824141e2625a709a883acc3bc9355786d0823da4aaf0b0706ad8a95a52af088b054586cd411e60ff3044d8104c226a14d4952bc38c41a760f471ffd4f15e140209ad07128249417ca0e9e942bc28544f2e0414902bc356c160e0bc7055e8bb024f2f0a0104d6839947a5533978500826b47c2e322b07328259471d60a1494cbca66c1ab6095b15bd4fa5e1ab60b0705638c8ac6fcd3a97821c837fa552f1db507894ca5e1c6209a702338116c19b60d47059d82ab4682e0eac904bc2edc151a0e56978bcec5c17e618890d4c4ec5e1ee60bf3047983fcc13d6091b07b583f8c08261e5506f6843c2422f3ea707814f85e111a232a970bc38c41e260a0d0d6a4e85e14620cc3023c82df41da6094d0d4d4d05e119a15c0920bc38c41e260d3b07a3867041f1a044d07964df9e14023ceb04d64ef9e120a0939059c811bc1e5e09c318f38268c19921e4506cc4c79e3f720b2107b98a3e411e608cb070c4eb9e12362ae7847983dcc366122e785e68f6f279cf3f6704f54b39e177a16d89a73c6f1c248524e784d6856142f0a0eed078e836a27ecf08f307b987ee26ecf08b914d349d9e167a094e9db3c2c1c65552b67871884ce461d523678482839dc12721a429ab3c2a9423a9256787188256c3c920d5b0716834ec674e181b07d84999e4f560fd511d34a99e14720d3d1ff94899e58ce040d0b3c4b19e2cf2092114334919e1506104307414a19e1b421a43073b4819e14ca0bcd05568351c08b60487074387832674f1569078948e9e12b61e4906ad828b44b4f35fb09a84e69e1a1229a78d6c8ca6a634f0bb70fdc4869e49f604009f53c642413d52ea785ed82cec754d26a7915385de2754f0f0d10034aa9e1dd232a78cd088a9e273a0b7d058983bcc2072169d04f9827f420b920a79709890aa7e4f0401051883ffc16020f010240825841ac20b6107b083ac416ce0ce7020b8385c112e0a9704cb83e5c1c020d31079882ba4120a092117438e09c1a1229469c13cbf1c1f420da1068b8323411cd2fc791e383e142cd20c9b04798282c122123c796e38a01c528d2dc798e383e841a2e0da10d218239a638f0905058983ffc11b239470736825ac16d608f304f9836ac13d6091b074d83a0c15063547052b8458c16fa0b93071983e841b4208e7059c8379c76f609f49aa3c2414117229469ca3cc51c528f0da104734c51e120a0ed1045c824e416720a5705f38379c199209a307d082c4c1ffe33870479828ac11560a6b04f58246c1d060de31dbd83d4c2ea93387878583b2c1dd60c9b14c38330c60820de294c3c2c4c17260ef904fe897ea5d0f0905078983ffc1f420da1068b8239c1a120c8d06be8446412220f850542826141d060deb057982c2c19960cab07358a01c57a20d95050e83fb4114a0e4d06a682c5c1d220b53058c8379c16720a51021882f6c0876045b06ad8269c1e8e1be89403c2414118a1bc69003cf3ec08613ffb8556828b41c5a35fb07d84efee12260d1319fdc26b41e260e6304b1888aa6bf71be50789497ee0802045904ae8370412a121fb858983e2c149608f304f983b2c17d61b1506cc48bee24223f7a9e7dc38c43f1a0b9107d8493ee1e12048907e44a3ee08020489054484c527ef70401048883b041fc1277b87ea8528a76f709c306f14adee08760b0717cd48dee5af60a189ebdc2ba46af52d7b820e824626af73cab0de3885ec65761bb298bdc3f544bd5217b84f68e1ec15aa3f3b07ec82b6408720e57066b82edc1daa04371e5d897aa70f732bb185d8fcec1fb20dd9056c810e41cae08d7066b82edc12422ebb12f5838dc086e0f251b55826ac15e60deb0d204baee135a0a510dc1810c41ac63cc4995dc361461763f3a9e5dc26b44f5608db0ce58336c1ac61f58985dc3f5441770fa1021b4fcee120a3f1b071b8e36c7ad6299b06ad8256c08760b0705638329c5c76047319b582edc1172339a971dc241449b63ddb0736825ac16d608f304f98222c12360e9b11ed822e41672093905db8235c19ae0fe302098330c1d461b4091edc518c1cad3ddb84d6827b41dda32db05db87e0c086e092105008561464560da5020a83d941f0132db84828f2ac167208d7052487d5249b72b9b1e554e36e120a0b9d14ad82fc41a120f450ce08cdac2eea0d3b044586cd41ab608f305db8468c1d96321a94adc24144536299b06ad8256c08760b071fcd8966c086e1f8305db8e16c19ae09390e4c4e16e199209a30f4186b441fc53f9b95cd8b66a5f3727ab021883f441722249295cdc24846215339b8490810c4172210cc96cdc7264086e259b84908528a7337322b06894a66e1c620f13069d83d1c174e1b11055683d34119a2caa994dc9eac4bd5229b8482811cc2cd2336b05db82a6c11720af304e58b86a7e37090516b58f5ac7956261b0239859a4176e0a9b074d822e415e609f304e582dac1cda0b9d170dc38c474360f12930dc248458353a1b990d8fdac2345321b865182d8c6a260cd6960dc490c120a08b9059c86ecc176e08d704e18104c12360d1b047982bcc12d60ccb04d5839b47822091892f5c38c43b7213391955810c41fa20d5b069d83d1c36220aad04b883bc41f613ceb850a810541aca0b651c75c3bb4174a0f809875c3c4c65563f6b86ad834ec1e8e0ba70d88873541559336b87c2899ac2cd13d6b9cb5824125ad7090504f68a5ac72d70d091e554a5ae20aa08a5153583e142cd234ab1335c326c351217749535c24147d560bb704908a1ac086e1c99045c8490a50d73cab0482826b41172186317dc8fad24f5731ab05004eeae1c620d0705838116c1ab6093b07a386c44155a0ccd0c644c6ae14c20e6107c04faae1586332b02094daae120a162905db834e46e5532ab85638329c62553cab86d08395a5957171107d84d2ae120a04730b3482edc193608b9047983aac6e570d35079a8393416861d909995c7b442c51) (ReplayFast.packedGroup 6 0x3acf1b9754206120a5f01056282d1444cd5f0186d092c0416120ce707ab8383c08ee3dbf15a7832341a1d4b01a9809cc0613aa229ea980c24145b7e2dd706e283f5c1cee3c7f06468f7fc115e2aff3a008104cfc020a6f049c887fcc2031bc7137f87002fc030ef9164883ee417721e8507e796804380226ff140356806e40227ab07ea84152e4037c0105e683f543c92372ebe00c29941faa1229068a8a7bae803090504e18267c5dfe3eff049c829bc1d460ef907f18b2441f720bb90f4283f3c12420a6507ea848a4493e29ee9effc2414167221ff0722839cc378e39bf13d5487fe4cce20a69f7fc899c5dff1c01135789bfe174e148913d54abfe120a317f023c8330c0826091b068d823cc15e60f4b06658e1fc14de10b5049c82b4412320a9105e882f6c08b60f9b04d389eac3802236698bfc2c4c17260c9b04798246c082609c304cf82484500e2c7e9e3fc50e47fe52c7f849083f544ace3ace9c3fc2c4c12360d1b058d823cc15e609f307458326c1b360fcb0f948fc7a7b7f0dd518db4b6fe08020f09024487052737f0905078983e6c12b6045b06ad837ec174e1c010c924aafe1dc620bb165f48afe2ba20a0a9e5fcf17c2d312cbf925f89cfc717d24bf9b4f8345a717f0fa105f782a7c5a7e105906ee82484433d273f84eb83f5c156e0db7051b8f4fe1dd22a9e969fc837c569d353f86ea8ea7a4a7f0fff074683c5c192e0b3706478287c1b3e0f9f065f826fc1f7e0fa1121f83b7a587f0b3d1a1fce7bc569d243f92ef83774407e088d1fef480fe5fbe3fdf859e829fa5fbf090505b98241447be08b9156b4cf7e6bbe3b6691efccb7c3382092113f74d77e1ab6241692efc2414081a2edf192f8ad3a43bf32df0ce04fb7e734e0904976fc997c1b660473053f87e2476bd32df849d834ec1676045b06ad8336c1e4e0ac702338efea41bf0fff06d087ee41bea185907b94ed7e120a3e5f07a288d7e33822417059d8356c19b60ac708658cb5c08ce33fa9f2fc415412423e971e6b4997e120a0921170f8c97e1a122ad6912fcb87c569d3c5f884583daa58bf245f087a8fb5a48bf0f6b07f982fcc3661305f84ea82ba4120a239f05ff82dcc1c262f1f07ea8f67a473f0b3d1eeb4f67e533e0a3e96cfc8bec1461359f879e8f39c4d3d399f879e8e47a533f0983067f8aa7a433f170717dc86eec77f5369f879e88a7a4d3f2ce705894ea7e176e2a9f8f8c8ca9a653f0f3d074f48a7e146209b1074b82e5c7e4d249f821a8eeac6acd289f858982c141df23f1f9d0b82e4a5e3f0e31065383a9c289a0d5b066d83d1c1c76170c968fc7f141725351f905d8a35c723f3e1f07d083b7c17be3b4e9f0fc3e84087d2e1f848283b9473de321f100f837fa643f0905160f8807c1dfd2c1f84828a07c7fde381f900f8327a503f0905053f8807e16e627ee9ff7c3ba477de33ef13f7c3f5447dd3bef848282dcc67df0bb71da748fbe54ae256706ad82c1c158e33969cf7c2ba44ddd29ef85008a66c40ce0d5b050882c1c37a926ef9477822dc79ce19289977cbcbc20aa299b06ad82c1c158e0d15135b4a3be1faa0a3105898e2bc131a0b8d049b82efc13aa396f049f8415415ea0b7714038dcba72df093506d082414135a0b7713578a66c532e0d5b05a282514160e0ac7175e87ee415420f7305f9823cc1fe60a2b0455827ac1ed60e8306be839b4194a3297154b82e741d2a0b470776823841cb609a5023d8939c142926af848282314380209a705d38119c08b60d5b066d8ba9a715f090514978d39c118a2c2f1797c41546e5f09ad05e682ab41a8e0f47022d8356c1b0e0447066382c1c436d292f97178395c15ea2c2f071b4b8be545e0a77057a8b0bc1fdd2a2f9da7823dc15ea08bf1617c4154759e1c0104d38369c1f4e0467022d8396c1eb60cdb06838261c150e0b3b1ee7c28041c620bcd05328d59c282213c9048a823341f020f55020883ec2759f0a0104d68a66c1ab60b0705638df9c6ace0bcd053289dec40ce13c905ae83e04178215c89da7c27547bad2b4f848288c3c1b6608c50e0082dcc174e0d5b04ad827547c9d214f9dc78395a7c9f0b1311278360c17060eb706ff8a0dc13c5224f8200828c4571e0b1107888224419220cb105588355c17ae08b704908f5ea771f0a09186b4ae3e731e0c8f07cf8935c4b1e27ab156b4963e2e0e2ad69cc7c2c4c711e0bbd07de83e3c12be0d0304f5823cc1ee60ee91adb82f7c36620f7713d585c1a711f0ae91eeb8103c1dde0c9f1987829dc14120a391deb8db5a661f09210b8348c3e606e0ed11b9b827546c1e200f06ab8103c191e0f8f07748f75a6c1f0a0104d683894124a0bd7077783e7c12be2aa7074f824841faa255705f24803e5bee27f707748d6dc41a127f7857483e846ff21f890d148f75a7bef08fd05944b7de15d209211cfb497de6ece09049cfbc241416261243046c82d1411720939059c8b3dc177a0fbd045b8f3de79ce0f02967bcc3dc08e60c9f05db829fc68c530f78200828c46f6e2377058883c4411220c9106588fcea46ef2d77064f8f75a5aef0a3105898b6dc15720eb904dc82cc408de3be70fdc82c8415420f730779823cc13e60d0b046582f2c1236098b0748811141fc609a316624dede16260d93049b829fc1d5e283719484f6de7ece0bca96dbc11cc5bad35b7858982ef41f7a08b70fce4c6de08e61fac90dbc38d445ce37e705ae8528a4d6f09ad194b8aa5c1a8e045b024383a1c122a37e7053282f3429460d5d05aa4fcde17ae27ab021b4dcde16260d8305c183adc1c9e0f5f1c9b8236412423a371d4b4e4de12422c37191b83dcc11e6091b05f1837fc746f0fa118bd810fa646f19a1021f8c5ec486d2c378482822e4486f0dff05f18a0de7ece091a981bcd55c15d209d513eb822dc6bad27d79c6b8af5a77af2ae705e54af5e79560da105bb8f75e454e1fb896ebcbc5c3f7135d7858982ef41f7a0f7707748845c36613ed7915386cc25daf0fd506874db5e14620b13075c849e255af0da105bb4cb5e158e))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5e80a098c323498625e31a11889eaadc630ba1104b538c612c20f67050b998c61b2e045727e05e8c698624a3107689de8294630905072b834247e6e423184ad8356c174e5060b618c24849863483104c183e5c136e0a4f078f82d7cd0630cff27e0520c61ffe4a6135e8832e41fce0a1704eb82fdc15de0e1f3de882414e282381ebde8c24141a1238d6b5e8c241416260fff20e8811b414da0a9305cb8115c1d6e0db7044f82dfc15d269d1068490982d3a3090538a0837fc16e641a12130507461ffe54d105d683eb41d2e0d97045b82adc163e097f05749f34408e62c3f04828342490c20f76be68c24141dfe0b7313f790604120954d1ad209f6441b660bb307d9811cc1e0a0e8506c282e142cd20c9b054d83a6c11e60af304f98232c143609cb077982daca6a204173af054d46c722585122289d54415ce094f20d091782eaa35251252885a64e602695105db93f02d2a3040105188241482820b110788822441ece5aa1069c83ce419ae08d714b18266446f6352b05e152946122e27ef046f54946120a0f4536288245c46be08deb628d914476ce0d5b27c89fe82c8a30a5718d3511461a220b673c7056146120a0cc525c8901441a220b672c7050146df22091711f78237adf23579127c8c25841ece4140abc8d1e44a9c24140a3c8c28c411620bb712fb9de8297230ae705ab88fbc129d639187ff82a5cf3217d91b57082ba4ab22096107b39ee82ab230fff2cf096644f3230f3725d056646e3220d1105ab99e82e32304013af09b784d0220f09024482a241d120957048282754b522201f04a756a4614620b132d209b844380209a706d382e9c1f4e0467022d8396c1ab60f5b066d82cf408720d0704c38256c150e0b3b10d383e2c08960a4b0725823cc15e609f306f98102c1d160c9b06a58372c1c160fcb05f583c6c3e526dc13ae083a0c15060b7d147d82e4c5b3e0d330719824c4088a0de3053c8270c7b9e0b0eb708c2414b4825aa1046c836841f6e0b39049c83bdc13ee0b3d07e483e2c08960a4b047982bcc13e60e8b064d8366c8cc20fcb144f887ead02373e106eb99f84b54208d9048293f8411be08b9214053f86b4820ee3059e9f202cfc309052d2082dcc11be342b021c97202e7c3090520a09778416e62c3f05db57786b0c2225eb6f0c24141a1265e0baf0c3b5c1fee6ba0b2f0de7848bc30da107db5e786850277a0acf0c1004120a0fff07808120416ce0417054b93b841a127260a770c24148dc20b733be08295a8dc309d5114f82cf4a9c16ae1848283ffc1ed20cc5056282d14c9c2096105b38105c65de0a96aa70c9fbc14ad64e1b47083444f1c30b572c70c3f5c828168e1820083ffcc2c25961078482a2415ce0ff7074795d844fde094eabb0c2414b4820439059e8869c1f16044b0525823cc15e609f304ea8352c17d66dc10741833dc16fa09e9147d82bdab2c30fff39d096e84828209ef19775858608020fff054083a041ece0ed7079b8b0fc56ce0bb6a330c2c4cb4820ccb054d8b47a94c30fd52e305c98679567c6105cb90986af4208f6be30ca51c82815c6187ff825fc16fe0a97079b83a3c1c3e7861822f93f02b0c30ddd37d08a95a90c309d5203085262a0c31c0107ea8959a80c32ae704f55fe86120a0ec5120b5be864ace0d5b21605de8679564140abd0c3f64a74167a187eb82adc82817ba1857396e86122e4140b5d0c27bc82814ba187479ce8608be4140a9d0d05041faa090532d082dccb3425ea1099c9b08479ad65a186ff8b0ac08e66180acd0c905c1ab60ac71915824141e8a21dea0d0c241411723edeaf50c11b48d420dff1615811cc1242343ea350c241411723556ad50dbf04d942046d053682e5c1d6e5ca12110810fab9430ee51ccf5b286c94258a106e28383c44cd64a185848283c84426980ac50c2ba4140209ad2d10984841c4a0925070b82f5c12be5321056a8fd5c1ab60b07076a969041d3e0de506ee8ed3aa64365212a9083a7c1faa3f5706ad82c1c12423c56aa90d69044d4d652186ee9c4847eae0d5b058383794653d7121ad208f4fc3fd16121b7108339c1aae0f8f20a05b886f44242212d208345c086e0bdf39c05e8861dca5220ad10c103c1dde422106f7948861baa5a41155f508861faa3f57099c9b0861ab60ac706538cb5c2196322b04d68efec12c609a707768116c1d3a0d4706f282ed415596fc1849099f029f830ae920a05df0613aa0b3d114f59f06135a43c105b683db41f420d0f04818bb5c40ae3f56a1e0d1704141e276726e05b70615c23df6a6e0c3684cb8175c185899690448cd65c1905383eda8b8362c12960969041dd26ec1046f8295c1dfe0dff064f8d4fc1c7d6ec1823992b04f5820fa1068b87cc46a3d7ac186af850e4a3020a9ea560c3e8493020d76a960c3e841d3d62c187729730285830b0705638a15ab98364c107f382bbc1dde7141064f5930608020a31286083a0411620bd738a082edaa1835b4106e28385c12be0f5f066f91d04b4820ee904ea8b17a8e835a413520825dab683534105d683a5ce2820efea9a0c1004146256413f209450409020d6105b08239c14ae0ee904ea88a7c298622bf087a5c50608e62c3ea8a0c3ba444ce4141ad209ce02fc83046d05cb837fc08e62c2b112f55906b4820ed110538b0acb0815a418787894fad483584105d683eb41d2e08b707c78257c19fe5441077f82cf4414d5441acc082f7c1daa0ae91acf56106135a0f132fc08290c1c860f9704db8293ce3015f81b3c082c2419ce0d57070792e02cf03538106e28385c17ae0a0f25c0c3ba4e7033cbf1da754e06cb0220a713b38d0ac2d320b3d07b58295c176e108ab2c0d6604d30209d5155f566061faa3edeb4c0c3e84121d49818f988829ae3030b5f182f546061dea2a66b0c0ceb9c7469418187a28cf7afd0327ab1a1f57a06120a0fff06e28245c1bae0fd70707827bc173e045f072f82d7cf9020d092140c36841ced7c818b3c97206120a0ee52840823d41b420e772c4082314c20158818ca4841544f56) (ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0xc9f044682dcc1b420a77045c96602a9e30ee90504849e289e353713878836f41cbe0aff27e05c3c681e20e0f0727955c281e34f7107eb82adc1b6e4fc0a7b8c3ffc8ee2097f05bf9e1828ee34b7139b89d5c413066830a5b8c245ccc61737185af9d5c2a6e30fff04b082d9c19ce0a9704cb83e5ceae30ae932b8555c61f1e4fc0b2b8d45c4112e0d37044782e7c1b7e047f20a0545c60802467104c08283c1b1e044f07d08243ce3620b3d3498519c6e4e20f5f1f0f83b94081a6c30b938c1004c8e20481070b83a5ce3620f3d068b9c4c4167a0a56b238c2414162667b105d682ef41f7a08b7058f8257c1b420f77068495ec41daa0f3d1e7b55ec682620bdeb3d8daec41dca1679079e9c6c2d763040136d883a0417ae043738d882cf4e2620bb6b6d8d64c4f36265b1054f90502cb63414124988d0aaf36371b1054f962c4926208deb8d8d94c4bd620d1105b382d5c82815eb187ff9b2c49d630ff705078223c1d1e0b8f052783e84121e52b1064691782a56309052618836841f6e0d092f185b2c6a9620997065b90502a9630fff345882a5c1e6e4140ac58c10e4aa6168b1a8588225c1a6e4140a858c100414627931058883c4411620ed705eb826dc86620bb7023983e8441766c312d20823d4191a214ea198c3b8c9a62088d3718810da9a630fa13d18810daaa6304732298594c615ce4e30a298d44c482817931b98090502b2630dc520a05a4c6129e493187729c4c6111a6c30a898d69041dc6) (ReplayFast.packedGroup 2 0x3ffccfe20b09057382d5c9d6167f1851883ffcfbe20d11065883d9c1aae0f37065b826dceae17df1851882c4c1ffe44f1065c83ae41fce0a1704eb8103c15de0eef020f8387c1a3e0f1f146b83b94c5e20ee3023982cf408725af11edb953c2b5e30905053b832341a1242313f4058bc6120a)))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 4 ||| neg 8 ||| neg 20 ||| neg 32 ||| neg 38 ||| pos 43 ||| neg 49 ||| neg 56 ||| pos 72 ||| pos 84 ||| neg 103 ||| neg 107 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 4 ||| neg 8 ||| neg 20 ||| neg 32 ||| neg 38 ||| pos 43 ||| neg 49 ||| neg 56 ||| pos 72 ||| pos 84 ||| neg 103 ||| neg 107) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed33Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 4 ||| neg 8 ||| neg 20 ||| neg 32 ||| neg 38 ||| pos 43 ||| neg 49 ||| neg 56 ||| pos 72 ||| pos 84 ||| neg 103 ||| neg 107)) (b4 : f 4 = true) (b8 : f 8 = true) (b20 : f 20 = true) (b32 : f 32 = true) (b38 : f 38 = true) (b43 : f 43 = false) (b49 : f 49 = true) (b56 : f 56 = true) (b72 : f 72 = false) (b84 : f 84 = false) (b103 : f 103 = true) (b107 : f 107 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [9, 17, 41, 65, 77, 86, 99, 113, 144, 168, 207, 215] := by
    by_contra hno
    have : (neg 4 ||| neg 8 ||| neg 20 ||| neg 32 ||| neg 38 ||| pos 43 ||| neg 49 ||| neg 56 ||| pos 72 ||| pos 84 ||| neg 103 ||| neg 107).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 9 : Nat) ||| 2 ^ 17 ||| 2 ^ 41 ||| 2 ^ 65 ||| 2 ^ 77 ||| 2 ^ 86 ||| 2 ^ 99 ||| 2 ^ 113 ||| 2 ^ 144 ||| 2 ^ 168 ||| 2 ^ 207 ||| 2 ^ 215).testBit k = false
      have h9 : (2 ^ 9 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h17 : (2 ^ 17 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h41 : (2 ^ 41 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h77 : (2 ^ 77 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h86 : (2 ^ 86 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h99 : (2 ^ 99 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h144 : (2 ^ 144 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h168 : (2 ^ 168 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h207 : (2 ^ 207 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h215 : (2 ^ 215 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h9, h17, h41, h65, h77, h86, h99, h113, h144, h168, h207, h215]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 9/2=4 by decide, show 9%2=1 by decide] at ek; simp [b4] at ek
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 41/2=20 by decide, show 41%2=1 by decide] at ek; simp [b20] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 77/2=38 by decide, show 77%2=1 by decide] at ek; simp [b38] at ek
  · rw [show 86/2=43 by decide, show 86%2=0 by decide] at ek; simp [b43] at ek
  · rw [show 99/2=49 by decide, show 99%2=1 by decide] at ek; simp [b49] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 144/2=72 by decide, show 144%2=0 by decide] at ek; simp [b72] at ek
  · rw [show 168/2=84 by decide, show 168%2=0 by decide] at ek; simp [b84] at ek
  · rw [show 207/2=103 by decide, show 207%2=1 by decide] at ek; simp [b103] at ek
  · rw [show 215/2=107 by decide, show 215%2=1 by decide] at ek; simp [b107] at ek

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
  have b4 : CertH5.Sinz.extAssign p w 4 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (4 : Nat) = CertH5.slot 3 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (3, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 3 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b8 : CertH5.Sinz.extAssign p w 8 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b20 : CertH5.Sinz.extAssign p w 20 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (20 : Nat) = CertH5.slot 19 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b38 : CertH5.Sinz.extAssign p w 38 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (37, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b43 : CertH5.Sinz.extAssign p w 43 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (42, true, false) (by decide)).mp ⟨i, (coord (q i) 42 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b49 : CertH5.Sinz.extAssign p w 49 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (49 : Nat) = CertH5.slot 48 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (48, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 48 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b72 : CertH5.Sinz.extAssign p w 72 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (7, false, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b84 : CertH5.Sinz.extAssign p w 84 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (19, false, false) (by decide)).mp ⟨i, (coord (q i) 19 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b103 : CertH5.Sinz.extAssign p w 103 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b107 : CertH5.Sinz.extAssign p w 107 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact Packed33Bank.L0Data.block (CertH5.Sinz.extAssign p w) result b4 b8 b20 b32 b38 b43 b49 b56 b72 b84 b103 b107


namespace Packed33Bank.L1Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed33Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x1fd403d50eea81750275601d41ed50d6a82b500b570e6a066a8135411a801ab0faa07aa81d506d5782d5075541aaa055409558055039540ca804ab87150315408aa0854005587e503e540f28372be0b9403950eca8297016560994025d00ca87a503a57034a0d4a82a5438b8052b064a062e812502257802503c540e2a045c1b1582c500c543a281a2b8145024543c2a0e1406158285008543828182bf020a042e8005400b83fcb0fce07f281f941f3837cb81e700f943bca1b9c0de581790279403c83dcbc1dc815ca02e50e720672c09c811ca00e41f65c0ec836ca0b6501b20eb2c1ac80aca09640b9df00b20f32839940cc834cb0532013287190319702320432801943f481f4b01ce03d286e902e978769036940b4a09a401a587a903a940d48354b82a907674054a1ca40ca581290229401481b3bf87c903c940e4a059c1b25826702c94033a1e9c0e9dc06483a4a0d250292034ec12483c4a0e240625e0a2402250e12830901096082400250fe207e2e07c41bc50d4e82a702f1603c41dc506e202e2f8271007143d8a0ec4029d81b106b14158a02c41c9dc3988198a04c504620062c3e881e8a07441b45e0b4403450ea2835101516094401450f220722e06440c9d05228091012761c44089d0622004efc0888108a00450fc207c2c0f08370a0b8501c20f8ee1d840d85078e816101c7609841b1d00c20f42f0742058e80c740d08350b0542014287210221700420f8283c140e08360b05820182874107477c0a08120a0d1d0082028ec12383c0a011c1e1dc1c080c0a0a050102070ec3808180a061c0405e08040005050e87fe008760ff807f90dfc0e0ee0bf80c1d01fc877e037e605f809f900fc020eff040e000e87fb43df01df307f603f686fb40df035f382be00be439f20cf804f9823e003e43ef01ef3c0ef036f20b7905f601bcc07d83af20d780579c12f002f21e79073c033cc34f03bda0dec0a79f013c0e3c831e408f010f302f604f6801e43f701f7381ee06ee4177203b81db9807b036e413700373c3d701d721eed035c0d5cc15701dda06ec1aedc057039720cb90576025cc117005da00b81cedf87ce033b40e721b3804ed82ce00ce411da1d380d39c0a701272013900760f1cc3ed81c7206380f6de076c0a390db6808e070e60c38043905b601b6e08381d6d06b6815b000e61fd8096d07ec03ecf805b06f643cda0bd803d98776037640bb01cdb8276019b403b21a6c1ed9829b009b41db00db3c35b015b202d90e6c026cc11b001b21f580759c16b006b21d5906ac02acc12b002b21e580e59fc38d80cb21a59052c012cc18d808da1c59062c022ce085800590fcc83e601e66086c1b9905cc01ccf00360ecc836640b301333034c0d4c82a607eb707d6014c8726419300f5b0dd605d680eb076b7c113001321f19078c038cc363006321d180d19c0a3012320dad008c0f0cc1c300c320a180c19e04180819000c86fa02fa603e81de906f402f4e09e801e902d687ba026b606e81ae9057400d6fc3d5819d204e904740074c3ed01ed207690db405b4e0d68056904b4805a079a60e6806690d340534f01340e3483ab418d008d303560d5682ab001a70fd407d481ea43750175301d40ed480ab036a7c0b5013521cad00d40f54c1d500d521aa80cadc0958155202a904560e54c1950095208a800a9e1f280f29039486ca02ca603281d2906940294e09281e290714818a002b60a2802290e140614ff810a020a43e5a00281fc983f203cb40f92072c1bc9c17903b920dc902e404e4c03903d920ec806c9e1ac80ac90164873206cb60cc804c904640064e0f4807490da482d2075260d480b2d02a404a4f805207924065a1d2c0d2d814b024b4025a1e2c0e2dc0c581c9206490d240524c145804921c480c49e04480849002487e203e2607881b8905c40116e03881d8906c48162026261c2c01890f440744fc0d1035120c2d05440144c39101912048904440216e00881f09038486c202c2603080d0902840484f00840f0483824141004130e04060481020202700040ff883fc40fe037e305f801f8820b037c7c005813e21fcd07e600f8c3de01de206f01af1c15e00f9a1bcd05e601e6c05e039e20cf004f1e08f000f10fb883dc01dc61dcc0dcd0db805b8e03701d7106b8815c025c6017005cd04e600e6fe1ecc0ecd0d3881b3029c602701c71063886b302b3702380438801c43f601f6303d80dd882ec00ec7876c036c40b6202cc1ccd8333013341360119b806c07ac41d6206b01ab182ac00ac439600963e08b000cd0fa683d3002c6074c1f31079881cc06cc705980198874c43698169b069801a68753014c7824c038c40c620a300231870c030c408601063800c07f441fa207d01bd1835300f440a98129bf0ee806e88174413a003a30f6800a683b440da035a3879302b4405a21cd00e4d83340134411a001a3c0c983ea20f5103a80d26c36a0149a0b500351c04983aa20d5102a804a8c02a03ca20e501c4df0328062681134109834a305280128801307147062802288214400a03f2303c805c880e407647836401644132201901e9181a406a441520052387240324409221f8c089183e3002443e201e23fc0e2036220b1103c60dc6c1718071a1d8d01880e88e0d100511008887840384606100a1106c602c6f04c600c687a34042038230608020883a30204700080ff083f840fc037c3034605f080f807787c1bc0351a05e104f00546c03c0051a1c8d06460246e1ee00ee1037086b802b8602e01ce104460670f02700470802343e181e1b03860d8682c3003870fb007b081d8406183a1b06860db0814300d87e1d600d61048681580043609601e0d0706818302837010600b0879841cc00cc30d300530870300987871803034081a0c6004618218001843f401f4381e806e84174203a01da18368016841340101be01a0000d0f5083a801a861aa00aa10ffa07fae07f41bf5015087280328604a008a100500f90f079005fa80fd43be81beb02fa039086c802c8701900e90834840a401243009004fa8788007d7f0f7a031083bd4144004430e1006108108410400deb86bd02bd4004202f41cf583f0033d409e80f83c3780178203c10ee006e0c11e801ea1f740f75c13800eea1b7500e00f60c1d800d821ac00ac1f05ba01ba875d41ae80aeb04ba00ba879d07307073a033a869d4198009830460006087d0029d7809d03d0438ea0c740741811d06d04168010eb80d0001d43f6a1d400fb581ed0350437680a83f05da01da876d412801b6b00a00f20816d41368036b87ad039040c820eb40a41809001ad43880356bc1568188204410f400740c0d00150202b41cb5c1968096a08b5005a0140c3e681e6a07341b35f02400440802041e00166b0d80019a874d034d7029a049a804d43c681c6b031a051a87400340781400240402021e000e018180028040468386b8700030d4086a08340c018100000d410000003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2b6984bd8381a66d309b511b4c2f6c2f160e1a96b4c36741b91356997c0838f24ad30d191cb4c398c52d309ab18b4c5e2c17b5216984ce836ca7cd309f1073285f4c3e0e172704f38395c6d520c8904ae82724173a0a951434c7dcc1b65306984bd85c9c15293fa984e1825ca5f5309b51bd4c24641a360c4b05d54aea610ca0db299d4c382c1b6523a984f8839942fa60b9d04e4836cc152a0c57043d8349a7d53097b04f34baa6173a0db29b54c279c1cae2e0106ae4aaa616ba17e70bcb822f459530ed304018374a49530c9d040e8c02251531fb304fa4c2a610021ef1073082584172137298400821443f220a61070885c4445e223c90b9487ca41aee0aaf06d78f0a44052098b045d8b0a474530bd31c208bf841cc522299c2082aca785338291614c2f6c2f1609ab070c4e0a6708217c31fe44c0a6542217a69014c2aac1c313fc98f7882f4c156609bb0625824ac679316e10f8448f263de229f11e9888fc477e22ce1074782fc45a920cf5055a87f5417fa17231fa48276c131617ab0535822ec61920b190be18e2c261931fc306cc8e2c27e93384105318a04461621765065d836641b160e6b0f6c4b5263dc23709045a8315411ea22491c208398c10c6170b1bf08c90454930b5b0bc582aea44931fff04ed8376c13160d8b0bd5829ac1cb6095b056d822ec2f760bbb058c822746fc20e3d18c48c90416160ea505f9837f43db131898b8582ba43db217fd04b282d4c12e53a8984f8839942fa60b0707438315c4c61348987328389414620a1d06a48297454220a869784ca8c41cc9370985e987ffc156a1fd50b9182ff413fa086304ed8376c17b6098b06c585e2c2f560a6b058d87c6c14b60b3b058c829d43db20af506b285d943fda1fb30fa94c0261cca0c951700831746fe30c5713f8c21ec2dcd3bf185e983a2c6be22f6091f8c2f4c185631611af8c262c1686174312404a7c6171e1edd177885b8444612ef18400825044ac20ab505158de043fa922f184008a5c412020d0104a089584156a0c2b0515838ac1256098b06c585e2c189609db040d82d6c137638410fea87b74782129718b708b0c444620e8f05c78f4c4536222709d38c2d7410fa097d06e9489c610aa1ee1055a87f542e460bfd04318276c1bb6098b06c585eac14d60b1b045d87c6c16320a75057a87b6417da0ea519204a6c610aa0dc30be187b84156a3e310b9182ff4616209db04c585eac14d608bb058c8e2c6648228b1875287b626163384105318a0442eca0cbb075d8362c3f160e6b0fd58b6027a631feb040d8262c1b1609db06ad832ec426338411e084f8c61c7a1fd51bc08356a4c630c8906d98a8c617623231863283722446308011a0087bc258631ef106bb837743e120a2b06c58206c7aa13fd18f7882f4c1696174b0fa58232c1996098b06c585e2c3f160c4b0745830ac2f560a6b0ff582c6c12b608bb052587c6c13560beb0fed8e1047e223091061e834cc171e1edd12c887c2418522d5106b285d9414c62351846c824627aa3085516c84b546100235910bc087d843de23391192882b9417120a63052a8328c14ea16f49928c2954156a0823058c8e1442e221fd49c28c7bc446020dd9065182e8c14ea17e50b7a8362418321f4099c8c218c194638909ec8c336412312d918fea82ad26b230e1114884964610021ef106f882a941a223691050089c426d2308010bc08e2441946086305318376413ca3491858c83a641a3138918fea829541569309184008af0478213f11840082a0410ee3c109388c20043de20bd30f8482a941a223be10bc08f0441a66291193088398c19d20e190b6c83a641631261184f28e84619d209189508c29ec3dcd3211843d87eec10813c1185e98a0442e8637e11a2082aca50230bd304318298c16862fe18b8582aca6fc30bd30ba18a18277c308010f94822a42db123e185e98258c18ee178f05d787b7c19fe0bff18b08bd8459c20b4b06658262c1896095b045d87f6c78c12ce1840087bc44ac21781070887e4464420c290f844bd8617a60e8b05c58212c1316178b06258276c1576175b1e30495863de23c2114b0cc8843e11316185e9830ac1c56092b04c585e2c189609db05ad826ec78c33841055985c2c68820a631430c5c8c1c79306184008306c1c360d1b04c585e2c18960e8b06158256c11761f4b05ed82eac708234210700824041a023c2119108e8846a422f2107318298c137a28a09650c7bc419be177f0f844e2861b3a0c889450c34641c321ee5066c87e425e43080104f282f9476430851072083462664309f10732838a412520c889a90c7bc462421f0905bf88482624308df1090c38f42e460a6305f28338410a13a218f788c30417a532218fe4834443f213c21861487d8410a1342184008d5044f820981074782e3c64820e3d0b858b5024f83080110e08af062e521f29070c48f06180e0e07043d825ec18ae09e714e0cb80412b931c18489822f2438308010f7882f4c7e821781070887e443f920c2905f28398c14c60d430b91838f461830b330b9987c227e8308010f788398412c20bb7043b85e441c7a0be516a0c5c8c14c535418f7882f4c3eba08dd056e8d10464823a41058485c2415653a4184008c1042f0132418f7882f4c12120d0905594d1062e1609c307314e106161608a305314c1061c221f9105f28be061b860e629bc0c362c10352781857885bc43f62338184988210247030d5506da4f6061b160dda96c0c2c643db13581843d82c1a4b030e3d0bc085d6c1896084a90c0c31547d030dc3057a4ba0618920d5c9b40c21044d031fb105784ea061b860e3c9540c30041cf60e07042085ec415e13481843d87eea490309db04314e2063f0a0b83068c4c206138a0a850bf24fc0618020e7b070382bc42de217b11980c38c410812301869c85b627a030ea5045182f626a031f2506b283ae414f129018bb685d7c2efe0cff1700c3994600217d29300c30041cf60ec705e3821041b720e310bbc4d0062f021f0905c585e2c1c55300184458322c1b65) (ReplayFast.packedGroup 6 0x174d0fe84acd63de20df104c48fc927a6b1f0906588f6926a6b0dcb041d8e4d611e20ed105688204a426b0bd30fd985ecc1cc60ddb06c587c6c15e932358faa820745e493c3585e98f754406a0e631c2085ecc50ca20d4901ac7bc417b61fdb0bc58312c2f960ccb047883a2410a13dd58f788bb54708209db0fed8262c18960c2b06658a5825dab1ef105e98835413160c2b045d87c2415660aa51910821cc119617e50fc582faa41ab0bd305a58276c64420851073185ecc7f91335584008efc42f013d558fc682f7a5aab175d0fae8237419ba0add13a28cf9456b23a590fb8823c4722a3995040087bc42e020ab113f282624472a0ad3049d834ec1676098b06c585e2c11760bbb06f58e562472b16e3055e8ac945d0a3da506694e65610021ef10bc08398412c20d6105b085fc47e72389505f18378c7c721fd1045d8262c1595389585e982b4c12760d3b04c58362c11760ecb0f8d82acc1386252506fa82fb410d21fd0928ac26e42e09391585e9836f41d7a36450569824ec1a760b3b04c58362c2f1608bb076582eec1bd60bdb1cac87e8c11460ab305aa835d4658a1fd093f2c20042e0208b119e24cf963de20bd30fb6833b415da0ab70ff8838cc728a2ae490f2c7eec1cf6087b04bd85b9c1cae29c09572c91145d4a0e11147285f2c2f161f4b06c687e4251cb1f71047882ac446ca1fd105f182b4c1b1a0d3b17628fa0246cb0acb07658262c1b160a3b14024e59610021ef105e98ad643ee208f1066883504678a174906588c194157a09c313e282b4c7e7239789432cc5e4156530659a5285b8c564a0cd31ed28228c3f462ba585ed8ce962f1623a584d5834627b4b0bd3055982e4c19760d8b071d4a6961bea2f850f8d486963e360d8b0ba54ba961002178107458262c15960dcb049d823c476720ad29a52c200415a625250f9d83504189639c49f92c80142fc92f25841689e1412ce358119904ac9612760b3b04c585e2c11760bdb1b9c4949615a61fbd069d8c4961b1608da9092c2d743eaa081d1804821742dce09e7043d825ec2ece0be70553822b4117a080305da4c09618961fda9012c7ffc12fe1f8d055f4df1668321fda93e2c2af41786330495e2c262c4b0933c58f788e0e43e113dc584c68370c6b8b0db511b48398a738b082b04784a716131a0db51f408286c5d8b0d8b0f8d4db161a6a08ac9362c2b2c1276273905694cb16138a09729162c2f4c114637e1152482aca498b098b1a224e316131609da9462c24ec3e76098b0625830ac10562e4493a2c20043de2098105288394412120d09074782e3c41f1394586de85ef445d20ad290a2cf3644bb22e45956c823c26c8b0dbd075e8e91615a62a4590f48398a648b0cd30bfe824ec13160ada9a22c2aac1231244586f182b4c49d2174c9822c7f2c3f160dab068c4be161b160eab068c49e166d52082d04bd82d9a670b0ab105c948e1613160dca9ec2c3ac43ee12d8586e88274410252585855583462730b0ad305de83462630b08010510834842db12e8587528228c3f4609db0bed8262c3f160c2b05f58ab642fc9248585e985eac3f56098b0fc58276c1d7627989b82c7d341025270585e9821cc178a3305856982c6412762d0584c585eaa6a0b0bd30615824ac13160c4b04ed824ec13761fa305698e8161146087305594c81619621f089102c25ec1cf53c0591a887e8a580b2e01054a4d0161a360c4b05d583462500b0d3b1802c2e4c19a520058f9283ac27ff31ef10552825943e120d8904b94afe62e4625f9049d8262c14d60ae904ec497e617a60cd30569837f41d2609d90535839ac13160d8b1bbc832ec76b122f985e983a2c1716098b0bc5824ec6ef20abb17ac483e65bb217709fbcc2acc1d260bf29bbcc276c12761fa3057e8334a66f30bd310bc87e8c15fa0d2306698e5e61566093b18bcc262c1175217985e98276c17b6098b0bc5822ec16760ab307498334a78f3174906ec4b1e617a60e8b05c58262c2f1609db049d82aec3f4637b9866982bcc15653bb985e98eae413160c2b045d8ab6415661f710be5820ac2f160c4b05ed87cec3f460af306694eae617a60dcb04ed824ec3ee21fa306698ab6415e6092b05598312c13753f3987528228c5671373997cc82f4a4e730de31d9cc2f8c3fa12b3986ec829ac1cd6098b06c58276c12760d5b0fd18c4e615a62139855e838f27c730bd3055e85b8c15663a3987528228c3f460dd904ed8b0e613160a6a9a1cc328c1d1a0a629c1cc2f4c18560e2b04958262c2f160c4b04ed824ec16b609bb102c48f661bb23dd984cc82c625bb32b590b918976617a60dcb0be5820ac1316178b0625822ec17b61f3b1fac4ab663de208290be487c2279b30bd30615824ac13160c4b04ed824ec13763f598fd18bd6619a60ad307498ed662f660ab295acc372c73d2082b114c8312c157a1f3b05694e5663de20bd304c4836242fca0ea5055985b8c7f513a5985e983a2c1716084b04c585e2c189609db049d82aec2eb620598569838f45f330abd0b7189e663f463b99845182aca573309f1073285f4c174e17a7043d829ec160e0e87062b87b9c66422e01072e824741c3a0c891918836ca45330bd306e585f2c1056098b0bc58312c12b608bb05ed87cec1c7a1fa305698228c663316e3055948c662f160b5a9e8cc5f2c5a33178b06f54d46616ba0d7d110c4e4666dd20bda948cc2ab41b6a0c1b048d8262c3f16095b0b9d8a8661c7a0de30569488662efa08f29e0cc35a412d20b249a0cc312c19952419840082e2c135630199d0885e0240330b8d1bf44ffa612b60e3c97f4c5e0c6fd3316117b08b38457d30b4b06658262c1896095b045d87f6c426139e9871e8a7a61316095a98f4c7e8c43d33169059d4fba63dc60ad29774c279414c536e98bc585f2a4dd30a2905c687e4255d31f911a7485f2a45d30d1906d587e2c2e7534e98bc587d2a49d320e9069d4e3a61316093a9474c24ec131608ea9074c362c1b353f698511823ca5ed3178b1bb4c26ac1231276986ae8387442d1)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3fa307314918e18ae0db29c31c395c1b6609e710e14818e14fa17c09fd1c2f4c16162fe09bd1c3b4c1c0a1f789dd1c208c1cc52ba393b482572674717d306e98274c16e6080b06d94968e1316178b045d82f6c15663ea38fe18398a5d471fe9059a836824d470b130611823ca554709f10f838361c5ad20c889651c34741b6534a385cd85e2c113538a38fde87d6c11b6098b06c5822ec1bb627989391c7bc418521fc90f844cc8e180e087b0be34f48e47820af09691c2f4c168617430fd14e48e1bc60ccc9491c31a41a3131238fc68397a424708010fb8823c4670a2dc29311c27c41cf621e504bd836743e0e36a91a11c28741911242384c58306a7047336907314a08e1cda0ad50bda4808e3f5a0835045685d9c3ece087b053d85b9c14ae29c09ee1c364c1d612dc396c285e026b870a2917614970e1aba37f106d94a70e12ba0e9d06444870e133a095c9f61c21ec18ad2ec3840088b0c1a020881056e8377452b922c385e98fe0c5486354319c185d0c11861f5d0b6e87e8c637a09db05ed8262c2f1617cb0fb8823c419a2343c9aa1c20043de2096106b082edc1c02170116aa8a5742e4631e912fc4a90e10021ef105e982d0c6706096106b0838042e022d5515fc8a5727f07080104ca82c0419020cdd04ee8bf326707080116ec87dc411e2230306688b554637a1723117c85e041c42092104108c9141d263b0312418262c14d6208304ec4920e17a6093b056985ecc6a69208385e985eac11760b191381c7f0c15653b038fd182f6c2f1624189181c200417a63e7d10fe8e00c545a2e8505598bf742dc6382d052083504547a17ab04ad82c646fc20c590fd18900e7b020c6a9c01c20043de227051a828cde458f224850f8489f9416320cb10bc082a64168230651162838f43f4638c504ad487f617a627c5127e829cc13323dd90bd58262c15d6093b0fe2821e415a524fd8f7882f4c545a227d04c5830ac2f560a6b04ad85eec3e120b19071e8df84154a17490fa487f0c17b20ab306fe82fca7cfb3cbd143e8a8b444fa098b1a1e8270c4379227d85e987bac127617e5056983a9476b1287d840082f4c14e621bd04c5820ec12760ad3043c82af4102622c506e88c6f445f225f914dec20842f0131bd9cee8d332437b1ef105e9830ac1176343d0f8482acc2eba17491f9c4f2f610021ef1189e8d4143e1208b10ba4832c474723d3d04c583a2c687a17810bae82d0472c93d3d85e9824ec6ef20cd30569821cc7b49313d85e98a8b45d0a0ab317ee85b8c687a2a3d84c587bac6ef217e505528cf12687b1ef10615829ac12b61f091bf082a9478f12fdd8569824ec1a760b3b04c58362c2f160c2b05dd837ac7ff217e49ceec200417a6088106408c37416861743051987e8c13b60bdb04c585e2c147617cb059d87dc4670a0cd2986ec20041c7a2dd904ad8356c3ee2098b06c58388415620821049d839ac1c763d0118024a57610022a1d04ca88974699a1f29045482abc5cda356d14ce4897610021ef105e982a0412c20d6105db85fc41c7a2dd91f9c8256c16b608f104c585e2c1596093b055d82b4c15660b4d1e664a67610020bd31a6685ca43e5208a905578b9b476da0ea51b8e8a27415a617b305598c5e46a69289d85e9824ec413b098b045d8bc762f860ab29b8ec95a417a62e1d1462823c415a60dcb05e58262c1b1608bb0bf582acc3dc6098d0baa4b8761da2098d0baa8be142fd52a1d840087bc45f9a0b810b9487ca4115209d705578b9b41be2356d1db683a943e4a2bc505e98272c163608bb05598fbb415a61f3b0625820ac7b0921ed9a76839927ddb0bd30bd987ecc55da3aed9822823c255db1ef107448ae946eda1fa29676cc1143ee134ed84e38371c10f60a7b05838315c164e332116024ddb619460a7514d24edb62fca0deb0bc582cec15a60d8d1e1a4d5b63de20bd304b2826242f8a08f115568372a5cdb1ef1103682b4c12761f3b04c58312c18560a6b041587c243ee20aa50ba485b6240db1ef105e9886b411e20dcb0be58262c2f160c2b0535822ec1bd61f09055287b64740a17e490d6c2f4c705a292d04b2821e4595a2aad84c5829ac11763b990f6c4b2b63de20bd306e582bac13b61f710fe28d4b415660cbb04dd8362c18960e6b049585b642e921f089a96c228c10461fa29c96c23cc1b65292d85e98a8b415660ea5045185f943db22c390f754a8b63de208bb04dd8262c18961eeb04958f832705b0bd30f71821cc13c62d0d0fe84bf3610021ef105e98b3341d02096106b082edc2fe20e3d16ec8fce412b60b5b04788262c2f160acb049d82aec15a60ab30f718f33613c61fd09666c9d34699b080105e985e041d163a5904c582d0c2e8609db0fd149d3610021ef105e982e542f2a093f17da8d234771a353504c5822ec15660ea5182685f9413120ec506e2823c417961fcb06c587e2c3e560dab073483462609b09eb06f58362c2f160c3b0be58e4d2771b0bd30bd985f143f662e8d0f7883a241bea1f1b06c583aac13d60ddb16464ba3611e217cb0fe585e2c3f160deb05ed836ac591b3c050bf24d2363de20bd31b0687b8c10e609e3168687f4411e20dcb0be58262c2f160c2b06f58f8325a1b1ef1056583b2c13160d8b0615827ac7c1b1f09055285f926c1b1ef105e988034156608bb04dd8262c18960dcb049d824ac3ee23d350669480361d4a08a31b7a823c4179617cb0fe58362c2f161f8b0b75837ac17b60dab0bf287e8c1a3208230fdc87f126deb28f504c582aac15d61eeb04ed85f943f4608790fe282e641a3128f58f78830ac2f560a6b0f848a5d45d0a1fa31ddc82f6c2e92178b06ec826ac16320a99068c4a5d63de222750bf2837ac2f1617cb04d587dc42e92349106ec489d63de208791eec837642e921f7105e58362c2dd608230fe24bed63de20bd30569824ec1a760b3b0f9d8a31413160d8b0bc58312c13960c2b0bd5829ac11760ecb06cd837ac17b6082b0fb88acd43e120aa50ba485f945e6a0ab3045188f643f452f3585e9839cc138a) (ReplayFast.packedGroup 6 0x34db84f18e16c710138db841a85ed251b71ee91f2d828a44eb53f5b84ae835741d3a215293adcf56c76b70cd315adc5cec3f160dab1c404f56e1bf2099314ad8262c1b961f7094adc2f4c12b608bb168d4f96e5a460bdb1b2dc5e2c135638809d2dc2f4c16d6176b04c58362c12b608bb069d8d66a70b70bd30555836ac13161f8b04ad822ec2e76359a9dcdc2f8c5f952b9b860682a8a6737216b0b9c8286452d22d229acdcd46c1565259b84ae89fc4160d299b85e982aac1b56098b0fc5822ec2e760ad3198d8334a65371739050c48a6e15e60e93109c87e8a69370bd30bd985b8c7e961fa2984dc3994113e0c45060f4bc6e175a1fad065f49c6e2fa60c570fab8a5aa663709e31f9548c6e7c160e9d10f24b46e66320e3c9a8dc2b4c19a60be30749838f262370d1d04794846e12f6341a9f0dc264c19a52e1b85e98276c12760ad3066982b8c15e608f3076187e8a68370ec70413826e41609281b854682a8a60370db3063282a527fd736eb04f84bfae17a60c2b04958262c189609db049d826ec6f720a629af5c81ac17a525eb85e9829cc10e63a4498f5c7bc46a6a1f091d598f6926dd70d270f93821ec3ef60b0706f38a70a79d70af305314b3ae3de20bd305a587bac13b61f91042885f9414c608c906f98ff2276d70bd30535822ec5b95236b845d82aca7ad708231ab54b5ae718a0a629ab5c398c480617989cb5c268c1b65296b8485836ca62d72ba30be9485ae2e720d8d19d54b9ae1cca17d306038381c10f6097b07438315c2e4e0dc9054a82e7450d7092506d94c1ae1d222aa29035c276c12760e630bd982b4a4f570e571dd5cb28c6d512bab84a482a5267570a1911d5c2f4c155609ab06d58262c2f161f8b045d82f6c2e760a631b55c398c15a60cd305798ed6265570d270b93821ec12f61fbb07038d4aa71570bd30475822ec2ff23f2b84c982aca5e5709f1073285f4c12920d251b714ccae11a20c31076782e147f95352b860082bc42de2083110154c4ae10ca0a949095c30042fa60c6d1f0582104106216f118858301c47820d1d043d82a7448c5382b85488368250570a950512836ca40571fb104204ff2e2fc62fcb8569835e44f970d3b1de5c362c2ed52bcb85d88322267970b8504f1827141cf12dcb85598228c516125cb8625826ec5e3929cb8be18398a63970c01057885bc4136233009b65c36cc183a0a5c9d65c2f4c3e6608b305db83a3c5a460c7f05ed8f52c2f160955070d836d27e970afd071e4bd2e1002093b059d85cec1316178b0fc589e2a7a97080104ed82f6c3fb6098b0bc58312c1d160c2b070d8332c4715264b85e98276c17b6098b0bc5822ec16763ee905594912e18421f909c25c262c2f160c2b0fa58fe2e4e461f9097c5c26c411220dc893c5c3a2c18561f4b048d88e2e2f02272304da828843f21258b85568804a73170de70fbd87c9a6317097b070382ec415e12e8b8f7882f4c12760b3b04c585e2c185617ab0535822ec1bd627230f8482c6461020d1105598228c1bb1270b84f887eec1cf6087b04bd8301c2dce1f070b788834c1ab9290b85be8388a621716f115b48daa27c1709f10be9839ec43ca097b054e87c1c1cae36a916518322268170cd3049d8262c12d608eb055c85fe27fe7080104ca8365449a60bde9df9c360c6fd12bf38f7882f4c168a1f0b0bf24b7ce3dc20823177982ea45da60d1905f28e5a27de7316907314bbce10022373042882f941cc609db1ab982f6a79e70c0707038341c10f6097b0fbd82f9c18ae09e7042b8a94a6ee708010f7883a2c185633739c0985e0246e7080105a587d2c6ae7098b0bc583a2c13562e5298b9c20041d16095b0bc08f64c1c2224191a7487e4264e70b4b0fa58332c1316178b06258256c117609ab0fed8fe8c5f673d93068c8df8c14c62bb3848c826f43dfa0e3c9ed9c329415652db3865382a9c1d4e087b04bd82dec17ce0c5704f387e5c54a526b399e48214275670cb1045282fe265671783055a48ace171a0bde9e59c30ac1c56098b0bc582aac16b63d93068c482ce3f8617989f99c93141d152f338591838f26e670abb1fd149cce3dfa0a629d99c3a2c1716084b04c585e2c18960aab04ed82aec2eb60d191fd18f8ce1c7a09bd07314d8ce1d160b8b04258262c2f160c4b04ed82aec2eb63fa31ab44e0ce169637e304c58370c7fd13fd3840082f4c2fba0b430ba18218c13b60bdb0fed8262c2f160c4b0745826ac199621d39d9085e027da7174304314bb4e175208e11d718346275a70b5d0bbd8fd4c3ef608430fc187f9c117924d38bc182e346f520ab49869c2da42ef120d38624832227ea71fbb073d8879410f6097b06cb8395c674636a89ea9c23ac19d6098b06c582aac1ab63d93048c4854e19120a9d16514b94e2f0216e9048c4994e69d209aa9d29c34842f012a5385ae835b41aba095d19d18d14e3f060843045e4e14e18560e2b04c585e2c15560b8b1bc9c246410020ae91d08838f4524617809ec9c320c44c52d93862585d6c1c79259385e98256c16b6098b0bc58276c1576384113818e8a275270ba90bc04aa4e17a60b430ba18318a79270abd07314b24e1b6a09b505318e24e1d7a16fd071e4c24e47e23bf104318df1459c137139bf48f78c5c253b138f7882f4c47e21f09191082d2c199637e304c58312c3f8608bb0fed888a25c270e830441838f24c2708010b94822a4199e08230f70821443f3232e30ba54e04e14221f089409c7b84145208509009c2c3c196e37e90b774df8e16960ccb04c58312c11761fdb1a314f78e12b60b5b0bad8262c2f160c4b05a5838ac10962ce09771c279c7ac536e386d982a7414b93ae384d58d3a410a132e386c5831aa45c72ec507554f38e12320ab318bc82aaa49c7098b05a58214251c738c506154c38e10f616e71eb14fd8e2fa61fbb073d821ec12f60b57072b8e4b246c70a4d06964f58e193a0a5c96b1c208c3dc2085105a58332c13160c4b04ad822ec3fb63fa306318398c19fa226384c1838f278c7084106b4823e268c7))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x98b0bc58306c13b6083b049d82aec14c62e7705c28d13c2ea60af3178e4d13e17a617b305598204c3e463e311dab4fe3e17a60c8511d58ce3c771f26770fe98ae5a671f0bd31dcb897ac3f8617b30569834ec16760d8b0bc587cac2ed60bdb04bc8298c1cd21efd050c48a3e1cc609db04c58256c1c7a1f8518874a23e3f660af49847c2f4c621e26770fe98ae5c6c8a250f056982af46b89230f860e823ca7a1f09e7072b8b25c1b65250f849d85cec534e2b769887c5d74772e17c3073182f6c2f160b3b0669827f47045220f840087bc454ee0e6104b082d84176e17010f858fbdc2eba31f707318376c17b60d8b0bc587c6c16761f8505e98ee5c51520ad298fbc7e142f863b969f7bcd5dc1cc609db05ed8262c2f161feb064d8256c1c360b3b071e87e1417a63645133b8334c196a0af30b79828343fa92b7784c587e2c3fd6091b0fea832d26aef0dc312bbc38f412b6098b04ed8298c3f0a2e779af58991a6cef285704da499de5d2e3d969d3bc2aec15652a7785e98f6dc16861743163bc218c13b60bdb0fed8262c2f160c4b06158386c1996080106da89c8c7a96094104284f6de3e1633d715ab8b4dc7c6e22b7071e8256c131609db041d824ec14c629570fc28d7aa456f0bd3105b8a15c14c609b506ed82f6c13fa2256905bc2f4c2dfa0afd0691826d41566091b0bd987e2c2e761752969bc22ec1576098b0bc58306c13b60b5b16494f8de17a6243704da8306c1236285704c587e2c12b6173b1f6b838f2486f08011c6b838f412b6098b04ed824ec14c62bd71aab82f4a57af1f8513234cf5e1cc609db05ed8262c2f160c2b04ad8386c4e4636e71ea54fb5e1a460afd055987b8c2ea53ad786f187ef255af0e8b05c58262c2f1609db1b998398a49af085506da4e35e2dfa17d5142b8dd5c2f02095506da4dd5e1d16265705c54ed5e10aa0cb495abc270c1d7a0abd06da8d45c50ad35578fe98d7ac130a289694abc2f4c15662647057982e1410261752932bc262c2f1609db055d89e5a44af0d8b0bc5830ec167617531b438e85a50af0c1b070d8262c2f1608bb05ed89e5e7f460a629dcbc85e4598d2b97871e8991c5ad6095a9ecbc2f4c156635eb04c58256c52b60e3d0569887a468812e97845d82aec1316178b04ed824ec16b6313907314b25e183a3d629a4bc7c8c3fa92497871e8a7a41835289785e988c5c1c7a0d5b05ad8362c2f160e3b055d82e4c4c2d231784e182af47b4a17529a8bc2f4c1836091b04c587e2c1176173b055982bcc2ea526179dac85d4a742f17b304094a85e16461f231af34885e18020e6505ae85bc4180e0a070703821ec14f6097b0fdd82f9c11f60c270b9382104117a0a951e0c85f026bcf2f2705594979e1b6a389304da4a79e10020db51b738250449c6095a9b73c20041b6a09b511c0825041c7a08510b7e8332c604a0a629c73cae9c5ece098b061589c8c56cd2f67860d8276c6bd6238116634ad9e17a6095b1d33836d41c36091b0bc587e2c17b6173b05318334c15a60af3057e8a56a74cf08011b22825041c7a08510fa58332c2f160c4b070d87f6c136a16fd05314be9e16960c1b04288ee9e19ea0db495d3c2f4c5e963d4b05698398c14c617b3055e8991a534f093b059d8869e1316178b04ad822ec17b63aa794138298a554f09f1044483a742e5a392704734d29e18020b070f83821ec12f60c07073d89e025e4f08bb055d8262c2f1609db05ad8d5a2464f0c01057883724180e0c9119084e49e12f6306a9493c367414b93127860082d741b460841045e826e41c863c27053287fa43e093c278bf4836843fb217029213c38f41a460a629413c2f4c3e460b2305598d1041c7937c78f74838f24f8f081d0f6a87f32578f0c01073d8381c15e216f104d88ce024b8f29cb05594e71e5d0216f094e3c27c43f120e490b78835746d8f3ea9070349b1e1cea170c9d63c208c6ad60e6305de8e7a413b52cc793238298a698f0bd306b182d8c11a61f0b15224831e3e16264b07314bd1e1cc6171916828276a768f0c9307694ad1e5422175699a3c262c2f16095b05ed8d51e1cc60a6306e18bcca528f0a830f81838f2428f207b073b4f91e2dce0d5c9723c39941a4a311a9323c2f4c508e0ab3045d82aec1316178b049d82d6c7e960cd29423c2f4c1a460af3071e89a1c19a5378785e9829ac11760ab3045183a941bb13d8786ae82574183a216892c3c20043de20a5104a8825e2430f0ad313e5825e25d0f38a305e94da1e170a0cd29343ce3a412b53a878f7882f4c3e8a0eb89143c20ac4bb20c4b057e87cec19a538878bba82dd43e99308785e98372c2f96082b04c585e2c1896095b05ed87cec45360cd29683c20046736347b059b8303c127e0c8104ee828a417a636fb184d85ce475f609e31f7d8c7ec7bf60ab3045d832ec1576098b06c585e2c16d60cab06b582fa46a020ad115164f7ee17a60ea50f7982fa419a638e904554c7ee2fca365b06f54fbee10f23aec977dca08c108136fb8b9c8abec75f72b5b05694abee3de20bd304748b1ec78f62b5b0669827e41bf2317b0559822ec1976098b06c58372c15d61eeb04ed87b6c16e217e504c487f141046313a98bdc2f4c2f6608730bf287bac17d6098b0fc585b6c2fb6313a9e3dc264c76b52c7b94cd8e20268f73bbb056985cec3f160dab13dd481ee10021ef105288394416e127bb8b9c8e202777708010f788399417a6173919ed829441ca2095107478b0ec2dee0c4504fb823a43dd2263b05b882d947c76098b04ed824ec19a60993199d82acc2f66349b1af587e8c1ab60d8b0f6d8a06a66770cbb055d8362c2f161edb05ad838f4157a313b8fd18a06c1cc53e3b84758a56c13261ff8931dc372c1056098b06258a56c3e763e1a961dc2f4c13c63a5b053c8339416e20dcb04158262c1896095b045d87cec6b3533db946d8f96c69b622db156d8a76c79662ad894edc20047db60e2116764fb6e4db6098b05558e2024db708ab116182fa255b70dfd11748334a45b70e65061b83114106d) (ReplayFast.packedGroup 6 0xb3b0be18fbcaaf43098505c2894fc7e020a1eadd0c399416921f8d0bc691684176658a104c282e144a7e0a1f2a1082e94144a3068a2d0c3994d0421fe518c587bc417a617d3072b8335ca9420db306f687e7419e6090b04918298c13b60ddb04c58362c18560b1b045d87c6c3e120a75055985b842f8609f4aa50c5f4c13ce0e57175482972b1433b9715575a2862fa60c07070388f0410f6097b07058315c77556f2184f885bc418920d5d0b73821ec160e3d5ead90c27c42e4e1f2704bd87dec1c0e0de71ce35f48613e2084904a48c42a9a4309f13f10825ec55be0c49050e85bc4140e0d07053d87dec192e08571da35f8861c0e0a970bcb85bc4ce820ed2ab10c27c41cca422104bd8381c15e20ac9076482a5473160a5ca110c27c41cca172704f382a5413920a5caa10c39ec1c0e0af118e5836c43fdd682184f88399447524bc104bd8381c578e0af1056482a54164e1f27053d87dec15ce0de70b8e8297297830e650be985c9c1cae301aa1e0c27c4615e2f5f04bd85bc418922adeaae0c2d742fa61fff05498807c42be4e810b9e87cf419860ac304d985edc2efe1eff23a08f8fc173d66c184f882bc4180e087b05838319c2ece0c89052683a742e597cc1840e8a49ab9830c0104f88349c164e1727043d829ec12f61fbb05838325c1c0e17970b7882bc41da620df0420826c419120c3133a0c28c4192547418636839949082220f06df9f9043fca09f10732821c415e20c070703821ec12f60b07056385f1c13ce170504dc8309419120e9d0fc682572fc8309f10732895dc15fa0dfd05318276c10e2098b0578830ac14d60c070703821ec12f60b070b9382a542e4a0ba506d28322417de0a8905ec8344459414841873282f4c142a091512bb82bf41bfa0e93053182acc17b608710bc582bc413560b3b06038281c10f60a7b056385f1c168e0dc70b82826e4fd020b6f0fe187e14418e0ad3053f82b8c1a6208f904d482862fd030d5904d487e1414314e81873287ffc69fe0a15048a887fc9102176d0f97825fc52020c57072b8355c10f6097b0fbd8f8fc180e0c87054f831b42de2650105785220613e217d3338087bb413da347f1f1f83a7c10e20af1126785cb2ce030c0105ae87ffc9a020aa90754832bc5c020a571f1f829ec1b9e1fc705825340647fe45012a80d40045c01650199ff827c28a031fff1f1f8267c4aee0c0105ae82f4c2fa608fd074982acc10e20bb305788301c140e087b053d87eec158e17c7063385d9c17ce0c5706e385c14110a08bd06d9826e42fe6172d04568293413421f1306988f18aa0030c57072b8355c10f6097b0fbd8301c1cf60c871eaf4cffe6abe2a8091ffc95dc15fa09fd142b831b43ffe0a6d04da83afa43ff0b5d0be987ffc19c60dff1f1f85e7c18da087105788cc8c2e0934ff85ae85f4c3ffe397f0471833fc1bfe357f1f1f85e7c10e20af10603821ec2ece0c9d0b964d5fe16da220f0bdf4e5fe70fe3e7f0fff831b412fd3e7f863687ffc4aee0afd04fe8a15c14da17ad075f8ed5c10fd347f8fff831b41afd387f84f885f4c3ffe35bf0b7687bb41afe0a5d04f3825ec1c0e0af11f1f821c41d3d35bf860082d74657e0aa9075489afc7c7e0dce975fc7c24114a3080935fc21c415e233230f824cafe3ffe3f3f04bf895dc15fa0dfd053182f6c2f1609ab1b6f4fcfe17a62e3f071e8256c1ab6098b06c58276c1c760a630579884fa4a7f0c9f054f8883a527f0d1d0fc68daa2427f0b931f1fc2614593d2e3f857e827f41bfa0a6304ed8376c17b61fdb04c58362c2f160c4b061587cac13560e1b066588f7c3de2170911078fb3c116d23df936f89c8c5bbf0801048c8361410a20e190fc8839046ee60ae107344db7e3f0a0918936fcbb3c136a2024956fc39942fa6172704f38395c152a33a9052e4e37e10020db50ba08346241bf093107188324a5ebf0b5d06038341c10f61f7b05f38215c5e5d3d5f8b788957c15e1355f86d88fa7a4abf0c0104f887ec4633d315f8fb985c7242bf08bb055d8262c2f1609db05ad8fd2c14c5325f85ae87eec2ef6087b0fbd8365c3fce345304e94c17e2f2e30af0fc18274a5f3f0c0104f88315c1cae0d57043d825ec3ef60c07073d8321c2de20af118cfc210417623e9f8418832225d3f1ef104e28c2043fc616f90452825e417a21f08964fc7bc417a60d93071e8aabc12b6175b0fb6833b4156e0c3304c58312c1556099b041d824ec10960ad31a0f8bbba523f3e1f04f84c47e12220e1105514f87e3f760e7b043d825ec180e1f070b7882bc414622bca960fc33842de9341f84008e2043f52174106a08dc12403f0e650642829141c8a36ef071e8256c2eb6098b062582aac10962aaf055b8247c153e2eef0fd48e2025ddf2e5304004dbbe15fa0dfd05318abbe5ed20bda9977c20043de20e650fff829441ca20951068482ddc111e0a8f04c785e3c12021f0111a78243c3f5a35af0642885bc148a09f715578364c7b5d216f8732839dc7b5e3baf057e837f414c609db05ed8262c2f1608eb0be582cec569e0bf904fb831142dee3b9704f182b4a775f0e3d04ad8262c1b9617709ed7cfe3c548a0cd29ad7ccabc5c020d570fbd8321c5d5e1f8d18674babe1cee0845155788a1c495d2aaf9dc782f4a655f312f053182f6c2f1617cb1c57492be145221469c57cfb3c5f9e0e769857c2d742fce17971797c22f413a60c7d07694ecbe16ba0835064e85ed410ea095d053e85b9c117a087b05f34c4be12463ecf073b87e34605e0e3d047e83274106a3bcf04ae85b9c10f609a70fd3839d41619302f84ad8262c1b962fcf851485e14428d27cf851485e42779f0b5d064e820d412ba16e704f3821ec12f60be70553822f411aa17b49f67c7e345d9f0c9d14674db3e17a60c730bd982332559f1f23178e4cb3e2ee20e769167c28141aca08049667c22b415e224cf8bb3821ec180d28cf92cd8c33e13e20c9d1e9187ec41762212b06444ed3e7d520a5c95a7c359416ca214691a7c8a3c63ee0bd3071e8256c16b6)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x172704f38215c152a79493924535263de20bd30fb682bb4a4e20e6ebca4c399416ba17d307599c0242f260e0b05058219455be09d3048e8300c1cea099104465192610021ef1073082d84a4e217d6b924c5f4ca493568906d95892618263a7104795f12613e20e650be99cfc4e4126d8907599c0242f265cc1269082a54186217a5043285bc4180e0a070703821ec14f6097b052382b1c3f0e0b4706e387c5c55be089906dc83924123a4ab118695b626821255893f845d626142679f0aac4c5f4ce3122a8104bd8395c1b660d1d17715c626f9124688a8c4c9c8c5bbe16e91fe95fa263f1a090eaf44cb2a416b96e898420829744fe21fbaab44c34747ac5668985aa9ed828d130c01042987ec49a420841068e8c38c3f7562898742836143fdd7c898be9830c42de20c070503821ec14f60ac7062b8371c1b720db3070987de2a1130801043487ea44b017f098600839942fa60af106038381c10f6097b0fdd833ec1c4e0c570b938279c10820db3054a8347414ba0b350486836845d4617e905325e42610a6510907698284c14997109859a8e0aaa21308530b9a87cb282130b5d045e9782617ce17e70ff3821ec12f61f7b060387c1c2ef63d5eb504c5f74759609beb904c2d74127a70093cf88304c1a3a6c09aef88e9c411e63f6305ab85d5c10f60a7b05838281c7abd700984f8839942fa60eb321e08302c10160a950b9387c9c12f61f7b07038379c2de20c49052e5cfc61cca5b21138582a54d1426f20aef8c30041b2e0857043d87dec3f760d071b405e7c6180217d306d98315c1cae087b04bd8301c1cf63680af78c300416ba1fff04c683afcf9e20b570bab821ec14f61fbb05cb82104b6e26f71045e5f3c618020b5d3878822f43f066f71042087eec64be087b06818329c10e970f1842196dc46a321f97063a82dec1d4d6f71849a87e0c10ea0ea705bd8241c4d017b7196f9825bab6e30c1304218374a96e3098b0bc58256c11760bdb1e085f5c63ef237a306dc5b5c61cca78910b788301c140e0e07043d829ec12f60a47056382f9c18ae0a8705a38371c1ace1f170bab85c9c13ce0a950b9287e14f8e16a7184118398c48060858a938c208c1cc6715104fa5f1c6100278710b9487ca4179e0b2f0557836bc42d578718fff972c42dfe09ff054787d7c1c7e097f0b9c836342fa61fff2ac88347cd3620db305d9962842eba3645133b916c4ed620b1d05b9827bc10fe08f906f18370c13522e86a2d8c35245c36176131685a6c61cca1fff067985e9410ca267704cf827bc1b260de91a055dac61cca17d30432836941b660db905b987de295630b5d0be98368c16b209590bb98a42ab96368a1064685ce4100250b104ca83654172a1f9f041f824fc2e7e4750a858c2f4c86620d63059985ccc10ee0b8f1a6382b4c1d86093b059d8262c2f160c2b0fa58208cbca2176ea198c7bc41cca0bd30be9908c4fba21f6d057687c3c16fe3d63068e82874123a0db30fdf8219411327f5107378208c1cc60ddb05ed8362c2f161f1b059d82bd419a60b552ae0588c659260e62a118c7bc417a60b4504628237cbfa20d49156f9814415a60ae33e28823cc103e08f904d4829647ad61faeafe8c39942fa60d1d048e836cc2f4a0865302887c7c11320ad306698364cfea23ac70fd75f746a4a20e650be995b441a3a0db3067982194181626770bae8cbbcab8258a111078334c6bd60b3b14d38262c2f164b90ab68c352455be176105d9962842eba3645133b8b86cc5a3098b058d820043de21fff06e18398cd2a20ddb05b0829d41b1629a70f8d8296c15a60bf506f187fb2fea309f105ae8368c1a3a0e492b288a42c12b147518be99b5441a3a0a1d06d987f7c19e620c707618208caca2086eb6a8c352455be176134a883b0c11e60ae328a882b4ad2a30e630f7a9c5465d8a0ddaa8a8c5cec3f16091b065a8f552bca3565106a485d844e460850ab28c27c41cca17d3068e839241b660b59043282262a4a30e8f1107909463f1a09bebe28c2d7415c617e305f1823cc12be0ec304168398c6a3209db045e8262c11fa3fe8b028c24ec1676173b04c585e2c3f16095b05ed8246c3f1a0e6305318979c1cbd4b91bf308256c11760bdb1f8887f5afb230bd304ad822ec2f763f79071e556463ffe16ff04ff82a3c3ebe0e3f04bf87ce4c522093b059d8262c2f16095b05ed8398c14c60dc3073285f4c3ffe58a11bf082ecc575209eeb148c2b4c19a60be32ae05724612760b3b04c585e2c18560deb139185f92f12309f10fff8234410620c310624828c48a2216ff04ff822bc3ebe0e3f04bf8347c10fe0b850bf182b4c1676178b05ed836349a21431184e28cde42eea0b75056653446aa22173917c0554462e7229cb2c505144610025fe1300882e14882276112bf0826542f2a1fdf2f08c5f8c15a624e906665d84617a60d630bb187d8c1cfe0ad3069d82cec1b16178b0bb58366c17b6097906668233411ca0d750fba8398a88230c7f0bf182b4c1676178b05ed87ce45a4560118b8f82c7c183e57e0aff0c20042e520ca91995834baafc37f61176787e34fbc216e505c28207c2dee091f050f820dc54ed7de1b57097b84d3c21f392c508cbbcab820bb311079818455bd69e18f7882f4c168a1f4504af8207c2fc62186af70c7bc417a61f6d067687efc123e17e30569893a411996ae18f7882f4c2eba4ce10fb6833b43f7e0abf072a8911299c308010f7887ce46c8a50e12470824243e02308ea470c883c5232095ea870c287c17c60dc31d225fd8618020e65064696c844e160a9504209a2844d017b618fde82de419b61f8b0fb55cd86542e0bd2a9b0c27c41cca0849071285bc43e320c07043d8291aaac30835043a595862fa60b070643821ec3ef616e706ab825741aba099d14345f9862fa668610fc69018412f6172704f38395ce4c20db305d987e14b141726184f88399419e6099d052e82524143a0a95065f85e944a7e09852c5085f0c418d686184f896e8419121f073030c25ec80c31f8d2bd08334cb142) (ReplayFast.packedGroup 6 0xdb32a9c98b62940b08230f709e7e2a40b1f8d1095588169a921ee107375f01613e20e650be993be41d6608652f74820c42de20c0705038381c10f60a7b04bd8291c168e1f17044c967e4d1422adf0646837b41c920a1d048e92ac48bd259e92af4937a49cf20d392324977a487d2258b04878ec4c18dd79f99bf185e42b3f31fff0b7f827fc1b6e0a8f045787d7c1c7e097f23dc83afa9df317d30fff836ccc5b208310b788281c1c0e0a7b04bd82a1c13ce56890b7f827fc1b6e0a8f045787d7c1c7e097f075f96ee4155a087ea47cc39942fa60af106038281c1c0e0907043d829ec12f60b7b0fdd833ec148e174707138319c2ece0e97047d82a1c168e0d670bab85c9c13ce0ea7054a85c94acf25e79292485f4c1d660e0b156f85cb4143a0a4caf3cc5f4cdcf30c0b2924539e62dde0aad0577559e618020b5d0be987ffc2dfe09ff06db82a3c115e1f5f071f825fc87720ebf0556821fc14624fb90605836cc163a0d493e2c822f41ca60d0305329bee4a0720840b7dcc3104c6714fb9873287ffcb772086523dcc27bc1a722018addcc5f4c1b6662d9058e83104c6720d48a1dcc7cd4c5724db92f7498b629b7317d30fff83104106208350f96822b4149a0e0b072682b541b660dad0bda82c742f36085b0646835241316178b0bb0830ac3e961f391bb989c8c2f2162b98be98302c1b6655390620820c486720a4d319c835242ee60835060082d74165a6b39045e8394c10060e030581829943f6a087505e0824342eb21f19061c5ace616ba16d50be0839f43f6963398f9c9eb2286730b5d058e9f16415aa08bd051a94b62aa730c0105ae93f6415e20c0705038241c10f60a7b05bd87eec19f60e27063385d9c1d2e0d670753821041c6a4c3905968293414620b1d3e2c822f41ca60b0338848299298730b5d281c829941ca60905045e83684121a17b5053e821d2a0730e6505ae83694152209530581836829fb30c0104f882d743ffe1fb10438824b41082099f0fdd831ec523e0985043d829ec10fe0c0704538329c112e09970b788254c11a20c310624824f410060d1f0fda85f8cec3209d4a76cc300416ae1757043d829ec3f760a071b405ab6618021fb107169ba22a5b308030fda58b66180217d3224c82bc4180e0a0707038241c10f60a7b04bd82dec3f760cfb056385f1c1c4e1767070b8315c150e0dc706b385d5c13ce0ea7058b821041b660bb32eac95a243ffe09ff071f93562bab31fff2b4485bfa9ab31fff32ac95a24115d65598fff96564ad121f5eacacc399416ba1fff2a2c95a241b6e0a8f04bf83afc155a087f051882c74f8b208bd0b9a87ce4131a31271df99b16413de0da506dc5f1666a320d1304165b1662e261f78a62cc2c8c1baa080caa2cc7bc416ba0bd30fff87cd41c6a51a904568393414620b1d06d6835242f361f9b042d8316c2ec2098b06c585e2c1896095b045d87c6c17b61f3b34cc87db415da097f14e39afa4191a08bd04fa823f47501699985e987ffc15665e99354c82614193a099eaf4cc39943ffe0da5064e827bc1a721fff04f78363470816a9985ae87ffc14ca0c9d04cf8264c15221f5306d082b8c2fd2082d066a822f289330c0104f885f4c3ffe1fb10438821045f3e1fbb148f836cc10f60bb3060385b9c2de20c3106248f58c2dfe09ff045787d7c1c7e097f043f8267c1a3e0aad04c285f8c9c320ebea28cc2f4cefd21f53049d82cec1316178b045d927a417b60ab304f98298a9c3317392a0c5d86616ba1fff0fca8d464117a0893047e8fd8c7ed20ec304b7836a4158a7b6105bc838f453d20b6aaa0cc3634a0320dc3043482d54d0330e631d6b8c4941bb55019bbf487d4c1276098b041a927a43e3a4c68bbf4c2f4c1326215f055951fa617a60d6305b187d4ad7d30b5d1a8c87ed418fa087d172350fa63fbe0aad05ef577a61a5e0aad0717537a63f7e0aad055f557a61cfe0aad05df517a612be0aad072f567a6137e0aad063f527a617a6095b045d838f415660d233ec857ba62fa60c0b0600839942fa66ce905788301c1c0e087b04bd87eec2ece1727042082a541c1636c4b674c300413e21fff0fd8821043f76291f043d99da4180e16e7051685bc418920a5d043f82ab4106a0ebebbb4c21fc155a0ebeb3b4c30041cca17d328d4821ec180e0d27057882a543f620e0b263482102dad30c01073282d742fa61fff306485bfc13fe0db70547822bc3ebe0e3f04bf85ce4bf926b292f04977c4d0d20eb30fc98274c1da60c7d045e9730418060a950705931a410821fb11667531a618f60d7b148f829ec16f61f67073388d8ad0d30b5d3cf895ca413a60ed3063e822f413e20b5d0be987ffcbd1209d33ac4835cc1c260a03060187ff41a3e0d8528d4821ec180e178706a385bc415e276a90bb487e2410e25ef10bac9edc4133d51a9860087eec18ce17670420829343f621f2cbb54c300413e20e650b7882bc43f121fb10438821043f760c7b073d835ec10f60a7b04bd82dec2f0e0d47069387d1c124e1f6707238399c2ed20a95052685d6414ca0d2d0f8c824341871572985ae8214cb65208bcbd94c39d411195b2986099b022d6530c0104f88399418920e490b788301c140e0e070683821ec14f6097b0fbd87eec158e0c670bb382f9c18ae0b4706e385c9c10ae0841054a87f0416ba17d30fff87ec4d0520db305b985dccf2127d7106e9822f41a3e5b71073e836141d7e175904c6825bc104674c8b414c2d742fa60c0b07058bd7c13a60c03045657f261cca0b5d0be983104106216f106038281c1c0e0d07043d829ec12f61f7b063385d9c17ce0c57047d82a1c2e4e0857054a9eb241a9276c905b9836cc18160e0b17af8274c18060d2d04e682932ed930b5d06e997a24999208bcbd64c7ffc2ec20de104b78363410460e631bf18276c1316377305c8533261cfa2062ba64c20041cc62ad705ed85e042f160ba911d252326100217810fd483462c1930c0107329f1243f0208310b788301c1c0e0d07043d825ec3ef60dfb04d387e9c18ae)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xdcb049d82aecae6a0e45052285bdc13ee0cd305698278c13263240ab9ac92bc1ced6735873292cd41c8a16f704348ee6a966b0e77168382ef415a61f3b0625820ac2ee16d35a09a839dc2ee20dcb0fe5820ac13161f8b06258256c1b561f3b1cc2838f2826b53d5048782634555e364515ab8d712ac6b0e6505e4834a41cee515510a38372c1056098b06258ebb412b61f3b071e82ef415a5743587329a0d417920d2928aa88a1c428d6835873287c2cf3aa097b073d8381c154e6bd5114399f5413ee0a45196759f563dd20d9311678a3a419a56bd5b2ea97754121e53d5afca85bc415e20a31245257756131a23ab048c87bf417fa3676b2eac39dc450e1770bceac27c42fa61f0704f38395c6d52095d060e82874d7295ed5afca96d52ddab5055262a995543e1658d52e6a99354131a4ad4b56ac9ccc12314ad585e99628447561fd3048c8992c4e655cd5871e8256c13160c1b3c6a99356121e231b2fca5e356131a24d6ac6acbb3c1cca0e45197785bdc2fc60ad3049d834ec13160d8b04ad85dac1b360e3d2188825e2b6ab09f11e798b6cccf2a16f10578825ec3e0e09e71b548257418920ec906445955682aa0e76a2aac31d410ea0a35071a822f42daa0840a8aac2f9480aa3fa2a0aac5dc41b960bcb0be587f2c13160d8b0bc587e2c12b608bb06cd82f6c1b560e3d1fd1824643dfa1fa31c438298a98ab0e6505e4834a4428e0dcb04c58256c11760e3d1fd188a1aa0ab0b550f859de5280ab08bb11c28851abf2b0c0105d085e841081779586f192e5415a567958bf385e5cab297b95848e83874d72b2ea9064452e5649d23922b9cac2f4c3e6608b305db83a3c5a4628e3156c536562f0209e9071e5565616ba5195182f8374c10ea0c75068185df4117951959a2982d72c32b65610644506567d9e6e9506468bb3add2b1f0b280a827c48d2a34a7064451a561cca17d315e3825ec13f60d8705138279c1cae0cd71f349f304f24a1fe52f048a47c17620e9d328a8372414ba0c0705038241c183a087b053d82dec1b661767060b82c5c8a2a0b25069898c52d62b0b5d06298242c120608acb18ac343419220e0d04088242c165a0c5307668885aca2b278106005145616ba0da311938343419220e0d049889c6c165a0c5304e683b34117a22171e0c8396414861f7cbd0ac200417a6099506ca87e7c107e093f05ef832d450ae0c1b070d8246c1316178b0fc5822ec17b6173b1b555205612160d0d17845405617a67aa52df28358c16c60bbf073f957a42ea6173b0fc58246c49ad5be5840087e14dbca17290f9482f3c165e0aaf2ef4885aadbcb17393a3295792ebcb17c32c5055796a0022ecf04008300413e24c65043d8301c1a8e0d27067385b9c2de20af1046882ec410e21fb1064487c1c12f60e7b0420838c41d820dc13272826542f2a0bdf0fef8307c155a5e10b272d0594b3d24de935b282ab4196e0e1f0bc691c942fa63bf3064e82974b64a17730bac829bc158a082317a392492d6cb0a1f064f832fc2fc60e650be985e34193a4725052e96c9417661773054a85d642e4a0c6f228c82b1410460a69334450596bdc2220f050f832fc137e6291049d834ec1676098b06c585e2c1d360d9b05ed8313414c60e6328708db3c4c8d4c65a432827c2e8cb09f122f494e94c0ca0af10603821ec90cb0b07074391694191160658600827c417621fb1064482c1c3e0e087b04bd8301c1cf616f10420823441c6269e0a9d2c30047cd2231b04bd8381c2de20af1046887ec4660269e0a2d2c2d7417620e9d057899b04180e087b063385d9c1d2e0a4d05968340c1c1a0e6506e48bc24ca497aa5840087bc413020d810484834241d1e0b8f0f808243c161e0aad0fc285ce4611d64a58400824642dd221d2ac52c298c718a7d90a452c300413e2093115e38210419120ea1058385ed410f617cd1f2359c9613261f52a392c5f4c2e3a36e2ad92c339c2dce4524a592c2d741c72090b058182062864b1ee911675f4963de20bd305a2823143f5e1f0b249259496174a0952a292da49414b97925b41083074ac41692598af85f4a924b1ee135385c49618024ab106ac827043fc17e2584f88222415121f0b2d125d8969192091904f48346410d20e3cad12c27c41cca17d332a287f9410920c25071283494149253610b788301c140e0e070483821ec14f6097b05bd87eec108e1747063385d9c17ce0c57047d8279c1d4e0db306799e3143e6a1f3906c69b714c40a75c50fff957143ebd6dc58fff8bcac13fd75c5b2e2957163f1a7d20b2e2c7ffc2dfe0a8f0457838fc12de0d1f296282e148d8a6291133b82cec2eba178b2c5082f6c7d4546c58fff85e74106a0dad3e6283934149952c585e985e6c4b46085abe62c300416ba0d2d05968314c3f6208bd359c82102f18b1fff179585bfc13fe0db70547822bc3ebe0e3f04bf825bc1d7e0b3904c687ffc2f3a37e904f78268c4e360a39041c8314c14a60a91040c57516133a0a5cb6a2c23bc113e08e931448ffcaca8b6d7136b4830041cca1fff2f049400491f21fb104388caac152a17253a2285bfc13fe0db70547822bc3ebe0e3f04bf8267c130a6c45042099814523e7768b622c5ce41b1a6f84ba22d4114106216f10703825ec13ce52050be99b9e4f80950458be997ba4c5b20db3068e9ab62df0b17d30fff820c42de20c0705038241c10f60a7b05bd8389c18ce176705438359c2eae0ea72f42827bc14ca0cf306058382cf80a1f3520c2836b41c9a0a4d2b02506162f364b71042d57a161cca17d30fff821941b667285075f9bee4155a0d49058e821fae50b1fff21429f21410fd4285a19c96ee2f90b0e650be987ffc2e4a66050620820c42de20c070503821ec14f60ac707138319c2ece0a8705a38371c149a7e0504f7821941b660bb30fff9341412de082307318276c13160c2b1bb989c8c94094d058be987ffc1bc20d490bb99dac42eb20d1f04d485f8c8a320b5506e19a062fc0b17d30fac8299418160e0b2b02c20d41a5966058be997ba49db2) (ReplayFast.packedGroup 6 0x6d1cb54ec2f54e5394a9dbf1290652e53b0dd512c054a7610021ef1054083a0412c20d610584838042e0217393f0e51276fc4a6e94bc4ec23ac19d6098b06c58276c1ab60cbb1d53502764dd20b4b0fa58332c6fc6098b0bc58312c3fd6095b045d8386c3fb60a631413974742eba0ebd16c85747617a66d1db2f6838f29a3b17c33f0682acaaa3b0bd30bae82af415460af30fa95a4767d9e1ed6a48ec39942e2a5500a88ed44342de1611d84c5822ec7f457e1dadf6827941d0a0d85360e85d7461520b4b0fa58df8c1316178b04de8270c115609ab070c8de1c17d16c1d85e98c2a41696174b0fa58332c6fc6098b06c585e2c1896095b045d87cac13561fdb071e8298c1a461efd0559838643f860e68adf6dcfb47f46496d045d5cfb6615253ed85a587d2c1996098b0bc58312c12b609ab0fed8becacbdb0d23178e517b6155609ab04c585e2c12b60bdb3516838f2c3db4eed07318d71417b617bd19d253bb61d7a09bd1a02836d2cddb5aed0b7e87bf45f515aed85318a15c17b609b50bc582ff46ed142edb6da82572f9db0bd30f7e8348c15fa09190555836ac13161f8b045d85cec156617b30fa9543b6c59a736d27b6838dc2f6e0c7721b653db6f0da5b6d26568258c13be17ff3e3656db62fee098f0bc7951b2e6db0eb7044782bfc9959436d840087bc4f8da0e6105b082c2410ee17f128b69a8b41c7a095b24b6c262c169630a8a8b6c7ffc13b60ddb05ed8262c1b16178b04ad8296c13560e1b071e8246417fa0ab5293882154909a0bc50ff65f1b63ffe786d2a3691ab413fe4cacaa36c7ffc151e7c2d32565e1b6180209f1073282f4c18a20b510ba887d443fee1f8f3a568398c14c66a2d0fe188b1476660e3d057b8256c16b6098b0bc582aac3dd60e2b055d824641a3242ad055987da41b520b9906fb837cc3dee0c4506d285f941a0a0bc9156c85f1c12ee087b0603833c28d5b7c2d3256932b410460e6305ed85e2c167647e8a156c200412320d190b748ea4a995b3ba33a56c276cb19a39e8b256c20043de20bd307288254412120b8f0f80934b412b60d5b05ad8964c13160d8b0bc582aac13b60cab067582aec12320e6305319a8b43f860be9192082bcc9ee94d2d8732989341c7a6a2d04ed82f6c1316178b0bd5822ec13561719048c834643dd20da904fb85bdc188a7a2d05e292492f45b3241067992fd2d45b0bd307318298c3f861efd06918f38af85b08010f788399417920d292be6829441ca20b8f073b825c41b9617cb0fe58262c2f161f8b04ad82f6c1b566ad5071e55f365da64bccb3e6c38f4b19a0e63053187f0c83994bcd84008ee8c13b60bdb0fed963341316178b062583a2c12b609ab066585e041c7a09190467830844dd151cd840e8327410b941cd8f7882f4c1c7a0d230f7e82464155609ab04c585e2c11760deb055982d142e8a17e4b166c7bc417a61f6d057682adc3e1e08ff071993d341c7a3ba32c66c200413b60bdb04c585e2c1d1609ab048c8346413d23a92a7a6c200412b60d5b0bad8262c1b160c4b055585c6c13b60a9b0f6d8212c12320d19053187bf4ca9a554db4a685e02ca9b080106108348419d22b9ab4a6c20042e820e410b7a54536178617a912b4505361baa4c5904da8908c19354e4d84008256c2eb6098b062582aac1836084b048c826d471be3a52b126cdf841c7a0a6305748abbad89b770d06445313610461ee104fa5513616ba17e70bcb8274c1ba6085318e05213610021ef10740839841ac20bb7043b85f5c104608590435831ac13160d8b04ad8376c5c260e62b9c6c276c17b6098b0bc58256c13567624b6c6c398c14c617c339b0556361cca518d054a827c41cca17d30692825244b85518d8be98349c3e4e087b0fbd8315c1bce0db3068e83572cd1b098b0bd585c62f51b1ef105e982ad418360a1b070d8346c50ae098b06c585e2c18960af30615823ac2dd61f4b06f582eac3e1227230fc885f941a3217490fe285ee49ee94f0d865887dc2ee1b27ab0be955c3617a60aab04d58262c2f1608eb05ed8f3ac2ff1530d845c821bc861b1ee104119a542ba1b1ef10bf287bac17d6098b0fc5830ac119626b2ac86c30acd81a098b04ed8be02a21b09f115e3828c419117e0d86658e0cc18960d230fed8298aac1b0be904c5822aa8c1b0801048c8912c17d16a0d8b9487ca41431720d840087ca411523b6aa106c7f6c18960ccb04285b03618560e2b04c585e2c13b60b5b12135e0363f1a3b2eac06c39942fa60e8704c3821ec14f60d270b738295c152a2869052e5dfd610021ef105b2826943e120e6104b085e4297eb08010f7882f4c13020d8105288394412a20b77048087c04d3ea1ef3057985bccb14969f5a17a8298c70820d23071e8256c1ab6098b06c582aac19560ceb27ba91bd617d20918bd7ac5f4ca002291f328a836cc1c0e0c1d1da750bd613b60ddb05ed8262c1b16178b04758256c3e561f1b061d85f2c13560b3b071e93dd4deea0e772fbac28a412e16f75bbba8ee5a9eeb0ca50ffc5ddd613ee59750b7b8399410e265750587955d412f60ec70413826e412320ae90fb4833dc1b4a0d04aabacf43c2fa565758bf187d4a8aeb0e07055394f52b2eb0bb924ba5a5d62e420dc8a4bac7d4c10260d4d04a6834641cd208230f7082fd29ceb08693a3a82f8ced6a0d7904c585dac115608bb06c58c9041a76672507558376c6536384105f45d1d6688209c506ed8ef2cd0ea0a78ac3ac5ce490e9687585de825e290eb7fb533da966d465dd60758fc693ed4121d7fb5aa809d6d43e1632eea7dac39dc8f6a5bb533dac2794a2a947b586b887b942ee15bb586e585f2c3f96098b0bc587e2c12b60bdb048d988c2db6b09f13dca85f4aeb6b65b506469e6d2cb6b1f0b28da9e6d63f0a46b4acdac39dc2f0a17711c8c8be02a36b41b53f44586d618aa3dc4a0dacbe0417b6178b070d831541b6976b585b58276c79260d78a35adbb54161e74352b1a9e75412f60e7b070382a9c3e160e65369a99cd41c7a095b05ad8262c2f16)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbd325619870cfb8669c30be185b841cc637e30f848376c2fb61f9104649508aaf4709f12fca839ec43ca097b04ce83674e88573a3873282f4ca54650a305f2833941452272304a7830ac1256098b06258306c2e3609db06dd826ece5465f950fdd839ec8c46087b04bd821bc2dce0e57045c823bcb0460b8311145ca8e65660bdea951c2e0c99460a2928515f28e18562feb04c58d7aa9947094f285189c8c1856098b060d82ad417be48a3afca87e34840550a384ba9b88ac1471ef105e98d0e4162245230f8485f142f661fc3074492df4123217e5068c82fa415f20979073450c8e3e0e09e7072b90bb46d514d2386c18fb3c8939552384228360cf429452385e985e0c65660c1b142b8262c3e46236ab091c5f4c13ce0e571b655788e13760ab2b711dff0c195a1fad21115588e14c62acf07315188e10461ee10f7a5688e17da1ee329118d28c2e9952238be182fb415e9422385ef8360ca3f95c23841187b8410a221a50f7a5508e1b161f8b0f8d82face80558238be982ecc2f8648fd04b9836cc1bda5d44bfe1c7e14f306094f2ea182f7c17061f0b218692b0c3fea1f8d30e19f70c2f8637e321e1d6d0c3f217dc385e982acca88608bb065d8262c1b1609db0f6d82a8c14c569c385e982144d2a2209d05a55870e3de20bd33a6187c242dc20851210685d2c14c60d8b06f987c6c87065d0ca561c30ac1256098b062585cac155609db049d826eccd0574c385e982694b6861f910ba587d2c11960ccb06c585e2c3f160c4b0f95826ac16760beb0fed834642fca0a632141839a2b6870c1135a1c20d4193a095d0b73821ec134e1fa713635750e3de2178319598306c14360e1b068d8a15c13160d8b0bc58312c12960c2b045585b6c11761f2b0f8d87d2c1bd60bdb05d58fe8c3f22085114099800c3fea7d830b7087c44154608c93dbe5310e70c617d2ba21c7c1cd89954438f7882f4cc0060b4b0ba58232c1996098b06c587e2c189617ab045d87c6c17d61fdb05598228c1d4a0c630bf28f7646f0e0d110f8485b8487070b890b7a5f60e17a61fd30be182bd418c60e73055182b642fc97983be41830ac1256098b062582d2c2e560aab04ed824ec137608511fd187b84cd070bd305c1834641cc60a63073485f0c15662ceb2141c2bcc86057c8385e987fd4fa060b4b0ba587d2c11960ccb04c58362c2f161f8b0625822ec3e5609ab059d82fac3fb63fa305c190c346fc60d19053185f0c1cd20ab306f982bcc2fca43038fdc87d4afa071ef1073282f4c3f220851300187b842dc208ef043787c24117208c9390182f7c7fe61783055a8306c50ae098b045585b6c11760be905518fe8c3fa67a8cb901c7e347d9e5f952101c39ec43ca097b04ce9300eee1a3e68ba01c2bd41ce617e4b201c34a475a65ed4bc01c20043de21f910428833842dc23372b001c7bc4644226b2bffed3ff41a315ffd848c9cff41a314ffd840082144c94a76252306839042eba0e68b5fec2464bbfa0d18b9fec20043ee208f10710835042f015dfd84009d7f448961780bafed1574100155fdb50682002cbfb0bcf0fcf9bef2f3fb08010b9487ca4653617392fde547f61002637d04ca83654147a0c0f0fcf820fc16020c81066e827741b6a0c1b050d8386c1a36098b06c585e2c18960c2b0455822ec3e561f4b05ed82eac7f461739287e523f617a617c31447543f617a63823142b8208c2f860ab306f98e1044e46085123bec5b84f6fb4b7d048c9ea3417d14b7d87428361417d270bcb1bec2004df7a17290f94835dc179e0b2f06ee87ce4ccfa0e190555826ac1756098b0bc58312c18561f4b05ed8346c4e4608511dd38398accfb1ef1058582f947f4608bb065d826ec13160d8b062582d2c183609db0f6d824ac10a21f9106da85b8419ea1f09043182c4464420aa2b03ec7c2c2e720e192fdec7e1447556fbd8f7882f4c9c7a1f6d047682bb43e1e1ff10504906f413ca0de52f5e820049c9a0e3d3cae8306c14360d1b04c58362c18960e8b0f8d82eac12320d1904f495532837b1739375e97af618aa29c4b75eda4f4fa7a1ee506c29ecf419320801285e8306c14360e1b068d982f413160d8b0bc58312c12961f2b0fa582eac10a21f91067087c44184270bd873483862a17b29e7389e582f618360e1b04c585e2c1d160c2b04ad87d2c17b6352110e05ecf61cde4d490411827841cc6382304ed8262c99b97d3d8b9c939341c7a795d070d8346c2f160c4b05ed82eacd5a9693da0a68925cfb39713d84da93374131609db17d38398abc7b0c07064393e729c7b1739040087bc4e47a09090f80928f413ca4b9ca51ed86d4469d723d840082f4cdeba61b5202e96774ab3a419d06da826d410aa0a55266e85e04131617d504908288415960d2b04ed838f41cc60a6306ad82d6c2f860cf50fba8362c2f16415d0595838ac13e60df331ce87bc43dca1f65066487c242f12178506c285f42b3bb08010f7882f4c2e8a08c50499993741b6a09b5052a93374131609db07318298c4bce16fd06ad85d6c1b160c4b073587b6c10960aa318c285e0299bb080107458256cf73964dd860d8386c1a36098b0bc58312c12b60bdb05d5838f414c61efd1b6f5bd7610020b0b04f282f9494ba4e4d071e9e57418360e1b068d8262c2f160c4b074587d2c17560919068c827a42f02455d872082142f2bb080106da826d414aa17d505fe8fccc2f01415d840082f4c1566559d045d82aec1316178b060d82d6c1b6a479d04da529762eba0dc3062a82004c36a0db505f28306c1c36098b0bc583a2c2db61f4b05ed821443f22086306708c47c2f01405dbece8306c668e0e1ab7cec370cebc94f9d84b694472ef3b0c9d059655e76183a0a13041651e7614aa7b9d871e85f542f016b9d863883222973b1f0b30f699bb4555d639d86da831548b397d9d8400836d4136a0c55052a9aa72ab3b2ad70be1966728b3b66ed2726838f2b33b0bd305c58d8cc6eae178b06918e9da833b0bd3060d8386c50ae098b0bc58256c11760bdb3d4ec398c1b86) (ReplayFast.packedGroup 6 0x8cf051485e14e6e55a8ba3598ee8ad5170bd305a185d0c3e9e086305148276c13160e8b0bc29942ae917630b0f7282794f0165f0b0fc69882ad1170e8b04258262c18960c1b04ed85d6cc4615f0b85e9956749616098b05a58276cf0060e630495964344b954b0b8615822ecbb65530b8fc6824bac6175d0b0ba787e3481e55d0b85149e02c3f1a620b21055542e1b920c88b285c2f6c3fb6178b062585f2c1996720ab885dca4c14c5510b8f7882f6c406a178b0f8485f2c9e194e0b8f75837ac17d6098b0bc587e2c1d1617cb04659c82e3ee246f304785882ecbfa0e5ea105dd6cc13160e8b0615822ec7f465db2aa05c7bc417a6174515f95e02e3f1a49f2ac05c7bc417a672b338f992bcc3eda08ed057687c3c16fe08ff071985d3c3e720a2931f95efce3e0e09e7072b9d54a97e70e3d266e82ff4498963f38f85821141b1a777305698334c6dde69f305de8d9141a3222e31f405a7ce9e9a0e3ca4f9da4cc157d71f38f7882f4c168a174505fb8293c3e720a290f8582114932617e4a379c200410a21f9105208a6f295e774f3050783a3c171e0e770f9c85e14b4656cf38422931cc16e174f38fc29fdcaa9e7172704f38daa412ba09f1073285f4c98063e6907058aeaa81e76ad305a75fdceeae608cf0f9c828a4e6e57773849d85cec3e76098b0fc58312c1d160dab3b495cdce1b1a75b304c583a2c18567eb33c018994cbff97573acb987d3c3e726b330f858b48ab2e71f3930b95a5ce1b1a6f9d3e518df8c82e5617386c69b14a82e727233c015f9ce3e1668533d495b9ce1002095b05ad85d6cd1a6098b0bc58312c16960dcb07158212c3ee217810f78822c4e7661f08a639c372c1056228704c58312c3e760ad318438a56a90e74073041588a1c18965ad2a039c7bc411e21f710768822c43e120c2b04c5824ec4d8a0cd3071e82bf479b173b3840087bc41d120cd114de83642bb670bd33c01934746fc575b3840087bc416960dcb042887e4411e21f710744829041042174911185face1b9617cb3759c262c2f1676b3861587d2cf00566b38748832228d6709db0fed8262c18960ccb35b15cace16ee1fcf0f97826bc2f5e0c4f0f9c828a42f0a0d8d2ace90c4c64e67802ac59c25ec154e0d17062195582a1670919068c85ba43dd25088af99d4534e9596f3384ed82f6cee67098b0bc583a2c84a54733bcea825ec1cf64574b599c276c17b6098b0bc583a2ca5a54333b4999b0cafa673d870be9574ce13e20c5706ab821ec3ef616e706438257482a60d5cb499c2adc131a6fbcb899c38741cba2b471351504ce3e420840bf19c3994128a0cf0b719c2d74153a1f9306968274c180630aebd19c208418095a33840087bc414a20e5104a883544131e178f235a570ce18da0b4eb619dab4c9867098d294e5d0ce1002095b0bad8262c18960aab04258c06290670801049d85cecdfa6098b0fc59fd4c2f016fd3849d85cec13161f8b04ad836ac95a60e3cade9dcf4c109622f916c95cf4e1d16084b04c58312c13b6093b0bad8334c15a6349b055e8b1e28ba71f0b39ca8b48c13b60ddb05ed8262c1b16178b0745828ec187617cb059d8334c42460ad2a369d4a74131a08b6ad69c7cec54316ad384c6938f295a709e9048c5cb4e106a0b2ca969c30ac2f9609ab2e295f34e151a6d8cae69c20d42e196cd386e88a314d1a60ad306f187b8c1c7a264710a25a34e12b60b5b04c585e2c1b960e2b17225fd4e12b60dab048d8200452460d19048c838f42e820bfd075a5ad4e131a51fca5a9c27c41cca1f31056487dc4152a17cb06628b4642fc9755384f885f4c10da3f5aa2a9c210469020afaaca9c7bc413c609c50be1825cc2fda2ebea0a9c287471417e5384c68243abca7299b3ec95b94e1d16084b04c58312c1556175b068c8246410d237c6a529c276c17b6098b0bc59094e12b609ab1bc95714e55b25ffcb629d5a4cc5254c5384f885f4c3e0e09e7199085bb43dda085cb429c2f4c12760b3b04c585e2c12b608bb05ed9ea7414c54f9386009155416b95793854882102cf276d933ec982aac1d56098b06c58256c2ed60e3d0434839e2fb2709190b7492322db270e8b04258262c18960aab04ed85d6c7c660d18b4c9c2a4c952549938f75837ac1316178b074585f2c13565ffcb749c9c8ca312460cbb49c20acbff9569395f488fc4f1c63f8abd49c2b4c3dc60de32c5052a4e193a5604b949c256c11762826b149c7c2c3f0a3273218989c8c10a21f9136099424c13b60bdb04c585e2c1d1609ab35895424e14c60e633e768ecccd6260aab06d58262c3f16095b0b6d85cecaa3a0e3cb589c2004710236df0720830842f0143138615838ac1256098b0bc58312c155609db05ad826ecd225591385a18fb4ad2273fa305318398c57663cb2b089c248c1c714113aa808bb3afc270e57170090c8adc270e2b250988fc2ec2709db0fed8262c18960c2b066589c8cd6c54a13918c8a51ae4271fa70433821ec14f616e7052b8c5aad82708012cf18c9cc89c608510fc894f8c162209113fb18f64ccfc60b231413838f476660bdb0bc085e2c13562922b3f1c200414c6375705ed85e042f160e4111d254f8e11760cbb055d8262c1b16178b0b9582aac19560b8b05ad8f64cfff959e3b3718fe8c11760abb04dd8262c2f160c4b05a582e2c12560851267187e42cdc753ed042887e44e5c63d9328a699f32e5c70b5b0bad85e2c18960e2b04259338ad9c71ee91d995338e10021ef105708238466e544e38fc89e38e3de2322107089fd8c7b26385319aa8f0843e117f63840087bc416b6175b0bc58312c1c56084b0f848f0842f016b63842887e4415c208e11bb958d8e1002099506ca82e5416020c8104ee9ce8aaac717f52cb182e9c7d862e00acb1c3574605217f4a4b1c39ec43ca097b0f838395cdb6a36a8af31c3994129e0a451f675d98e3eaa083505da5998e3eaa38daa331db88cb8460c8505c19518a94c738810fdc85f92a4c709f1073d8879412f60d9d0f839310c527e0c88aa31c7fd43de2))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5fbb9b7790c92df770bd3071e9816c12b60b5b068c8262c2f16172b05b58276c15760e633d1685ecc14e61fc312c3839a2eb7709f1073282d742fa60da306a992a74155a0815058797824523e6515176783274180e0a0707039ebd410f60a7b04bd83acc160e0e870bb387d5c11f60cc704f382974143a0c891d4482ec418220e91070688c9c165a6b1505c8832e412620ecd045e85d8412d217c0bb9dc7bf412320aab04d58262c2f16095b045d82f6cba3a0e62b19dc7bc417a65a5b3a1d82d142e8a1f45046f85b7c1cbe0a4f248e9b8ec171a0d53073292a74c596752b3e92578ee19ea0b90b71dc3994148a0e452b1dc7c7c103e463bb729942cce71a0aab04c5823ac171a0a63361d9816c17c66792b61dcdbbc3dfa17f8ba1dc2f4cf7b60d6305b182ccc177e098d0fa9824ec1676173b04c585e2c3f160e8b061587d2c1b5609192f6d83462f7b70bd33b2d9bb6c16861f430f9987d742dba2d23302d8276c1bb60bdb0fed8262c1b16178b0625830ac11561f2b0f8d8332c1a32098d262d57b6e4e465dfcb76dc2f4cdcb60e330ba7826341cca0d5326f49cc6ca1b67c9b272d9f16c3dde0e6f045c92a74148a0e45054f8247ca166738d05558a7a46a8d48db873794534a1d950db840083994c40a62cb0f77822e4953a0a45072282a7c123e50b3372982aac13560bab39c68262c2f160c4b07318298c11d616db0fa58346c15460d930b7e87ba4156a0cf5052a821441722178105b29e8cadcb7098d23555396e94a63438bb2dc2afc137e6172b32dc2f4ccaea2e9f1f955696eaf3609ad055f826fc1cbe6172b12dc37acf0360beabe2dc208cbe660e62b62dc308c461d4c5bb7498200448321741072087bd2f0b70e8b04c582aac13b6091916919b38ac0b70aab04d58262c2f16095b05ed8b48c1c79579b84d682efacf3717ef18308ff4464423728b5cdc36348d554b9b8b9c9b66ae7370c013cea9ad0c12f60a9105538bbeadb370bd3214d87ccc11660e8f16918276c17b61fdb04c585e2c18960e8b0615826ac19962723274dc24641a32569b86c6977f2cd370a1d35ce51a6ed236231b3cea825ec154e17e704ba99d2ac537175d273a50a6e3f1a649abe4dc3a2c1096098b06258276c2eb63546b24dd546c3e1e08ff06c69fc6c3f7e231b075685d3c923a491abf8dc8c6cefd60c013cea825ec154e6663316587bbc106a6b43141195e4ae6370e650b8a8b80418ae0e5706ab821ec12f61f7b2f1e5546e1cca621b208985c54dfd6691b918d9246e16ba0c9d04ae85b9c13ce087b04bd8319c2ece0be705539bd2acc370919068c87da413520e390bac830442ec20b90b10ddd06c1cee0ead37f582c3ad837710b260dc84c43e21741bb00d8293c1d5a6feb04af5e06e1316178b0fc583a2c135608cb35fe5806ec2e608cf0756839fcdfd7231b28f59dfae5c020c57052b8255c1aae087b053d82dec3ef60ca704338369c190e5deb8600827c4193a083533318c02450460e75050e821042e1a0c910644547ae18020b5d3cea825ec154e17e727c99998c193a08353c069ad0c50460803042082a84404552eb873294eac1a16171517008395c12f60e7b06c6923aac9d7596b073b513ae10026cd30bc09b9cc90e548eb85e99edac1ac60b63059985ccc171e1753049d8262c18561f3913919392af6d708010f789a5ac14a20e5104a88354412120d0905bb8283c1d1e58750f9c965ac1cee5fab26a5565ae14526cf2b4b5c7bc417a6726b0fb6823b415da1f2f051f82dfc1c661f3924f99e9acbf2a5a6abd35d4004b4d7174f0422828a4c715726b85e99feac168617430459826bc167e17a304ed8262c1d160c2b0f9c89c8ce19609bf203587d3cbf2a5000a035c2114ca157fab8b9c9beaabf571f8525ce5beae8d561fcf042f96eac149e0a29042294e2ab75750012fca8397c3f0a552aa9d5d562c92960d8d32d5926ac16ee1fcf0f97826bcd35565ab85078217c147e0b3f34d5c7ce48d5549ab85e99c2acdd561f33045987ce4e1964250b755c5ce4d6a67e8910128c48c8d57559d2e5582f947f4608bb04dd8262c18960b4b04959e00ab9570bd32f8589c8c1856092b2c868262c189609db04dd8971a915708230fcc5c2ae2e726a2b389587e143de2772b048483424b465772bbd959a4cc157e52632fca5ecae3e16592b362983994aa560e5f2fca839ecfa4a097b3165953ccea5708b90fb7554ae9c9a688b30f6920ccfb95592b8732829141c8a6dcab895c2f4c168617430f99822cc1d1e086304ed87f6c13160c4b0745830ac19964172b515c399417a62ecf064283454148a0e4533e582d0c2e861f33045983a3c3eba0d9f04318276c1bb60bdb0fed8262c1b16178b0625830ac3e5609ab066594622cf971f0b040087bc4f5966dcb05288394412a20d51048491ad2fb970e3d1b778334adb970bd33629824cc3e3e081f372998b2cfb260aab04d5836ac1316178b0fc58256c2db60bdb0b9d8298c6a8e0cd31b7782a8af5970bd3065987c3c153e091f23c598a42c5976f332165c398c14c60dc31bf08256ce866098b067082d2c15563d9105c85a32e3dd6773306f55c32e17a60b430ba183a3c58ed7f4b8f858e39abe970ca13bce5bd2e149a4a9327c98200c765d674b85ae974ccfa6616e7043d8269c3f4e0e7527c9820d4193a3b2f0ffe82c329a970a0f2fca8243aaa970bd30562836a4b295794b871283522b29717e510598f6ca92970bd306b182d8c1666173305c787ce43f0a7a4aa725c24ec1676098b0bc583a2ced657a4ba8258363484960be505b283394b92208d2a125dfe2c10020d19048c9112c2f020c21342587e4288970801072082144d0971f4b0bc582cec11a5504b87458262c127608d2bfc5c2aacdd6609aab7c5c300410822a810bd8822841a09478b849d85cec13161f8b0745836acfb25538ba7059502ac717777306698dbbcd3e66d9306e19942c1cc5558bac05832343e7208010f7897a2c14a20e510484834241d1e0b8f303a57a2e17a66a8b3a4582ccc2e66) (ReplayFast.packedGroup 6 0xe8b0615822ac3e5609ab066589c8c5bbe1f912efe830841a320e8505f45935eb3d21f0b06c19a822b1af08012dab826541b2a0c0f049f85cfc11de17830fc28cacc49a60c1b070d8a15c19b2384aadabd755ccaae088f074782e3cf4ae0d8312c594baabaaf1fff0b7f827fc151e371304f75955e82ae56572f7d82bfc2f0652eb33cd82f943dca777aa0abc2f4c17ba0b430ba1837bc2f063092ab2bc7ffc2dfe09ff2f7d5e95ed4ae1783317d5a95eb8ae0d450bfb85f3c2ebe0adf04ef97beab8af49fb242b9615ca8ad7457ac8982f4aa8af1783297587c2c3f0a777aac2bc5e0c3e166916a42bc3994830e5617068582854122a171517008315c14ae0e57043d829ec12f60c07040b8245c3f8e0e7b076385f9c2f0645170fc2826e4f22e7996aacbc2074cb2f0c9d0bc68c022f32f0bd3348b93a5c17ba1f33045983a3c3eba16dd058f9e05c1b3d4e9785e99ea5c1666173305c79369af52f08010f789925c14a20e5104a8824241a121f01040485bdc13ee629b29f69e9eac92f0801060087bc416ba0bd306d19b45cd8a61f6d047682bb41c66091f054f9b94cfb26738d06d582eac14c60e630fc58312c1d860dc30b9d8346cf9ce69f2b68bc7bc417a60b450ba287d14ac75451786989f91af22f08713ca39be2ad22f080105e985ca41aee0bcf059782abc1b5e088106ee9299c710156178bc1825d41cca0bd328b3832141c8a0a4527b39a05c17ba1f33045983a3c3eba16dd058f8367c3e167817bc2d9816cfb25681785e99ff9c1666173305c787c2c9b4d7fe7840087bc4c7ce0a5107288254412120d090f80820242dee09f7193987c2c8cf563e784008300416ba0da330739b14c123e0a9f0f8598b2ca1666e530f7782aac1b560bab39c683274cd8e098b0fc58312c14c60e6304bd8256c2e760d1b07618370c2fce0a17068b838f4f9cf08fd1b7785bf4117a0a430fa98cacc15c61f95052a87df42f020ac10fe0967eac1cf1ef105e982d142e8a1f45387d53d9e100217290f94832a41aee0bcf059782abc1b5e55fd07678273c3e160aab0755826ac13160d8b0bc5830ac1176176b05dd837ac679660fb1c555459e10020bd323239019c2e520d7705e782cbc155e0daf04408377471021f0b2533c2aac13560bab04c585e2c18960c2b0ff5822ec3e960bdb068d89c8c14c60e63042885f0c19ea0ab31a4b82ad280cf0bd339d382f74168617430f99822cc1d1e1f5d0b6e8218c3e161f85367d5ce9e17a665a7059985ccc171e1f0b0fc29369e8fd275a7849d9c61c9c9565a78400830043de20e653d938294412a209090684824043e021f0b0fc29a14c814e16f7069882094fc8e097b06c38335cf3aa5575064e9ffec17622f090632833c42e420d0d04858281cb3f60a93053d82b043ea60dc70571823e2814f629b37dd8dbbcee761f5305318278c13b631793d165ec9e180209f1073285f4cd58e1f0b0fc298b2c3dde0c9d045c9651c123e66c704bd8381c188e45c7211393fec3e4208712cfd82a7c158208c137298d224e71a0c89073182c1c190e0ec3043d87dec1a8e0d57143585d62844f08010600827c41cca086504d19771c19e21f310f90821c4b3f60a9f062082304dca650b31a449ce342f020aab06448398c2dd2098b0b838370c1c964cdd053d82c843e8e08d7060892c92bb8f0c0104f8828c412620c8929fd967ea8b8f0c01073282ec43f4a6d470748833c413462f09049882e1cb3f60b7b04508231c1c7166c786c3955d4fff60e9117845ab1e3f0a1ef1073282f4c8d560b450ba287d143e1662cb0fb7822e4b28e081f231d87c7c10e20da5064e9dd1cfff64ffb04bd8294c1d8e0827128a5dd1e2fa66d4707598294c554e7347067883a445cd573478600824c41b9a59fb2a508228442356d47b0919603412f62f8b0703967ecf28f093106785651e1cca0d3104129f91c12f617271895955d2fc8f0c010703833c43e4208712cfd82b044c014647be929361ce70e0bd322238358c16c60b3305c785dbc3e161f852d4587d4c16ca0ce52e485111e3f0a08012dc387c2c8d560901047b945345ac6082322f69beec19ca0e63048c9249413b60ae9334656e1e3de20bd304769861ae70f08010b94822a4199e1f0b1309833947ad54d8785e987f74168617430f99822cc1d1e0d6f3b098218ae30f098b061589c8ac30f1f0b246d5061e1cca0a8b04a28300413e20e6505ae85f4c8a0e557504bd839ec1c0e0b67047385e5ca89a0c9d2383836cc183a0a13052e8aaa42dce1ee7053e821ec14f6579d058383a1c2eae0a3104988957cc4920c892cfd87f94d2e947078600827c418ae0d57043d87dec2dce0c87052e8287419120bb13f19824c41b9a5f4b2cfd5141e2fa60eb30fc982a741cca4e0704bd8361c19ae7bf33ffd8319490294e078600827c41cca0b5d047385e5ca89a6e33185783b4c3ffa0c0305e682734115a0a5d05d887c842dce1ee72cfd821ec14f608c1058389c6c150e0c890ff283522fff709f10f838279ca1f54ffb84f885f4c87f60c8905838321c10f61f7b0b738355c6d9553fb865085c849bf543fb850e828c414ba36c70678537ee2e0e0887053d82dec10ce0da73d94567ee180245530430527ee1286098f07578337c2efe17ff397d57bee8d562e13277dc256c16b6175b04c585e2c18960b4b07158212c82e572fb8bc191aaaa5f70c110fc858bee3de2170905db821dca5396cfb84ed87f6cc0b6098b0625824641a320e8b06158332cbdb570fb8f859b8eaa1f73423052e583ee17a60b65065297deeb2a60ab2b7bdc26b42e9d4f7b99e582acaeef708010f7898cec14a20e5104a8824241a120e8f05c787c041012090f05c68c9cccaf60e77248e9f9eacaf75f75204e8372c2f96098b0bc58252c12b608bb05ed9b06afcf70e6507389d6ec148a0e4504fb85bdc8cf7629b3d3dd21ece4f61ee91ea997eeae4f70e3d302d8f8c412b60d5b048c8262c1b1608e9060d8276c1a960ab5073187c44bc75487bbc4e97eec1c7a095b04c58276cf9a5)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4c1f918d97e54a3d6491ab20fc30441c71441f8756828a43fbe5def047787e341b1a09f128f78b80414ae095706ab829ec16f61f7b04338369c190e5597073a83274106a30090b8682874cd655def86c690c34958660032a2185f0c6fc545ef873285f4c2f4a0c6506059e03c404551ef84ba9198ac3df0e653277822541a2a0d8d3e51825d4de1d56efa0179ca3c1452552f2c979e7f4abfa0c8d06d587e2c3f96173b0fb88334c3e620a93064e8808ac9df542f0514943bc15ae1777070796f4cd2e550ef84009b4bc1d2a099505ca828f4166e0c81066e82774889e57af3b379f5bc6b860d8d11d58d7acac1a0918beb7c2f4c156608bb065d82aec1376098b06c585e2c1896093b0655833ac1ad6092b066982b4c750e35c305f48c7aaecdf786f3d3782b4c1b1a2134bd37c24ec1676173b0f9d8262c2f161f8b0625830ac1bd60dab04159b6bc2fca1f710f7c82462f0df1ef105e982acc117609bb04c58312c1b96093b049582b4c3ee23535190255ebe19e61fad32d78264c194a0cd3049d87cecb922098b0625830ac10566daf8f788a3143ee209891902596be17a6089f325795abc61362d071ae19ccbc19a60ad30f7987ee418f217e51e8c823c2ad5f09f1073282f4c6b8608ef06d287e34ab1a732f066982a4c3de60c9d1ff58808c152a4b5330ca592be13e22e01052b8395c1aae0a7b04bd87dec3ece0a6706438d70ce65e0cd3054987eb43f1a0c9d25498c0244046669b05265ccbe1276173b04c587e2c11560dab237a5b4be925e46d32c97954beb7a652eb22759f23c5e35592f871782e34f3f9492f8fd6984bce91e52eab097c20043de20a810730825842e020c0926398d70c3ee20d9105a587d2c1316178b04e5822ac13560b3b048c8334c1bf23dc305f4550bec05e0b2906eb87ddc145e0c4f3e4794bac16da092eb017dff3c805f0d8d317d5ff3e1cca748f39c783a541c1e0cdd04ee8253c889e0b6d30678307ce99e5acf05699573c113e0a452ba79373eaa02734f17005573e194a5c91076282b145d1608ef30e78b804e69e491cb0e7d7b3cbf2a1f8d118d57b3ead9e0c9d0fc688794923556cf841a87e344c46097539cd56b3e1cca17e30fef99d3c148a089f14cd8264c194a0cd3342797242e99f0bd331a782d9419ca27232e48824ac15a60c4b04f19788ac19f0e65072295d3c142a088b2a809923cbf29574fa45192a72ce9f6b4f254e91ccc191a6362b5a7cb804e636734f872b88814bf29634f87329193c138a09e30569824ec1a76098b06c5825ac2ed67f8f044f8ea1c148a087104bc8234419e20c07043d87eec18ae5f9517009798a8c9f0bd30559822ec197609bb04c58362c18960aab0f75824ec1c76092b066982b4cf09e0b92a227c8accf429784fa4278229494c5684f8fdc8e202909f1ef10f8483b142fca09f9048c5fe3e17a6093b069d82cec13160d8b0bc5830ac11760bbb06f589c8cbef5738fb2c796f4cf91e5c8f0732825dc148a0e4506fb9794c3ded658f8600827c4e51e0b510ba885ddc12ee7c8f068782db419e20c070703821ec12f60c5704f38b8043f1a7d330b8783634fce5728fba4794bac991e5c333e47c2e34fe955c8fa97587eb4b8654c8f8fd694baae91f0d8d3cfe5523e3f0a216ab247c39942fa61fbb073d821ec12f60d27072b8b8045055408f86c198beafe1f29e905a557c3e9df63d92b787c9c8cdc454f0f8f879ac3aee1f090f05c69e95c155a0b0ebd87c2e34f4ad5b0f97f498a4ad61f1ef105e987ffc2eda1f6d047682bb4156e09b7064787cbc2ebe083f051f825fc16fe177f047f833fc1c6652b7055f83634f41d5e0f85c187e14e56d4e0f84008e204123217a905d493652f41f0b8325075683e3e720a2939055283e1cca1fad0b9c9503ca5d60bc9069485d3c3e16084531c55503e3f0a440eb207d900c1cc9440f8f859a03af01f0c010f90829c2d01f4e7725cd8809446365f950ba7828a49e9a58f7227b99fdc1d5a1fbeb3fbc3004103a1f5506ae85b9c10f60b070fd383274106a4eb704c583a2ce5ee0e6f38fb87bbcc49a3173065e8310482662124b8fbd5bdc17b61fdb210685e2c189609ab06659ac4c3f2156f784f88298c1cc60923076187c348fae5962b97bc200418022ed32f9985e041cc61fc107618210411825962b27bc7ff4117944f787569565c3f7d58f784f898814c5960c9d041a87bbc1d5a1fbf2ebb8b80460120a5704ab8355c143a0a7b05bd87dec10ce0da70643839d419120e910b86575de180209f107329ad0c12ba0e91054885b9c3dce0841043d829ec198208c1058382a1c19120a1d3ca5539de1cca0c95070a87c541a5233210ba782c1c2e0e1f0704438321c10f60a7b04bd82dec3ef60d47065385b9c16ae08670bf38369c1aae4f4d101282d741d5a1fbf39db9a7cc197a08bd051a947341cea62cb064e87bbc1d460b0cb9dbc2d7411fa175d045e9893419aa1eef30db988141cea0c9d041a85c34161a0bb50bec839f410fa0d58b0dbc5f4c103a085d054e99f5c1b654eb785a582aac13b61f9104288246414c66b130f7e9b64ae56f4b9b297554ade1cca1f3527eb85d3c1a521f3905c6831b4f4ae1fbf0bc182154d86e59370b8d87c6c13160d8b0745830ac2db608bb0ba583aac14360ddb055a974dc19c2085105f287b9414c642cb1aa385bf415455d37840085e0468424cdd05ea85f541b860aa30431564de1002218126268b07c1c7a523704c583a2c99ba17811959827a414360d1b12698362c18960d850f9582eace1795237860d8276c156a16fd177492fcad86f080104ad85d6c13160c4b05a582aac1836171b042582ad4583e17810510834843f221ee5048c53f5e1ce26f7b2bebc360cd6a567d786899b16a8faf0e910bf083222b7af0b4b04ed87e4414c60c11308958f5efbae29472f855f75e12b60b5b0bad8262c2f160c4b05a5838ac10967802acebc2e0cbe1569d786c685ce4170646aaa8ebc9acc3de161d78bc182004e8ae09db06ed82f6c3fb6098b06c585e2c1896) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x32734d209228c1ced9a41851487e348785aa41c98083635a48246ab277d8a51ba4839301066e98d8bc4830b2906eb82ddc3f9efc418517826bc2f5e9c418b9cbe603d8830b5d6220828bc1a7a0b3d6f00824bc1b46530b2c59953cb8883080147c082e041aee0bcf061782abc1b5ede010f85838bc17069040e820c7b8491559041c98087ce53f0208450514bbe04a1ddbf8185e9a4c04ac459f81a54e8213bdf030ead069787e34dfd58f81d1c0a4e043e721f0b55c082115b702de01045b82e0ceef652eaedc0c5cfc45664fbf05ef6ae07670222b304a79348c17bdb381ef00bf804169d9381874ab78042fbda381c980baa0573029581074a85cdc141e085f059f822fc19de0d3906c687c2d0b0195818f859a474bc1efe0104a761606dc26c100fcc0c36353601b981840087bc43e16084548c083a041cc2096105db821dd810191818f9cb7a041d2a0a0f042f82cfc117ee480ef40c20052602ba812f07826541b2a0b950607824fc2e7e0b0106408337413ba0b833b0f6ea063f3e08df0b6faca03d5031f594140828dc3f3e085f57806ca06108a0a29395b9502c528e29e90f7560a0610021ef15640836041c120a0f57806b207b1020e950b9b82cfc117e1f0b7c40b920726021f3906c6828a4c7adf881c980a8c041a9dd881d44085f74176eaf00d440c20043de2d3017580a7c041d020e6104b087b5d81031f3906c698bec4f9e7f0f14a367c079e02094f5780c7c2cbc1dcf018f9c828a41b1a08014980a6c04132a0d9505ca82c0419020cdd04ee9428b3603930170807ac06107a0877046787c2c108a0b83395b74c061ce2fe00c980c7c3c165e6b0ed180f94042fba1fdd05db83a3c135e0b3f05ff87d742dbafe014080826fc131a173930eb79407f2020c770bc782ebd7c01f901d48082ca41bae0b7705179a75b5203a101074a85cdc141e0c2f0f9c83635c2035f0f35cd684061aa6fe00e080c9c8cb3ad81018fc69903bfc030b83254e6f8063e7e69d6ef00c7cd55c019e0186e598474897dae018400839943ffe1f0b06c1ab004165217290f948275c17ae177705e7830bc165e172f045782abc1b5e0baf5100834a4109e0b8d3e3f68807b802084f0422826b4131a79fcee00c5ce4131a5c7f2a476b0061cca0bd30fff93c3cf7fe096306b182d8c2e660877053b82e3c3f1e17af045f82bfc13fe90010467834a43e720b8d263f64006108a09ad23f4824ec16761f3b04c585e2c18960e8b0fa5820ac171a5a0ebdffc2f4c3ffe6eff045982edc3f6e0e8f06c7826bc167e1f7f05ff87d742dba0833051985bfcc3fe1f4f0422826b43e7245d2b0ffc39941a521f3905c6991faddff5cff317f92bfc8dfe0eb7357f51bfe3ffe74ff06db9abfe2e726e5aa57fc7ffc16be74ff0faf58bfe3ffe088f3a7f82a3ab9ff09ad05c69defcafad74ff87329c9fce1fe0d290f6b839dc149e1f393b3f5c3fe8efe0d370407820bc14be0ddf0727831b4cefe667f06af59dfe2e727b0ea3bfc5ce4e6fe1ed7073b8293cacfd737faebf9d5fc18a20ad70ffb959fabaff0c610b6b824dcdcb5757fa33f930ccb2fe0a0f042f959fab2ff7e7f0fe78337c131a0c6d29759e95c8bd17e7fab3f82ddcfca6547f2fd55d9fe171a5b0eab3fc2634b61d667f855690cca8cff0c770bc787b7c131a23e131495c9fe121e08b7072f87ce4d7357c7f84d6981f2b8ff0cad352b977a298ff407f3ad385d4aa8ff0cad3b87591fe2fba1fdd04df9935c1b0670cb0656826b4d4ae1f4ea03fc32b4135a55e93d2b8233a9f7f09ad2a915defe811e08b6abdfd392c8fd167bfba5f8213c3e7208452f5f9258cfc26097b0b7d87fec100e0aa7053382d9c11ce17e72b7783ab41a5e1f5506009d98c193a70bf291f87c84b17e1fa0af5fc3994192a3321262982c1c12f6087b05338239c2dce55fd06d587e2c2e7651cd0526834bc1d5a699306695d2fe1cca0d2924b197e52897f0dcb10d385f2ab17f08c1249f5a2fe193a5cd2a45fd7e54e56d70bf86008330410820c350f9085c84d27e1f55040e9d98c13e20e6505ae85f4c193a202332cb88494573272132e99821f42fea1f0d0fc487fcc1662521f06d987f94e265693f864e930fa927f0b5d0be989f1c103a24a9191a974cc185a0d5d2ab1831f42dce0d73045e821ec1b661ffd22f789c6aa47f0b5d261f9d98c646a0835063e88492987f0a4d39695d0fe10020e650fff83a54132a0d9505ca85e54166e1f3706078383c145e0c5f061f838fc1a7e1f3f05808320419ba09dd2dcf82f24192a0c15070a82c543e2a0d290494838a4664221ed04a782c1c2e0e1f0704438321c10f60a7b04bd82dec3ef61efb0bfd8351c194e16e70b8b82fec3e8e0867073d83b1c2fce094706d38355c8f3e1f350fd69337e1b1a615f073a90c3410de3d5539af87f7c1d5a5a233e5185f4c6b861ff53ee1823bc19e60c9d041a836cc10ba170d058685dcc2fb27124b9afc2d74eabe4f93064e820d42f6a0b0d066a993daeabf0c010be983274106a170d042e82c342e420c1d1cb582642c2bf084d28e687f7c1d5a35c311d59f28c11de0d19048c826a43ed25bd704c5822ac11760be9067c9442c1b720e63053183b0c124608390f8c85d64cc360be10ba587d2c1196173106c585e2c3f1617790bb582cec17d6665b060f51e7e17be09ad222756e7e1cca761f05ef88acc889e09ad065682ab4129e1fdf2f8f9e67cc6c6449d29869635af33f0e65052283914113e0c1f1ff9823a4156a0c1b050d8386c1a36285704c58362c2f160c4b0615822ac2f5616db045d87cac18d6176b0f8d82eec3e960deb05ed82eac4e461719042887e441cc6554b30519f60c154660fb23be57c7e1cca0a15048a85c54112a2e01248e8315c14ae0e5719598ffcc10f60a7b04bd8306c1c3628570fb48301c3e8e1fc7073d83b1c8a2e098b0bc58248c13720c2b0fa59e45c4e466d45320f87e42ec3f0e650f9a987bc195a441f04a79c87c2e2a4dceb90fcf554983d521f84f8829742dce087b058383a1caa15) (ReplayFast.packedGroup 6 0x7ffd4a220b2905eb85ddc179e08af075782ebd2021a5118f7887ffd12220c51048485b5c16ee0a8f04c785e3d202189118f7882f4c3ffefc1106a285d14146e09370ffb87f3c3f3e085f05af87d7c19be1edf5b08b78041cbdb6118b9c87c2c17061f855908828a584221eeb06f582fac1316178b0fc583a2c135608cb274d6c8461cca0a4f05b6834a54cc248bee108c7ce414522bf2fe08fa04558220943069f85ffd3881ac11fe20b50441c1e0d8f0fc7a7103a8231fff620885bfc13fefbc0e208f60453022901104b1a2983b0231f377730660463e7e9010f408c7ffc18c20ad706eb836dc2f6e0c774808c5ce53fc20eb7044785cbc187e1f7f057fbe6033fc308017bf082e04155e0daf7cf07df8617a6c3e1041e834cc10ee0b8f04ef822fdb7c2de0105df76f863e6a1f0b0fd683995f4c21f8505c1aef04119e0d2979a083234af45c3e18400b77841d020bb77cf0777861ccaa5e10bee83a3c15be0b3f507087d3c1a52de0160b0826fb4bc308015cf083605f3c30b836cf06e7861706dae0ecf0e038513c20c51056b85dddf30189e18fffa5b841aee17cf061785cbc115e0eaf05d7b78041c5eaee105b6a8384109daee18732be9843e16bf610427834a5fcc196e1e37085edc131ef980e370c7ffd35c20db70547be603b5c31f85607066b8795c20eb70447be60395c308010f78a458414a20e51070485fdc141e178f0f80820243e16de0160a0ac385c1c2fa614470839dc108a0a2974e08372c2f96098b0bc58252c12b608bb05ed836352602f6c158e0623861cca0d292bd16c38726020cad05b6993abc1c30c8d6730683863e16bf60e070c7c2dfec180e185ebaf983fec3e1617cc06fd86108a8f610fee82edc170673956de063d8610021ef105e9a4c05a2c2172904548275c11020ddd05c1828a4abfa0aab0755826ac1b56098b06c585e2c3f16094b061585b6c11760c6b0b7587d2c1bd60bdb0fe585cec1b1abf8168208298c1cc608510fc89800c154617c30b7087c44efea0af30ba485f943ea65f75043c87f13a2c30b8348b0d00bdf301e161c9808354ce87dc16185b6be985fcc3a6612fca6f98618c216d7049bbb9863f6e0a774e2073987f4c2b6610738a2f036cc30e65073b834a49a96a661873d825ec1caeabc0fd30fc98412c60c770bc782ebc3dbe1f3f4530c2ffd3881f2618f7882f4c3ffef7c17430835142e8a0a37049b82fdc3fee0bcf0fcf87d7c11be16df0b9cabc041cca0bc906948293c2f0a0d8d0f8582e0c57e6625b275b7a1861cca0bd30fffb3e84107a0c3d0699821dc14ee0b8f0fc78277c13fe1739578082f241a5283c1046773e863ffeeba10bee87f74176e1fb707478363c15be16ff0b9c87c2cbc1e0bc96de07ae863e16ba210b9cb4e8418c216d76ee074e863ffe8e4161d082a3d5b81c3a1ded0831442eeefdc0ded0c200412eaa3217590a02842e521f290454832a41aee0d8d0f7882f4d2602dca117008315c14ae0e5704ab8355c10f60a7b04bd82dec3ef60b830fc28329c10ce0e7b06d38321cabfa0aab0755826ac1b56098b06c585e2c3f160c2b045d831ac2dd61f4b06f582f6c2e76272368208398c14c617c305599475c1be60af306f885f943ea61fc50bf1977ac1a5ddca18732a4c0533820c8568508213c1c8a0a4507678273c17060a19055583aac1356098b06c585e2c185608bb05ddbbf041bd660fb2b867428614520b83050c826ac2f168740c050c2004bc1e099506ca82e54181e0b0106408337413ba87214ce08321526020d5305c196e7b0e430e65498082a2c17061f853b0f7ac861cca0bc9064a830541c2a0b150694824a41c528320d190c5fdc2f9eedc0c190c200498a6332110f6825ec160e170704438321c1cf61ffb076382a9c2fce087b053d82dec3ef61efb06a385b9c2e2e0bfb0fa38219c128e0da706ab839d5dc42172906c68e2041356178b0fa594becd17dee218400a4c05f442099505ca85e54181e0c8104ee8253c17060845266f7e8861b1a8bc0dd10c39943ffe09390f8a8225524420c61056b838dc8d360db6c910e088418a217770707be603044308015010bc0842e5208a90732a4c043f0a0b832afe82aac1d5609ab04c58362c2f160d8d063582f6da0820e63066785f0c1172720d05677c0863ffecdc14ee0be60418be469ad010c20043ffe098106c085b5c2fee5e0f05477bf0617a693010bb5832ec9ef5f7c18fc687ffc2dfe09ff06db82a3c115e1f5f7de0c38fd3881bbc18514a0f03b783930106c6b97045525abc1970087e34a4c58bc1840087bc5f3020a51072887c041012f1c1073b60f062f0a8dc0fee0c383c1b1ef980eee0c2f5d3b831f377cc07b70618bef980d6e0c22bd9b830e3f7cc063707f302930105c187c2c1b1a57bef2e0c276c3fb6098b062583a2c18560ccb3c01667061aa6b6c0f4e0c20043de20a51072897dd3e3830a2968e06c70655d25f74e8e0e4c042f0a32732fba87e441b9617cb04c585e2c1296095b045d82f6c7b26f6c1cf009306b6d831ef105e9bb105c482a8c10ba2828dc17ee0bcf0fcf8217c11be16df6f008397c3e7231232a79825ec1cf61f8505c197e54149e0a2915f987bac13d60deb05f59a32c13160d8b0bc587e2c1d1608ab04ad87cac135608cb27078e2041b1a4ffcd460c20043e16fb4105c085ca41aee0c2f0557836bdbc020e2f0f9c87e35260254f304bd839ec170638812fca99efc1356084f0bc5828a41b1a87418fa590f0bf683b341041e821dc171e1f390fc282e0c1b1af341c9809369b6683c9410bee82edc1d1e0b3f0fae85b75bc0209bf0f9c87e34a9e6097b073d87e1417065f9516919816c3e9e09db0fed824641a320a2904c58312c1d160ccb2b4d725077c82938160a0a850410020e816f00822db42831f3955207050610020d816f008243b7c831739672083a542e6e0a0f7cc0739076c828e4186c682e0cc5f5b6418400aa9041b02097506c6a4c043f0a))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = pos 4 ||| neg 8 ||| neg 20 ||| neg 32 ||| neg 38 ||| pos 43 ||| neg 49 ||| neg 56 ||| neg 60 ||| pos 72 ||| pos 84 ||| neg 103 ||| neg 107 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 4 ||| neg 8 ||| neg 20 ||| neg 32 ||| neg 38 ||| pos 43 ||| neg 49 ||| neg 56 ||| neg 60 ||| pos 72 ||| pos 84 ||| neg 103 ||| neg 107) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed33Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 4 ||| neg 8 ||| neg 20 ||| neg 32 ||| neg 38 ||| pos 43 ||| neg 49 ||| neg 56 ||| neg 60 ||| pos 72 ||| pos 84 ||| neg 103 ||| neg 107)) (b4 : f 4 = false) (b8 : f 8 = true) (b20 : f 20 = true) (b32 : f 32 = true) (b38 : f 38 = true) (b43 : f 43 = false) (b49 : f 49 = true) (b56 : f 56 = true) (b60 : f 60 = true) (b72 : f 72 = false) (b84 : f 84 = false) (b103 : f 103 = true) (b107 : f 107 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [8, 17, 41, 65, 77, 86, 99, 113, 121, 144, 168, 207, 215] := by
    by_contra hno
    have : (pos 4 ||| neg 8 ||| neg 20 ||| neg 32 ||| neg 38 ||| pos 43 ||| neg 49 ||| neg 56 ||| neg 60 ||| pos 72 ||| pos 84 ||| neg 103 ||| neg 107).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 8 : Nat) ||| 2 ^ 17 ||| 2 ^ 41 ||| 2 ^ 65 ||| 2 ^ 77 ||| 2 ^ 86 ||| 2 ^ 99 ||| 2 ^ 113 ||| 2 ^ 121 ||| 2 ^ 144 ||| 2 ^ 168 ||| 2 ^ 207 ||| 2 ^ 215).testBit k = false
      have h8 : (2 ^ 8 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h17 : (2 ^ 17 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h41 : (2 ^ 41 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h77 : (2 ^ 77 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h86 : (2 ^ 86 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h99 : (2 ^ 99 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h121 : (2 ^ 121 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h144 : (2 ^ 144 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h168 : (2 ^ 168 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h207 : (2 ^ 207 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h215 : (2 ^ 215 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h8, h17, h41, h65, h77, h86, h99, h113, h121, h144, h168, h207, h215]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 8/2=4 by decide, show 8%2=0 by decide] at ek; simp [b4] at ek
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 41/2=20 by decide, show 41%2=1 by decide] at ek; simp [b20] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 77/2=38 by decide, show 77%2=1 by decide] at ek; simp [b38] at ek
  · rw [show 86/2=43 by decide, show 86%2=0 by decide] at ek; simp [b43] at ek
  · rw [show 99/2=49 by decide, show 99%2=1 by decide] at ek; simp [b49] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 121/2=60 by decide, show 121%2=1 by decide] at ek; simp [b60] at ek
  · rw [show 144/2=72 by decide, show 144%2=0 by decide] at ek; simp [b72] at ek
  · rw [show 168/2=84 by decide, show 168%2=0 by decide] at ek; simp [b84] at ek
  · rw [show 207/2=103 by decide, show 207%2=1 by decide] at ek; simp [b103] at ek
  · rw [show 215/2=107 by decide, show 215%2=1 by decide] at ek; simp [b107] at ek

end Packed33Bank.L1Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed33Bank.L1Proof : Packed33Bank.R3.H1 := by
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
  have b4 : CertH5.Sinz.extAssign p w 4 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (4 : Nat) = CertH5.slot 3 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (3, true, false) (by decide)).mp ⟨i, (coord (q i) 3 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b8 : CertH5.Sinz.extAssign p w 8 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b20 : CertH5.Sinz.extAssign p w 20 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (20 : Nat) = CertH5.slot 19 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b38 : CertH5.Sinz.extAssign p w 38 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (37, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b43 : CertH5.Sinz.extAssign p w 43 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (42, true, false) (by decide)).mp ⟨i, (coord (q i) 42 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b49 : CertH5.Sinz.extAssign p w 49 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (49 : Nat) = CertH5.slot 48 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (48, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 48 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b60 : CertH5.Sinz.extAssign p w 60 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b72 : CertH5.Sinz.extAssign p w 72 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (7, false, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b84 : CertH5.Sinz.extAssign p w 84 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (19, false, false) (by decide)).mp ⟨i, (coord (q i) 19 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b103 : CertH5.Sinz.extAssign p w 103 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b107 : CertH5.Sinz.extAssign p w 107 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact Packed33Bank.L1Data.block (CertH5.Sinz.extAssign p w) result b4 b8 b20 b32 b38 b43 b49 b56 b60 b72 b84 b103 b107


namespace Packed33Bank.L2Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed33Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x7f501f5417aa03d41dd58375027543da81dab81b501ff435aa0ad402d586ff0735419a809abc01a83eaa0f5503aa05aac06a81aaa09540155c1ca814aa02550e2a062ac08a810aa00541f95f05fe07ca81e543728172b01ca0eca80ff03657052e02ca8265404b83bfb00ca0f4a83a501a5786a502a54052a0c940c5d81250225401283e2b837f011743628062b02fe0e8a8345027f7e051401fd048a878503856061402150e0a060ae041408150f7e8217001761fe41f9d03f207cef0df203ce82f9407c8373b06f202f2807903bf70f72077286b902b9602e41ce506720272f823907d941eca07641b6582d900d941ac80acb825902e7402ca1e640e6586990299404c838cbc0df818ca04650d7e0432c00c83f4a0fa4039dc0f4815fa02fc1ba582e900e943b481b4bf816902694034a1ea40ea5873f01a943548154b876700a94394a0ca404a58229002941b383e4bc1e480e4a1b2505920f4ec1d383a4a0d240525c0d38124a01250f120712c0c48144a02241c25f0612067e810941048004b07e203e286f106a7705e201e2877143d881d8b014e036286b102b1780b107274398a04fc0cc581310231401883e8b83d101d143688168b01a20ea2835102517e01441e450722823f019160c9c0a450122024ee0c440445007e821107df600441f8507c203c2f0dc207be82e1407083e3b0ec206c283c7026170d8e00c281df07a160e8406850dbe0d42f82a100a14390a0c84008587c103c140e08360b82c100c143a0a0d041d1d8141024141a38020bc0a38123a1e05008e0702c0c0816fa0a040205c1c38380a0c04037d81010201400083ff3fc1ff00ff21bf90e0e05fcc183807f21df80df9c0bf013f201f9020e040ec3af83df20ef80d7de0fec057d03f686fb01be6097c1af9057c017ce1cf80cf9027c823e003e61f780f7903bc00bef86de079f416f2037803ed875e035e40af034f3877b037b414f202781c79831e011e410f00bdbc13d80f721bb905dc01dcc3b701cfa01ec0db9c0b700cfa01b80eb987bb01ae435701573f0776037680ae4397034fb065c0576812e022e70176005c829f439d83e73039c0d9c82ce009f780ce023b438fa1d380d39824e004e401d83c7387db038e40c701edb03b6051c86db008e7c387018720439063e05b6c06d808fa08381d6dc1ad810fa056d001c003ec3fb012da0fd8016de1bd81e6d05ec87ef00f660dd805d9073604ece066c01d90d360f6cc04d81db206d81ad9fc15b005b21cd9066c026cc11b001b21f580f59c0eb036b203590eac06acc0ab012b201581e59e0e581a59052c8096031b61c580c59022c042ce00581f9907cc81e6021b61b980b990ecc06ccf816601a6435321fac0fad80a60726419300f5b86eb03ef40f7a0898009987c603c640e303633c377816321e19030c050cc043038320c180bbdc083010321fe80fe981fa077a41bd01dd3f01de04d681ba435d015d30ede06de80ba07ab702de03b4835a40ad012d300b40f34839a019a7869a029a404d21c6809bd806f07af41d5818d3811a01ab41d78355b0556003487ea03ea7c0f5037520ba9035e01d4c1b500b5209a81cadc03503d520ea906560256c1550055208ac1ca9e04a81abd005487ca03ca60b28032906940294e0128062901140e14c185008521f2c0029ff0fe407e483cb40f900e5b0de405e480f20772706e402e48272403903d930764036486b202b2780b206cb4199204c808c9803202af405781693872f075241a920b2c054982520792406583a5be0d2c052d0496804b078b60e2c062d07240324e1a480a4901248312032f604bc044904240024f0fc407c481e243710171301160ec48162026270e1600c487a203a2606880c2d05440e44fc19100912042d00440f84c1e100e121b080b09c0a1012120109045e005ec3e78081208080009e1ff00ff103f886fc02fc61df00f3d06f8039ee1b3c05f10fe607e6c03e03de20b3c06f1f0d78057881f34067805e30e780678813c023c700780fb883dc40ee03a7b0ee606e686dc02dc7834f075c41ae205700971805c0273403980a7b824f07b341ce014e301380e38831c004f7f0d660566811c410e000e30f1e07d881ec06ec705d801d8876c41b600b63071e0166873301337826c006c43d620eb0063d86ac02ac405603963832c012c4116200cc1f4d83d3028f404783e63e0f3007310d9882cc074c61b4c0d3101a60ea6e05301c3d0098878c038c606300a3101180e18f06180218820c400603fa307e803e88353030f702a604a687740374605d009d1021e00e8fc3da01da206d10f260568c05a039a20e4c0cd1c09a011a200d103260fa8c1ea00ea2083c1b51e0a4c0b5101a88093075460d50055104a800a8e1e500e510e260328c0898109a1a500a51f01280026800f43fb838a3062802288214001470fc807c886e441720072302c807ee806401a4786a402a4405221c90049183e3002443e201e2381c406c441620171b01880e88834401f77f814406f743c220e10061182840263417b807bb806307a3404221c101ddd830403a3410200023c3fc01fc207e10df00346c17c007c21de00dddc0bb813c201e101460e46c1918091a1ee00ee1f04ee037082b8405c003bb0670027087b703b77036e0f8683c340e18161b00700fb081d800c3787430343436c21adc0add814300d843ac01ac380b702434021812c30f060706818302837e020c01610f308398019861cdc1a610e060130e1c600c0d020683180118608600061066e0fd0f07d003d086e8409b8174301d00ed0823703687006e02d082680203601a0000d0f500750f81a806a8415421f5c1ff583fd06fd405403943832801284114200a01f2183c802fd407e81ebbc3be81bea05f503900d90c164006421d200d21c0a401242012009f581d7007d43de81c43f82880088438420c200421820806d740de835eb82bd0008405ea1cf40b5d83f0033d406b809ebc0f8037820bc101e00ee0c1b8011ea05c000f5c3ee81eea09c10eae06aec03803d820ec006c1f0d60056080dd405800abb06ba02ba825d005d70e6004ae819d434e8198302600460803007d07829d009d41e821c740c7581d0011d43680168380d0001d43f683a8307da03da835006ed7e0540015d05da8250036d601401e4102da04dae01b41eb5072083ad02906024006b50e200f2ef072e0d5a8310408803d03015a0e5a832d012d7005a014087cd03cd607341b3502400440f83c002cd43602065c0335874d034d40a68126b804d078d41c6a06340a3587400340434b80a03c120002021e0107000300c1400046a1c341c01c1868086a08340c018100000d410000003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f809f34c5d344cd12e69874d82cf26cd309831334cc1845cc22d611934c2c2c151609f3050583a6c19b60d5b1b684a1a6111638a9063a481a6167a3fa984f983a6a5f53081504314dea63fe61f8a93d4c2ca42e9a179095d4c7e2c67531ff3044548ea613e609aa9ed4c7f2c3f312da9859d87dea6b5308dd07018280c1ce529a984728254c15f60bfb051d832ec198e1fa7054b87e543eba175d078e8d0a269530c751254c396c71531ff304754a2a63f3a08289854cc604167920a9842c8fca618c61fcb0ff98396a4e53328104c44eca62f3a1fd29594c5fc411ca095304fd83b1c18ce089719e4826242eba1fc9042e87e546c5308b30fe9498a61d8e1f949d14c31d454531f9905758282c18553c2996e482cec67913429853987f4a485317f104728254c10ba1fc90fe987e54162e27c9851d8331a77930b3b06334af2610ba1fd299e4c319c112e2e010fae4b72611ba0d67070b83af45393085307018294a4393080105f887e0415120921071485e4255930e2506994cb261d3a17b29164c200417e20e6104b083642499308010fc885e4414c20a1105888d1c440920ba90bd4822dc3f9e0a2f1f248892413e60cdb17248394c5b02276106314f92674922e49872d87fcc3f9617989d24cb60419863c489924c28d410e9224985e585e6278930bf1072982f4c1bb60a0b06a58c12615c20a889024c200417e23e7112e88d5c446e22d610628829441bee27090ffa821d4166a0c0304118d22418b609f3051582cac19b63c89062c8330c40613c89856185d644061348996c08218c41c22fd104f282b6c2eb20bf3079582ce24e130ee11378823542fea3e0916c08318c2f460b731db089e0462130d9b0ff983b6a7c131fff062d8296c1cb609f305f987fcc14560b2b064d83a6c19b61fdb0bad82f6c3f160d1b062c83a7476c20b3d12f889e041ae608650bd98200c167125f185b98a7c273e332d104724a7c63ffe0d6d06b883794148a0ee3069949bc63ffe0875059a8208c180617a3062d8396c13e61ff3051582cac3f160d1b062c82ce415ca39109db8c2c5c56e30a3b0fd34cdc610260db691b8c394c1de6297117304d5c61ca60c4b18308a5c613e60a4307218cc027ce31ff70bee8e9c415c23cd09d38c200416822461043a8292c43020b349a38c20047d620901068082d0448c2087506258292c1c960d4b04f982fcc3fe60a0b062d835ac1b360ddb16c082cd42fba34e09f58c2b8469a23cd106fb87fdc4ba23e311a5848ac611ba0a7d05be8294a69631f550770821d4166a0823060185e8c18b60a5b04f982fcc14560b2b07758336c17d60c59047a8303416720a1d043289e027c631f550fa18330c1dc2087513688208c18062fd1062d827cc14560b2b066d83164406327811fe8c219416712fd196c08218c41c209e5056d8276c17e6080b0795838ac550125d184b5835ac13e60bf3062d8266c15b636d196c08d3824da30b3d059a88604133532d186d885d9410513cd184008d00417e134d185f8822dc107a0a89052582fcc1ad62d9097a8c2fc41ca60b0b07858222c19160a8b04f982fcc3fe6080b050583bcc18960a2b0595825ac1dd60e9b066d8382c17d61fcb07358356c5b0237e11ff0824f419a61ff70bee8a44415120d291ac882b9413ca0863051c87e625b231f551a884d646100225110fc085d8417e22311114885f9418920863066a8388c11ea0a0c9148c335410ea0ec3062c8a24416220b349448c2fc47c02173907118328c11ea0915050687e241d320cc09188c5e8c1c4630109688c38e43f313511859a821d24a230a1110f04e4461ae20d6c9488c200417e21ff10fd28244474220a0115f04e84610021f8118088388c2f4608630b9c8205418b20d59042c4c046166a0cd5043a4ff86100236c11a704df8610020e81071b8d38257c3080105f88394c15121fa504888cd843f0234e106698878655c20c63060c85e641a720d59062c4ab86102a32e1860c87e6245c3093b04234f38614760c3b05204d3861ca620e107218ed8447020bd29070c394c2f460863052189d8616e60bd29db0c394c1c8629a099b0c20042f521fa9069c4b58610020bf1123087e041422179113e0834a415112e61872983bcc2fe60c0b04f987fcc14160c5b076d82e6c7b41246185f88af044f820a889830c394c18960e4b06a5827cc3fe60a0b062d8366c1bb63da196c082f4c16e6238104318a68610460b3c98d0c20042ed608eb0575827cc3fe60a0b07798312c1d360cdb04458396c18562d8111e08380412020d0115e089f045f82222118908318c10c617bd1a904b4863f3a09889a90c21642f321fe5071c85e4262430801040a838545c431f9106a0821624c4317f10472822a4155209889110c2fc448420a89043f8e08248430c5f1c10c2cf410460863070a8ff0611c21f9097e0c2fc44a820e5293e0c38a41222179095e0c34a42ec21f9091e0c200444823ec106c0837dc3fee2781059e82dcc64813ec184008e3046d830ba90bd485e6275830b7b0fbd828ec16760b1706338d3065c02175c9260c5f8c1d7938c1840082fc41ca629410fc0828442f220e2906948385418c6086306218208c167a2541856983b4c15112941840082fc41cc20961041b838dc17220b3d070a8c906104608629120c2fc41ca60add076e837744702278117c08222419120bd297c0c20044b021f8093c0c2fc41ca60b09078482f4a47030b730ba18318a5b030d7305118218a4b030a110bc88385463031f4306314860617e60d6a9f40c27c41be217b11340c28c414813a81876a829d255030c59059c4ca0614760afa9140c2cf43f020b9b05058302a490308d51c40c7d0c1819288186a487d7261030a411040c5ec413e13f018600834ec3ef60a4105d8827c256030a3b061d4cc0618b617a29180c30943f0a09149680c30041a761f7b04f8837c417620c3105204f80617720d389700c2394600209529300c30041a76178706238290416f20c310ffc4d0063f020a890bf987fcc1c9530018fb9833cc3fa5) (ReplayFast.packedGroup 6 0x1fd304498314c766b08cd0bc14acd617c60c9d06598276414092d3584a98228c115e3a35044987f4c17c60c9d0659823241a1a0dc29d1ac254c11460853062985d8c17c60f030fe982acc5faa08c90bf0833342f052fd587298307414ba0e73076182f0c2f460c5b052d827cc17e60cdb05ed8aae455920bd29f6ac5fc411ca095304518ab945f2a089d0ba483274163a0d49052e8915453ca3e85059d82c1c150e0d8707638379c112e1f970fca8270c3fa60e7310aa8a55272ab35a906294a55611460f23053c48556180208e5046e831e41cb228650fec83af41dd217670520832ec1175245586008237414d20e69113c8e6943f0d2f9586008237412a62e950634829a41cd226a5059d8319c112e0b5d14d2828ec3f0e3ea504024ba5618020953138a8305c142e0e17051d824ec16760c3b058b85fec108e0c67052082d74126231a5046449c5612a608cd1a8a8214c18a60be304098e8526a2b08dd045182a4c53ca0ebd05f18399c14a60a3b047385e0a742b2015059d8319c112e3b2905ae4b05617e60d2a9a0ac87a41795241584f98e05616161f90940ac2ca47a8930159c8c8312a402b08dd04a983c9c134e0d67076683af412060bad06ce87f4c162e25e5851d87e9c6d4929e5846e8254c11260a931772c7f4c1d7a0897059d8359a55cb08dd0b9e822f43fc628e504298224c5c0a33649472c3004182e0a17051d824ec187608470520824c47309336586008237412a60a531158835f464ca0a410498828143f0e0c47051d82cec162e0d9712cc4c99612a60c3b069d828ec16760e97044b8966250cb0c010bf88254c1146089d0ba48327414ba1fd304e18d6a43fb20c5307748f384182d39a5851d8a696148e3aa498d2c5f04140a3ea585f18eca25d4b0ecd05d64da96133a0b5c9352c251c754b0e9304c24aa9657720c01046e8b11410aa0d5505aa8335c1cee1f4f054f85f7c1c7e0b3f0f9e82af410f22245054782ca4169a39251ea2822ba724b08e516128385c122e0b3b0f9d83b1c3f8e1f9506ba831e41dbe366904374b09612a628c51662828ec162e3ec50fe98224c18a63dc506ba85f1c16760c6706ce85d727b8b08e5045185e0c4cd20ce7043782cec18f226289f62c228c17c60c9d05298cf24167617c70673835d42f052cc584728331c3f2a0c791e224a31612a60f0304c18314c14a60edf044982f8c12ea1fd3182c82f1a7a8b0ec3077087e4416160a8b04f98282c1d360cdb06ad8aae43f460c6304fe8c9161d060b3c9122cf0e469713c459334821ba588b0c010bf88bc1411262685044e85d24163a0d4914c287f8c10a63879050b828ec12760c3b042382904730b0de905024a6167d0a0b3b11bc4861655720c629f42c23741ace3cf9075e49a1611ba33c90fae82cec3f4e0d67070b828ec10a60c5305cb87f8c1d7a0d9d1ad44bc1612a6300517028cf243eba39f9059d87e9c10ce1fe3070b828ec127622b1058b8265c4b312e05846e8254c193a1fd3058b8225c14760b3b0fc38305c1ace0ebd0ff18f5e2600b17f1046e8254c2e7a0a931cfc822742e920c9d058e835243fa63cf9059d8225a73f3095319e487d7416761fa716e4828ec17c63af9858b87f4a55f322e10bbd4cbe6112e23790fe94f3e6180208dd069d83aec128e0dc7070b8b72414820c5306818360c130a0c350bfc8208246f30c671d2c4f5e6180217f1046e8254c193a0d490502837a41afa0a410fc9834ec11260b3b044b87f4a44f30c01046e831a41cd21ff8923cc25f4104138798bf8823743f0e1fa7060b87d7414a60d4906be8281257730c010bf88237418d20a69073483a4c130a0a4704a3828ec16761f8719e4835243ff13ab9864e8eca255730e5306b989d82457308530742830125973080b04254d2e62fe20eed1c9c8bf6411460b7b0fbd823ec19f63ac1051d82cec3e760cbb058b8cf2415ce0d17111c4e4e611460afb05fd828ec19761fa704738305c152e175d0fae888e62f062bd89e1cc5fc415da0d7505e387f1c14761f3b057d823ec5fb30df104f887f4459b13bd987618318a57b3095305298314c2e662dd98fd987f4a6bb30c3b051d87e1a73b30c01071d8211c148217c105e087fe26db30c9906da8268275b317f104fd8201c515209889e6cc32743fa52cd984d88262269b3391906314936617e20d29071482a2261b33ac104f84836610020e53059583a6c167a3b6106a18bfa42e71235987298290c1c860ba29aacc33a410b125598ff987f2a72b308cd06cf4a566163a098898acc27cc2ed521599a548318a7cb31f5d1db887f4a6cb3175d05ce8262274b3179d0bae4a9662fe208e504a98399412ca345984c487f4c17f62859865d82a5a60b30a3b058b4816614421f809fccc330c17a52f9993cc823926f332219067849e663f0e0847051d824ec15f60b1705638988447d12599865987f4a7333080b07354a666100223710fc04866618760d3b051d82cec3f4e08971a604aa661cb632998ff988a663f9608589e4cc2fcc11b52c9985058356a69331fff0fdf823343e7d289992b48356a61330d4d0fa18fc6614ea2f1992548318a6e330d4d053a8e2043ed6331985f982faa46330e5305118ed8462120bd2928cc27cc6431391984f98316a52330bf1072982b14138a0b38970cc20043e820b4106788aea43f21321985e587e624433084b0405820ac10b13419859d8269a483309f305e54e06613e60b8a940cc7ef410b130198400824841e420d3897f4c3884167137e984c487e544f920afa95f4c5e24151133e98f9882a2247d32e010fca4f7a615d60a0b0615821624bd309f307794e7a675d208f094f4c7e042e620a8890f4c27cc19b53ee984f982caa5dd30e2307268218a4dd30b59062c4eba617e20929051482a2245d30c3305e94f3a63fe60d9a9674c23742efa33689274c5cfc3efe0b370bff834bc11be0bff050783afc7cd2176e95b4cdea41cb53369847e832ca46d309f3077987e025ad30de904f483a924ad30a0b05454e5a6100217f30fe5885a665c2)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x94d19644bd0e1c6a0e9c9ba1c5d7456e20afa9da1c7ee417312b4384a982c5c172e26829ea1cc4f4173a21989aa1c27cc17e6364307558209411a20ef89f21c327419652e43859d8910a6c870bf10625826ac513a0a889921c239412a60ec7044b8ea0c3f2924438bc38251c1af209849821c7f4c2eca1f949fc1c9ca4198d2f83876482ecc6cf9278387598218a77070bf1072982c2c18d60c5b0bc887e44122a0863076482ecc78912183872982cac19b635fc9b41cbff419b52683873987f4a75070ca50fe94aa0e1aca0a911d6c48a0e112e3c839e6c8cf22590717f10472830ec1a760a3b059d8331c67922f038fa487e526e070cc70763828ec16760c3b0fbd8a40a7a0717f104728254c3e920aa51fda4a40e180209f106f885f4440052e0386008254c3eda313d052085f441be2393d05bd8eb04193a0a3b06ce8ebe260070bb105204800e2f620a409ffec2fcc1d552ffd84f982aaa6ffb0db104c449ff61ca60a4b06a582fcc14160f2b06ed8d7f617a625fd85118ff4273fb1f4d0bae4a7f614160ddb1fcc487f619860c629f7ec394c49b20911069c82cac1e5609f305f982c2c18b60adb05c88318c5b020b6105a182f4c2fb20ac3042749df63f9217f104728254c1792176504f882dec3ef60a3b059d82c5c18ce3e7d8fe98347416b9367d85f88394c15860bd3066d8376c13e60a0b04958352c15120ce105128336240fb08eb053a4fef610020c5b072d8356c13e61ff3050583bcc189608eb05458c6f24b7b0d7d075e4e6f61c42179094dec93642f2131bd8fc0893647d7b0c75049085e426d7b22b1135ec304c5b913abd8bf88239456520b3b0fbd827c42f920bc90bae87e54617b0a67065d8271a7e7b0db104f84bcf62fe20c3b069d828ec16760b7b0fd3827ec1be2332d0fae494f63efa09c29c9ec37c45b5233c8989ec5fc412a60d3b10cc82cec1b3a09fb044b8cf2479b209889e1eced8417452c3d84008315414aa21ad056f4a0f66c5a0d04981ec9ab41801203d877083b0c67ba0b6915d6821641c2a3f2899eec200442ba1f91070a8318c18b6365d072d4a77616f61f7b067d828ec16760cbb073382c5c18ce0d171ba648b761002098315d6885743f22179106708d57413e60bcb0fcc838643f02231d06f987cc4174a0bf306d583c126abb080105f883bcc1896315d9b8687e0242bb080105858222c6cbb09f30ff983bcc3f9639cc992ec20041de60e9b0fc0891341422396919d485e4260bb0ee1076183b627f3b0b0b044582a2c13e61ff3050583a6c19b61fcb06ad8aae44b3b244d042c8a83410c6219d8fcc85ef45d3b17fd059e4da76178e17c70fe3828ec16761f3b073382c5c18ce09171ba64e27660921f90944ec7cc4174a0d04904ec260c10e93f1d86258392c13e61ff305e58366c489a0858918ec20043f023cd1146683bca4a3b251907794e4763f860b3c948ec25041ae1311d840082fc457820b890fc0822c41ae13a1d8fc8833846d19321d876d8aae2443b0b0b0645827cc10160cdb07358aae41229301d8bfe8218a403b0ef30bf98302c13e61ff3050582f2c18b60edb05cd82164557225ed859e85ef418c529ed840083a6c173609f3050582c2c18161f91047087e0265db0ef30bf98302c13e61ff305058316c1db60b9b155c8c2a27edb08e50fd783cbc15be0c790fca8331c1d8e09c7051d82cec19760e67058b8385c14ce374c9f36c2c2c541a09f30fa18b9a274db08010729828f414860e430bd18316c1cb60d5b04f987fcc14160ef30fe582a2c4f5b2e210fc04eeb61c8617a295d6c2da43ec237b5042c4f6b611ba08bb1196832ec17060d8318d6c5d9c1d7921ad84c185d34545208749b56c3acc1e0926ad87768a2b41482354d1de68c732795b3e2d07298258c16c60b049c56c2fa43ff128ad8bf8830ec1a760a3b059d82dec13f633c906f88ccb61a9209889196c30ec1a762199051d82cec182e089715ec8cf22425b098306bb4f8b64a3209aa9716c260c197d362d84d5836ac13e60bf305e58266c489a1f989616c3bcc2fe609f30ff982e2c1c9639e89016c26241b3a3cd897e6c25c41e0937cd9ca6820024f9b3ee905e54ef362fe2095305bd8eb0414760afb058b8eae4131139cd8fc08a7361c321f9898e6c5fc467921f5d059d87e9c10ce1787051d824ec16f20afb0bfd8e7641312093104644a33613e60ce11c0a4833667521fca9fa6c3c843f012f4d965c820aa6e9b08dd067687d742eba2bd911a6c360c17060ebc96a6c7f8c1d79354d8776830c41be1394d8779883643f01314d86258392c13e61ff305e585fcc749b1f991526c2004143232e1059e8d5643f01344d854983af2489b0c8319224e13616d21f809426c394c14860e430fd14fe3617163fa911464de361b7a0c6293c6c218c17fa26d095c6c23ac1ab6238d853a831d410c6358d85de8963617fa0b3c9cc6cd5c446e217a3144c8b5827d1b26691d7a88a326d1b17910fc889f0414221f611e6848a3615060883059e4b23610020ba90fd48213c1d860ee10fc882b64582a0f0a9b86c30441511270d877082ca43f212b0d84008260c2f460c5b072d827cc3fe60e9b0fe5823ac10b21f99063a836a414aa0c03059e4a83616160a8b04f98282c19b60d5b10c249036554a0c4d0fdc8300411ba3ed5042a82d542eaa0cd7073b87d3c153e17df071f82cfc18821f3d055e8aed4151e28f5140a822ba6deb09f3062549bd61a2217909d7ac3a6c1b360b9b04f987fcc14160b0b07258302c5ac128f584728254c1146267504498c5d43f2a0cc70763828ec16760b1706738385c3fa60be31d9a8294a62eb08e5063c821bc6cd23675846683b7a4ceb3475052e881d418a60c17051d82a9c17593475983a8385c1676287586338da9260eb0c53103ac3c0c77693fb58fe98367416b937b58fe58cea43f213bb584668f712576b08e504a98228c3fa20df105bd85dec3ef608fb067d828ec12760b3b0f9d832ec162e0b97043d85fec108e09e704cb83b1c15ce0d170fca8b4d4566a) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x369b059d87dec754609f105e487e54158e09c7049d832ec174e0a67054e82d726d3708e504a983b1c112e3042994dc5fc44e163a6b059d837c41a923d6a9c4dc30042fe20db10bd88262415f609fb051d82cec16f60d3b1aa6829027a3717f104f882dec14760afb059382a9c13120ecd05ce87eb26c37091d1ed14986e180217f1066382b1c1d8e0a3b049d82cec18760afb0bf387dec1c2e0df104f88214c6cd60a410758826243fa23deb84188304a5bd72e011af5c2c5c112e0a97051d82cec19760b7b069d82fec735526eb860b8345c14760cbb061d82bec19f639aa9a75c3494100924eb877e89c2a71d70c9d04668cf2261d72b710bae483ae10021f99062287e442f32179106a08d57419c20ae89eb5c239412a60ec706338225c3f2a342905ae485ae10020a750460821626cd70a3106188304a74d708dd05bd833ec14760cbb07338345c6615246b846e830ec11760a3b065d8305c2ece330a9bd5c394c167a0e9b04cd827cc17e60c5b046d8218c1d660d129cd5c37c47d5609f098d5c330c69b20e9a9f55c30042fe217b1189549aae19f62cab065d8360c1a2e0c529e55c22cc15392cab846e82dec19f60a3b065d8399c1a2e0ebd05c18314a6e5708dd061d822ec14760cbb060b85d9c469a0c529a95c384c5c55252b870b89c2c1b060c529895c29041b6217d104c44b8ae6f960e529b15c2cf412263c9904cd4a8ae785617f09915c3844142209229e15c30ec1a760a3b059d82dec13f60df104f8820c46ff92fcb8470828326f970b3d074d8266c13e60bf3062d8236c10c60eb304894972e10020bf1047287ffc18a20a510728825441a120f09065b833dc13ee0bf704078220414123cf306bb82db47916178513a58dd2e3e8a0a0e93a5c23942e6e3c4b1d25837f410060863062d8396c13e61ff304d587e2c62a60d0505db82d14141d3a4b859e83a6c13e60b8b0fb84f12e11ca0a0f05a285d14176e0db711c582cf41d36099b04f982fcc17160dab18a983c1247170e53048c8221413560dab04f982fcc17160aab062d82b6c78460c63043182f942f8622e906fc4f22e11ca248b1a45c2bcc141d248b93058218c1cb61ff30fc58bc2a7e170b291e114bc2e65e623f30b9b49c2e11ba0d67070b8cc2e1d7a0c53073e8214a5a1708dd0b9a826741aea17750bae825f43f4e2e0b875e828ec1ccd260b85e18cbcc441617369905c22d41481220b84668efcc167a0efd04ce85cd46be6175d0fd3828ec104e0e27067a82e3277e70e9b04f982e2c47e70b2907228f08a5be70b2905c84d7ce11ba099d0b9a85d743f4e0c67051d82cec1cce17c7075e82f541ae932f3846688bce133a25d29e79c23941ca60a0f057989ccc167a0e9b04cd8366c13e60bf30ff982c2c17160aab0bb58306c18b60d0b06d582a6c11b6083b076d8318c10c620b30bb68b2cc5f660a1307598344c17a60e3306198d2cc2eee223306db87e141bf12fb387298a6cc3fca0ae511d98fe626767088d059a48ece5b020c23078889b443f6a1ff514614a6ce11ca0e53066183b0c17a62319075b82acc176609b707828964c176d2cb3945985cda69670e530519830cc3f9928b3872287dc261670c231fcc482ce11ca17850fa287dc42e6d273384728a4cc2f0a33338fa282d142e6e0bb7048c87e645e9a1f709499ccb4c18c60c5b04f9826ac74660bfd10ac4e8ce6da60eed1419885624467081307188214c1be20d17065d833ea50670a35060187ff4133a2bd305db89f4e150a0ae504424af4e1d261fb111e9c31b413e20aa7051d82dea4ba737430bf88267461b217b106d88b80c131136d38b9b8391456193ad3859482dc255a73bc905ae4cb4e1ca60cc310c98904c10c60c5b072d827cc3fe60a2b05958326c19b61fdb0fc582f4c1566176d1f298c54c72a61ffd063a4e54e2f663693063a4c54e15ca0ee51e114f94e3ffe225305db85e941c2617b3058683a7244a70ec3075b8316457260c75051a8da4c2f66099d074987ec4134a0c6d1a0c8c90a572708e507298200c13660b3904db8964e3f620a6504f88b6a464852193872985f0c66260bd29b49c7ffc5e85269386338225c6fc61fd29949c3b6c17a522938bd18316c1cb60d5b04f987fcc14160c4b047582a2c10020a75126c8fef416821f909989c336c1db609f30ff985dac18b60d9b11c64a44e1de617f304f987fcc18b6321d06314984e3eaa0a749d09c3bcc442617f29909c7d543f69221384f987fcc18b60edb17f14904e2ed608eb04f987fcc19b60e5b17f1caae410c537e3868e8da924fc70b3d1fd485daa57c71fc306118d38a47c70c010472823741be20b7b0bbd87dec1476093b059d830ec1cce0abb05a383b1c14820ebd0fca8b5a4104134e3943182f4a49c70a751ac6831d251c70801053a8dd8c16822415074d4dd8e10020a75063a8ea0416820b3d0fc882ff415162c9904314e58e1616176b0fc88858e3fea0a749f31c27cc3fe60e9b066d8396c4b4608629931c300415f609fb051d82cec16f60d3b1f404a18e19b60edb04f987fcc18b60d9b185449e8e180209f1041482dec11223ce09ed1c7e7416b92da3859e85f0c10c525a387298308c3f860bd311c082cf27d470919059e4ba8e2fe20c171a5189ca275470c01069d87dec13e20df1075889a02694717f1070b8345c16760cbb0633833ec2eba17c904f849c8e10a60c53073e8304a664721fd05e948c8e51020df09e91c33d42f192d2386da82c8c3f1925238bb5831d272472069062d4a48e79d20b3c9891c23741a060a989f11c304c10a52e2384f987fcc1d360e5b1511c318c10c61f431c8e4f08e5d8617369611c2394154a3e429211c23a410b138238fb487e0250470e5305958336c17a60a23043285ce24f871f5d0bae83474765133c3840082fc418a20e5106fc4d70e1cce0a3b04734e70e17e20e530762839e243870df504fa85f325d87080105f88314414a217709561c5d743eba22c385ce880b27987080105f8831441ca20ef89c61c2a34124528c38fff82e441546) (ReplayFast.packedGroup 6 0xd1504a482294154a0b49155d837c416f6177b0fbd823ec19f60a3b049d82cec3e760cbb061d8381c1d0e0e67058b82aec18ce1fc7068b87f4c709e3e4f04668976a7c9f0c01046e8ebdc4d560b13075e82e0c14a608fd067e82dd41042320a9c27c7ffc7a060cff057f87f5c13ee17cf042f820fc3f7e0eaf045f85ee41a9a1fff062e899a41cde0f2315a183ae41972099306c98324415312a8f84be8294a651f2723046e48a3e56ee08e50fff8d7ac6c1e17b11b8187e541dfe370f13874bc3e2e6a0bac9b87c23345c05270f84728f43c16ca176f05dc893a27a1f09530fff87f4c5bee17d106f887dec16760c671f6383bfa6c1f08e504a9827c416f61f7b051d82cec164e0aa707638319c3f2a3af711fb8c69c12a617d305398f5ac3f5a0b1d076648fde12a6087318d34b7de12a63cf704f882dec3ef60a3b059d82c5c18ce1fd31f638ebde3ffe0efe957bc299416f132f78fe1838d419193cf7860085fc43ffe17b10520830ec14760b7b0fd3837c41a9236a5077f4edde5b8e0b1e95bbc300411ca08dd04a987ffc76ce0cff057f87f5c13ee17cf042f820fc3f7e1fb9134b8e35c6b0e3c0714db85f4c1e260c530429839f41d7a261b048187e5414e633b7052085ec447a533b7871d85cec5456093b0f9d83a9c114e2ea494dbc2374400e3cd706298214c1cfa0ebd0bf88237412a61fff10e38314c684e0b3305f18340c12060a0304f7831147c6e0a3b05bd8301c110e0df104f8888dc2fd20e490fd88f7ec1072367b068f4f8de18020c3b059382a9c14820ecd0bd8821b2446f0c010bf8823941be209f1072485ec43f620a41061d838ec1a76173b051d824ec16761f3b06038221c198e0987046383a9c160e08a70bf487e541d9a08390fb282eb414b2098d055c4f35e11ba0c93075e8278c590d38d7860085fc411ca0d490ba4837c416f6177b0fbd833ec1476093b059d832ec18760b87059382a9c1cce0b1706438211c1d8e0d17052087e54184208dd04a987ffc2f6239970fe985ccc3e6637871bdd8294c1d7a09ef133d835f4188a08bf041c835341d5e0ec31cf34e65e11ba09530439829cc74d60c530481831b24d2f08e5046e8254c1c8217d106f882dec2ef61f7b067d828ec12760b3b065d82c9c154e0e67058b82aec2ff60ec7068b87e54682e08c9190b85ccc3fa6087305398e9ac18a6090305d6838b41d993217846e8294c438e2be7075e4d05e3ffe0b6106f083abc169a0ec306318a83418b609f31aae8364257cf0d7d123c4cf9e11ba09f11aa38b79e5c160b7a9af3c2a244bcf0ba507824e79e10020c6314898396c3f021ff305b488a624dcf08010fc08b39c6ab20bef06f782cf259cf08010fc087da410b138e785f88394c15120ec5064f8317c11de2347077c4ed9e180208e51953821042fa20df105bd87dec19f60a3b059d832ec14f60827071382c5c1d8e0c67068b87e5460ce29a69633c2fc41ca60ded0bf68eeec155d306784728237412a617d3138382c4c14e60c7305b28f5ac18a6089d0481833d4734f0e9104264a69e12a631a79f6387f4a434f09e31158832ca5d4f08dd05498314c1a060d849553c2f8c140932a78bf88239412a6260713438f09c2fa6270705898986c41b61f950fe88259416ca0df105bd85dec3ef60a3b049d82cec1a0e0b8705038321c108e09e71eb58396416f21749044e88eec71593c279ec38bf1c6a8d342786f18801a484f0b0b05e5821643ed23cd1071489bd25f8f09531ee38fc04167608970fe98327450e93dc79a638bb1a5b8f24d910758386474d939c78466835da538f0bf3050d820b2438f29c9046e4fb1e193a36a49763c3004192617b1106d82904193a25e5061d4f31e108a0c450fb74d31e12a61fd106f882dec2ef60a3b049d82e1c162e084705bc87f4c17c60c0491a3c200411d21f6911404d51e180208e504a9827c416f61f7b051d82cec187609bb0fa382c5c1d8e0c67052087f4c3f2a0c9d05ae836d4131a09a11b6c822643ec9378786498ce1c10a60de307664ce1e19260bb504364f61e11ba0ebd1ac3c399c1ace1767051d82cec19760b7b04fd822ec73552687846e85cf44e0e200704f183274590f3c071158832cc64ca0e9704cb828ec12760afb0bbd8e6aa4e0f17f104728254c2fa6329b043987ecc3f2a0ec704e382cec19761f7b0533837c41a920b5c9303c239477b62f3d0fca8a8ec50753c0786008305c1a2e0a3b065d830ec19f630809003c300412a61fd3058b8225c14760b3b05bd834ec61013dfb8600823743ffe0d4d045f88bec1d2e0997051d824ec18760a170520899ec5af60ebc917dc300411ba277b075e8360c5af60a41061d8dcac14760b0305e385dd24ef70b83133d8b3a4122e1f750f9d87f1a5af70eb506c185dd43f8e1f3b047d8820242f708dd1355899ec6899367b901e83aba4cf709e305c18294a54f708dd04a98deec17c61fe3040987f4c1d7a0ecd0539821cc18a62fbb848182eb26f770c05115c82de277770ec306318baec121923bb846e8254c114617d905ec87ccc4a7929bb8f9c839626377238d0631486ee18c60e0d175dccc6414b536bb8466832fa4d770bf506314eaee57c60e52955dc5fc411ca09490452837c414b20b7b051d8341a51773abd18ed4c2ee12a60afb05fd828ec19761fa7054b85d743eba179d1b144f4ee12a60b7b06d387e9c182e0df105ae8a36c10a53e3b8bc18314a5c770c01143a82cec1a762002951dc254c16f61f7b1d60828ec16760a73058b8f20a507717f106f8835243eba1fa7051d82bec73553bdb8bf883b1c138e0b3b065d87dec14ce232292edc5fc412921f491c9e4c76e2fe2095304c48aca45d460afb14d482cec10a60a3b0fbd8369c3f4e0df10fae8a36e2e660b2d054e4836e2fe2395b059d8f5ac1a920b1d06f885dec19f6093b065d85f9c1a2e3e229cadc7dec3fce0e1706f88f7ac10a52e5b8bf88239448b60b3b0fbd827c4179217c90fca8c2f416b9245b8bf8823941d8e0c670fca87f2416b92f9b8bf8823944852)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x466133308273419c624af2f20888caccc352610bbb519863f320c03063a835dcd2025e411b9554986738e626194198c84a84c309bd2a3085ddcd8c308cd06bb82b5414e95461b6d091e841df20db70718888cc1be20a1305bd833ec1e0a0a3b065d82edc1cce0d1714f2885ec6a2947a18472825a411d2176906db83adc1c6208130692837c455f20a04b6d0c239410b20969043e823a42ed20a7506db83adc1aee0e31040983494d20235d9050257a8611ca60c10bbb91f04e84272c1059d834ecd9422ab935c08283c1db61f450ff98366c82420b3cb650c23949e4248a1059e83a6c13e60b8b1ba58fc2c2e6d48a184728283c2e8a1f4506db85cdc11d222190fb853c86141e0e532310953041aee0d4d209082cf41d36099b06cd827cc17e61ff305e58316c13960dab076d87e6418c60863066189e0446320eb305d983c141631412184de8b7242ec6081306db823a417f2371f042c518862e6e1f7105c58212c13e6080b074d820ac167a085904de823a466e22dc8ba10c239418520ea9074a898842e6e3c2304fd82e2c167609f31bcc83a6c167a09bd0474836dc141e081316e451f0611ca0efd32e0830a41d520e9513108f08c13f60b8b059d827cc141e270b04d597902cb8364c1396082cec1a7651c105078cccc11c951c1b3608283ca9820d7738a0827cc17960c5b06a692502cd8317370fb882e2c13e67141050752b0651fe0a52b960c5fc412a609fb06338225c6792175d068e82c74800154c1b48094902c98308e5155c9ae04141e0adb0fa282fcc1b566340b060c2394b1025e8124209f50455720a0f056d83b6c3e8a0bf30ff9836ac1b360b3d077e98d062fe2414104a95f506e48268413b2083bf4b4820d4d05079c504f28309f305e58316c9283301d0fcc5c5062fe2095304d590506bc82778113855790614260e93138f82edaec830b3d074d827cc2ed64a412d20c35dc7a866900a520c35344c257241b42088bcaa48317f114ee8da74f8020df104f882cec13f60c6719e485d741a9258418be482622d083374b047252106a7021736b820c7dd42eea0cb5055a9fe061d7a083505205be0612a67c013bc0c2cec13f60c67044b8cf244586175cb5c0c3854be022ab8b9c0ce06419b553818fb882e2c2f161f8b0425827cc17e61ff3040583a6c19b60a1b072d820ac167a2ab90fcc85ff4174621c3043157a0611ca0c29075483a544c4217371e11827ec1716178b042582cec13e60bf3040583a6c1436082b059e8c3fc1dfa0bb705079e2061d26270aac40c26f4ec023d4304ea93c041c2a2ab91fff97c0619b638191e1153c06141e08e5288087dc42e6e1f4511ff8286c17e617cb052d8216411d217bd06db8318c1a9a0d7714ee9a4041be209f10fe88e26ad2030c0106d082e84148151018bc58212c17e6080b050d820ac5032082cbb00c239418520ea90b9b8f08c6f32178b043e87ef4538d520184728283c168a23febe00c359c1c2e2afeb600c5fc412a60e6706b3828ec16761fa704fd8225c6792175d2800c22741e3a400195e4826227fff08e5155c8283c19b61f4504f98306c47ff17cd0416830742ec63c2892ffca3fc2ee939ff875e820d4641531ff870c87e0243ff080104e8833c46f320b8b0fb488da255ff08dd147f894ac14a617750fba82c0c11fa0ebc947fc8d3411b930ff9bcc87e6412320b3d0fde821f410593b7f875e8278c3fa5337f85f88367c1aee1f3f076b82a224aff0b2904784e5fe2fe208e5159482cec3ef609f1163f836c42fe230bb04c44c9fe65e6247f062688bca58ff1f951d5e8fe0a48ff0c010bf882394141e0d2f059b85cfc6bd6243f1d1f8262415f609fb051d82cec16f6088706a38331c1b4e1fa7069d837c413e21fb10bd88227c14820c3105e087f042fde1f851e9f834543f7208e504a9893a416ca1fd3101e82ebc10721f331b524f4fe11ca1f95189f8254c1d4a08b31b524c4fe11ca095306528aa7c3fa60d9d1cfe4e8fe1b620b9d04f88c36416f60a3b142f4d0fe4efa17f0921fc5fc4607e326304c44c0fe11ca09531d5182cec18f608070ba38319c112e1f9715948d86c4a3e0d151ac38a8ac1b620b9d16af820a416ba0b7b0bbd823ec1a3a0a3b049d87cec3fa60aa70fb382b9c6abe0ea507188363411220e8d0ff0839cc2f5a0993051688f8a5abf3e8106004d57e11ba08a313d18363411220e8d05188ad0c2f5a09930716828b41d7a23e316b4837643f060afc922fc39cc1b1a39f0942fc5fc415f61ffb04c4823741b620b9d04f88f46c16f60a3b059382a9c102e0ecd0bd682c0c1d1a08e504148e7c4663d369f840087e641c3227ac954fc254c153a3fb4914fc5fc411ca09b105328dfa2493f080105d485ea410d20a4f1da183be46e3f3ffd0be549c7e123227d29d8fc394c13a63b76998fc39941725231f86b287e743f2a291f05ae4947e5f360d1d172d4a47e79560952988fc5fc41ca60e8906c48c73c1ae60b73040a82854415e376f05078237c2ffe0bff069782cdc2e7e1f7f05e98336c1db609f30ff982f2c2fe60d9b04728d7ac6e0630ef0fca8f73c2fde1fd106f882dec2ef60a3b049d82e1c108e08590fcc825a4549a1ff9157b85dba61df17f104a487d24169226ae9bb7ca73c6b0e396e9db7c37e415560eab04f982fcc1de60e9b0be58f73a72df17f1046e8254c6bd637031c3785f443fa20d4904a489a1c1d7a0c93106d85f4c5c7633e69c37c239412a60df105bd87dec19f60a3b059d832ec14f60827071382a9c18ce0d171e8187e546d5e0c9d0fe98e65c2f6230669b57cfb1c7ad526af86f885dec3ef6093b059d85fec18ce3d030464492be1bee0db719e18da0c4f0120af8fff833fc15fe1fd704fb85f3c10be083f0fdf83bfc55720cdb076d827cc3fe60bcb0bf98366c4c5e3dcf04f7498be11ca1fd10592837c416f6177b0fbd833ec1476093b059d832ec170e0b2705538399c162e084707638345c54f61f949ee7cb39c3f320d19042c823a4167929cf92ed8981a639f17f104728254c451e) (ReplayFast.packedGroup 6 0xa0b05e5837ac18b61feb042d8302c3f320859043185ff4a4927249ae2487e02a4930801071083c84183238c2ae24c200411820d4105065d126118617691054591261c6a32f7063a8c5642fd56849840083a6c173609f3050582f2c2ed60c0b0fcc93e2618ea216b1fa655e263e9a6c0125c451e262eba179d2dc4c7e74d713600904c452e26133a175d0fd38319c14760b3b058b8385c9b130c533ac4d162414a55589876183b8412194589846e8254c1e260c931dbf5262613c60ebcb8c4c237412a617e306f19fa261d7a0b130fe95ba2611ba0d67070b8314c14a60c9312605ea263eaa0c0cad44c316c1cb609f30ff983a6c3f963dcea144c318c10c60cc31d5d5b22617e20c4b0ba582a243e6209c8a244c5fc411ca0953055287d247cb1708984729bc243f720e4f2d7882994189d6f09840082ea42f5208690fdc91bc28e131fb904318e84ce4116b09860a8eba4602a0862a984c293c159e09d105fc5f42615a21f80ae84c2fc41ca608750bb587dac11d60aeb1209827cc17e61ff3050583acc189609ab0fd58222c14d60c2b0544893642f220915042c82b24124a1f7923585c8261cb6400933b85882611ca0953058e87d743f4e0867051d824ec162e09970fe982a941bc6480990d38b722e013099d04da82eb2c013228304a9500264ab243f0bff8c27cc3fe60bcb0bf98366ce7e157f1a3f882392cfe3389b1e8d51fc6be620d65192156fc62f0e0c4705bc82012e7e31f9929f8d0fc47d4563f1864983af287e308010fcc8d56463fd6df1846e8254c6b0e35eb1c4d87f4c13e20be305bd85dec19f60a3b049d832ec170e0847068b82de414a621c712de820128de3084525788ed0ab5e32d811c8c939c295e30e5305e587f2c13e61ff304d58396c4f060b04a678c3b841d8621baaa78c2fc4122a0c6b0735827cc10160c4b06458e272a1e309f30bb5821d281e30c4b3538827cc18b63180a7b8c2fc415921790abb8d8dc43fa56771862d8396c13e61ff3074d87f2c167a09190fcc58dc612a617331b525f5c62fe23aa30418826229ae30a8b1f368282c2f860d5b04315e5c610021f991cde82c6292e308e5053288a7c3f2a09f116d483b1abce30ba90bd482e629ce308010bd487ea4430566718fff821d418ea1f5506b65a9c618960e4b04f987fcc18b60d9b16d15f1c610020bf107298360417020c51052883944196e0e7704409dec41d660863072d8d4ac3fe637ab0fe58200c3f3177b1acd88218c5b0217c3059e83a6c133609f305f982f2c13960dab235882c643f316db184a98d7ac54562d5f0fe987dec1a3a2ad2acd8c316c1cb609f30ff9826ac1d361f8b0fe582cf41dfa46b13d5885cdccd630b2906b851ac62f4a0f04bd58c2edcb1620db729588283ae563269304a954ac611ca0e93138582cec10b21f99050c835a4136e0eb70532831e4648558b1850790cc45a020b3b04fd9094413e20e931d3557cc62fe2095304fd8319c112e09891e6c82d72f6634411348087f8c17060c3b0529828ec182d4331860085fc411ca1fb107498e9ac48d6270b077882cec3fa20c3104fd8201c13120a41073282e74bc6308a104145b8c63fb20839063c83962ac6317f1186c8cf24173a0c9d04c45a8c619ba09bd0fdc920c4141d623184728348c16ca2b430739828ec2f2e0b7b049d837c413e20e3b077d8faaa90630e532ba8967441b6e08e92af0827cc1d9609ab066d9d7444f0243d105fc83aac17e60a5b3ee88218cf3a236aca1e8c36f441517dd18be58296c76862d81058c5d74647020c25052d8fff488a179d1bc288394ab3a34f5121688239411ba35eb1ac38e26c61de0ebd188f87f44698e0993058a837c41b3a0b7b067d828ec19760b97068b8e55285a308dd04a9827c416f60cfb051d832ec164e0aa7073382c5c1a2e0ebd10e382f8c10261fd3076682c4ca4a20c52a7a8c23748aa20952aba8c237412a60d7304f285f9455720cdb056d827cc17e60aab06d58236c88a20db7048983c14176e4551968099844167609fb044b9094413e20b7b067d828ec19760b2705538399c1a2e0ecd075e8871c15260be3062987f4ca4a3090306ce85eb284a317f10472826c417620989188f82c94162a240ca228dfe441df17851867285e9417a623810fb18296c7ffa0df8a028c7ee4bf217f918fde837e2bf2308e539c885cdce9227b9105ca978444b957b91872297a84d72308cd2e48835dae7232deb3e48928444b966291062282114141e0db705db9da44f3214591846694902f3230b3d074d827cc18b6086306318239419860ec3118c83adc18f209b6bb48c30041dfa58e104f9826acbc823a6b1235827c46a9a3002b148d7a8497c20a0ebe48c26f4de215c918b9b9524489227491840a9ae02a9230b710ff287dc289230b8b0fc58212c13e61ff3040583a6c1cb60ceb18dd5fc462fe2500104a95bc46a6220c4d2f5083914108a173705db8283c1a9a0d77220894902a6234a112b0897a841c8a0c45042285cdc1b6e0bb7050794844cc2252410bbb835dc15aa5201050d82fcc14b63180af08c5cdc1c8a1f7115b48c602ac234c111ce35984611ba0e311119837c415262de6a508c205496c25ea0a908d8044108a0bb72208835dcd82308d5184c5304663020e5b0ff9823aca0214411846e9a4041176372b065d82a4c63595011846a829d2c0233181052d8396c17e61ff3050d87f2c11d6085936d0821f43f7a082d0bbb52f8695c279e126f085ddc63020e5b0ff9823acd8c14de1a3d08aa64630155e185558316c6f1a0bf8bcf0c2cf41d36099b04f982fcc1616176b062d8342c10c60c631979835dc14ea1ff506618364475762319078852b861dfa58e104f9826acf1c217771ce39898415d62413050585ff418561f98bc70d7904c1c158e1862d8218c65e60bfd1291835dac1c3246b060085fc44e163a6b059d827c41be209fb0418828c413120eb1052052d861ae60b7304f285f9455726b8105078336c15b60edb04f982fcc3fe60bcb055585dac16b60dab06cd90984167a)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x39bd0fc0593e6bfd20800a27cc3b0c2ed22e9d0bd15a3e6bce20800a47cc7ffc129e0c9f271c8217a81f30801313c8315414aa0d3d053b8327c1bbe0b010540827743fba0a750bb587dac11d60aeb04f982fcc3fe60a0b062583b2c19b60ccb04458396c18562ab90fdc8394c42b2241307618330c17a60bb316c0893643f220ae13d3cd29e43f325d09058c529e6108a0c45058c94762c4f30801355c82ea42f5208b704a783b3c107a087933dc85e64b0f30bcb0fe5830ac13e61ff305058312c11160e5b0575893643f222163063159ee617e20d73070a8aae419b60adb06ed827cc17e60a0b058585dac18b6085b06a587e442f220a75057087fd4151217a3068889f04124561b991d482e2a837308e50fa285d14168a0e0f05278393c3f7217993d5cc2f2c6a8617cab55cc7ffc9c7209f7042f87efc897208d5053a85dac13e60cdb155c87ee4d82144b9bf9c87ee486724ba904f9829d49e720c5b135d954e2fe730d7305b982854b7d14f39853a831d4e0d26d39077a823d413e609eb062d87fcc1b460d9b12c650ce619b62ab925d49b4e614ea0c75066a91c62aa7308010fdc9f0e4bf520815062292ea414ea0c75066a91c643f0209f307909d5a29c730bf107299dd641bda0bed0bf6823dc181209093fec82054142a6fd93e1cc2004d0920b3d37f485dac3ed60aeb04f982fcc14160ef305f5830ac3f320859068c9c922ffb31fb927ec9bf6611aa3718a7ecd2364b9b21fe5062296b6412b2080130ec85dac3ed608eb05759076413e60bf30ff98282c12160ccb0445830ac3f221791047083c441c4251d9857485e62c3b328e3286c507662ed608eb04f987fcc1de60c4b074d8222c1cb622211c6056b66155e2c6707618278418c62159062d827cc8e315cd98fdc9a124167a6fe9047582bac3fe60a0b072d830ac928148d9b22489f8ce0d150d9863a91c6413e60c5b1cb18318adeb30b7b05fd973a2eeb31fb9040082fc411ca605904288314414a20e5104a882c2418ae0cb70fdb839dc19ee0bf704078220414125c91073883aa4e0b25e5904b982054141e1f4534b45796611ca6c1125d4829d418ea1f550bbb823b4d0b2278d062d827cc4da209ab077e8300c3ffa5bc913e985e14188a0bb706db8283c15e64330b42cc38d472464288b82cc23946e9642e8b02cc20041ca67219360892ba495325fa925d4829d418ea1f55066a91c643f0209f3069a82c8412420e8b05a58316c167a0c6304318266c1b360cc30ffa82fd417e61ff32df487d2c1c960db305d9961a417e21fe506f28272415120a4907228311417a14a99840082fc41ca60ac504e28202416a608d3358c829d418ea0cd5238c827cc18b60c6304318938c17fa099b05cd82fcc14160f2b042d8302c124630190fc051c6610020ef3074d923a2d63308010fff85dac3ed608eb0575827cc17e61ff3050583bac10360e9b066582fac1436089b0bad8396c185608f5059e8318c10c60ec30bfe87e642f320c45057182ba419aa17413cf497122e433080106b9820541c2a55e9342482cf4dfd2176b047582bac13e61ff3050583bcc11160c2b0fcc821641a321f812ff4c35043f216fe98400829d418ea0cd5069a8300c4a3a1f80adf4c20041ca60bd32fd48336c1db609f30ff985dac1b360a753474831d2abd30cdd0fa182354d3d179e98566820b41c3969e984009b04414ea0e150bb5823ac13e61ff3077987e6c11160e5b0fc885e442f4608e1191587e0295d370690bb58b88c11d562e9843c9724285d31f6d20285f3a673860ef8ae74c23b48e516ce984ce85eb299d317f104728254c1b8a0bc50fca5e3a61a3a0de306565a3a619aa48e9859e834d43f0150e98400821e4bf52476925d4939a414ea0c75066a99da612421f80a3b4c385455720cdb06ed827cc14160b0b0bb58352c3f220c7505708238443917569846582f2c18b61799063183b0c15d16969840082fc418a20a5107288254411025c690b9b5b9a63e860c7ca734de1a449b20c4b0725827cc3fe6176b062d8366c63757269870a8aae419b609f3058585e42b8d30a0f07769f24494226dc919898330cf9917869a85485e42b0d30a75046a93ea290d35fc927d45c1a610020a75063a8235419aa65a8afd4ca44c198657a8a7d4d6f24d0920b3cabd4c394c2fe632ed1d0987fcc2f863292a5d4c394c2ed608eb1209827cc3fe60e9b066d8396ceb530c630fa19a2a2cb5309353cd4516a6623e327ebcd4c38d4450159a9840082fc41d02098104b08358411120e01078087ee4d6514ea984728367416ca0f13073951aa64f520b0b044582a2c541a09f30ff98282c12d60e9b066d823ac1ab6086312d1962a419ba0bbd1a88562a61ca668a9bfe482cf291530cc326b882f4aa1530b0b044582a2c541a09f30ff98282c1d362b8cab94c2394132a2deaa394df5c41be17b2984f98336c55716b29a61482054108a0c4538948337445920b0b04458a83413e61ff30bde85d0c1d961fcb0bcc8a08c16317129872988b2416160f0b044582a2c541a09f305f987fcc14160e9b066d8332c3f960d5b059e8218c2f8617fd05e985e6415860ae8a614d90a4557251c9066d590a64592442985858222c151609f30ff98282c1d361fcb06ad89672ff9317c31fcc57f26cf920c631f8c8396c10fa3298b3e4c2ef42f7a3de9053a56f26e7920bfd0bfe8e8a2e793086312098396c18ea1ff306018f6a2db930c6310ac8316c1cb609f30ff983a6c3f960b3d060187e62e3937f110bae5472613e60b0b1164507261ad21fc5042c8dc7c13f14ec9840087e6410b20e191c2651b2618b67d49103456b2611ca52c9044f825142fdd52c9847282d142e8a1f6ebe64c9e0415667c70b664c23741cda17ff0bdf9e204dd120e9310e38340c9193081312215c326167a7d4906318218c15865f4985f88394c167a17c30bfe87e6417961fcb04f987fcc19b60a6b05e983314158a0914bea4c200418b60e5b04f987fcc1de61fcb0fcc821641a32384cb4a4c20041d36099b05cd827cc17e6) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x244caeeac237412a617e306f18bb92abab17c73e00597562fe2369d37c05e756d1aa0cf0aceac254c14a60c5306f18b762a3ab17f104a983674173a1fd304c48378c584576d5862a829541caa0b01054087f74ea296ad5861d834ec1176246b051d82cec19760c17044b85d9ceb1174d584728254c11e617730fe95e35616760bbb2c8a5a3567ffa178aa46ad3d541d9a50d5846e85cd4133a097505d682f54c7e14f5586ea9dd562e6a0974abaac238c1a660c2d320a85f6ab6ab52150bc282c3411ca7d55064787d142e7d7d5585f8823941ca6173f0ba282d1419de0c1f2bca827cc12160c4b0fcd8336c94aa0bd3382a8256c1ab6080b0505839ac151623010bc898e141d920f10a52ac5e94ddca0bf10fff8222c19161ff3040587e2c1a360e6b282282454104a0a890f989ae941ae17055872982f4c19861fa3049198e141b4a0c8b1ccc88c02af2b0b0b377259e562fe20d3b10cc82cec3f3a09fb3f328e3ac13116395846694c54191e08e50fff82c342e7e174505a2833bc183e649506318218c1986729504f982c2c17160bcb060d8246c77061f91042c82be419f2080d0616825b419e1729585f88394c18964ee506d985e94a5ca6c890ff882094a9e1649585f88316c1cb6095b06ad827cc3fe6080b05058242c18961f8b0fe5839ac151608590bc898e141e220ac90764835c4e62b0cf9048a54c562fe26901069d886641676179d0fce9c692ea2b5215059489364db8a0c8ebc8ac827415bd591586008218410821fa0b88ac2ca4a429511584fd8319c112e71c919e457856162e0a97051d832ec3f4e0bfb1b2c5185613060adebd0ac260c5e32209cb50ac254c18ce08971f3e54856882a5814b10ac218c61660c62be0ac5fc41b120ae104c482834183a3da2b20ac7fcc1c3544158bb685cfaf02b0b3b3f3256056a3ca08150422831141c8a173f060f833bc191e55e5056f8260c413a4cf10bb587dac11d60aeb04f982fcc3fe60a0b062583b2c1996088b061598e1494f155e5bd9891642cbcb0bf1066d8376c13e60a0b05858352cde8951e5aee28323ca9ca0adf22b285cfaddcb52e50bc853b961ca60bd32b528336c15b609f305f98316c10b60923043154b96102262e58b9a826742eba1fa7051d8209c1c4e3d22aa72c2fc41306209d0bb587dac11d60aeb1209827cc17e61ff305058242c18960ecb0fcd8336c19960beb0445829ac1cb60c2b155c85e443f22270d31c282c34b04a0ae107889559612460ec93d3c515962f6a7f25058682334bcca2ab93132820ccc84a7e65997c8254abccb08e5066d827cc1616270d31c283cbc3f5e0c79221282cec18ce3a592fa25899617e20e530fff95a943f5e4ba505e98336c15b609f305f982c2c171617ab06358246c1a1617910fc889c341e220ec9056482b84122a08f106b882494d74b09d104b652e9611ca0ab32ad283c0c51fe4cf106b383cbc16760c792fa25569617e217f128d282a24199243c5059d9c69613f66b88a8d2c2b843f220f0b05f982fac141a0c1d2fe28cf22ad4b0bf1072998e1416160f0b064582a2c13e60bf304058282c14560cdb05f5839ac1ab60bd30511821943f46091513748a08c12220a8905708312414197f258bf8823941ca60c4b05258392c12960d4b04f982fcc3fe6080b050582c2c155617ab0635837ac18b6085b0655838ac1bb617910fc889c3455720811057083164161a08cd2c1282f4c15665425058a822547eda2d8107819f094167609fb0633980242eba58411d6c5f0961ace0e1712958294c2ec66fc4aa12d7d14c84b0b3b2212c359cf04b28ff25c4560961ca60d530661830343f4609330491824e412295fc5859d90f12df8b08dd043289ff41032091504cc8e70c183e092505fc82a4c13a27dc5075e50f161ace4b88bee2c5f8c13bd5dc5aae29b716189609f30bb59a712ab8b0b0d30e28222c3fe608eb34e2c827415be08cd322285cfac38b0bf104728394c2f221f9131c283b8415c21faf079782a2418f20ec9346282b7c587a0983043a85dac482609f3076587e6c19b60b1904918aae41aa65d08b462c233465e66901069d886641676179d2fa2d802456516f458bc887e441a223048aba2de7e4119a54c0a3a2c2fc411ca0973040a828541c2a2ab9066d82b6c1db60ddb04f982fcc3fe60a0b058582e2c11960bcb062d8272c2fe60d9b06a59abe4fb0a0855056b829dc12ee08cf074f82f7c147e0d3f0b9f833b4a08a17910fc882b8415120ac904788323c119a54458754991167b5a54c0a222c7e9c18ce0a3b059d82bec3ef65ce8a822c2fc411ca174505a287d1419de0c1f0647833c411e208d119f45ee1610020bf10bc887e4411c20ae118ae58e1617e227c11c4e5f61611ca4a852d8283654152a79852cc287edcf5097985862b9ea12b30b080105f89ea1410a20c5105288394412a20cb7073b82fdc101e08811e1182bb494217a858fcc8216489f245f8a542c5fc411ca09530ff6820742fae0cf7077b82f3c3fbe0e7f0bbf823fcfc0a0ced06c783aa43e8a0b5d0fd38319c14760b3b061d8399c2f8e0e1734808233455fd7b05b77c82162b60b6305062b87e647a8a45f9042c58c1611ca52050fdb831dc2e9e099f04af87d7c19be0ced046698414a20a0b4539f88207aa20b6e0526745841611ca0ea935025f8163f3262f9042c5b816198e0ec7051d82cec187617c73e009a404d40b1f99042c98be4111d5205847287e6410b244f93bfc9bfe4f00a1f4506a28283ca7e2089ebc02c200411ca7491317c87e3c2e8a0b45068782c3cbff31f6918ff5bfe6cff2085122fc5dfe611ca0ea923fc59fe6f7f247f9ba48917e2f7f30aed39fc94fe417ee45f8b9fcc203c8bf153f9840082fc48bf20c5105288394412a20cb7073b82204942145f995269bbe2f3f30c3b069d822ec14760b3b065d87e9c182e08970bb396be2ddf308010fc88da7c7b9e797106a08337415d15af984668dd32d5f30d77056f9cbe63f324cf9042c58be6100208f10678834842e821f80a67cc2004c9f2) (ReplayFast.packedGroup 6 0x9f305858316cf70a0c6306a5903c453f97d6d86258336cb8996d6db5468dcaa9adb656d04c7823348f99656d8594929b4119a766d2b365a5b660ba0b2ea4b6c396c1ab61ff3050587e2c15166e6caf36d4ed410c56e6d847898ab419e1766da47c8367aacdb744d04f983bcc18960cdb155c9713294db08cd3f565c9b6871a5ead3516823dc2fbe087f04bf8263c10f20b290fbf83914e3ea1f3f25d699eb4ff5a0b3b3036c359c1c2e4ac0bfd6c5fc412a609fb063385d743f665b88b3d6c94ac8f5b0b3b3dd6c27ec18ce089721ba52eb6eb5a0eef2996826fce58217e306f182cecf35a252abad6c7f8c17c679ad3c0a894aaf35b08dd04a98324c1e262ee4b8d6c2cf48e320c03128c506b6d2920b3cbf56d20343e7d5ead85f88394c198a0ac5076285edc153e0c5f06af83c3c10f20b2936568237ac55b08010fc885e4412822058b656d6cb4a9ea0d9eba56c214c4e161763077e82cf410fa0ad5042c82e7c2f96081305f9823bc1d5609f8b796c5dac19d60aeb04f98202c14160ef32efa56cb62fe20e452e9682cec9299532d84e8833c417163fa92526574b61ace0e1712958a3fc14a60a130bb19f8b4fd6a0a930449823bcbbaa0b9f04e895432fc5b08dd0ff79643411626e89064982e7c1d7a21ff0ff1823bad45b6c2d073b837dc3fee1737043c839149be95c2d8ba698ba2d85b5bcd072285e3c171e0a8f37e687e3af05b0ec706338cf242eba17f104728254cbe8a2b2905398bc0adf9b47cd042283114161e7bcd068751f368dea0e8ebde6d8d34fd695bcdaae685e3c10f20b2929e6c2d34e89a09f307798312cff1a7b8510669f812ab9b0e5323668290c1c860e3f05c7821e416525ecd065f9a534c84a0bfeaf66c5d342f460e5b1fde87fcc5c32207ca366d0d34151e087933a68385455721f8f066d83b6c13e61ff3058582f2c2ed617f306cd903341d1e694d39f88f73c16760b0f3f5a8343a819b08010ba69c9a43f220a75063a82d04ced1674db4a682cec1ace734d07479e0943f1d734d8ba6921a2a69b24d93dc258d361676694ca1a6c7ee4a2997d4d840082fc419e208f105108348489ea1f9905c49e9343f95694d8bf89253613f60c6723c45453616527af505a696ed4966a744d21da910a413e640b5077997132f49b1ff3044582642d49b0e33048a529361716084b04f98202c1de6082b1ee7571361ca67b8524548a832e89b080105f882c2c17161f910bc8833c411e20b8904a08288415923cd0bfc6c2e2c3f166f8d84f987fcc1896088b3dc259e363fc60be33f445ee3618b60d5b04f98282c15166bd4a9c6c7dd4e31a1774a1c6c32dc169e0dcf0617824bc121e0879059483914169a5fa921da8fe74f709718d8600823743e6a39fea0c6c7e6410b20e19048c88d1a9d1b0c01046e9b3d451fe1f35045a9fe043ee96a8d86499ab52951b744923645ca3611ca0d3b059d97d1456520b6516415b23618b60e5b04f987fcc1de67e74a246c394c1d860cc30fa18316417a60b3d050c897f2811b0b3b0be38359c51fe5874a786c5fc411ca1f951e8182624173a0828ad86c23741d26788104298314c12062ea70436835e410260ecca686c3a841481750d86d291832aa1b79d506fc594363fa60de3068e92022b21b08f130dc83c12921b080106258392c13e61ff305e585dac2fe6216b307a87e02ac1b0e9337fa9e2028c1b08191e565e83642d63968ad06c3af416460d0304dc5c836623e37fd04f85883610321f98a106dd3543f297c0d8468833c2b81b27c304a95b0362fe20b17054b828ec19761fa705fd85d74caea1f5ca406c275c1a9a4e38a806c3a4ce0127880a006d9bd411c97ff5847287d141de16ff5842983c64919177f5846e9ba241e264ea9050189c2ab7eb08dd06ce83c4c175a0c53048189c2a87eb1f9913e68a462bbeb084b06159f8129beb080105f88314414a20e5104a882fdc101e49f5844097a82e3eb09d72a7a547d610020e9b05cd827cc14160bcb0605885a2edeb0a0f077685cdacdeb0f25155351bd61a9a7758bd7ac385455720cdb076d827cc3fe60b8b05e585fccfc095cf5852690a22d9eb0ced12ff533d615a21f691bcc553d61a9a40f8b27ac20ace7e144f5840082fc41a4217310fcc82a246dea0bcab07ac3934126a0c74bfbac200417e20e15155c8336c1db60ddb04f987fcc14160b8b0bf98352c19e27575047850dd62fe209530bb68ab0adaeb0a411580836eaeaeb0ed106688a7a2caeb0b1d1690515d61de60c0b04f98282c17960b9b042c87e6411d23ea2bf3ac3a6c3f963a4cb73ac5fc412a609fb0633898843fda081d06ae569d613e61ff3074d8336c1cb675a90431509d612a609f1186c82dec3ef60d9d051d82cec3fa60afb2b18561d618027041046e521d66c5a0b04b83ac7e641c322ce6b03ac3bcc181609f3050582f2c18b60b9b12f682162cf6b24d923dacb71cf2e17bb5926c9e4d2b76b32691ab8990d4537973b584ce8bc3aa76b0e9b066d8968a876b0c4b07258352c13e61ff3050582f2c18b60d9b06ed9a6d2b36b0a431dd65a6d6557208630631886747e3961b5844b8b804a2297eb5846e8359c1c2e252b147f82a4c5a9a0a52a35ac2bec13f60bfb051d82cec19760c1706b3894ac152e28ff3ac45b2d6167617c707938269c91a964b585f88394c10c60c630bac823643eb22f83048a582d63e8a6444a05ac336c15b60edb04f982fcc3fe608cb05e58272c2fe60d9b12269ec12966b7935155c8336c1db60ddb04f987fcc14160b0b0bf98352c3f226c350bc85e4d688521f910bc8984d4489a74493864584d61b360b9b0ff98282c1c960c0b361a5d8d66d3e1f99048c880728c6b08010fcc8388459cd6a35866d83b6c13e61ff305e585fcc1b36244d1ee75b0d610020bf1067087d8462b9643585f889f041422603512268c53453322bc10544580d610020bf106cd82e6c3fe60a0b07258302c15122bc10fc05ef563ec2231cadeac2b2452396bd58fc885e4419c21f611aae58f56edaa0800a1eac34bc2e7e))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xef306f9827cc17e60b0b05e58316c1396085b13d487e6410c6322b058c5f30e1ade31a117a889f04499174c3840082fc4bc860b3b0bc38311c1c2e6e8920a19b50c1e3e0b7905f783864f2861f8106f985fcc17e61ff306d58392c75d2634304b8823446bcd634386b8837e43e62082517e05b50e11ca08dd0409834945b920d7d2df85e50e11ca09690fb482fbc102634eaa8a1c3864116227d2a0a1c239414ca6cc8af21c27ec112e0d970fcb947549d5257f0a321c200411ca1f810574838642ef20f1f053283a4c5c864d82ae21c2394e8864f830bff5d10e11ca504327c182ffa88870801047285d14168a0def2ffc82c7aa08708e52fc19de0cff074f83046f57e0e11ca1f7f27c1c2bcc8f057783843c9ee0cd7064783846694e0af70708e505799ae0e141e4b8385a69000ae707231f047254e0ed29a6795059d85f1c1ace4e8cb6c1dcff41ca54d838bf88239413f60ec706338225c3f2a3d030be282624122a0cc905ce8319415666a14b741d3c0c7a8672c1059d85f1c1ace0af520de56a0e180208dd0bea87f541d7a0a4106488b48af9070bcb0fe5827cc3fe60a2b059583a6c19b60e5b22468f0f2d10708e504ca8b804162e0897054b828ec16760cbb37ac53c0e7a8608dd04ce85d743f4e0c67051d82cec164e0aa7073385f1c9379430384d58336c8d622780b681d79b49a0736d107885d40e13e61ff3040583bcc3f960c8b397c5a40e11ca7603057982d342ffe0a0f0fbf82ffc3f724e03846f9000aec07449d07389f2f4169a62032601832dc169e0dcf06179b00ac4070e77054f85f7c1c7e6c03843c9000a98070e5326fe9a00c13a60dd3043c996f46d7568038fdc953d4738e34991cac9000ebf525bfd070a8aae419b60ddb04f98282c16160d4b3dc256ff61ca6676d126c9cff618960d4b2078827cc14160c5b06ed8cc8a9bfb1fb92cbe92df4adfa17850ff282054ddfa54f53f7e99db43e7e52fd0fbf5fbf611be644506cf5bbf6141e64452a7a835daadfb0bf12d7e82c241e124df4ad7ed8bf4901a1f3f33ca9a402a5fb60b5047258bf611ca48fd06b982dcc1c2a64fd046f982d4ecd964fd87298fe74b76a0bd3259a902d291fb7b7d207e99114ecda7feca07ec239411be55bd2dda9adf4175e176f3480831e4e5197b7d847287d14a0f96b7da43483afa96fb0e5305218390c13a60dd306fb85e8cdafb0c5b06ad827cc14160ef3062582a2ca699597d84728394c45e617850fa283514e8fa0a4307218274c1ba60df7056e82c7c2f460c5b052d8396c1ab609f305f987fcc14160c4b066587f2c15162dc6ba3ec200417e21f7f283e8314414a20e5104a882c2493e9507d846f943a4eb79407db6469fef618c608630fa18ed841d3651f504f98238416160bcb168883642977b080133ee87e043f960c2b0ff98282c11160aeb1f5e5d6f68e8a7fecaaded0ed4f76965bd87298290c1c860df711495a6f61d426ce8a4dec3b34e76a587507018b42a837b08dd3606970343f4e0a3b04138389c19ea58750b9a826745a160a0305c65caf61cee690106bb58af619b67ff1076d5f2f61ca60e6304b18358c16c60cd3056983b4c3fee092f059f83b742fba1753043c9d8f42f0a1fe5040a95cf4b93a17feab9ec5ffc188a469d0400961e499da653d391e87fcc159608eb053a831d419aa1f81057483c842f31653d8779837cc2fe609f305f987fcc1616176b062d8216c1c961f910bc8958f414e9763dba4e988f2ac7b0bf131c282b843fea0a890bd1834441245723d84458392cf709623db6ae82fbca9ba0b4d3bee8385449b20c4b05258392c13e60bf30ff985ffc1796176b062d8216c10c6469d24869e834124577dda9ee98e74cfbb0801042c87e6499f2088b0ff9823ac9f1153dd855f98e74100208590fcc825a4e3ba1f81070c83c7c2ffe1fb107499ecc44d5609f0b8eec200411ca174104608350416d21f9106d783c2c1a4a0bf3050d820b42f7e17ff0409838c4140a1f870423828ec12760c3b0bbd9a4041be154dd840082fc41de60df30bf9827cc17e61ff305858232c179609cb06d58392c10b21f99126c85ffcb93a1f910bc8835041c420ae91d0e9ef5416320ac9076483c12dabb08010bbc911741de60df30bf9827cc17e61ff3058583a2c17960aab0bb58316c10b60e4b042c87e6449b21f690bff972743f2217910710909741bf2745d234e509762fca082504318909c1c720922ba2ec2fc417124a4106e85117617e217ff2e4e976742fca0e15234e94e74179617cb0fe5827cc17e61ff307558222c13f20df90fc885e443ed20b891aae54e76fb3a2ce6b1cec2f2cdf1a1fcabeced4a7410015d9db34e82f9449b20d290625827cc16160e8b05e582aac18360c5b042c918d41bf20c630fb4836441ba2080d0ffa82f32cd3b7a9d234ed5d14157d7a9db42492a74b0f226e6a54ec2004b0f2529d8fcc918d41e4228690bc857276189a174d322282afae93b08e50fa285ffac93b082b383a51276100208e50729907b42f0a451d056983b4c3fee178f043c82ca42ffe0b450ba283c7c17de4cf5318e9c1d43f02082b165c9f532c63b0ef30bf98b0b413e61ff30f9882e2c1c967c0d17e0514763f720b4d07299387414860e4306fb82e3c2f460b29062d897a492d94e1d840082fc411ca0e53220e82b141d8a17b7078782ca411be0b450ba287fbc11de4575267a87e0411620e19141e510768bda08e537f68263cffda2ab90fc79a8d42e8a0d0ebff6d0ed449b2676cb7f6c200411ca0b2923f69afb4ced947ed840082394c1da6bed8fbf82d142e8a091f0777915d499ea70750fc0820ac1162080b0425895fa8bdb080105f88314414a20e5107849d244bc22274aa0f6dc9b4189a0879040082fc495da0c51052882c241e120df70ffb9ae4295db0e533a769fdb415a60ed30bc782ca41c8a53cca676dee3477b174ed87298290c1c860b8f0bd182ca418b609f307798391492d960ed955c887a4e8997f6da6b687f94102a4a6d33b682334ecd9676d872997ea4fada) (ReplayFast.packedGroup 6 0x408b84f987fcc14160b0b2785c392c1816534cab85c260c8005670b84c183b7a8e170bf10644820dc1c6e59a8a585c367c8005730b94ac82d72a61708dd04a98228c1e4e09a706738385c18a60e7d0bc1832f41206086d063683b341b3a0de307168f962821717f104298305c1c2e0a3b059d82bec162e0c6704c490dd43eba0b1d05df5c82e54562d5ea905c5fc41c2e0d17175182cec19760c67067d88c8aa81735a90fe95902e10020bf131798314414a20e51058483c241bee1ff70440828241aee4ff38ba691fcc2e6e57292ef951fcecd6246a905c587e2c13e61ff3048583a6c19b60e5b3681577ce11ca0e711ba59d7ced4620a0f25d4927cc50c60b3d18d59f32293e776f304318316c1cb609f30ff9826ac1a36283333385dbce2ffa1f9905e587f2c13e61ff3074d8336c1cb658a9063158bce17e20e5333e9981cc158a0ec5062f8357c1c1208d306cf83c3cae5270730ba68237cfa66797304f982f2c2ed6091b062d87e64b4e608630bfe8266c17e60d8b04e5836ac1ad6085b046d915cc12266671049a9af8c19620f04a2b9d01f412457973874d87e6cb4e61fcb0415830ac3fe6080b05058396c16360aeb0431901f45446092305fe999c2b4e708e51ee79cfc43f323a4d047787fbc3fd217af05328b404167609fb2128827c416f60a3b052383a4c17097073847287d1411bd6073872997acc19a60ad30bee85d4c157e0d4d0586956cc1de60df30bf9827cc17e61ff3062d8216c1c960863126c8248c18727cc2aad9c200483661ff30fe582dac11d60d1b0fcc999c41e420b34a0d9c392c49b2723caf59c394c886668b305218250c13a60add05ee88d64fd460c5b052d8396c1ab609f305f987fcc14160c4b07658332c17d60a8b042c83534a92568b385f88394cb4660ded05f685fb43ea6098f06a6823943efe0af30fa282bd411ca6ed30557901f414de0c79188f9b4ccfa670ef33ca0981d2da67099d2119826fcc0666a330faa82cec1dde097b0fbd96a2413e20df1063187ec41a621f43048f83904835a694938d68246443595a3386a69000ad46708e5069299fc492e20f1336f8508ce12a66db10be983c4cc46260e0ba19c20ac10160b1b06b6510ce3e7e0cbf074795ca411ca0ebf0fa29df4ac06717f104fd83b1c2f4e0c6739c182622efa722f306269000acfa746a336e983afc17fe1f7f046f8353487a66d831d7450f4ef5c60859388987e62dba70bf104728394c15e676d3066282b14e3a60d9eb4e9c239414ca560cb8e9c5d34165209150635829acea060e6ab769c3b0c951a0c62bb69c2d348da556d3879193aa2cda77c830fcc51b4e10020bf107299264c3e7e0cbf1fce9014cc0ea44533a24832bcd6a60bcb0fe5820ac13e61ff304058312c19b60a6b072d8212c75d2086311c082f4c17661f910bc8824541092337f2dea8d572d6a7080104728254c10b21f9921f88d56412d217bd04748287c3f020c632d6482bbc18320d21062d8396c1a4a0c6f04f987fcc18f20a65062587e2c5f321f951d74835c4198e0ec70fa8828ec16760a05200682c9c154e0b17070b8204c3fa60ecd2dfa5114efd460b3d042c87e641b361ff307258eba499f14053866e9f64c10c66b091d098316c14b60e5b364692a3413e60bf30ff983b2c1d360ccb0fe59ec12fb2717fd0fcc82f2c3f9609f30ff98312c1d360e5b1d74887f4be914993873682ca41ca66d6334498290c128609d3056e82f7446b27ea3062d8296c1cb60d5b042c827cc17e61ff305058312c1d960ccb05f582a2ca92767b504008e5a411820d4107065a24e17e208e507299eb8c10b21f993889837b417da17ed0fa9826fcd2260efd0bfe8246414320863048f829bc18b6095b254682994f10209f3040582abc1676086b0735831e49b056913b03a98f8c8359711384008394cfdc6607526f198f8c167a0e9b04cd8366c13e60bf30ff982e2c11960c6b0bb58316c13960d6b042d83b6c18c66013043a83c84d7c61f81059a85d0418460d7105e982414d499601384008394c11821f8128fa83484b9ea0ec30491835c415d20bb3398a5af8e10020f21059a8388c163163e3840085ef410fa0ce91fa69e8529bc7080123848218c48260c5b3646827cc1d960e9b058c82cf41e42087d043a5fb8e100217fd06018346474262413043a823043f017ae385e587f2c10560c2b04f987fcc10160a0b062585d2c12d60e9b0fcd8336c11160a6b072d8212c15d60c6304319f58cbcda36d12fd18200417e20e533f518248c177a0bb306d9821d4122a0b35049082c841ae209c915f45f58e1ca61f5331315b58e17e208e5072985d14168a686306f682fb42fda087f0fa983bbc123e45752d448318c10c6446305e587f2c185609f30ff98282c12d61f9b044582bacc4c727a90fc89318c17fa1ff5043a5318efd46322b05de8cecc10e944638fcc8908c2ffa41acb431dbe8c163e676cb831c3bcc7426201d04f985ff464315fa3866e962a2df475ba30779827cc16160bcb062d88d64ec695ba3840082fc4e3460bcb0fe5820ac13e61ff304058312c1116084b13d487e44623a355d0544825049ee20d70b8d1c21643f32369f2221910a2fd470bcb0fe5827cc3fe60e9b072d88d64167946a384728394c12c60b63066982b4c1da60edd0bee85d4c157e0e6d0bff85efc15e6174d05949f30c187243232451c5d14168a0bef078f9bc8ce47a2559383a5bc8e1de60df304f982fcc16160c5b06d58216c3f22086328a182b84484e0922a191c239499da0daf063c9f70c1c0a7a230779837cc13e60bf305858232c17960c5b06d58216c3f22085904319450c15c208e104918909c15d17a23840082394e47a1ff30fc587f2c17560b6b0475821646d3e707528a1825a416160f0b05458857417de09f305f98282c11821741040983494b7e20c4b05f58356c10ea0d71059d8218c166a0f0d0f98827ec18ce7c1517e05f70e10024ec3391e87fcc15960dcb0fe5821643f3279710ff482c6416160c8b0500827cc1016086b07359190a9d87)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1fff04f6837b417da17ed04eb82f5c15ee0dcf0fcf8377c2fbe1fbf043f831fc12fe0d7f048487d4c91b61f3f05a6902ec1e065dbb067687dfa8777087905949b9b2bb771f7f047282bcc10f208e5215d85e142e8a1f4507778263c489a0b29074d82e6c13e60a0b058582e2c12360c0b0bc89b9b410021fff04b6827441ae20a2114f658aeec17655d4a15ddb4ecdada2621285d8263c1652244d074d827cc16161791040882334af1262e4a85dda404aa5560bb859d9b9d2817708e505b687ee4ee7652db34815dceec67617850fbf8239415e608cd299d83914131d733bb69d89882a6775445047258cee97b609730fbf8d26492756d3b857d827ec17f60a3b059d832ec182e0d67054b93622927708e5231d83a54c2772621373a82fec16760cbb06b3894acc0da0a9722c4518eea5fa3d4335ed9eeb416760d7b0be383c9c134e0d67147f980ec1d9a0c010bf8943542e6a73b531729b3a41d2608a106e4829c2c07708e50fff82734dd12096d0ba282d1416360eef048f8202c8aea649cb5edd0234f7594bdbb96d9710c69323d4338ed986d4167617c707938269c1ace69db076687dfc51fe50d4b4edd3d5451fe1f7eb8edd01f42e6a0a6f0fbf9fb6e180208e505799eeb4c5ca0b3b064885f1c1ace0a41147f8370412e972db847294b6e2f2a0e95131082bec13f60bfb051d82cec19760c1706b382a5c3efe28ff26c45236e11ca17b532cd8263c1d5208790ba687db4f25609bf04c199d6e3eaa7f9b232d837ac17d609f305f983bcc18961f9b066d83c2c2f961f6b052d821d482b608e10fc8838543fca08633fde8a88c17fa0922a0adc20043f0223c1238c824d41a6a1f43049185e8a8cb708011240956245f960b3d242d827cc1de647190fc0882741a321f6b0575886b417e60a0b06228332c185651d8a42dc5dac18b6087505fe8bea4e3597f9b840083a6c173609f3050582c2c1796176b06f58302c10ea2fcb0fc0824841e4217910ff287e62bb37080107908346410ea087d059e5966e100208e5043c85d34165275eb0536839b43efe09bf05798260c89360a01040083914d53609f3058582f2c5c416a9b87798262c1d367c9b0ff98222c7f817c9b840087e2c3f96085939f885d04156266b0a24dc200411ca0e453c8d83a542e8a0b4507778247c42ba418d22ba85e443f220bcb061587e04b51209f30505824841c420a2104d587d6c15d6087536e982794190a091306fe87fd42f45791b84009c86c13e60b0b05e5837ac2f221f99042c8388499f229ed06f982fcc1a161feb124082cf4143232f707885c86e100208e504a983bcc13561f5b192e87e0414de099d33f5832544c420afb077d827ec17f60a3b049d82cec19760c17074b85e5c152e56d3328659faedbd60b3b070b9a74cdba6091f04f28386411620c850509893ac12256deb8fcb95b4cd42975eb84c1953d2abd7732b07228260c187266cb062d8296c1cb60d5b04f982fcc3fe60a0b062583b2c19961fcb054591ed28dd70953057d83bec17f60a3b049d832ec3f4e1797054b83574efea6c4b0fe95d3aede5a744d053a827cc5c320ef325de5a3aedcea61b4a475ce27417e170eb8bda99eaaa1d717f1047283ca419520988afb5dc5ac15ba0bdd04c182004cd960c5b052d8396c1ab609f305f987fcc14160ef3062583b2c19961fcb05458936441d61791267c8388410b20845058c5c5ae1ca6688b04b182d8c16fe17ff047282bcc13067cbd1af59e1ac13e20b7b0fbd828ec16760b9706339f1aa84d7090304365f1ae11ca095304ce95b4c16ba1fd32f98832745505786b859887ec41e3e08453039827941c2a0f0506d582eac17e61ff306f99c8f2af570e15327e59eaee7560a630407834fc13fe3e8d05b75ceae10021fff27558315414aa0e55053b82f7c107e0c3f049f82c04150209dd0fee926ae11ca173f0579986ae413a176b04f98312cdd5724d9290a53aaef55666ab050793caacd5708e5057994aaaf5571fff067f82bfc13ee3e8d073754aae10020bf10fff93cac18a20a5107288254419ee09f706fb87fdc11020a0904db8260c80a2326918d0893241c2a1fe53af953caee656772bb6959a22c16fe098334819f30c1c2a1fe532055ccae1ca60c3d05218390c12de09831cc65b4ae3ffe0cff057f9a22aaa5735eb1ac389bac9b11792b84e6924acd25709832385524aedc5608c50fdb8353c3f3e0e5f0baf9a22adc57748b3d659a20c8c55562ba2288338c76dd462b84728394c3ffe6e8b236587d14888a098334819a0ac15a60ed30ffb835b412360d1b04f987fcc1de641b2b415c7ffc6bd6720b06b682dec2ef61f7b048d8346c16360a3b049d82cec13e61ff3040582bec132e0ef3066d8222c1cb6082b33659172c1ae60b73040a89e04dd9545cb84318318c17860b4328ea82d74db624a8b068e83c4c687e2b42b765d902c10b21f99070a933e2cd9759b5072951b2e17fe5acabd65da32c95955acb8bff8237cb1954acb84c19ba2c17fe17ff050787dfc9c055ccb846f92e0ad9970c010fbd83bc419421fb13145827044c0158cb8fbf9f22ad19708e5057987d14180217f104728237412a6584b395882cec1a761f7b06538269c1c2e6e8904ce9b92c3fa60d1d06f182d745b921fa70433825f41476093b3c7482bec3ff609970418828c47d5621a704c498a2c1a2a5e30b725c30042fe20b17054b828ec19761fa705fd82d74163a098906d89ffd41462092d34de98a2ad89708dd068e8378c5b92085304be82ab41e59584b84a985f4c1e260d9d047295e2c167608070fcb9eeb495161765122f55e2e180217f1047282374134e0e17374496fd44e16085305018240c1a5a0e2d063682d741b620ca10fd38219cc5160a3b049d82b0415f62b430bfd826241a2a08c8b745c20043ffe0ba90bd487f3c145e09830bcc9d0cca9e94a8b8bf8827ec18ce730ab145c3004daea17a0be45c283cd1155c8b846e85f8c551e08acba45c210c17ee082f052f831fc1bfe570ab445d000c451a708b874d8366c1736) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x209d38cb828d491ad4dd7b74b9675c1d3e0e5f0fdc8260c8d8d59d7bb2b9fa5c2fe209530fdc9c35c92ae0e3d0bdf9a40c1cda178f266b8214cc0ae0f13074988ac43fa60f1f16118211413120db13e359d4341add4cd784a995dc411ba0f130629839f4e32e0903246bc280ca72d70d787298254c147a0a4304a182b741b7e66cb062d8296c1cb60d5b04f982fcc3fe60a0b06258332c17d61fcb05459155cc6e21fd306ce82d74183a7a88a2abc214c1d265957858f82114763d495784009a22c18aa0a55072a82c04150209dd0fee986aaecaf08dd04a99495c3fa66a1506f194754b3aa0a7d302b5495e11ca08dd07898367418a608532545839f42eca35a938cb5115e11ba0f1327548314c10a60a03073e9c65ac0af0a5310e39c65aff2f0cdb056d83b6c13e60bf30ff982f2c13960d9b042c87e64549a5d9b058c54e5e180217f10472836746b524ea905ae82c542eca0989188f8227419ea39a7045082132e32f08dd045183af46b861782bf4bc254c1e064296b74bc2b7c157e0cbf0fdc92c2c8d2f708b12265ea5e10f227a8ad4bc21dc12ee17f7060782ddcc52f0879344550a5e18a60a53078995dc2d92f0d3b05dd87dec2f0e0c4704a383c9c194e09a706b387f9c1c2e1fb9046e9645c1e060c5305298324c1d260ebd0ff191854962e6b1784c182afa962f2e2d04c183b5c1b3e0a1f057787e149a2d6d178550829029a2f244d1fce8366c17361ff3050593c2ab22f470b060085fc411ba5c1706a882d442ea2087704bb85fdc181e0b773ffa87cdc1c8a42170fbb9ba24b9160ebd0649909aa842f0e6d3fba921a2b82f0801249396454e2ce5fe7062a829541caa0c9f074f824fc16020a8104ee87f74e22a0c8eaff3c394c8d8e69033cf38398c12c60b63076982afc2f1e0e4533e9839b4165217bf3e619ba24d3a60f1f2fd388b7417de6d4306d75e79e961661e70ff2820541c8a0f0f33b65879e17e20e5332059459c16e609e50bf2838541d8a08090787839b4d5cf0b9f2573dba248ece1fef0fff82c34407a0b2f36a1823bc831a0bcb0be5827cc17e609ab077583a6c1d560beb044d85d6c11ea0e1d2b159196c12e274ad050983c128ecf0c0107499e204b61a69d3042983bf418e217af0bb18204c148208ef07208c974a3ea09f3059e9d2b42f3608e937345c59e1cbe68a6a8b3d1b1cd206640b3f33c35cc16e657aab733db50c17de5fa73633821643f3270750779827cc17160aab062d8218c18c60bc305a19d30ad8cf080105e585f2c105609f305f98202c1de60c4b04d583aac10963ae931a19450cfa115fa784f283854874e707505e585f2c105609f305f98202c189609ab07558212cb34d43a78779837cc2fe609f305f987fcc17160aab06d58392cb34f2fcd31a15a69e8aea418d05e585f2c13e60bf304d583aac2eb6562b0568825c43f020e1906825ea9e100208590fcc90fc4e7e27ee3070c99dc41d36099b0fc0827cc17e608c10bb5835ac10ea5cf5059a5a29e147a0cbf05c799b2cd2060e4507368316c1cb60dbf04f987fccdd120ef30fe5821643f324327058f9949c9d9209aea193c3004b61a0c7134e98290412de0e411cb45949e10020b1f36a18386470460deea493c394c1ce26c27051e8374c1cbe0add33659cfec18b60a5b072d8356c163e09f305f987fcc1416084506258332c3f960a8b1d8f5b09e10024027062a829541caa0c9f074f824fc16020a8104ee87f74c3560adea013c3004b58e09f106f88b57c3f6217b1076682904b7ea0c310be8825e4798e0e5323639a40cc5e635eb1f55835cc16e609e5070a82bec14761f4d04ce8f4ec14267ec705b183b4cf0d57ec785f88394cc9fa0ec50ff79d41c407a0b2ea363c23142ebe4002ad63c239412a65e470baf9a32ce7f60ecd078f9c5ecb7ea08453a86835bc3e9a203d06d7831e4a18e1fd304ce9281aa18f08e5046e83294c68e0c9d33a38314c14a60c9324c459d1e133a08dd05ae9681c10ce0ebd049d8265c434d6347860085fc411ba095304c482becda760a3b0fdd8221c3f4e099d05ae9681c3e660ebd06be820e415820be0af23d2c2cf2560ecd38bd96fd4f48e08c520015e91ee7f60b793523c200417e217f12e438314414a20e5104a8822042eee0bb704229461c162e0c97054b828ec3e760cbb044387e9c1e0e0bfb04c49221c1b6e3ec71b5e89af4133a738705ae8294c3e924d86b9c3c2c34dd0e0b73066182874184a1f552baa5361e2fe208e5046e85d8c19fa41c9075b8267416ba174937185461e12a64d890fe9820cc161a6e87846e82674b40e1f55075e89c2c137a0a132181827cc1796176b0fcc821d4123226d0ae43c2fc41ca64003056283b1411a61fef05cf82114161a6086a443c23943fa20b2536655821e2fe2203d04ce82cbcea0e0b17054b828ec19761fa705fd82d7413120c1d06a487d24ceb66ccb047a823bc1dd6241920c65d41e11ca08dd04a9936243fa65a07065283af44e1609bd06be839f414260805047790634179609f304d583a6c7d460b04ad03c237419262fbaa503c5fc411ca0b17078b8325c152e0a3b049d87cec19760887066387e9c1dce092707838289c17f60b5d067a82624193a0d490ba487d241de26ccb0fca88eec651e29bb045c836b4109973fb8fd896c32a7f708e53e3d82bccfbf77bad3465917ecc3f54dfb8ba69e4acc3f67bad22fdc7ec41676178704a383c9c134e0e172d86587ee180208dd04a98228cf75a3d43059d825ec3ef61787062383c9c134e0d67067387f9c1c2e0b79076696fd4e2f65d7b224496dec3f4e0867051d824ec162e17fb04cb936243fa60c9d10d385e0c5b920c93048194c2c7c6e0af1056082322b6f717f10fae85d74193a0d4907789b32c135a328eaebdc5fc412a6427b04c4936243fa60afb051d87e9c3eba08b3373d5c5ee18020b9d06d89ffd42f5a0ec126865b9ee180208dd04a987d742eba173316e48214c1afa09ad04029ffd41d820d30a13dd78542fe17c7b85ff8283c3efe5ccaa63dc2fc41ca6) (ReplayFast.packedGroup 6 0x983072293fcc1c2a2ab939c0835c2963f0983348193dbc1c8a7e673b695f47e3ffe4f6f37449447c1ada0b0f048d82c6c108a09f304059c18c1d3664f4a88fc239411ba0e933c4096c3410e2741f20855d87e13066902ab0fc2fc41ca60cc5056283b1416ae17b705a782a7c18be080905a99fbbcd03e0d9ea60fda69c1001741f86818378c10262443152c82594c411681f8ba69efbcbfde401f300fc39c4d8dd401fa0f79e354f0595fef85cf99fbc1e1e0e6d3c3b9a40acfdf4f6f2d879f7eaf7df4f6f3c3b9a40cfbde0b9f073696c3c45e60f0ebef7d3dbc139a61ef05948391483de782d22f7cf50c1676178704a383c9c134e0e172573587be8c560f0ea0f7d3dbcb61d7eef84669e0b46d3a4eef859d8359c1c2e606d2377c94ac51fe08dd26c48324c162e0ebd051d823f43f4e0975075685d7299df1fb920775d3be1a5e44eeaa77c394c9ede6214a277c21e49ede173f059b8283c17fe17ff046f95dba81df0b4d37b75fdbe2f8e0d6729c65bdbecede4f6f847b83b3c98f5576f85a699dbe8d2e4b82a3b7d35bc8b520d2f05a685cfc3f72244d074d8366c17360b3705079022a9adf17f104729c9bcd4de4e6f05a68d7acb61e42751cbf836c41a2a0989145d82bec135a30eaa737c5fc41d12311f14e783134826e212d223b5a9be1002178131375c9be119a533aa937c2a5ce311626fb2378333a84df3415155c5f1be17167b292f875b1be11da792aa637c39c475a63f8d36c7591be100208e50fff826a4175217a90fd4821a41cae0d57045b82adc1a9e1f4f04e785f3c3f9e082f0517838bc19020d2f05798260c3f7255af040a8aae419b609f305e59a3e2ab5f754f3097904bc965e0e0f07769b2bc3fca0845072783534f2560acf0bcc87f2c18561ff305058222c1cb60aeb0fc887ec4a79e0b3b06338225c3f2e7c6b3d975b2be11ca68f905e587f2c1856174d04f987fcc1416792b06258222c14d60e5b057582b3c49b21f910bc8992d4109e0c793d97c313c5dd227c11a3852cbe11ca0e45347c82f2c3f9609f30ff98312c11160a6b072d8eba42e9a1f910bc8992d4109e0c7931c28313ac25f178520dc504be11ca174d0bcc82f2c3f960c2b04f987fcc14160c4b066d8222c14d60e5b0575893643f221791063182d8410220b433d678383c1dda6dcf0572821141c9e54f50fd894f3c167609fb040382c1c150e0ec706338225c9e1a0d1505328313c1cb23efd126454f3e2f0e094707938269c1c2e73fab6e7c5fc411ca64b530678213cc99e658f0fca82cec198e0ac7069d87dec1476093b057d8341c1d0e0c870bec83964931e720cbd67c23941c8a64b504279833cc99e1f950663828ec1cce54f50536839b49e9e0aceb267c2fc411ca17c506928927c122a0b89076482a22c19f0e5304d2824541c66708905e953d3e11ca08dd0fca8331c158e0ec7051d824ec16760d0707438321cdd1208390bec835f4b41a0e58baa7c239411ba0c29078a832541d2a0d950754898841c1e0afb077d827ec1bf60bfb0ba6828ec12760b3b0f9d832ec110e0c1704838261c1ace0f07054b953d414da0e6d26c482b3c1c8a1f990fe587fcc11160a6b072d9ea5c3f22086306318204416c264b505e182d0c109e17d9041c839641afa69d304dc83af411323122b1c7c5fc412a60d1d058e8d162db1f080105f88314414a25c2cb2c7c239413f60ec7044b943ac8419498f8bc887e4410220b6106008318c10c60b4305e1820e4137209c1368b51a3ef54e528f23848827411aa76f33f5154a3ee4120c63043187d0c17fa26d13f518a732e91f0e53048d969d41a35448f840082fc415a208d10fc082a241c32289d047c83662fe1f0e95315d57c3e17163e630fc553c3e169a63d4bb87c2d348e15570f85f88394c198a09c534b656c3e10020bf124bb82e0410a20c510528839441a120b090fdb837dc3fee08810504835dc3f72098334819c83c3f4e08670633828ec12760b3b061d82e1c148e0b2705538399c108e17e70fbd91fdae41f54f7280782c5c1e2e0897051d824ec16760b7b0fc382f9c182e0e470753834ec2f0e0f273dfb5403ed3ee0b3b069d87dec2f0e0c4704a383c9c134e1fe723fbc385cf7ef71f70b9b9e4ace7f60ecd05db82de4b7ea713704229a91c9fe66a3104f28aae4507a0edb048c8a48ad3ef1f973f7b9c7de1c8a47f333589eca417157ef78b9b9e4ac2eee1f55058682674d5ee56d33e35836c4be616af784db8c6844ba232691264882741c2a1fe5059a83374180666d2aa7bc5fc41cce096706b382d9c2ece0a3b049d82cec3e760cbb05bd82f9c182e0e97075385e5c13f608970453822ececae0ecd0bbb839b42e6e713704c48267416ba5f31064e83c4c651e0853062987f8cb40e7196a4bbdb25c16760e7b04fd8201c1d8e0c2706938319c112e0d970fcb944dc182e0917068b828ec3e760cbb061d82c9c154e17bb067d9c1dc826e6b173c3b911de3f725876bc3bc260c1b3d587784c182b7c197e4696b83bd1c2cdf6e0e9f072f933a41b7246c6b7dbc7ee4b52e7bb7056f82afc197e4b0abddbc394ca96e0c9f062f8357c11a66903047282c34133a0b5d060e99adce5626deb254582c741e2617af0bb2839cc17860d8d1cf88eb641e1e0871072287fbc103243f4b35bc3b34173e0e6d0faa99d6c1e1e08f5389b83bacbe6209f3078985dac175a0a35104e552de10026f37062a829541caa0c3f049f82c04150209dd0fee9baaca1e20c4ab79bda40cae6e6d7d336555cded11663370bc7839b42f7e72b106ce9b7acb22a772ab19bc39c4f2560ecd0bdf9c4dc3eaa099d2f9883c4cada60bad06b78c68464914937877e9fe5ae26f717b1f9e544de826e5a973f1b504ded2560ed6bf1bc2fc41ca64dd7046282b141d8a0c9f062f8357c1b3e76570fdc8260c173e6903073683c3c2fe2095327eb8214cc0ae0a13078983a4c45621fd30ff78b08c108a098906d89f1ac2f5e0819243a53f5e11ba095304ce87d5416ba17330fe983c4c88ae0c530bd78c6841cfa)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd5418472a550615e6173ef2a0c239481de348b6bc09710bf28308e50bca83a541d52c940f4a0c7edc1a9eca00e4a0db9d4167655d5069785cfc169a9900f0a0c200411ca1fff07408260410ae17570febb590418520ea9052bbd9061c8a0b4d42207590611caf241057982cdb4c8308e50fff836e41b2a0b95054aac90418c208570bab9ba0c3fadf241a3c182cdb6483a2410428a4906156e09772077689063ffeb44176208355c1a9e17cf23c1834bbd8831fff33ffa980481de0e9f37416d1063ffe0c570fdb827dccbaa0a0ee220c2335bf018441840082fc560820c510528834243fee088105049737c2e6db041f020838dd208391010bc77810610020bf127b7903bc1cc209615c8077e063ffe0cff057f87f5c13ee17cf042fade06107e4ceeebc0c3c0df702694cf3c0cb804119a6794e3c0c23942f2a6e74fdc0d9e5416767f6eedc0c2d3487aa72f8f5c0c23941c8ab3810ba291eb4c0d9b381a8ff837bba70308e50bc283a54168a17450ff7823bd23020e830641891341d36099b06cd82e6c13e60bf30ff98282c16160b8b05558246c1b560e4b060590eec3ffe4f6f04b68d8ac13a251431c736460610021fff348182ca4831a45750be5820ac17e6080b07558212c1636096d04e8835c4febe0ef8f340c23958a020f0ee340c315dca01868184728394c1c7a0e6304b182d8c19a60e37069b87fdc181e17dd0ba982afdfe02af0104f2838558902ec817c8085e3bd9036b17047293dbc83de0b450ba283c7c17de6c6720df9c1d3890308e504a993dbc192a0e950754825744c42178f057d83bec13f60bfb051d824ec16760cbb358bacc03fe0308e50bc2907bc1d520e450bc76bc06d62e08e504a993dbdba020c29064a83a541d52095d131085e3c15f60efb04fd82fec1476093b059d832ed66030c17074b85e5c5b920a973a758869cf98644570fe97740611ca4f6f3481a14042f1e0b293e61830e491465b0eca80c39b4983de5018472be4042e6dc5018754a140611caf9018fa2907bb72030a571fce8b7cb3203080105f8903bc18a20a51044082824f9be1736c880c3914f7fde10184bb85fdc81ddc101860085fc41cea0a53060b8345c14760cbb061d833ecd2020d5105a89ffd32c03c6017300c355d4c030ad720777180611ca1fff6d0082bccaffdda01bbffac00524028a016500c3a7c81dd8a018466984ec6d3a4eef34a66480610020ba90bd4821a41a9e0b295e00c36642f960bf3075582394119aa4013e1f82d34a87e2c8d063c8313b48032621373a82fec16760cbb06b3894acc0da0a9729ff85d8ce6be5308d800e80041a9e0e0f7000c2334dafda001847293dbc81de0e9f04ee8323c1d524f0ebbffc7ffcafff17cf33ffc20fc81dd47ff8f988979af7ff40ef0466823942ffe0af33aff54ffe11ca0e951310981b44a560bfb142c9c622ebff59ff2e3f997fe6d3a4eef3dd65e7fedcea72c0acffdb9d416760d67147f9e3faa3ff0e5307218350c2fee0c2f071f82b7417ba6d7f05c782ca415ea0b4d2f3f99b2c509a0f0304f285f94eafe096f0472953fcfe1e4782aa7fc5cd4f1fe67953f6d5e3fe11ca0e95399d5a3fe11ca577f074a89884dcea0bfb059d832ec1ace606d2937894aaaeff679539609b03416765c0d0be38359c3f4e0a3b04138389c19ea5a833baa5b5fe11ca1f45299d5d5feaebe0b0b0785827cc17e60b2b04558df341d560b39056887da410327ce8af3fd3dbc18b60d5b04f98282c1de60c4b05459ee12b4ff0bf127b7837e411a20ad105448f344a37e0a4aae3fc394c1c7a0e6304b182d8c2ffe08e527b787d142e8a0b450bc782fbc1e3e0b29363382d34977e0ef30bf9906fc13e61ff305d282c2c1c9648eaa5dfd3dbcff1a65bf058583c2c13e60bf30625826ac1d56448f31a1596fe10024f6f0fc89ee1411c20a4b0fc0946fe17e60dab28a1506fe9ede43a7318e57afe1ca674ef2a9f838f4127a0e6304b182d8c1c6e1ff72c5f9fbbc157d52bf84a99a40488220c3b069d8dcac14760b3b04498305c112e267b0fe9562fe2f6a174d3b9f85e3c9ede09833481907bccfde35eb3c35909d2ee7f4f6f05949ac5cd2060e4507369f30c2f7e41ef3c1682cec1c2e4143374483c7c45ba6e6706d7554fe10027c3f27ef8215418aa0a55072a8235c14ee08cf064f830fc16020a8104ee87f743f724f6f05a694854165224d906478312c13e6176b39379e452f87f4f6f04d48253c3e9e7eef3537550fe9ede0b4d0466991141c1e0b2907228366417961fcb04f987fcc1896088b31c253f7e3f7277df860082374ac3e5edf06aa82d5419ae0e77071f9177c189a782d059d85f1c1a9a4f6f076f825d41e064b82a2efd677c9ede4002acefc3c0c83be782d059d85f1c12ea670aa0efd3dbcc52e3674af6fdeb7c12ae0cb70617903baadbf08a304738305c7c757adfa1af82d3485bd6adfbefd88bca95bf080105f88314414a266b0a16fdfbbcbebd7cdf85949737e9ede0e451fce99ac42f220b8b0fc5827cc3fe6090b074d8336c1cb6244d3e379340afebf08b11c1157d7e9ede0ed706bb832fccedd575fa7b787e442f2227c1047082b8414223cd0b9afc2374cf1a0952b1afd09bc10b1435f8bda83534833e5b9f34958200417e2615f0628829442eee715f20af85cdae2bf4f6f0736931bac2bf5e5f20afd3dbccfde476eaf2fdd87c130641ef3c1682cec1e4e09a7076693dbca8be0e6d07229c18c9ede0b0d28068387cc57a2ab925d491a3aa8bf4f6f2fd493dbcff3e0b0d280682c3ce91e4ba9333882114a51d7f9fa7b78205455720cdb315e827cc161e176b249b9e202b73f083706fb82b74ad3e098333658316c14b60e5b06ad907bc13e60bf30ff98282cf05a599f86258332c3f960a8b059d94f3cb2ad419f84e69807c803e429f041b837dcad3f098320f78f50cf05a0b3b0bc38251c1e4e09a7070b9c59a853f4137384f85cdc1306690320f79e0b41676178704a383c9c134e0e173e8f5c27e10020bf127b792c7c18a20a510728822041412) (ReplayFast.packedGroup 6 0x9491922683a6c13e60b0b0495831ac122a09a30bc8b4e04aa7e08e52b878a7b418f20a110bd7642477622ff110421828fc1bfe4ceeff88e7c44119e092f598867c471e2209770bfb8303c99dd8f118fffa5c4419fe0aff5bc065c470e22fb1179888298dfb818711856ba9f03f6230d3f79886ec463ffe0c61042b8255c3fae0c37049bbcc463f72d310d988c30bc99ddd311de888375c19ee09cf05ef829fc16fe40eede88c2005fc22178105d485ea410d20e57045b8353c3e9e1fcf0517bc084199e91110707823949ede0e450697ae0858842174507278293cf5720d98c888c239415dab3c1069782bcd2641fe1184728394d43c20e3d07318258c16c60cd3071b87fdc2ebe0b3f44f082afc2ffe0af35e0885e3c1d520eed0fa28353483de4f6f04c19eeb4167653cf078f82114fbf6750d2fb59c3ab78236b170722bdf841a9a08e527b7a678414da0e6d0bdfac0441852262104549e3fd07c2c7813e6183bec1676093b06538385c2f2eb420d808c23949ede5b0f2f5f9e7fc162a0b3b070b9b3241e3e750d06b7831e4165222dd06d77df8611ca4f6f05a285d141e3e0bef363382164e0ea0ef306f985fcc13e60bf30ff982e2c15560dab072591ffc75d26343067c969fb07c308e504a983c541d2a2621072e9e3fc15f60efb05fda1a041476093b065d85f8c1bc617932b6f85e5c152e540accf0d3dbc2eda690306149d3ab13c317ff047282bcc19da9101700085e3b43c3080105f8b4b8413020e6104b085d5c19ae083750508260c1daec6e1122683a6c13e60b0b06c871b86189a0b37047282bcc19da6d7f052b891341d3609f3058582ca41321d2e184728394d36c20a3d05218390c1bee0e5f071f82b7417bae0e105c783aa521c217b505ff82bcc1dda1f4506a68260c2f460c5b052d8396c1ab641ef04f982fcc3fe60a0b2ccf9eeb321c3d821065f7838611cafb61065f82ffc15e60ced0722b3d856ec2af61a35a898839ec308e50ba2823356701b7618466bae046d3a7bad059d8359c1c2e46eefdb0d3dbc2e9a0b292af566d8756c21fb765006ad879ac217b54eb0ab58410020855062a829541caa0b010540827743fba098355506758610020b8156b0c260d4141cd61840082fc411caf26105c0829441ca20e7706bba828534c21737057683aa5678269011226834ec11760a0f074d8266c16760cbb057987d14dafe52bf04f982fcc112e176760808dcac176e0aab06d58284ce6be084513e983c141b6e099906728f30b34c30e45122683a6c13e60b8b256f7c98748428ba10781a898415be40eed130d03bc100208e5062a829541caa0b010540827743fba95416a30833b42e7dd4618b9f8239575420c8f059482d3530c20e950722ae08330c34f6f3a8a85e15a0c20ccd34759b004d969d061a7b7a8184119a5b54d030c2fc43ffe4f6f05b9827942fca2ab907518887419b60ddb0bc887e4413e60a0b057082e2c1bd60f1b06a582a24a08a0c0d0564838741b9a66b0c5d0c200411caa0a1062a8395412aa0a8104ee87f7415be173f0579833b56782baa1064782fc411ca4f6f059482d352d4209e50bf2820545572d021110eae08419b60adb0fd785e441d2a174504f982fcc19de0b8b068582bd4cbca0f1104669a53415920b3b06b88359c13a228ff347f8277b2d4308e527b78391570420e95057a98e53754308e527b783aa43e8a4f0ed550c2b7c2e7e08e527b785d3585420c8f075487d149355c2a185f893dbc165208750bb587dac11d60aeb1209827cc17e61ff305058312c1d961f9b066d8332c11160e5b06158aae42f221f91063189c35d682638505708330caaca48ead050e5085be420851042b82adc81dddf21840087ffdfa420ba90bd4821a41cae08b706a787d3c139e17cf0417838bde0420ccf7590833b41a5deb21d9e0834bc11ca0af349908383c1652a820c990c23943e8a52bf5c10821141c9dfd21ce90830dc17ee40eece90c7ffd1a421fd704fb903bb1a43d52106eb833dc81ddd521840082fc5c8420c510528839441a121fb7073b8203c11020a0905078239415e6a1210536833b5df820d76d090fb8841aee9e2136bf85cdc1652f640cf10c31350f81ee218bda85d352c427cdf047285cdc1d52c680cb10c23949ede7cdf0b9b87d141d5277df044a94fecf75a35eb290599eac16764275063c85e1c128e0f2704d39cfec1b6217b1075b82edc607a084506db93fcc1ad2635eda10d115cc71e46eaca10c355daf81e421bb87903bb4843085520777108611ca0d2f05a2ae08619da9600ec10c2bb56782cbc134806a0869ede0e4520dcaf003e0434f6f0bda991bba04308e527b78205455729601066d82d1413e60c1f05e598833df83080105f893dbc18a20a5126379dbd3af830c61062b87d5d4f830a37069b933bb0f83b3c16de0839c53201dbc1847285cdc1d5272bd65e0c34ec1676089773c06cf077b820a63049b8203c1c5e0b5f069fbf70613fe4ceedee0c7ffd8882a5c1046287d5c10ee085f6ae09fe0c11c9d5c1847285e55ed8208ded2e0c394c3ffec1c1071e824f419a60e37069b87fdc181e175f057f87ee411ca17ff05799b5fd2081c1c18fffadb04146e17f7072f833fc11ca0bff057991e0ded837f0f04726db069edeef4104b9827942fca0815050a838545572221d066d83b6c13e61ff305c582f2c2fe60d9b516085d5dd281a2c18400b7d0581829cc105d485ea41b319cc1cc60ae304489a770f5a608283c99ddb4c1840082fc481de0c5105288315ca5fa0d710b9b6e30615ae47830b9f6630611ca0e95786082b5cc276173ef860f8304abaa0b3b7fa0b1e03c1830b370507b6e0381830851042ba4903fe830c61062b903bbbe831fff0febb9d03de83a6410fdcadd0418c20c5773006dd063ffee14153a0b9d0613ee57fed3a0fed0410a20ab770807ed0615eae9417ca0aad051681eb418526953bb568308e527c1834bb1683080172a08315414aa0e55053b82c04150209dd0feeb5504bd7e08e527b782d342e7e1f45064782ca4b6a9)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x47ad168067e4611ca4f6f6ac883855c7220e950754898841e1e0afb077d827ec2e9a766d051d824ec16760a6d07368305c1c8e0ea7069d85e1c1e4e6ae6f1c8c2395e3220a950ba69d9b414daad910787b9a04d5bdad91a7b7839b4173e41ef22f79e7fbab2308e554c8bc644152a174d38e983c3c1dda69033179b9a049bf5a991847283aa4e3a60f0ef8c8d53d411ca0a6d2b0f85d143e8a0b45047783c3d2a021feeef48c5ed43f7208e5046f833b415e69691078787d14e4dd96918472839150d220e9557b061a46165294913481baa44119a65fef548c200411ca0b450ba287fbc11de418d22ba85f2c10560bf3040583aac10968c910458825c43f021f69077c6324610020d71141e82b4463fd) (ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xab704a785f3c105e0e2f79886594617e21fff55288214416120c57065b827dc17ee080f79886a94617e208e5072987ffd212208c5066282b141d8a0b570fab821dc169e0c9f054f85e7c10be0c5f052f8357c16be0809070482d4c11a6de9106cf8237c15e61fb93c3b823953f221785072282114188a0f0f0ff7823bc1d520eed0ba6b9a049bf6) (ReplayFast.packedGroup 0 0x1fff4b28826a41aae))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = pos 4 ||| neg 8 ||| neg 20 ||| neg 32 ||| neg 38 ||| pos 43 ||| neg 49 ||| neg 56 ||| pos 60 ||| pos 72 ||| pos 84 ||| neg 103 ||| neg 107 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 4 ||| neg 8 ||| neg 20 ||| neg 32 ||| neg 38 ||| pos 43 ||| neg 49 ||| neg 56 ||| pos 60 ||| pos 72 ||| pos 84 ||| neg 103 ||| neg 107) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed33Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 4 ||| neg 8 ||| neg 20 ||| neg 32 ||| neg 38 ||| pos 43 ||| neg 49 ||| neg 56 ||| pos 60 ||| pos 72 ||| pos 84 ||| neg 103 ||| neg 107)) (b4 : f 4 = false) (b8 : f 8 = true) (b20 : f 20 = true) (b32 : f 32 = true) (b38 : f 38 = true) (b43 : f 43 = false) (b49 : f 49 = true) (b56 : f 56 = true) (b60 : f 60 = false) (b72 : f 72 = false) (b84 : f 84 = false) (b103 : f 103 = true) (b107 : f 107 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [8, 17, 41, 65, 77, 86, 99, 113, 120, 144, 168, 207, 215] := by
    by_contra hno
    have : (pos 4 ||| neg 8 ||| neg 20 ||| neg 32 ||| neg 38 ||| pos 43 ||| neg 49 ||| neg 56 ||| pos 60 ||| pos 72 ||| pos 84 ||| neg 103 ||| neg 107).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 8 : Nat) ||| 2 ^ 17 ||| 2 ^ 41 ||| 2 ^ 65 ||| 2 ^ 77 ||| 2 ^ 86 ||| 2 ^ 99 ||| 2 ^ 113 ||| 2 ^ 120 ||| 2 ^ 144 ||| 2 ^ 168 ||| 2 ^ 207 ||| 2 ^ 215).testBit k = false
      have h8 : (2 ^ 8 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h17 : (2 ^ 17 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h41 : (2 ^ 41 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h77 : (2 ^ 77 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h86 : (2 ^ 86 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h99 : (2 ^ 99 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h120 : (2 ^ 120 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h144 : (2 ^ 144 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h168 : (2 ^ 168 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h207 : (2 ^ 207 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h215 : (2 ^ 215 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h8, h17, h41, h65, h77, h86, h99, h113, h120, h144, h168, h207, h215]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 8/2=4 by decide, show 8%2=0 by decide] at ek; simp [b4] at ek
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 41/2=20 by decide, show 41%2=1 by decide] at ek; simp [b20] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 77/2=38 by decide, show 77%2=1 by decide] at ek; simp [b38] at ek
  · rw [show 86/2=43 by decide, show 86%2=0 by decide] at ek; simp [b43] at ek
  · rw [show 99/2=49 by decide, show 99%2=1 by decide] at ek; simp [b49] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 120/2=60 by decide, show 120%2=0 by decide] at ek; simp [b60] at ek
  · rw [show 144/2=72 by decide, show 144%2=0 by decide] at ek; simp [b72] at ek
  · rw [show 168/2=84 by decide, show 168%2=0 by decide] at ek; simp [b84] at ek
  · rw [show 207/2=103 by decide, show 207%2=1 by decide] at ek; simp [b103] at ek
  · rw [show 215/2=107 by decide, show 215%2=1 by decide] at ek; simp [b107] at ek

end Packed33Bank.L2Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed33Bank.L2Proof : Packed33Bank.R3.H2 := by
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
  have b4 : CertH5.Sinz.extAssign p w 4 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (4 : Nat) = CertH5.slot 3 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (3, true, false) (by decide)).mp ⟨i, (coord (q i) 3 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b8 : CertH5.Sinz.extAssign p w 8 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b20 : CertH5.Sinz.extAssign p w 20 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (20 : Nat) = CertH5.slot 19 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b38 : CertH5.Sinz.extAssign p w 38 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (37, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b43 : CertH5.Sinz.extAssign p w 43 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (42, true, false) (by decide)).mp ⟨i, (coord (q i) 42 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b49 : CertH5.Sinz.extAssign p w 49 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (49 : Nat) = CertH5.slot 48 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (48, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 48 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b60 : CertH5.Sinz.extAssign p w 60 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (59, true, false) (by decide)).mp ⟨i, (coord (q i) 59 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b72 : CertH5.Sinz.extAssign p w 72 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (7, false, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b84 : CertH5.Sinz.extAssign p w 84 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (19, false, false) (by decide)).mp ⟨i, (coord (q i) 19 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b103 : CertH5.Sinz.extAssign p w 103 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b107 : CertH5.Sinz.extAssign p w 107 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact Packed33Bank.L2Data.block (CertH5.Sinz.extAssign p w) result b4 b8 b20 b32 b38 b43 b49 b56 b60 b72 b84 b103 b107


namespace Packed33Bank.L3Data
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
private theorem check : Replay.Compact.run s0 2 code 0 1 == pos 49 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 49) := by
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
private theorem block (f : Nat → Bool) (h : Valid f (pos 49)) (b49 : f 49 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [98] := by
    by_contra hno
    have : (pos 49).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change (2 ^ 98).testBit k = false
      exact Nat.testBit_two_pow_of_ne (by omega)
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl
  · rw [show 98/2=49 by decide, show 98%2=0 by decide] at ek; simp [b49] at ek

end Packed33Bank.L3Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed33Bank.L3Proof : Packed33Bank.R1.H2 := by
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
  have b49 : CertH5.Sinz.extAssign p w 49 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (49 : Nat) = CertH5.slot 48 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (48, true, false) (by decide)).mp ⟨i, (coord (q i) 48 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  exact Packed33Bank.L3Data.block (CertH5.Sinz.extAssign p w) result b49


namespace Packed33Bank.L4Data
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

end Packed33Bank.L4Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed33Bank.L4Proof : Packed33Bank.R0.H2 := by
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
  have result := Packed33Bank.L4Data.last (CertH5.Sinz.extAssign p w) (Packed33Bank.L4Data.link m sz extraU0 extraU1)
  have b32 : CertH5.Sinz.extAssign p w 32 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (31, true, false) (by decide)).mp ⟨i, (coord (q i) 31 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  exact Packed33Bank.L4Data.block (CertH5.Sinz.extAssign p w) result b32


theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 :=
  (Packed33Bank.R0.main (Packed33Bank.R1.main (Packed33Bank.R2.main Packed33Bank.L0Proof (Packed33Bank.R3.main Packed33Bank.L1Proof Packed33Bank.L2Proof)) Packed33Bank.L3Proof) Packed33Bank.L4Proof)
