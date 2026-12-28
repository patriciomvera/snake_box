import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
  (∀ z ∈ ([(48,true,true),(45,false,false),(54,true,true),(44,true,false),(38,true,true),(31,false,true),(31,true,true),(55,true,true),(19,true,false),(19,false,false),(38,false,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
  (∀ z ∈ ([(48,true,false),(45,false,false),(54,true,true),(44,true,false),(38,true,true),(31,false,true),(31,true,true),(55,true,true),(19,true,false),(19,false,false),(38,false,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  (∀ z ∈ ([(12,false,true),(48,true,true),(45,false,false),(54,true,true),(44,true,false),(38,true,true),(31,false,true),(31,true,true),(55,true,true),(19,true,false),(19,false,false),(38,false,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
  (∀ z ∈ ([(12,false,false),(48,true,true),(45,false,false),(54,true,true),(44,true,false),(38,true,true),(31,false,true),(31,true,true),(55,true,true),(19,true,false),(19,false,false),(38,false,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → Packed33Bank.R0.H1 := by
  intro A B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
  by_cases en : ∃ i, q i = (fun h : Fin 6 => (12 : Nat).testBit h.val) ∧ (s i == s 0) = false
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
  (∀ z ∈ ([(0,true,true),(12,false,true),(48,true,true),(45,false,false),(54,true,true),(44,true,false),(38,true,true),(31,false,true),(31,true,true),(55,true,true),(19,true,false),(19,false,false),(38,false,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
  (∀ z ∈ ([(0,true,false),(12,false,true),(48,true,true),(45,false,false),(54,true,true),(44,true,false),(38,true,true),(31,false,true),(31,true,true),(55,true,true),(19,true,false),(19,false,false),(38,false,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → Packed33Bank.R1.H1 := by
  intro A B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
  by_cases en : ∃ i, q i = (fun h : Fin 6 => (0 : Nat).testBit h.val) ∧ (s i == s 0) = true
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
  (∀ z ∈ ([(7,true,true),(0,true,true),(12,false,true),(48,true,true),(45,false,false),(54,true,true),(44,true,false),(38,true,true),(31,false,true),(31,true,true),(55,true,true),(19,true,false),(19,false,false),(38,false,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
  (∀ z ∈ ([(7,true,false),(0,true,true),(12,false,true),(48,true,true),(45,false,false),(54,true,true),(44,true,false),(38,true,true),(31,false,true),(31,true,true),(55,true,true),(19,true,false),(19,false,false),(38,false,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → Packed33Bank.R2.H1 := by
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

end Packed33Bank.R3

namespace Packed33Bank.Shared0
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def bank : Replay.Store :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130) (leaf 1275158531)) (.fork (leaf 2348900355) (.fork (leaf 2348965891) (leaf 4496449539)))) (.fork (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9060786307) (leaf 10939850883))) (.fork (leaf 955748349207967563039883952259) (.fork (leaf 1089541) (leaf 7147429601283))))) (.fork (.fork (.fork (leaf 11545476112387) (leaf 20341569134595)) (.fork (leaf 37933755179011) (.fork (leaf 11545744547843) (leaf 20341837570051)))) (.fork (.fork (leaf 37934023614467) (.fork (leaf 20342374440963) (leaf 37934560485379))) (.fork (leaf 77524764762243) (.fork (leaf 81922811273347) (leaf 108311090339971)))))) (.fork (.fork (.fork (.fork (leaf 81923079708803) (leaf 90719172731011)) (.fork (leaf 108311358775427) (.fork (leaf 90719709601923) (leaf 108311895646339)))) (.fork (.fork (leaf 117273036364967636236304517) (.fork (leaf 1105927) (leaf 8246941245443))) (.fork (leaf 12644987756547) (.fork (leaf 21441080778755) (leaf 39033266823171))))) (.fork (.fork (.fork (leaf 12645390409731) (.fork (leaf 39033669476355) (leaf 39034206347267))) (.fork (leaf 78624276406403) (.fork (leaf 83022322917507) (leaf 91818415939715)))) (.fork (.fork (leaf 109410601984131) (.fork (leaf 83022725570691) (leaf 91818818592899))) (.fork (leaf 109411004637315) (.fork (leaf 91819355463811) (leaf 109411541508227))))))) (.fork (.fork (.fork (.fork (.fork (leaf 109412615250051) (leaf 117877573070759544562450567)) (.fork (leaf 1122313) (.fork (leaf 13745036271623) (leaf 40133315338247)))) (.fork (.fork (leaf 40133852209159) (.fork (leaf 13745036271621) (leaf 40133315338245))) (.fork (leaf 40133852209157) (.fork (leaf 40133852274697) (leaf 79791760605869319544422404))))) (.fork (.fork (.fork (leaf 84122371432583) (.fork (leaf 110511187370119) (leaf 84122371432581))) (.fork (leaf 110511187370117) (.fork (leaf 118482109776547054372307076) (leaf 118482109776551452888604806)))) (.fork (.fork (leaf 118482109776551452888604804) (.fork (leaf 14844279480323) (leaf 14844413698051))) (.fork (leaf 85221614641283) (.fork (leaf 111610833232003) (leaf 1155085)))))) (.fork (.fork (.fork (.fork (leaf 15944059559941) (leaf 24740152582149)) (.fork (leaf 42332338626565) (.fork (leaf 24740957921293) (leaf 42333143965709)))) (.fork (.fork (leaf 42334217707533) (.fork (leaf 81000834017453136196747268) (leaf 86321394720901))) (.fork (leaf 112709673787525) (.fork (leaf 95118293082253) (leaf 112710479126669))))) (.fork (.fork (.fork (leaf 95118293049477) (.fork (leaf 112710479093893) (leaf 112711552835717))) (.fork (leaf 112711552966797) (.fork (leaf 119691183116071077963448452) (leaf 1171471)))) (.fork (.fork (leaf 17043571204103) (.fork (leaf 25839664226311) (leaf 43431850270727))) (.fork (leaf 25840603766799) (.fork (leaf 43432789811215) (leaf 43433863553039)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 43432789794823) (leaf 87420906365063)) (.fork (leaf 96216999387271) (.fork (leaf 96217938927759) (leaf 96217938911367)))) (.fork (.fork (leaf 120295719821861886777966726) (.fork (leaf 120295719893927177464438922) (leaf 1187857))) (.fork (leaf 9346855575561) (.fork (leaf 82208726765350394861289480) (leaf 82209907429028706310520840))))) (.fork (.fork (.fork (leaf 82209907429036952849072140) (leaf 82209907429036952849072136)) (.fork (leaf 82209907429036952849055752) (.fork (leaf 114908697059469) (leaf 114908697043081)))) (.fork (.fork (leaf 114910844559497) (.fork (leaf 120899075936032527735685256) (leaf 120900256599719085723467912))) (.fork (leaf 120900256599719085723451528) (.fork (leaf 1204243) (leaf 14844816416771)))))) (.fork (.fork (.fork (.fork (leaf 14844950634499) (leaf 28039358603267)) (.fork (leaf 85222151577731) (.fork (leaf 85222285795459) (leaf 1220629)))) (.fork (.fork (leaf 15944596496389) (.fork (leaf 29139004497941) (leaf 46731190542357))) (.fork (leaf 29138736029701) (.fork (leaf 46730922074117) (leaf 46732801155093))))) (.fork (.fork (.fork (leaf 46732801187861) (.fork (leaf 83418980840616371454885892) (leaf 86321931657349))) (.fork (leaf 99516339658901) (.fork (leaf 117108525703317) (leaf 99516071190661)))) (.fork (.fork (leaf 117108257235077) (.fork (leaf 117110136316053) (leaf 122108149311589196837830788))) (.fork (leaf 122109330011298504329281668) (.fork (leaf 1237015) (leaf 17044108140551))))))) (.fork (.fork (.fork (.fork (.fork (leaf 30238650343447) (leaf 47830836387863)) (.fork (leaf 30238247673863) (.fork (leaf 47830433718279) (leaf 47832447000599)))) (.fork (.fork (leaf 30238650327047) (.fork (leaf 47832447049751) (leaf 87421443301511))) (.fork (leaf 100615985504407) (.fork (leaf 118208171548823) (leaf 100615582834823))))) (.fork (.fork (.fork (leaf 118207768879239) (.fork (leaf 118209782161559) (leaf 122713866717090412655427718))) (.fork (leaf 1253401) (.fork (leaf 84626873552489231146975240) (leaf 84628054144109948558278664)))) (.fork (.fork (leaf 84628054252200188107210772) (.fork (leaf 84628054252196339615170568) (leaf 84628054252200188107210760))) (.fork (leaf 84628054252200188107194376) (.fork (leaf 84122774184073) (leaf 123317222723171364021371016)))))) (.fork (.fork (.fork (.fork (leaf 123318403422882320981606548) (leaf 123318403422882320981606536)) (.fork (leaf 123318403422882320981590152) (.fork (leaf 26) (leaf 2080612379)))) (.fork (.fork (leaf 3959660571) (.fork (leaf 3959644179) (leaf 3959644171))) (.fork (leaf 698225385127853240133640929290) (.fork (leaf 10671595675) (leaf 1015176725534081272640691126410))))) (.fork (.fork (.fork (leaf 1286173) (.fork (leaf 15944730714125) (leaf 33537051025429))) (.fork (leaf 51131384569883) (.fork (leaf 85837127663781805736230924) (leaf 86322065875085)))) (.fork (.fork (leaf 103914386186389) (.fork (leaf 103914386186381) (leaf 124527476834463938610626700))) (.fork (leaf 1302559) (.fork (leaf 18144022454295) (leaf 17044242358287))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 34636696870935) (leaf 34636696870927)) (.fork (leaf 86441664369572614550765582) (.fork (leaf 87421577519247) (leaf 105014032031895)))) (.fork (.fork (leaf 122606218076311) (.fork (leaf 122606218076303) (leaf 122608365592731))) (.fork (leaf 125132013540254747425161358) (.fork (leaf 1318945) (leaf 35736342749209))))) (.fork (.fork (.fork (leaf 35736342749201) (leaf 35736342732825)) (.fork (leaf 35736342732817) (.fork (leaf 35736342700049) (leaf 123708011454623)))) (.fork (.fork (leaf 123708011454621) (.fork (leaf 123708011454617) (leaf 1335331))) (.fork (leaf 54428308889603) (.fork (leaf 54428443107331) (leaf 54428711542787)))))) (.fork (.fork (.fork (.fork (leaf 54429248413699) (leaf 124805778268291)) (.fork (leaf 124806046703747) (.fork (leaf 124806583574659) (leaf 1351717)))) (.fork (.fork (leaf 55528894341157) (.fork (leaf 55528894275589) (leaf 88255274378863047984037892))) (.fork (leaf 88255274414891845003001860) (.fork (leaf 126945623549545180858433668) (leaf 126945623585573977877397636))))) (.fork (.fork (.fork (leaf 88859811084653856798556166) (.fork (leaf 100617059360903) (leaf 127005338427527))) (.fork (leaf 127005875298439) (.fork (leaf 127550160255335989672951942) (leaf 127550160291364786691915910)))) (.fork (.fork (leaf 90068884532267569981440010) (.fork (leaf 128759233702948603344208010) (leaf 128759233702949702855835786))) (.fork (leaf 59927477723149) (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620))))))) (.fork (.fork (.fork (.fork (.fork (leaf 90673421184014633310388236) (leaf 90673421238059478307651596)) (.fork (leaf 90673421238059478307602444) (.fork (leaf 130303739076749) (leaf 129361999467265690067828876)))) (.fork (.fork (leaf 129363770354696766184784012) (.fork (leaf 129363770408741611182047372) (leaf 129363770408741611181998220))) (.fork (leaf 1433647) (.fork (leaf 61027123585067) (leaf 61026049810447))))) (.fork (.fork (.fork (leaf 61027123585039) (.fork (leaf 131404458745999) (leaf 129966536164050399005032590))) (.fork (leaf 129968307114532419996565670) (.fork (leaf 129968307051481475121987726) (leaf 129968307114532419996565646)))) (.fork (.fork (leaf 129968307114532419996532878) (.fork (leaf 1450033) (leaf 62126769446959))) (.fork (leaf 62126769446957) (.fork (leaf 62126769446929) (leaf 106114751783085)))))) (.fork (.fork (.fork (.fork (leaf 92487031319405306755432466) (leaf 92487031319406406267060242)) (.fork (leaf 131177380490087439629828242) (.fork (leaf 131177380490088539141456018) (leaf 93089501971846011145191444)))) (.fork (.fork (leaf 93091568025198314593337380) (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436))) (.fork (leaf 93091568025198314593222676) (.fork (leaf 134702859460757) (leaf 131779851142528144019587220))))) (.fork (.fork (.fork (leaf 131781917195880447467733140) (.fork (leaf 131781917195880447467618452) (leaf 1499191))) (.fork (leaf 34638307680279) (.fork (leaf 65425170161715) (leaf 65425170161687)))) (.fork (.fork (leaf 93696104730989123407855654) (.fork (leaf 93696104730989123407855638) (leaf 93696104703966975552176150))) (.fork (leaf 93696104730989123407757334) (.fork (leaf 93696104730988573316399126) (leaf 135802505322663)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430)) (.fork (leaf 132386453901671256282251414) (.fork (leaf 132386453874649108426571926) (leaf 132386453901671256282153110)))) (.fork (.fork (leaf 1515577) (.fork (leaf 35737953558581) (leaf 35737953558553))) (.fork (leaf 66524816023607) (.fork (leaf 35737953542169) (leaf 66524816023605))))) (.fork (.fork (.fork (leaf 66524816023577) (leaf 106115288719513)) (.fork (leaf 136902151184567) (.fork (leaf 106115288703129) (leaf 136902151184565)))) (.fork (.fork (leaf 136902151184537) (.fork (leaf 1531963) (leaf 67624059232283))) (.fork (leaf 67624193450011) (.fork (leaf 67623924949019) (leaf 67623924883483)))))) (.fork (.fork (.fork (.fork (leaf 1548349) (leaf 35738221977645)) (.fork (leaf 35738221977629) (.fork (leaf 68723839311925) (leaf 35738221912093)))) (.fork (.fork (leaf 68723839311917) (.fork (leaf 95509714816837451367415836) (leaf 106115557138605))) (.fork (leaf 106115557138589) (.fork (leaf 139101174472885) (leaf 106115557073053))))) (.fork (.fork (.fork (leaf 139101174472877) (.fork (leaf 139101174472861) (leaf 134200063987519584241811612))) (.fork (leaf 1564735) (.fork (leaf 35738356211743) (leaf 69823350956087)))) (.fork (.fork (leaf 35738356146207) (.fork (leaf 69823350956079) (leaf 69823350956063))) (.fork (leaf 96114251522628260181950494) (.fork (leaf 106115691372719) (leaf 106115691372703))))))) (.fork (.fork (.fork (.fork (.fork (leaf 140200686117047) (leaf 106115691307167)) (.fork (leaf 140200686117039) (.fork (leaf 140200686117023) (leaf 134804600693310393056346270)))) (.fork (.fork (leaf 4362592317) (.fork (leaf 4362592313) (leaf 4362592289))) (.fork (leaf 8657575999) (.fork (leaf 4362575929) (leaf 4362575921))))) (.fork (.fork (.fork (leaf 4362575905) (.fork (leaf 8657575997) (leaf 4362543153))) (.fork (leaf 4362543137) (.fork (leaf 8657575993) (leaf 8657575985)))) (.fork (.fork (leaf 8657575969) (.fork (leaf 792320313167227029817276104736) (leaf 12953575613))) (.fork (leaf 12953575609) (.fork (leaf 17248559295) (leaf 17248559293)))))) (.fork (.fork (.fork (.fork (leaf 12953526449) (leaf 12953526433)) (.fork (leaf 17248559289) (.fork (leaf 12953460897) (leaf 17248559281)))) (.fork (.fork (leaf 17248559265) (.fork (leaf 1109271653573455062324326301856) (leaf 1597507))) (.fork (leaf 54430456635395) (.fork (leaf 54430590853123) (leaf 54430859288579))))) (.fork (.fork (.fork (leaf 54431396159491) (.fork (leaf 124807791796355) (leaf 124807926014083))) (.fork (leaf 46734412161093) (.fork (leaf 42336097181701) (leaf 55531042054213)))) (.fork (.fork (leaf 46734143692805) (.fork (leaf 55530236715013) (leaf 55531042086981))) (.fork (leaf 46734412128261) (.fork (leaf 97926681115943859833552900) (leaf 117111747322053)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 125907840344261) (leaf 112713432342661)) (.fork (leaf 125908377215173) (.fork (leaf 117111478853765) (leaf 125908377247941)))) (.fork (.fork (leaf 117111747289221) (.fork (leaf 136617030250594996665729156) (leaf 136617030286623793684693124))) (.fork (leaf 136617030286625992707948676) (.fork (leaf 47834058006599) (leaf 56630151028807))))) (.fork (.fork (.fork (leaf 43435608825863) (leaf 56630687899719)) (.fork (leaf 47833655336967) (.fork (leaf 56629748359175) (leaf 127008023060679)))) (.fork (.fork (leaf 118210990497927) (.fork (leaf 127007083520135) (leaf 127008023044231))) (.fork (leaf 137221566956385805480247430) (.fork (leaf 137221566992417901034094726) (leaf 1646665)))))) (.fork (.fork (.fork (.fork (leaf 40136939708425) (leaf 99135754527527676485877828)) (.fork (leaf 99135754527527676485877768) (.fork (leaf 99135754527527676485861384) (leaf 114912455598217)))) (.fork (.fork (leaf 128107132035209) (.fork (leaf 137826103698209809360273604) (leaf 137825513366366805143617672))) (.fork (leaf 137826103698205960868233352) (.fork (leaf 137826103698209809360273544) (leaf 137826103698209809360257160))))) (.fork (.fork (.fork (leaf 99740291233316286277107722) (.fork (leaf 138430640403999518663131274) (leaf 1679437))) (.fork (leaf 51132727140421) (.fork (leaf 59929625468997) (leaf 59928551661581)))) (.fork (.fork (leaf 59929625468941) (.fork (leaf 100344827885064449117683724) (leaf 100344827939109294114897932))) (.fork (leaf 114912724033677) (.fork (leaf 130306155323533) (leaf 130305886822541))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139035177109791426989342916) (leaf 139034586759936223286427788)) (.fork (leaf 139035177109791426989342860) (.fork (leaf 139035177109789777520525452) (leaf 61028197556239)))) (.fork (.fork (leaf 61028197523471) (.fork (leaf 100948774286038799349235726) (leaf 1712209))) (.fork (leaf 62127843434573) (.fork (leaf 62127843434569) (leaf 62127843434513))))) (.fork (.fork (.fork (leaf 62127843418185) (.fork (leaf 62127843418129) (leaf 62127843385361))) (.fork (leaf 123709085556937) (.fork (leaf 114912724066449) (leaf 123709085556881)))) (.fork (.fork (leaf 123709085524113) (.fork (leaf 140244250521373594172883144) (leaf 140244250453817950360633488))) (.fork (leaf 140244250521373594172883088) (.fork (leaf 140244250521373594172850320) (leaf 102158438020455122562727954)))))) (.fork (.fork (.fork (.fork (leaf 140848787191137255437123730) (leaf 140848787191138354948751506)) (.fork (leaf 1744981) (.fork (leaf 102762974726248130400632852) (leaf 102762974708232082422267924)))) (.fork (.fork (leaf 102762974726246480931749908) (.fork (leaf 102762974726248130400518164) (leaf 134704470319253))) (.fork (leaf 141453323896930263275028676) (.fork (leaf 141452438435198677238186132) (leaf 141453323896930263275028628))))) (.fork (.fork (.fork (leaf 141453323878914215296663700) (.fork (leaf 141453323896930263274913940) (leaf 1761367))) (.fork (leaf 103366625961301253300994070) (.fork (leaf 103367511405016791359471638) (leaf 103367511432038939215052822)))) (.fork (.fork (leaf 103367511432038389123694614) (.fork (leaf 122609976631495) (leaf 135804653068499))) (.fork (leaf 122609976631447) (.fork (leaf 135804116164759) (leaf 135804653068487)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 122609976533143) (leaf 135804653068439)) (.fork (leaf 142057860602721072089546950) (.fork (leaf 142056975131983386175389846) (leaf 142057860602721072089546902)))) (.fork (.fork (leaf 142057860575698924233867414) (.fork (leaf 142057860602721072089448598) (leaf 1777753))) (.fork (leaf 48934106603593) (.fork (leaf 66526426882133) (leaf 48934106603545))))) (.fork (.fork (.fork (leaf 66526426882121) (leaf 66526426882073)) (.fork (leaf 66526426865737) (.fork (leaf 66526426865689) (leaf 66526426767385)))) (.fork (.fork (leaf 103972048137830297584173128) (.fork (leaf 103971162662587912732344344) (leaf 103972048137830297584173080))) (.fork (leaf 103972048137830297584074776) (.fork (leaf 103972048137830297449857048) (leaf 123709622509781)))))) (.fork (.fork (.fork (.fork (leaf 123709622509769) (leaf 136904298930391)) (.fork (leaf 123709622509721) (.fork (leaf 123709622493385) (leaf 136904298930389)))) (.fork (.fork (leaf 123709622493337) (.fork (leaf 136904298930377) (leaf 123709622395033))) (.fork (leaf 136904298930329) (.fork (leaf 138003676356763) (leaf 138003407790235))))) (.fork (.fork (.fork (leaf 68725718556749) (.fork (leaf 51132995575837) (leaf 68725718491165))) (.fork (leaf 105181121531399715726917660) (.fork (leaf 1826911) (leaf 52232641437727)))) (.fork (.fork (leaf 140202833862871) (.fork (leaf 123710025162911) (leaf 140202833862815))) (.fork (leaf 144474900589715786290544798) (.fork (leaf 144476007398866557538517150) (leaf 144476007394360208863641758))))))) (.fork (.fork (.fork (.fork (.fork (leaf 145080544100153216969933008) (leaf 145079400388508748315492512)) (.fork (leaf 145080544100153216969932960) (.fork (leaf 145080544100153216701431968) (leaf 145080544100152117189804192)))) (.fork (.fork (leaf 226) (.fork (leaf 6913040483) (leaf 7718330435))) (.fork (leaf 7718330403) (.fork (leaf 6644326435) (leaf 876496006111077417330701516834))))) (.fork (.fork (.fork (leaf 15504023779) (.fork (leaf 15772459235) (leaf 15772442819))) (.fork (leaf 15772442787) (.fork (leaf 16309313699) (leaf 1193447346517305449837751713954)))) (.fork (.fork (leaf 1876069) (.fork (leaf 59930430972003) (leaf 64328477483107))) (.fork (leaf 57731139264549) (.fork (leaf 64328745918563) (leaf 59930162520133)))))) (.fork (.fork (.fork (.fork (leaf 64328209031237) (leaf 64328209031205)) (.fork (leaf 55531981545509) (.fork (leaf 107598678076773038304034852) (leaf 130307766132963)))) (.fork (.fork (leaf 134705812644067) (.fork (leaf 128108474425541) (leaf 128108474425509))) (.fork (leaf 134706081079523) (.fork (leaf 130307497681093) (leaf 130307497681061))))) (.fork (.fork (.fork (leaf 134705544192197) (.fork (leaf 134705544192165) (leaf 1892455))) (.fork (leaf 61029942616163) (.fork (leaf 57731273482279) (leaf 65428391780451)))) (.fork (.fork (leaf 61029808365639) (.fork (leaf 61029808365607) (leaf 65427854876743))) (.fork (leaf 131407277777123) (.fork (leaf 135805324288227) (leaf 128108608643271))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108608643239) (leaf 135805726941411)) (.fork (leaf 131407143526567) (.fork (leaf 135805190037703) (leaf 135805190037671)))) (.fork (.fork (leaf 146893563953245979992965286) (.fork (leaf 1908841) (leaf 66528037642343))) (.fork (leaf 62129454243913) (.fork (leaf 66528037642341) (leaf 62129454227529))))) (.fork (.fork (.fork (leaf 66528037642313) (leaf 108807751456828358694338600)) (.fork (leaf 136904835915977) (.fork (leaf 136904835899593) (leaf 147497805479605312215908520)))) (.fork (.fork (leaf 147498100659037338227769512) (.fork (leaf 1925227) (leaf 67627415068771))) (.fork (leaf 67627146567723) (.fork (leaf 138004616012003) (leaf 138004750229731)))))) (.fork (.fork (.fork (.fork (leaf 138004481728715) (leaf 138004481728683)) (.fork (leaf 1941613) (.fork (leaf 68727060930661) (leaf 62129722662989)))) (.fork (.fork (leaf 62129722662957) (.fork (leaf 68727060930637) (leaf 68727060930605))) (.fork (leaf 62129722466349) (.fork (leaf 110016824868412175078228012) (leaf 139104127590605))))) (.fork (.fork (.fork (leaf 139104127393965) (.fork (leaf 148707174052606756505026764) (leaf 148707174052606756505026732))) (.fork (leaf 148706731317236538923385004) (.fork (leaf 1957999) (leaf 69826572574823)))) (.fork (.fork (leaf 62129856897103) (.fork (leaf 62129856897071) (leaf 69826572574799))) (.fork (leaf 69826572574767) (.fork (leaf 62129856700463) (leaf 140203773452463))))))) (.fork (.fork (.fork (.fork (.fork (leaf 149311710749391465442230478) (leaf 149311710749391465442033838)) (.fork (leaf 1974385) (.fork (leaf 70926084153425) (leaf 111225898279994892218925104)))) (.fork (.fork (leaf 67627817787491) (.fork (leaf 67627952005219) (leaf 67627683438675))) (.fork (leaf 67627683438643) (.fork (leaf 138005152948451) (leaf 138005287166179))))) (.fork (.fork (.fork (leaf 138005018599635) (.fork (leaf 138005018599603) (leaf 2007157))) (.fork (leaf 68727597867109) (.fork (leaf 68727597867093) (leaf 68727597867061)))) (.fork (.fork (leaf 66528306045013) (.fork (leaf 66528306044981) (leaf 66528305913909))) (.fork (leaf 68727329300565) (.fork (leaf 68727329169461) (leaf 64328208916533)))))) (.fork (.fork (.fork (.fork (leaf 112434676557187077582389332) (leaf 112434676543674628493180980)) (.fork (leaf 139104933028069) (.fork (leaf 139104933028053) (leaf 139104933028021)))) (.fork (.fork (leaf 136905641205973) (.fork (leaf 136905641205941) (leaf 136905641074869))) (.fork (leaf 139104664461525) (.fork (leaf 139104664461493) (leaf 139104664330421))))) (.fork (.fork (.fork (leaf 151125025727869210456785076) (.fork (leaf 151124878140404171691163828) (leaf 151125025714356761367576756))) (.fork (leaf 2023543) (.fork (leaf 69827109511271) (leaf 69827109511255)))) (.fork (.fork (leaf 69827109511223) (.fork (leaf 66528440279127) (leaf 66528440279095))) (.fork (leaf 66528440148023) (.fork (leaf 69826975162423) (leaf 69826975031351)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 65427854778423) (leaf 113039213253971786519593046)) (.fork (leaf 113039213253971786519593014) (.fork (leaf 113039213249465437307715638) (leaf 140204444672231)))) (.fork (.fork (leaf 140204444672215) (.fork (leaf 140204444672183) (leaf 136905775440087))) (.fork (leaf 136905775440055) (.fork (leaf 136905775308983) (leaf 135805189939383))))) (.fork (.fork (.fork (leaf 151729562424653919393988822) (leaf 151729562424653919393988790)) (.fork (leaf 151729562420147570182111414) (.fork (leaf 2039929) (leaf 66528440295513)))) (.fork (.fork (leaf 113643749955258445950943320) (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216))) (.fork (leaf 113643491687329514818043960) (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072)))))) (.fork (.fork (.fork (.fork (leaf 152334099125940578825207992) (leaf 152334099125940578019901624)) (.fork (leaf 152334099125939478508273848) (.fork (leaf 122) (leaf 250)))) (.fork (.fork (leaf 8523849851) (.fork (leaf 8389615731) (leaf 8255332459))) (.fork (leaf 8255332411) (.fork (leaf 8255266875) (leaf 935920755438411884356153589818))))) (.fork (.fork (.fork (leaf 17114833147) (.fork (leaf 16980599019) (leaf 16846250203))) (.fork (leaf 1252872095844639916863203786938) (.fork (leaf 2072701) (leaf 68727732084845)))) (.fork (.fork (leaf 68727732084829) (.fork (leaf 68727732019293) (leaf 68727732019261))) (.fork (leaf 114852675792886373586534460) (.fork (leaf 139105067245805) (leaf 139105067245757))))))) (.fork (.fork (.fork (.fork (.fork (leaf 153543024963568506460930236) (leaf 2089087)) (.fork (leaf 69827243729007) (.fork (leaf 69827243728991) (leaf 69827243728959)))) (.fork (.fork (leaf 69827243663455) (.fork (leaf 140204578889967) (leaf 140204578889951))) (.fork (leaf 140204578889919) (.fork (leaf 140204578824415) (leaf 140204578693311))))) (.fork (.fork (.fork (leaf 154147487882384119948886206) (.fork (leaf 2105473) (leaf 70927023743041))) (.fork (leaf 70926889525313) (.fork (leaf 70926621089857) (leaf 141304358772929)))) (.fork (.fork (leaf 141304224555201) (.fork (leaf 141303956119745) (leaf 4210947))) (.fork (leaf 4235779) (.fork (leaf 4243715) (leaf 4268551)))))) (.fork (.fork (.fork (.fork (leaf 4276483) (leaf 4301323)) (.fork (leaf 4309251) (.fork (leaf 4334095) (leaf 4342019)))) (.fork (.fork (leaf 4366867) (.fork (leaf 4227337) (leaf 4227341))) (.fork (leaf 4243725) (.fork (leaf 4227345) (leaf 4260113))))) (.fork (.fork (.fork (leaf 4292881) (.fork (leaf 4309265) (leaf 4342033))) (.fork (leaf 4227349) (.fork (leaf 4227353) (leaf 4260121)))) (.fork (.fork (leaf 4276505) (.fork (leaf 4325657) (leaf 4342041))) (.fork (leaf 4210971) (.fork (leaf 4292891) (leaf 4325659))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4342043) (leaf 4227357)) (.fork (leaf 4243741) (.fork (leaf 4210975) (leaf 4260127)))) (.fork (.fork (leaf 4227365) (.fork (leaf 4243749) (leaf 4260135))) (.fork (leaf 4276519) (.fork (leaf 4210987) (leaf 4292907))))) (.fork (.fork (.fork (leaf 4309291) (leaf 4227373)) (.fork (leaf 4243757) (.fork (leaf 4358445) (leaf 4276531)))) (.fork (.fork (leaf 4325683) (.fork (leaf 4227381) (leaf 4243765))) (.fork (leaf 4276533) (.fork (leaf 4358453) (leaf 4210999)))))) (.fork (.fork (.fork (.fork (leaf 4260151) (leaf 4276535)) (.fork (leaf 4243773) (.fork (leaf 4211007) (leaf 4227393)))) (.fork (.fork (leaf 4292929) (.fork (leaf 4325697) (leaf 4227397))) (.fork (leaf 4243781) (.fork (leaf 4227401) (leaf 4260169))))) (.fork (.fork (.fork (leaf 4276553) (.fork (leaf 4309321) (leaf 4292939))) (.fork (leaf 4227405) (.fork (leaf 4243789) (leaf 4342093)))) (.fork (.fork (leaf 4260175) (.fork (leaf 4325715) (leaf 4227413))) (.fork (leaf 4243797) (.fork (leaf 4342101) (leaf 4211031))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4260183) (leaf 4227417)) (.fork (leaf 4276569) (.fork (leaf 4342105) (leaf 4243805)))) (.fork (.fork (leaf 4292957) (.fork (leaf 4211043) (leaf 4243811))) (.fork (leaf 4276579) (.fork (leaf 4309347) (leaf 4358499))))) (.fork (.fork (.fork (leaf 4227429) (.fork (leaf 4243813) (leaf 4227433))) (.fork (leaf 4276585) (.fork (leaf 4243821) (leaf 4227441)))) (.fork (.fork (leaf 4260209) (.fork (leaf 4292977) (leaf 4309361))) (.fork (leaf 4358513) (.fork (leaf 4227445) (leaf 4243829)))))) (.fork (.fork (.fork (.fork (leaf 4211063) (leaf 4260215)) (.fork (leaf 4227449) (.fork (leaf 4260217) (leaf 4276601)))) (.fork (.fork (leaf 4325753) (.fork (leaf 4358521) (leaf 4211067))) (.fork (leaf 4243835) (.fork (leaf 4292987) (leaf 4325755))))) (.fork (.fork (.fork (leaf 4358523) (.fork (leaf 4227453) (leaf 4243837))) (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451)))) (.fork (.fork (leaf 4465183) (.fork (leaf 4473219) (leaf 4497955))) (.fork (leaf 4505987) (.fork (leaf 4530727) (leaf 4538755)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4563499) (leaf 4440453)) (.fork (leaf 4407687) (.fork (leaf 4424073) (leaf 4473225)))) (.fork (.fork (leaf 4424077) (.fork (leaf 4440461) (leaf 4407695))) (.fork (leaf 4456847) (.fork (leaf 4424081) (leaf 4489617))))) (.fork (.fork (.fork (leaf 4506001) (leaf 4424085)) (.fork (leaf 4473237) (.fork (leaf 4407703) (leaf 4456855)))) (.fork (.fork (leaf 4473239) (.fork (leaf 4424089) (leaf 4456857))) (.fork (leaf 4473241) (.fork (leaf 4522393) (leaf 4538777)))))) (.fork (.fork (.fork (.fork (leaf 4407707) (leaf 4440475)) (.fork (leaf 4489627) (.fork (leaf 4522395) (leaf 4538779)))) (.fork (.fork (leaf 4424093) (.fork (leaf 4440477) (leaf 4489629))) (.fork (leaf 4407711) (.fork (leaf 4456863) (leaf 4489631))))) (.fork (.fork (.fork (leaf 4424101) (.fork (leaf 4440485) (leaf 4473253))) (.fork (leaf 4407719) (.fork (leaf 4456871) (leaf 4473255)))) (.fork (.fork (leaf 4407723) (.fork (leaf 4489643) (leaf 4506027))) (.fork (leaf 4424109) (.fork (leaf 4440493) (leaf 4407727))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4456879) (leaf 4489647)) (.fork (leaf 4407731) (.fork (leaf 4473267) (leaf 4522419)))) (.fork (.fork (leaf 4440501) (.fork (leaf 4407735) (leaf 4456887))) (.fork (leaf 4473271) (.fork (leaf 4424125) (leaf 4440509))))) (.fork (.fork (.fork (leaf 4407743) (.fork (leaf 4424129) (leaf 4456897))) (.fork (leaf 4489665) (.fork (leaf 4555201) (leaf 4424133)))) (.fork (.fork (leaf 4440517) (.fork (leaf 4473285) (leaf 4407751))) (.fork (leaf 4456903) (.fork (leaf 4473287) (leaf 4424137)))))) (.fork (.fork (.fork (.fork (leaf 4473289) (leaf 4506057)) (.fork (leaf 4407755) (.fork (leaf 4489675) (leaf 4506059)))) (.fork (.fork (leaf 4424141) (.fork (leaf 4440525) (leaf 4424145))) (.fork (leaf 4489681) (.fork (leaf 4506065) (leaf 4407763))))) (.fork (.fork (.fork (leaf 4473299) (.fork (leaf 4522451) (leaf 4424149))) (.fork (leaf 4440533) (.fork (leaf 4473301) (leaf 4407767)))) (.fork (.fork (leaf 4456919) (.fork (leaf 4473303) (leaf 4407775))) (.fork (leaf 4456927) (.fork (leaf 4489695) (leaf 4424161))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4456929) (leaf 4489697)) (.fork (leaf 4522465) (.fork (leaf 4538849) (leaf 4407779)))) (.fork (.fork (leaf 4440547) (.fork (leaf 4473315) (leaf 4555235))) (.fork (leaf 4407783) (.fork (leaf 4424169) (leaf 4506089))))) (.fork (.fork (.fork (leaf 4424173) (leaf 4440557)) (.fork (leaf 4407791) (.fork (leaf 4456943) (leaf 4489711)))) (.fork (.fork (leaf 4424181) (.fork (leaf 4440565) (leaf 4473333))) (.fork (leaf 4407799) (.fork (leaf 4456951) (leaf 4473335)))))) (.fork (.fork (.fork (.fork (leaf 4424185) (leaf 4456953)) (.fork (leaf 4473337) (.fork (leaf 4555257) (leaf 4407803)))) (.fork (.fork (leaf 4440571) (.fork (leaf 4489723) (leaf 4555259))) (.fork (leaf 4424189) (.fork (leaf 4440573) (leaf 4489725))))) (.fork (.fork (.fork (leaf 4407807) (.fork (leaf 4456959) (leaf 4489727))) (.fork (leaf 1204235) (.fork (leaf 1138707) (leaf 10200743947)))) (.fork (.fork (leaf 10201686040) (.fork (leaf 1138723) (leaf 11274616843))) (.fork (leaf 11275427880) (.fork (leaf 11677319179) (leaf 483339))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1138747) (leaf 548875)) (.fork (leaf 1597451) (.fork (leaf 1138755) (leaf 13422362635)))) (.fork (.fork (leaf 13422911560) (.fork (leaf 14227767307) (leaf 14362001419))) (.fork (leaf 1794187) (.fork (leaf 15033171979) (leaf 1925131))))) (.fork (.fork (.fork (leaf 1138795) (.fork (leaf 1925259) (leaf 942091))) (.fork (leaf 1138803) (.fork (leaf 1990795) (leaf 16643981323)))) (.fork (.fork (leaf 10200743955) (.fork (leaf 10201751576) (leaf 1204259))) (.fork (leaf 11274616851) (.fork (leaf 11275493416) (leaf 11543085075)))))) (.fork (.fork (.fork (.fork (leaf 11677319187) (leaf 12080021523)) (.fork (leaf 12214255635) (.fork (leaf 483347) (leaf 1531923)))) (.fork (.fork (leaf 548883) (.fork (leaf 13422362643) (leaf 13422977096))) (.fork (leaf 13690830867) (.fork (leaf 13691412556) (leaf 14227767315))))) (.fork (.fork (.fork (leaf 14362001427) (.fork (leaf 1794067) (leaf 1794195))) (.fork (leaf 15033171987) (.fork (leaf 876563) (leaf 1925139)))) (.fork (.fork (leaf 942099) (.fork (leaf 1990675) (leaf 16643981331))) (.fork (leaf 10939990040) (.fork (leaf 92369177608216) (leaf 10201030680)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12550602776) (leaf 13087473688)) (.fork (leaf 109961363914776) (.fork (leaf 112160387203096) (leaf 116558433779736)))) (.fork (.fork (leaf 14698086424) (.fork (leaf 15771828248) (leaf 16308699160))) (.fork (leaf 136349643374616) (.fork (leaf 11274616867) (leaf 11275624488))))) (.fork (.fork (.fork (leaf 11543085091) (leaf 11677319203)) (.fork (leaf 11678277678) (.fork (leaf 12080021539) (leaf 12214255651)))) (.fork (.fork (leaf 12215148598) (.fork (leaf 483363) (leaf 1531939))) (.fork (leaf 1532067) (.fork (leaf 13422362659) (leaf 13690830883)))))) (.fork (.fork (.fork (.fork (leaf 14227767331) (leaf 14362001443)) (.fork (leaf 14362632278) (.fork (leaf 1794083) (leaf 1794211)))) (.fork (.fork (leaf 15033172003) (.fork (leaf 15033720928) (leaf 1925155))) (.fork (leaf 16643981347) (.fork (leaf 16644333688) (leaf 94569274638376))))) (.fork (.fork (.fork (leaf 95668786282536) (.fork (leaf 98967321215016) (leaf 100066832859176))) (.fork (leaf 11274772520) (.fork (leaf 12550733864) (leaf 11274838056)))) (.fork (.fork (leaf 13087604776) (.fork (leaf 109962437656616) (leaf 112161460944936))) (.fork (leaf 116559507521576) (.fork (leaf 117659019165736) (leaf 14698217512))))))) (.fork (.fork (.fork (.fork (.fork (leaf 123156577386536) (leaf 11275165736)) (.fork (leaf 15771959336) (.fork (leaf 11275231272) (leaf 16308830248)))) (.fork (.fork (leaf 136350717116456) (.fork (leaf 98967589650476) (leaf 100067101294636))) (.fork (leaf 11543207980) (.fork (leaf 11543273516) (leaf 109962706092076))))) (.fork (.fork (.fork (leaf 112161729380396) (.fork (leaf 116559775957036) (leaf 117659287601196))) (.fork (leaf 123156845821996) (.fork (leaf 11543601196) (leaf 11543666732)))) (.fork (.fork (leaf 136350985551916) (.fork (leaf 98967723868206) (leaf 100067235512366))) (.fork (leaf 11677425710) (.fork (leaf 11677491246) (leaf 109962840309806)))))) (.fork (.fork (.fork (.fork (leaf 112161863598126) (leaf 116559910174766)) (.fork (leaf 117659421818926) (.fork (leaf 123156980039726) (leaf 11677818926)))) (.fork (.fork (leaf 15772008494) (.fork (leaf 11677884462) (leaf 16308879406))) (.fork (leaf 136351119769646) (.fork (leaf 100067638165556) (leaf 12080078900))))) (.fork (.fork (.fork (leaf 12080144436) (.fork (leaf 109963242962996) (leaf 112162266251316))) (.fork (leaf 116560312827956) (.fork (leaf 117659824472116) (leaf 123157382692916)))) (.fork (.fork (leaf 12080472116) (.fork (leaf 12080537652) (leaf 136351522422836))) (.fork (leaf 12214296630) (.fork (leaf 12214362166) (leaf 109963377180726)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 112162400469046) (leaf 116560447045686)) (.fork (leaf 117659958689846) (.fork (leaf 123157516910646) (leaf 12214755382)))) (.fork (.fork (leaf 16308944950) (.fork (leaf 136351656640566) (leaf 548923))) (.fork (leaf 1531971) (.fork (leaf 1597627) (leaf 13422362683))))) (.fork (.fork (.fork (leaf 13423304776) (leaf 13690830907)) (.fork (leaf 14227767355) (.fork (leaf 14362001467) (leaf 1794107)))) (.fork (.fork (leaf 15033172027) (.fork (leaf 15033917536) (leaf 876603))) (.fork (leaf 1925179) (.fork (leaf 1532011) (leaf 1925307)))))) (.fork (.fork (.fork (.fork (leaf 942139) (leaf 1532019)) (.fork (leaf 1990843) (.fork (leaf 16643981371) (leaf 16644530296)))) (.fork (.fork (leaf 13422362691) (.fork (leaf 13423370312) (leaf 13690830915))) (.fork (leaf 13691805772) (.fork (leaf 14227767363) (leaf 14362001475))))) (.fork (.fork (.fork (leaf 1794115) (.fork (leaf 1794243) (leaf 15033172035))) (.fork (leaf 876611) (.fork (leaf 1925187) (leaf 1597547)))) (.fork (.fork (leaf 1925315) (.fork (leaf 942147) (leaf 1597555))) (.fork (leaf 16643981379) (.fork (leaf 16644595832) (leaf 112163608428616))))))) (.fork (.fork (.fork (.fork (.fork (leaf 116561655005256) (leaf 117661166649416)) (.fork (leaf 14698479688) (.fork (leaf 123158724870216) (leaf 13422649416)))) (.fork (.fork (leaf 15772221512) (.fork (leaf 13422714952) (leaf 16309092424))) (.fork (leaf 136352864600136) (.fork (leaf 116561923440716) (leaf 117661435084876))))) (.fork (.fork (.fork (leaf 14698512460) (.fork (leaf 123158993305676) (leaf 13691084876))) (.fork (leaf 13691150412) (.fork (leaf 16309125196) (leaf 136353133035596)))) (.fork (.fork (leaf 117661971955796) (.fork (leaf 14698578004) (leaf 123159530176596))) (.fork (leaf 14227955796) (.fork (leaf 14228021332) (leaf 136353669906516)))))) (.fork (.fork (.fork (.fork (leaf 123159664394326) (leaf 14362173526)) (.fork (leaf 14362239062) (.fork (leaf 16309207126) (leaf 136353804124246)))) (.fork (.fork (leaf 1794155) (.fork (leaf 1925339) (leaf 1794163))) (.fork (leaf 1990875) (.fork (leaf 15033262176) (leaf 15772418144))))) (.fork (.fork (.fork (leaf 15033327712) (.fork (leaf 136354475212896) (leaf 1925235))) (.fork (leaf 16643981419) (.fork (leaf 16644923512) (leaf 16643981427)))) (.fork (.fork (leaf 16644989048) (.fork (leaf 97) (leaf 469803011))) (.fork (leaf 738238467) (.fork (leaf 4496334851) (leaf 738254851)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2348867587) (leaf 4496351235)) (.fork (leaf 4496384003) (.fork (leaf 10939834499) (leaf 13087318147)))) (.fork (.fork (leaf 10939883651) (.fork (leaf 13087367299) (leaf 78582687194285503361908741))) (.fork (leaf 90718904295555) (.fork (leaf 108312969388163) (leaf 21442020302851))))) (.fork (.fork (.fork (leaf 79187223900077411688054791) (leaf 79790579942186610048679940)) (.fork (leaf 79791760605864921497911300) (.fork (leaf 110510650499207) (leaf 110510650499205)))) (.fork (.fork (leaf 110511187435657) (.fork (leaf 118482109776551452418818180) (leaf 41233498071043))) (.fork (leaf 85221748859011) (.fork (leaf 24740957888517) (leaf 42333143932933)))))) (.fork (.fork (.fork (.fork (leaf 42334217805837) (leaf 80999653353768227677749252)) (.fork (leaf 81000833945388945089052676) (.fork (leaf 95117487743109) (leaf 112711552868493)))) (.fork (.fork (leaf 119691183188135269071143044) (.fork (leaf 25840603750407) (leaf 120295719893927177397289094))) (.fork (leaf 79724190736521) (.fork (leaf 114908697059465) (leaf 114910844559501))))) (.fork (.fork (.fork (leaf 120900256527653245146988680) (.fork (leaf 120900256599719085723467916) (leaf 116008879808643))) (.fork (leaf 46732801122309) (.fork (leaf 117108525670533) (leaf 117110136348821)))) (.fork (.fork (leaf 47832446984199) (.fork (leaf 118208171532423) (leaf 31337759301653))) (.fork (leaf 48929945346057) (.fork (leaf 48929945329673) (leaf 101715094462613))))))) (.fork (.fork (.fork (.fork (.fork (leaf 123318403314792081432674440) (leaf 1946378251)) (.fork (leaf 3959676955) (.fork (leaf 12550627467) (leaf 18143888236565)))) (.fork (.fork (leaf 51129237069845) (.fork (leaf 33537051025421) (leaf 51129237069837))) (.fork (leaf 52228882915343) (.fork (leaf 105014032031887) (leaf 87046200935750735069642768))))) (.fork (.fork (.fork (leaf 106113677910169) (.fork (leaf 106113677893785) (leaf 123708011454609))) (.fork (leaf 124805644050563) (.fork (leaf 29140078338053) (leaf 88253503491431971867082756)))) (.fork (.fork (leaf 88255274414894044227608610) (.fork (leaf 125905692565637) (leaf 30239724199943))) (.fork (leaf 56628540137479) (.fork (leaf 88858040197222780681601030) (leaf 88859811120685952419553314)))))) (.fork (.fork (.fork (.fork (leaf 88859811120682653817520134) (leaf 127005875364007)) (.fork (leaf 90068884532266470469812234) (.fork (leaf 1417261) (leaf 103915460059277)))) (.fork (.fork (leaf 130303739125901) (.fork (leaf 91276186993368266130636814) (leaf 96218744414351))) (.fork (leaf 105015105904783) (.fork (leaf 131403384971407) (leaf 106114751783057))))) (.fork (.fork (.fork (leaf 106114751766673) (.fork (leaf 1482805) (leaf 33538661834773))) (.fork (leaf 64325524299827) (.fork (leaf 64324987412501) (leaf 131781917195880447467733156)))) (.fork (.fork (leaf 30239992635415) (.fork (leaf 65424633258007) (leaf 65424633159703))) (.fork (leaf 93694038668630720082395158) (.fork (leaf 135802505322647) (leaf 106115288719541))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723839311901) (leaf 35738356211759)) (.fork (leaf 4362592305) (.fork (leaf 4362477601) (leaf 12953575601)))) (.fork (.fork (leaf 12953559225) (.fork (leaf 12953559217) (leaf 124808194449539))) (.fork (leaf 124808731320451) (.fork (leaf 1613893) (leaf 55530505183301))))) (.fork (.fork (.fork (leaf 97926090784102505085681668) (leaf 125907571875973)) (.fork (leaf 125908377182341) (.fork (leaf 136617030286625992909299906) (leaf 48933166964805)))) (.fork (.fork (leaf 48933166964745) (.fork (leaf 57729259986953) (leaf 57730333745221))) (.fork (leaf 48933166948361) (.fork (leaf 57730333810761) (leaf 57730333745161)))))) (.fork (.fork (.fork (.fork (leaf 99135164195684672269221896) (leaf 99135754491495030974873608)) (.fork (leaf 99135754527523827993837576) (.fork (leaf 51132458688581) (leaf 51132458639373)))) (.fork (.fork (leaf 100344827939109294114947140) (.fork (leaf 100344827939109294114947084) (leaf 139035177109791426989293708))) (.fork (leaf 61028197556295) (.fork (leaf 61029271330891) (leaf 102158438020456222074355730))))) (.fork (.fork (.fork (leaf 46734814781461) (.fork (leaf 64327672078421) (leaf 64327135043605))) (.fork (leaf 102762089264516544363790356) (.fork (leaf 119311307415701) (leaf 134704470204565)))) (.fork (.fork (leaf 47834326425623) (.fork (leaf 65426781003799) (leaf 103367511432038939215151174))) (.fork (leaf 48934106505241) (.fork (leaf 48933972287513) (leaf 138003407855771))))))) (.fork (.fork (.fork (.fork (.fork (leaf 68725718556701) (leaf 105180088500219139439820828)) (.fork (leaf 105181121531399715726983196) (.fork (leaf 69825364418639) (leaf 69825364353055)))) (.fork (.fork (leaf 105785658228184424664186910) (.fork (leaf 141302345441489) (leaf 145080544100153216969867424))) (.fork (leaf 7181475939) (.fork (leaf 7718346851) (leaf 6778806339))))) (.fork (.fork (.fork (leaf 6778806307) (.fork (leaf 6913024067) (leaf 15369789635))) (.fork (leaf 15772475619) (.fork (leaf 15504007363) (leaf 15504007331)))) (.fork (.fork (leaf 59930162520101) (.fork (leaf 65427854876711) (leaf 147498100659037338362216616))) (.fork (leaf 139104127590573) (.fork (leaf 130307497500845) (leaf 62129856946281)))))) (.fork (.fork (.fork (.fork (leaf 70926084202605) (leaf 62129856946225)) (.fork (leaf 62129856913457) (.fork (leaf 62129722499121) (leaf 68727329300533)))) (.fork (.fork (leaf 112434676557187077582389300) (.fork (leaf 66528440393833) (leaf 66528306077785))) (.fork (leaf 136905775554793) (.fork (leaf 136905775554745) (leaf 136905641238713))))) (.fork (.fork (.fork (leaf 152334099125940578825339096) (.fork (leaf 16980599003) (leaf 16980598971))) (.fork (leaf 16846250171) (.fork (leaf 68727732084797) (leaf 139105067180221)))) (.fork (.fork (leaf 69827243663423) (.fork (leaf 141304358969537) (leaf 141304224751809))) (.fork (leaf 4227333) (.fork (leaf 4243717) (leaf 4260103)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4276489) (leaf 4309257)) (.fork (leaf 4243733) (.fork (leaf 4227361) (leaf 4292897)))) (.fork (.fork (leaf 4210983) (.fork (leaf 4260143) (leaf 4210995))) (.fork (leaf 4325685) (.fork (leaf 4292941) (leaf 4211027))))) (.fork (.fork (.fork (leaf 4276563) (leaf 4227421)) (.fork (leaf 4260191) (.fork (leaf 4276581) (leaf 4309349)))) (.fork (.fork (leaf 4456839) (.fork (leaf 4456849) (leaf 4522397))) (.fork (leaf 4489645) (.fork (leaf 4506029) (leaf 4506031)))))) (.fork (.fork (.fork (.fork (leaf 4424117) (leaf 4473269)) (.fork (leaf 4456895) (.fork (leaf 4522433) (leaf 4506061)))) (.fork (.fork (leaf 4506083) (.fork (leaf 4473321) (leaf 4522491))) (.fork (leaf 4522493) (.fork (leaf 4522495) (leaf 9663807499))))) (.fork (.fork (.fork (leaf 9664815120) (.fork (leaf 286731) (leaf 1335307))) (.fork (leaf 12080021515) (.fork (leaf 12214255627) (leaf 13690830859)))) (.fork (.fork (leaf 14362435670) (.fork (leaf 876555) (leaf 16644137080))) (.fork (leaf 9663832080) (.fork (leaf 9866182672) (leaf 83572547584016))))))) (.fork (.fork (.fork (.fork (.fork (leaf 92368640737296) (leaf 94567664025616)) (.fork (leaf 98965710602256) (.fork (leaf 9664159760) (leaf 12550537232)))) (.fork (.fork (leaf 9664225296) (.fork (leaf 13087408144) (leaf 109960827043856))) (.fork (leaf 112159850332176) (.fork (leaf 116557896908816) (leaf 117657408552976))))) (.fork (.fork (.fork (leaf 14698020880) (.fork (leaf 123154966773776) (leaf 15771762704))) (.fork (leaf 9664618512) (.fork (leaf 136349106503696) (leaf 1335315)))) (.fork (.fork (leaf 12080799796) (.fork (leaf 12215017526) (leaf 1204283))) (.fork (leaf 1597459) (.fork (leaf 1204291) (leaf 14228283476)))))) (.fork (.fork (.fork (.fork (leaf 1204331) (leaf 1204339)) (.fork (leaf 94568200896536) (.fork (leaf 95667712540696) (leaf 117657945423896)))) (.fork (.fork (leaf 11544059948) (.fork (leaf 1335363) (leaf 13423108168))) (.fork (leaf 13691543628) (.fork (leaf 14228414548) (leaf 95669054717996))))) (.fork (.fork (.fork (leaf 13087637548) (.fork (leaf 16308863020) (leaf 16308928564))) (.fork (leaf 13691740236) (.fork (leaf 14362828886) (leaf 14228676692)))) (.fork (.fork (leaf 15772319828) (.fork (leaf 14698594390) (leaf 16644792440))) (.fork (leaf 2) (.fork (leaf 154) (leaf 98))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem bankLink {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) bank :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 1 (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 3 (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.sepC 5 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))), (sz.lift (by decide) (m.sepC 6 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))), (sz.lift (by decide) (m.sepC 7 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 7 0 [6, 5, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 39] (by decide))), (sz.lift (by decide) (m.upC 7 1 [5, 3, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 7 1 [3, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.sepC 9 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 11 (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 3] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), (sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 13 (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 10] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.sepC 15 (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 11, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 0 [14, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 11, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [13, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [11, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide))), (sz.lift (by decide) (m.sepC 16 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.sepC 17 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 22 (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 6, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 22 0 [30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.sepC 26 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [30, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 27 (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), (sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 29 (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.sepC 32 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.sepC 35 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [33, 39, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 1 [39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.sepC 37 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [39, 33, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [33, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [33, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 0 [45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [39, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [33, 53, 5] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 0 [34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.sepC 39 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [38, 37, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [38, 35, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 55, 7] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 39 0 [37, 35, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [37, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 0 [35, 55, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 47, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 1 [35, 47, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))), (sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))), (sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 41 (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.sepC 42 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 34] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 46, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [40, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 34, 58] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.sepC 43 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 47] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 45 0 [41, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [41, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 0 [37, 61, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), (sz.lift (by decide) (m.upC 46 0 [42, 38, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 49 (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.sepC 50 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide))), (sz.lift (by decide) (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.sepC 52 (by decide))), (sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.sepC 54 (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 62, 22] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 55 (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [51, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.sepC 57 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.sepC 59 (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 51, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.sepC 63 (by decide))), (sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [59, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), (sz.lift (by decide) (m.conC 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), (sz.lift (by decide) (m.conC 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 3 (by decide))), ⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), (sz.lift (by decide) (m.bitC 5 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), (sz.lift (by decide) (m.bitC 7 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), (sz.lift (by decide) (m.bitC 7 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), (sz.lift (by decide) (m.bitC 11 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), (sz.lift (by decide) (m.bitC 12 0 3 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), (sz.lift (by decide) (m.bitC 13 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), (sz.lift (by decide) (m.bitC 14 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), (sz.lift (by decide) (m.bitC 18 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), (sz.lift (by decide) (m.bitC 20 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), (sz.lift (by decide) (m.bitC 21 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 4 (by decide))), (sz.lift (by decide) (m.bitC 24 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), (sz.lift (by decide) (m.bitC 25 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 4 (by decide))), (sz.lift (by decide) (m.bitC 26 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), (sz.lift (by decide) (m.bitC 26 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 29 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), (sz.lift (by decide) (m.bitC 33 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), (sz.lift (by decide) (m.bitC 36 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), (sz.lift (by decide) (m.bitC 37 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 3 (by decide))), (sz.lift (by decide) (m.bitC 41 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 4 (by decide))), (sz.lift (by decide) (m.bitC 42 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), (sz.lift (by decide) (m.bitC 43 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 43 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 0 4 (by decide))), (sz.lift (by decide) (m.bitC 45 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 45 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), (sz.lift (by decide) (m.bitC 48 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 49 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), (sz.lift (by decide) (m.bitC 51 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 51 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), (sz.lift (by decide) (m.bitC 55 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), (sz.lift (by decide) (m.bitC 55 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), (sz.lift (by decide) (m.bitC 57 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), (sz.lift (by decide) (m.bitC 58 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), (sz.lift (by decide) (m.bitC 60 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), (sz.lift (by decide) (m.bitC 60 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), (sz.lift (by decide) (m.bitC 61 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 7 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), ⟨(sz.lift (by decide) (m.conC 9 (by decide))), (sz.lift (by decide) (m.bitC 0 1 4 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.bitC 1 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 1 0 (by decide))), (sz.lift (by decide) (m.bitC 3 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), (sz.lift (by decide) (m.bitC 6 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 6 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), (sz.lift (by decide) (m.bitC 7 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 7 1 3 (by decide))), (sz.lift (by decide) (m.bitC 9 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), (sz.lift (by decide) (m.bitC 10 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), (sz.lift (by decide) (m.bitC 11 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), (sz.lift (by decide) (m.bitC 11 1 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), (sz.lift (by decide) (m.bitC 12 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), (sz.lift (by decide) (m.bitC 12 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), (sz.lift (by decide) (m.bitC 13 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), (sz.lift (by decide) (m.bitC 14 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), (sz.lift (by decide) (m.bitC 17 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), (sz.lift (by decide) (m.bitC 18 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), (sz.lift (by decide) (m.bitC 20 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), (sz.lift (by decide) (m.bitC 22 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), (sz.lift (by decide) (m.bitC 22 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), (sz.lift (by decide) (m.bitC 26 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 1 0 (by decide))), (sz.lift (by decide) (m.bitC 29 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 4 (by decide))), (sz.lift (by decide) (m.bitC 33 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 2 (by decide))), (sz.lift (by decide) (m.bitC 34 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 34 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), (sz.lift (by decide) (m.bitC 36 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), (sz.lift (by decide) (m.bitC 39 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 39 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 39 1 3 (by decide))), (sz.lift (by decide) (m.bitC 40 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), (sz.lift (by decide) (m.bitC 41 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 2 (by decide))), (sz.lift (by decide) (m.bitC 42 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 2 (by decide))), (sz.lift (by decide) (m.bitC 46 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 46 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 2 (by decide))), (sz.lift (by decide) (m.bitC 47 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 47 1 1 (by decide))), (sz.lift (by decide) (m.bitC 47 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 4 (by decide))), (sz.lift (by decide) (m.bitC 48 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 50 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), (sz.lift (by decide) (m.bitC 51 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), (sz.lift (by decide) (m.bitC 53 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), (sz.lift (by decide) (m.bitC 54 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), (sz.lift (by decide) (m.bitC 57 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), (sz.lift (by decide) (m.bitC 58 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), (sz.lift (by decide) (m.bitC 60 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), (sz.lift (by decide) (m.bitC 61 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), (sz.lift (by decide) (m.bitC 62 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 11 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 19 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 21 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 41 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 19 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 37 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 21 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 44 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 35 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 35 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 42 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 37 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 42 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 41 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 59 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 42 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 47 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), ⟨extraU1, (sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), (sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [1, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [1, 13, 37] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 22] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [6, 3, 39] (by decide))), (sz.lift (by decide) (m.upC 7 1 [5, 23, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [10, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [9, 3, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 9, 27] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 15, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [7, 31, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 1] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.sepC 21 (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 29, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 1 [20, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 18, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [20, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.sepC 25 (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 0 [24, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [30, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 33, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 0 [34, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [34, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 0 [33, 43, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [33, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [39, 43, 51] (by decide))), (sz.lift (by decide) (m.upC 35 0 [43, 51, 3] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 45] (by decide))), (sz.lift (by decide) (m.upC 37 0 [33, 45, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [36, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 41 0 [40, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [43, 45, 57] (by decide))), (sz.lift (by decide) (m.upC 41 0 [33, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [43, 33, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [33, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 0 [40, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [40, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 45 0 [41, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [42, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 0 [38, 62, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [43, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 63] (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [54, 51, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [53, 39, 23] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 49, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 51] (by decide))), (sz.lift (by decide) (m.upC 59 0 [57, 51, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 27] (by decide))), (sz.lift (by decide) (m.upC 59 1 [57, 51, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 1 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 0 1 (by decide))), (sz.lift (by decide) (m.bitC 2 0 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 3 0 2 (by decide))), (sz.lift (by decide) (m.bitC 3 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 15 0 0 (by decide))), (sz.lift (by decide) (m.bitC 15 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), (sz.lift (by decide) (m.bitC 24 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 2 (by decide))), (sz.lift (by decide) (m.bitC 40 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 40 0 2 (by decide))), (sz.lift (by decide) (m.bitC 45 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 46 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 0 2 (by decide))), (sz.lift (by decide) (m.bitC 49 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 2 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 1 (by decide))), (sz.lift (by decide) (m.bitC 13 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 3 (by decide))), (sz.lift (by decide) (m.bitC 22 1 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), (sz.lift (by decide) (m.bitC 25 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 30 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), (sz.lift (by decide) (m.bitC 37 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 3 (by decide))), (sz.lift (by decide) (m.pairC 4 0 7 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 7 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 8 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 11 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 42 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 41 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 22 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 41 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), (sz.lift (by decide) (m.pinC 48 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end Packed33Bank.Shared0


namespace Packed33Bank.L0Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed33Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x1798079a1dcd06e602e6c3398139a01cd0f660766e06cc1acd056680b3073360ccc04cd04660066f0fa607a681d343698169b01a60ea68353015370ca604a6805343c981c9b03260d26829300937c3898189a044d04260026c3f181f1a078d0dc605c6e038c1d8d06c6816306636098c018d0f460746f03460d4682a340518391b064602468223002370f86078681c343618161b01860e86834301437e090c010d0f068383018361a0c0a0d010687030303702060406800343fe81feb03fa0dfa82fd00fd7877d037d40bea19f409f5807d07bd41de80deb86bd02bd405ea1cf40cf5813d023d401e83eebe0f7407750dba82dd00dd61d740d7502ba865d025d700ba0f3a839d40ce834eb053a013a871d031d7811d021d400ea1fb40fb581ed06ed41768076b876d036d40b6a19b409b5806d07ad41d680d6bf86ad02ad4056a1cb40cb5812d022d4016a1f340f35c0e68366a0b35019a0e9ac1a680a6a09340135e1e340e35031a868d028d602341c35061a021ae083400350fea83f501f561bd40bd501ea0eeaf83750175433aa09d401d587b503b540daa1ad40ad5c05a839aa0cd5026a046ac01a83eaa0f540755e1b540b5501aa8755035560554195504aa00aae1e540e55032a86950295602541c55062a022afc10a800aa1f9507ca03cac3728172a03950eca06cae0594199504ca806507a560e9406950d4a054af014a0e4a832540928112b004a0f8a83c501c570d8a058a80c543a281a2b028a048a804507857c1c280c2a1a15050a010ac3828182a04140815c00283fca0fe503f20df2c17c807ca1de40de5e05e419e504f2807907b960ee406e50d720572e02e41ce5067281390239600e41f6507b203b2ff0db205b280d943ac81acb02b20cb28259402c83ccb83990199434ca0a64026587190319408c810cbc00c83f4a0fa503d20dd2c1748074a1da40da5c0b48334a09a500d20f52c1d480d4a1aa40aa5f01520e52832940948114b00520f9283c940e48364b82c900c943a4a0d2405258249004943c481c4bc0c48344a0a2501120e12c1848084a08240025c3f881f8a07c50de205e2c07883b8a0dc405c5f867102714038a1ec40ec581b106b14158a02c41cc5c1988098a08c500620fa2c1e880e8a1b440b45e03441d4506a2815106516094401450f220722e06441a4505228091071160c44044504220022f87e103e140f0a1b840b8580e1076141b0a05841985c1308030a1e8507420342c3508150a02841c85e0c8404850442802107c160f0407050d820582e03041d05068281410241601041e0507020302fe1a040a05010287010301604040805000287fe03fe703fc0dfc82fe407f03bf306fc02fc867e027e7807e07be41df206f81af982be00be439f019f3813e023e401f21f780f7981de06de416f006f3e1d780d7902bc865e025e601781e79073c819e069e7053c013c871e418f008f3043c003c87ee03ee781ee06ee4177203b81db9836e016e433701373806e07ae41d7206b81ab982ae00ae439701973f025c045c802e43e701e73039c0d9c82ce406703a73834e014e4127201381e39838e018e434701473c047038720c39021c041cc00703fb20fd807d9c37b017b203d90eec06ecc0bb033b209d801d9f0f6c076c81b6435b015b3016c0e6c833601367046c006c87d641eb00eb30dac05ac80d60756783560156432b2095801598796039640cb034b382960096438b20c5804598216001643f301f33fe07981b9905cc80e6076660d9805990ccc8266006670f4c074c81a6435301533014c0e4c8326012678226002643e320f18071986c602c6406303a33834601464123201181e1983860186434301433e02181c19060c81060206600181fe907f481fa06fa705f401f4877a41bd00bd30cf404f4807a07ba783ba01ba435d20ae802e9873a033a409d011d3803a07da41ed207681b6982da00da43ad01ad3f02b40cb4825a402d03cd307340334869a414d004d3871a031a408d20868006987ea03ea40f503753c175007521da906d402d4c3350135201a81ea9c1d500d521aa905540154c3950195204a808a9f00540f9483ca40e50365305940194874a41a500a53824a004a43c520e280629868a028a404503853c18500852082900140fe4c1f900f921bc80bc9c07903b920dc902e40ce4c139003921ec80ec9fc0d9035920ac901640e64c1990099208c900640fa4e0f4807490da482d200d261d480d4902a40ca4f04a400a4879241c900c930d240524809207127062402248212400903f1307c403c486e202e27c07103b120d8902c40cc4c131003121e8907440344e1a880a8901448722032260488088900440f84f0784038486c24161006130e84068481420242700840f04838240c10341305040104870203027e04080809000487fc03fc607f01bf105f880fc077c706f802f8867c413e003e30f78077881bc06bc782bc00bc439e20cf004f1823c003c43ee01ee381dc06dc416e203701d71835c015c432e012e3e01701e710738819c069c60a7002710e380638e04700871003887ec03ec607b01bb105d801d8f0ed806d8816c43360136300d80f5883ac01ac70d58055880ac43960196302580458802c07cc7f83cc01cc436620b300331874c034c40a6209300131c3c601c6206310d180518c046038620c300431e083000310fe883f401f461bd00bd101e80ee8e0dd005d10ce88274007461ed00ed103680d68f82b400b4439a20cd004d18234003443ea20f500751c36a016a203510ea806a8c0aa032a209500151e1e500e51032886940294602501c5106280228e085000510fc883e401e461b900b9101c80ec8fc1b200b22199104c800c8c3d201d2206910d480548e02901c91064881240224600901f1107880388f0d88058880c443a201a23028804888044078470708030886844142004230e080608810402047c00203fc20fe103f00df0c17c007c21de00de1c0bc033c209e100f00f70c1dc00dc21ae00ae1e02e01ce1067081380238600e01f6107b003b0e1b600b6101b08758035860560196104b000b0fe1e600e61033086980298602601c61063081180218700300fd083e840f40374305d001d0876803687816806684134201a01ea183a801a843540154380a807284194204a008a1802807c841e400e43e1b200b21019087480348605200921009087880388703100d1082884044038430610021082080008787f003f040f821bc00bc180f0077041b800b8386700270403821ec00ec181b006b0415800583f0e60066081304118001830fa007a081d043680168380d0075041a82054019418250005043c801c83c0c8034820a4101200e20c1880088208400041c3f001f0207810dc005c0c07003b020d800581f0cc004c0806043d001d0303400d4082a000a070e40064081204110001030f80078081c006c0782c000c043a020d0005018240004043c001c03818006804140202001c0183000100410000003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x955072a823947093089504f64a126127a0a3d04f64812616fa08110f6885c647d1217b29dc4c3a4414912b89840185f3a67130bb30639838cc156616eb05358942273131ed50f9a4a6262f2216d098c4c3074474217e29f44c34cc1a152e8987198da2617661ed09344c2724142233089544c23b418260863053182a4c183a0867068d8371a51130e6d05b64c2261826081b048d8306c1a360a6704338a9c256130cf50bc64cc26120609c90b8882dd25a132ff111804d4262f220a489284c882416053909860988c043eda0d1b0ba38a48418360ac30bd382a4a5413172d0696822da4413081306e98a3025813177106804d026196208889204c2bc41d623cc09404c7c541a0130098569839b2401323010faa8bfc61a360e069bf8c5eb4152527f1846982a4a77e308c905244afc611d609e299f8c362447e33ba111804f7c61002081b0f6d897c63e020a1104a44a7c610020a1b04bd87c041a820941071c49bc63f4a0b4505494abc62e66174b052a48bc63f560b029e78cd8c416052cf1854e82aac1c6636709c78c2cb4125a09de9878c2e241d520ca905244bdc6102609930fc182c0c10ea09de99b8c7d6c18360d7a9eb8c290c3ed234b09ab8c9a841605257187398222272e334810bb54a5c611360c6698b8c35f42e25217192408342a7ce30bc106804b9c6102636718b758e0824ce30a2d06f28a6c254e30a5305494c9c61712086b053585ccc15660d7306398a1c611120b490f68481c673820d009fd8c276410f12fb1954885c4a6f6308130b8982e8c3dd633b1869982daa47631edb06ed8306c1a36178706c38dd82536326b115c088c041a360d8704238b2c24d631edb06ed8306c1a36178706c38b2c615ea080c9a58c378c153a1f6b069983aaa616308ed06f28af0412da174704638306c1a360c4707638381c149a0c1d056e85d52726309551d5082c0a62630d330565484c614e6176b1b088378a6c630e330bd5498c62ed60aeb071982acc3ee617731618c884411113431842085e04111232610f684c0c63e3a171d06f18bf4642c20b029be8c2e2410263de11c70825542f920ce106a582d2c2e961f4b0719834cc2e6608b30fc5836cc3f660c4b043582dcc19d61ed105818222413c60b4904a98360418220919059285fe41172085907224ad4610022301068d8246c3e020e1104188216c14b60c1b0b8d85e9c198e39209b28c286c1c360b5a9d28c306c1c360d0704438d98278a30a950fe0827b43e120b2b1428c38cc1ce53051875882ac43e853f9187198302a5f2309490fd28b4843db53b918f6a834d257231f7105244ce4612921f0106ed8346c12353591910887c224b2308030b974e6463f920b2494c8c34042ee20a4890c8c204c16ba09fd04f185c4c2ed62a91871985baa652308130bd5821ac1c6617330b75823ac2e26092304f1482461d7a08129f88c340411e21f31052449c4610260a330599838cc2e66176b04f58d44613c609530b894e4462ee60ab305758844612a609e29f08c5c4c15660bea9b08c310c14860bb09d08c378c163a09ec9908c34441291221185c482aa411520a489a08c264c2e25241186d087e841a0128118bc185c4a60230e330b9982cac2dd6086b136049f8611da1f9d1a704af8649c20c8e99f0c3a8417420d009ef0c26a410ea08610f848255453c30b73045987d2a43c30adf06cb82ffc101e0e9f04ff838dc1c7e3f6104574f38613da0c4306f14d38618ba0a529270c34f4149d38e1843a821844cc2226104aa4fd8610ea276097b0c2cac13d93761857a87fd24ec332411ea08fd0466c30bb30639838cc15660b2b0b75829ac4d81296184f68c5861c660b2a90b0ce28411d53e618b91827b25cc31f8306f14d9863daa0b349330c26a410c208750b684c98678c20d729130c5d2c78c317330fd94b18670c21f6a9a30c38cc2ed5246187198262a70c30d3305e54a186182609031ae04818611fa0a529fd0c296c2e360cc70fb649e8657421f009dd0c346c19b52ba1848d8ce861a36230091d0c23b415ba0cdd0f694d6863db625a1860d85d1c3ed929a1859487e94434309fb0fb68226c158d36a186198293a4d430e551d50c21ac2e66174a9950c38cc2e660b2b04358d28613da0a7d05814e2862e66086a9450ce204129130a18f7d87e92414316d30fd24fc863eda2821059a4dc862da60a929390c304c10da0b29054987e942f4e2d21860d82bea6a430d1b04634948610da0a929c90cb0043ed9292184768371c1b4e0c1d1710c2f8c15ba1fe29310c2dd43ed93a2185c483404149217c1065485b42584308130ffe8a304160538218ffe85c4a504334c104434c0863fc20a489010c7cac2e6609ea97e0c304c3db60a3b0bd38eb02578317a51600835b47b8317a716e0c306c2e8d35c1842982bf24b830e9305494e70610260ebd1ea04c70610260ebd19204fb0611da0e9d0bce87f8a4d831ffd12604eb0612920a931960c5fc4118a17289e60cd00417112cc184d08b20269830e1b0fa34930610260ebd17c04a30617a617129860c204c1d7a29809fa0c2e246c820d0104c8826842da23d810754829227a830813051982ccc19660e330b9982acc2f5609eb06558fe026c830b890bd08d6047b020a489920c204c3ee608f30579838cc2e660ab30bd587cac17d63f818ffe8be062e262e8114c049e0617120b0f05244ae061b520ba904a448e063db609489ec0c32a4172216d09ac0c3aa413c21ed09cc0c3b0c1839298185fe827b263030b890409821242e252e8185e9831f41605268184c48362410123281853887c02450317a1057282552590317a106804d2061c661fca9240c34cc3f553881860d87b6a510309ed1840c340419563f018559832ca5e030c1b068d8206c19b62b018f80820241311230184338b00462012d0184008246c19b61f010ff882622620308c70fb6484061836081a9f00c241412f20b249b00c200412360cdb04c4836243fe23c01863887c025803300106094d0061a020a49059985ccc11e530018fe9820cc1525) (ReplayFast.packedGroup 6 0x27c498b2c5d9416fa32651c3282c0c18fe086b058a8abc264cb08130b8187c0c17fe1ee30be98bf4270cb17d31e1c82c0a60cb086905348203c19ee087706da85f4c1a7a240499d2c2e2411320b190470830626b4b1f4f072782d3c2d9e1ecf04e7826d41c8617d312528378a754b0a190bdd8389c5c0922a5870d8286a794b35a104a44b29618323f910bd5492962ed608eb071985ccc1656086b1792c2c0c14fa3de89392c22dc145a0ab69592c5bc41371332584828210c1bc616e3071e8228c3db22bb90fec87e0419d13e2595128378c13c60a431f304e896784a0dde9512c38f4187a09ec9112c8d14172d3c2596c2828b41d7d3425860c87c62484b26310f848ffe415622c089012c386c1ccd3fc594bc8204a5f8b0de5069a4df16130a0a5293e2c204c538a17130b75827ac1c6617330bb587cac738b30b904f14a716102609fd04a9827b4718a09e29b62c32b43f2526c5840982cac2dd62f849962c2e24146209310fec4b3161bc636790fec4931659e208129c62cd184165528c585c48204c3ff21ed89fa2c2e24179239909ba2c5dcc15660b5d05758278a668b3911040948d1617120a31071882c226a8b0e7d0b8c4951610260b2b0b758aa12628b224505c448516588a171305918278c2ed60e3305958864413d922458518824c417b12c458b75827ac1c6617330bb587cac1bc6248504f14be16450a17129bc2c2cac2dd63b8584f6827f42e25338596e087b6a470b33e10f844f6162f0630b896c2c5f343f9a09de92c2c304c2f4e0d671afc4c616102608f3057985ccc15661f2b05f58aa16502209ec9942c27f413d9228586f18278c1486092304f64921614861f2304f64a216740a2e71063b4821618261efb04338e7e43f492705853d85dec13b21fb89982c2a4c118a1fa49e82ca28415f52d05840987dcc15e60e33055985dac17d635109f02ca7e410252e0586ac829641bba0a029d02c2e14128a36f904bb488166b4209490ba28a6844d31240585be8c012700b0add060e4a016777216ea9802c2c0c42e20b189ffcc2e242ed626310719822c440d12bf987198cfe6176616d091fcc2c9413c60b5307224d7e63da60a9292fcc348c2e2539f9874282a4a53f317ab0bb582c0c13260de2977cc5eac160536f984098262c2dd60cb9059185c4a45f30c1304c28b3e66fe20b6c9a7cc5cc43f620e770fbc885e261f3080106168ae845ef33c190f804dde61002091b066d87c0418e20a8891bcc372451413d79840982c5414aa0d4b1cbcc38cc52f316eb18bcc5ff42e25217987218f9e61bc608391b3cc7dac1a660c8a9d3cc20042e42092105ac489e62e661793062582c9268f308010fe8820c414a20e5112f8481e610021fd104188248412821f009ddcc38cc11152bb98fbc8210c120a17d89edcc200413120d8906f88f00273730b2907148262443730cdb1f5cc346c5d7308c705b64dae669720b030ffe882e42ed60e33059585bac498134b984358f0e42e660d2315f84c2e616ba09ec905cc204c13c60de304a982d745ee20b1d191c4cce62ed608eb0675838cc2e6608b3192c4e4e62f56086b0535838cc2e660ab3051987dcc2e960c731a2c4c8e62e26202104f64f0e6102617ab0435838cc2e6616eb04758b9842e253fd994ec820025fb316eb04f5838cc2e660d4b05998dd6247b317ab0435838cc2e660a330ba58dd6253b31fa704338386c1a360e3b048d87c0475b30df104a885ca265b3279904f18378c2e460c43126cc27b471b30b2b0655838cc15660d4b06598dd66598235c893accb304192a0e5495acc23b417e208790bdc85f741ac535598bb5823ac19d60e330b99822cc14660b2b0b75821ac3e962cc11a144c96614661f730fd987d2c68b30d0116608c3c41caa17c10b68481662ed6301104754be6616f208a304f149e662ed60ceb0719822cc14660b2b0fa58b304589125999f608e6661446292094ccc8c041a360cdb04c4824a41c5226998bb687e94158e089b04fd48a66149e1f7904874b26611da0ad5144c83a7418392899847687d542dba0ad49f8cc277c1a9a0dde9b8cc5e9c18ce0c1b044d87f6c2fb60949058885ec41391251992d08206a72330a9904cc8217419f921199fb08323a7c3308010596836241312176d0fa0828241b1a1f549e0cc5ec467e12c1995f089d84191d241993f48336a70330b89051987dcc40333b8906804ffa610220b7d0f8c4dfa61c0e27e9868d8231c7e512be986808f30461520a329ef4c37f413d92de985c48d60416920d0106788242263d31ed10bf08e9227dd309eb11044bba61aa60c289b74c357413d126e985d9821cc1c6608b30b758292c44120b249a74c340412660d330ff987d7413d120e986a4825227ed30b2b0655838cc15660bb3065987b4417c20d009eb4cb1a43da20be106808e5a614660b330659838cc2e660ab30bd5827ac195622091a504c9a613f6089b05638fca258d30bb319c4838cc14fa2f609434c28cc1c660eb29034c7dcc14913fa98b74838e25f530cf10fb88340479820a3305548e2a247530a330599838cc2e660e7304798d642535328a10fad4c6a61a1e08570bdb8213c2f1e1f0f07478263c1af209ed1e9482aa416563d291c54c38cc196225709854c38cc2fc236889f94c34b43ed92f298b9e87cf41839272984e18307276531f090444823c448112329873e827b27a530b89059587cac1c6617330739823cc7f9121298655827b27c530813059587cac1c6617330bd5827ac3ffa317116104b0a619ca09549a14ca12444120955072a82c0c2e3a38489fe4c2924442208f10f8449f261ce6316114244af263ffe0be10bc083604135a0bf49ae4c25541caa2c49067283254610121c984d4893241c660bb306a5899843da20955072a85f042f0217911e604932617120a330fb982cac14922d490fd98ce242e663b498ba58ad2612aa0e550b8e8f5262eba09ec96a4c2e244cc21ed1074885f241a02178106c08255453c20d089324c33941a013a498b6887b447b02099106f08f3025893)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x28089001c204c14263e0505bc8a8f24ffb2f7d058185eac3f56086b0719834cc2e660b2b0b7583aac2e9608eb16be83a3c102624fd052a8239465fb09ed04fe82d742e261f830671493f618aa0dc1068083a047afa3f7d862182a725efb0a330599838cc2e6617ab1f7482c0a46fb16f5146e4f5f62e2a09ec96bec5f4c160635711c9885eac1c660a33059585c5413da267d85728a02274fb0c7d0b8e82c746fba09549e3ec204c2e2627c504a987de43e860ce2983ec5ccc13d631789fdec32041a012fbd85818e5e42f5527bd8be988af419da27c50bae82d7413c61f6b0475833ac1a66173304598252c10d61f4b05818295412fa098104f248af61026293d1d9e8284c4f8a20bd058e8c2f64f5a0de2905ec204c1606086b0b99823ac42213b3d840985c4c7c0a0e3305958951413da0de310b08ba02527b16eb04f5838cc2e6617ab0bb587cac74220b02951ec204c407a09ed0b9587cac1a66173305b5827ac174625dc901ec31f4163a37b106714df7610260d4b0fa5838cc116616eb067585c4c12a60ce292eecd04419c539dd86a58aeb42e9531dd851982ccc19660e330b9982acc2f5609eb06558c75245bb081304be8b3761bfa17fd1c6e4937618520a489c6eca7342e2528dd8ba88fd846b5a3b5d19ce834dc11f20a4e9daec2e242fa60e25069288824176e16eb04f582fac49ca0861071985ccc15663a6d05d9839cc16660af314388e88278bb09551dce85e045d120b2a9c2ec37843da20bb30fd9838cc2e660b2b0ba58ee761caa22811ea44ce76763a0bb71ecece1b42f42319d071987dcc61e22e9c98cec352c7c0a228113e24ba7610260b2b1c4e825543e9608b306758278c1bc6095305ae89512713b30310bc0827b43da21fb30b9985d2c2eba0e549d8ec2e24102609a904308e9b472720b031cf68ffb41c660a330fc582cac2dd624c9068085e24603a171d1e28827b41caa09fd0ba585c4c1c8a2278980ece38417823de09ff6c2e2417660e7306a58bdb42da21ed1044483954105217c105a48f30273db32ed04aa839542e3a175d1e288c5b47ad20e3307258279265db0d4b0ba587d2c1c6617330459828cc49921fb305b98fdb65bd21ed097b6c2e2413660bb307398212c1a961ed1044482c9412aa091905a485f541821316d851982cac1a0209ed067885c747bc13a6d9a18825541a96174b071985ccc49921fb31ac04e1b6102633391c9c8378c16060993058e89f124f5b176b04758aeb61c661733059585bac5b5b086b18ea4d6b611da0c1304968ddd4545a081d07418360c2ffe1f2f0be98ccb412923f550ba28346c118e0b6d049487eb413120e7f0fad8d56418362f9906bd821e415dd332d840087b6c1bb60c1b068d87d6c1236098906c4829c45a021f0105778202457ea0e7e9516c200467ea0e71053889b34737209490f6d8276c1bb60c1b070d8346c3eb6174706a38246c1312304d0fa287edc6b9b1f0104048a222739b09e904dc4a7362dd609eb071985ccc2f561f2b1a5049b36100208ed19c6825243db609db06ed82f6c2fb60c1b070d8346c2e36089b0fad82bec2e8e1f9b0fdd8246c13760c6704c487e94609a2e4d04b4835a42e020d51052c4b936100208ed060987c0474f21721049082ef414b20a19074282a4c15a60b6c9826c200443c20a770be98b4043e020bcf04048e232671b288d10f0829dc2fa63f55068d8231c591a09890fad8306c18f60d7b04538276416da086d0fd68ad6449192c8d85f885fc4491b0bcf1c46cafd41c5d288d84768304c5c1a3f55068d83aec10f608c706938d434177a1fbd1e4a82db26a1b0b6d1286c23b41206086d06948821414322e049706c200411da096906b48303c2fa62ff504c487d6c19b60c1b068d85eec118e0a59069482db25feb0bf10bf8835dc3dee2bf59aac8be6267eb0d890fad8236c19b60c1b070d8346c3db617bb04c385e9c3f0e1efb04638252473721fa504768304c16da086d0fd682bd4181a0c53054982ef43f7a3c949bbac200411da0c1304818392410e20d890fad8236c19b60adb060d8386c1a36171b040d82a6c2f3617bb063d835ec19f60987076385f1c2f4e083b059d825ec17f61f870b9387bec150e08c7041382db43eda30b51b9a87fb4177a1fbd05f68224c165e0b75155a8dad61ab20e59069083542556b172504a28272466120dd90448828d41c1a3fa904114c2d611da0c1305418260c1819373586098240c6faa0af5064685eb4111a0a8d117c8cc24152609c90fd282dd4146a0e0d05e187f0c3f6e2a358400823b412061f01060e82764197a2035066285fa418f1203585f48328418b21fdc9beac200411da0c0d0406831744baa09c905a0828d41c2925d586098314c110a082298eac204c2ffa0dfd0b898ba0413d926d59faa8f29275ab0a1504064ab5611da3355060948b561d4e3d5514504b35611da0c130ff182f8c15ba0e83106ac234c2ec53f5584008246c19b6098906c4837c465013355854183a0c17c53d5586d382e9c1a36089b046385b6c2eda092904c44f956100208ed060988c041a36095b066d832ec3e4e0da712cc826241b120df1049482fc414520d710bb685d042e8e1f47060d8386c157617bb0bd382eec15260e99070c89a547d2b0be30bf18267414452695860985e8c3ea6081905ac48a56702a17129e4ac34a41ab208030597492562ec60be29c4ac33241b121f6d104acd48419b53f158527827e41a6d37158bb28f5e414aa0bd30ba58e28448293d1584168398c1899351591808cfc41a36091b066d8a052422b0b890409829541a960e330fb987f2c2dd60a490b89827c41546170c920acf5e4702b097d05814a05613123fa1103c480561afa27c49ff2c5f4c160617ab0fd5821ac1c660d330b998302c165617f3068585d2c11d633a506f18278c113a2ae506328299414a92ae584f6823746ae20e8119488210c15d124e58b75827ac1c66173306a582ccc48220e549bb2c2df4600a0b03044e8a5842f55236598b285e7c117e1f3f1c32835f41cfa) (ReplayFast.packedGroup 6 0x3db90fd8825227c3709790fec87ce44c3730f105924e86e4316221b0b9187dba4437394b18114f06e61a62d00960dc7ffc57d60b8f061982cb4185a092d06cb825fc1c7e1fbf05ae8936257d71f6310c5837f410261fff04f68c08c16560e330bd582c0c12a6171306be8abac171d3aeb854885ca255d72c01059687e9c10ce0e1b068d82dec12360d0f114c87b9c56d60a791bbc837a458320e0e95b5c20043fe20bf10f808dc64141d356b86278d9ac1b1e1fff05c782cb42e5a348b06474d9ae1b1e1fb71e354e9ae149217851f004c9ae13123371063c4f1ae4916350b040982d7413da0b2b0b9587cac1c660d330b998222c109617ab05b5823cc16061efd04a98fcac6156218b10558204c1826348b0b898c08c1d260d7d0fbc85d3c135e1f051b008346c3df6086713784c2ae69160e3e9055c830c1add3f2b84098304c579609890fad8336c18360d1b0f6d831ec1af609470bd38359c3df608c718c582e8c121a1713074982a4c1a1e242b05a28252410da35129215c304c1c9227cb054982d1410f21fa50442827624f970c131de5c7c4c51112bcb84098c12c7e96218b06cb8b28c2e2620d3074982afc18ea35a11165825241c52092912c28b7042ed922cb85c4835243f6208710524829bc3f7e0ca904bc8928a7e97081319e985c4c60460e9304be835f43ef22c4b18a58376c1a36394b86878d8044531314b84008d92c17e21ff11ea94d92e195e0b6f04a787ec418ea1f0514cc825225897091b068d8fa2c16de284b863a8ae8260970d890fad8306c10361edb18c5820041026171304be8343c151e0bf10ff8831d45ef2094898c5c293c43170b7919914fa2e18260ddb0f7d8219c65160a929545c30241a1d328b85f882d1412920ac90fd24d22e10aa20c29245c7d8c43a608131ce98d8cc16722b630b8983a4c4a153b0b860987bec118e08670fd28dc8416d9350b8fff82e3a4a17080114f987b6c13b60ddb0bed8306c1c360d1b044d87d6c16ce091b13e18319c1b120e5d04f682cac3e560e330b998352c11e61ee718788e7cc1a020cc111b187c0412f20c7104874e7ce71660c8e94f9c7b9c7de531f386c48cd4c13113ef38fff8d3cc2fbe0b5d04f68b28c16560e3306a582c544c6534f39ad988dcc1b12223310d9839741a0209ed165182cac1c660c8f06a589d6246e7080104768d1cc13121f5b046d85b6c44660c1b070d8226c1bda081b0b9382e9c3e020be31e39c29c418e20a229a39c2d745946090d0f7e8eecc1c52092912c28dece183627b38ba382db27767080104a4828242f620b5b115287c026b670cc10680886cc1b1228b304c4486ce3eb62233060d839742f4e0d6704f689f8c16560a2507198323c1a9638b396608f17251670b8906f8825241a921fb1043882d7413da2ca3059587cac1c6617330425823cc61e20a490bc28f804175e38d904d74d8ce16ba33d29319c7ffc2e2e17df166083952446708ed0fad85b6c1836089b076382e9c678530338fd682db2406708ed040d87c6c1836089b075382f1c678533d38409827b42e560d3305b58254c1b4539d3865982acc16ba212890e9c7ffc474621e3068d8376c3df60b4704638219c2ece3e1306c4826245aa617171f294c34e17e23ca29069c204c56c60ea30b89827b412fa3cf105954cd4e1002080919514f54e79461f0096a9c200418262a130f80837c41012245304a44f94e1002271310298ac4c18261fff06f8820243fe2094904778914e15920b6d0fd28c14e2da60e6c9029c204c18262b630b8983a4c15262393185c4ce4e41420b6c91c9c200417120c130fff82cac3e560cab071985ccc1566084b0479832cc61e20d01044087c041be2094906a487ec415920a490fd285e142da63e0105b687eba4e27080106608ac4e3e0217b104a4838a41252351384098304c3dfa09530f698844e4b8217129f09c5b6c6826089b0b9e82e9c2fc52a1386c4826242f620949049482db2682708ed0fad85b6c1836089b076382e9c183a1f3d0bf149f8e16561f2b071985ccc109617ab047982c0c3dfa22e29cf1c27ac2e661f2b185c4878e11da081b0f8d8306c11360ea705e38bca42fc522e385c48204c18261713187883a4c2f260a93059282e142f0a1ed30524821b441d12b6385518328c5945236384098304c13da0b2b0b9587cac1c660d330b9982ecc109617ab0f65823cc119609eb05818c3c42e26179304be87bf41b220b25074985b542da20b850549837043da60dad055a48e8e1b4e27c30b9e85f8a6b4708010bd38219c18ce0c1b068d8226c3eb6091b0bed83624131232a38f8085fc4794717b104a44b28e1026095313914928e171209051f008350c3e7217850fec8dc8e1b620a489391c27b4134633b10b954cc8e3e4630229191c206c12360c1b068d87d6c1bb60d8904c4821c47c4717f104a44b88e2f420e5504aa832d42f020cd09911c39e413f20b5d18118293a68470b790fbc8355c6c0209569811ca30c102520238b918348c6a852fc3917c87e926f8708090f8049f0e11da0dc706d38cf0e183a17e304ce82f8a5b870c1d1ae1c306c1d8d25c386f287db42e8e1f47060d8386c1a0e08871dc849b0e10020de5053887d5445871f210f804f30e1b720ec5075c4d30e18361f5a9261c218413520d089461cd50c142627c49061c5c3c7a853f4385818e19410d6173304758278c11ba27bd1ab84f50e3dce088f1ca14d50e527a3b3c92a1c27ac2e25394390488204c46fa0a4f0be989ff443063b830b75827ac1c6617330bb587cac1bfa09ed149e85c7418fa0b1d05bc8338c12a63d79101e4ee0e1bfa081318c1827b419560ab306598b3024b07081304c982e4c17e93183863e8c5e243073a7d19818e40c710609ed0595838cc1a960e6b0bb58395478fa0b1510014e20e1026175d05ae827f41caa17130fa58264c11660ceb06714cc0e2dd609eb071985ccc1a961f2b15a44e40e10262a03072a8352c3e960e33045982cac19d632fc9501c5d7413da0b2b0655838cc15660d4b06598255419ca))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x284f863a8a25a609f0c1317eb82a4c10e217a71a6183622771f0c130fd8836243eb608db060d8386c18f617a704bd8376415260ac3049c4ba3e7af23937132449a3e10021f011b2882822651f0c6505328259410be0c5f11878367c2e7a3b3b0bf187f8c1c460b830586827d43f960e3306e548c3e10260a55108a8352c2ea62fb09c87c7d6c19b60c1b068d8251c5c1f08c714444d83e10020c1304c487d6c19b616db060d8346c1136081b04c38311c128e17a7046382e9c3e020a9305b6839b418c635f705f18330c19e935f7863182e54189939f78476830741d8e09c706e382f1c18360e1b068d8226c3eb6174706a38376c3e36213a927bc9184111538f78476837b46cee25d7046189ddc76760be293bbcf8dc7d820a5318448299c1cce0967060d8386c1a361edb04538236c74b6313706c44d9de18261f13185d8334c11a63eba913bc200411da0c131c4a886844a321fa50f8088fc41b1209890fd8821c412421ff1040488c043eda0d1b0ba387d1c2e760dc70f9382a9c18360e1b055d85eec19f60bbb1a5b837b44f860cd30bb14d2de11da0c13060e8a4843dd239990429836643e260a191003827744ff53337993583312466f080b05c58e7325a6f0b890fd9823cc50f5393784098c1f41665313784c48cd4c2ec53e37840083a9c174e0c1b044d8206c114e16db0f808262410121ff10bb14e0de2e7a17e30fee83a9c183617c697ebc23b418260a9312eb85e9c10ce0ded060d8346c164e399892ebc200418260a930bd387e9c10ce0c1b070d8346c3eb60ca7048d8b4044f8609891be185d8a49af0b41068a4e35e11861f3d0ff14c35e17ba08d4906bc38cc2e660b2b0b75821ac49813b578fff8e31c1b121f5b046d8336c15b60c1b070d8346c2e36081b054d831ec1af60cfb04c38311c128e0ec70be385e9c1076097b05fd87e1c2e4e0e670f7d82a1c118e08270fd282e145c2e0c251ccb82e3c47e20eb514cb4e65e101e2ea694cbc2de4161e084f0bdb85e3c552d369785be82c0c42e21f18954bc7c3c182609c905b68ec2c2da60e93184b8a25e7c0e0a8e984bc200411da0e75063a85c441c6a3c8707368dcd43e0237c50be18202419ea0c1d05ca8313412c60d5710554b85e2f6e2ea71a8588fc41d6a0cd91ff38319414ca0e650ff387d5c3dde0d5f046f8e29a7fcf08131fb385c0c19060d13054b830dc1c26326506f185dac3ed608eb0675838cc1a6617330459828cc3ee6178b0fd987d2c51ce0b7d045f831d4187e2e23199c4a39e3d9e34270b828cb1a7ecf37671cd34bd9e56920b029bb3c2e2410260bf9040282f9c16ae0d1f04e48ec2c3dc237a70ff7831d41c6a089105f78294c1a9e0b8306f185dac3ed60ceb0719834cc11660a3305958342c3e962cc115a487c626f4f24a506f182e0c578e0a530557834e42ed20c9912028353a734f20911d8583a4c4f8a0ced115e4ba9e3ffe0e37074f82ffc13fe16ff056f88fc41d6a0cd9188388aea714f2e270bcf82e2413923b0b0f7083a4c5a0a0a491293821f414a60b8306f18c3c4624d25278581820d462621faa9893c23ac2e661fb3103d4b89e18ea0d9f04e48ec2c14aa0e3507498df14170637dc9a13c200413921ee1058887c04198230f1068087b4415020e811f3c4af1e11da0b8307218290c14a6081f043e83834160627e10bd5830741c660e5d17b049b1e1bc609e305218af6a658f176b0475838cc2e661f7306258986a718f17310bd887ec410e2350b05278f61c570e1f7910488c51c4b0e0c6504b28217c4a8f0e4306f18b18413e93147840987ffc2e06088306418384c2f7e0de30fb5823ac1a661733064582f2c1256086b0fec827d43dea17c504d68375417aa0b0295c3c31bc10de0eaf12c34f61e10d20e691a7c82bda4b0f0bb51e4388c1c4d0e0cd9042b8af6c6d0f27ad04f149a1e19b2328705218c2f2650f0baf06218c2f2790f0c2505bc87de4155e095706578d22c5a0209af068d88c0476160c7507498f81c1b5d230785c48204c17f21ff9040f82abc1c862cc49883cec2c420f0e931f03cb37410252e07856482a141b120a190fad8306c1575220785bc87de44156360104d74901e182608c704338948416d92007840087fc42e420959066249fee100208ed060983624131217b10fd8821c43e021f6d118087fc42e8e0d1b060d85d6c3e4e0da713e187b6c2f760cfb0bf18b2ec19ba3a3b0f898331261f7080116bd88c041a36095b066d8f9ec1b12283b058089b541ae12d7b85648cfc26af720bb066d87c9c1b4e0d891aad82f8a7cf7080104768304c12360cdb0f938369c4f861f0106c482f8c1bda0c531e394a1ee149230f1103dc5e4415a13fbb99dd8346c19b609890714824a47d7533bb8f7d8231c3f4a0b2905b64d6ee4e423abb068d8336c13120e291f5dc7e9413f6089b056382db275770c130f7d8219c660922bb9855831d4157d2cbb84768c2ec17c60ded05114a2ee43720d88985dc9f0c41770d1b1d854fcee18260a931b9dc5e9c6db61fa69d9dc3a9c1b4e0ba7060d8346c1136081b0f6d8251c118e16db109dc36241312335314444d8ee59822c28931dc350c6d893a3b840083624131233531dd9890ec12420958921dc20042e420a08941dc362414720be307538306c6fb7081b0f6d8f6e412912bdb87118c88c73c61f8f1f2d4b76e13121f5b060d87b6c130e0c4704a4833d43f5a084c9b6dc306c1c36174706a38a22265b70801057d85bec3df60c1b070d8346c10361edb0b938336c1b4e0d8904c482f8c78e61f0106f8825243f62355b84388288a4ab709890fad8306c18f60d7b1fd84f96e6ad608a506528313c64b53a5b86c48f06c1311325b86c78200411da1fff19cd825a416d217f706198b004181e1fa710c58386c1aee0b7b0fdc4ce6e10262c1b1a85830cc580217a704338319c18360d1b044d87d6c123617db06c4826242e6233531e0d8e86c12fe16ef06cb8ad8c1d46171304f682cac3e560e330b998222c109617ab047982c0c132617931f0d829bc6237) (ReplayFast.packedGroup 6 0x95904ec8ccdadf4308ed048183a54183a0a0329d0833143fd20c7904ec85f0c1a7153a184a28206412b143a18400823b41826090307118334c15260e9305b683234131a4ea10bd8827242e220a1105a082dd411aa2dff1c0253a8610021f01235082154b24146a18409934844dfe22ff1f7f922843f624ca106118294c10fa0cd917de5328611da0ded05b18251410060a2f041782334115d48a1847682724f502572106f682d8c128a0bb906508274416a1572184768240c183a09630bee83764198a0ca10b74829441c720b750611838d414a54d2184388df52ea4317a71ad18306c10121f5b04c456486e842612104c48236c404a5e20b090c200410120b8d162757886100208ed0fad8236c15b623f1060d8386c2e360c75040d82fec120e1f0104ca8b7fc183a0d15056e82352e8431fff0b7a821c43d9a0d8919f8828ac1c5608db066d83ad42e660ab3070d8346c15d6083b0fc38231c13920b6d0f7083234ca820c0d05c187f0c45320ae2bee0c200418261fff2640826243eb608db066d82b6c18360e1b068d85c6c10360a9b055d85eec18f60d7b067d8341c188e09470be38389c2f4e083b04bd82fec110e1f870b938399c18b60a8704638241c104e1f01054983a4c41225b41242082154132a3d3f0b7a821c43d9a09c90615828ac3dc20e330b9985baca6815b418fff82bfc12be69410b7f54d06102623f1075a8affcca826941068982a5c186e5940b2a0c38dc1d3e0d972ca0c33645a6d69418bdb823b43ffe4241070f88fc490820eb5042a826545bfe0c751e9f830743fde16f5072e833643d9a0c2b1950828aa848308ed0fff92a04908217df0466836fc10e26681060e82e5414da0a4ca420c200411da090311f882db4d70209c904388f4fc172a0b21060e85f444fc224ff05ba5ae06100208ed048183324f5020a1930c08f4fc172a0b210450830741406095906628c9ac13b217c30529821741a7161819bea82234cd022a350fe18383414a60935070a59a064fc20bc307065ea0612060891048882dd295031fff042a826547a7e16f50f66830ac1c663fc4a640c200418261fff0404830243e0235a3040d8246c46460a93060d8346c1d261f5b050385d1c164e0a6706c485cc43f625d0105c75ac06c6020ae30bb5838cc69fd6301840982c8c73c61712ae80c23b43ffe0b6d1180836341d6a31ff042a88a645bfe0c1d0611839746f8a0cd9043e82c0c2f561fab0435838cc1a661733059585bac19160a2b047587b341b9a2bff3200930042f1e7000a600c204c2e061f030571590061712081305fc87fe4155e0e430fec5c0061026171317ff831a41cd2288497ffc27b418860ae305918343a57ff08130f778357c11be317896ffc23b44fc208d504ce83a746f8931ff8527887fe65fe0c8e9f7fc2ffc2f7e08cd061f49bfe1d3e081f046682fba65ff08cd074748bfe13fe1fdf046682efa69ff37850409493fe3efa39889c7fc304c19a62f7e987fc200415f62f010f7d4bdfe10020c13103f826243eb60cdb060d8346c10360c470f7d8231c3e021fa50fa285b4c149a099505b687ffc11fe0aff0b8b85f5c17ee0e1f04af824bc2fbe1f591fb0481fe10021fff040487c0410362323060d8c6fc15f6174706c687e943e8a0b6d14dfc200c125d31bf84008304c7a7e0c1b0fad82bec13121fa5040485b4c697e1f00965fc9f7c6a1534bf850d82c6c46460e1b0b8d8291c170e2b08979fc20041d4e0ba7060d8226c103616db15804f4fe1002081b04c38311c3e020cf5040483132427f08ed06318f8dc707e0c1c931fc3b1c1b8e0bc7060d8346c11361f5b06ed87c6c63e5383f846189ddc17c5303f86098336c44660d1b06698c2824fbf08ed06098a5bc1d6a375f0bd8836243eb608db066d85b6c18360e1b068d8226c128e0ec70bd3820ec1cce0a87046382e9c575e0a9318d78272416da0c1d05088babc1cd9375f86098e3dc52be1f131b3b85e8c65b6357b0fd287ec42da628ba94afc200411da0c1317b783a4c5c3e289f060482024771e1f01040d8246c3e362323060d8346c11361f5b069d836ec1bf61f070ba383a9c160e0bc706c487ba416da0c1d066482e347e9e21e30f6a8214c122a1f3506cc85edc2f1e1f0f05878213c151e0a0f046c8f81a513f231f066c8dc7c1b3e08f7150f4dc7e2f6e178f0f8782c3c109e284e918fc21546a3e0cd9148f4d47e19863b3b1fa78e7da523f236f150f82bdc129a16f6970fc23b41312360f16e187d6a543f3b3b1cfb8fd3c4e5e178f05878213c1d1e098f04a68e13a403f17af04a682eba5fdf08010631820242fc61f010b9e8cbbc73dd3def8bdf8253414fd35ef840f82534183d39ef84008240c16ea0c8707438306c2e36081b04a38331c6b9932ef840d8246c18360d1b0fad837ec3e0e0b0706c4824541992398897b7c304c1526304f04338ee3c1a362d0091b7c367c10be094d062f4d5be76ae350b066c8c5ba52df3c19113b4c5be100226af058085ec41b121f5b046d8336c2db60c1b070d8346c11360947076385e9c10760e6705438231c174e23f111d78aebe18261f131d8548ebe11da0c130549827247be231af1f5783072635f08c31f608294a7d5f27cb1757c318c7c2633089357c304c44ee0eb51c7b882bc3e2636770bd18d5ec3f6228af86c4882ec19b520af9cfb8d83c16e217b7159749cbe19860dc318274acbe3dce084f1f178b40418120d1b05a38b83a725f0857070787c3c161e21189f17cee3c609e0e930bc78215c161e3c2e9917c7f6449ee0ab89e17c2004659e0c6505328259412de36cf0631820243e02081b10f188c8c18360d9f042f87d6c1d4e0a5506c48fd3c1696173105c1834cc179609f49b67ce43c1b12173104388ca3a659f384f042a8ecec5e9e268f06608fd3c1986098f174783a3a7e9f2e2104764bd3e10020c1304818318c10120be30f808330c10a6081b048d8306c1a361f5b06fd87c1c190e0b0706c4824543daa0cc90f9a85d4416e92c4f8f808d13e16da2dc1040d4e13e191e)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f010b9087c84b5920b6d073682b4c11a63836ad64c7d1c118e0e1b068d82fec1c0e0d15046a5f3265af6296eae64c200411da0c130b928334c152638d7060e8fd3c17ba173d06618235449ae09c8a064c304c9c620c050b9282b24110a0a8504c283b245c0e0d890fad8236c19b60adb0b6d8306c1c360d1b0b8d8226c1036179b0f6d85eec1a0e098706238251c1d8e17a706b38326c10760bfb044387e1c2e4e0c5b05438231c120e0ba705498394cebe20855066c82ed418261fff25c4906241c3e784905b68234c7c2578498fff82ddc3dde0e1f068f83a7c155e2d7b117c831d43ef20af5060f87fbc801224a5040f8390c1a9a0de2a5c4c304c3ffe0aff0f67831bc5af622f905b6831d415ea0a7f0469822fc7c260b7d200482ffc2f7e1f7906a68c99283130c133b848b5ec45f20b6d063a825d415ea08d30569913c47c2644e13a44900242f6e5c893e44c200c1a5d5c89a64497444ea214c89aa4494222e913080306f3552261c6e09d7052b8395c12ae27ad1f1487de47c495089b4889bc241b9e0daf3f088393ade131f792784c9eb44d8d77098fff823fc2fae0bf704af82b3c3f5e080104768304c3ffe1ed513d69bfc42dfe1f7913638200c125e680904869e0243d9a16f50721833d415c60e23310485cfca41244f1060182b4c183a178d05f2826543e6a1f01042e82302a4130a7504185882610260b7d058185eac3f560e33069985bac3fd6263b0b895e02618562bad05155a0263ffe0af5043f835341b7e40098406830343fca0822b7f8c200411da09031f0985e8c183a3ec10f9e87f8c18ba0a5d0f9a8230411aa0ad50f8085dd4164217d0baf8c23b43ffe6d71048688be411fe0aff05fb8387c12be0acf0fd785f7c11b20875397899ec42dfe1fa30bf1888cc19ba1edd072c8a6fae5e31fff2bb885bfc119a0dbf0fff87b54537e78f11a3c87bf489e336b504005e3c6100208ed048187dd41aea17d1052887c04142a0e0d0f9a8230410ba0822abb8c23b43ffe1f630fd185f8c446649310f6e833742dea0e5904e69ff84125d6d718fff82bd4d76208ff057f82fdc1c3e095f043f82b3c3f5e17df046c821d411da1fff293885d34129a16ff06df830341d860c1d0bd185f8c18da23a0a938c7ffccf6216ff047687b5418da0b153438830341d860c1d11d085e8c2fc56871847687ffc92620dbf0bd18dc54183a173f1f6087cd418ba57b186ce87f8acf631f791aa1833b4402a3f42b5d8c304c5af60b6d075a8234c15a671312498990c4ab6208d90507556c6171251b125588300414020c49054b8f50c142d51b1863287bb43dde0d5f046f82b7c18be0d9f05a783abc10063d790fbc835f47fc94ab1b298992c416ae0b77068f8227c1d3e081f055782fbc3ef232d8b258dacc41cea4f3124588c19411ed48b1842b8e50c61561fdf0f6f826bc494a6f318fbc89b1a9e6316ed05ff85efc187e1ecf063787de446c96b3184008dad443c225910bdb8824410ae394304178277c135e1f791b5c594c62dee0ddf060f829fc13ae348aa498cfa5411d971318476934842fc622330f6e83964dc6308030707538c66ade2cbf37088d42cc062643104388362467e21f5b046d8306c1c360987041d82fec3f0e1727057a8df52c863683104bf8377c119a0ebeb418d40c41c7e094d0fdf540c62e9a3f18b018d4344ba22631131a89ef44f92216f7062f8307c14fe73d0bde8c3a7c17fe080f056f9cf46176a0cd904768304c120644d1063a9734481a21fa5057d85bec3df609fb060d8386c1a36089b06ad87b6c157617bb04a382eec144e0cdb05638e96c1b12098905b68282419920e6d056987c4c74f25710ae68c304c2f4e373b060d82bec2e8e3392a268c86843eda1fa50ba38306c2f4e40d0a868c21c48e220d88a068c20048e220d8904c485ec43f620871066497444c6225c911347833043e425d5131a8c365c122e0d4d068b57546149e0c1327c887d1415260e933e48823b41d7e1f6f0bd78390c16f26b01067682874d0a20d3f063a8ae84460235a10fb68346c2e8e1f470bad8381c1b8e1f27060d8386c19aa0c1d061182aec2f760e67066e8818414323a3ab428c5b9414fa39690581834043f5608e9069983aac7ef94f91be4883afc3ede0e2f0bd78390c16f2207126c89e2441a7e0e930f729ac0414fa08e912625364611da0c130481831d446021f6d068d85d1c3e8e173b07038306c1c360cd50faa82aec19f60d0705dd8221c144e0d9d070c833143daa1f130b9a87ba415320afcbe48c35341d1d5c9186098b404168a0d1b054982d1c118e27cabc48c23b418260903054985b4c16da17470fa38306c1c360abb05dd8289cae230e191c8c9d4428e231f5b066d8306c1a360947046389f2c7615631184ff831fc1a9a0bbeae88c38dc3dae0d4d04eb5d446a222691106a6834fc1c5e7e1106675a446157e08af3f088273aa22308cf049f828bcfc231f9118e091f82dc23090d131f9d48491c2080906049ef84dfc21fa51a85980442f620d89046d8336c1c360d1b041d87e1c118e68e104008272416da0b4105c682a34101a6de0b008ce3fcc2427dc0bff0c30ac41ae0a2ab7f0c7bec61fe0d1b0bd88336c1b1147e198789f782f7c30c8705438306c1a36081b0f6d8336c66a60d88bef0c2df4102278e0b6f0cc3e418ea4ce106098240c15267dc10bd8836243eb608db066d82b6c18360e1b068d85c6c18f6083b051385c9c1cce08c704838376413920b6d05888a7c41b1a2dff0b7e8308c14a54ce1860987c4c71fe17b114575138610061fcebc70cce2415a158e1842187e4ad1c3268911f852386120609890fad8236c19b60adb060d8386c1a36171b040d82a6c2f361f3b055d85eec18f60d7b067d8261c188e0e270453820ec1676097b05fd87e1c2e4e0e670f7d82a1c118e09070fd28d42c47e20eb521d08aebcfb8217b104e485c4414220b750400823b418260a933ee082c042f620d5104e482d0416220d41050c9be84189a2dff046a833d4183a0e0d0f6e833743f86) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7e050494838a417e20df105148feec7eaa3fd90f8083a141a360a1b0549821ec2ece0e1b045d924163dfa08ed05ac87b4c2fba0818bf02c200412921edb04ed8376c18360e1b068d85d1c3f760d47048d87c04fa721efd1d3c5081611da0c130481977e412520e2905149efe416da17470fa38306c1c36081b055d85eec1c4e08fb1edc8286414b20d8506ac837743e260a02bdfcc23b4182609030fd28d6ec15f61f13060d82aec75495df984a487b6c13b60bdb060d8386c2e360afb0ba387e6c3f760d4704dd82864bdf27d390fd257be61826172522788c02416d956f984098336489c217b7379c830142e4a64f92e9c9d224a9f217d322dc826f43e7e6d590b67553e613fe6910b27cc7c141d0a45790538943e4129268b91faa543e6100208ed0f6d8376c17b60c1b068d85c6c1b360d3b06dd8281c2f0e0c2705938246c1b0e09bb0f8082bd41c321f21252c823543fea099d0411515e6100208ed0481931e412520df1120382db41a3617470fa38246c180e0e07060d8386c3e020abb05dd8289c128217410fa0838641d320cfd06f683a74b9b14c798400823b41826090304a48fcec3db609db06ed82f6c18360e1b068d85c6c1cb60dbb0ba38309c16b608bb05bd829ec13760d7105b6827641c320b0104a085d0411a60a09074c87ee419fa0ded0ff4516e618265cb904a487b6c13b60ddb060d8386c1a361f7b0ba38351cc572751105b6839b41ca61f1306c28d804a5720a252bec54ae61bfa3542b15cc304c1ce23bcb06c2572e6125274b91f5c8fd52e97351113a88922e47b720c85048d9a2e61a362406a45cc2db43e8e0e1b047d836141d262299382c5bce6f6721fa5057d8306c3db63fbb04a45ece61c5209490f6d8276c18360e1b0ba390ce61a8e7d39ac9c82db2ba730b89040982fe4100a0e9f0ff78353c2fa66d58ac9ccc14c182569398fad8236c19b60adb060d8386c1a36171b040d87b6c14760abb0bdd831ec1af61ffb04c38389c114e0b9b059d82eec11f61f87051385c9c3df608c704838252460663fbb0b9282db44a1a74890bdb9ff6280730d4505b15ff6615ea0cd928ec9138497b23fbaabecda44416f2094f05e782dbc3f227de0a5ecc30142e4a0b6d1203821b4190a09d915ac96764f91261d9276c87de416f20caeacecc347c1d3e50d90fbc82abaa3b317451a8658766b0b20c050b92943648db24ed985b68901c4a1a0e85348851b662fa642d905b68901c4a1a0e93074283214d0b142d9ba6c9b364480d5cd98fca82352d9b30c13062983032e9b30e71386c836141d260b6d12868f81c10060c2eb86cc3a14480d50d9840082e2410260805074f8307c3fde17d3125297164103e6d5906a7882149ab2086d053887c041be2172904a88ae22dab308111b4b5356610021f0507428821410da5159040a929643e023ad9070c54566100208ed050682e0c10460ae306f6826741c4608a3046a839bc3f2a1f2112ad52966120608150ff28324419fa1ee9074c571661a9a09e306f185c8c1c863765055787c141a9d58599cdc87e92d0b3751128889c1664f8a35a518188ca1c1cfa3d70afccc39241a9240c906e982f4c2fa60dc5041283894124a0d2505da8d42cbb320a4ea1ccc5b447f7a0ad0aeccdf324f25248a90bc79f264ad326999054b9f464187d6999864782e2410267d19047083384189217130b75838cc17660ad0ab4cc380412020c3718c08255c2dd609eb071985ccc11161f2b3c4c5f2663f620d890fad8336cee320c1b068d85e9cf7d1789984768c514658a0b83044e827b41cba0c1d3b8c836242f620ac91c7b5dc663eb608db066d85b6c18360e1b068d8226c2f4e0e67046382e9c97d17d19b3349d7a41b121f5b046d8336c2db60c1b070d8346c113617bb0bd38399c118e0ba725f482e0cf7d2084f04768304ca8320cc3076182db476160a93060e85c945c0e6fc9056985f8c3dba0e59200c8e4baa83340193c0c82c3c441178198b75838cc1a9657e906328299446de0a54a00cc204c10d20e6905bb839dce65217d8abf4c263c1d1e094d17ec5efa618260885056196aa297d308ed06098fd3c17c60c1d37e48fb04607e37c505495d7a6171208ed040985cc42f621fb1043882b2471ee0c1d072e9d5a495d21ff905bb87bbc155e081f060f8d7bcd5d20b43126c5aba6a6521fd8a574c204c182675690b8985bac13d60e330b998222c1666170b0f95903a4ced20b8314908fd3c1a363b0b0f898ecea81d30e77075785ebc175e201f04f6823947af16769861c87f6410d228c5059c99ca413da08e9064e83404131e0e8f04a683254461d7569840987ffc2e0608830641831bc2f7e3def0fec82a2c1d1617330559834ac2f961ef504fa85d941359666984768204c1826752137f09e6a42e6217b10fd8821c415920cc91c7b8bcfc183a0c631fa785f8c6af60b83042985b743e263d3f170f8306c16e20c0917f78216c2e8e17d105b682a441b5a0b0f21d487c0c19060c6f1917833ba87530b89040985c4c3dd60beb069982acc1be60af3126e5e6a61b121f5b046d8336c2db60c1b070d8346c1136081b041d8399c150e08c705d388be4d5521fa4ad54caebc15256aa984008304c16da3b0b0b698c6bcd1c237c3170f5b2a61b1208db066d8386c1a36083b046388be4139168a996608a62291530c1307638271c4c7e0c1b070d87d6c15f6174706a38914c1b1167298632829943dde236f062f88c3c12dd7329940285c4aa653088b0645838cc1a660a330b7582d2c4412081f060f8d7bc6eb17929863a9a8a41d8e09c706e382f1c18360e1b068d8226c3eb60afb0ba38351c1bb61f1b06c48b54c13116a29a5e487d6c11b60cdb056d85b6c7c260c1b070d8346c2e36089b04a385e9c10760bfb0f7d8231c120e0ba737e487e94b99217b12be45bf261826098513f882db2af930c13056482db4761608d3109f89f2a979308ed06c4826242f62087105648e3dc183a173d24e48306c1bf60a0707538345461ae17e2a4e4c20041826081b0f6d8251c66a6) (ReplayFast.packedGroup 6 0x4935871985ccc165616eb043582c0c14fa097d1dc2538d6bf324514bb1ac5c5451015635920382522cc6b17ad0fa287e8c3da55a35873e82c0ad46b098b06c5838cc1a6617ab0b9587bac63a95c358b99821acd3a94c3584be90d542e25543585d987ecc67120e330b9982cac76914835a9aa83622e06b09f929ca540d6bf324064b01ac200414c209610f8057f5615f21ef9065753f5616060e7d186055f562fc65bd50ff151f562fc653d50ff156f5611da0c130fd18318cf52953d584768304c1d860cc32eeac30742f460a92a6eac23b41b8e0da70bf187f8c18c63980aceac2bc4e52969d5916e82c0a93ab0b890fb9827cc149241d58fb8830a2fdab0c130fb685d1c3e8e0c1b070d85e9c1cce0a9304c28330c635e2920b96ac381ccb2a0c8eb16ac304c12920d710bed8226c18ce0a93066187fd2c9ab0ea705d38306c1136081b0f6d85b6c63e550d5ba908b002c1ab1f733caa838cc14fa2ef8b7aac31d4a7294f55874798514149d5755988d83622ceab0b890f7885f2487315b5584dc88cdc1d2209c10b6854d567eaa087104a450d5613fa2c68beaac2514ff0a1fa504c48ee843df5555591808346c19b65b94bcaac23cc2e661f2b194252556171209c505228292411c20ce105685795613520908b72ac390c15c54e55866d9ee52ecab0d87042382bd414194655841085ca2f4ab0b97392a9895494ab0e2521ca5c9561a120a250b84589561ce60d7305b9838cc2e6608b30595821ac3e962f66a22ac20047c2623a310f19015290ab2033040089f0c44664055868d826241b120ddb0438829c412920df10f8051e561b2a1f00bdcad3654b72b0d89043889b52972b4e950ff15ce569b2a53959bf48ce84cb2943958692888242dd6285111125365610020e6106b087c02cb2b0dc706d392652f32b33a106e3566561afa1f18b4cacd02476514995847693a5447461fe3066a82b5417ba0c5d060e53a565e5208ecbb4ac23b418260a6304319ea56183a08c305495aa561a6e0d7906875ca561d620d00a94ac26a447096295916a88c041a36091b04ad8336c154e0d8904c489b54b22a080106098c3ece62a17f11edc82fc412520d710bb6825043e8e0e1b047d92c543e260c531fa785d8a962b3e5506c25cc56182609490f6d8276c18360e1b0ba38351c2eda0b8d0469839b28a2b406505da92452b22b1fa514cc8f412922b4e1505275c456171217ab0fd5838cc1a661f730f798efc29c2b17d32ff29e8542f6e4c15340a5e856464671a52c0a5a856102617ab0fd5838cc1a6616eb0ff585c4c12fa58e0a60ac263c2e9a0c8eaa0ac30fc2e9a0a7ea20ac7f7c2e9a0c7eac0ac9a041001681584278323c3e1e0b0f200a58056b2721fa4a00ac336410ae348aaff2c204c10ae65e5057685bb42e061f03068982a5c187e17bf1f7f8338c2ed60ceb0719822cc14661f4b066c8d8ec667165e5b6b285edc19b249e4acf2c3b04138209b8a4f2c204c161e54e532189b39418ca0a6506af8367c10be0c5f052a8d2e41a961f4b0581838cc116616eb06758378c13c6099312fc5b396ca62209110118da1aa9cb080121b28306c3eb60d8904c485cc42fe2080904a48376c1a36091b0f80831c496ca0c6504b28367c10be0eaf04668951a96cb21ff1a45826bc3fbe4f08a1b2c7b6c14767e6504a45b596184a1f7905bc85edc161e1f0f26328346c1bb6093b04a49f994c8623d4306475f996100208ed0bf887eb413122ddb0fad8306c3ff6098706238229c19ea1f8d05ee9719416421794ae32c5ca465824038a632c200412360cdb06c482624c0ca64310404830243e020c710657581967a862206a032c2e2410aa5a2507008240410921fd7061b838dc2fa6632505da92a9419b227ad3ad29289418ea0ad73cd2916941aad75a584eb97444404609e2a2d2c3024934979a5ad529d4849d4a49a584c49c6963eb60cdb060d8346c3db608c71819825229d4b17f104a487b6c18361747108394912b54b09d72e888be62954b08013b928346c12360cdb1faa8362413120949053887b6c13b61f01060d8386c10121721049085d1c3f760d4704018395cfa721efd05ac5dc961bb60ebb043d8231c1a4e09491fdd85c941006350d072b58c9618260c2505128d08c3ef20b79068d8255c1aae0ddb049d87bec10ce230104a483ad418ea0bf106a282b5c3f4a1f0506428295c15267de104368ebaab44b084f32125a89612ea3514a512c200446022ba1068d85d6c19b60c07070383624131247c51be15909610025dc511808346c1236175b066d8301c1c0e0d8904c491f143e020df11e525df162ede1f6f06a68d2e28f8b0801058087d0451321f550fca85fc41812335319c28f862bb8b0801075a831d412ea693906c4826242e620b713122824342fe2752104048302412921edb06ed8306c1a360dbb0ba38246c3e020a7104a085d0418e22299066c949141d260a4f040985f4cc68a65450632825943fce0d5f0bcf8217c1d5e0e4318bc82e242dd60beb071982acc17660dcb0bd582bcc1bea0b03187882ab43faa207b052458d16103e5d39320083a1419160d990699821f445e165458bdb85e3c9c8a0ced13e29f9141a1e1f2330a2db9141c86090ebf22c7ffcf0121eccb722c9eb415c54e4586879d91610260e8f05478243c539a27ad0721929162e260b2305715491659f20c12b122d5be4840a670537c29fe14808a37db060d82bec2e8e1fa507148252413b60e1b219c5411616f20d0eb022c5f4c149d40459fdd99a12ff0b0bf104a28be42df0b17250f8283a1419b222990bdb97c14ad0a0bf104a487b6c13b60c1b070d89ecc1a8e0dad07368394c149e17d310489ba1414ca0965062f8217c1d5e0e4306a68378c72e20d0cb742c3a3ca5720d4d04c755a16f90a66858400825243db609db060d8386c1cb60b5b06b882c0414117c858609824a41be20a2913d98306c2f4e0a9305b68901c2e8e0d1b060d832ec2f760d6724825fc1612fa1f92af82c3a7c183e081f0be983534460d670584008304c14e2))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7a1d8758832c453216a1d86da82c5473ba0e54a90ec204ca03a754d06f188a141086171313629507613d60beb071985ccc15660e73059982bcc8f69501d8bb582bac7ff20e330559822a414661773121255fb6171208430482825f43f260ead1d3552fb63f6a0a8eb9f6c5be4a06a2c010bd38319c1836089b0fad85f6c891955ed91089a652cbdb0c1306ed8231c57021f2d04b6527b61026176b249a823aac3db098f06a689eb4fcd95eeda176820242fe21f01187c825243db609db060d8386c3eb60b5b040391f141b1142ed91f882622f9db0c130456826fc3eda0de50ba387d1c18360e1b07638221c91db2c9917e25c3b6154a5f6ca876c7db42e8e0c1b07639d232bedb1f0f0fc78213c3dce08570bc791db61b1e230123269e6541a364e9507039d23410066d6cbeb6c8a6411f2456cb6b6c293c2fa6696d2cb688a648adb50451b00834dab2db546d36365a5b611f2546d110883a3c199a4e6d3f36c378c3f060c4313e2539b62ed608eb3136838cc2e660eb10658828cc3f66381919f085b42c4db176b1318838cc146633e0b636c34dc189e606cba36c390cc659546d8fb9823cc15e60e330b9982acc2f561f2b05f58c752c0db30f10fc79feb6151e080104768383c1b1e230123268ae844f5a0d1b0bad8336c180e0e0706c38391c1b8e4cad0552826943e4a0cf90b7c96b34e91a0d0f048793d5419ea0e8f07218388c1146098f319687bf4b95a0e3304458212c49466301050e8307451320e950bf28313474f21f00ae56c2cac2dd631d4a656c200413120d89136183a3c9e5a0a0f21968b0048f8a1f011680820241a1e098f06a68be629e5b08ed048182b64a25a5035066e87f4c58020a030fd38386c124d632dbc4694a32865b081306339d4841136098f0bed83534891a648d32868243c1a1e0d7d073e88512a25b0801281a82624114a0ca5160085e9c3f4e0c1b070d836ec3f763a790f8085f943e2208ed144c8b264183a0b9d06cc5b0b6186657cd3ae65d0b661821f99068e8d512885b682d05815e0b61a02286906305a0b610264acd18b85c0b62f220d911e60580b611da0dc706d388e8c9d2a0a63139487f8aaf9b0c130f9682c5c17ae0df7072f82dfc3efe0b3f075b831d413f2096d0ba397d34118d75cdb2e6957362f520d36b2e6d073410020d31059885b5c2f2e0c7504fc890641d1141cd84f38223cd59a0cbf06db831d413f22ad506d38346c62015acd92d085eead59b1f8f2a6652b36160609fd119454b3613d60beb0b9982acc16660af32866533363da250cd0b68553363f6e70cd0b9b832dc18ea7995274a9f532e19b09f93fa654336171217e106f088062fe9b170f2ba657d3618360d1b040d93654cc99574dadfa99d3618ea0a8ea3a6c2e243e560cab0b9982acc11e60cb305248d6041a017d4d8b9b826dc126e5e4d065b5d53616561f2b0655838cc2e660ab30739823cc196647b4a8a6c7b442da217e106f08e062bc9b464d3a86834da9c9b284906475d9364bf216e2ab26d1a341a01664d8703996528c9b0c753cca88c0457420d1b070395c32a49b0c130ff185f8c198627f0ae26c304c2f5a1fad054982524198637c4a226c23b41826478d0ff185f8c1d860cc3060e8aa241d8e09c7060d8386c2e8e0ca7106a82db28f1b08ed07538269c18360e1b04c383b1c3f0e0af5060e83b0cdb1b0c150ffa53636100208ed11808ae84f32a0d1b0f808381c1b0e0e47071085d541bca0be50747833d4183a0b4d1afb8263acd1b0de50ffa51a3611121f092dda82f0457f21f72b946cf9c41211528d840985eac10d60e330b9985bac11d64a44ba46c3794593225c2b246c33e474b5448d8b7c95d52f11b17ab0fd5821ac18d60e33069985ccc11661f730645823ac149624a3057155c36100208ed056a8335417ca17e523ca83072e61b08010fb082c042ec1430d8fb98b4141c663e04b686c23e4159a37d0ba86ca12c9b29550d86ed958d2ca1b34b90581514361b5a41d4bc86c2df410220834b486c2e242dd60beb071982acc17660af30b6887b442f223020bb06c274c17a617d306e2820941c4a09250692888242dd61eeb04f5837ac17d60e33069985ccc11660ab3075982ecc2de6090b044582aac1cd60df30ff98362c1666170b0f958382c15e60c8f0f879afd2f7eb17a92dfacae84e7296bf58b878313c3f1e088f05278215c18ae09e706c787edc1a5a757530fa8cf841a6e17a904fc8200c18324ef50707587d6171216d10f6882f843fc22018a77ac2a8467c20d372fcc9b5d4a5ea0ad12c7a82b041d020c60a97ac2e2419021f510ff08340414920ec106e4830a412920dad3c7acdecc3db558f585c482b441a320ac10bc88283c18c20a4904c082a04119259750556827b41d1e1743072e9215418720e230b6c8243c19721f053eaa8343adaeb09c106fe827a2eaeb08032abac30641c1e0ad91ff48283ab2eb0a1d053e82a7417064a751490585d61036091b0f8d8306c1a36089b07538219c178e4e9510f187f8cb7aa53b4a53ac346ce4eb0ddb075d821ec118e0d2728ec82522d8eb0b770f779a1d2e8eb1f0f0bdb9a1d2c8eb1f5b0bed99ed2f0eb0cad04a187e4ad0eb08570587946d2e0eb0d4b0fa5838cc11660b2b06758e712df6b0cd904309e952ef6b0a810740830e2cf6b092d241a51ed63e1208892ddac2e2411620ab114c85ced619860e0ca9dac376c1d76087b0f7d82d1c1a4e2eb922da82524cb6b17451286516d61c920a85300a566d617120af11f88526d6150e0b751180546d619b25d35166091ad4f26a74b504aa839543eca66b58be0834028d6b0d25110485bac17d60e33055982ecc1a960af30f68839543fc20be11d105d2d6ce6a30f10fb9823cc1c66173306a585eac3e562f66a85ac3494441216eb04f5838cc2e660bb305998b3042da16735aa1a85b428e6b663510895ecd612aa0e550bc08a022966b6335399ace4dc18fa2f7cb19ac9044866b0955133e83952ba6b2f7d04be8204c166639690b99827f44a85793584098352c2e96) (ReplayFast.packedGroup 6 0x6dc2b9e1c7dcc11e60e330b998352c3e566f9cb6e1ce7749b8709553dc183952ab870d25110485bac13d60e330b9982ecc1a960b332c7e9070e57426f82bf61d330c1cf20aa504fc85be42f1e7ac30be98fc52f587085705278243c161e6043218689b1c61e20c8f102c927b4ff594cc3928c82c3c918554c384258292c1c6608b30595831ac9fa948c3b4a185e3c10ae53432da19d83493da7d43064793174149e7e6d074751d0ec52a1725110256d0e151e0c8f38769c0d4a0695343871282f14ba867d43b9ca8323aba874e3506479650c151e08033bc19b564594a419caca1c27548ed9694390489050c10ae5e4319d099e0a8287085728219790eaaaa6a43166085e8416660cb31c9c85ccc1566699cb521c8c041a360d8707238369c19ea0e8f06099a874a33a39dd04c78255490ba7521067282a4c1a020e931c9b5410e149e60438be98f67280870bf106a285ee2bf07089127c15be0e9b2a0c8ea7c1c2a1413917783850782b641c1d678385279e17445317b838f68983f42da16b83acc1839e4109e0cd905da88244161e08573ac15b60e8c9a0c7522c15d60e1a6e09a93cc15960e8c9a4583bcca93a52f3076a8324015660eb7fa0eb525418215c41220b0f042783364d5060d36b741c2e2410260b250bc287e141492171307569fc12d50731dd19f052a0e19b20b892441828c41c6208490feb830dc172e4a553d2a8235ce4aa0c7506b9970d415ad488390488213ce2060a2507129dc0c166e31dd1cee9b80aee070b0f398155c0e14660cb3071982acc1a9617ab06558bd9ae6076afd218198c0ece9a0c8ea181c204cba6a6903071982ecc2f5661f5058182bccc1aa097d1f085a40e3ee616eb259e5c40e84060b3718ee8e774dc065e03aa368c3c2dc0708132d01822dc18ea0cb7348694cf4b8055a03bd9a90cd41caa1ed10b8a8a5841765420384d482c3c90055c038f6885b4417c20d9106805500e10d60a6b0b9982acc1ae60c732bfe5200e1712633d071987dccb95a0a6b193882acc14920c7314c455ff63e1253fd044451ff617de6c750ff756ff63f6e0b0f3cfe52ff61b8e0da725ca54ff63da216d106c08f9c2fbfb080104768298c1cc60c1d062e85d541c421f94bcfec215cd3f959fd843a9bed2d3fb64fd0612834dc11f20d790bbc9f3f4109e088f052785e3cd5fa090f06478343c6742602cb57ec21d4a86a21c91ac099e72c5fb0d1b06d39b3f2f9fb0aa1043096df2d9fb1fe30bf18270c15862a88b27ec213c2f1e7f7d069b563f610ea50b50f68825541caa60fd8bc099ad281fb30f130fa5fdf6c6fa0aa104308cf841666173304f588824a73a5b7da5be8b4249ab94b7dbe2e8293ae6fb17d324f69f9b2c6fb0cd9279e921f41352657d0527535f617120a4905da8d602cafb0b890be98200ca57a521d044487c243f020d810f989a1f41c661f73060582cac14920c190be4823442f661fb30439834cc2e6608b3068585e2c12d608eb05258378c13c63f451ec285c146a8a3050b43ec2ed4c679487d84d4901f4c08a435d39de501f616561f2b065595a741c661733055982ecc1ce608f3065987c24fb7a0d00b9dedcaf41a024dbd295e8293afb7b0b890bb89dcf414914dbd844487c242ee20cf1052794874a97a41bd071982ecc14e6773d05d8506f6171208130fb987e2c149217493b9e87ecc10e617330459823ac149623f8b95ed4e74149d52bd873985dcc6e8a0e33055982bac1bc6334512a2552f6b17a17731ba282accb33958bd85c4822243e120cb10bb8829243ee60e330bb5884c473894f3d84d49ecf2ee7b0b8905a487cc47ce208d0bd9edab74111e435d2c9e52cf6102661f5299ed30d46711633d85c482ecc1ce61ed10b68822243e120b4906c082f042f923cc0ac9ec383c176a463d110485bacacba0e33048782eccd3ba1ed10b6887c14a59a0a0ea31ed6f74ea9a565d3d2e8323c6fd2583d0547974d4987a0889055895932987b0e7306b9838cc2e661f730fd9987d2b07b08ed3cca88c049d2a0d1b11d195f741d1e4dd506f29113417ba1754abeec26c411120d730b998b6b2b7bb090f34ee87c14141e2301068d8371c1b4e45dd06478e9b4763a62550b7a962728bbb23a3274a9a3743fc569ddbcca88c04440a0d1b06a48369c43920c8f274a8c9a43fc61fa504e187d1472117add84e182b0cbba96addb6ae90d74f32a2301068d8266c1b4e088f07079cc3415b24e9511d18283c3fc60bb5346ec23b4d6ba475d0487980b413860dc3060e83a3c1cba0c63228e968d46351475dbaa6959744412442cb5aec5eac14d60e330559831cca299435d85da87e4466c216d0b6aed9974f2b94d5d8400823b41aca0b650faa82e7af2bb2301068d8381c111e659507078323c15b2087510e48283c2fc254350f6855976a83a16eab32ecfd84111e7c5cbd2ec21d4c4aa3b1d10e4836c41111525d84be824144c75425d84da9d832f8bb539506475717613020c81061a5317646020d1b048d93952c8bb0e7511805117611f20d36bc2ecd804a089585d84fc83a22d0bb3ad50f805217611da17ad0fd185e342fc616dd13e157e7610e209c8b7cec3954866a3d7cbbcecfb0450c22920b3cec36d473ba519d259a9d8d41ca94b9d871b85cb4172d539d8519832cc1c660ab30bb5832ac13c60de31ec289c42cb3b098504e4516762e8e3a510fa35667615d63ce0b4cec27ac19560db518ea546761b6a39dd218e50676136a69d4bf4ecbf14110e6e9d9a6087db29d3b0eb113189f9b2ad3b0b2b0f95838cc2e660e7304798b0c2953b0e0728765ca76fdaa0948a94ec5ed4e8e9629d8fb68ad442e8e0cc7060d85c6c3db60a5b0fe8820c418a23210ac4ec23b411121f0904d8832c416e22fa91d9497f541a1e098f0731820b446020d1b06c38391c1b4e27c3067a8f4542dba17e2a18ec36d43e2a0e54ae8ec28cc16660e330b99839cc11e655eca28ec2e241a4a22090b75827ac17d60e330b9982acc1ce60b33057982224f43a1f08ab0ec20b43ed9661d8f80884041d35)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6f82b805d5bcc189e09e73df982af43e2e08370ffb82c7c16be1eff32f99becaf7e7088f25f956fce18ea2d090baa52fce87e61fb706c79a5cc191d43f38f8787b9c2f6e0b0f0bc78213c10ae65f39424917ce16561f2b0655838cc2e660ab305d9823cc196630f116609bbce2da268a93b79c36448e9956f3860987b9c81e61f2d058b8375c13ee0df7050f8297c1cbe0d7f05bf85dfc3efe0b6d0ba38231c18360d1b040d8381ca1e64d3305ef543ce18ea4d953e76503ce10025373057085b8411ce16e70bf38305c112e0e9726998385c1bca0c751f9054dceece60df90bab85ddc3eee09ef06f785c7c3e3e0c9f054f9a5cc9a6617eeb4b9c31d43eda174704638306c1a36081b07638381c9b2a748cbb39deeccdf667a730447909caf4e708ed060982a0c13060a3f3346831d49c654273b63987ea4a8e608f6b639c7edcb0e60d9f2a39c31d4ea1a2301068d92a72b0e763133fd9839e413f20c8f3a8698114f4657fb38647831d498b96fb384768304c1b7a17bd041f831d4fd397bb38bdb87c3cbb656bb3873a99174a3660d1b314e8336c154a5b94aed9c213c2f1e08573ef19dc8c598165b384eb85d341c6d79b3aa0a82ffab367441504ff5a6ce1d3e174d060f5c6cedb1a2920a8d9c39d44a326034a0d9c2c3cba657eb3840094acccd660b6d0fd69bccc129166b38fa38231c1c360d1b041d8336ca6664932a959c200414820c890438825243f5a0b6d0ba387d1c18360e1b040d8311c1cce1f010710820843f1a633317e085fd440c16f33a99987f6c10760c3b060d8386c1a36081b046d8211c86660e88a999c21c4bf0563338542994ca8667080905469a172ba6708573699c21d49a67546d18789c04cac65653387428bf028a672eb90fd682524130a5f9ca499cf88c1d1171338409827143f0a57ed0b895f8ce118e561caf19c8c8cb0296e3386669cdf29c676e9d0fc35d8ce71e22724ab19de88c9bc56633bb71974d459817a33842a95b4c109e178f058787ffc19b236a105279b60c10ae4bed0547974d4d6a662e318788cf847e2a0d37292990674f01208030bd582f341b9a0e0f071985bd4121a0c0b29e9830641a3644a329da8283aa7a7080104768246c19b617fb06038381c1b8e4bfd11d18362413124e9520e987c043e4208d5062e8345283a70801047682c043e8208d505ee87e52ada71f63066c9d94c176a795304ea82c3c109e08570bc7927b4d6a674d325a99534c1a6d74d3b2699534e44225e52b269c34dc8ea65035067c85be41a1e090f206985bd4b92540d387479b95416461f233b22832b4120a6a1520ce51d4e9e26771330f683a3ad6a75ce3040952d4e174a0aa5128c931741d1e61ed384990bb4140e08090bf88306c61f22380bca9c2c3c109e08570bc79f94c1a6e08032a36981b2fca709a92f29de88c63ba33e126f15d94e1d6a0c7526c99114c161e0a8f0bc78213c10ae5253a0ce8200c2f561fab0719834cc3ee60c0b06858c3c4b145445384098213c151e5053058987f5c80a55053842b82c3cff2540538bc79fe4ea12649ed3bc98cf84edc57793a0ce85eac1c661f73187894e4c1a6e0cf90b7c9f64aa7275de319f0940d41a6d7d9384878343ce8da5c92a6c9c2694174a2c010bd38219c18ce0c1b068d8226c3eb6091b0bed85e3c161e084f05479424c93da085720ce9778c67c20d3739f699234cf6a752130f69df14175e5c93840987ffcf012419d0f6685eac11460e33057185bac10863178b849d7bb4100150938519832cc1c660ab30bd5832ac5e494f1384d294352ee2709a5160085e9c10ce0c67060d8346c11366474b989c7b541bca48ecb189d404c13a609a51600830cc2f4e086706338306c1a36089b0fad85f6c176a4112b889d3a741a02407d2a5e5044e109e085725095784e11f209a936869c84ca04630310581838cce0ea0b2b15a45284e2f1e6212b909c23e467c25402b109c3364161e5de305508223cd5061fb7069b9d48474b667b5052783a3ca08a61ecb809cc774598150138ba89ae0c1c12084f05da8223c3f6e67e2bbf1c31d4401157e385629ba0acfc761230bc783364814608573c719f78ae7c70b2b1fb4838cc1b2233f8bef1c2c3cbbc77a232f019378e2da20d910bc891d34bdc60e330bd58c7541bfa0beb04f682acce66a0af3277157b8e14661f732771d35f41a0176e3ae9a98b8c1a4a22090b7582fac1c660ab305d982bccc3e962e3840990c0c61e25ce38fb982bccc1aa0e33055985eac17d62294bc71c2a84161e5f6331918fc54191e17d3063a927b4151d5f63a7b198c0adec775cd052753d8eba6a425d05c490674d46a17ab0fd5821ac18d60a6b0719834cc2e6608b3055987dcc13e60c0b0595835ac2dd60d0b056583aac3fd60a4b06398c3c4100658a3271a97e643ec60c8f07079ce8c178a6fa30524837242f220949056887b6c13b60ddb0bed8320418360e1b068d8226cf05a1f5b05ad8371c97fa23a306338330413125bd53b4a82822df470b89040985e243fc20ad105609e0b41502711507568c5e2e7470dfd04f68287414fa76a305929668c3fc20ad105609e0b41d0209812cba5668e1712081324aa829242e26178507499e1d41a1e0e8f154491152ed470b89060282b14faaa0d0f2e51829242f2217fd33aa830a4b6aa0bad04d15728e17121fe10fa482b44b8ba0ac13c165128e171270a336ac5628e171277832aba9c28efbc20d051a845828e16fa1718a051dd48c134217a1042b83404ee470a330599832cc1c661733055985eac13d60cab05878c752c6470aa50b7c8fc54161e090f0be99bcc2ea47085705879ef0c1a4a22090b75827ac1c66173305999408ac2470cd93f6182a8441224023073c828941c4a085729119070af4470bb30639838cc15660a6b2e565488eae065023071982cac2dd60b0f2a1a99f0c9b86174b0b99821ac16060a4f1c418e9f413d9502385d98352c9b854023842b82c3cab8677c304fc95f0aef8767c32be1d410c838567c3adfa8323cf78754352b819cf0c61e2) (ReplayFast.packedGroup 6 0x6f0b206d9436c107a17e307538369c18360d1b0f6d82aec2f760e270f7d924ea8a7763030430964eeeab65e52b49dc36943ed9493babed984ecc5b67a3ab09dc20443da2095d05d9827b41c660d1d06058812410060c18bd1dc5c3c3f1e0d8f05078ae04bfb60bb3071987dcc10060e0f30ed835244f02179113c08372412920a850fd282e14128a2eb90687836b493a95fdb8f6885b443fc20be1381655f6e67c20a33049982ccc1c660d330b9982ecc121609ab06f9823cc141672db316d85c3c3f1e0d8f05078ae0410060e0f3f6d8b4dc1a9261db84a4996d45d717edb85c487d443fc20a4906e482524150a1fa505c2825145d72450d06875cb6e10226a9b31cd58b6e10067782a16dd036c544a50daae6dc3714104a0e25110489ba413d60beb0b9982acc16660af319f093332a1b75d3519f090c0a81b70b2b0f95832ac1c661733055982ecc11e60cb326ad5ed6e1b8a08250712888244dd209eb05f585ccc15660b3305799356e67c261f4baadca12419563f012a8d5156e12160d0b0719834cc146617b319f094532c2b70b7d04089f96ed4b64c5b071982cac2dd62a2519c49b66cd136729b2e8d5a96e178a4c5b07198302c16562a2536ac9f7843f320c18a62dc2eccdd366d9aaa2dc200411da0d6505b28397c3ebe1f9f3bf182e7aa0b70d4d384d5816e14920b2333aa97e6eb3ca36e904dc53e6e10226d9b05d985ecc3f660e33069985ccc18160d0b06d598e6e183260a304ae8347416796d9b856887b441582782d07408260493360e33066597a6a93370c0b060c9828c16160ab30b6597a6e116a790cb74dc2ecc121631e90568826443f32782d07409828ad53708113a1682b42e5370b89040982b14108a0c45052485c4c2fc2649b042c82b42c93717b306998342c2f325994b44dc204c160a3820b84dc204c1c8633253b265026e3ee608f30579838cc2e660ab30bd587cac17d62a25221656c6e1c3a0d1d044c52c6e1a3a091d061c54c6e10020ad5066a87d0445855d1baa6182c92da3717913b795346e109e751bb2f9934caaa370b2b0f95838cc2e660bb304798c3c4dde5711bba90898fcc9aa57d4a08dc5bd43dce170f0fc79306cee2617b70bc782c3c109e085737859c02c151d721b8fad85b6c1836089b076385e9c174e47d4a60ddbaacb03624e110488213c2f6e41b2ac0dc304c186609f92fb59aecce3d61fad0bd692fac1a360ddb061d8219c12ce7e332e2682a4c1c6a4532a5f5c200418260cdb04238369c9baa426b05498319c113617db04a4821c41d120a8d06108eb54eb1571eb860982db42e8e1f4704638306c1c360d1b0f6d828ec2f4e1f8705138399c1b4e4dd53f599de74b9d60a930fd19eeaab9d7080104768330c14a6292105f19c6cc6f8a172506ce83a341292172939da8208414e2758aafb5c200411da0c132fd5951ace2960d1b048d8211c1b4e4dd527359b9ac15260cc305b68a4842e8e1f4706ce8306c1c3673b50f6d828ec1cce087105388cd4c635e09493ac585c948ca96e6b8481910aa9cd70c13048187eb484d60a930bd38319c1836089b064385f6c16ea729ca135c23b41986292105f183674191a1ff4aa35c304cc06a081b048d8ae8418360d1b06e887f6c1bb60867229982a4abf570c130f8987e8c2f5a47ab1a27980d28f576bcb3dd5c200411da0e4706d39375490ba27c305f1833742dba17f5052682db42fe20c210ba387d1ceb160c1b070d831043db62585041d825242e4a09c8b755c5edce55609a504fc9c02caa5654ab127098c4cd3665e8ab955df2ac99560e9f34d99da2af957178f2295952ac99570c333805912aaa9570bff3cd99da2a8957712b301a8258410360a1b048d82c6c18360e1b068d85c6c3eb60dfb0bc385d1c3f8e0ea7045d87eec16f6092706538376c1d7608671180839ec170e0bd1057a9aa2aaa5709ff2cd99da2a8a57592b06199d82ab257700b0ba897a2ce2577acb3d158200487162eb90644830841a36758b06c38211c1c822cb0bd15c20041826090323e58322418420e293ac583904f0562eb9068d8211ce76a0a932215d972c2f4d782b84819972c11da0987076385e9c1ace0af538a58346c108e0da73b2a98a2ca7aa3188a3e5d2f2cb0ba0cdb35e5c346ce2954bcb84008240c14e20e713ac582884104269cb046285ca4147665cb860d8321c2e8e0b750bb65a72e18262eb9068d829ec2ef60aa706d382764808646cb066182a4c7b820b6ca365cfd3c49297acb84008304c12065f4b043682ca41252714b068d8336c14f6177b05538369c1d120a7107389d62c13b20a210bdc8b35419860a9322a585e9abe9708ed06098240ca29616d304699c52c1a36175b066d8369c4f8617e305f187b741b86270534a583a2410e209490f6d9152e18360c870ba389882d2970801061082822e297090324da5452e10020c1334259092cb0ba0c213ac583904cb160cc3054985e9c10ce0c1b068d85e1c1b0e0af537055092e18261f5b046d8306c1c3609870bd387e1c15ea0a93066183032d09708ed0438829c41ce209490f6d8376c2fb60c1b068d8226c1cb60dfb0bc383a9c1b0e0c67292682bd4c5aa0d9d070a50e2ebb1678f504a45762e10e20b6d104a83a22eb170801330e82d82cb1708010609831041c827655068d8376c1876086704a49967415255e8bab45834fce8160abebb45c34f4c625568bad45834f4d0ea65b3378556a2e1c6e6f0ab545d722c1912628b070a82032c51708ed076195ec414195c8b84768240cb0ba087104a482db4aa1a524d05948943410da0cc3070c8380c7e9e1ff506ce94c2ade176633142482cac3e560cab071985ccc15660bb30479832cc9c15530b84818258414c208bd070a85f8c3fc6176306e182764dc16585d04388252416da1f6d06a29010c1a520bd106ac87fa2dc170c8904065382e598240fcbb05dc82cee260df90bab85c7c193e099f069e934cae4170aa10b878af84c62669b332d99e6ccb3665de2ba05c34f42e9a6312b205c304cee260a9304338346c1236))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1fb30b6885e441b225ee2a28bd7474987a6486ac8bc2e14dccd69178b789ba0cbcaa0ac522435845e11da7add06095f85e1b6a178f0f738215ca88d761785209d11aac2f0e6304a288e8c1a361efb04638219c5f867274a90bc23b4afaa0c630bd38307418360c5d0ba385d54131a176ca20bd139c15421fb705878293c2fa617b7042785e3c9fce6fe6aff3c3364cdcd6fe78f879c39a9fcf0855066c8223c3dce0857337393b9c3e1e76e704d482a3c18ea55fb15d088c04544a57fb07478346c16560cab06f28381c108e0e33055982ecc1ce60cb3387d9841c131d6ee785d99439a9dcf08f93b73c34dcea1a0a8eb373c7ed43e1e76e3151282cac3e560cab071985ccc15660bb30479832cc81f94ce7bb718a8943e5664c739f15139e3f6e17b7307387c3c149e70e7a6238323aa1cf6d1b0b685839e10aa5f6737185fd9ea6ce0a8eafb3c2e64161e4f67842b9759c10ca08170baf8337ca8b616df0be99f59ca6cf0cd90fda826a485b57d67b13387cdabacf178f39338213c3dce4567069b5959e9c0e0a8ea2b3c336413520bb50f879599a92cf1f730479838cc2e660bb305998cf84bfb56e6785c487dcc6a1249d4ab33da99c81b67b5b05278a8949a0d6a678547831d49c0d726787048213cf8cd62678bc79f19a84cf6a253da35f19e2ea20c4f0fdb8223cf18e4e35041e85edc176a1f0f3623821548c9a0857066c87b9cbe4e0e4906a482e24149e0a8f0be98a8941656172b0f95822ac19560e33069985ccc11660ab305d982fcc1116176b0ff98362c11e609eb0f85832cc61e20a4930fa9856c141e0a85385383a3ca54e098f29da8346c19b6678306c49416c3f62090ea953c204c1826752137f087e94170a09450fa28343ca08a0a9333aa83a4c2e260b232fcd5c29e10e250d13a909b2a43dc22d36af93c293c10ae0a8f0be9838f4544a0b2b0b9587cac11560cab0719834cc2e6608b3055983acc17660bf304458212c2ed617eb06f987fcc1b16082b0479827ac3e1609cb06598c3c4c3ea615b05079f71c1002727507478346c12360cdb33c1836241312173105b89c09c131e505b048785b6418e236010f808343c198208a332235c09e10020b890409820242fe22a8b0f809c1ec1102090f067483184a4ba7ac73899827041582171305248bba413717dc785c485bd411ea76c7114c8243cfd8e0c6105609cb1c15a2098f0ff0978cc149223790fad5fb1e17c20e8105409eb1c5a6d76c7873887c141b123fbb14d45eb1e1c0a0b2505ec9c4cc518972c785c48370415820ec1056887f8414920bad0f868238c1a1964c78b99823cc61e178c7bda385edcde8e1f0f306383ad48e8560c78647833643dce0857268d5bd1e1c925f993e6483ad43dce08572bdd5ed1ef7ea6f55332394d1c1c927928a9a3de91c88aa714706c482624c28e0df104a48376c2fb60d1b044d8371c97fa0c6729ea5c51e3eb66d07390d5851e10020a710f808206cc2ea0c1b0fad9081413116647931f93a54e2357a47b93a8346c12360cdb06e394f4c1b120989274a97aec66a56c4795f0938d2988f085520235d11e19920970aa23c3364ea3564479b748f30a888f0e09126189f24850d684785c482c9417b208291b915811e2ef247b4a023c5f4c1a7a17b7042785e3cf70e1fff05c78363cdb0d7b878704823e4159a0cd9043a826a410c21ee7312a8889491756d8786479661c2f520ce705cb82cdc19b26d32acc3c5c3c19b26186a4c3c228cb3ca77b506805861e1a6e09e7062b8313c3dce0b0f042b8223c1b6a6a87072687edcc7756a878fc798c4c125a27fd38098860a850f0b890518838c4b3f96c8786ed8346ce90f090f30168343ac90f33e128dd5121e17121fff04d8822c415625bb50b66829241a020bad0428830a2de0f0b89051987dcc165633e10524822c412ba09ed258d8322c1a6617b304b98fdb2fa0f177d058e8af22da0f35c3274a5341e3f6a09a9286d5541e44221f4d0fb9838cc2ed60de304f18348c2e463184b083c7d3467c252952b4e9dcf47a514e078b879981aec0f0d032e6d5581e2fa67dfab303d881c13a617a506198da84fbf60d8f041e91932c40f7c0707529901af80f7ffb06c7919343ec617d3041e9f7eac80f65ed37fd8346c3ec617d33efd8246c1c0e0dc7041e95c32fff70d8f32c18293adff765ed068d99934149d57fb86668a89416560cab071982acc1ce60cb319f0822241d62407cbefdc363c3e1e17b705878223cabf769fb073c823e43f6e170f3edd5a7ee109e170f2f7d5c7ee3e9a52bd29ce94a5467c26c7aaf7dc33643f6e72fb062b87b9c93761f290bc78215cccf65e7b26bd5cbee15421ee70bc782e2491f60c310518838c4176a58fb2f2a82e5cf1f717a938dd563ee1ce62bad06b9523ee176a5de2b87dc200411da0c130fb68970c2e8e459d060d831043db617a70f80830841c421755074e8c2c43f5a17ad04a482a4c199208530706535ee937617a515c0997b43db60bdb068d8306c2e360e0706e387c1c2e0e73130747579ee199a767b29ce8cf82ecf70ccd29ce9c44accf709e73d3d519ee1bca0b34bd3dc2ed4111e5de30550834dc2f521fb724dd509ee9b2a49babe3dc2ed4bca55c7b8596834dad8f70af132be83402e8f71fc5187887dcc19e60e3304598242c1c163424b83dc200418e21fb119c8501ee10260c130f7e8200c2ffa4735070755eee19b267bb8647824f4147a178f0f87917cc13d973bb8fb889e02a7770cd9133058eee10ea411b197f5f6ee1a6e08010bd49e6ec1cc20d6104f38315c4f4179bb84f38315cd37733a13eb6526eeada66312b8ddcae849b2951bb84d494a54b3aa0888bf5dcae04bd771edb06ed85f6c18360d1b044d83a9c1b8e0c672bea5aaee18560a2b071985ccc14661fb32e015f2ee10020ba915c087b6c476226b1060d8370c14820e5b04b85a2eef4666312a45dc5f4c1a7a5703294e9784a81770b8106745fcee109e593aaf9dd8bf48e756f3b85c482924182217c906c0979528e7765ed11805ecee8a76) (ReplayFast.packedGroup 6 0x176b0bf58362c11e609eb0f85832cc1d1e3c1b04878263c1c86505b068782814e2664986aad7d66bc1c120c8f3cd7c200cbc5d59afaae6986bc191e65673c7d834dac35f592f0fb18323c1a6e672f073c833e42df20d0f048782e2410261fb504019e4bcd1762a25059585cac3e560cab0719834cc2e660ab305d98212c2fd61ff306c5823cc13d60cb318789c4ccc3ea3e01059285c4c1c0a605ab397c7ed4b65e0aa12ff356cbe5742452f041e8200c1c1e692f27b38b0042f4e0c1b0fad8281c1b12531b04c4514bed376427abc97c2a8499cd592f9f8a904bad25f778305be82044906e409b3f2d504be149e0c333087578bed05e0e790612828941c4a177906bc823e4111e084f06c785e3c2e1e0a4f06199843c1d6a0c752c1797cdcef060a8f206d92ddc9a0d582fb6438ae02d05f088f042785c3ca59e178f06c783364e59e59cf0f9485e941d4a2b8106ed85f6c1a36089b06e38319ceb9e0a4f3ffb9aadc97fa23a33b4a9053aeb9f1f6329b39599c151e0eb532035673ed17609a92f6787d8ca6ce5667054783ad49c0d5ecf8527830ccdb060bb505479036c96ee77832deb82be43df245f6b967c5f4ca31d52cf85509933c2eb20ba50552826a41b1e178f3ac79d53ac99f178f066c8363c1352554f0bd283a9457021edb05ed8306c2e361f070b839d53c3ec617d329b382a3c18ea56072bfd8a8941d1e1ed5059582ed48cf60e330f708da22ea9f697705275553eeb1e0a4f28c7830ccfe6e0af90f7c8343c121e6e4f20a7c3ad418ea45f705475b93eec9e1fb522fb5d93e151e23013cca8ae841a364e9504ad8381c108e4cb70747826c4176a0801047694adcdd6e5e5505a682dc419e21f7104c79363411020e4106808afa479821755051982ccc1c0a0e95071985ccc183a0bb305f98222c109608f3050e87b442da20b25205d85ce4d08d758f8be994d9c151e0c752f7d8a89416560e3305da9bb9aa31f09d306e2820941c4a0d25110489ba42dd609eb06f582fac1c661733045982acc13660e73048582ccc3e560e0b05798293c3f1e0c4f35879623cf11f0bb53f295623e9e1e55cd1f8a982dc10ea2cc11fb0942d43da252cd3bc153c3e7e2a0d3704478323c2f526f633aba9dcdad61f0d0314248223c9c9a550f1f8a834dc2f526f633b9b9d43e10065576aa87c2e24ec0e7b5b19f087b442da26f3b05a48d604e519610f84f39ffdcc16e1ee7058785edc941e08573d0797adc191d7a0f843a85e3c3e1e5446a507c382413525c0f042b85e3c3e1e55f6ae07c323c6fd208570bc79a03c15426595068d8231cd275680fb8078346c8e75700fb3269a5dc2ef20d793a435ffde3e5217a915c0997b42fb60d1b044d8319c161e17b70f7387c3c10ae178f069b957dc191e6737396a93adcd52a6976aafbc21d410c27f3aa2fbc2e24121e0d37068785e3c10ae09a93f299ed6c92ce74f70719828cc13e633e12fed9aaeca56e60470439822cc14966cf705929121c1c0a2b912f2a5b3de158a178537835d3de1712081305d985bcc109617eb2fed8cf841666173304f596ddc158a17850fc29ba0c1492171306c987f84116208c8adbbc204c7c023178a5bbc20448ab6613b19f0837f4166609ed0b9996c6c1a0a2d36aabbdde0c906e081136cd93e6cf445697784d490edc3e1e0bb5363b8ae04cbda17db068d8226c1b8e0da711d192ff418ce4e953b5b95f54c22e0e8f04c78243c169a09b1375b5b1deb16e37e9323b9e6dcedc56477854791cecf32a0d1b274a8301c1b4e23a325fe948dca42e7dfd07478263c1a1e0b4d0b7888ea4a52a633d06b9838cc2e661fb328a698b6a876f0eb5063a8355416aa49b72c5b87c3cbbc60a8f3cdbd036c1006613b3bc1526deb96e7cbb0f8782a3c131e7157074757aded96e0d36b75bc2ed4c56d4eb786e39c2daed6f0ea515c092ff4474617db14b894f52d56f1ef925fe9845c474552b7be5b839cac56f633d04449f2de1c665d16ae5bc3a94fd756cb784fc9efd2996f080106f287db4e1f6459d3b0b899c2b16f44170fb18213cc16d70b7a5fe9da54474560b78bdb87c3cfe6f0cd92f9bc2c3c111e1fb73b9bdf85c176a4736b39bc2a84e5a94737864787b9c10ae4a37051283894bc6e178f0401900dc1af2177906098383c1a1e090f3016825141a361efb043388c043f4a0c8505498218cf6755e37b616835e42ef2178f3e3d820f4151e0d0f0487831d4be754a37840185e3cd86d5237847683b0c1bca0c1d05ee96fcad86f503704d49d734906e0e0f069b9899c9b2a61750507520de16fa08113a3d540deb7ae75cd201bd1f5c154276e30707834dc9b2a617527cd8283a8faf0e0f2133834dab7af655705508cf8417420ea136c1828cc12660b330f99832cc69d20e33069985ccc11660ab305d982fcc1216088b0425826ac2fd60d8b04798282c13d61f0b065588824d1766cd729ca9ecec18c6539704768371c183a0a1d1ef45b35e11da0e0f05478263ce5b60a0f25ab94ed41d1e0d1b06e392ff447460b8307119555c1a1e28c530168298c121e0c1d04d88287419d20838a5abd4ed41a364bfd11d182e0c19860ec307118aa241a1e5557abf18ac92caaf7e53041e9065c81b67b5b309d9455ae2af0b4d228b5455e11da5fdb24b39a434d5760bb30bd987ecc10e60e33069985ccc11660a3304f98262c3fd60d7305258383c141e7d972b0b8343c8f2e0d1b06e392ff447460b8307118318cdd060c1d056282874138609ed0487835741c0a73bb04dc51e5e5d72727506d685eb41a925917104254e5e1a3608670bb3901eafb2f098f2a4b83a3ca76a0d1b25fe88e8c17060dc3066183b0c121e2a8930239a45c1a1d4197b24b82ecc3f660e330b99828cc3ee60d7305479425c18ea79950f8482224460237e92cda8346c131e0da725fe9485c4745549785a6946eac92f16d10bc883644bdc60e33073998cf4a12f0a8f36c1831d4f32a23011bf48346c180e0da725fe88e8ca42e7dfd04c78343c169a16f10747979542e622670ae8bc35cc2e66)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x4c470fc78323c18ae49df2fefc23e41b1e178f0bdb8d42c3dce0c4f33af9177c3e561733047988844edbe45df2bfd82cac19562d85071982accf3be3a24a2efca894edbd79df85d9839cc19666106a4efc279c18ae0c4f0fc787c3c6a16088f2e3d9007a9dbf1fb538cf5db7e11f2635eab6fc313c111e569ea36fd237c10aa68df396f830c4da6572df85c487ffcf2be0a31071885d5c1bae17d7041b828dceb3e4447318985ea4172d68df86009a57a91bf1ee7042b87edc8ebe0c4f062b8223c3f1e1fff052795a7c171d675f84479007a8ebf1fff0bef82e7c107e0bdf066b828fcb2bd635f8be99311c6a16795f06278223cffde1fcd04c79541ce3f5795fb4af8323ab2bf715f3ff75a57e10ea1ee72a235c57e17120e4d35cf82f9c16ae0d1f0fc482fbc988e0e9f066c821d4105a0e2d0b9691ff4183e081f059b8275471b223d904d48218458920d4b05a585d2c3e960e33069985ccc11660a3305e5824ac17561fb305b994eeca92e0e2506c8834041d62385d39cf5ae7e19b27d9f06475ce7e16061ed10bc08960cfa0d7d9fa62388244eb3e1ee73ccf5d67e17120a3107189111c9739799f852785cb41a6e09a92afb5c67eae3e49ed062b9aa7c3f1e09e7334f87dfc17be569f86969007acd3f5a9f370f8313cbfdd5a9f87269747ad53f6c9f070b820fc147e0bdf071f9007cee3e6d86b64fc293cfe3e709f344f82dfc3efe0eb705969007ad13f411f07269347ae13f0c9704cb82b9c165a6a1ebf8fddc7c13ce0c4f0fc79007aee3f0e4d368f55c7e2fa60d2505278315ca63e0e17218f9ed6c5411531f86968279c863f6e1f3f0f9cb3aba3f4d07268f5b47e11f2491ea68fd547cca3e0a4eaa8fda1d45411651fa6239b61cec660b2d222e9f9b2923f6e3304f18b61440463a24a08fc7e3ccc3d7e1f85bf87dfc803d6e1f8fff8247c3e3e0a9f230f5987e189e6a1ea30fc5d5c2eee09ef200f5a87e18ae0cd905878204c3ffe541f057685bb412260e97380f82bfaa83f17b704f387b9c3e1e178f042b9007c6a15701f842b8213c3dce401f86c79ffbe2e1e5fefb967956bc1d6a0c8f063a9ebbc1cf27eef0527823e43ef20b793ef782a3c1006692ebef7d11742f524417160085e9c10ce0c67060d8346c11361f5b048d85f6c9b2a448d1d2d832bafddf1f63061991bbc1c1217a92c5b9d43ceb9946efbcd7834daf5df6cef0fb1830cca5de0e09327754bbe1a6e17a904fc962dcea1e0a8eb677c293c89de17a9069b993be1006682ea277d85bcfece0d37040982a3c99ce0aa1345d8a8941656172b0f95822ac1c660d330b99822cc1116084b0bf58362c11e609eb0f858c3c41006692f070797d9c19f216f906878243cafda71333f6385c4cf05a0b232cf2585be134a08330fe98b0042f4e086706338306c1a36089b0fad8246c2fb67f673137909ec1a6d626f951282cac2e561f2b0455832ac151e0d370719834cc2e6608b305599339cc8166f8322468362413124f1305f98222c1096) (ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1f670fcb994fcc47e0cd6b29fc2154f11e49debc9fc5edc11da0c130fff948fc2fda0c930f8b820dc19fe763f311f820faec7f0855276f9e8fc1a5a5a3ebd1fda8fcb47f483f06ff5a8fe18660bb53f299d732a47f423f1a85588fe10ea5446a11fc215cf07e1ee73a1f821d4ea35743fb3af91d7cadbe483f0bff5e0fe1c9a1ee7236f920fe3e1e) (ReplayFast.packedGroup 1 0xb0f066c87edc3f1e0c4f062b8d42c13ce17b7042787b9c2f1e7b3f042a8215c3e1e433f06da99eeaf67f085704478323c3e1e569f24ef97f7c149d433f84f39e4fc1862))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 1 ||| neg 8 ||| pos 20 ||| neg 32 ||| neg 39 ||| pos 45 ||| neg 49 ||| neg 55 ||| neg 56 ||| neg 77 ||| pos 84 ||| neg 96 ||| pos 103 ||| pos 110 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 1 ||| neg 8 ||| pos 20 ||| neg 32 ||| neg 39 ||| pos 45 ||| neg 49 ||| neg 55 ||| neg 56 ||| neg 77 ||| pos 84 ||| neg 96 ||| pos 103 ||| pos 110) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed33Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 1 ||| neg 8 ||| pos 20 ||| neg 32 ||| neg 39 ||| pos 45 ||| neg 49 ||| neg 55 ||| neg 56 ||| neg 77 ||| pos 84 ||| neg 96 ||| pos 103 ||| pos 110)) (b1 : f 1 = true) (b8 : f 8 = true) (b20 : f 20 = false) (b32 : f 32 = true) (b39 : f 39 = true) (b45 : f 45 = false) (b49 : f 49 = true) (b55 : f 55 = true) (b56 : f 56 = true) (b77 : f 77 = true) (b84 : f 84 = false) (b96 : f 96 = true) (b103 : f 103 = false) (b110 : f 110 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [3, 17, 40, 65, 79, 90, 99, 111, 113, 155, 168, 193, 206, 220] := by
    by_contra hno
    have : (neg 1 ||| neg 8 ||| pos 20 ||| neg 32 ||| neg 39 ||| pos 45 ||| neg 49 ||| neg 55 ||| neg 56 ||| neg 77 ||| pos 84 ||| neg 96 ||| pos 103 ||| pos 110).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 3 : Nat) ||| 2 ^ 17 ||| 2 ^ 40 ||| 2 ^ 65 ||| 2 ^ 79 ||| 2 ^ 90 ||| 2 ^ 99 ||| 2 ^ 111 ||| 2 ^ 113 ||| 2 ^ 155 ||| 2 ^ 168 ||| 2 ^ 193 ||| 2 ^ 206 ||| 2 ^ 220).testBit k = false
      have h3 : (2 ^ 3 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h17 : (2 ^ 17 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h40 : (2 ^ 40 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h79 : (2 ^ 79 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h90 : (2 ^ 90 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h99 : (2 ^ 99 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h111 : (2 ^ 111 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h155 : (2 ^ 155 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h168 : (2 ^ 168 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h206 : (2 ^ 206 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h220 : (2 ^ 220 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h3, h17, h40, h65, h79, h90, h99, h111, h113, h155, h168, h193, h206, h220]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 3/2=1 by decide, show 3%2=1 by decide] at ek; simp [b1] at ek
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 40/2=20 by decide, show 40%2=0 by decide] at ek; simp [b20] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 99/2=49 by decide, show 99%2=1 by decide] at ek; simp [b49] at ek
  · rw [show 111/2=55 by decide, show 111%2=1 by decide] at ek; simp [b55] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 155/2=77 by decide, show 155%2=1 by decide] at ek; simp [b77] at ek
  · rw [show 168/2=84 by decide, show 168%2=0 by decide] at ek; simp [b84] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 206/2=103 by decide, show 206%2=0 by decide] at ek; simp [b103] at ek
  · rw [show 220/2=110 by decide, show 220%2=0 by decide] at ek; simp [b110] at ek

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
theorem Packed33Bank.L0Proof : Packed33Bank.R3.H1 := by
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
  have b1 : CertH5.Sinz.extAssign p w 1 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (1 : Nat) = CertH5.slot 0 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (0, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 0 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b8 : CertH5.Sinz.extAssign p w 8 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b20 : CertH5.Sinz.extAssign p w 20 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (20 : Nat) = CertH5.slot 19 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (19, true, false) (by decide)).mp ⟨i, (coord (q i) 19 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b39 : CertH5.Sinz.extAssign p w 39 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b45 : CertH5.Sinz.extAssign p w 45 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (45 : Nat) = CertH5.slot 44 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (44, true, false) (by decide)).mp ⟨i, (coord (q i) 44 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b49 : CertH5.Sinz.extAssign p w 49 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (49 : Nat) = CertH5.slot 48 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (48, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 48 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b55 : CertH5.Sinz.extAssign p w 55 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (55 : Nat) = CertH5.slot 54 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (54, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 54 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b77 : CertH5.Sinz.extAssign p w 77 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (77 : Nat) = CertH5.slot 12 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (12, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 12 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b84 : CertH5.Sinz.extAssign p w 84 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (19, false, false) (by decide)).mp ⟨i, (coord (q i) 19 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (38, false, false) (by decide)).mp ⟨i, (coord (q i) 38 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b110 : CertH5.Sinz.extAssign p w 110 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (110 : Nat) = CertH5.slot 45 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (45, false, false) (by decide)).mp ⟨i, (coord (q i) 45 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact Packed33Bank.L0Data.block (CertH5.Sinz.extAssign p w) result b1 b8 b20 b32 b39 b45 b49 b55 b56 b77 b84 b96 b103 b110


namespace Packed33Bank.L1Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed33Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x1798079a1dcd06e602e68273601cc0ecd0dfe81b302b370e66026682334019817fb0fa607a680ff40e98369bc1698069a1d4d02a60ca6c12983c9a0e4d03260d26e0a4c024d0e26831301136084c004d0fc683e301e37c17180b1a198d04c600c6c3d183bfa0e8d03460d46e0a8c028d0e46832301236088c1f0d078686c302c3780c3037f41a1a050c05fd8243004343c1a0e0c060dc3418141a020d0e060606c0818001a1ff507fa0dfafc33f817ea03f50efa06fa817d619f409f500fa87bd03bd7037a0d7a82bd439e819eb027a047a803d43ee81eebc36e806ea09fd0eba02bac32e802ea1e7500fe073ae06741a750f7e809d071d60c740475043a801d07ed7c1f680f6a1bb505da01dac3b681b6a05b50cda04dae01b41eb5075a81ad02ad602b41cb5065a822d03bf7802d01bf43e6a1afc0f3582bf01cd4366a0b340335c1a6805fa01350f1a071ac0c68346a0a350e7e0e1afe0c340435041a87f5033f409fb07ea03ea86f5411f817ab80f5003f43baa0dd405d58275007543efa1ed41ad5e0ad40f7d03be86df073560b7c04d501be8235003570faa07aa81d543af816ab01aa06be815f432f812fbe017c1e7d073e819f069f60a7c027d0e3e831f011f7043e003e87ef41f780f7b0dde0eaa8355432a812abc17780caa03bd0d2a052ac3b7804aa1c55062a022ae08540dbd02de83e501e561b940b950cde826f01657e01bc1ebd075e866502654032b035e0f4a83a540d28352b86af02a54052a1c940c95812502254012a1f140f15e07141b15058a80c5074560d140515048a804507857055e070a818543428057b050a010a870541828082be081400150ff283f901f961be40be501f287790379702f20cf28279403c83dcb0772037286b94397815cbc05c839ca0ce502720472c01c83eca0f650db205b2e03641d6506b2832f0159619640965025e805907997f83990199434ca0a6408bd0132c017838ca0c6502320f9ee086400650fd283cf01cf60fa407a50dd282e900e978769036940b4a19a409a5806907a941d4a06a41b3dc3548154a02a50e520652c0948114a00a50f920792f81c906c94164a03241d25814902494024a1e240b3dc1c480c4a1a2505120112c1848067a042504120012f0fe207e281f143788178b01e20ee2837140b88338b8271007143d8a0ec406c586b102b14058a1cc40cc5f813102314018a1f440f450da2c1688068a1d450e9e069ee094401450f228391019161a440a45029e809107117824f03114088a0844004587e103e140f0a1b840b85c02783c7a0385071e06c2c0b08330a098500c20f42f83a101a14350a0a840285872103214090a00841f05c1e080c7a07050d820582c06083a0a1a3d051e0282f04820082878141c08340b011e0502808143878187b870103014080a0804000583fe01fe437f20bf803f9fc3bf01bf2043d02fc037c86be6083c003d057c87f703f7703ee017c873e419f011f3007c0fbc83de40ef036f3c16f006f21bdd0ebc05eec1af00af2197904bc00bce1e780e79033c869e029e603dc0279023c821e001e7c3bb83f720fb903dc0ddcc17701bba03b90edc06dce05b805dd0cdc86770277601b81eb9055c80ae072e7832e012e4117200b801dd87b703b740dba1f380f39c0e7036720b39019c0d6ec3a7015ba0d39029c049cfc3c701c7206390d1c051c808e61c380c39021c820e000e70fec07ec81f6437b017b301ec0eec837640bb033b3c13b003b21ed9076c036cc35b015b202d90e6c066ce04d808d9016e803603d661cdc07590dac82d600d67c3ab01ab205590cac00acc3cb01cb206590d2c052ce02581c59066e81370237600dc1f5d022c82160016787e603e640f321b980b9980e6076641b3205981999c133003320f5d03ae0f4cc0d3035320a99014c0e4cff83260126401320f181b19018cc3a3036ba0d19028c008ce1e180e19030c86860286602181c19060c810602067800607fa41fd207e80b5d86fa02fa407d21de80de9c33d013d201e90f740774c0dd035d20ae901740e74f833a013a411d200e8035d87da03da406d21d680569c32d03aba0d5d02ae0caec02d03cd20e6903340d34f04ae00ae879741cb80cbb05340134871a418d034bb811a001a414ba1fa80fa981ea06ea4175203a8025df8717076a418ba0da805a9022ec10b83352005d04d400d4e1ea81f9d075481aa06aa60aa802a90e54832a012a7822a002a43e521b280b29874a034a41f3a05280929c0f3802521e2907140314c3450145202290e140614f810a020a400521fc807c986f202f2407921dc80dc9c0b90373a0b9d01ce0ce4c139003921ec907640364f0ece06ce82b243990199302ce0cce82674033809938232003243d3a1f480f4981d206d24169203481d49fc1a900a92014907240324869260a4802490e2483a701a770d4e062481124109000930fc407c481e243710153bc1710053a1d890e4e06c4c0b10193a198904c400c4e1e880e89034486a202a260c880489024e822700277c11103e3a0f1d038e0d8ec1638063a00890e8e0f84e0f0807090d8482c200c261d080d0902848242004278782038240c121a080a0983470147404121c08091dc18100812080900040ff8c1fe0023a07f10df805f8fc07e03be20df10f0e02f883876061c1a1d0cf8827c007c70f78077881bc435e015e30e780278803c43ee0143bc04381ee21c1d03b80db8c16e006e21d71060e06b8e0570197104b8805c079c60e7006710d388107029c7c04e038e20c7102380438c00e03f620fb103d80dd8e0bb003b10ed8836c0207605b019b104d8806c07ac783ac01ac435620ab0001d80ac072c4196204b008b1c01603e620f3103980d98c06603a620d3102980498ff0ff60098878c41c600c621a31828c008c438620c300431c106000620fed07e803e8c37a017a203d103f60df6f0ee805f680fb41ba033a304e800e8877b43da01da381b406b4415a202d01cd1837b017b433da09ec0cd1f026804688034403d83ddb03a80da882d4406a03aa383540154432a209500eed81bb06bb415da06501a51e0a5002510e28831400bb61cec04510428801407e4707c8067686e441720072302760ec8836440b203323f04760076806443ed81eda076d86db07a4416da06901a91c06d83ada0a91014806b6c392019220491044802b6f00480f8881c4432d81623018804b68744402d83cdb8244078440c221a100a11839b0084438220c100411f0336000883f840fc037c305f001f0877841bc00bc3869b029b404da19e009e1871b007843dc20c6c0ee1e06e01ae10570811b00b86086c1ce106708138023870070003687d843f581ec303b00db082d8406c03ac3f835803eb40f5a1bac05610cb0c175812c201610f300730e06601a6101d68298009861c600c61023082180018787e803e840f421ba01dad836b02e8407421da00da1c0b40334209a102d60f50c1d400d421aa105500150f8728066b4194204a008a1802807c840e421b2009adc0358164203210f560e90c1d581a4206ad0d560110f06100210820840040155b0ee001568170413800383872b07b041d8206c00cad86b0012b4115a00ac1f2df83cb07d041e82072c074186cb02d04165a0d40032dc0a803a5a194104a00696c02800a5a092d03200120f02200420801043f001f0303c00dc082e043b001b038160004b433021e2c1e8183a001a0435020a800281f07160e40832040900110300400f80818b41e000e03868b06c0416021d000d0181400240402021e000e01e06000a2d01168680070b60c2c0a01010087000300702160200820041058005b0fe607e681f3437980003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x29c91de4c2f0c4592089305c18f7263f2616530b718246c739316730bf54a726192634c90b0d82d042ee63b489b64c7c34189926c98f268d2242e8e2d81172048b263fd60c730f0d8a0c269930c930fee8206c2ce61f6a9864c2a244fa21f889fa4c2fd4100637498f1a89d267cc217429da4c282c3c112b498b39824aa66931fff059887bb4150a0dd29aa4c7e4c170620c114a4cff042ca531498b358830242930c7305754f9263fd6161b063985dcc2c160a0b14244c926151208810b6887b4417120d770fbb8a022509326d10f044c1261bba1edd1fc4c324c5f1321910ba14de2617961feb0f0a85a341925338985d688e2610023c8106cd8266c3f020d11056887d6c15b60a9b0bcd8359c104e38a09d44c5a6c3d3609da9944c2a6c3d360d8704238da4269133c810f268366c118d288984cd87e02611316e30449482262caa0b210b2e858242cd63b09863985fca56131e310b1885c8a46130a4904b28a684147535098fe18594a4a130cb504ba4e4266b4208da9484c7e4c2c16090b063985dcc3fd6171b064982e0c2da616529104c366c13353c09854485d143f8a1f8905a48374a501336d105044c0262f060b6e9004c5f243d493ff1854087ec43f1137f18ff5832f411253bf18fc9832f42d0608931ef8c594c3fd635f186398786a4be31f93057587bac18e609730f0d8306c2ca60a6304494ebc62bfa1f929578c2a0418e222f1841887e2279e31f9305e185b741bba0bdd0611895c47ea23a711ad882a0416420a350fe5828ac18e60d730f0d8286c6ce125718fc9821cc3ce60c7304b987fac1a3636718449828cc2ca53a718fc98fec418e6160b0f0d89b442ca616091c38c282c2ee6161b1038c28cc11253fb18fc985fcc3fd61609044989b441466090b0b2985dcc2e3535b19b988cac443620c730fe58834243630a890b0589b443f1217c90f528bf44139532b18fc987ca410621e090bf98202c18e609730f0d8272c2ca61e330f524dcc615120d251298835242e921e090fa087fcc2ce608f29298ca4c43bea17429498c2bac2dd61eeb0639859cc12e60d8b042582b2c1016091906c28782412820c989218c324c2dba165c9418cc9443f2530318f8887d6c15a13fd18b88829225fa309730615883424fa31f930b058782c12160c7304b985dcc3fd6096b0b8d8e94253a30831051882a043c2a0b21051a4db46130639509368c2a243e5217290fc44cb4619a616529168c2a243f260d4905a487a943e8a165305e18918241a31df50f1a4fd4610c20c6105404dd463f2608730f3982dcc18e609730bb987fac1a360b6b1d284e5463f2617f30505831cc2ee6166b0f0d8586c74a3165d06498c9461706225185e18594a78a3097304b54b1462d3a093d1ec8491466b220dce9c28c302c1ae60a2a9828c32b43c6a1fcb0515831cc1ae6166b050d8597410460c929ec8c2cf410652d91843982a026b2308fd06974964615da0cc89cc8c59ac2cb929918b2e8c64618e6166a90c8ce98418353e9184b1859725d2317c306494da46196a0d749348c25cc10153a919e488206a55230c730ff54ca463fd6229186398232a7923167305554b24610a60a4314e0492462e0608329c48c2b6c2f360827054e48246100236111e4082a741b3617c704138266c3fb61e9b0bcd85cec15b609c90b9887e043cc21f511708c2a841111361184008968413b22c110f3082d8479c21f809608caf844c820c9d044482f1c104e0a9b0bcd828ec15b60a49061487d4257c308011b70829241476163b054d87a6c3eb60bdb0bad87d4411120aa106284db86125216290fa88222419b622e186cd87f6a79c3099b1670c366c790134e18b4e82ef41b7a08b29470c2004193a0bc7041382a6c2f360cbb056d82ca466c308a1066848d8614763d61854d82f1c1539356186948259472c30b07054e8216c184d21618b1a8f9863dd6097306154d9862cba08030ba14e98612e61eea9530cb60414913261866f87c44195d3c6185df87c442f5d346184838259248c31ffd06e94e18610a61f5b056d82a6c2f360a3b06b38209c14921f530b0e8327247430dc50fa94f686153a202106ba4d6863d36084692d0cfa84153939a18f9987d4a53430a9b0b034c6861b361fc690d0c58743ea53ea185e38209c184e0a9b0bcd8216c14760adb05838292411a21e2904b24e28644020a9c9450c5a743c4e1e67066e8bc861b260bbd0bc949c863f6608010b4e82a74178e17c70fe382a6c3d360d9b051387d1c3cce179306c982ef419ba0ce50f72821326443160d054e48886151217490fa48374a68431de50fda490863f260b83186085d0a60430b830b2948086698208469fe0c25ac12e60d1a9be0c214c14760cbb06b38eb02678308450458827243e3a34c10b9d497061ace39c1854d82f1a53830bd304414c70611a61f5290e0c7e4c2bfa2f409760c5a74107a1e3d0bc94eb0614921f531960c23c445830bc505944f30668020a889660c25cc3ce534c18f4d85f1a49831e9b04fd4e3063f2615fd1ca04c3062d6616529060c7e4c2bfa244097a0c7e4c10e61e7305b9831cc12e6177305758346c16d60b831ca0c594c4082244098a0c2c643f312141854482b3c3f112e41855487aa41491264185ed87f6c15360d9b06b387f1c44020c9c9a20c2a8c19b9244184c18597270830a890fc982e242ca520418b5987ff42e852f8184448322415e23b81855887e0257030a550fa6858842c693d818b3985baa5b030a9b051d4d6062cba258185408e60616d6177305b94c60618e61feb04494fa06100617b49740c2a6c1b360c9b0fed8aa063f020af1044448a061006165c9e40c5d9c440220809a40c200413361fdb0fc0833c4111120818fe382a727e030c730f154bc0615360c9a9b80c2a143df21ea49d80c200413361fdb04448322419e23501865887e024a030a4905c887e0252031e3b0f9d8241c2ece220104b28271414920b110f98827224403300104294f0062ea2165905cc4d00615021f890f39825cc3c15300186d985ecc3ea5) (ReplayFast.packedGroup 6 0xd4a9e0ac200413420aa1066c4905610020cd1056885e443f2221d89ff2c200419a20ad1055087b043f012be586398252a67cb0bf90fe182a141a712de5840082224191217711a804a7961a520a2904448fb963fb62ee586cd8db963f8e1f1c9372c93942e860b831fb287fac18e6166b0f0d8e30249cb1eeb16b2825cc2cc62dd89072c32f42cb93f658fc98224c19260a33065e89d642dba16531fe0859725acb1f93057587bac18e609730f0d8306c5d2216529732c5e6c11f53665847487ce24ccb087305b9831cc2ee61fcb057582dac3faa17430f6e8597250cb15f905b18224a40cb0cb505ba4fe965d822fa584318a2826f4b09d70b9685f5a774b3c8106cd87f6c1112162905148d696193a096506138216c160d31a5868385e6c15b53ea5869782fe4119d36a58b4e87cd4454a083d066e4ca962c520c9c9152c5a741a6a17bd0f9a4d2966c4a08009252c58fc1a5a1e3e9452c359c11ce0a9b042d82cec1a760a49044885cc4139133259eb08326a464b08530f99822725a4b091105684d4961002096d064482224193a17c104f882f341a6936258f6082f0417313a258b988d762544b0dd90ba74c8961936099b054d8366c3eb61e3b056882c4414913025844987fac18e60a4b046589f1617b20a789de2c2a243f26090506af87acc3d492dc58bb98586a6b8b092d0fe749716168a16529ce2c7a1c1b361fc713824871610e20d45063c4bb163d06165c9b62c2a0414e21ff09d62c346c7e712ac5845e82fa2658b167304c548b162d7a0be89e62c21cc3ce60b730639825cc2ee60aeb068d82dac7e7236609ba2c20042d3a08530434859a42dee0d6d155c829241476163b069d82a6c3d36085b05ed87bec178e09db04738222415720c9d04f88328c44712445843989614508b162105404c11619c609789022c2a042cc22f858439831cc15e527858b0587e22770b0d6d0f7b4ae1614e2087105408f30410e61f29104249616149608cb05ec831e2630b22050bab486163cd60d6b05b5859cc1ae6177306658792c16e60a8105ec829c418f12485948287ca4510b166b14828821618e60a311eac4bc163e5a0aad0bdf49c163cda0a9c9d82c33f415fa0cdc9982c5a8c19b9230586b6832c419112d058efa8373a6a0b16090f04831c46a7129058544859ac12d60c7304b985fcc3c1635f89d02c2dac2cb92a058b2e8e6047ea1220584ec87d3a780b1f930b35825ac18e6097305758346c1706369912104bfe63c621fe51e9c49fe612ca1607068382a6c2f3639d9056d82b426bf31f891368831c42c1129f98fe487d3263f31e350b1a8f3e43fca0a5512c049be63c6a16350f6e82af42cb922f98ff282a0279f31e350b1a85f9418aa165c9c7cc7df416fa165c987cc2a242cd6096b05b5831cc12e617730bf98782c16e61f8913688fd4418e208089cbcc32d42ee929799af887f2a62f326910ff8485e619ba34e105c94b9e659820d1a9b3cc85242c15267984e48784467712a798b4e8214c2bc60be3163cc7d4c19ba176706cd8789a50f30d1d0f8e4c1e610a60c9b04cd82a6c1b360ce70bb3899a25773170d0fe64cee6148609c90648858325b731fb10b044d6e62bea0dd692dcc366c2ecd39b984298f204153a0d9b05e38a28415360ca306b387d4a557316f70f9883224717224c10bed4d2e61b3617670fa94e2e61002169d0434859a419713f398fc982acc6181373985fa8780c2bca3748959ccc1643ea533398fd882a0246730a310f044f4e63c6a38510f044d4e62ce21e311e604e4e610aa0a80949cc210c2eb13139852487e4419a13e3985688e4241ae93639868e822724c73171106ba4e8e679020d3506cd87a1a44730c1d0fa94f0e61ada236112ec8322411121f311a6c4c0e64fb20965112c82de419460d9293ecc214c3f0a08b90fa98578c1b253dd9869987d4a5bb30c1b04494d766191225d991708f20273b30801064d828ec43b31f810f08829225db308010b4d827ec3f0209c10f60832e245b309650f6287d4a59b308230b2e4d3663ee20a48926cc25cc18561fd4946cc25cc1a5530d990a485d0a41b31fdd0bb5831cc7231375984708373a4eb317c305eb4ed6617b60a9b0efd4cd6618e61fca91acc85842e853d598bf9878225ab3080106b385d9c15360d9b0fad8266c15a22e59868887e026cb30a9d12e087d4a74b31ecf0b2e4a966193a3259850e8292244b308530b6287b1414921f53069d8216c11cd3059854d8359a40b31f9311cc89e642bfa259893ccc28043c023ca904c18d9a247331601068082e743f3a246892cccdb442c121e09194c820c4795226991a8c4da662c061652934ccaa646fe13a999ec08212a55330c7318a44ca66523227191d348a26418e631490ffe8946251331f930f6587fac3d4a0c930fa28cb424e331f9304e98946418e61feb064985b746a91351996748baa24a331f931c8cc786c6041291985448dfa452121f890fd8821c418e20b831c0c831cc10e63149054087a742e822a289c0cc7e4c3fd637f104498324c2da63dc89bf4c7e4c74d20b830b298c7a417863149063987b2c6fe21ea50ba28c32263d30c930ff58206c18360c730b39825cc2c16089b04e58f0243d492ce98fc9824041a0215fd0b2e8db442cd61e6b0b04831cc2ce61671053887fac2fd60b8318444b5a63f260c930ff58206c18e616730f0d8226c1ba616529b34c243c48d12669841987d4a74d30a890f0d85c6c18e617730f658242c75512469854487e4c7d521f010fcb87a242cba36d105c1859ac12d61e090639825cc3be61feb068d8324c2ca617c30fe182cc27d531ecf1754c7e4c150215fd1ba84eaa63f1217450f524caa6122a26c89154c870415013ca98f4e826741b3a0b9d0bce8c92472a237510b04878245c5216710538898a477920c930ff58206c18360c730b39825cc3c36089b04e588b425c531e1705404d8a63fb208f89314c78043f6230c89514c7e4c72a216090f04820c461920871063889f242dba1ffd064982e0c7be137c99af88594a4f93)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1feb040d8586c18e616730bb9821cc2c160a4b0465859ac16160a0b05ec859742cf209e9043882a0440ea1f889a41c26f410f2165d0b35879ac18e616730bf98262c6c05270398018c7343f263a030b298786c12360c730b3985fcc3fd6098b0449826f410f2360385f4878842c113a038f318224c3fd60c730f458292c11960bd90b3c829c4458930038fc98d7f42ca636fd0f318224c2c36177305058bbf417721e3906044d7f61236317d0b398f3f41316089304de877a25dfb2f7d1b7ecf3f4112626b504de879ac658a1de89e7ec7fac2c360c730bb987a2c141615e9107ec78841a42160897bec798c112616bd1ada4edf63f26094b06a5831cc2ce6166b0f0d8206c4479397d859b8785c64f9317d8f0d8346c18e609730ff5825ac1926353504494c9f6145e379d10ae87b3c3f263dbd13688582c3c16090b10ba831cc12e61773168a87fac12d6171b111e4f6f615121f93119e8324c3fd6081b0b0d831cc2ce6177304398582c2e160a4b0f0d8352c141617d9168a834e4742a16530fe2832142c621f89054087ec42c120a210ff6820a2467b1f9306e18288c3f860c231e1e85f641496164b0f25831cc12e60d730ff58346c1ad6223d935a8594a787b1f9317ee8224c3fd60c73141ec59ac3c36203d8b2e8ff762d06165297eec7e4c14661f930b298786c1a36171b0639825cc2ee617f304a5857ac3ce6096b048585974139e0d0f0be78258c3f9e0bad1a6e8e064127134dd840082a243fa22b09061882a043f120c210fd8858247ea2175706e78303479c220810fc08366c3e2a08c70f264c57673820a3a90aec7e4c13721ecf17668b454456a29950b298786c2e360c730bb987fac12160c93044989b441b860d6313364de76705a31cd0f678a47419261feb040d8586c18e616730bb9821cc2c16166b0f0d884d43ed60a0b13688f2743f8a098515ca4f27615121f93118e8358c3cc6165d0b2987ff43fba34b516b48309416921e090f2089112463b1f93181283094168a16531a5a8bb12523b1f9306e18cfb4112630250ff58206c2c361fc5051282d1418e616730bb9821cc11961e1b109a82c2c14161e790b29829c415a6207505404cfb615121f9305b18358c3cc637b51368899b42ca616d305698334c2f860bc30b2e859ac3cd60b6b0639859cc2ee617f3068582bac19960b7310e287e2440ea0a8110c28308414e20c250b0485d0c3f421fcf04e78343c2f9e09f50bab857d467120bce9336c2a243c36091b068d831cc2ce609730bf987b2c15d60ccb0f39825ac438a165d0fc485b7410462d2d125685b643db20c250fa785d3c3f9e09cf068785f3c2eae0c7905d6829c4150208310f0487e847ea20dcf060689a32495b17430f5287f3c2f9e09f504a287ee4175a3cf106048373c2bea1fd1195482f3a5a5b0a890492835242d0a17430f0487f3c2e9e09cf0687827d43f423f511dba8e2442f061757143a87d3a485b0bc310724e0b63f260bd905258592c3c960c7304b9835cc3fd60d1b06b58324c112639cd0b298798c639939cd85e18fb34639b0ccf0ffc8233a7d9b0d631d2c4bb361512217513688dd342c720a3906428324c3f121feb0b0d831cc2ee60a4b050585f6410e20c089ba6c2a24711a3a8d0f318b5d4168a089306398206c18360a1b0465859ac2ce6097306b9825e41a9609cb0f79828ac10e20a710f3887a943f1232d50b6c87b6418621fa10f9c8288c184636b506b282d942eca1e8f0b0082b7c3dbe16d70437822bc2cc20bad0fea827d44d1b3891143a4ea36183e17d905258792c18e60d730ff5835ac4d69388d8fc98cc342fb20a4b0b25831cc12e61feb068d8d4241925330d854487e4c5aea0c73043985c2c11961e1b0b298234c3f860c93040d8306c1436161b0b39825cc1ae6177305f98352c10d6089b04e587bcc14560a0b0f9c830c42c6209310fc48351410e2370104bc8582418c60b63197a82d942eca0d010b3087f5417ea0b4319a44cbd615023f510510820a43bda0a8319ba82a6c178e089d0f8e8edd43c7e0c0d0beb4edd6175a17ad0b1f4cdd610a60d6704f38a5525aeb17f30ff58324c11261e390bdc8302242eb1f930b058782c12160c7304b985dcc3fd6164b0b8d8324c112617d90fe18b65250eb208111048935240eb08310664831043c1137b58fc98782c121609730bb9825ac2e362db59128859726b6b1feb040d831cc2ce6166b06a58597418460d389b5ac5a0c2cb926b586498224c18460a630b2e48ad6168a1e6318c08ae52696b0a8905e187ff4192634c916b48206c60921eb5057682d242ce63e490be58fd443c8216149a9ac308c1ac6165c9c9ac27242ea21eb1186a484d61512160b0465887143f11263584298241c2ece345504b2488d615f617fb0fec87de2686b0939061887e22706b1f5305e282592606b2a610b03480d648aa1f929feac7e4c13a616d31fc449f563c661f929deac236416b20c7d042148f562fe637890f044b75646c20a4904e28d5846b4929d590ea8200263ab1e031d6a4875619a20ad10bc88b9626dab0bbd066e49b5657ca1e1a9d6ac5d0c75320898996ac2a243fd63e490639830c44f0924d58400833445a4a30d58bc887e0241ab09c50fc882594634a0cd093aac7e4c2c16090b063985dcc3fd6171b06498224c2f86315494aac22cc3ea531558b318594a42ab085305ed87f6c15360d9b065d8359c120e0b2904b28587468ab0c450fa94915615d61feb0ba18334c19252055857585d0a7f2b174306498224c146632d09dcac5cec13912b958fc98232c3c360a7916cac798c2ca53595842982914732b22390f8e4a6563f260b63143287fac18e608cb0f0d8971414f12a958fe887cc43e1e0bf9130a4b2561b8a09649a4ac200410da3ce1144ace8943f013095844e82a7410da0d1c978ac336c3c763138938ac200413361fdb0fc0832c416113d1586e48a9825a2b1fc319f28c854192539158fc985e543faa1fcb1f0ac31cc5c2b1e1b1b0ac360c2ca5261585118e85619261739190ac206c2ce6) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x345b84298794c11a62f9b05df8579448a2391497cdc7c442e060ad10fad8236c63960a9b0f4d821ec3cf6314092cdcf2046bb23ba506cd82924644a1fdb051d8222475370a9b0fad8ff9265370c651a4d834ba79373915164dc280c2e85349b91f587eb479023a4b1e708366c3db61fdb06a385b1c42363d1b05fb85c3464353d1b84008d76477d616c904c0832bc170a0bb0908dc20043d02170f0b7b82114170a0bb11aec4c86e100208531df5827dc188a08450fa98e18413c60c1d06688b494185a0aa10fc04efae6bb22beb84448e2447fc923eb840087bdc1ada3c811cb08e92c6bb20d9b0b6487b6c1bb61fdb0f338222471220cd10568830a415421ec104f88c0e4176128eb854d8c3ae19360a3b12804fdae7ea226d1041a8579417ca0d0d0540859c4119a160904fc82b8a4ad71e030af28dce42e860aeb0b7587bac18e6167304b98362c109616f306158bf2c3faa164104908298250d7160319294c1ae3d661743057585bac3dd60c730b39825cc1b16166b0b458212c18560c1b17e58324c11260bdd135582d942eca1fd49355c59743d7a23590b20897c43f860ce89655cfcac11be0dbf04df888ac2c060c0319294fcae2bca1e031715888ac2e860b7f0f7585e5449b13d2b86af82e7c3d3e1eb30efa85e542bca1e0313a487f525c571f930fa18230c17fe1f130f598be2244571eb316b285d0a58570ba90bd48353c171e0b0f0efa87acc11fa31d497e5c2a242d3208990b7082462579720d504b289fe41a0e17910bcd8da4a4b970bc7178089d4a53971e9b0b4d4c72e188a20d5191289d4c49aa1f5b054d87b1c6c7132cb9e408366c133634ca9665c8d84149134cb86878fa2a49970a9d05e38209c1536179b051d82b6c19a20ad10fc88ff42569708010b4e8290c2f4a0db3110082d9c59161e9b0634829a42eba177b0f538a4e24c9734c105734e92e7ac20d669525c7fac18360c7304b9859ac3dd6244b8ba18200c5d89284b8bf6820a260971e7104bc4812e150a1fc3064985c4c2efa0b630bec8cf9416720b4104744b62e65160c9304498308c7d21298b9e408366c13363e8b93a982a725d171e63043885c4c18121e390b3c4ca2e2efa0d7d0b2e4f22e75c61e369645c359c2ece08e7054d8366c10b61f5b04cd834ec4829370b854487e4c3d4a350b0b2982d14118a17d91a1a4d42e3f8633e50b89836e42fb1310b8fc985e0c54a60c53046982a143f860c930ff58206c1836161b0639859cc12e6177304398582c1b1616cb0b35857cc10960d4b044d8272c3dd60a0b14c98c7cc140615f50ba14c7ce151232730afb8345c14de091913688c34c3d4a3f510f22831bc5ce60b2f0f8882b443eb60adb054d85e6c14760d6706838880412ca084505248e1841b9217ad0fc4833143cde0c311f39c79c418112e738b0182a641132096911108584264e708010b4e87a0c2cba0add0ffe881045ad21df513198b6cc19ca16e5044b8337c12323e390bf082a6464c12db385448cccc2f1e1e97051f824644da220b30fad82b6c1536179b06b38209c44020a9d063682afc15da09310fc48944c181120b3866882b443f2217e1054c85abc644a24d49999cd94c1b36099b171982b4453aa17e10f888285c2e1e0919054c4b8ce10a60a431c19498ce10a60a4305fb85bdc3fee365306cd8266c53aa38338fad8236c15b60a9b0f4d85e6c14760d8706b38201c108e0aa706838209c196a22010fa9822741b8a161d04b28292471a60845044182dd255a708010b4e8339415ca1f5f0b6f831b4747138d38f8885c442c8930d39f248582465aa1631199c4dd4e3d360ae693a9c2f1c104e0a9b0bcd828ec15b6241496a9cb8543f253553848a825d24aa7303105974e54e1846325294a9c2a243f8a0b4504628d64a5ca70a4504194d94e19b62f151d29c5c4415a12a5395c98c94e3f263f930b298786c1a360c7304b987fac12d6205390728224a7f271f930b41828cc2cba209304494ae4e3f260c2306498f8543fd52d9384768374a6b2717d90fc4830c416712993854485b4413a20b389f49c324c642a0b389b49c2b6c19a126939c4882b4275270c1b04b98322c13963f129e49c83643f252c9386018200c78c12493854d82f1c11392893851382a6c2e4d20939548859aa7e270a890fc987ffc1a0a098906c4822a477892313854487e4c160a17d89a89c7f0c3e712513854482f2440112913850585dcc197a161b04494b84e70e21f929b09c369472fa1ecf19094a84e712229d49909c858c19261feb040d8586c18e616730bb9821cc2c160a4b0b358786c1a961f6b05058ebc441c622e31d7185f6453c61e1718f14a78e2db23cfc98f1cc73479fa3a150b18896643c420a809d71c2a242da21ed1060448b8e1a4a38e313a185adc3ff20cb69c71c5f644da20d391f314838e166e16bd0b2e8ad8c2db20ca515214ad8e3f261e1713688a90c3dd22ea912cc879043fba1ffd18104858e428632629f31c5c5c3ff20b169b31cb9e42ca526638fc9859ac3c362db49931cff0c3c2e31cd059b828bc4f4626d10b05831cc3fd6089304de8798c6f6927a39951826f410f21e6314d18db443dd22059175482904181129a38fc98d20c178616531d388246c3c42167304c582fa2654708930ff58206c1836161b0639859cc12e6177304398582c149608cb0b958786c15561deb04e58282c17b2292304a285af454852923854487e4c3d4a16790b69829c410e21e710b2982a043f120b0d06a4823243c121e411d0187a34506217229fe1c7f0c18460a2f1dbe8ed0c63863bf10b2e879ac2ce6098b0ef485fa43c422ce898e1c34944e8630c3063987fac112609bd0b2e879ac12d6167304b98262c3c1617e90f0089b426187160b0f4589b443c0231490af449d0e52860a889da1c7e4c62fa16530f318224c3fd60c730b358efc42cb929438b6882744127121438b6c83294184a0925059b828bc70852a438ff58586c18e617730f458282c41fa0be89c21c2a243f2627030fe182f0c15a61e1718e68d20c1126) (ReplayFast.packedGroup 6 0x1edd0b6e8935c3c6925cf8b2e859ac12d60c7304b987f2c2bd61feb068d858d4699e0c53101a857e42f2a31d69a67c7e4c2ca63253051982fe42e460d129fa7c77fc2c6e394f11a78200c59263e4f05df48d3e3f26165d04b58d53e12e60d1b1b0a4e53e2c060a0305df8f1847c9f080d14074b93e3f261e430b41832f4157a16350fe5828ac18e60d730f0d8286c2ca60cd30b018280c1a2617af05df877fc2c6e080d0f888a03a7b1f2cb711bb82d3c3bfe17ff0b1b8cc3c7e721e1b068d831cc12e61fcb0f15879cc12d63f510f07859b44976080d05df8c23e5d8a208f8401877943faa08f5049087ed418820a809987c7e4c77ee250f0ba18f85415d5250f8bfe87a0c3f263e0f1d0b82efa7c1f080d14078b24c2cba354905b587dbc2ee625cb05b982a747ea2166d0f074a03e15a21f5b046d82a6c3d360d8704238819277ef1e831efb87ff4540a3b769efbc7e4c2e860aeb0b7587bac18e6167304b9821cc2cd6092b0fb5830ac7ea2165d0f07859b44976080d05df877943faa09210540831042c820c7513bbc2b4c3fb93b778b018280c532e328691bbc7acc48ee1e9d192982af4197a0893040d8306c1436167304b9835cc2f961eeb051585d0c3faa0a030f208785248ef1f93175b8f6dc18a6325313db85b746f6f33a7064949ede3f2617430f75825cc183620709edbc7e4c2ca620350639859ac4cc6165d06498864440812eb78f0d8346c18e60973057587fac12d624310ba14b2de114a1e25174b8ad5c2bf226370ba182bac2dd61eeb0639859cc12e6166b0fb5830ac6d2e1e410b2087f543f2a165d0fee8360c4cc52e37904088b84111126378fc98ef5c3c821edd1ff387f2c10560c730b39859ac3c3617cb0b2e8785414063fdc9bebc7f5452f216529debcce9c3d060d8318eb8e4542f2a1ffd0fea8e75e2cba31910fe54c75e3f263cd70b2e879ac12d6167304b985fac1a3616e31dab4f35e3ffa16dd1ee48344a49af1f930fe5828ac18e60d730f0d8286c2ca60a3306894ed5e65a20d1295abc58dc632e0c410f20859043d060d830bc18e15c2e8616eb0f75859cc12e6084b0495830ac2d321fd51043823d4101a1fb505df4e15e7f2e165d06018200c732d3f978fc9859ac12d60c7304b987e2c17160d1b048c8594c3e320a031ccbc821c532f080d05df4c65e6d2e21978fe58f69c18552e97944b8fd426d2f3fe705a7877fc2ffe16370f07859b4662e1fd5049082a04512f08730f3982dcc18e609730bb982bac1a360b6b1ce34cc5e15aa2c17150b8b85c3c2a0bbf05e58203447120c7306108b6425c2f1f9305018985e3d063a1786c18de9a542f1743190bc2bac442f0c731e0bc59ac5d892c178f4e877944cca0bbf054082034184223889ff3c2fe42bf22e670639821cc2e561eab0b3582fac3c360a8106868248443ce1fd498f3c20a43f1121e78f7b859b43d061f930fff859743bca1edd06ee85d0c2dd61eeb0b39825cc10d6089b060d8344c146616530b718374c57021eed0ef6859243e3a0bc70fe382a6c1b360a3b05248343c498d2e678fc982bcc17960aeb0af587fac14c21743049087f543dba1e15050185c8c1a260a33065e8de9e434e165293d3c7bdc2ff20d2e95d3c32f44cc533a78ff58306c7b4f0c7304b9859ac3c361eeb1ce34a69e3f020af1143c4869e3c360d1b0639825cc15d6096b1b304aa9e3e3a32a78b4e8290c2c3a0929131a8346477a938a78afc8224a514f08d90bac85a8410a13f2784298290c7f8e1f0d0f66830742d9a09cd1aca8cee43ea609c904b28583414ea1e4d04d182e8c1a1e2627840085a7414861f81066e87f6413fa28270be28306419f12827840c85e841ab21e7c9fe3c20042d3a0a4d062682cf45b8e09c906e0829d413292dc7842985f4c2f0a17a29ce3c7e4c1b061e830b29881042cb92ec792638b32a6d8f0a6717a38a982758f169d042985e4c1b260bbd0f61834cc182524c784008266c3fb60889064485dc477012f478f338259c1b36085b0fe3830ec193a162904444b51e1002169d04298f2041b361edb0fed87eec2f4e1e671fd282224191217710b1487dc418520bb1064e82f04178e17c7054d87a6c10f60b7b06b3879ec3ea61799058c8e61c5b0f0d9305c9830f410c53987842987b8c12661619066c4fa1e593616529743c304c1b253687856483224153a2a8798d087f6a650f20871143c34bc3c0a1ef69643c5794722a1fd50b59830ac74c23c9a9043c5a7410a639071bfd85b0c3d86160f0bff87ecc1ada208106c98941e1b361e669c83c5a743eba08dd0eff8283c3f660d6d10408366c13361fdb0444832247fca32bb0fad82b6c1536179b051d8209c654a0a489bfdcc9ec46f635fb05fb830fc2dbe1fb315bd8e5ea6bf72cfb0fd9888043c1e1e7f06b385d9c2cda0a9b06cd8d7643eb60bdb04cd8ff9411112cfb987d8783c3cfe166d125d4a3ee3fb63bea987dcadec79020d9b04cd87f6c77d61ef69dbdc7a6c77292b7b8536835b4101d237b85a78213c2dee1fb30b368e5ee790235d906cd822c43fb6389111b08222419a20c2905244c9ee1002088d194d8f6ec3d020d8105a785bdc3f660d6d1e408d7641b3632bb0f6d82ec4774a3c391ba24f6ee3dee22bb061f87ecc1ada3c811cb08d7641b3609650fed8222414522ccb195dc2b244d2522bb9f9d85ebc3f660d6d125dcf2046bb20d9b04cd87f6c57d53f3b84008f8ec44020d670bb38239c15360d9b042d87d6c13360d3b066882b445a4a0b1112804f8ee10a631db042482c4415a21f5b056d82a6c2f361ec706b38341c104e09651ced8794c61293fdb854487e4c3faa1fcb06398582c3d561e1b0fc48594c1ae21f6306664e76e10a623250fa94c76e1002085312cd835b410da0d5f05ff857fc3efe1df51a2d8b96c19a22d2519ad87d4c5eb6096514758581a5eb708530f1487ccc14922493051d4cd6e1ace08e7054d8216c2c0e0d3b04b2878a41491315b84298b22c47422bca972dc214c3eb60adb054d85e6c14760d6706838e0d41491)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f81145285d3ab0c30801057c89c542d420cd10bab58186125e67a1041787ffc185e096d06b6907041b9d67a184178343ce7417ba18fc4835146e016ba184448ed6419f173a1bf60905043f260cbd0b2e859ac3cd60c730b3982bac2fd617430541828cc854252a12ae098a843f26085320e08594c7cfe08d30b0182fe4155e16ef05c28ec041b3609070bb388b62a54341c1065f58a86557e0a1ea150c7e4c10a67521044482f6c3fb60a9b06cd828ec19f61dfb0f638359c13ce09070fe39d7042dc6094d0b298234c3ea60ccf359087b141492161d20805ac8610a60849369087d4c3d8a08f904b285e143fb16d218429934863ca62878ba90c7e4cef8266212ae08f3fc2ca64f01046982efc2fea23612b10829241452162919ba9d88673820c9cab10ccaec2c6d66218fc99da042ca63e7f04698280c2c060bf920109d0843c760d9b3610c333c76023ea4ba10c2004f0421f7106789cc02f04308ef0b0f85cbc3e6217f505c28ee941491402184cd8366ccb82161f27e0c5fd479c177c1864482f6c15360c9b051d9d70410021f930b298280c199e0bcf0fb8833c42fea289505245d7061a5e55c18afc8bdfacb8308530f1d8241c2ece1f530fb887b14149216c904b25070611aa2abebf60c284cd5021f933ac089ffc2ca608d30fff9f904e9820c892ac087cf479fe4f01061798d0413ae0a3f04068d762e983414123a08275cde823cff2780828fc101a2081171b8caec70c20d9b04cd8ff92de831f3d047194604ab0247810f1f51d06c6821f3d047194604ab020889358087f3ac683165d1e7f859ac9e020c73057585d0c2c06175705e782034650d594184298241c3f8e176704b28e6843e3941418fff830bafc8308010b4e87ffc14761e3b054d8366c3eb60bdb06d38299c13363a7f0644822241b261f3d0f2e8597479fe166b2780831cc15d617430b0196e043f020aa137c0820dc3d7e09af0f8885d42df03175705e7820347fc9578186588233acf030c8923c0dac0411117b8186c996e0615620cb1043152e0666ea7381854d94e06178e1f1cb1c0c2004149209f10b988276c53961f80bac0c32f4ed0155818b4e82f6c18760a9b042d8289c12ce227eb8c0c28743e3951818b4e8326c3f360a9b042d8299c1a4e227ebb40c7e4c2cba1e6b0b3985fac14660ae2b540c20043ffe33ff24008366c19b61e3b04838371c3f8e5601064482224a60208371ff287fd43d7e6b0106bf93c04ea02091f0fc09bc063ee222fea780c7e4c4ffe08e30b2985974140630d90b355ac0610020af1157f5cc0645fe1f80a980c200410a66a010fc085dc415e2490105245d40610a61fff0bb882bc419e20a49048f924062d921f1d04b2984063e660d1ca080c7e4c10a60a830519822ccec0331c10b295580618764201042d833f412ce0b92b500c3224111217310524858a43e3942018b4e82f6c18760a9b042d8289c12ce0cdd057e82e4af0030d1b04b9825ac41c948018b4e8326c3f360a9b042d8299c1a4e3b0505c949ffe3ec617631e7f4affe181a3c8099ffc799c74fe0cfd05c94b7fe10020d670bb38239c15360d9b042d82f6c13360d3b06448222455ff1f81047888bfe2e620a489e7fc7e4c146630fe9a7fc25c41a8a25849c7fc28ec64b237c0987fc597419c639c90f354bdfe1ac63e7e9bbfc326c13360a9b06cd82f6c3c763d7f864482224116208f105244e5fe2df21e05065e834bc7cff29bf0fc94b9fe12c61663179f499fe15e21f809d3fc5a743c4e1e67113fc337417260c3d06c94d1fe19ba0a9b05134e1fe122a0a9d05e385f1c15361e9b06c38211c4a113bbf8f5185ac41b260c8904b38216c187535bf86bc820943cf139bf854d82f6a537f2f3f06298c94a437f0c330b294fafe2e8637490f758298412e616f2955fc5b3c617d32bf8ba1888ac3dd60973060d8224c3d7a237711ac4c2fe3c2e09cf149f4fcfe4fde2c1e979fcbadc7b6d373f868d8594a4e7f0d831e9f88d642c6a23cf1ceb4f4fe2f2a322f18eb89fbc2bf23db6949fcebc4627f1f931dd7834bc3d663f6f1c8f8af7c3c360d1b0639825cc3fd6096b0f41859745d6e1edd0ffe85b742bf20d1305198e45479ad2bdf8f4187e4c15062c9f198f87e4c2cba166b0f35825ac16d60c730b39825cc2ee61fcb065587fac18960b2b05c5858ac16e62b5f056a8248415020a411b0a87e4c19a61ed305c64ad7e3f261fd50f2085794150208b50610828843c4236150fc98234c19a616031c77880d41a261e1914328209417f20c63052c82f3c3dea1ded0bab820342c5e0d0f16ac8967c2ede0b1f05d787fbc158a0b8515e54967e10a61f531f4f837143d8a1fae9f4fc200466ea08b3054d8579c3eb61e9b056885a6c5cb12c9f958f85974463e166b1332831cc7ea21fcb11bb87f5417f21e4117334ac7e3f26331f8ffe8d852463f165d0b35831cc2bd61feb110f4e47e479e27ef16f78b07c2cba166b063987f2c2bd61feb0b1a8887e699e17951c774b07e3f260abd065e85a0c2c6a165305158334c1ae60a1b068949fbe3c360d1b0639825cc3f96096b137c4b7be3f2636ef0b1a87f2c14560c7306b9859ac1436266e9b77c2af42cba166b05b5831cc2ee61fcb05b9878d43fca39389c77c7e4c18a620350afc8c75a7edf306f0ba182bac2dd61eeb0639859cc12e6166b0f0d87dac18560c1b191785f3c3f263c6f0fea85f944cdf165d0b41832f42ca617c306894f1be15aa0921054085904695e286f841187f7260df08730f398febe18e6097305758eb142e853baf84468f63c5f9e322f05a7877fc2ffe1637125789abc7e72174311ac82bac6d5f1f9514c849abe3c360d1b0639825cc3f96096b0b1a8d2be3f2a165c9257cf4bc7e721e1b068d831cc12e61fcb0f39878d42c6a1de5040a8b8bc177d3d2f8ba188d646e920aeb0ef28205418e60bbf04398b8be101a0a8106108295467121f7e9917c7acc2e8623591ba482bac18e608730b3587e542cba3fcf840a8e4e25f9f1f930bfe8b93c7e9e1eb312e788f3e3ffa) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1e270bd38319c15361e9b043d82dec180e1e7b3f248797474fe0b3306095f9262d3a0853066e8a2842dd22fa505e9821643ca60d192da8821f4a6a1724984008299c3cce0967054d8366c10b60c9b066d830ec3f022e110ba85e126d74217c4ac24c7e4c6a9e1e72a424c2224d6020c12a824c200414ce0967054d8216c19361fa7061d87e0411120af106788304ab7130cfd05c9879f414ce0a9b059358e262d3a08530fa99e6241ace17670f2e82a6c1b360da717d25e626100208530fa98359c16ce1767054d87a6c1b360bdb04338266c69023a7f0444899fc18257a898568820dab5130dc105ca5aa263e460afd0bc95ca2614fa0b34a944c31cc12e6166b0f0d87bac71816c898fff929c419120bdb0bed87f6c10760a9b0f4d8366c2f360c9b052d833ec3bf60c0704a38331c3d8e0a2705938359c2e7609fb0f8387d1c174e0ae704838591c3f8e08a704b2940242e4a590906178976413ea6908ac84c353cb9e169098afc82b3c3c5e090f05179f82282130b550bd05f8263d9e085304e487c74b2821f3304699a824b4117a0986068373ab41368d105e75a8261002169d040685fd4192216752898834747e4e1f8117298368c15e2170d066e82d54145a1fe30b5b98a82a013090f2e7897fc482817ff18f2c82c62bfe325d904fa9efc43db209c90ba782c442ead7bf1a1f882d942eca1f650f8f85f7c3fbe40f0a1f8d17c45c5609c932f88780c1b7e080d051b597c69ae20daea2f8dcbc415121f93048285c1418be09c92ca09bbc43d3e5ef184068335adde32a4b06498370ceae20833067787ae43cd20d9918ea87cbae5e33af12ca08234c64a61e9d123b573c63ffe0af706af82ffc2bfe09ff041f8976413ea70f13c6899642e1e31ed90bd79b9c42c6d40f1b5b88237c139217e123b88780c115e0b110b6b51dc62e861fb515a485baad6e317f50baf82724b2821fd50b3a8234c5ca60dc3126b535c616220a36bab8c5a741b860a230611820cc1b3e17fd0f2685d0c58a20aeb066e831cc3e7a3990b738c2c4413914e718fe18e54aece30c9304498308cbe2146718fff82fd43d7e3a53041b529c63fa217310f98822c41592414106979e6c4ab620bf91d78981c493620b65047282b7c90e30a2306498ea441b1960718fc987ffc3e860cc305618294c2cfe0c93040d8306c2ce6097306a582aac10d61eeb059c83634131a09250af687ad4136a1742aad8c5fbc17de0aef24d85e6c617521fa9154a87e3a93634c310bab8caec101a0c0d335885c9417f20cef065b8aafc2ddd66b1b9189cac4119e793106498288c2f9d72b18f4e964c43db2092522588308c1926081b0b398352c53267730a258c27bc2dde1eef041185f9460a2080306498d324103616410bb4859cc2d15773184008308c19261feb040d831cc2ce6087306a587ce42fba09dd15298234cb2820d9b04cd87e0418425ad0a298cce9c11257931910b87faab263493106118deda926309ef04118dedaa26317250afc82fe419de0cb7047790704690216ef06cd8f204b28217f504699a3443ddd7231854487e4c120a0b0506cf833bc14463e92a618c200413ea3325054e8f20465761f8105e385f1c1b3625d9061082a6c3d3608870f438789c11120d87042383684b3a2169d1adc832d4a5a208d705ba82fe4127a0cdd0f9e859742cd60c730ff58324c14460bd6ace8c2b74e5a20d3504f282e54196a3ea505ba85ff411ae0c23064987fac18e60b37043996b46184634c905b48b8a2e5a30d952968cda446b7162d1866d825ec120e175105cc8796412c974d18fee87ce419d60d730ba55e346b28258d184699a3464c2e1f92a468c5b24108a0c89068c82f6c1536087aafa8c57e417f262a11d8085bbaaea308530fe385d9c43421f1cada8c200419e209a10fac85f12a6a308010b4e8214c191208890b9887cc411621f81054e8f20419e20bc706cd82a6c1bb617a70f338e9fc14760b7b060382e4cf3220dbd31488794c2f897a5184009314479020d9b0f6d87f6c90a20c893c4885a045d8e0bb0a628c5b246bb17451b0c887f6c2f4e1e6706449f0441b256851860e87c7290a308010b4e8214c13361fdb0bd38799c74fe1f8106448364c3cba17d32dc05ee46c7220d9b0fed822241452162936c858e46120e1fc704b2834a43e396d9184b282c1c10b60c270f8e59646a54217f505df5e6462d3a519106c98797410c571919f7283222a3233a7f30c8c366cb281419185338799c12ce0a9b06cd8216c19360a3b0f6387f1c18766a91864482224d6022878a948c248c5b25629184008322411126b0131c09524415421f58aa48c2004134209f0a248c2bb41ba578918644822e41b260a67054d9424619360a3b16f282922fe235711040057c4618c6397f3c00858bc90215711847882bc414920a3b0f1d82a6c1b360bdb04cd88c143f014311844482f6c15360a3b04a38331c1492170d050e830b2f2230a9b0f4d9a446178e09c7143c5c446100216070f038241c15361e9b06cd8326c14760ba70fed8799c1912088906c996e043f021771052487cc4f82308b10431570463fb617a70f338d204f7020c88b208c222417b60a9b067d877ec6c514811b03085e9418ca092f2ff05004619125761044457f86105e08010b4e87ffcbbc20c690b348253c3f66220105a782d9cab821e9b044782fec3ef15de18fc999d8482821fb311008359c2ece08e7054d8366c10b60bdb0b3d8266c1a760c89044487f44d60257612fb087dfc2e3e27ff27808238c2ca60bbf0b2e859ac18e6094b057585d0c2ffa0cd304e98580c2f5e70e1040f9a3865bca1f3105245c3863df21f390f34821643e221636afb0d5704eec209630f0f5dd86d8423e7eabb0dbc04690167618fff91584185e1f930fd9825b4197e0cbd0b2e9da042cd627ff0639858dc2ca60aeb1dbb85d0a8ac30a132ae087a0c3f261fff0b2e8f9fc2cd60c73057585d0c146616530b01830bc44020b1d06b382d9c2ece0a9b0f4d8366c3eb60bfb04cd8333c7d4a58610400833c43ee2) (ReplayFast.packedGroup 6 0x169d0f2e8204c158a17830b37831bc195a1f6ebd7cc22c47f8d5af986b38b7fc15360af105ed82222c5f35b79267c822242fb63753327c533e610020af10be6912a2c9f308010b4e82f6c2fb6083b12ec82a6c3d36179b0bfa8326c3e0e09870fc082554c4720cdd05ca82ef416695b798fff82234116209ad06448d7642f5617db0fed830342ee61e9b06cd8586c3e8e1fc70f8e87b342c6e0a4d06e182e8c7d4a0b12bf3cc200410a67139044482f6c2fb61fdb041d82a6c3d360d9b0bcd8326c14b6087b05bd833ec3bf60c0706c38331c3d8e0b270b538359c2e7609fb0f838211c3e8e0ba705738336c2c8e1fc7045387e043ea608d31d789aee4a7724eb8b5dcc7ffc3dfe5db904ff54ee64bb20c0d0b1b828dcbb731fff22dc87e7c4bb24eb906068335a8b73169d0fff934e49d720d3f0656821fc11626339066e82d54123a162ca75cc20042d3a0a4312ec87c74d97209c904589dd6416aa1ea1066e85d4458a268390b065b2e61002169d052182b24fa720d19339c9dd6416aa1ea105d08337410861f590be29ae843fb20da30419834f43d7167399fe385b34c672262705d18793410661e7504ca58ce658a209a30f265f4e614860a910588858329a731fff046a82554eeb2088d04d6836ac18e62d52a49cc5c5419b97139840087ffc15e21f8104cd8ddfc1b364a3906175d8e6f4720b130ff5831ccb0717a398fc98798cf0021652a51ccf20498725239860685d5ac473169d162882cd4187a083d1729530e61a5e7439bc1c8373aa8730bff0b3f832b43e7d7839865685f3ab073283d0fc95a0e612063978a41cc214c16667fd8a81cc20042c0e2e8104835ff661002085324ec8222417b61fdb054d8366c19360cc7066d8241c2c8e1fc70fc0825943e66162d0f50825543e3a1fff0521820dc2ea20cd10b888283293b308010fff82bc43f020c9b1bbf82a6cd5b2160705e382f3412ca0dc50f8e96b662f06096eb56cc200410a67759054d82f6c2c0e088904b282bc43e6664d90fc05536682b24140b26cc5a6c1736377f0f4d85e6c158e0b4715dc5436610020a6704b382a6c10b60c9b061d8aa02eeb30801064d8251c198e1f810b8682bc414594b598b4e8778ca0927959066e50d66144e1e27069382a6c1b36085b05ed878ec3f366780bcacc7c8cb5920d92b4acc214c3fb6558106cd82ccc68c141598b4e8214cb7d209f5302c85cc419120bdb0bed87f6c18760a9b0f4d8366c10b61ec705138359c2e760ae70b2387f1c12ce70e90fa995da413921f1d066e87844f6d20d1cb02cc214cdd925b990f299e3243dc671113a28825943e621f3338c856e661002169d04299706411a64899344c85bc415e26f290fc08326c13361f9b1bbf82a6c1b36085b05ed87aec2cf617070fc382f1c14ce0b870693832242dd21f1d066e82b242f9a5da92400832d417a60d950bba82164121e0a2f0f6782b3c3c5e0bcf0ba787b64d1a1589986b49d342d13361190bab522662d3a088922148d1fc17b540998bb98200c74095f198af7824b413dd4f1985448582c3d561f890bf682b32f63308010ef182bc417261f81067e99864ea31431986a2859e2fa33167f049685dfada330d9f049682e7aea330801052185834148e1e47054d85e6c19361ec704138a69ac23308013b0c87e04d3d20ac92e1483222ec330c9b3c8885a6acc330c9b04cd82a6c1b360bdb0b8387e1c170e0c8906ca82b2472f15c19842987d4ce152176737948366c690144198baf82b7c125a1edeb40cdb224828256e90b6c87b64803361e937648214cf7d21e533c6487b8ce2222c950fa75efa6d7d25dc8adf4ce894a1916be9b0f4910a42eae080128f485d3c3e9e69e90fc08326c13360a9b06cd87aec520216e931685a7a610020af1055090ca2a3d30b110ba7587a62e620c890bed87a6c2e7617570f0882722add3080135b485a042e620c8905ed85f6c3fb60c3b054d87a6c1b36085b0f638289c1ace173b05738591c3f8e096712ec983a4e1d308530f2996502c1d3169d042987d4c139239d92bb491da419b957698f918bb0410654769b6909eda63bc6560119dc5ada610a650c904fa9bb24cad21e533c6487b8ce8a21f313ab4c3224c3221fdab2b4d7724885217b104878785c3c5e5e691a4085bc41b360dc73214579a6de5270a90469828bc166e0acf2d34519a616727ec90b3c569a6100247a905b285d9411ca0c1f27d48778c15e21f81064d920046efe0a9b0baf82b7c17b60a670fea83224bb52082b0fe88370c2ce60aab06c653ea6b8520c890fe8822c4925147a9b4548235483226da93c9483084bb5208a30fe7994a42f9d5da9979085a72db53080104298778c15e20d930fc08228c17a60c9b0b4d8266c119e17cf054d87a6c1b360bdb0f5d859ec2c0e17070fc38281c170e0c890b74825941b2a0cb50564821642f8a17750ba783164179e088512b5512a63f021f1d1ce08326ad1530dcf0bfa96822e153085331c487d4c11620d671cdf83222de5308530f988322417b617db054d87a6c19f60d6704fd820e43ea60ca30b5c50ca62ea21f5b056d82a6c2f361ec704138a1e2ca5339152c2488be2f25308010fc08ea2413e1492985b285d9411ca0adf0f6f9c8a42ebe0cfd20c882e4c2f260c6306e1823341b1a1eab0639832aae4531f930fea8ff6c3f9616331be4570a617b61fdb054d8366c3d8e64298fe38a1e28853080104298222417b61fdb061d82a6c1b36085b064d8251c198e1ec706b387f1c12ce1f810fa987c741a3a1de321e48364c1146170ca1e4c778c16aa0a2caee4c5a7419ba0a270b138789c1a4e0a9b0f4d8366c10b60bdb05e38271c3c761f9b35485fb264522094aaf64ccd643fa96ec98b4e87974f19279890f9196b2483220d92ad64d41245d820833183c8339c15ce16e7054d87a6c1b360a3b0fd385f6c8022484906445e32610a61e5328c882ccc1a666d90a864c20042d3a08531b438e584664a09650fc089764191208890f98822c415420cf105788f204153a0d9b05e385f1c1b76))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb95059a5ccd698a25be8a99ac20042d3a085304d282ccc3ea66a89066e976a414fa0cfd045182cd4b51209c8a49ac27d4c26a4140a89ac328c3ea56135a62896fa4c1497e35842987ffccf4a1f0504d285b242f0a0845052287b2491a20c8905ed85f6c3fb6083b061d82a6c3d360d9b0bcd8216c19360b5b051d82dec1b0e0947066387b1c144e0d6704f38316c2e761f07042387d1c174e0cdb0b2387f1c130e09670fa9830ccc92a08d52aea87b64135e1f57060693142abab1fff2cea827d498a27a88aceac214c3ffe74d53daa87e7cbdaa1f1d069995802bdab1fff064787c7c3f3e0c5f06af833bc98a235950bfa82fe43e1a0b9f0f4f97a5454960d9f0511834b4192574d5842987ffc3dfe0daf0bf7931446b2a1f1d0bfa87c342efe0d3306df958043c065e9505ff859fc17f20d2d17155ed5610a6665526288d6543e3a0c0d0f86834cc2e6659152b009ca14bd2a090f3caa85e0c1add7955a2a29b95415ee16770f9b822dc196e33a71e0282fe45b156e558b1b8235c17f2565599d39d9c2ccab1fff0b7f825dc3c9e0bdf04d7877bc1002169d042987ffc196a33a73b4a827fc17f276710bc1825bce32a094d34ca826b4111a0a230b8682c4c18c67d950f5f90e54b22a1f830b99833743f9a0d1504aa85dd43f020d3d041050e563fea0ad0becac7e4c3c061743057585bac18e616730f0d8226ca5221652b4cac36ac7b4e0baab8cac7ffc3e1a0d7f0696821fcbd2b0c4d052685c542f457695840085a74148656010f71833745d820afd0bc982cf42e7a1775041082cd43e6a1f810f0687a842ea164958b4e87ffce82a094d1aca85bfc3dfe1e4f0fcf82f7c135e1def069f87b64dfca63152d72827fc13c60b932ac0836f43f7a17592d6c58c563ffe461504ff832b410fe1fff065a96b64d22a2415054196456514e0800b48ac20042d3a0a430486828342ea217910fc082a543c9a17750410834f42f4546158b4e87ffc142609e305c995604b0ca1fbd06de822342eb20dad3c22825bae82b1fff0f8694b942dfe1eff0f2787e7c17be0d7f04d7877bc1a7e1ed927f29bf9613ea4670a7f2c5a743ffe7de50b96824b413fe087f052682a8c19ba1ee305c98787469c17de58fff96b9413fe169d065a878742f2a51e5052682a8c19ba34e10f7182e4aa3cb169d0fff9619410fe1ee31643833743d7e2ec10bba82cf4f5cb0a3d0bc956b9617f22f3f0f4e8a1ac657d52e58429931443e3a09f5069985cccd0ca58652cd29e39489cb1ed90ba75e39615127f6531b282c042e021789062b8c2fc152d7f6585b2829743e3e17df0fef820fc3dbe175f045782bbc2f06391505fc8580c60d56365ba329d5941b3e1f2f054f97bc47a557565bd3282034bcca596516158263ab2cb0b37149f94a84167e0a3f0b778a92c17f27670af32c317417fe167f0f9f836bc2fde0bf916555e996100228a70b1b8c024121e3af1059b8a4fc18de163f0b7782fe44dc974658627878fc173e177f0b3b90702b0cb2d870b4e5a1962d3a7af905c9956043f7a17593fd2c5e0c3e9d5fa58400820342ea209950b4083142cf4b68192a6c9a51482825ea52cd2822c4191235d905ed85f6c15361e9b04a385cec3e0e1f4705d387c347f8d59a5a8d287dfc3c7e0cad0bdf54696fd4a0cbf0496879fafd4b172d125257a96be4a42a534628313c3dbe0b9f0bbf98a94c94a09f512ec83224657617d6b152c5b649e4942a586af82ffc1a9e083f3052992942db25724b252de294181a4544bc52ce584153a096505e382a6c1ace7b24b052c27d44bb25621064457c9611626b45064453c963cde47250beb55c963ede16372392c303453157b2584009ad14191208890b9887cc411620ac93aa297514918a7929061083684154249250b2b8265c1a5a0d96a492c34bc10a653c506e287d4c11a668c50b4e85efc3c3e15ef0511857e4ec721e9d056e9df142d7e17f51e708f20446c20a9d06cd82f1c2f8e0ddb0f438789c2f4e0a9b0f4d85cd419ba1fa3043d82dec15ce0dbd124883464c52177c5860a8200c798a1743054085bac16d216730fb58a1baa78b68c50bdf8787c3cde15ef0511857e4455251c537a285afc11a60a153b1c8200c16d23c92a8e2c5a7410a60a430bfa8f204153a0d9b05e385f1c1b761e87054d87a6c2e6a0d35043d8301c1b0e1e7b042382a9c147a0b190be2832d43ca60b750b7482e64110568c5869685f3a918b08531a4087b141b361f5306e387f1cda416f45842987d4c3e661f1d041385e6c15b6175122a25ad1617b61fdb054d8366c3d8e1fc7369096502ba8b15ff05bf834b418fd7545857b831dc1a5a1676a2a2c2f5c2c6e0d2d0beb5a516129a43592d7c98a1415e216f120229a11412ca4141322285cc4191217db0fed87a6c1b36173b0fa387f1ca50a080104e487c741b8217cd04e6831348f096445a41c933e4fcf1784586d594a24175568458483940e41b3650458b9887f6c1911404585238591c15360d9b064d828ec3fb66b01064451e16692a17f53d428214c14861f533f3c85cc419120bdb0bed87f6c10760a9b0f4d8366c2f360cfb0b9d82a9c174e0ae70fe38261c107209c90f8e822445db20bcd311c8320c3f460832bd42c214c3ca648390b989d5a2e50b1783043754a164cf225d8b142c290c11120bdb0bed87f6c10760a9b0f4d8366c2f360c9b052d82d6c1776087b05bd833ec3bf60c0704a38331c2d4e1fa70b9d827ec3e0e1f4705d382b9c120e16470fe38261c12ca414112ec9ffe4e1d27e790b988272419221e110b06820042d3a08530fa99f9e42d0217310428827241b82089104e083464980a0a2d311c82cd42e1a0cdd0f2687ef41b7a0ba30fac87f64f0914c058b4e8290c3caa0cdd0421980142f8a0a19067c87f641b461eb8b002c2b142c321f58bffcc20042d3a085305218318c16661f530f8e87b341b9a4df90b988272419221e1106e085834166a62391b6a537e610021f8122fc82354c5f145f98b4e9ebe4fdf20cdd0ff1859f42f8a17a10bc885d5afdf3) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9a10ba885a448b3a572d05ac996763d320964a2cec29bc3cde441d3c0e5a6762ca60a030fe18b5a2a33b172505678373c3d9e5e9d859b90702dd3b1f93059b97c7410ba0c5d0fa18230c19860c570f9f859fca8720d130ff58206c14360c730b39835cc10e60aab0515828dc89da0dbf0af2836343faa1e3504908290415015f1db2b68243ca3da1ed9049287b3c159e0dcf360e825342f9e0cad0400924749ada0a9b05ed83224111208f10578829243c760d9b04cd95e043f01491d861c8288c19261feb040d831cc2ce6172b0b458352c15560b0d26b682a6c2db60bdb064487f4417620d8d0f9c821042fca08e8b60ed6694145e641d2a0ed13b42ead641db3f685f3a883b1795300e5e0763f260c9304498b62c3f86501d8b318a522c03b1feb050d831cc1ae6166b051587f54afdb1de5176259fb63f9e1e172ef68324c11260bcf0b318258c2f2a15e52f648998abbdb0a1b06b987bcc145631f934f6829843c8217950fea5a7b614aa7c4ca4f6c58843c420978a8f6c7e4c159e58ed2cd29d3b416ca17650bef85d7c15be1edf0fea893943f960a2b0ba1831cc1ae61e1b050d8324c11260cd318aa5d3b6e8ca3af13276cb9fc8a6144ed8406892eaf1db0add066e563b610024d6d054d82f6c191208890fe8823c415e20a490f1d8366c13361f81065890db416ca08e50baf82b7c15de0cad243850db6e87241c10b7782cfcaca94d6d851d832ececda0a48b2b6c5c9417f215f9048782b3c3d9e446d06cd878ec2d760a493b3696694617e0dcebb36c20042d3a08f1050e8222486220bdb054d8321c128e0cc70fd385c34105a0a7d2a3687a842ea9546d85948cb048e59446d84008266c3fb60c8904449beb4b34a0af10b7887e04196208eeb7d6cc2fcbea14fad973f8224aef5b0bdb0fed82a6c1b360a3b0fe39aeb6e3020a48a5d6c3034497573ad8400948e479020d9b04cd8376c3fb60a870f4383224111269ad0fc085dc4599569ad840085a042f8222a5069a87d5411e216f135808c5746a4976ad9cca8214aad5b15f9066759ab63d660d2ea356c7dc4158a2308ad56c200414920a3b0b1d82a6c3d3616db04ed82ec42d0209f0a656c280c1ba574ad8fe18233aa95b09c72b9682592895b7f2d0524828ec2c760a9b0f4d87fec178e09c72f965fcb62c52772caf96c214c2d624d210b225dcb65dca24c6ab96c7c74ce5b6101042951cb62d8a0812bd96c2714554d5b2d8fc98594c3d0621a6b996c214c2fa60a4cb196c2e14c821432d842485924fc6a0ab30b5987acc2c4a0b25045282a942d4a493520a0834bce66a747530ba828bce79a5fcd35169e8b4e45a0c57396687cfaf45b0c1739668263ad45b1f17396685d7ae45b622d06e7548b63e7a165cb116c2a243f2672cd0b7087b842f1216530f0d8346c18e609730f15825ac2fce080d0f4b87a0c3c867fcd9a1085972bf9b0881064087ddc70820cb70f0d8346c18e6097304a5825aceb9973cd8f988322417b61fdb3f6682a6c1b360d6734c65d7362d3a274314c98370c17ba165d0f9e83374fd9a0c890b9885b24dd917ecd85ed85f6c3fb60c3b054d87a6c1b36085b06b382b9c3f8e096728c65cb36d7ea668d064482f6c2fb61fdb061d82a6c3d360d9b042d82d6c16f6094706b387c1c3e8e0ae7066d87f1c12ce1f0d28c68370cd31a1e2f0b4e8214cb29a0c4d045182a8c3e3a59410fa983374134a1ec92468986d42e660b930fde85d64bf4a1756aca6de134d89a08cf30a694536159e3f38b0a6c786c1a360c7304b987f2c3ce67a4d05b285d9488321fd4bd26c7f3c2f9e092d069882a042eae0a5504069f1363faa15e505e75b1363f260ba90fd48323c3e1e4275069c5e1363f26604d05d48323c3e1e42750f9c58136119e1f932bc682d942eca1f1f220c8df5aaf1b0acf0fc98594c3c360d1b0639825cc12961fcb0f3987ce43f9e17cf04968c7e42c82175705408203414aa2c8705e75a63610a61785065194dd2a31b169d0429976a41b260cdd30da8bb04d2b22e530fa959a361512169d0fc987f442e621f31045885b2415926ec9066e87cf4f01a430d05828323c3e3e0cef06cf82e7cda32408d06e1976a4e4920cd6a046c2ce412960d4b05a59f1d418e6167304b98203410e6166b0415834ac3d3e165d10478c7e2861b1f9304299e0342ca61e1b068d831cc12e6094b0f398592c12d64e0d35068370c51425da906cd965043ca64190a706c7c3c15de15ef04f797c642cba17e51c8a5a8363e720b3905d488c4c13725a750b2e82da42fba0a810fe785f3c125a0a5539145e0363f261fff0fa18330c158617ef0b3f9f46416720b4b0fa5825cc2ee60c6b0b55826341b1a15e50af65afd62d3a1f93042996be4d08a70f50fe885cc43e6208b10b6482b24dd9250d9066e8778cbb520b933a288370c17a617bd0f299dd6491320a9b0bd885bc4f6321f5b05e385d443e3a1e910ef682b3c99ea08c3056185fbc8cd20d1ea67ac2a243f261653048d85c6c2ce617730f858242c63cd70f5864482f6c2fb61fdb061d82a6c3d360d9b042d8326c2e760ae70b2387f1c12ce359531ba82592a6eb70e90fa958dd6100208530f8e965043e6657692942899fc91316575864485f6c3fb61e9b06cd85cec3f8e359504e4585d610a60a270b1390d6415361e9b05ed8581c178e09c7248083222b4eb0b650bb287c7c88321edf39148307a84eb26d50b295f1d612960c730f0d8335c7e7174758bfa99ed4144e16270f138349c15361e9b06cd8216c17b6160705e38271c3c761f9b064494c04111167b5a35a82f6c2fb61fdb041d830ecac020a9b0f4d8366c2f36085b0f638359c2e761f07048387f1c130e096730da82594a66a17312f5a586d610a60a451eec87c72bd6b08530b6487c74b2820d3325ac9b4828d6b169d0644822242e6208b10b649bb2419ba0cfd225a82a6c2e0e1687053382e54e5120b92a25ac200410a60c9b051d87b1cd6021f8104d083684ae6a1f1d068e85ccc1a665b88ab9ac5f1c3f8e1e9b06cd87c1c3d0e) (ReplayFast.packedGroup 6 0x8551f5f59c8ef7860bcea391c2a243f264e231e0b831cc2fe61ecb05e582bac2e861e8306c18597412d60b6b04b985dcc3c160d1b05b989b442ca63f510f048582413a6251314e887e229c4766232c2487ff460dd66239fa899f0a8c4774231e0b831cc2fe61fcb2e118fd44c4470b730bb982dac5d895c238f04878d42e8223d4ba11c7e4c3d3a7fc3063987f2c3fd60c9305e1837743c6a0d831b318fd42ff8708731fa899f0c14560d73050d9baf2cf871e351fe7858d2f7876bc30b9b9b70ad78716f9059b9cf0ee48675c3049287bdc3c0a450306975b70e166e45c33ae1dfe0c194a172537415170ee48617250f7b9250cbd861fcb0639859ac3d0622813b8157b0ebc861fa12d61834bcca066d830b36857942f9d5ac386b690cb48e8609433ba182b545d8a1f930b35879ac12d60c730b39825cc3c560b2b0f058346c10ea1ef506c1877b42ca61f1d0b7682f1c7a2a2140bba1c7ed43faa36af0f1551d0e2d3a0add04018779468421fd50695821542f2a0973054087f3c11d608410b2090d643fba50d9066e8370cbb514943843982dcc18e617730f1582dac98855e438f1a858d43bca0be534c15590e60de0a030fc9879cc798a09730b418dcfae48748fd057585bac18e616730b35824ac98871e8327be5d10eadfa0b92aa21c7e4c3f960c2b3c21c31cc12e6166b0f0d87bac2e8608030501880f2ff0748fd2d4182bac3dd60c7304b9859ac18561e830f1a877942cb94b838fe5828ac18e60d73050d8224c197a6ebcb6c1c7f5493061f950f15824ac18e61673040d9baf2d307085532415260e12861fb4b8c1c2004133608c70fc087ac43c995e83a19698772dd075a832e4187f2c18e62d53050187a0cee055a839fa8821cc16e60c730bb987f2c16d657ed22415720e3c6a16350ef282f94411264838fca8d60289071e3534419420c7ea168838f1a87f543f2a6082a841cfc0410e560839fa882b5416e640990fda5bc0ed4021f80a781d5d44149177038fe5820ac18e616730b35824acff996b038f88823443f220cb505248211413920a9d05ba835d41606178d06ca5940e865a74dca281c250c3d060d832d019380c18e6166b1331859741926342115a48206a9c071f930f1587fac68420c9305698c94ab4072d69043a8fc044cc57203860e8371413c608b2a101d6af411263e7f3c008b07c157a2358aa01d21f419116403a1969ceb288070d9b04cd9d7f2b007753d1ce290cf441017003840085d9c59160d9b0bb08258451116ffd854e82f1c2f8e0827061382a6c3d36179b042d821ec3cf60adb058382e6411a27ff104b25b7f615f20d9b0bfd5d7f610021e613cfe597f64e420c9513645e7f616c21f80acfec30142c0a08eea4fec7a8c446971fd85c997bf42f2561fd85c995bf42f257efd84589d2f2bdfb169d04298278c3bc65a3cab7ec5a7410a60aa30451833743dc61f52a57ec5a743c4e1e6705c985e4c3bc63440ae7ec2a242cd6096b0639825cc3d961e0b13688eaa2b1fb080105e08272291fb2e170ba15c3f63dae0c0d0faf583f61512160b0b8587e2410e20828a7bec597410063420abbec328c114608cf0be7824c4155a15e51e9c5cdf616d6290531bec5dcc86fb0b731fa85f5f62c620a80aebede8242ead6d7d851c82f629afb0853052482ec41a76085b0473965f63ea608a30426525f63c761f7b0524827143f2208d8bf3edfc4486215e7d85338259c1536085b064d828ec18766780bd3ed6be444015a7d857d857ec10720ab8b93ec215410820a80b13ec27141491427d8b0591ef418e60803102a531f610a61e3b069d8366c10b628a10473944d2d0fb68e10644521f6498e08b10524541f6865a1f4f203ec2b148d5a0965044488b84120d77bd9e408366c3fb66f3ca3dec782c12e6096b1b5a5aef6e7020cbaa5dec5f8c74fd73bd844282ce2a77b0d470463956f2877b0bdb0bed82a6c3d3609470fa3956f63e1a164cb2dec7e0c1b8a3375045982a6c2bce0bdb0f4d832241112169b0b1d9ac02dd7b1f9304498324c14662662b35ec2294f67946bd840487c9414115abd8bfc9fcf2d57b518104008e9fcab020d9b0444832243c7608b105589d2f6149217710fc0592f62d3a4e3d345e924e43e6968bd840088a949c7a1f150b9a902f61aaa1f80bf9ecc124479e3748b79ec322411622ec6bb9ec795412aa0cdd044a87e02f67b16a51f9c8786c76123c8ab99ec20041ac21f610fc050cf61b361e270f33924f2da7b2ce10f13534f675360a3aba9ec200479c2653d84b085d843f01793d863985fccd27b23391a82524f62d3a4e3d19ff85e4c2e6a1f35053e82cf419b94e3d9d8285a72ec7b089306498258c59b1463dac248280c60dd5a3d866e87c8c3ea54a3d84988f9cae47b1ef704fc8333ac47b32911adf508f6d87a080f045685efad87b0d2d0b568303ae87b0c0d1cb0550f66d8e3c8106cd8266c3db61fdb06338322411122ec72b6e8200410a67a5126ee823c45bca1f710b1482ec4193a1ec10be387a6c100e6ddd0f2985f4cbb520c12b6eecb51c2c894ddd8429829241476163b054d87a6c178e09c7064e85f341a660d1cb0eedceb4b5ba09f51e408366c13361fdb236e55b7612ca3ba5181a51b7677d61df504eb56b76e9ba0d2eb56ec2acc2c4a16a51f9c933d43c360ced0608831cc1a160cc8ba6ec7accdd3a58dd048792374deb958dd9bbf9deb4beb948dd8fe785cb41b9d50dd8f9f85cb42efd40dd859f85cb416fd5f5d97c082002debb1e2f28ce9d572eebb1f9305b285d943e3e17df0baf87f543f960c2b0515831cc12e60d730f0d87bac14363f94baaec373c3d9e0acf3cae51576ce5a0964bcaedb9742d620c8905ed82a6c14760a493dc882e1489ca5e9cb72ed7a74a83a0a2f0b6c87b642eae08cf342e8931cf72229e506cd8336c18f61f7b0fe38269ca8ba2aa70597551763e9e1f910ba887a64150608d8b42ec200414920a3b0b1d878ec15361e9b06cd8256c3eb60bdb0b0382f1c2ef609c704cd8322411120ab10fc082bc41542))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8010b4e87cd42e6a0d15058a902f419b9618ba7e09ccf283170a890fa4825243d196e8b8f1d93c0a9d1772030fa95da2ec8066502ab45c5fe411fa775ca345d94f410017a8b842282922b5170cb30f5982c94114a16a51f9c8786c1a36171b0639825cc2ee617f30685879cc12160dcf0f6797c2a91170bc70fe382a6c1b360a3b0fed9044abe1716cf0497858bc139e0d2f059b85cdc122e082f0687879b4bafa175706d49600c2c0a0c050f028233c199e1ef72ff182a243f42208106cd8266c3d0e1e27325e85f3c12620c090b10821c415021f890620833b419917a0bb9c0828eab417178318c25a82e181a5802a505c78ec18f61f7b0fe38269cf65a0a48ae05c23543d9e640aa605c7e4c14060ad30bda5902e121e680b20a05e02e17b60d3b20895a02e81a60ad90b6c87b64194a0aa50612824942e4a1757059b85cdc159e09170b67820bc125e162f06878273c2e9e1f4f06d494acc3f4278f338c987bdc3c0a08050502834bc199e08cf25c18c5f4d9e656f30fea8360ca72616b506da9cf0aade71f930fca824842cba51130b35829042c820c7304a587fac6a262d9504495b3ce10061de5061187f546992092124395e3cee3261f930f7b989cccae60d2f25c199e4c2f9e15e50fea87e542cba166b04b5831cc12e61feb068d8324c112617c305118594c119e16630f3187f3c199e086d2fc9595ce14261fb306b68ca1c5d8a166b04b5831cc12e61fcb068d9c9cc3faa15e505f285f3ca2261621354987f3cf9c6377f2f095c9ce2dea08f525b1589ce3d3a0add040187794e8e61fb338395d1ce1a5e4b8333c987f542f9e09212289921ce2c825112b839c284c1ada432d3ed99444c12421fd50fe5820ac18e616730b0585c2c2e561eab0f0d857cc1256089b0541970cafb67169d0420829042c825eb30fea85e543f9e4359286c83374bb521de306e19d344119e1ea33f3e57ace3f96082b0639859cc2c16172b0f5582fac3c36092b044d82a0c9a6552b38fc99434c3d3a0add0401877943c6a1fcb0415828acea260c730b39835cc1a5e08730b0585c2c2e561eab05f58786c2be6092b044d8302c3f660a833e6987bdc1ada1e052e1982a0410824d333afe94b8caba54d33840087e4c865a0d830b298234caba61f810bc8988cc3f9e1795291985f3c1a1a63930ba885f8468420c75067a85bb43e9a174d10a0835c415c55233847698f4ac4670af11c7f8e6fc11115c338b4e87e4c10a60c2106009bd8c11ea0cf506c182bd42ca608d32ae99d7f48fa61fcf16ff90d643ea60cdd04f183074cb7947d3854490f4c10521f4d0fc4834342dda63d38b118374a87a717b105b88333ca0fa0ac5153c98cb2aba7169d04298326c2d36099b0fcd82a6c3d360d9b042d8581c2ef609c70f538579c3c760c7b0bb38349c3ea60cdd06e29c80c3dc608b333718ca9c14917cd38b0487824f02664e323f185f3c3f9e08cf0536858143d4628a106cd9f38aa1a75e43110b87f2a81a70b373b2990d4ceaa608030ef287f54159e56431fa898d4c7e721e1b0639878acb2c56353847a96e4a86a71fcb06398786c159e3f392a215d54e159e564327298fce43c360d1b0639825cc3c56096b18475854e3f2a165d0b35831cc15d648fca729cc85c91f97653a32982b3ca8865e42a329c2acc2d666453056787e4c2ca656430f0d8346c18e609730fe5825ac3c6a40e30b1a5914e3bca1e350fe5831cc3c36514ca429c7f2c14560c7306b9859ac14362052afc9d940c760225b911005de4e11161ecb1f8959e4e2cda65030bd99384ab7271fd523b88310412425112a9c9da6743f2563938fad8336c15360d9b051d87f6ca80575938ba387d1c15361e9b064d828ec2fb617c727f15c64e7ea20c61043982dccac860c730bb987b6413e61fcb0f1582dacafda7912ad49c8b8419116a93854487e4c3f965b130f41859743cd6096b06b5859cc12e60d7304d58782c11560d0d15c0823343bda0bed0bf68318c2ca61f89046985924a7020a83054d8cdd41476627cad89c346c12e6096b17625cc4e1b064cf4a989c200415a20cd105c882a8414920ac905845d44ea886172525c15944e2c821f38a289c200ce22579138fea9644e3f2a165d047a9bd8ae22708231a645444e14c22f8505405044e2cda5402bf09cc1643eb55e1386cd87f6cbeb94e13840085a7444020d670bb38239c15360d9b042d82f6c2e8e0da7069d832241a1e487d0b58833943dca095d0bd182132f02715e50f1a87f2c14560c7306b9821cc2c160c0b3cf157f8e2c1247e30f0453f8e1002088906449a804fdf947e38544830c42c623ff0b5f1c214c2c760d3b0f4d8216c2bce08e722f187d4adbc708a30f265378e138a1f91050e9aef4165145e385419c80af3c748e30b045678e3f1217510f48820a2e3c71e3b063d87dec120e0dc704d38db94cdc60a4904e28ca9acdc70849042291572f5c71f930429820b4183a72e38fa994b8e11a63614b171c278c183a1fccbe71c7e4c10a617670ef382a0c1b066b62b271c2a242ce22af0bc71c8bc4150158e38b2385834790148e385448782414622ff91ff85038e17ca165d0b2a82a02dec70a8904018fa0468421f49050851d8e1006342106a087f72d6c772033b0052d8e101a49631f9c8786c1a360c7304b987f2c3c561e7304b587a0c2cba0b372cb1d9f0c411e0bcea4b1d9c8c2fc20b3730d18f05c18e609f30fe582bac3e36622305e782a243f261fff2f21923f43f420c411fa887b6414220a810b448592410aa16210fea82ed42bca1e8306c1859743cd6096b06b5859cc12e60d730595826ac14d60d1b045587bd42ca60d0d040e88884119a0dc3063185cdc3dee17cf0b369268cc3ba0d9304b39c92410b60ab1061d8322293471e0505029d2b41a5d61a3854487e4c179e08030ef29fc8c3db274a30fe5820ac18e616730f0d857cc12561f6b0bda87d241b060a110b29835044eed74a385449790c3faa0c41042a82a0410e60c7304f9878ac14221f490bda5fc8e432e3f49271187f541882) (ReplayFast.packedGroup 6 0x1f5b069d91aaaf27722010bff9a4ee3bea6ddaa49dc214c88760d3704db82edc16ee08f7057b87d4c1ace1767047382a6c1b36085b0fad82f6c13360d3b3e1d9d7f4d8757c3b96ac94c4cd8775eeb0f1b530ee14860d7530d5825d2c87708b104e4510eeb076439b05af560ee139e0d0f27ed980ece6b60d2eb01dc214cebfa099b0497858bc69714fdbabed90e6c3bfd57db8efa8865c8d9616350fca85e0c4e7e1f6f0bff8ad2ac7b761db0fd09476c2d9e4ddab6edd676c46ed4ddb84e79976aebb758490b018c1bacbb7162f0687824bcd3b559db8f599fb2ad3b73ce12d058a84cff4951dbbf8d9066ac3b7575b059b94b6c2d9e6adb04e78343c2f0631850b179ce6c8eb60a9cb56dc35b410da61eab96ddd7f4cf0152dba86d8fce43c360d1b0639825cc3f961e7304b5877d42c6a67c31a575636e5d822c9114505236e108a0b98b86dda86c153950db8efa8865c8e461ef6bfadc77d4432e5c6b27119920c2c69575b8f5994d6ce6b5475b85e38209c1536179b056d9e46ae6b75eeb0f7b54d6e2d9e169d04299496c3eba08dd0efe82ff4dd364e9b22adc2a74178e17c70fe38209c15361e9b06cd85e6c19360a3b042387f6c15b675fd04ba82dd482260a950b8882994e2360cd0a92dd8e6c2cda0a9d05e385f1c3f8e0a9b0f4d8366c19360a3b042387d1c154e1fdb37cd8343cebfa41130532824bc83556f9b840085a7419ca16e50f728257412ea0d75042687c445921739bbafe824bc79c1639ba6f590e6e3bea46cb378d89cfadb371711056887d6c11b60a9b0f4d8361c3e0e0847065a85a742e2277ab131c5066e770a549b335696a6add37166d274ddfb2c14fd769b8fc98324c1126763d0be194072b5370d2f3f65877d446ed729b843982dcc18e617730ff582dac11260c931216895c2a9371df73bc98357c2cda086d063987acc1b3e0b9f0b358ea4cec797f1b8af882b3cae356f1b8f4e87e5490a61634ab8dc243c75e21e170f179ebac8fd60dcea58dc57d454965a4aa98dc200410a60c9b051d832ec1ace711b0fc0829243ea61ef111605e46e19a20ad1068885c44e23730eb04005446e148a09c8b08dc282c5b8a763cbf0dc20041a2216c1066097facd436089d050e83074e4360a48b50dc2f1c651217c6b90dc214cf0360a9b06c38359c196a1f5306ba82914188e09c90bcd822eaf0370853059d87e1c955609c90bc3829142f361f670fa957fae1476093b054d85e6c3f0e17871b4851faecbd60861063094fac9dd6496b054054fae19020af7335e9d7ac2cee0bad26f5dfb2c18ed75eb8efa91b2c9f5965ebb4f58320415ee66bd2f755a7ae9dd67eeb20f582eb4c3d75ecb0fbf507aecdd61e7ebf75c7accbdd71df523659080a9dd7083f0f59877d4ad1566ebb71598f2c1a5d7aeb853687eb4166e1ecf2cb59d1aaa5d71e712e7558bae2d4a26d11b3c9c1aab9d70a8937b58fce4e0d60aeb0f75831cc12e6160b0405830243c620a310498881143f121e211a7f5bdae15121e1b048d8346c2e360c730b39825cc2ee617f306658592c12160c090f18828c4126220450fc482f643c4221c4a2b5c2f3c17ea680aacb5c373c7ea2496b8439879cc16e60c7304b985dcc15d60d1b05b5877d4738d566b8b0283014119e4a3d0667569ae10f60b7b3965529ae3f960a2b0639835cc2c160c0b3065571ae3bea21973095531aeb8560800ba35c373cf0d61fcf0efa9d0aaf0d75ecb0bdf561ae3cca22013f0982342e0d715f5247e541ae15d61eeb0639825cc2c16080b306553eae2bea64ecbbd5c3654127a0b74b3d5d76ac6aa547ab854e82f1c3f8e0a9b06cd8326c144e1e8723459d62afb5716fd049a576ae108e6dab9a6082a729b571e311f249692aab57166b04b5831cc12e617f30f058a122935741ab1e7092b2aa35717110fa8586ae3e220882a0d5c2a7447120bc7041382a6c2f360a3b056d91aae19a20ad105c88ff42d5570a492555c32d44c7172ab840099cace95617f30639821cc15020c212e155d2ae10021e090b04824c4146217b115c28d414b3fa0ccf0fe7990ac158a17e30fd687e0479020ca136fe59cae10020ac13a95878242c12093105188ae14119e35052cfe82e143f9e1fad37fe5d4ae2fe60c0b0639835cc10e60a2b309582a0292570d67164582a6c4aa5612b8efa821542c697e2b854c8350411316e2b854485a947e721e1b068d85c6c18e609730bb985fcc3ce6090b0f049872c2c117c2b8fd682a72b8570ae13615c7e045e021e5aba15c865c63f1542b8fc89ea2ac8570c9b04cd82a6c1b361f5b059d85c1c3f0e0bc70f1d82e1cef96176f358182ebaef973ce10fd695b2cb796793d0b0556f2ec1960c0b06b9828ac3bea31f8b1e5c2a24d4960c930ff58586c7c920c730bb9878c4146208730b058282c15021f8913688b6e2c3971e3120e5c28c47fe17ecba3659692abd971df50bca8865c2c6976cbb27185822ad971e6f358187aba8d971df519d35eb2e2f9e0dcf06368f2029597468b06e75cb2e1a320b58a965c2a243f860a8505018374c2dda7ba0a665cdd643ded74cb9368824c46c2630d3060485904508968cb8afa82f3a919740cb25d65c32e3cca086527255832e4da2693ca065c5994440235d904448ea6c1acd774b8429878ec3f8e2e4105b685c72b6971f930ff59e10c1835734b8fe7834b4c69733a72d2550d2e1002169d0f9a9dcf42e694d4b842987db43f7e0a9d048a82f1c2f8e0a9b0f4d8289c108e36a51aa95052e153a0bc7054d8289ceb154e4b8644882442e220d1105d88f584a1215a4b86499a92e2f86082319295c92e2cd6096b05b5831cc12e617730bf98782c16e65fe2aa25ce3e41b9d644b98aa85c4a8897169d042982a8c11462c78a425c5fd4da7a3c811e708366c3d0e458aafc5c214c2f260b9304518f762af170853060e828743ea60a4904518b94a97170c9504265ce2e122a084ca9c5c214c176609b30fa95f62e153a20210fba5b62e4a0e0b92a6c5c21c462f1758b848a8da9470fd658b85029a1f28b17)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7517842983074b1a21f52a28bc2764d24d7917840085a747902484b1e709b4f41b361e8706a385b1c8356170d053297f1c847a6c17066e88a94177a17bd058a828b43f021ef105509cc1c15396c17840085a74107a0a3d069a825543f020d113ec55a05e2cca7a7ca40bc599444020d670bb38239c15360d9b042d9e02a9fcf51670659859943cca22010fd98359c2ece08e7054d8366c10b61f5b05ed85a1c2e4e099b069d9fb9c13ea69e70f6b9631c98cd69e786879879c2eae58c725655879e2eae41e7ae9d9a32afdcf1e2f059b828bc95ce16d904e79eb9ca9ce0dcebd73c23541a1e4ce721b352b9e159e7ce70f6b9631ce1fa4c66be73c343c89ce74e72673d1a2c2ead74e7b2739539eca8e1756b273d2b2c13ad44e7bbb3857c4b5f2658b20899039cb18e4f6736b35039e2c6e08d705eb82fe4e6954f6786069232aeecf1ef7069785fe4e53663671fa896af4645e3f3f1f3f54d9e1b7a0842b1b3c5e0c86cf5d7d0bab890543e9d6d6786c785fdc197e5af920089962c82260a1f0b77858fc3df2734aa8b3d869c2ead61678b058242c84fa0c730bb982bac2e363e86ab33c31cccccf0a8b04a58d992f4cf08730f3982dcc18e609730bb982bac1a360b6b2e33c2b3c738d6c6784c28964298cf08010b4e8290c19ca0ae504ae82d74fb561f5ea433c7dc42d8a1778a833c2a243f261ea506a282d143f1216530b76932b2af4f0b29052459e9e2ff27da706045ee9e1b361e670bc982e4c2d460ca3153c58e9e3d665b4b2d255f69e2fe60a0b1489831cc2ee6161b06498b84c4cc579a78b0191242b34f08010b4e8339415ca0d350faf5869eb18e0d0f3f53c2cdcbd4f1e2f04e79849c2df20a6506e783034924e0a2f05679d29c999649ab11439b29c3dee080506675b29e179e45273f935d29eea7a2bff06cd8266c3d0e1e2724d59149c179e5327069791c9cfe4f706b0afa8a92c15d638a70649831ccd28d472798e69a32c9ce25b4b064952c9e50ca0b63311e54c9e180a4e3d325e8333c869617cf0fe79c1acc5d652eb28355149e2db25926bc93c5904408959278fa79a49e4b960a9ca493c28bc159e49ab23135849eb98e6627056c85b641b9e0c0d0fa79d4f465956627bc639d09a8c4f5a8b05e75e89e13b27fa4ad13cddfcbeba0bdb054d828ec19760a4904e287e44143a7146a613c580c437d7427b0138373aa84f0801051d829243f2208d1068887c443f020ca12d355809e181a753d056799f1abf8f47ab1e408366c3db61fdb386559f1e1a5e0a2f0f5990f1c19260c1b04b987bace0d67dc6a1e3db71cfb8f0bcf2d05926aadb8f4ac70f7b857d4674e706b31758224c15d609eb0639835cc1b965a0b3a1e93b1c3d4a27d515d353b1e3e0a3fd504b296cb43cc60ccf056282e0c3e9d4ac7a58d939c42f9e7acb046785ac4b5255cc7bc638373c1a5e17f90f7b9332cb4166402bc63da82c1b9d58c7846a878bcca8d48c784068f202e18f0853051d858ec1a760a9b0f4d8216c2c0e15e7047382594e9763454bda3c203479c22a12b5a3c5f8cd9764bbcb9a3c7e0c12666abcb1a3c336c3c76090724be829243f2209c532ce85d42ca8f0a2f2ca35151e11327e2b06745651ef48e4140b4a3c358c3cc62662b8a3c23c4165151478fad82b6c1536179b06b38341c9c8f538b04b25d91e1336322506cd821245e297a4786d49891c13ea080d0f0b9a02c179d6247a4238785c8ad57c478af8835b4865a2e371aec8f204a87a0d9b05148266c9a7a0a48a423c2ad4f7f616f90b928785c2e6e16cf0b17824bcf30e1e650fd9836cc2f6609cf04008214c105e1f530bb38366c1336758704f083784b0d57587a2c389e9c1a1e75fca2c3c343cba75798784179521c122e6287050982fe4139e668706879ea1c79020d9b04678ec04ad59668786879ce6cf50f086d27fd877d4166e0acf2d058c4fac50f0d0f0697835b479c209cf3afe9682c89d954878f7b85fe413f21df9268383764544a3185059b8343c159e09cf0667834bce00e1df50fd688204432e3c0506cd9388ca45a4bbcb983c2f1c104e0a9b0bcd828ec15b651ab05245341ef40e09171e408366c1a8e16c70f338273c1a5e0d0f0b4e8333c119e64070bf192ef41b261e5d0f5185c34b17639b8bd03c245ca80e0d5f057b877d4432e2e972f659fd6c3c6a1f7f0ff282eb43cfd54078fd69901e159e1fcf380397b2c2e321fa1363d5c01e166e0acf0fe785d3c3bea5ecb3aed8fd429ff71fa1056797b2c3f9d67fb840082a8466c17bfb8f0b8245c2e6e73faa5fdc78143e1173fbb35d82b642db21ed9065282a94139e0d0f0417858bcb8f64a7b0b6782004166e1f4f0567824bc2e9e1f11207d9b5ec1a5e44fb34bd82a6c193675fd0fc087bdc2f2208d1056d85e6c104e7c2b0fe7877d42f2a1635253585f3c14da0a9ca27dc2004108216c105b087bdce55617cf05369c36a81f7080106d985ecc4402586b301d8359c3ece08e70f9087e4498d60a9b0bcd8216c2d821f870bc3834ecd5556d7bb2bd82d843dee1df52311595eed2f60a9b064d877d4e2f5697b8fad82f1cc2f5717bbafe9188c3ded617b8400823443e421f81064d8266c15360d9b059d85c1c3f0e1e3b05c39ac0a94f716cf0497924ac8eb6220125dd85d3ab8f71fa13bdd5b1ee2d9e3287059b85d3c7ea21f11043989a4c18e60a6d0fd687f2c2f9e1fcf0efa85e543faa17e531115deee125e76bb0fa785b3c2e9e25cb164592eee3e220ad1134987d6c11b60a9b0f4d828ec1b0e173b0423832d41002085306ba8227416ea17030fa9858741492084504e485f042f1a6d9abb5dc7d3c2d9e2b4ab35dc20bc159e5f3abd5dc20042e220a9d04139a86c2f3616c1056d87e043e4208d0b65dc364c3fd249fcba5dc5a7495fa09e33901836f474fd58bb8b4e8307413c61fcd05c985ef474fd40bb8f32974ec44015f3bb1ed832cc2cca1e650fd9836cc2f66493b0fd09ccecd2760b5eb99dc343c867609cf2e9d50ceef276693b0eff574ee1ace08e716ac82a6c10b6) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8533afe8326c13363ce1054d8366c12a20b3b0f1d85d9ce3ae1f52a657c243ce15e16650f02947dcbc5e5f2f1ac895f5c851d70af8517938bcbe5e1fb328fb93cbabe5f0bff3c1b9b23a9e5f6a2f3afe82d841936169b04cd82e6c15361e9b06cd85e6c17b617070ba382f1c2e4e0a670bdd85dec17f61ea70433878ec18f617671e4085bec168e0b510f869543abc5f15ff2c1b9b23a9c5f462f0fd9836cc2f665bf6a317d47dcc91e428f3517d933cc85e080128c78db94121208a106cd9ba3c1a8e08c70b608db22c85f080104298290cab9e09090450828a4dd1e16c133e78db941b3608c736f187d4ced9e0d66b3e7c290ced9e169d04a38289c1ace09e70f869a93c1b3608c70f3394ef4b21e56fd10bc5573eb39e4bfb0fed8366cd49d59cf84008290c156216b13747832843e427acf05e282ca4197676cf854d8291c178e160d064e5eb3e10a636e506cd82bec2ff60c670f3387f6490ce54cf045187d4c4b821f1caa67d76a45d0d64cf84008214c1486434f0b0e834a42c526a4f06cd87f6c15f617fb06338799c3e120ab10b589ba3c3fb20ca10bbc8eb1c11461f532b278359a869f169d04298290c949e1f3306999a93c1b360ddb0fed8799c74fe0b9306c987ef43d4622353d2787c2411620a49051d9593e15360a4705e38c882f49f08010450827c2d49f0a432c715293e100208533dc79413c97f608a1374785b04ed1e08a30fa98359c2ece0a9b06cd85d1c1a8e1f0d37fb5413e10a60bdb0bed82a6c3d36094706b387d1c3e1a678f8fa98228c14997b8f8b4e822c4156216b10524828ec3c760d3b054d8366c10b616db0b8385d1c14ce0d47047397e2c3e1a4d7d051e82652a31f418f3d0582922831f08b10f8e8aa1c3e116e8f84009b0ac19c1768f84008214c118216c129de8366c3c761f3b0bb382924a2361f52a147d323c2d7e49f705df5b23e11fa4fe6a647c58dc11fa5c3734055923eebfa0b61064d85a6c13360b9b054d87a6c1b36179b05ed85c1c2e8e0bc70b938299c2f76177b05fd87a9c10ce1e3b063d85d9c790216fb05a382d443e1a550f1ac895f5aaa1f710f04849643c132a0c4cac87c5a7415467ae50b265c43e2d3a0a4325fd822c414921f1d374597e2c1a5232a70b0e8228c16320c432ed482134147a0a4305b0879843dfa099505c985e4c18261ea30fec9bfdc97f608b1052487c74153a16c52433824a416a208d9050c5bfde12120c4ca7fbc22c415626b0105249c46c16517bf7bd23830dab7ef5df7240b8297c3cbe179f05af823f42e5a6df6aefbc5b3c9bed6df7bd2382b5a9bef08530fa985d9c1b36099b3afe89144b86e4fe6a4fbc23f42e5a4fe6a8fbdbddc12fa092f048b85a7410a646f7046e82d4c2ea65036a37bc273ce5ee0d0f0417922dc1b9d72f7847e88a1c1a1e082f367b820342ead6cf7854e82f1c2f8e1fc7054d87a6c1b36094705138359c3e8e1e670f8685b3c1a5e7443341b5bdde10a61e17313b82db42eda1f6d0bcb8293c2c9e09df06ef823fc19fe095304bf87c74178e17c70fe382a6c3d360d9b064d8211c3e8e0aa70fed87a1ce4ee093f373b820343fad6e778feb9631c906e172d057f87814d06e0c89055187e34987572778bfa9ccf49a9562778400936dc1702178104f08378417c20c490b0b8325c10ae0a5705cb901dc2d2e09150bfa8f68280ef1fe704069631c153a3c810b9685f1c104e0d9b0f2b87a6c2f361e670f028211c154e0adb05ba823441bb258daa6dbc214cae6e0a8f0b478227c193e165f04af8354c2f3e48b70b4f97adc101a0ad6af5bc2a74178e17c70fe382a6c3d360d9b06c38251c108e1f47055387f6c3e1a5cb7241b82b5ab96f0ad72c6385cb416be1e05341b8322415461f8d065a930ea916f17f5054e82f1c3f8e0a9b06cd8326c144e1e87399e9d62aae6f5937269b96cdc139e7d36ad9bc5a7410a616c304e1822fce71617f52aab5f4de1a1e0dcf30c59325a9a6f169d0429877f417fa173f0bfa99eaab26f169d046a944dc11ba5036a89bc243c3d9e092f251b87b5c101a48c7054e8366c2f8e08c70f4d8211c154e6f9aa51bc343c9fce6c373c1b960dcafae5c379bd2858dad86f1e050bab82034906e77bcb21bc7f3c2e5a0d2ebc1bd437417fd5837a06e857fad06f4b8b1450520de101a33253afe540de2d3a08530fae877f417fa0c3704069156aefaf0ac10b7455f5e10a658c73f6b858bc1a5e1ef7068785cb4195a75fd0fe785f3c1936099b1e7082a6c1b360951059d82f1c3c7617671cca9c75e6dca0a1d052482914c8757ed78687858bc166e0d2f0f7b82b3c3d661df5144b91b2ce5ae7a273b455cb5e2df20a6506d29b35c179e080d20d55b35ee0d60aeb0b75831cc2ce6166b0f0d87dac92ad68d78fc982894168a52cb0b295835e3d5a6546a06bc5a7410a60a4306a385b1c3e4e1e6705c9830f43dfa0d5d0bde828b42c5a170d060e8228c6cb17d5786c98799c1b364d578fe39f0aaeaaf377f2fae5555edb561f46b2abc200419360a3b3a5e5655e11e20af11cec5255e140a080506e78233c199e0cad0b9685f3c3f9e68d104698280c3f860b1306318358c2cba0add0ef282a0c3fba0b69054083084e0ae0d9b046385e9ca0ae17a3068482934139a4b80b82bc5d9ca12d505784008266c3fb61f81055885c22df2f16510fc885e4414921f810f5882722f72f169d052194d9ad72f080104cd87f6c822624c70444832241476163b055882a6c3d361f8105e385dec138e6196b4cbc7eccd02e48172cd25465e877a0c88b0cbd5cb47829419784cd8376c3fb6088928488b794460a0a9b04f88256c3eb61791254bc5a442ea1729785629ad1aa52f0dc3145058a5e2d3a1ea305c28a2842c7a5a7ca64bc2354be2d74978b6d82f6ccb160c89350082ec2b12f16770596831da912f17cf059687f3aa12f1f93042987f1cd0a272e2af8bd75f4b4163ce1398b888041ace08e7054d8216c3eb60d3b31b35cc5e2eae45173fd258c5ec2ce1f92a18bcf2041b361e87205d9052cf22d) (ReplayFast.packedGroup 6 0x16730fb5a4a05450276acc940c5e4cbb52e480d140c370c194641dec140c786c1a360c7304b9878ac2ed6096b0b2e823d48ec60a8d1f40752063d7616e9236f792062d3a0a43066e8a24c3df9f88184be9512c1726179338fe825ac3bc609e30b138249c12e6444b0f4d85e6c1a360ac705a387c742e1a0dcd0be69eb8b5e0317c104ca73c06e77e0b6ac780c266c3fb60dbb0fdd8351c118e16c70f138799cc4fe0ad90b6c87b64194a09250b9287b3c2e6eb30184008785c2eae0dcf0f1782b3c2d9e174f448087bdcebfa0c8904449c17cbeba0af13580825f42e1a1f813b2f828ec865a58bb048882a6cb2be7adf0fad8581c9dbd89018b4e85d5c145e16cf0fa785d3c101a0bcf610087e847ea20c61043982dcc18e6177304a5857ac16d638f927f382ab42fe217cf257e9ca5cc52e08cf217fac80508021e690b1e94a5c3e71b20184698228c51420add06919999b84036e7f27f382ab42f9e4afd394b98a5cd9fe49ff5a0090bfd0801b401abbe83114bd5e28a12bb48992c3e398401840085a7410a61f5306b382d9c11ce0a9b0f4d8216c3eb6167b05238329c1576177b0f53834ecf72e63ff066e8bb04b3fe7d3904888594414921f81050e82714782a0b28b1ffc5a7414861e5d0fde87c0cb3fe7d390b288292419b20a2926f1567fe10b2542b0ba8527fe2d3a08530b1e8a2842dd2577d048890bfc3ea60d67047382a6c10b61f5b059d834ec2ea21f91052482114b1f942ffba5d83074e70209e6b67fc20042d3a1e5104a8963fc1582163d0b74563fe2d3a737f0f2e976a43f7a0dbd2bbe95dfce9760dc505f38b99419b1577f84298290c3ea60d6732bf82a6c194e1f02b9bfc5a7410a60cdd1d3f8bb0413c67e7f32bf87d4c188a6adeb2bfc359c16ce0a9b0f4d859ec2ef61ea7042c9ee5c134a0cd8bf3fc200419421618b73fc5a7412fa38f9257e82e4c2f2617cf0ef182ab419ba724b0b518233ac4ff169d2b5f825f495fa0b930bc98778c2fc60cdd0b5187b3c3c5e0a2f040098efc1ba20bd1040b836dc10ee0a770f5b82adc97f638f90f7c824dc16d60aad04989cefe2ee6437d2ad558efe1b9e38f904b582dac12e617730f0582dcc159e69bf0f0b8fd44e37d69bf8f0b906fce37f16cf0f7b926bce0bd41bf8af889b442f9e723d046782ab4e49556bf8f0b924fc3f420dcf0f67828bc3c5e1737215f9e99c7ea142bf84008214c159e17570b6787bdc101a5af9202f8322411120bcf0b8685f3c3fa217b105789ac048c7a58bb0fc0828ec3ea60841065882f043d820a9b046982a04119e167b05109a4fc1b265381242882f4c3bda46df0ba782214d5ba7516b49fc5f34a701493f8b9b87b3c145e1e2f06e782b3c2eae16cf2b1f9d0fcc34d563f840085d5c3dee080d3afe9017c11120bcf0be782bc4432e463d0af287e04e4fa0c34ba1fc2ab42eae080d05e785f3c432e463d241fd8f7c7e721e1b068d831cc12e61e2b0bb5825acbdbe0a8105f2830d43f2a165d056e8a2841b8608f523b158f7ee0d60aeb0b75831cc2ce6166b0fb597b7c15020be5061a9854c15ba080314508370c3d4641df8fee82da4119d5edf842a95fb418694edf86228d29412ca7ff10ba851b7e1bb20858bd6fc214cb5f21f52b56fc5a743e4657690bc987b9c2c7a179b06bd82162d9bf0d67047382a6c10b60bc7069d8a962f1bf0da93a9e5637e79c24d5723458366c3d0e1e27271e90d2afebf3c8106cd8266c3d0e1e272345992f2cebf087305b9831cc2ee61feb05b59d8f2e6bf08fd306b54d7e2d3a0c1d04f1822cc3f06344104c95357ef74e795ebaafc2e4c2f2671fd2b7e8bc12f2bf774b1e405657e10f60c7b053d82a6c1b36179b05ed82f1c1336093b27f19d25aecbf08010b3d879ec15361e9b064d828ec2fb617c737815497e1a5a1f9305119b17af8bf0ca90b5482922d8bf204b32255317e80fa1f710678831141492461f0f1d8366c90a1485f9ae285f3ae0bf5af921ac979f4e3f9405f84468785c2d9e162f2ad79205c81de5a9f04be823f42faa1ed5114399a7cccde1e2f048782cdc145e7557044483224a8961fcf0bd8822c415621e6b06b59955c2ce60d73054d826ac11560a67068682e4c18c608ccb34fc57fc1a9e4daf0b1b56a7ee53e0a2f04879b6bae53f0a130f029def4c726488b05178243c9fce16d506ea878bc2eae080d059b85a74159e0bcf243787f3cc43e08a5247e82bac2dd60c730b39859ac3c361f6b388f9aaf4777e1f3d0f2e8233c2cba1ef904018333cd1a208d30f11970443fba0d9b06b49ba2c544a432cb88fc5a743f260a4306c18594c11a6461f066787be4119e16b132775187e2bc60be3153c9112cf3120ab10b4a9465ac43f6cef0444832242f621fd1045882ac42d626557046782a6c14ce4bef055982c947e721e1b048d8346c18e6167304b982bcc129609ab0bf587cac1a1a4e6f3b7752fbe91fa0aeb0b7587bac18e6167304b985cac3d560beb06a5824ac2de60d0d346887e4c18a60a0305429dbbc18c60acd278c85bb419ea17b4bb77d4e041b266abd0ef6858a41b861f3d056687ce415c6164104dc8298418427928b677c5f6c3d361f472d059f1bac9df1ea3064490ef41076666f051e85e6c177a08a70f7e503be121e5daf050987814ef7a488b0bab82034a4de097d0fbe82df4145e1e2f059b859743cd60d6b0b39835cc135608ab0686999bceaae0889064487f3c2f6208b1055885e54caae0a9b053382e4c9cdf0c630f8e877b41599666f85ed830ec1536085b05138359c12ce61fca937d3f9c75e21e2f2e375f1be865a606eae37c2b3c90de1fcf05e785e54432e0c350ef296c4c7e724e52a437c7ffc129a699506d6581be17b617db0fed82a6c3d360d9b051d8251c1ab60a490f868a794f7227daf05589955ce2362155254b5f6bee65a6e8aaed7c28bcdb5f175726d7cd6443c5e57d6aad7d32bce35e22010bb38366c133649afbafe85d5ae35f175728d7dd7f48d5e099b060e8bb92bd5f169d04518a2841b260a3d0f66821328d5f)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1ecf42f06b78679022e371c4899fec1b360cd106ed87e4413e2e121054e617861a1e99e1577092eb41b9d99e1846abbb8513c209cf6f306278610a61ed90ba78273c1a5e08450622ad884b44e1f5339a398d1c1b366b96f770c23558cc1aee1b87e8ab4b9dc3e661533063b86121663170bb985c6c7e7196e18544b3c042c12087105389e38bf5c362e3054e82134178e08a3159c6ab8615920db0e570c59ac12d60c7304b982bac1a363f39383568b863d060d8305f48c113f9c30c750618820446d899ce1854487e4c2ca60d2305a29419c190a1f89043887fb522c1a4e1b83582bac2dd609eb0639859cc1ae6166b044d8372c3d0668d10b2e82a143c465066f070c3355a041a0e18fc98360dff821652ffb0c2a250ec20a491b728592416221ded0fc485d44139208710f4887f443fe23b09307e61d86143a36e4fdb0cfd4417e20a730f39859cc12e61f0b0f059c60415120a491b728592416221ded2cf160d861512166b0f35825ac16d60c730b39825cc2ee617f30f858782c16e636e50ef682874149216490fc4821c41a8a9160f4b0c786c1a360c7304b982bac12d638f912256458610520d913ebe87fc382c358c71c7c82dacc6fa724aef30c59b480bd9e6184fc877e411ddae61e780828c4e6f98e6184fcbc984ab55b661a6139151bacc31e2d3aaf659863bf25fe2f330c35a45d89a6618f01822638cc30a13047e8243c3c5e0a2f453087ffc185e082f693062986e6be1756f930c58243c622b84e930c373d84c20da904d482d5b84c316cf7a9082b642db21ed90652830942c5e092f04e7a34842e6e1e17059b8343c122e08010b4e8214c14864fe7065687bdc159e64370be785d5c3e9e174f6f10946bcf68e268d2f41836943f4acf214950a5a843bda0c1d050e87d4c11a6c5a166d082c4412220a490fc0828ec2c761e3b057882a6c3d360d9b06738596c2ef61ea70f13a0e8410860c7d208460e862d3a08d9066c826641032083304d1833739b4317510fad8236c15361e9b051d85cecc8760a48e2d0c200410a61e910bc8859443f020ab177508292414761e3b054d8366c2cf617070ba38339ca0ae09cd79208313417a6d6a0f750c592413921f3b06cd9415c2f627312eb50c7f048dbd96a1a9c082a6c14760cbb27fb87c743f8e082706cd85e6c3fb60adb0b84b8284b2ae33c1052464a861936099b054d8366c16760a470f1d8db9410a60c1d050e87d4c14927d3938eb6d2863e3a0bc70be38209c15361e9b0bcd828ec19761e7b056d8791dc1420a493e9c9236c2ea23c0104aca8283c143db2104006828610020bc70be382a6c3d360a3b05bd85cecdf2e0cd8e790c359c2ece08e7054d8366c10b61f5b059d8291c178e099b069daac83b6431f910594bc0842ea1ab21840087c74143a0a493e9c8e4d3a6431e830b2e87794186a0855047a82a0416d21f390fee8250411d628d91a10634863c5ae920fa90c7bdc122e1737729065486712208d0f290c24bc3c2e09cf0efaba4843c5a0d0f202faa483d2437a470bab6a487a2424fe74810832b5bc420bd6e890c29fc195a7bf6f090c2f1c3f8e0a9b06cd828ec3fb63d7eef10c8804d32e44030bb36b8863c7609070bb39f17c9c8db62186b385d9c11ce0a9b06cd8216c17b6099b069d9d7f4a8059a218544936ac3c1241cb0b04628862c161e0b0639825cc3fd6096b04498324c1046242d19296f0861b521756ee10c7c74178e0a9b051d832ecaf4d8c2184fa98d2be843096d0f7b6d086b18e0956ea10c7fac10360c730b398362c2be6084b044d824641ba67e2b054c82bb42c2188218f1085fa3e04309110f7887e03a04308f526056408611fa4fe70f56832b4afae0bd6ffe0c214c11a63994efe0c7ffc2d663f390f0d831cc3c561fab047a8fa043f6a081104f669f0614260b3743e0e3c041b361e3b0f9d825ec2c8e1fc70bb385b9c3bcec24105338599c12ce0a9b0f4d8216c19360cfb0efd8289c13761f070fa3830ed638216cf0f1782b3c1b9e0a2f0f678e3e5f383096b04b98346d33831f93042982a0c2f060d8335b187d3b63831e170b67a930581820ad90b6c87b64194a17250bab8214c101a72db05178373c3c5e0acf05e79702c3e9e174f0f7ba8d0505821fa11b7282874183a0a490fa9898d42c923595572082b143fa20ccf7d209f38b058336e5042982874183a578b052487d4d568235953e9cab9041a0662d10f5885ba34983080104298374417a217d10bdb85ddc19ee08770f848355c126e7a470556829dc6dca0c1d33c7703063c5e1ecf27f3bdd04145e0dcf056785d5ce5b62e970f7b7dd06145e0acf0bab82034e5b60dcf71a087bdc155a1df90be78233dfd02ab41842987d4c6dca1f85050e829241362ae40f1a0e0d05468317cf055687bdb068308010429bfa043ea636e5045182874af160a490bfe87f4c2c92306f7120bc9043d9a09cd572087f443d6209b10fc087f6418420a810f7b85a74179e2197317582f95ac820c35066787e5419f2165d060c9e3b35c83080136f182724c6720dc104ca75907f4823f39383598c5c3dd64d8b10a07e9063c36171b063985dcc2fe6090b0ff8821c44281f241840082134149a2c515780789062cd63faf04b5709063c2e173705678373c2d9e89817a20828bc3d9e1e2f7c407d10610a60a2f0f67878bc2f9e4fe7055687bdd9f020ad90b6c87b642eae1f4f0ba7afa044c6a4a0b0fa982694865a7d39148095da4ebfa0b6149408326c17a60a9b6a4073e062d3a1757040682f3c512e21977b40857943f424359382fbe6041b860c3d2f7eb92043e7a76ad06519c605bb0208cf052487be4865a0ccf05d285bc4c821dd8186519c604119e0a4921968a894630a0d510f0182214780a65750b2e87f44b131f98184298364d250209e3176087d4c5ca66bacc4c0c5a7410a6fe810fa98db941146578b2fc5820f52501fe81860e8db937d03169d04f19c80c17260d9306de830f5c901f6818af89017c2f9e15e5061a87e5410aa0a8141408fce4c2a6706b056e8200c2dd6) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa810420858c43fe217b1043887e242c920db16e1087934149a1ecd04ca828f41325947184f282f9415020a710ff887f443c99b87185678243c3c2ed0710b7c8245d7842f0718b9b9682ddd61d0718f1787b3c145e0b375e108373c122e17370baba7ec6101a0bcf70d8830142c0a228706678233d8362c1610556a8ec4ac868ee165708865c7ea2e3b10f418790c2cba1de559d8c30d410aadfc1054078ec7d2c2a4e0d1d8c7e4c2faa38f904ea87df42cd61e6b04b582dac18e6167304b985dcc2fe61ecb0f15857ac3e361f0b0f058346c16e63f394e7082a146e020a0328338351415a6fce110a0786c6b4168830d0d8eb98471f1c1b1936898bac3c163c512a2577ac610e24318cf58c366c3e75eeb1fdc88284c3c5e8eb1848787b3db06216d90f6c83294184a09250b928273c159edab1dc5885d5c1a1e1f4f05178785c166e174f4c5882f3c3e22080d24639ed1c79c20d9b39cd9eaec3dee2dd51c4882694170a08d1046787e4582c20a490f96a8d04e18e1fcedc58c2ad5516298b18bab8343cf18da8b1846a82fd4145e17570f0b8343c3e9e0b370ba7b3cc43deec1113afe8266c79c20d9b53e09c78b9e6315f15998a08c42d3a3c8106cd8231c3c4e1e677998a8d049fcec16104be8233c17261793053e8cc13e663cd3104296ccc62eae82311e408366c110e0d4704638799c10a60d0f0fa785d3d9262cd31fc9893f9c3e5a1fcf257e90bfc4d1a3a4b0fd0ad0043ea5f93184bea81442f261f2d0f51b0584119dc9318b4e85c354682c13127f387a5412fa0b3d0bc9704c704623c8106cd8231c2d8e1e67068787d3c2e9e923127f3b058412fa38f9046782e4c2f26166b0b5182e143d460ca306398a9e462b617cf0bf98333c3f428e60c918c214c3e5aa3417d7087f3b0463b4315e187f0c63e5af0d0de18c343d4f821fcf0f9693f9c71f2bf51144285f3b68633f5105b985dcc16d638f927f387cb41a1e87c10fe7760c6159e09cf0687a20c4f18e1756c418c23543bea8ed105178785c166ea7d10fd0abf449fce175751a09f11d4f82485ed7e8ce3e416d6177305b98fd443dee178346c887d3b4fa3cdd10babaaf454f823ce145e89d7f412fa705ed5e8ecf4490be4fe6c5e8cf20488067c46d9e8ce3e42f9e1fcf242f859ac18e61fcb56e88f20479c20d9b3afe8a3eb5ba3080d40e8737462eaea34127f3825f471f217cf0f7b859ac12d60b6b0639825cc2ee617f30fe58782c16e626d14b30a3984119e0ccf4f6887f3dbda281d185e7857942f2a0834ef68c20349abd9ed1d3e085f8cdb163c80e768cf584a84d8ed1efc8b2344145e1e170f7bbd344166eaad16668a9f0479020d9b0bab906ada4a1aad184be8e3e42cd6096b05b5831cc12e617730bf98782c16e626d142a88366c790217570406afd4399a34fe74668c7cb43f9df4d1843083184166e0a810439879cc16e60c7304b985dcc15d60d1b05b58e3e4b8cdc8d18fd0ac3442eadf0d1bb65956ab61a31e1754a882034145ebf5127f387bdc3e5aed50dfa8c25f416fa38f90f7b82cdc179e166b0f35825ac1ad60b6b0639859cc12e60d730bb985fcc3f9609ab0bf58782c11560b731368a15441b36176762a88299c2cce0a9b0f4d8251c3e8ead5176a8e9f043f9dad518429825343e5a17951fb587c34106a0c3304f2965f38aa35f8b1b72615463ccea0510bc987cb43d46966104676a54615123c8106cd8266c3db60d4704638789c3cce9a5127f3825f416fa1f7d502885e4c17260a2f0f7b82cdc2cba08a3055187a8c54f29e610467956ace6fa1e4960b066946145e1ef70f96a8145e8a24afd4928b494700a20bcec928c2004f5760a9d3f0d9b37c2f8e1f810f4d82284108e0ae74fc882a4c81adf4518b4e8214c3e1ae0513d5d82a74d06e0bc7045182a8c15360cdd051d8359c13ce0a496b3087d4c2c3a0bc51a707814700a216bed028c25f495fa1fcec028d590c166e2197241f77e462be2de60cfc8c200410a628a13eab997f45d820c9504f187dd43ea61ec1557087e14aed1fb91f9c88343c1a5eab910f67a4e43572309cf0bab83034ea79f391f1c887b3c1a5e9391f7708373bc72308d53fd2820042d3aed91067282b94e1fa3a38f6c8d75f465961756e6c8c30c4cccd8d918bab8243c125ee99104fa8f20479c20d9b0fed87a1d33220d0f1df5666463bea59a6f4c8c343da322b191066f820344995b191bda382f3ba3230ab504e792eb56522ee912196bec441162097d333783223dd23fa91044698e4ceb26488b2d13981bda7c20c890444912b498bedde0fd48d282c1b36099b0fed87eec18ce1e670644b4a441111b291922897a0ba523c291382fa9f0412fa7c46e148ec244134ad491200887dc419e20a3b0b1d9214415361e9b0af19a443a923a4912d5682e14832da491842987e442ee21629242894e0415360b7b06b38e61c3ea617d32a676c246100246ad6f88827143f22177128a387e043d821750ef88c214c14925aad051d834ec1536085b0b038239c12ca0dc50fa99533c3e464c7cfd88c2124865a097d12289c17da62291114a888366ca08a3480e988c5e14148a16c9064482f6c2fb61fdb061d82a6c3d360d9b042d8359c174e1fc704b3986d4b0c995118429a44441b360ddb0fed8789c2f4e0c8904449cf342e620ac904f89bb24d3d21e5317d2644461b8eae2133968db93822309cf059b85d3c975a0dcf7770834bdf7c217cf0af2b5044134a0b85042283114a87a08cf25058366c13361edb0fed836ec3f760d47046385b1c3c4e17a70f33acc045f4a0c89242f82b743fa20bb12c638210412fa38f90bc9859ac1b865666ea08e1f8480fa4a0b12cd8333c1b36099b0fed836ec3f760d47046385b1c3c4e1e675980822243f9e485f0bd885e54b18e097d05be8e3e41726166b0f358318c18e616730fe58262c1996083504bc927b417d187e1842490063f7c3b62144f09222da7c20b1119e090cb4c3d2724904be97e2ba7c35a273dc8829241476163b054d87a6c2c0e54aceef0eb78413ea) (ReplayFast.packedGroup 6 0xb770b9fa96243bfdd129d094a16254492d648d094c26dc176e1e77047b82bdc3f6e1e6d0606b67256392f1893f537d8a6166e17370b17820bd245216f90487905051452d6497770af9243c5a16cf0497bba23145308d56914b05241a5dd2298509ae72324530b376114858bd0451c2298509b97230453dfc9059b8343c2d9e414106d48273c125e1e170f67b40a4121eb78971c4b00a41a5e1fb31682a60a5fb120bcecc14cf385905215f14f44720a769e20a657fe4a334529e1d029846ab00a41a9e1e6d48c4700a7bd121e2d40a47ff2614ca0da54f7877f263ffe09f50f0ba5f2411020d3704db825dc181aadc8cbe4c343c3ffef3c905478227c10be095f40a483034101a1e2d0b4fbf624133df3c9a0a0836a4181a090f61e487b3d0291c3c98f1687b3c1a5e1fb304e7824bd3f620dced6e4c3204176e08f7057ba8e243f661e2d5c38797263d9eeee10b178373c2e6eb9c9cce4a2523b393096d44c4667262be217f90417828bc121ed1c920a06c7262f5a8988e8e4c785c125ebc210fc98214c2d9e0dcf04e785d5cbafade890f16831b42f5aa1494ea485f3c3f9e0d7d0bbeb6a242cd61e6b04b5835ac490a0ccf0639859cc12e60d730fd0827cc2fe60a8b0fc58252c3d960cab0ff587c6c13160c4b0f0582e2c1a361e4b441089b45b69231cd0467a43243e9e3185048c82b14e006220115e587c14170a1f850ba7ad9843ea590c98fc9bed243c320b830b2985f0c2e26f7492e7e828c415da0c0905a682633ee931fc504c282964428209910638881143c620c08fda4f13c5da921ea4eda4ed52446260a890fc9aea2518121fc504a282d141a8a370b048c8594c3f1216410fe18b9cd9b219d499945a8523da931f932e7e87d142ca617c33cd36d52612620a2339deb95262cd6096b06b5831cc12e60d7305458252c3fd60d1b0f259497b129309170b9b824bc2c5e41417a10b7a23429317f9432470526125ee588c0a4f792411aabe49dbc490503bc930d0f6b24824bc2e6e162f0fff834bdcb120c2eeb24c7ffc1a7e173f043b822fd271186498f59bbb848282b78904978273dbd1217ad063685b3c2f9e8c210bab836a58491a2498f36834bb84931eb30bfc9f69ce53617cf451089b4534421fa12d0587e4c10a61fcf3b4d87fac18e60a4b0f0da8bc4199eaf891100bde25df1217830fa782b1457961f0505c287e142e9e1f5306198594c9f5617c30b01b5083df13310b04676be26ba7641e731d382f3bef1374cb18e66de27d2420dceebc4c24c414460c930ff58206c2c360c730b3985dcc14960d4b050582ce43e720c091189829c4f24d9389ef44b8e263c5ac388d1c4ed0843f6dc38986e78ebc5d241fd898b67834bddfe21fb34d78af085a9e216f9060285814199edff10467796263cdade88d2c4c79b4122e8589ccc4b5a2411fe0cff6f44666263ffe085f0b2f8257dbd1189898497b8623e3137f5f2c4b878dba3130a135744646262e6ede88f0c4c5cdc122ede8920a0606263f26165306918a54bbd13ce8906e767a26450eee898697aba263f66b4f0e744c273d1d1316cf7344820bd2d11d6898f59bbfc32d13bc21264b79a262eae0da9060691a2c105e3ce0dd44da35d1811da898544bf4243c5a0d2f1945835f42efa09130f09859ac3cd6096b06b5831cc2ce6097306b9827cc2fe61f8b04a587b2c3e36098b06658782c17160d1b0f2589b45061209197784829c410e22ac50fc4b7c24a0ce162f0bab836a4125e09cf122882f3cbafa78df218b77c263f8a0c8513e27bc272e121fc50b3c825e4dafa0be90f1087fc32e130a890fc99419c3d4a0b4506a28594c3f12f30906188b9cc3fe2651333337cc2615120bd91adf82fa43c421ff105a4ab02306130c593fd27f42615120d2f194585df42cd61e6b04b5835ac16d60c730b39825cc1ae617730bf98342c3d960cab0af587fac3e360ccb0f058346c3c9608ab05b989b4534120a710f38821c415020b0d0fc4820c4ab561e41730487a9518120985046487a352011e6098fc987f14168a1fb9103a8594c15a61712cd04c2a243f26160906048290415021e21660487f14168a0d450b2987e2418620b4905ec8d6fc2c26ac098b218374b981321854604c2a243f26328b0b35879ac12d60c730b39825cc2fe61ecb0ff58332c3c160d1b0f528dc04190a1653174587e2320131f930b2985c8c3cc61712c004d27b4558a304adff8c27e52dc1dff1c77098badc761eff1865982c94114a16a51f9c8786c1a360b1b0639825cc1ae617f30fc58252c3f961e7304b585e2c1a5e8bf18b17824bd0de29af176f885d5c1b525ea72ebe8373c139e7f5f2c6f9225bdbe308d51fa8b1bc57842b4f10532836942c0a08cf04e785d5c3bea9fb11c488f3842f0609190fa7a47c45426268d05e7b3b842e9d91f1e0f882f3cf576ced0e0f8c790c3d06d3210b2e8377567619ef1a0d582a74178e0a9b051d9eaecfc36711b0524931ad4de30a1d147071bc6155a6e2ac378ce3e4139e544b7578a6bc6450eb4f0f578d75f42eaeb4f106d49fd7cb1be17cf0fe782cb4acd5a2f18f3899e9c3c620931054082f643c424b26f678c5a7410a60a4305e9878f43e05b4f1de10b53c6b416a4f0ca78c8a1c2e6ea4f1848ba3ac389e31e851aa4613c6122ef0f0fc78df38c7f829970ec78c30d43bca5b133e716a3c63f960c730f0d9f38be1e31ecf0f0bb83c42e6edab0f078c36943c0a0c050b0288a1c2eae0dcf0b9b828bc3e9e0b3704678333c101ac16105e787cb4155aa3410fe78350db6e1bb71a9af87d4bb6e393711fa88218417e20a730b398262c199617eb517064dc79ce257ed4cb8831cc3c367ce306cd8789c3cce2ec50b4e82b7419ba1de305418264c3f7a0cd905bd85dec15361e9b05e382d9d41c199718fff87dcc13e61fcb0f1587eac186a59130fca858c42cba080305b49d3443e8208f570708204413da17b4e738c2a242d3a166b04b582dac18e609730bb985fcc3f961e0b068d82dccf9c60d9b0f6d8221c118e1e674a38830d410aa))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0xa6f10524600662d3a085304068254509e208a3055185a4c3ea60c1d53f482a6c144eca6919ba69fa610021ebb0b3d8329dd9e277d7236f66fa610a60c9b0b4d8266c3f363ce1054d87a6c1b36085b04fa8794414ce15e70bb38349d09e21e930451aedc39bd37b471346877d4179ecf2150f48326c13360a9b06cd87d6c16760bc70f1dbed85fec283610b058e3e418e6f8f1547883355b1e1a1e9cc748350c10a6aae96db887a4c11461f53060ea1ba42ea21f5b066d82a6c1b360a2704f38799ca6bd86e9848882c44a6360a49054d82f1ce301aae98400828ec2c761e3b054d87a6c1b361f5b0b6d85c1c2e8e0a67067385dec3d4e15e70f1385d441222aae10fc0b13a4d7c645e33dcba0e8389d3085329afb59a43ea6633904ca663a6100208530bc887e442ca21f8106a1a35a5b6d20a3b0b1d878ed36d20a9b0f4d8366c2cf617070ba38329c14ce0ce70af38789c10b2535f767887d4c1326f2410f66ad283b6d38a69052466da62d3a0a3b0b1d82a6c3d36167b0af382164107ae4810f9ebe7042cba1de576b4831cc3c3699c0f6b4e65c533822e791fa8635a61002169d042982f0415d21fc170b487a4dc9020dbd68b4829241476163b054d87a6c2e8e15e736f193a2ba2d371834f5882723c2d308536b348292413920b3b0b9d87cec15361e9b06cd8289c13ce16670463aa9a3acd30853051d858ec3c760a9b0f4d8366c2e8e0a670af38789d54d36de35db8729a63f060cdcc534c214c2c92b4a10ef683074638208010f4885e44e6261f810538821c410823cc0d634c20bd98d3090f0f178785c145e16cf5b9482354166e88690f67bbb84450e0d2f0fd987bdc13520d6d7838621a62be21ecf5834feca5ddc2097d1c7c87df416fa166b0f35825ac1ad60b6b0639859cc12e60d730bb987dcc2fe60d0b05458252c3d961fcb0655857ac19e61f0b04c58332c13561e0b068d8792c16e626d11f9c8fd44139e0d2f0fd9aaaa5f862daa90f1682f54155a08535e1087f3d8552175751a083694180a16054fd88333c119e795f1d258366c3c4e1e676f5487a9503120945046987d3c3ea6535f060e9d88413cddea9854487e4c10a61fc5064282a143f1216530438830cc3fe21f53051c8228c2cf20c6304c976aa6e496bff12cfeb0aa3555316f90412877e413f2c2a90f96a0aa42f9e0a6d68c470aa7ee521fcec154c77d41512a4a9235ea22a43c620a310ef482a043f120a55041a85c84191a29f8d254c77c42ce2c0a9187c82a043ed21fe50fa0820d41a9a418ac454c2a248d7a1e31051882a043f1209911425702a63be21671187c82a043fca1fe1041a9b19c1a9a0b2306c67dca63f5ad188db94c2cdc1b9e1ecf72c4a2524cd5a99c906977eca6122e9b290bab76ca63d6699c8cd94fd8a419661eb30592822942d4a3f390f0d8346c16360c7304b9835cc2fe61f8b04a587f2c3ce6096b0bc585cddb252090f2c63878b482820d2f0f0b82cdc2d9e082f45f8764a682820da904878785da252) (ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x92f0b92ac1a39b331fcf0be7a86c56f11b599c2ccab1a4117e160f0f36b6ca42ffd8599856c85b643db20ca5055283094124a172506e7879b418da17ad0bab828bc125e0d2f0ba787d3cbafa1ef70fe785f3c1b5270031100ba265ae327647126a87d6c15b60a9b0bcd828ec1a0e82991945879ac510ae5490b398233c13160ccb05c282594158afb19066760a661512769b13aa87fac2c360c730bb98292c11960a0b349eb5e24119e0bd905c28259441aa0ac505248333c2c92c718f44cf7c64ed36275533af8d84c1036161b0b3985dcc2d160a0b349e9d32c2c821768ef8ccca2c3cd6288572a4859cc639a098b0665bec63ae331fa112429a4f46516611ae38cc7e2416c6deb0fd8cc2d8d0011bb1986b6825b596320b3f1228ade239633eee1069762c663c2e162f04178343c2e6e1fff061785d5c1b5209170b6787b3c125eac69056c85b643db20ca50612824942e4a09cf0f17a2625ddc289190697859941b4a1fa50f02b4464450d8919f770834bc3f66dab0e88cc245c2eae082f20a0858bc2d9e09cf4f0c824bd1d119e1986e7bbb84145e0d2f060285814125ecc690b6c87b64194a0c2504928333c119e174f0fa7b0584155a1f2d51a087f3d9bd29be9560c8359c74960a9b04fa820343ca20951427882a8d4fd1ac198efaa906414760a9b05e3b906500320a9cf20cc79441539a4198400bc0643ca217910fc882944f8561f81052485f1c19823b7af80cc200500329521048882c443f02) (ReplayFast.packedGroup 1 0x243c166e0acf458c878b41a1e09170b9b820bc139e162f0f1787ffc185e1ecf0f0b85b3d7632b599046ab2c643f5a0a6d0f7b828bd9b32))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 1 ||| pos 8 ||| pos 20 ||| neg 32 ||| neg 39 ||| pos 45 ||| neg 49 ||| neg 55 ||| neg 56 ||| neg 77 ||| pos 84 ||| neg 96 ||| pos 103 ||| pos 110 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 1 ||| pos 8 ||| pos 20 ||| neg 32 ||| neg 39 ||| pos 45 ||| neg 49 ||| neg 55 ||| neg 56 ||| neg 77 ||| pos 84 ||| neg 96 ||| pos 103 ||| pos 110) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed33Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 1 ||| pos 8 ||| pos 20 ||| neg 32 ||| neg 39 ||| pos 45 ||| neg 49 ||| neg 55 ||| neg 56 ||| neg 77 ||| pos 84 ||| neg 96 ||| pos 103 ||| pos 110)) (b1 : f 1 = true) (b8 : f 8 = false) (b20 : f 20 = false) (b32 : f 32 = true) (b39 : f 39 = true) (b45 : f 45 = false) (b49 : f 49 = true) (b55 : f 55 = true) (b56 : f 56 = true) (b77 : f 77 = true) (b84 : f 84 = false) (b96 : f 96 = true) (b103 : f 103 = false) (b110 : f 110 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [3, 16, 40, 65, 79, 90, 99, 111, 113, 155, 168, 193, 206, 220] := by
    by_contra hno
    have : (neg 1 ||| pos 8 ||| pos 20 ||| neg 32 ||| neg 39 ||| pos 45 ||| neg 49 ||| neg 55 ||| neg 56 ||| neg 77 ||| pos 84 ||| neg 96 ||| pos 103 ||| pos 110).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 3 : Nat) ||| 2 ^ 16 ||| 2 ^ 40 ||| 2 ^ 65 ||| 2 ^ 79 ||| 2 ^ 90 ||| 2 ^ 99 ||| 2 ^ 111 ||| 2 ^ 113 ||| 2 ^ 155 ||| 2 ^ 168 ||| 2 ^ 193 ||| 2 ^ 206 ||| 2 ^ 220).testBit k = false
      have h3 : (2 ^ 3 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h16 : (2 ^ 16 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h40 : (2 ^ 40 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h79 : (2 ^ 79 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h90 : (2 ^ 90 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h99 : (2 ^ 99 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h111 : (2 ^ 111 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h155 : (2 ^ 155 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h168 : (2 ^ 168 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h206 : (2 ^ 206 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h220 : (2 ^ 220 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h3, h16, h40, h65, h79, h90, h99, h111, h113, h155, h168, h193, h206, h220]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 3/2=1 by decide, show 3%2=1 by decide] at ek; simp [b1] at ek
  · rw [show 16/2=8 by decide, show 16%2=0 by decide] at ek; simp [b8] at ek
  · rw [show 40/2=20 by decide, show 40%2=0 by decide] at ek; simp [b20] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 99/2=49 by decide, show 99%2=1 by decide] at ek; simp [b49] at ek
  · rw [show 111/2=55 by decide, show 111%2=1 by decide] at ek; simp [b55] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 155/2=77 by decide, show 155%2=1 by decide] at ek; simp [b77] at ek
  · rw [show 168/2=84 by decide, show 168%2=0 by decide] at ek; simp [b84] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 206/2=103 by decide, show 206%2=0 by decide] at ek; simp [b103] at ek
  · rw [show 220/2=110 by decide, show 220%2=0 by decide] at ek; simp [b110] at ek

end Packed33Bank.L1Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed33Bank.L1Proof : Packed33Bank.R3.H2 := by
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
  have b1 : CertH5.Sinz.extAssign p w 1 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (1 : Nat) = CertH5.slot 0 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (0, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 0 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b8 : CertH5.Sinz.extAssign p w 8 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (7, true, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b20 : CertH5.Sinz.extAssign p w 20 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (20 : Nat) = CertH5.slot 19 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (19, true, false) (by decide)).mp ⟨i, (coord (q i) 19 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b39 : CertH5.Sinz.extAssign p w 39 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b45 : CertH5.Sinz.extAssign p w 45 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (45 : Nat) = CertH5.slot 44 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (44, true, false) (by decide)).mp ⟨i, (coord (q i) 44 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b49 : CertH5.Sinz.extAssign p w 49 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (49 : Nat) = CertH5.slot 48 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (48, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 48 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b55 : CertH5.Sinz.extAssign p w 55 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (55 : Nat) = CertH5.slot 54 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (54, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 54 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b77 : CertH5.Sinz.extAssign p w 77 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (77 : Nat) = CertH5.slot 12 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (12, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 12 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b84 : CertH5.Sinz.extAssign p w 84 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (19, false, false) (by decide)).mp ⟨i, (coord (q i) 19 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (38, false, false) (by decide)).mp ⟨i, (coord (q i) 38 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b110 : CertH5.Sinz.extAssign p w 110 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (110 : Nat) = CertH5.slot 45 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (45, false, false) (by decide)).mp ⟨i, (coord (q i) 45 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact Packed33Bank.L1Data.block (CertH5.Sinz.extAssign p w) result b1 b8 b20 b32 b39 b45 b49 b55 b56 b77 b84 b96 b103 b110


namespace Packed33Bank.L2Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed33Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x3fe).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x0

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 2 code 0 1 == pos 1 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 1) := by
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
private theorem block (f : Nat → Bool) (h : Valid f (pos 1)) (b1 : f 1 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [2] := by
    by_contra hno
    have : (pos 1).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change (2 ^ 2).testBit k = false
      exact Nat.testBit_two_pow_of_ne (by omega)
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl
  · rw [show 2/2=1 by decide, show 2%2=0 by decide] at ek; simp [b1] at ek

end Packed33Bank.L2Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed33Bank.L2Proof : Packed33Bank.R2.H2 := by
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
  have b1 : CertH5.Sinz.extAssign p w 1 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (1 : Nat) = CertH5.slot 0 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (0, true, false) (by decide)).mp ⟨i, (coord (q i) 0 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  exact Packed33Bank.L2Data.block (CertH5.Sinz.extAssign p w) result b1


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
private theorem check : Replay.Compact.run s0 2 code 0 1 == pos 77 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 77) := by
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
private theorem block (f : Nat → Bool) (h : Valid f (pos 77)) (b77 : f 77 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [154] := by
    by_contra hno
    have : (pos 77).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change (2 ^ 154).testBit k = false
      exact Nat.testBit_two_pow_of_ne (by omega)
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl
  · rw [show 154/2=77 by decide, show 154%2=0 by decide] at ek; simp [b77] at ek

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
  have b77 : CertH5.Sinz.extAssign p w 77 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (77 : Nat) = CertH5.slot 12 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (12, false, false) (by decide)).mp ⟨i, (coord (q i) 12 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact Packed33Bank.L3Data.block (CertH5.Sinz.extAssign p w) result b77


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
  have b49 : CertH5.Sinz.extAssign p w 49 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (49 : Nat) = CertH5.slot 48 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (48, true, false) (by decide)).mp ⟨i, (coord (q i) 48 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  exact Packed33Bank.L4Data.block (CertH5.Sinz.extAssign p w) result b49


theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 :=
  (Packed33Bank.R0.main (Packed33Bank.R1.main (Packed33Bank.R2.main (Packed33Bank.R3.main Packed33Bank.L0Proof Packed33Bank.L1Proof) Packed33Bank.L2Proof) Packed33Bank.L3Proof) Packed33Bank.L4Proof)
