import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
  (∀ z ∈ ([(55,true,true),(11,true,true),(59,true,true),(11,false,false),(25,false,false),(21,true,false),(31,false,true),(44,true,false),(41,true,true),(19,false,true),(38,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
  (∀ z ∈ ([(55,true,false),(11,true,true),(59,true,true),(11,false,false),(25,false,false),(21,true,false),(31,false,true),(44,true,false),(41,true,true),(19,false,true),(38,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  (∀ z ∈ ([(31,true,true),(55,true,true),(11,true,true),(59,true,true),(11,false,false),(25,false,false),(21,true,false),(31,false,true),(44,true,false),(41,true,true),(19,false,true),(38,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
  (∀ z ∈ ([(31,true,false),(55,true,true),(11,true,true),(59,true,true),(11,false,false),(25,false,false),(21,true,false),(31,false,true),(44,true,false),(41,true,true),(19,false,true),(38,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
  (∀ z ∈ ([(15,true,true),(31,true,true),(55,true,true),(11,true,true),(59,true,true),(11,false,false),(25,false,false),(21,true,false),(31,false,true),(44,true,false),(41,true,true),(19,false,true),(38,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
  (∀ z ∈ ([(15,true,false),(31,true,true),(55,true,true),(11,true,true),(59,true,true),(11,false,false),(25,false,false),(21,true,false),(31,false,true),(44,true,false),(41,true,true),(19,false,true),(38,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → Packed33Bank.R1.H1 := by
  intro A B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
  by_cases en : ∃ i, q i = (fun h : Fin 6 => (15 : Nat).testBit h.val) ∧ (s i == s 0) = true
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
  (∀ z ∈ ([(7,true,true),(15,true,false),(31,true,true),(55,true,true),(11,true,true),(59,true,true),(11,false,false),(25,false,false),(21,true,false),(31,false,true),(44,true,false),(41,true,true),(19,false,true),(38,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
  (∀ z ∈ ([(7,true,false),(15,true,false),(31,true,true),(55,true,true),(11,true,true),(59,true,true),(11,false,false),(25,false,false),(21,true,false),(31,false,true),(44,true,false),(41,true,true),(19,false,true),(38,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → Packed33Bank.R2.H2 := by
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 1275109379)))) (.fork (.fork (leaf 4496334851) (leaf 738254851)) (.fork (leaf 1275125763) (.fork (leaf 2348867587) (leaf 4496351235))))) (.fork (.fork (.fork (leaf 1275158531) (leaf 2348900355)) (.fork (leaf 4496384003) (.fork (leaf 4496449539) (leaf 4496580611)))) (.fork (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9060786307) (leaf 13087334531))) (.fork (leaf 10939883651) (.fork (leaf 13087367299) (leaf 10939949187)))))) (.fork (.fork (.fork (.fork (leaf 13087432835) (leaf 955748349207967563039883952259)) (.fork (leaf 7147429601283) (.fork (leaf 11545476112387) (leaf 20341569134595)))) (.fork (.fork (leaf 37933755179011) (.fork (leaf 20342374440963) (leaf 77524764762243))) (.fork (leaf 81922811273347) (.fork (leaf 81923079708803) (leaf 108311358775427))))) (.fork (.fork (.fork (leaf 108311895646339) (leaf 108312969388163)) (.fork (leaf 117273036364967636236304517) (.fork (leaf 8246941245443) (leaf 12644987756547)))) (.fork (.fork (leaf 21441080778755) (.fork (leaf 39033266823171) (leaf 12645390409731))) (.fork (leaf 21441483431939) (.fork (leaf 39033669476355) (leaf 21442020302851))))))) (.fork (.fork (.fork (.fork (.fork (leaf 39034206347267) (leaf 39035280089091)) (.fork (leaf 78624276406403) (.fork (leaf 83022322917507) (leaf 91818415939715)))) (.fork (.fork (leaf 109410601984131) (.fork (leaf 83022725570691) (leaf 109411004637315))) (.fork (leaf 91819355463811) (.fork (leaf 109411541508227) (leaf 109412615250051))))) (.fork (.fork (.fork (leaf 117877573070759544562450567) (leaf 1122313)) (.fork (leaf 40133315338247) (.fork (leaf 40133852209159) (leaf 40134925950983)))) (.fork (.fork (leaf 40133315338245) (.fork (leaf 40133852209157) (leaf 40134925950981))) (.fork (leaf 40133852274697) (.fork (leaf 40134926082057) (leaf 79791760605864921497911300)))))) (.fork (.fork (.fork (.fork (leaf 92918464454791) (leaf 110510650499207)) (.fork (leaf 110512261111943) (.fork (leaf 92918464454789) (leaf 110510650499205)))) (.fork (.fork (leaf 110512261111941) (.fork (leaf 110512261177481) (leaf 1138699))) (.fork (leaf 14844279480323) (.fork (leaf 14844413698051) (leaf 23641312026627))))) (.fork (.fork (.fork (leaf 41233498071043) (leaf 85221614641283)) (.fork (leaf 85221748859011) (.fork (leaf 94018647187587) (leaf 111610833232003)))) (.fork (.fork (leaf 80999653353768227677749252) (.fork (leaf 86321394720901) (leaf 95117487743109))) (.fork (leaf 112709673787525) (.fork (leaf 95118293082253) (leaf 112710479126669)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 112711552868493) (leaf 119691183188135269071143044)) (.fork (leaf 1171471) (.fork (leaf 81605370651179753903570950) (leaf 87420906365063)))) (.fork (.fork (leaf 96216999387271) (leaf 113809185431687)) (.fork (leaf 96217938927759) (.fork (leaf 113810124972175) (leaf 113811198713999))))) (.fork (.fork (.fork (leaf 1187857) (leaf 82209907429028706310520840)) (.fork (leaf 114908697059469) (.fork (leaf 120899075936032527735685256) (leaf 120900256527653245146988680)))) (.fork (.fork (leaf 120900256599719085723467916) (.fork (leaf 120900256599719085723467912) (leaf 120900256599719085723451528))) (.fork (leaf 1204243) (.fork (leaf 14844816416771) (leaf 14844950634499)))))) (.fork (.fork (.fork (.fork (leaf 28039358603267) (leaf 45631544647683)) (.fork (leaf 29139004497941) (.fork (leaf 46730922074117) (leaf 46732801155093)))) (.fork (.fork (leaf 46732801187861) (.fork (leaf 117108525670533) (leaf 122109330011298504530632850))) (.fork (leaf 30238650343447) (.fork (leaf 47832447000599) (leaf 84023517546408279781031942))))) (.fork (.fork (.fork (leaf 100615985488007) (leaf 118208171532423)) (.fork (leaf 118209782210711) (.fork (leaf 122713866609000723063652486) (leaf 122713866717090412722577554)))) (.fork (.fork (leaf 122713866717087114120544390) (.fork (leaf 18143619768341) (leaf 18143619768329))) (.fork (leaf 18143619751945) (.fork (leaf 84628054252196339615170568) (leaf 26))))))) (.fork (.fork (.fork (.fork (.fork (leaf 154) (leaf 2080612379)) (.fork (leaf 2080595987) (.fork (leaf 2080595979) (leaf 3959676955)))) (.fork (.fork (leaf 3959644179) (.fork (leaf 3959644171) (leaf 698225385127853240133640929290))) (.fork (leaf 10671595675) (.fork (leaf 12550627475) (leaf 14698111123))))) (.fork (.fork (.fork (leaf 12550627467) (leaf 14698111115)) (.fork (leaf 14698373275) (.fork (leaf 1015176725534081272640691126410) (leaf 1286173)))) (.fork (.fork (leaf 51129237069837) (.fork (leaf 86322065875085) (leaf 103914386186389))) (.fork (leaf 121506572230805) (.fork (leaf 121506572230797) (leaf 121508719730843)))))) (.fork (.fork (.fork (.fork (leaf 124527476834463938610626700) (leaf 18144022454287)) (.fork (leaf 34636696870927) (.fork (leaf 52228882915343) (leaf 87421577519247)))) (.fork (.fork (leaf 122606218076311) (.fork (leaf 122606218076303) (leaf 122608365592731))) (.fork (leaf 125132013540254747425161358) (.fork (leaf 1318945) (leaf 35736342749209))))) (.fork (.fork (.fork (leaf 35736342749201) (leaf 35736342732825)) (.fork (leaf 35736342732817) (.fork (leaf 35736342700049) (leaf 123708011454623)))) (.fork (.fork (leaf 123708011454621) (.fork (leaf 123708011454609) (leaf 1335331))) (.fork (leaf 54428308889603) (.fork (leaf 54428443107331) (leaf 54428711542787))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 54429248413699) (leaf 124805644050563)) (.fork (leaf 124805778268291) (.fork (leaf 124806046703747) (leaf 1351717)))) (.fork (.fork (leaf 55528894308389) (leaf 55528088969221)) (.fork (leaf 88253503491431971867082756) (.fork (leaf 88255274378863047984037892) (leaf 95119098552453))))) (.fork (.fork (.fork (leaf 125905692598437) (leaf 125905424130181)) (.fork (leaf 125905692565637) (.fork (leaf 126945623585576176900653188) (leaf 1368103)))) (.fork (.fork (leaf 25841275035655) (.fork (leaf 56628003282983) (leaf 56628003266567))) (.fork (leaf 88859811084653856798556166) (.fork (leaf 88859811120682653817520134) (leaf 88859811120685952352403462)))))) (.fork (.fork (.fork (.fork (leaf 100617059377319) (leaf 96218610196615)) (.fork (leaf 127005338443943) (.fork (leaf 100616656707719) (leaf 127005875314855)))) (.fork (.fork (leaf 127004935774343) (.fork (leaf 127005338427527) (leaf 1384489))) (.fork (leaf 89464347826477860678582280) (.fork (leaf 89464347826477860678565896) (leaf 128104447402149))))) (.fork (.fork (.fork (leaf 128152926073696271925018760) (leaf 128154696961127348041973896)) (.fork (leaf 128154696997156145060937864) (.fork (leaf 128154696997159993552978056) (leaf 128154696997159993552961672)))) (.fork (.fork (leaf 90068884532266470469812234) (.fork (leaf 128759233702948603344208010) (leaf 128759233702949702855835786))) (.fork (leaf 103915460059301) (.fork (leaf 103915460010125) (leaf 129361999467265690067828876))))))) (.fork (.fork (.fork (.fork (.fork (leaf 129363770408741611182047396) (leaf 129363770354696766184784012)) (.fork (leaf 129363770408741611182047372) (.fork (leaf 129363770408741611181998220) (leaf 1433647)))) (.fork (.fork (leaf 91276186993368266130636814) (.fork (leaf 91277957943850287122169894) (leaf 91277957880799342247591950))) (.fork (leaf 91277957943850287122169870) (.fork (leaf 91277957943850287122137102) (leaf 131403384971431))))) (.fork (.fork (.fork (leaf 105015105904783) (leaf 105015105872015)) (.fork (leaf 129966536164050399005032590) (.fork (leaf 129968307114532419996565670) (leaf 129968307051481475121987726)))) (.fork (.fork (leaf 129968307114532419996565646) (.fork (leaf 129968307114532419996532878) (leaf 1450033))) (.fork (leaf 62126769446959) (.fork (leaf 62126769446953) (leaf 62126769446929)))))) (.fork (.fork (.fork (.fork (leaf 106114751783081) (leaf 106114751783057)) (.fork (leaf 106114751766697) (.fork (leaf 106114751766673) (leaf 106114751733905)))) (.fork (.fork (leaf 92487031319405306755432466) (.fork (leaf 92487031319406406267060242) (leaf 131177380490087439629828242))) (.fork (leaf 64324987297813) (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380))))) (.fork (.fork (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436)) (.fork (leaf 93091568025198314593222676) (.fork (leaf 65424633258023) (leaf 93694038668630720082395158)))) (.fork (.fork (leaf 93696104730989123407855654) (.fork (leaf 93696104730989123407855638) (leaf 93696104730989123407757334))) (.fork (leaf 135801968320663) (.fork (leaf 132386453901671256282251430) (leaf 132386453901671256282251414)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 132386453874649108426571926) (leaf 1515577)) (.fork (leaf 66524816023607) (.fork (leaf 35737953542169) (leaf 66524816023605)))) (.fork (.fork (leaf 66524816023577) (leaf 106115288719529)) (.fork (leaf 136902151184553) (.fork (leaf 1531963) (leaf 67624059232283))))) (.fork (.fork (.fork (leaf 67624193450011) (leaf 67623924949019)) (.fork (leaf 67623924883483) (.fork (leaf 138001394393243) (leaf 138001528610971)))) (.fork (.fork (leaf 138001260044443) (.fork (leaf 35738221977629) (leaf 68723839311925))) (.fork (leaf 106115557073053) (.fork (leaf 139101174472877) (leaf 139101174472861)))))) (.fork (.fork (.fork (.fork (leaf 134200063987519584241811612) (leaf 1564735)) (.fork (leaf 35738356211759) (.fork (leaf 35738356211743) (leaf 69823350956087)))) (.fork (.fork (leaf 69823350956079) (.fork (leaf 69823350956063) (leaf 106115691372719))) (.fork (leaf 106115691372703) (.fork (leaf 140200686117047) (leaf 106115691307167))))) (.fork (.fork (.fork (leaf 140200686117039) (leaf 140200686117023)) (.fork (leaf 134804600693310393056346270) (.fork (leaf 4362592317) (leaf 4362592313)))) (.fork (.fork (leaf 4362592289) (.fork (leaf 4362575921) (leaf 4362575905))) (.fork (leaf 4362543153) (.fork (leaf 4362543137) (leaf 8657575993))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4362477601) (leaf 8657575985)) (.fork (leaf 8657575969) (.fork (leaf 12953575613) (leaf 12953575609)))) (.fork (.fork (leaf 17248559295) (.fork (leaf 12953559225) (leaf 17248559293))) (.fork (leaf 12953526449) (.fork (leaf 12953526433) (leaf 17248559289))))) (.fork (.fork (.fork (leaf 12953460897) (leaf 17248559281)) (.fork (leaf 17248559265) (.fork (leaf 1109271653573455062324326301856) (leaf 1597507)))) (.fork (.fork (leaf 54430456635395) (.fork (leaf 54430590853123) (leaf 54431396159491))) (.fork (leaf 124807791796355) (.fork (leaf 124807926014083) (leaf 124808194449539)))))) (.fork (.fork (.fork (.fork (leaf 1613893) (leaf 46734412161093)) (.fork (leaf 55530505183301) (.fork (leaf 42336097181701) (leaf 55531042054213)))) (.fork (.fork (leaf 46734143692805) (.fork (leaf 55530236715013) (leaf 55531042086981))) (.fork (leaf 117111747322053) (.fork (leaf 125907840344261) (leaf 112713432342661))))) (.fork (.fork (.fork (leaf 117111478853765) (leaf 125907571875973)) (.fork (leaf 125908377247941) (.fork (leaf 125907840311429) (leaf 136617030286623793684693124)))) (.fork (.fork (leaf 136617030286625992707948676) (.fork (leaf 1630279) (leaf 56630151028807))) (.fork (leaf 43435608825863) (.fork (leaf 56630687899719) (leaf 47833655336967)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56629748359175) (leaf 98531217785703672605851654)) (.fork (leaf 98531217821735768159698950) (.fork (leaf 118211393167559) (leaf 127007486189767)))) (.fork (.fork (leaf 113812943986823) (leaf 127008023060679)) (.fork (leaf 118210990497927) (.fork (leaf 127007083520135) (leaf 118211393151111))))) (.fork (.fork (.fork (leaf 127007486173319) (leaf 137221566992414602499211398)) (.fork (leaf 1646665) (.fork (leaf 40136939708425) (leaf 44535120453641)))) (.fork (.fork (leaf 44535120437257) (.fork (leaf 99135754527527676485877828) (leaf 99135754527523827993837576))) (.fork (leaf 99135754527527676485877768) (.fork (leaf 99135754527527676485861384) (leaf 137825513366366805143617672)))))) (.fork (.fork (.fork (.fork (leaf 137826103662177163849269384) (leaf 137826103698209809360273544)) (.fork (leaf 137826103698209809360257160) (.fork (leaf 99740291233316286277107722) (leaf 99740291233317385788735498)))) (.fork (.fork (leaf 138430640403998419151503498) (.fork (leaf 1679437) (leaf 51132727140421))) (.fork (leaf 59928820162629) (.fork (leaf 100344827939109294114947140) (leaf 100344827885064449117683724))))) (.fork (.fork (.fork (leaf 121509793849485) (leaf 121509793800333)) (.fork (leaf 130306960629901) (.fork (leaf 139035177109791426989342916) (leaf 139034586759936223286427788)))) (.fork (.fork (leaf 139035177109791426989342860) (.fork (leaf 139035177109791426989293708) (leaf 1695823))) (.fork (leaf 52232238784583) (.fork (leaf 100949364644900102929465414) (leaf 100949364644900102929465358))))))) (.fork (.fork (.fork (.fork (.fork (leaf 131406606491851) (leaf 122609439694991)) (.fork (leaf 122609439662223) (.fork (leaf 139639713815582235803861190) (leaf 139639123456720932223631502)))) (.fork (.fork (leaf 139639713752531290929283214) (.fork (leaf 139639713815582235803861134) (leaf 139639713815582235803828366))) (.fork (leaf 1712209) (.fork (leaf 62127843434573) (leaf 62127843434569))))) (.fork (.fork (.fork (leaf 62127843418185) (leaf 62127843418129)) (.fork (leaf 62127843385361) (.fork (leaf 101553310987325458780586000) (leaf 123709085573321)))) (.fork (.fork (leaf 114912858284177) (.fork (leaf 123709085573265) (leaf 123709085556937))) (.fork (leaf 114912724066449) (.fork (leaf 123709085556881) (leaf 123709085524113)))))) (.fork (.fork (.fork (.fork (leaf 102158438020456222074355730) (leaf 140848787191137255437123730)) (.fork (leaf 140848787191138354948751506) (.fork (leaf 1744981) (leaf 51132995510293)))) (.fork (.fork (leaf 64327135043605) (.fork (leaf 102762974726248130400632900) (leaf 102762089264516544363790356))) (.fork (leaf 102762974726248130400632852) (.fork (leaf 102762974708232082422267924) (leaf 102762974726248130400518164))))) (.fork (.fork (.fork (leaf 119311307415701) (leaf 134704738771093)) (.fork (leaf 141453323896930263275028676) (.fork (leaf 141453323896930263275028628) (leaf 141453323878914215296663700)))) (.fork (.fork (leaf 1761367) (.fork (leaf 65426781003847) (leaf 47834326425623))) (.fork (leaf 65426780905495) (.fork (leaf 103366625961301253300994070) (leaf 103367511405016791359471638)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 103367511432038939215052822) (leaf 135804250415303)) (.fork (leaf 119311441649815) (.fork (leaf 122609976533143) (leaf 135804116066455)))) (.fork (.fork (leaf 142057860602721072089546950) (leaf 142057860575698924233867414)) (.fork (leaf 1777753) (.fork (leaf 66526426882133) (leaf 66526426882121))))) (.fork (.fork (.fork (leaf 48934106505241) (leaf 66526426882073)) (.fork (leaf 66526426865737) (.fork (leaf 48933972287513) (leaf 66526426865689)))) (.fork (.fork (leaf 66526426767385) (.fork (leaf 123709622509781) (leaf 123709622509769))) (.fork (leaf 136904298930391) (.fork (leaf 123709622493385) (leaf 136904298930389)))))) (.fork (.fork (.fork (.fork (leaf 136904298930377) (leaf 142662397276985583665217688)) (.fork (leaf 138003542139035) (.fork (leaf 138003676356763) (leaf 138003407790235)))) (.fork (.fork (leaf 1810525) (.fork (leaf 68725718556749) (leaf 68725718491165))) (.fork (leaf 105181121531399715726917660) (.fork (leaf 123709890928845) (leaf 139103322218709))))) (.fork (.fork (.fork (leaf 123709890928797) (leaf 139103322218701)) (.fork (leaf 123709890863261) (.fork (leaf 139103322218653) (leaf 143871470688569400049107100)))) (.fork (.fork (leaf 1826911) (.fork (leaf 69825364418639) (leaf 105784551419033653416149022))) (.fork (leaf 105785658228184424664186910) (.fork (leaf 105785658228184424664121374) (leaf 123710025162959))))))) (.fork (.fork (.fork (.fork (.fork (leaf 140202833862871) (leaf 123710025162911)) (.fork (leaf 140202833862863) (.fork (leaf 123710025097375) (leaf 140202833862815)))) (.fork (.fork (leaf 123710025212121) (.fork (leaf 145080544100153216969933008) (leaf 145079400388508748315492512))) (.fork (leaf 145080544100153216969932960) (.fork (leaf 145080544100153216969867424) (leaf 145080544100153216701431968))))) (.fork (.fork (.fork (leaf 145080544100152117189804192) (leaf 98)) (.fork (leaf 226) (.fork (leaf 6913040483) (leaf 7181475939)))) (.fork (.fork (leaf 7718346851) (.fork (leaf 6778806339) (leaf 6778806307))) (.fork (leaf 7718363235) (.fork (leaf 6913024067) (leaf 7181459523)))))) (.fork (.fork (.fork (.fork (leaf 7181459491) (leaf 7718330435)) (.fork (leaf 6644326435) (.fork (leaf 876496006111077417330701516834) (leaf 15772459235)))) (.fork (.fork (leaf 16309330147) (.fork (leaf 15369789603) (leaf 15772475619))) (.fork (leaf 15504007331) (.fork (leaf 15772442819) (leaf 15772442787))))) (.fork (.fork (.fork (leaf 1193447346517305449837751713954) (leaf 1876069)) (.fork (leaf 64328745918563) (.fork (leaf 59930162520133) (leaf 59930162520101)))) (.fork (.fork (leaf 64328209031237) (.fork (leaf 55531981545509) (leaf 107598678076773038304034852))) (.fork (leaf 134705812644067) (.fork (leaf 128108474425541) (leaf 128108474425509))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130307497681093) (leaf 130307497681061)) (.fork (leaf 134705544192197) (.fork (leaf 134705544192165) (leaf 125909316706469)))) (.fork (.fork (leaf 65428391780451) (leaf 61029808365639)) (.fork (leaf 61029808365607) (.fork (leaf 65427854876743) (leaf 65427854876711))))) (.fork (.fork (.fork (leaf 56631493189671) (leaf 108203214782563847118569510)) (.fork (leaf 131407277777123) (.fork (leaf 135805324288227) (leaf 128108608643271)))) (.fork (.fork (leaf 128108608643239) (.fork (leaf 135805726941411) (leaf 131407143526599))) (.fork (leaf 135805190037703) (.fork (leaf 135805190037671) (leaf 127008828350631)))))) (.fork (.fork (.fork (.fork (leaf 1908841) (leaf 66528037642343)) (.fork (leaf 62129454243913) (.fork (leaf 66528037642341) (leaf 62129454227529)))) (.fork (.fork (leaf 66528037642313) (.fork (leaf 66528037642281) (leaf 136904835915977))) (.fork (leaf 136904835915945) (.fork (leaf 128108608430249) (leaf 136904835899593))))) (.fork (.fork (.fork (leaf 136904835899561) (leaf 128108474212521)) (.fork (leaf 147498100659037338362216648) (.fork (leaf 1925227) (leaf 67627280851043)))) (.fork (.fork (leaf 67627415068771) (.fork (leaf 138004616012003) (leaf 138004750229731))) (.fork (leaf 138004481728683) (.fork (leaf 1941613) (leaf 68727060930661))))))) (.fork (.fork (.fork (.fork (.fork (leaf 62129722662989) (leaf 68727060930637)) (.fork (leaf 110016824868412175078228012) (.fork (leaf 139104127590605) (leaf 139104127590573)))) (.fork (.fork (leaf 130307497500845) (.fork (leaf 139104127393965) (leaf 1957999))) (.fork (leaf 69826572574823) (.fork (leaf 62129856897103) (leaf 62129856897071))))) (.fork (.fork (.fork (leaf 69826572574799) (leaf 69826572574767)) (.fork (leaf 62129856700463) (.fork (leaf 110621361574202983892762670) (leaf 140203773452495)))) (.fork (.fork (leaf 140203773452463) (.fork (leaf 131407143362735) (leaf 140203773255855))) (.fork (leaf 149311710749391465442230446) (.fork (leaf 1974385) (leaf 62129856946257)))))) (.fork (.fork (.fork (.fork (leaf 111225898279995991999184976) (leaf 111225898279995991999184944)) (.fork (leaf 111225344864161882050265136) (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104)))) (.fork (.fork (leaf 1990771) (.fork (leaf 67627817787491) (leaf 67627952005219))) (.fork (leaf 67627683438643) (.fork (leaf 138005152948451) (leaf 138005287166179))))) (.fork (.fork (.fork (leaf 138005018599635) (leaf 138005018599603)) (.fork (leaf 2007157) (.fork (leaf 68727597867109) (leaf 68727597867093)))) (.fork (.fork (leaf 68727597867061) (.fork (leaf 66528306045013) (leaf 66528306044981))) (.fork (leaf 66528305913909) (.fork (leaf 69827109511271) (leaf 69827109511255)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 69827109511223) (leaf 66528440279127)) (.fork (leaf 66528440279095) (.fork (leaf 66528440148023) (leaf 113039213249465437307715638)))) (.fork (.fork (leaf 136905775440055) (leaf 140204310323383)) (.fork (leaf 151729341059218685667492022) (.fork (leaf 151729562420147570182111414) (leaf 2039929))))) (.fork (.fork (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288)) (.fork (leaf 113643749955258445950812216) (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072)))) (.fork (.fork (leaf 152334099125940578825339064) (.fork (leaf 152334099125940578825207992) (leaf 152334099125940578019901624))) (.fork (leaf 152334099125939478508273848) (.fork (leaf 122) (leaf 250)))))) (.fork (.fork (.fork (.fork (leaf 8523849851) (leaf 8389615675)) (.fork (leaf 8523833403) (.fork (leaf 8255332411) (leaf 8255266875)))) (.fork (.fork (leaf 935920755438411884356153589818) (.fork (leaf 17114833147) (leaf 16980599027))) (.fork (leaf 16846315707) (.fork (leaf 16846250203) (leaf 16846250171))))) (.fork (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 2072701)) (.fork (leaf 68727732084845) (.fork (leaf 68727732084797) (leaf 68727732019293)))) (.fork (.fork (leaf 68727732019261) (.fork (leaf 114852675792886373586534460) (leaf 139105067245805))) (.fork (leaf 139105067245789) (.fork (leaf 139105067049149) (leaf 153543024963568506460930236))))))) (.fork (.fork (.fork (.fork (.fork (leaf 2089087) (leaf 69827243729007)) (.fork (leaf 69827243728991) (.fork (leaf 115457138711701987074490430) (leaf 140204578889951)))) (.fork (.fork (leaf 140204578824383) (.fork (leaf 140204578693311) (leaf 154147487882384119948886206))) (.fork (leaf 2105473) (.fork (leaf 70927023743041) (leaf 70926889525313))))) (.fork (.fork (.fork (leaf 70926621089857) (leaf 141304358772929)) (.fork (leaf 141304224555201) (.fork (leaf 141303956119745) (leaf 4210947)))) (.fork (.fork (leaf 4235779) (.fork (leaf 4243715) (leaf 4268551))) (.fork (leaf 4276483) (.fork (leaf 4301323) (leaf 4334095)))))) (.fork (.fork (.fork (.fork (leaf 4342019) (leaf 4366867)) (.fork (leaf 4227337) (.fork (leaf 4309257) (leaf 4227341)))) (.fork (.fork (leaf 4210959) (.fork (leaf 4260111) (leaf 4227345))) (.fork (leaf 4292881) (.fork (leaf 4342033) (leaf 4260119))))) (.fork (.fork (.fork (leaf 4227353) (leaf 4276505)) (.fork (leaf 4342041) (.fork (leaf 4210971) (leaf 4243739)))) (.fork (.fork (leaf 4292891) (.fork (leaf 4325659) (leaf 4342043))) (.fork (leaf 4227365) (.fork (leaf 4243749) (leaf 4309285))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4210983) (leaf 4260135)) (.fork (leaf 4227369) (.fork (leaf 4309289) (leaf 4210987)))) (.fork (.fork (leaf 4309291) (leaf 4210991)) (.fork (leaf 4260143) (.fork (leaf 4292911) (leaf 4210995))))) (.fork (.fork (.fork (leaf 4276531) (leaf 4325683)) (.fork (leaf 4227381) (.fork (leaf 4243765) (leaf 4358453)))) (.fork (.fork (leaf 4210999) (.fork (leaf 4276535) (leaf 4211015))) (.fork (leaf 4260167) (.fork (leaf 4227401) (leaf 4260169)))))) (.fork (.fork (.fork (.fork (leaf 4276553) (leaf 4309321)) (.fork (leaf 4211019) (.fork (leaf 4292939) (leaf 4227405)))) (.fork (.fork (leaf 4243789) (.fork (leaf 4211023) (leaf 4227409))) (.fork (leaf 4292945) (.fork (leaf 4211027) (leaf 4276563))))) (.fork (.fork (.fork (leaf 4325715) (leaf 4227413)) (.fork (leaf 4243797) (.fork (leaf 4325717) (leaf 4342101)))) (.fork (.fork (leaf 4211031) (.fork (leaf 4260183) (leaf 4243805))) (.fork (leaf 4211039) (.fork (leaf 4260191) (leaf 4211043))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4243811) (leaf 4276579)) (.fork (leaf 4309347) (.fork (leaf 4358499) (leaf 4243813)))) (.fork (.fork (leaf 4211047) (.fork (leaf 4227437) (leaf 4243821))) (.fork (leaf 4211055) (.fork (leaf 4227441) (leaf 4260209))))) (.fork (.fork (.fork (leaf 4292977) (leaf 4358513)) (.fork (leaf 4260215) (.fork (leaf 4276599) (leaf 4227449)))) (.fork (.fork (leaf 4260217) (.fork (leaf 4276601) (leaf 4325753))) (.fork (leaf 4358521) (.fork (leaf 4211067) (leaf 4243835)))))) (.fork (.fork (.fork (.fork (leaf 4292987) (leaf 4358523)) (.fork (leaf 4243837) (.fork (leaf 4211071) (leaf 4407683)))) (.fork (.fork (leaf 4432411) (.fork (leaf 4440451) (leaf 4465183))) (.fork (leaf 4473219) (.fork (leaf 4497955) (leaf 4530727))))) (.fork (.fork (.fork (leaf 4538755) (leaf 4563499)) (.fork (leaf 4440453) (.fork (leaf 4407687) (leaf 4424077)))) (.fork (.fork (leaf 4424081) (.fork (leaf 4456849) (leaf 4489617))) (.fork (leaf 4506001) (.fork (leaf 4440469) (leaf 4407703)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4456855) (leaf 4473239)) (.fork (leaf 4407707) (.fork (leaf 4440475) (leaf 4489627)))) (.fork (.fork (leaf 4522395) (leaf 4538779)) (.fork (leaf 4424093) (.fork (leaf 4440477) (leaf 4407711))))) (.fork (.fork (.fork (leaf 4456863) (leaf 4489631)) (.fork (leaf 4424101) (.fork (leaf 4440485) (leaf 4424105)))) (.fork (.fork (leaf 4473257) (.fork (leaf 4407723) (leaf 4489643))) (.fork (leaf 4506027) (.fork (leaf 4424109) (leaf 4440493)))))) (.fork (.fork (.fork (.fork (leaf 4489645) (leaf 4407727)) (.fork (leaf 4456879) (.fork (leaf 4489647) (leaf 4407731)))) (.fork (.fork (leaf 4473267) (.fork (leaf 4407735) (leaf 4456887))) (.fork (leaf 4473271) (.fork (leaf 4440509) (leaf 4407743))))) (.fork (.fork (.fork (leaf 4456895) (leaf 4424129)) (.fork (leaf 4456897) (.fork (leaf 4489665) (leaf 4522433)))) (.fork (.fork (leaf 4424133) (.fork (leaf 4440517) (leaf 4473285))) (.fork (leaf 4407751) (.fork (leaf 4456903) (leaf 4473287))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4424137) (leaf 4456905)) (.fork (leaf 4473289) (.fork (leaf 4506057) (leaf 4407755)))) (.fork (.fork (leaf 4489675) (.fork (leaf 4424141) (leaf 4440525))) (.fork (leaf 4407759) (.fork (leaf 4456911) (leaf 4489679))))) (.fork (.fork (.fork (leaf 4407763) (leaf 4473299)) (.fork (leaf 4424149) (.fork (leaf 4440533) (leaf 4473301)))) (.fork (.fork (leaf 4407767) (.fork (leaf 4456919) (leaf 4473303))) (.fork (leaf 4424153) (.fork (leaf 4473305) (leaf 4424157)))))) (.fork (.fork (.fork (.fork (leaf 4440541) (leaf 4424161)) (.fork (leaf 4456929) (.fork (leaf 4489697) (leaf 4522465)))) (.fork (.fork (leaf 4407779) (.fork (leaf 4473315) (leaf 4555235))) (.fork (leaf 4424169) (.fork (leaf 4473321) (leaf 4407791))))) (.fork (.fork (.fork (leaf 4407799) (leaf 4424185)) (.fork (leaf 4473337) (.fork (leaf 4522489) (leaf 4407803)))) (.fork (.fork (leaf 4440571) (.fork (leaf 4489723) (leaf 4555259))) (.fork (leaf 4440573) (.fork (leaf 4407807) (leaf 4489727))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 9663807499) (leaf 9664815120)) (.fork (leaf 1204235) (.fork (leaf 1138707) (leaf 286731)))) (.fork (.fork (leaf 1335307) (leaf 1138723)) (.fork (leaf 1335435) (.fork (leaf 11543085067) (leaf 11543863340))))) (.fork (.fork (.fork (leaf 11677319179) (leaf 12080021515)) (.fork (leaf 12080734260) (.fork (leaf 12214255627) (leaf 483339)))) (.fork (.fork (leaf 1531915) (.fork (leaf 1138747) (leaf 548875))) (.fork (leaf 1597451) (.fork (leaf 1138755) (leaf 13422362635)))))) (.fork (.fork (.fork (.fork (leaf 13422911560) (leaf 13690830859)) (.fork (leaf 13691347020) (.fork (leaf 14362001419) (leaf 14362435670)))) (.fork (.fork (leaf 1794059) (.fork (leaf 1794187) (leaf 15033171979))) (.fork (leaf 15033524320) (.fork (leaf 876555) (leaf 1925131))))) (.fork (.fork (.fork (leaf 1138795) (leaf 1925259)) (.fork (leaf 942091) (.fork (leaf 1990667) (leaf 1138803)))) (.fork (.fork (leaf 1990795) (.fork (leaf 9663832080) (leaf 9866182672))) (.fork (leaf 9663963152) (.fork (leaf 10939924496) (leaf 94567664025616))))))) (.fork (.fork (.fork (.fork (.fork (leaf 95667175669776) (leaf 98965710602256)) (.fork (leaf 9664159760) (.fork (leaf 12550537232) (leaf 9664225296)))) (.fork (.fork (leaf 13087408144) (.fork (leaf 109960827043856) (leaf 112159850332176))) (.fork (leaf 14698020880) (.fork (leaf 123154966773776) (leaf 9664552976))))) (.fork (.fork (.fork (leaf 15771762704) (leaf 9664618512)) (.fork (leaf 16308633616) (.fork (leaf 286739) (leaf 1335315)))) (.fork (.fork (leaf 1204259) (.fork (leaf 1335443) (leaf 11543085075))) (.fork (leaf 11543928876) (.fork (leaf 11677319187) (leaf 11678146606)))))) (.fork (.fork (.fork (.fork (leaf 12080021523) (leaf 12080799796)) (.fork (leaf 12214255635) (.fork (leaf 483347) (leaf 1531923)))) (.fork (.fork (leaf 1204283) (.fork (leaf 1532051) (leaf 548883))) (.fork (leaf 1597459) (.fork (leaf 1204291) (leaf 1597587))))) (.fork (.fork (.fork (leaf 13422362643) (leaf 13422977096)) (.fork (leaf 13690830867) (.fork (leaf 13691412556) (leaf 14362001427)))) (.fork (.fork (leaf 14362501206) (.fork (leaf 1794067) (leaf 1794195))) (.fork (leaf 15033171987) (.fork (leaf 15033589856) (leaf 876563)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1925139) (leaf 1204331)) (.fork (leaf 1925267) (.fork (leaf 942099) (leaf 1990675)))) (.fork (.fork (leaf 1204339) (leaf 1990803)) (.fork (leaf 11544059948) (.fork (leaf 11677319203) (leaf 11678277678))))) (.fork (.fork (.fork (leaf 12080021539) (leaf 12080930868)) (.fork (leaf 12215148598) (.fork (leaf 483363) (leaf 1531939)))) (.fork (.fork (leaf 1335355) (.fork (leaf 1532067) (leaf 1597475))) (.fork (leaf 1335363) (.fork (leaf 13422362659) (leaf 13423108168)))))) (.fork (.fork (.fork (.fork (leaf 13691543628) (leaf 14362632278)) (.fork (leaf 1794083) (.fork (leaf 1794211) (leaf 15033172003)))) (.fork (.fork (leaf 15033720928) (.fork (leaf 876579) (leaf 1925155))) (.fork (leaf 1335403) (.fork (leaf 1925283) (leaf 942115))))) (.fork (.fork (.fork (leaf 1990691) (leaf 1335411)) (.fork (leaf 1990819) (.fork (leaf 95669054717996) (leaf 12550766636)))) (.fork (.fork (leaf 11543273516) (.fork (leaf 109962706092076) (leaf 112161729380396))) (.fork (leaf 14698250284) (.fork (leaf 11543601196) (leaf 15771992108))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16308863020) (leaf 98967723868206)) (.fork (leaf 11677425710) (.fork (leaf 12550783022) (leaf 11677491246)))) (.fork (.fork (leaf 13087653934) (.fork (leaf 109962840309806) (leaf 112161863598126))) (.fork (leaf 14698266670) (.fork (leaf 15772008494) (leaf 11677884462))))) (.fork (.fork (.fork (leaf 16308879406) (leaf 100067638165556)) (.fork (leaf 12080078900) (.fork (leaf 12550832180) (leaf 12080144436)))) (.fork (.fork (leaf 109963242962996) (.fork (leaf 112162266251316) (leaf 12080472116))) (.fork (leaf 15772057652) (.fork (leaf 12080537652) (leaf 16308928564)))))) (.fork (.fork (.fork (.fork (leaf 12550848566) (leaf 12214362166)) (.fork (leaf 109963377180726) (.fork (leaf 112162400469046) (leaf 117659958689846)))) (.fork (.fork (leaf 12214689846) (.fork (leaf 16308944950) (leaf 548923))) (.fork (leaf 1597499) (.fork (leaf 1531971) (leaf 1597627))))) (.fork (.fork (.fork (leaf 13422362683) (leaf 13423304776)) (.fork (leaf 13690830907) (.fork (leaf 13691740236) (leaf 14362828886)))) (.fork (.fork (leaf 1794107) (.fork (leaf 15033172027) (leaf 876603))) (.fork (leaf 1925179) (.fork (leaf 1532011) (leaf 1925307)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 942139) (leaf 1990715)) (.fork (leaf 1532019) (.fork (leaf 1990843) (leaf 13422362691)))) (.fork (.fork (leaf 13423370312) (leaf 13690830915)) (.fork (leaf 13691805772) (.fork (leaf 14362001475) (leaf 14362894422))))) (.fork (.fork (.fork (leaf 1794115) (leaf 1794243)) (.fork (leaf 15033172035) (.fork (leaf 15033983072) (leaf 876611)))) (.fork (.fork (leaf 1925187) (.fork (leaf 1597547) (leaf 1925315))) (.fork (leaf 942147) (.fork (leaf 1990723) (leaf 1597555)))))) (.fork (.fork (.fork (.fork (leaf 1990851) (leaf 117661166649416)) (.fork (leaf 14698479688) (.fork (leaf 123158724870216) (leaf 13422649416)))) (.fork (.fork (leaf 15772221512) (.fork (leaf 13422714952) (leaf 16309092424))) (.fork (leaf 14698512460) (.fork (leaf 13691084876) (leaf 15772254284))))) (.fork (.fork (.fork (leaf 16309125196) (leaf 14362173526)) (.fork (leaf 15772336214) (.fork (leaf 16309207126) (leaf 15034179680)))) (.fork (.fork (leaf 1794155) (.fork (leaf 1925339) (leaf 1794163))) (.fork (leaf 1990875) (.fork (leaf 15033262176) (leaf 15772418144))))))) (.fork (.fork (.fork (.fork (.fork (leaf 15033327712) (leaf 16309289056)) (.fork (leaf 1990763) (.fork (leaf 1925235) (leaf 97)))) (.fork (.fork (leaf 2348965891) (.fork (leaf 13087563907) (leaf 11545744547843))) (.fork (leaf 37934023614467) (.fork (leaf 37934560485379) (leaf 13745036271623))))) (.fork (.fork (.fork (leaf 22541666164743) (leaf 13745036271621)) (.fork (leaf 22541666164741) (.fork (leaf 22541666230281) (leaf 15944059559941)))) (.fork (.fork (leaf 42332338626565) (.fork (leaf 42333143965709) (leaf 95118293049477))) (.fork (leaf 112711552835717) (.fork (leaf 112711552966797) (leaf 17043571204103)))))) (.fork (.fork (.fork (.fork (leaf 25839664226311) (leaf 43431850270727)) (.fork (leaf 25840603766799) (.fork (leaf 43432789811215) (leaf 81605370723245044522893318)))) (.fork (.fork (leaf 82208726765350394861289480) (.fork (leaf 82209907429036952849072140) (leaf 82209907429036952849072136))) (.fork (leaf 82209907429036952849055752) (.fork (leaf 15944596496389) (leaf 46731190542357))))) (.fork (.fork (.fork (leaf 29138736029701) (leaf 122109330011296305306026116)) (.fork (leaf 1237015) (.fork (leaf 17044108140551) (leaf 47830836387863)))) (.fork (.fork (leaf 30238247673863) (.fork (leaf 47830433718279) (leaf 48929945346069))) (.fork (leaf 48929945346057) (.fork (leaf 84626873552489231146975240) (leaf 84628054144109948558278664)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 84628054252200188107210772) (leaf 84628054252200188107210760)) (.fork (leaf 84628054252200188107194376) (.fork (leaf 1946378251) (leaf 1812094987)))) (.fork (.fork (leaf 15944730714125) (leaf 33537051025429)) (.fork (leaf 51129237069845) (.fork (leaf 51131384569883) (leaf 85837127663781805736230924))))) (.fork (.fork (.fork (leaf 1302559) (leaf 17044242358287)) (.fork (leaf 34636696870935) (.fork (leaf 52228882915351) (leaf 86441664369572614550765582)))) (.fork (.fork (leaf 88255274414891845003001860) (.fork (leaf 88255274414894044026257412) (leaf 30239321546759))) (.fork (leaf 56628540153895) (.fork (leaf 56627600613383) (leaf 30239724199943)))))) (.fork (.fork (.fork (.fork (leaf 56628540137479) (leaf 88858040197222780681601030)) (.fork (leaf 128154696997159993552978084) (.fork (leaf 61027123585039) (leaf 33538661834773)))) (.fork (.fork (leaf 64325524299827) (.fork (leaf 64324987412501) (leaf 64325524299813))) (.fork (leaf 64325524299797) (.fork (leaf 1499191) (leaf 34638307680295))))) (.fork (.fork (.fork (leaf 65424633258007) (leaf 34638307581975)) (.fork (leaf 65425170161703) (.fork (leaf 65425170161687) (leaf 65424633159703)))) (.fork (.fork (leaf 93696104703966975552176150) (.fork (leaf 93696104730988573316399126) (leaf 132386453901671256282153110))) (.fork (leaf 35737953558581) (.fork (leaf 66524816023593) (leaf 68723839311901))))))) (.fork (.fork (.fork (.fork (.fork (leaf 95509714816837451367415836) (leaf 35738356146207)) (.fork (leaf 96114251522628260181950494) (.fork (leaf 4362592305) (leaf 792320313167227029817276104736)))) (.fork (.fork (leaf 54430859288579) (.fork (leaf 97926681079912863791333380) (leaf 99135164195684672269221896))) (.fork (leaf 137826103698209809360273604) (.fork (leaf 100344237589254090412032012) (leaf 62127843434513))))) (.fork (.fork (.fork (leaf 123709085573325) (leaf 65426781003799)) (.fork (leaf 103367511432038939215151174) (.fork (leaf 51132995575837) (leaf 68725718556701)))) (.fork (.fork (leaf 7181492323) (.fork (leaf 7718330403) (leaf 64328209031205))) (.fork (leaf 67627146567723) (.fork (leaf 111225898279995991998988336) (leaf 2023543)))))) (.fork (.fork (.fork (.fork (leaf 113643491687329514818043960) (leaf 8389615731)) (.fork (leaf 8523833459) (.fork (leaf 8523833451) (leaf 8255332459)))) (.fork (.fork (leaf 68727732084829) (.fork (leaf 68727731888189) (leaf 69827243728959))) (.fork (leaf 69827243663455) (.fork (leaf 4292879) (leaf 4260113))))) (.fork (.fork (.fork (leaf 4309265) (leaf 4260121)) (.fork (leaf 4325657) (.fork (leaf 4227357) (leaf 4210975)))) (.fork (.fork (leaf 4260127) (.fork (leaf 4276521) (leaf 4260151))) (.fork (leaf 4227389) (.fork (leaf 4243773) (leaf 4211007))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4260159) (leaf 4227393)) (.fork (leaf 4292929) (.fork (leaf 4325697) (leaf 4243781)))) (.fork (.fork (leaf 4292941) (leaf 4276565)) (.fork (leaf 4292973) (.fork (leaf 4260207) (leaf 4292975))))) (.fork (.fork (.fork (leaf 4309361) (leaf 4211063)) (.fork (leaf 4325755) (.fork (leaf 4505987) (leaf 4489629)))) (.fork (.fork (leaf 4456873) (.fork (leaf 4506025) (leaf 4522419))) (.fork (leaf 11543085091) (.fork (leaf 14362001443) (leaf 11543666732)))))) (.fork (.fork (.fork (.fork (leaf 11677818926) (leaf 13087703092)) (.fork (leaf 14698315828) (.fork (leaf 13087719478) (leaf 12214755382)))) (.fork (.fork (leaf 112163608428616) (.fork (leaf 13691150412) (leaf 14362239062))) (.fork (leaf 9329221763) (.fork (leaf 9866092675) (leaf 10939834499))))) (.fork (.fork (.fork (leaf 9329238147) (leaf 1089541)) (.fork (leaf 78582687194285503361908741) (.fork (leaf 90719172731011) (leaf 90719709601923)))) (.fork (.fork (leaf 1105927) (.fork (leaf 91818818592899) (leaf 25840603750407))) (.fork (leaf 43433863667727) (.fork (leaf 120900256599710839184916616) (leaf 85222285795459))))))) (.fork (.fork (.fork (.fork (.fork (leaf 98416693764227) (leaf 1220629)) (.fork (leaf 47832446984199) (.fork (leaf 13745439023113) (leaf 3959660571)))) (.fork (.fork (leaf 10537361555) (.fork (leaf 12550643867) (leaf 33537051025421))) (.fork (leaf 103914386186381) (.fork (leaf 52231030431771) (leaf 106113677910161))))) (.fork (.fork (.fork (leaf 106113677893777) (leaf 55528894275589)) (.fork (leaf 127550160291368085226799238) (.fork (leaf 89464347826477860678582308) (leaf 130303739125925)))) (.fork (.fork (leaf 61027123585067) (.fork (leaf 61027123585063) (leaf 129968307114531869905174670))) (.fork (leaf 29140480991253) (.fork (leaf 65425170161715) (leaf 132384387839312852956790934)))))) (.fork (.fork (.fork (.fork (leaf 35737953558553) (leaf 1548349)) (.fork (leaf 4362575929) (.fork (leaf 12953575601) (leaf 12953575585)))) (.fork (.fork (leaf 12953559201) (.fork (leaf 46734412128261) (leaf 125908377215173))) (.fork (leaf 127008023109831) (.fork (leaf 128106595147973) (leaf 59929625468997))))) (.fork (.fork (.fork (leaf 100344827939107644646129676) (leaf 121509793849541)) (.fork (leaf 139035177055746581992079500) (.fork (leaf 52232238784527) (leaf 61028197556295)))) (.fork (.fork (leaf 100949364581849158054887438) (.fork (leaf 100949364644900102929432590) (leaf 122609439695047))) (.fork (leaf 131406606491847) (.fork (leaf 114912858316945) (leaf 64327672045589)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 103367511432038939215151126) (leaf 142057860602721072089546902)) (.fork (leaf 142057860602721072089448598) (.fork (leaf 69825364418591) (leaf 105785658228184424664186958)))) (.fork (.fork (leaf 141302345490653) (.fork (leaf 123710025179297) (leaf 123709890961569))) (.fork (leaf 123709622460577) (.fork (leaf 7718396003) (leaf 16309346531))))) (.fork (.fork (.fork (leaf 16309313731) (leaf 64328477483107)) (.fork (leaf 57731139264549) (.fork (leaf 130307766132963) (leaf 1892455)))) (.fork (.fork (leaf 57731273482279) (.fork (leaf 136904835670185) (leaf 138004481728715))) (.fork (leaf 148707174052606756505026764) (.fork (leaf 62129856946225) (leaf 67627683438675)))))) (.fork (.fork (.fork (.fork (leaf 68727329169461) (leaf 151124878140404171691163828)) (.fork (leaf 69826975031351) (.fork (leaf 151729562424653919393988790) (leaf 66528440295513)))) (.fork (.fork (leaf 16846315755) (.fork (leaf 139105067180253) (leaf 139105067180221))) (.fork (leaf 69827243663423) (.fork (leaf 4243717) (leaf 4260105))))) (.fork (.fork (.fork (leaf 4243725) (leaf 4210967)) (.fork (leaf 4243741) (.fork (leaf 4358441) (leaf 4292907)))) (.fork (.fork (leaf 4243763) (.fork (leaf 4358455) (leaf 4260161))) (.fork (leaf 4276551) (.fork (leaf 4342089) (leaf 4342097))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4342103) (leaf 4227453)) (.fork (leaf 4260223) (.fork (leaf 4489613) (leaf 4522397)))) (.fork (.fork (leaf 4407719) (.fork (leaf 4555177) (leaf 4555201))) (.fork (leaf 4538825) (.fork (leaf 4506059) (leaf 4506061))))) (.fork (.fork (.fork (leaf 4538849) (leaf 4440547)) (.fork (leaf 4424173) (.fork (leaf 4440557) (leaf 4440565)))) (.fork (.fork (leaf 4424189) (.fork (leaf 11678081070) (leaf 12214951990))) (.fork (leaf 1532043) (.fork (leaf 100065222246416) (leaf 117657408552976)))))) (.fork (.fork (.fork (.fork (leaf 12215017526) (leaf 12214255651)) (.fork (leaf 98967589650476) (.fork (leaf 100067101294636) (leaf 11543207980)))) (.fork (.fork (leaf 13087637548) (.fork (leaf 117659287601196) (leaf 123156845821996))) (.fork (leaf 100067235512366) (.fork (leaf 117659421818926) (leaf 123156980039726))))) (.fork (.fork (.fork (leaf 117659824472116) (leaf 123157382692916)) (.fork (leaf 14698332214) (.fork (leaf 123157516910646) (leaf 15772074038)))) (.fork (.fork (leaf 15033917536) (.fork (leaf 123158993305676) (leaf 14698594390))) (.fork (leaf 123159664394326) (.fork (leaf 64) (leaf 112))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem bankLink {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) bank :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.sepC 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [7, 19, 35] (by decide))), (sz.lift (by decide) (m.sepC 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 22, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 7 (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 15] (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 15, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [9, 15, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.pinC 12 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), (sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.sepC 13 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.upC 14 0 [15, 12, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.sepC 15 (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 11, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 0 [14, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 11, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [13, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [11, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [7, 31, 47] (by decide))), (sz.lift (by decide) (m.sepC 16 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.sepC 17 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.sepC 18 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide))), (sz.lift (by decide) (m.sepC 19 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 17, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.sepC 22 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 18, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide))), (sz.lift (by decide) (m.upC 22 1 [18, 30, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.sepC 23 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.sepC 27 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), (sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.sepC 30 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.sepC 32 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 33 (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.sepC 34 (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [38, 42, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 35 (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 3] (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 39, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 0 [33, 39, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.sepC 37 (by decide))), (sz.lift (by decide) (m.upC 37 0 [39, 33, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [39, 33, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 37 1 [36, 45, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [33, 45, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.sepC 38 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [39, 34, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 38 1 [36, 46, 54] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 46, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [34, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 39 (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [38, 37, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 35, 55] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 39 0 [37, 35, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [37, 55, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [35, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 35, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 1 [38, 35, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 47, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 47, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [35, 47, 7] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.sepC 41 (by decide))), (sz.lift (by decide) (m.upC 41 0 [45, 33, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 0 [33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 41 1 [43, 33, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [43, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 42 (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [40, 34, 58] (by decide))), (sz.lift (by decide) (m.upC 42 0 [40, 34, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [43, 34, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [43, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 35, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 59, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 47] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 59] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide))), (sz.lift (by decide) (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 45 (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [41, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 0 [37, 61, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 37] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 46 (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [42, 38, 62] (by decide))), (sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 38] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 38, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.pinC 48 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.sepC 49 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 51 (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.sepC 52 (by decide))), (sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 61, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide))), (sz.lift (by decide) (m.sepC 54 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.sepC 55 (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 39] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 56 (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 50, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.sepC 59 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.sepC 61 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 62 (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 63 (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 63 0 [59, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), (sz.lift (by decide) (m.conC 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.conC 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), (sz.lift (by decide) (m.conC 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 3 (by decide))), (sz.lift (by decide) (m.bitC 5 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 4 (by decide))), (sz.lift (by decide) (m.bitC 10 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), (sz.lift (by decide) (m.bitC 12 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), (sz.lift (by decide) (m.bitC 17 0 3 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), (sz.lift (by decide) (m.bitC 18 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), (sz.lift (by decide) (m.bitC 20 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), (sz.lift (by decide) (m.bitC 22 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), (sz.lift (by decide) (m.bitC 25 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 2 (by decide))), (sz.lift (by decide) (m.bitC 34 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), (sz.lift (by decide) (m.bitC 35 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), (sz.lift (by decide) (m.bitC 37 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), (sz.lift (by decide) (m.bitC 39 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 39 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), (sz.lift (by decide) (m.bitC 40 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 40 0 3 (by decide))), (sz.lift (by decide) (m.bitC 41 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 3 (by decide))), (sz.lift (by decide) (m.bitC 41 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), (sz.lift (by decide) (m.bitC 45 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), (sz.lift (by decide) (m.bitC 49 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), (sz.lift (by decide) (m.bitC 53 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 0 (by decide))), (sz.lift (by decide) (m.bitC 55 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), (sz.lift (by decide) (m.bitC 55 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 2 (by decide))), (sz.lift (by decide) (m.bitC 59 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), (sz.lift (by decide) (m.bitC 59 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), (sz.lift (by decide) (m.bitC 60 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), (sz.lift (by decide) (m.bitC 60 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), (sz.lift (by decide) (m.bitC 0 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 6 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), (sz.lift (by decide) (m.conC 7 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 8 (by decide))), (sz.lift (by decide) (m.conC 9 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), (sz.lift (by decide) (m.conC 10 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), (sz.lift (by decide) (m.bitC 5 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 1 (by decide))), (sz.lift (by decide) (m.bitC 7 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), (sz.lift (by decide) (m.bitC 10 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), (sz.lift (by decide) (m.bitC 10 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), (sz.lift (by decide) (m.bitC 12 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), (sz.lift (by decide) (m.bitC 12 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), (sz.lift (by decide) (m.bitC 14 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), (sz.lift (by decide) (m.bitC 14 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), (sz.lift (by decide) (m.bitC 19 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), (sz.lift (by decide) (m.bitC 20 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), (sz.lift (by decide) (m.bitC 21 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), (sz.lift (by decide) (m.bitC 22 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), (sz.lift (by decide) (m.bitC 26 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 1 1 (by decide))), (sz.lift (by decide) (m.bitC 30 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 30 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), (sz.lift (by decide) (m.bitC 31 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), (sz.lift (by decide) (m.bitC 33 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 1 (by decide))), (sz.lift (by decide) (m.bitC 34 1 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), (sz.lift (by decide) (m.bitC 36 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 1 (by decide))), (sz.lift (by decide) (m.bitC 38 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), (sz.lift (by decide) (m.bitC 40 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), (sz.lift (by decide) (m.bitC 41 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), (sz.lift (by decide) (m.bitC 42 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 43 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 1 2 (by decide))), (sz.lift (by decide) (m.bitC 45 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), (sz.lift (by decide) (m.bitC 47 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 2 (by decide))), (sz.lift (by decide) (m.bitC 47 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 2 (by decide))), (sz.lift (by decide) (m.bitC 54 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), (sz.lift (by decide) (m.bitC 60 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), (sz.lift (by decide) (m.bitC 62 1 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 7 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 7 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 21 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 35 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 8 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 8 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 21 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 22 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 22 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 35 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 42 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 47 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), extraU1⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [10, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 14 (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [30, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 0 [29, 17, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.sepC 26 (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 26 0 [24, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [30, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), (sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 55, 7] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 47] (by decide))), (sz.lift (by decide) (m.upC 42 0 [40, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [41, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 0 [41, 61, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.sepC 58 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 2 (by decide))), (sz.lift (by decide) (m.bitC 7 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), (sz.lift (by decide) (m.bitC 11 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), (sz.lift (by decide) (m.bitC 14 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.bitC 26 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 29 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 0 1 (by decide))), (sz.lift (by decide) (m.bitC 30 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 30 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), (sz.lift (by decide) (m.bitC 33 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 0 2 (by decide))), (sz.lift (by decide) (m.bitC 41 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 1 (by decide))), (sz.lift (by decide) (m.bitC 54 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 55 0 3 (by decide))), (sz.lift (by decide) (m.bitC 58 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), (sz.lift (by decide) (m.bitC 13 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), (sz.lift (by decide) (m.bitC 24 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide))), (sz.lift (by decide) (m.sepC 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 2 (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 6 0 [2, 14, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))), (sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.sepC 9 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 17 0 [25, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 17, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [24, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.sepC 29 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [38, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 51] (by decide))), (sz.lift (by decide) (m.upC 37 0 [33, 45, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [36, 33, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [39, 46, 6] (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 34, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 34, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [34, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 7] (by decide))), (sz.lift (by decide) (m.upC 41 0 [45, 57, 9] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [42, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [46, 43, 15] (by decide))), (sz.lift (by decide) (m.upC 47 1 [45, 43, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 47 1 [43, 39, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.sepC 50 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 23] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 51, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 0 1 (by decide))), (sz.lift (by decide) (m.bitC 3 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), (sz.lift (by decide) (m.bitC 10 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 4 (by decide))), (sz.lift (by decide) (m.bitC 20 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 4 (by decide))), (sz.lift (by decide) (m.bitC 31 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 34 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 4 (by decide))), (sz.lift (by decide) (m.bitC 39 0 4 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 42 0 4 (by decide))), (sz.lift (by decide) (m.bitC 61 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 2 (by decide))), (sz.lift (by decide) (m.bitC 13 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 4 (by decide))), (sz.lift (by decide) (m.bitC 31 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 3 (by decide))), (sz.lift (by decide) (m.bitC 37 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 47 1 4 (by decide))), (sz.lift (by decide) (m.bitC 48 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), (sz.lift (by decide) (m.bitC 57 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 42 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 31 0 (by decide))), extraU0⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end Packed33Bank.Shared0


namespace Packed33Bank.L0Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed33Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x71303134089a084c004d87e303e340f18371b82e300e343b1a0d8c058d8263006343d181d1bc0d18351a0a8d01460e46c1918091a088c008dc3e181e1a070c1b0d82c300c343a181a1be050c090d0086878303836060c0a0d01060e06e0c0c040d04060006c3fe81fea07f41bf5e0bf403f50efa837d017d609f401f50f7a077ae06f41af5057a017ac39e819ea04f408f5f803d07dd41eea07741b7582dd00dd43ae81aeb815d025d402e83ceb073a033a869d029d7809d071d418ea04740875801d07ed41f680f6b86ed02ed407683b6b06da02da826d006d7c3d681d6a06b50d5a055ac0568396a0cb404b5c1168016a1f340f3581cd06cd41668066bc3a681a6a0535049a009ac3c681c6a06340a35c0468386a0c340435820d000d43fa81fabf81f506f5417aa03d41dd583750175413a803ab87b503b540da835ab056a016a87350335781350235401aa1f540f5581d506d5416a806ab8755035540aa812ab00aa0f2a839501957c34a814aa02550e2a062ac08a810aa00541f95c1f280f2a1b940b9580e5076541b280b2bc1328032a1e95074a034ac3528152a02941c95c1928092a0894009587c503c540e28362bf058a018a874541a280a2b048a008a878503857030a050a8085070560c140415040a000af0ff207f281f9437c817cb01f20ef283790179704f200f287b903b9606e41ae505720172f87390339409ca08e400e587d903d940ec836cb82d900d943ac81acb02b204b280590799783990199434ca0a64026587190319408c810cb801907e941f480f4b0dd205d280e907697f836901694134a01a41ea583a901a943548154b80a907294194a04a408a5802907c941e480e4bc3648164a03250e920692c0a48124a01241e25c1c480c4a0a2402258709030940848104be00241fc507e281f106f160bc403c50ee206e2e05c409c500e20f62c1d880d8a1ac40ac5e02c41cc5066281310231600c41f4507a203a2e1b440b4501a20ea2c1a880a8a09440145f8791039140c8a1a440a458091071141888088b8211001143f081f0b03c20dc282e100e178761036140b0a0984018587a103a140d08350b82a100a143908190b02420442802107c17c1e080e0a1b0505820182c3a081a0a05040905c02083c0a0e0406058281008143808180bc0808100a00050ffc07fcc0ff037f20bf803f9c3bf01bf205f809f9807e07be41df00df3f86be02be405f21cf80cf9813e023e401f03ef383de01de436f016f301bc0ebc835e015e7825e005e43cf20e780679869e029e404f038f3831e011e410f000f30fdc07dc81ee06ee7c177007721db906dc02dcc137003721eb80eb9c0d7035720ab802b9872e032e409701173c01703e720f39039c0d9cc167006721d380d39c0a70127201381e39838e018e414700473f0e1c061c810e4107000730fec07ec81f606f6705ec01ec87760376605d809d900ec0f6cf076c036c86b6415b005b30e6c066c813602367006c0fac83d601d661b580b5901ac0eacf83560156412b201581e5983960196434b014b380960716418b008b3042c002c87e603e6781e606e64173203981d998366016641330033387a603a640d303533054c014c872603267fc0930113200990f8c078cc0e3036320b180319c3a301a320519048c008cc3c301c3206180a19e02181c19060c81060206600181fe907f403f4e1be80be901f40ef4c1bd00bd209e801e9f0f74077481ba435d015d301740e74833a013a70474007487da03da607681b6905b401b4f0eb406b4815a412d002d30f340734819a069a705340134871a031a60468086900340fd4fc1f500f521ba905d401d4c3b501b5205a809a9c03503d520ea806a986aa02aa405503953c1950095208a900540f94c1e500e521b280b29c06503a520d280529824a004a43c501c53e06280a290114870a030a60428082900140fe4e0fc807c90de405e4c07903b920dc805c9e09c801c90f6483b201b261ac80ac901640e64e0cc804c904640064c3e901e9207481b49fc169006921d4906a402a4c129002921e480e49c0c9034920a48024987120312408901093c00903f120f8903c40dc4c171007121d880d89c0b10131201881e8983a201a2435101513e02881c89064481220222600881f0907840384e1b080b0901840e84c1a100a1209080109e1e080e0903048282008261c080c0902040404e00081ff107f803f8c37e017e203f01df1f837c017c413e201f01ef183bc01bc435e015e380bc073c419e009e30478007887dc03dc781dc06dc416e203701d71835c015c412e002e3879c039c40ce034e305380138871c031c7c08e010e200710fd807d8c0f6037620bb003b1c3b601b6205b009b1806c07ac41d600d63c3560156202b10e580658c0960116200b01f31c1e600e621b300b3180cc074c41a600a63fc126002621e3107180318c146004621c300c31c0860106200310fe807e8c0fa037a20bd003d1e1dd00dd102e88274007461ed00ed103680d68e0ad002d10e680668c09a011a200d01f51f07a803a886d4416a006a30ea806a881540254700a80f288394019461a500a5101280e28f062802288214400a03f2307c803c886e402e4701c80ec8836401646099001910f480748fc0d2035220a9101480e48c1920092208900091c3e201e2207101b1182c400c443a201a23c0a20122201110f080708c0c20142202101c11c182008220810001187f803f840fc037c3e0be003e10ef083780178609e001e10f700770e06e01ae105700170c39c019c204e008e1e00e01f6107b081d806d860b6003610eb006b0e0560096100b00f30c1cc00cc21a600a61fc04c038c20c6102300430c00c03f420fa007a1c3740174203a01da183680168413400343c3d401d4206a10d500550c054039420ca004a1c114001421f200f2181c806c8416400643e1d200d2102908248004861e200e2103100510e02201c2106100210c104000421fc00fc1e07c01bc105e080f0077060dc005c104e000e0e1ec00ec103600d60c158005821cc00cc1f81300230401821f400f4181d006d04168006838750035040a80128300a00f2083900190786900290404821c400c4181100210400803f0383e001e043700170301c00ec0836001607c130003021e8107400340c3500150202801c81c190009020880008187c003c040e003603c160006021d0106800280c120002021e000e01c0c00140202001c0183000100410000003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17eb11648f34413a60953054d835cc2fe6094b06a8835625a530b93053982dcc1ce60f73048d88b241d363b909714c367417260da306878324c64532e91048d839cc14e52c2986ce82e4c5b923fc911248368c1a1e38489fe4c200415e20d9d072e8f724126209b712a8833c27b9321c906ce4b72610020af106ce834c47592224910e4cf2241ce6091b044987ef45aa13ac986ce82e4c1b4638489164c36742fd6091b0451893263f7a08929c64c367417263349045187ef41586089313a4c254c12362b4987398326a66930b930bf58206c1ce60f73064d82c6c12a60ae30449485261b3a0b9304c18360c1b2e0c0f1524c228c531217ea9124cc22415ce09b716448c12470930c931424ca6241235304986ce8258c147a398897c4c2e4c14e60b73073983dcc2fd6091b074d8228c11260d3304a94e6266312298987398f22263130b930bf58246c114608931e28834cc1516095305798266a79130b0b1e284b2261b3a3489866e892261ed60f7304458f142611324d112a88200415e20d9d05c98d4c452e20a81058883c441c020b0105f8895c412a62609066e835ac1ce6091b1770498263ffe223106218324c12360d1b058d83c6c1ce60d7307b9823cc16960bcb0555821ac1cd60d6b04c582b2c17560aeb040d8212c145628c11e6887fb449e20f7116788dbc616ca0f3d07aa832541a9a0d8d055883aa259e30819065483b9a49e330f106788a3c615620ee69878c278412aa0d55079e8d5c41d520ab11cd8826e4121a0f390bf1833326ae30d050754495c6170a0bc312984a5c610020af106ce82e4c78a20931069883cc41e020df1067882784118a32b1073982fcc18960e4b06b5833747362095305e18d6c410360f73058d8224c73a20c929ad8cf3441aa238a09cd8c258c19260d1b058d835cc1ee60bab040d886041aaa0d8c9958c3674172617eb048d8f34411260c931e988337416d60d730bf985e2c12960d511aa88f80413c60b689e98c36746e220b929a98ce0c41b39253186ce825641c96094b0739835cc2fd6091b05b58228c54630c931918c28f419b9223186ce82e4c147a096315e88254a70630c9b074d839cc1ee6091b07b58c0426fa30a5113e8c2b6c14613bd186288222257a30b8505e18228c12b217eb07398392a4ba30ee31aa84e7461b3a0b8b06258392c1ad60c9b066e8258c73020bc304f182da455013cd18be1833d4154534d19e28893461b3a0b9305858222c15160e7307b982bcc2fd6091b07b58266c7e21235187b1833727aa309c316a8c914478a1355186b18254a4aa33d9104e18c54252a30cf505da4c54617260e0b04858342c1ce60f7305798326c1036089b13c84f14615e20ec91a28c33241811245185c982c2c15160e73057985fac1236099b13c8c228c77230893064982b8c472309d304a94f6461b3a0e0b14f0836741a1633110579828f411360c929748c200416c20ce10bc04ea461b3a0b93053982dcc19e60e7307b982bcc2fd6091b074d833ac7e230c93066e8dc46147a0963045182f0c12a5331186ce82e4c1c16090b0685839cc1ee60af306b58326c1036089b066e8228c19260bc31908c258c12a5221187b983daa78230b9d1de08208c6dc1241185a68325270230b9d075e8ff8260230cdd1008c3d8c19253fe186de838ca5fc30c01071182dd41d660c6106e68315247c30d630fe94f7863f520c8496f0c2e74163208fd050c4e7861ee60b1a94f0c33741ce60d6a90f0ca98416353ee186f1833725dc30d6306494db861dfa0eb29370ca38416353ae185b28337255c30ce31970c2ac4171922e1879682784112608190425823cc1e3528e187b98202a61c30e73048d483861ce609ca9fb0c230c1c652f6186ed8fa8412b608ed15b0c7f1c13393361872487f4246c3099d0476889825ac30b9d0bbe82df41d65396184d0830c252c308d518b0c206c1ee60c2a9f30c26845cc3091d07a44d98619ba0a4307514e98610320b689530c3dcc1035326199408222244c30e1d05694f1861de21793071d87fec2f8e09a71e90822241d3a0b49068e83a9414660ad295d0c3bc463420a31056d8376c3f36095b061d87f1c664131a1860083a8454413ea1877885e4c15b60ddb0fcd8256c18760aa70fe38222415a60d1d074e4e2861e3209589450c3004173a1fa5063283b7c19da099d1210832d256430d1d05694cc8611120d49074e4f4862f8e09a71a90cc804133925218fcd825ea72430ef104ed838ec4c0208309f10c396c17752e21840082a8419421fb89d10c2f845443081106a04c88612ca09349110c200415e20d11058883742484324c105c34e0861ae6094b052c4c086107a0c990bcc826f4133137c187b583dcc1d353bc1870e8208c16e933c186ce82e4c1616214107398260c1b06290094e0c2e1414b131c197408a30243830d9d066e832544d020b6a9360c3dcc16e53ac1840083584750132c1862d829ea4583080107408215c518134c1853487fa249830c5b05e34e3062f360d409460c36741726274106c18b5044302095293a0c367417260ca305518260c7a830bb304a94b5061b3a0b9306c18810272830af104e482b241811214186ce82e4c1616088b0545839cc1ee60af30bf583dac13362e8104a982ecc43020aa31020c270c19b93f81848e822225f030e9d04ce89e06123a0ced04444ae061de20bc90be4822227b033201074e4b606173a08830681820f273030af105c987fc412a5218185d98310c1d452e8186d982f0c1545268186b985f2a750308e10bc04aa061e320a589940c7e6c187522818bc0833ac15e60cf29a40c39cc123608929c40c290c1c69288185818346261031ff51b80482061cb63f0184d38c8046e0309db071d85f1c56030a31061888c061de20e9d04ce83524171208889c80c7e6c2f3529018bf58328a620317d9062c48406170a3e0185e1835625c030e3b1b00c30c44c030ad104444e80611120b5106a04c806480217929100c200415e20cef140085e0248031fb3043982b4a50030b7307b98222c1811) (ReplayFast.packedGroup 6 0xc931e3a87e747a613c75840083674172639b504c18274c12a60ae304f183b8c19ba0d01064087ec419e20f19142a82da410320cb911004e6d61b3a0b93119c8228c1b063550975ac38741d3936b58fcd82a9a4d6b080106ce828a41c52096704408986478a217c31c1083c2a516b0b9306498246c1a360e7306b98326c1b361fd304a94ccd66aa20c92919ac20041b3a0b930bc0829cc75220e7304c18360c2fd608a2971ac5e6c14b61f9b072d8371c134e3d80911ac324c4ae22748961ac2e4c12a61fe3054d835cc1435303584ca82b52406b0dc9076b8d3425fab0c93079e8346c1ae60aea95eac372410cd33d585798306a47ab1fff0ffa85fd41d7d35d58fff8385c1c1a0e9694eac2bc468aa2ed504048ea525dab34d506588200460ca1780956ac30c462721786916acfe0415393cd5857a8290c62a934d584008f9542f020cc9057882e4c4022091b078d839cc11e60bf305c58392c17960a2b066a827d458aa08051e444c55619aa316107514f95614e609730739835cc1c161fcb048d85f2c442a0cf0962ac23147f293455867a8f34462c20cd4942ac316414b217c306a84fe5616360f1b044d83dcc11e60af3040d8212c14560d0b1e6883d5419e20d51064a8c40444ca17b105b482aa445c13a95840082bc449a23d911e2882c441e220b011478833c4118a25310be18f85444620c93048d8346c1e360e7306b9823cc17960bab051583d54192a0d4d06c64f85619360a9b0739835cc3f96091b0be5888561eaa241104494b056482a26e912984905617260bc316a08c0566f820952900ac392c1ad62d4104ac4df961ce617ea93f2c2bc4172639e50bfc820142fe2085315fc89c64660939e59ea88b22253cb0d9d069e838f47dcb0c9310f083a8a6dcb222510dc49b9611260d7d048d839cc1dd522e584228959279cb0c011e908396c14b60d410fc8828c415b60ddb0fcd8256c154e1fc71a904ad9618b61fda99b2c30c414620ad11de84b59611a20d409ab2c296c1a81256587788282414e2395898b2c36741aaa0d3d16a082a8a6ccb0f650bc0499961a160af3044d8804264cb0f63079e48996100217e305a6833c4118a0ac11d308c40260cb2e850539481961b3a3aa505b08ba4414e609730679839cc1ae60af30bf58246c2fe6094b06758f34411260d51066e8b5041cfa0e589d52cca94118a36f89952c231410020d9d15fc839cc1c161f8b0fe585fac123622c907aa8f34411260cdd05b5833ac1ae60af30bf985e2c12960cf317fc887041aa217810bf182d3418b20cf105b482b0410312225840082bc41b3a0b9305fc85fe43ff2080505f3821dc2f1e0b1f042f8257c2fe208530629836bc400a33051da28afe41ce60e0b0fe585fac123622c91e688224c19ba0b6b0675835cc15e6094b0be5833cc5d220f5517fc83254169a178113a2c32c419e13b4586ce85e744d0a21451748829cc1ce6091b06498238c1edd31459f108276a428b08011f428804412360d1b058d83c6c11360e7306b983dcc11e60af3053982fcc17160bcb05758206c14560d0b0bc08f3441eaa0d51064a831641ec60f3d056082aa419e217b105b44fa161c962e8587398da16123620109342c2d845e0a0e4b06a5839cc1ee61fcb048d8372c1c360f55044982c545c421fe29782cbfe41eaa0a2b047983c6c4021330585b2820041b3a2bf907398382c2fd6091b116483a8c19260cdd06aa82dac19d60d7305798252c19e60f650bc08323419e20d21045083162400b3779138c8afe25ff30801079082a8418b13bf985908296257f30d9d05f98392c1ad60cdd16a08256414b20969073e83544112621e11e684dbe61b3a31790739829cc1c960d6b17488d5e419ba2d4107aa8296414560e7d047983c6c1125377986ce828f4127a0c93068d835cc15960eb907b74d5e61b3a0cdd16a0825f414b131798400836743f9617eb048d8f34411260c93051e8aee414fa0cdd05b5833ac1ae60af30bf9833cc5d220cd50591894c41e420d5095dcc3d5416aa0b61174882c8c12e60d730bf98252c1aa2095890dcc20041b3a2b9906d282e942f4a08dd040b825dc187e0d3f06808320418ba095d0bd78e4e478a20c8b04798292c1e313b3984cd82bcc15163c50919cc2f0c54913d398fc483b6c18b60f3a929cc312c1e31393990ec83324587131398fcd82b6a42730ef1051882b6c1db61f9b062d830ec170e0889067683ad258732fd906b982eac1bd6094305c98274c17a60a8c97ecc5fcc2f16094b041587fac1eaa0b551e688278416460d51120c825641d0a0b6890ecc2b1419923c51058583c2c1ce60d7307458332c3f9617eb048d83d5479a208a30449827841ee208f1130c82f0c135224590bdc82ae419dd3d5984518878419253559873983a2c13513959860083bc468b21f9b056d828c418621f910568823441112225986a0838ec1cb60a5a9a2ccc4641de124598fff831ac12d61feb050d8346c79a208930ff683d343fc52b99840083674172620190514838a412ce0b3705478273c3f9e0881052e8a12419262919158c8a264114617eb07398392c14b20b851aa84a266172609d304a982e1414b20e4b138cc39cc13d60942958cc326c15360e7306b985fac2fe6094b1e6889062523317c3130c4c466187608bb04448247415a20f48930cc231419923c510785835cc2fe6094b06a88c40248330af1072c8296418920d50900cc200415e20d9d10a4889a415020b11078882b9c10ae0e0118448270c2f3a26e9048d839cc1c960e5907348fda24dd30d9d05c98224c19260e7d0571839641c96094b0739835cc45920a9b11c84fda61726091b068d82c6c1ce60d7307b98392c16960c9b04c582b2c10360959045182e14168a0e8504a983ce413a609a9075c83b9a44d30af1161482d845c52224916948ba441be209b704e1823144b52091b058d839cc1ee60bf306258392c103635b092d4c36743ffe089306498378c1cfa0ae3053e8c2a41ce60bf30725838ac1e560e6b06ac82f542fda295106a84c2a61726)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd1b06b982b2c6d870ab105dc49b0e2f260aa70bd3885f265870b9305858222c15160e7307b982bcc12360f4b04cd8324c11260f3913a1c2d8c6d793b4386ce82e4c13060d8305e28a9225a873f9d050e8b8d24a871f9b1a2c4e50e178a324294a1c36741726088b054583dcc15e60f6b04cd8a90e64220cdc9921c2e4c730622830fc98b60c103e0b6f14c489e0a60870d9d06498224c11c60ae3066e49e0e1b3a091b06498224c11c60ae31a444b60e1b0a09e31a408c6f273072b2d048f827bc2fd61feb0739835cc76060acb0482822c41571228394c48246c19260d6305c98ece412a52883847182f8c19b920838400836741252277c9b81c2bb41c652703840e82a7276070af105858272c793a0c089e81ce4045a073a2106004d40e2f261ffb04d38f1f41d4931038fbd82bec44053e038569825141d493603963e82e4a4c070b930be98374c7dc932039fc083a72440708b904bc4f00e7ffa0c009601cf14411e20b0b159e82ae250070b9307258326c5a793ffd8618828c41ea22d8c93fecdf9415453bfd85ce830ec14760e3b0fcd8316c1cb60dbb06bd833ec3ef60c27050c822e417520a9904bc820f419fa0ad8917ec2e7417760c271a264d3f611a22d8c927ec30041862255d187ec3d441a8120fd8522833441d4a28dd061849df6131e0ce30558892f266fb0b93058582a2c1ce60af3048d8266c52fb0c9312e88224a42fb0eb305694f9f618760d3b0fcd82d6c1b8e0da7113e4c9f61dc60952913ecfeb42f253c7d878282b4a58fb17eb048d83a8c13a60c92943ec5fac1d45307d84d38d2b47a413fbd86d4835025f7b0ef10bcd8296c3f360e5b05fd8f4847b7b178907524b6f61d460c930449834cc472129bd879d87e22637b0b9304e58326c10f236bd84f18254a4d7b0da9050c4eaf61de209db071d899b2457b0b63199e8a2f4192534bd870e83aca497b0c9306dc8a2f61a360d730565482f618020ef10618828c41ea20cd114d64acf61ce60cca999ec33e416c60d05075c4b4f64a7a09529a9ec33e4131d253d85e18a702727b0a5105184a4f61bb6204d04ce484f618021ff50618828c411a20b9106a04a8f617260e5306cb8303c4fba2b2c9a1ec36741b1a0d1305b28fb82607b081b1dee83dcc1dc623ac9beec7ef419b927dd96ae85faa77bb0b930bf58206c1ce60f73064d82c6c666925dd86ce829cc19e60e73057987f2c2fd60ceb05aa83a8c1c7a0cdc996ec31f41ad122dd86718324a79bb1f790bf18224a69bb0c3104ec8e3764a420ada946ec201c12b60dda906ec25241d393f5d85ce82b543efa0dd493aec338c11e60f1b06494cd76105a0cbe91aecb4a475213d5d848d8b5761ce60b0b1ca0495762f220a309caec5e4c18760a3b0fcd8316c17f60dc706fd83a941d3a0ab306a2489761de2179b052d87e6c1cb60adb071d828c410a208889fcec3bc42f260a5b171a8396c183a0e3b04d38f484695a08889acec200415c2391c9ccec219c127208e698cec3c1c190e0a870fcd8396c12b60827055385f1c194e221c9e4ec2ec4130a1fb89a4ec3a6c42d9249d853982dcc19e60e7307b982bcc2fd60e9b0675885b46cc12b1d85ce8356c523a0b5b07818240c144e083c9c8ec3d842f01291d8bcd8296c5c6a1f9b072d83c9c134e2fad1e904a8761bae0a390bd748876173a0dad04ce83a745f5a381d848183c0c1079301d8579833ac19b93fed875282fec100e1f9b04ad8b6b41bb60a3091f6c200419aa08d510f683d94162a228094f6c38f410fa0cdc90f6c367419aa08d505b28345419b93aed86ce8300c3ffa0cdc9176c7fcc18160e7305798326c1836336c9476c3004173a0d290594828625edb2b490fe54ddb6103a0e7093b6c9b041d353b6d9bf282c2a56db0e5b06134cdb642da0ea291b6c396c134d3d6d870e82a725adb09a7056985f1c5d69396d87258326c4202095290b6c2e4c1b663d409736c39cc1735366d848a85e024cdb08890668830c254db0c51065a4c9b67e020ad51e36c396c190d2c6d8796881b419c20b6117488b4a44669206d94c687eba7f5b2361074e4beb62f260d9304c9830cc11660ad299d6c3dcc475b0b1b04494f6b6715a0d4096d6c30041de2179b061d8a6b61a820b910444486b611a20c309f56c3bc41c760abb173082222755b0d3906184aab62f261f89054e8221444c12cad8ff282082695b0aed0569492b61da217ae9c56c3bc42f360a5b0fcd8396c15b62e009b96c23b415a5272d84008efe412b12b2d86ce82e4c13060d8304514b4b61b3a1fff0bce8b934685a0e3d14f2834f419260b1b07b9832ac103608a306e485f0c19ca0df49a16c2004599a203504e88804412360d1b078d8226c1ce60d73047982bcc14e60bf305c58392c15560bab04258342c2f0228551e6682da44e8a0b710bd8824341ec60d8c9e66c2aa410312ccd8400828046ef2266517a64a3361d46081b07b982c6c40212f4d87b18324c5faa091b068d83c6c1ce60d7304798392c1316084b1ac6833c4156234c107544b936649a0d9d071e8a79413ea33049926c9a1453a9224d85fa82a7a789b0c27041e4b13652c20ea29a26c2c645bc2384d8641820f2509b0ead06f282b52409b095b0fe34fe3619da2f6097c6c3004154e09a70fcd8396c15b60a5b05188b6363f220d409ac6c200411420d2118804a63610020af106ce82e4c1b9208c5056283b24199226b5147a8260416220f1106cb83804160225511a868ec342f3a0a3d0621888d2761b0b93100a839cc12360c9304e98b0526a1b2bd11306880541ce617eb048d8228c19260d63120a498361b3a0b930fff85e744a6217c31b42839cc17960c9b04a9888c4192628b5068d82c6c1e360d7307b9823cc13160bab0575832ac1036084b051583a8c45ea34f506ce87ffc186a0b3d06fa820646de122f58678822343ffe34f594ea829b41be938f58581820f251eb0d9d1e2882c2c1e16088b064582a2c1ce60d7307b9823cc15e60e0b0fc585fac123617f3050585e2c12960f6b05258266c1126) (ReplayFast.packedGroup 6 0x3ebb8fcd836ec51d936bb9f358c8ec1da60d0505b18324c1a360d73056589e2c61760ae714244c2ee18020b9d0bc983b4418620adb06ed87e6c12b6097b074385e1c154e17a7040387f1c64023ada909dc371c3f8e1f9b04ad830ec1bb620bc951dcdf441c5d323b84da890ec15ce09b71a1dca12445b9243b860082e742f260ed1061882b6c1db609db06ed87e6c18b60e5b04ad830ec12f60e870bc382a9c2f4e0ba705638201c3f8e3201116d8eb6e15a6225b06328d06a45b7080107788367454363d9b054e82674160209ed048e8207411120f17044283a94150a1f8506f385ec479ba17e3048d839cc13960bcb0435829e4199a097d07868225414aa0bac912dc3bc42f260ad3070e839141c46341b054e89b0c1d4a0dd91e0889bac65a61fd5073c85e2472b13d9b840082bc41de22a1b054e827b4123a081d044483224110a0ea5054287e1441360d31059887edc13ee3cdd0bf18246c41c20c78904dc2e4c723608e306498246c1ce60c9b05cd8254c6a3621eb07994d46e1dc609e3070f4e46e61d6281b073985fac123608a306498210c1cc6381a950dc3bc42f260aed0519883f41111341b870e8388c1ae9381b84428dc0a50370af106ce82e4c2f260b0b06b58326c17360c09066e8254c2f0a0933057183ccc15a609ed057682a7243d730eb04718e1225dd70bad04d88aab24dd70c0105ce82ca41e520e8f0768830c471ba0ed89275c276c757a0c5105184c3ae1b3a0b9316b58254c19360e9b073983dcc12360f6b1bee8224a5ad70d9d05c982b0c1a660cdd1e198224a42d7097107304f9ae10b2235d17d54d9ae10020af106ce82e4c16220f111255839cc12360c930471890544dd20cdd12b88c0525f570c0105ce85fa443561fa504328305c1aee2c6d066f8c9b4195a0ddf18d5ccdf478a121ab840082bc463960a81058883c441ace0e0105808a6345e562df31255c2e4c1c960c9b04a982f0c170a09589795c2e4c2f261f93076982d8c1926091b068d82c6c1e360e7306b983dcc11e60d6b064d82eac103609f31160837841aaa35d31dd98c80415a60e1d054e831b465c1302b85d4820f240570d9d1be585e7469a137cb920a88b741a360b1b1565835cc1ee60deb040d82a8c114608f504a14c72e136a238b052a8b52c58162415116e8ab2e15e20d9d05c98246c1ce60bf306258392c1ad60c9b05cd8337412a60b85057183ccc1e3220151396829241aa12d4b857882e4c3ffe1f93068282d8c1926091b068d82c6c1ce60d7307b982c2c1ad60c9b05658366c1956081b1460837d41c861fd307368d1444f1708010578824c4166209b891c5c200415e2268b049882cc4158a2e8b05b18862e192628bd04dc4ba2e59c6368b8671826e24d172a8b17998353a551735d31900886cc7766217312f98bccc5816241516f98367417261fff06b58326c17360cdd04a98cd2471920b85182182b8c5d020d1b058d83ccc1ae60f7304f682eac19560a9d06fa831b4146a2ae09605c2e4c3ffe08e306498246c16360e7307b98326c1956081b04a98ba0417860df505218228a5be70e73048d88b724be70af105c985e4c3ffe1f9307698341416c622bd05698324c1c3a091b068d82c6c153a0e7306b983dcc18da0b4b06b58326c1b360cab040d87f4c1e7228c10621894e41c860e851d86837d410922bf890b9c200411520a19058c8b78418d23133061e8b6cc16c63ab306498280412360e7305f98312c1c960d6b078c8b50448313bb38fe38b2cc12b608d11ed9c376c18612db384008a6341182178106108d564446521b385dd8bf4c1cb60ad104ed830c275670b6306498346c1ae6098b04d44b2ce1b8e1fc70fcd8256c1bb60c31051882b445b592f3397488a6326e670d89149e828c276670cf916194acce173a0a19068c82af462660c1316b08c40c1cb61fa69899c2e741a46083d05418209c3f360e269d19c30043f220c511ed6488ce72da0b929e19cc3841ad52c3386ce82e4c13060d8304df85ecc14060ce31eac4bf4e1de20dbb05dd87e6c1cb6179b061d8276c427a08889ae9c3bc4154e09a706d387e6c1cb60b5b056d8296c1a763ad38618884f44c0132d3876885e4c5aa60c31040e82b6c1bb61f9b04ad85e1c154e17a70fe382dd464020ad3074e82b341c8a0eb296a9c5e4c1da20c31056d87e6c164e0aa70bd38284c64020ad307228d2f254a71f851e294c94e16c60bb89129c358c1b193c538768823a41bb2097b06bd87e6c18b60adb042d8b40c1861379386ce8342c62a20af30fde8226c11253d9384008367417262f6315098205c12ee0c3f064082574118a0ac505e2837241d920cc91e2882c2c1e16088b0545839cc1ae60f7305798246c2f160f4b04cd8324c1126251304f18254c16c60cee9289c33bc1ed20f3916018a3d242273c03076d8bd8418b60ced06288a6f2542725e306498246c1a360e7306b982c2c159637e305628f1446d860ee697f1c24341b1937e3840082bc412620b3118b14cf8e4eda095291f1c367417260d6b064d8a90a4bc70ce307738f38c176e09ef06ce8f14416160e73048d8224c1cfa09e314a14f38e1df20b6e9671c2e4c19960acb0739835cc1ad60c9b068d8f48a5ec7080105788858c1b020b3106078a58c176e0ef90fdb8b60c6146398094b1c8af4176d3163925e82eda42c7080105788888c13020d9705f888c8c1dce30a3143182d8c1a0a31c29231c231416e20a789431c367417261fff04a98278c1b0a0893048d8346c16360e7306b983dcc13960e6b06b582e6c1596081b053c85ec4158a0bc505b882ee411c60cdd056189b941e660aa306da82fb251470bed07994c28e1b3a0c9b074d839cc1ee6091b07b58324c510608929191c3be41bcd3d2398218254a5a470c9313a18224a4a470c9304498d88c12a60d3305718c8c41145362386ce82e4c13a609631bee8228a44470d9d05c983be472863b4314e182dbc19de0b3905a583d2c11960e7307b9823cc12360e9b04758324c11260be304f18a90a538732c31e284c70e1926))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbd306498346c1ae60bab04c6499be1de20d9d0bc989cbc180a0a05070285f9c14be0ea50bd985fec18b60a7b1b978eebc2f3a32ae9dd7c2e4c5c1e1f9315578a3341b3a084319338290c147a0d9f0649824bc728e179917878294413ad2aaf925383672655f0b931b978d29c3f2630fb04218390c1b3e092f0bcc829444e8e09d69b97c33e411dd272f840082bc41b3a260f068882c4411220c1706cb82e5c18ae0b010bd98db3c2f3a2c2f07518206c1ee60b1b12678bb84694d2c2f981783b846cae23571fa383742605f0b9304338933c694e1f9307698390c13a63603068b8324c1ce60a0d058d835ac19360f73040d8a30461760ae69b67c3674619e38cf066e835ac1ce617eb05518fc3c499f0cf907734e33e64ce0b6518aa4c33e1b3a2a4f075185fac10360e7307b982f2c1e560d6b061582c6c19ba0af905c98a7945c1e089305aa834cc1dc60b330bda83252549f084307708219c6f1e0a43068b8239c141a0a51051882b6c3f360aa716c74de3e1b3a0cdd06b5839cc2fd60aa3057c8fc3a5b1f0c010bc9830f414860d1704738294414620edb062d829ec140e0b87057c8b83c12660ad3047683c14474e0eb50fcc87f0410293f0f9b018c3aa5e1f0d9d1d608358412e60b730679897747aba0d7307b982bcc2f960e9b06758fb1c19b93e0f87218254a5c1f3d2718534d83e1d3609529307ca83c741f3b3304f74a83e10020d9d05c985ecc512e2b57107b8326c1d360e7307b987f2c1b5609eb0bf58246c16e60eab07b582a8c45ee0cdd1e93838f4147a1f7905aa8344c12422767069985e046f8e0f411a1e48bde1b3a0b930bce821f43f7a0d1304e98c59c128520f786ce8c0dc2f3a2e771b3b83674172621770fde82b0c12a609d306898246c1ce60a731f3b485de72ce3e779d6082b5a5cef34b71b3bc200415e20d9d05c9833e4694e360316948980c3f2609d307398d67477ba0c93058582d2c13960aa3068d83c6c10fa0c7d0fde835cc11e6098b0565828ac16aa0cc10bc0826a41442333d192983ce41d620a7904c283022696f3a3704e182a8c2fd61feb040d839cc1ae60f7306258392c1bd60b1b06ce82e4c1e32213704e98250c5006097d18b3484de1b3a0d130649839f41e8a0a589d1bc2e4c506e0ac304a983b4c3fea17ef06f78c2ec135d28379cb38ba42606f080106ce88b5c7f4e3967055185fac3fd6081b0739835cc1ee60aab06b582eac16360cdd071e828f416aa0d13049089d9c2f020f4106c648b5e1b3a0b931fab8310c147a095306998c8a41a2520d79dd9826727eaf0d9d066e833ac15e60cf317484ad5e64ce36571a2b48d5e1b3a0b93043e87ef4158608d504a9828ac13a608f3078d8344a6caf0c9b074d839cc1ee61fcb0bf583dac58af24c705514d15e1b3a0b9319cb823543f960a2b1fd3839cc11e60d6b078d8bf9c19b93397840083674632e0f15043e8fe9c72ce3665066a4c65e1b3a0cdd06b5839cc3f9617eb048d88fb415462c97057c8c3aa592f0b930fc98d80c3ef22226944bc367476ce0ea30bf587fac10360e7306b983dcc1c560aab0735835ac1dd60c9b05cd82cac17560a6b0575830ac16363217066a8d99c75c1321784008367417263de705aa83d9416ca1781066e8388457ce2fe7856187ef412a60d6306894af9e1afa0ae304e28c3ea7bcf080105788367417261fff072a824842f020b4107a08230464ca0cdd043e838541a2a0a7d0bea824341126093507468894c1e8a096d04a9827c45145276784a68243276cf0a7305b9839cc1ee617eb1a4e83a8a6acf1ff51dd983a7272cf0a731c3382dca62cf0e43073282d545c4e3fa69b33c2004589a3155078a8d99264cf0d9d0621838f4147a0cd519e38fe9a70cf0e7307b985fac1d3633a69fd3c7f2c18560e7307b98326c103633a790b682a8a474f0ef1051882b6c1db60ddb0fcd8316c12b60c3b055383cec170e1fc7075a82a74133a091d0bc68aab4111134a799a48a3ea494f0cdd187589ff41ad530a786ce82e4c12a636030739835ac47c60cdd06498878443013d2786ce8326c1d360e7307b985fac12360f6b151883a8a5c4f0d9d05c9821f415860b5517b68254a444f0d9d05c98df1c19ba0b6b07b5835cc1ee60a1b074d87f8c438d37c786ce8310c147a2c3506894cf1e17261fcb0515839cc11e60c9b078d8254c1a660d1290e3c8e441a253ec786ce82e4c2f3a0c43051e8325412a60ee306894f31e1d860dc31e238254a498f0d9d066a8a7b411a930c7866e82b0c12a53f4786058cf5415453747843e82a8a4e8f0d9d05c98f5744fba0c93075182a8c13a60a3d18754e51e12360b1b073983dcc1ad60c9b040d8ae1c15453a4785ce85e4c2f061f83076c4f11e1b3a0c9b074d839cc1ee617eb07b58d982408f0b9d0bc987e8c18c60c4c93c3c337415860aa295c3c367417260dc307618254c43020cdc92c3c396c177628ec94c3c841c12a5318796c082c62430f31391a2c4fa1e173a17930569838744d86082307118c082450f0adb06ed87e6c12b60c3b0fe38c80a510f08550511825d2410f0ef107448dcca5e0f0ef10bc982b6c1bb61f9b04ad830ec154e08071f01822224a0f0c010618895745ac931079b9682a72420f0e4307514f81e2f260ddb1f508256c14662b609503c3bc42f2635d31dd982b4c1c3a0a9d077683b1c138e1f9b062d830ec1db6360093fdc5e6c18763a0095fdc3004173a0adb04ed87e6c1cb6179b041382eec1a320b1905d4836a4107a0de906a04ebee14b60bbb068c82c6419d23fbc967dc2c64628a0a30927dc3694174a0b54947dcc3ac154530fb8bd98ef741d453f7b907e83a947fda080707a88256c7b65337b86e38e40442753d7b856d8ca045435357b85538369c3f360b5b056d8371c1a762b00973dc20041a0a0b63064983c4c1c0608030bf183ce4667a247b84dc82b041351287b86ce8deec1926089304718fb826f772bbb06ce49eee1b3a304315ddc200c2ffa0cdc91ddc2a9c134e0da70fcd8396c16b60adb052d834ec4179) (ReplayFast.packedGroup 6 0xf730fe585fac1ed63a9ebf30c399419a95e6186ce829cc16e60cf3073983dcc15e617eb048d83a6c19d60893395083372c4c30d9d05c985e74c0c20e730fe585fac12360c9304b1828f41a7a0f23066a8370c67c62e90b030c29cc5d2247a10615828ac1ee608f3040d83c6c48fd47a184008335411aa08e51b3652e8676ce0e4305c982dcc6f3e396707b982b0c6c1d4da186ce82e4c3f960c2b1fd3839cc1ee60d6b064d8206c1d460a4307218c31afd431fcb0615828ac1ce60f730479835ac1936081b078d8224cb94272a186ce82e4c3f7a0ae31f0783c8ab943247f066e5b28610020af10fff82a041d0209810488834441122080905338359c2fce0c17064b83a5c172e0c57070082c04178a4320a390c2944ab017b21870b8d7545abe0e5b04ed8eaf46d3e0a30a190c5fa4119251410bd983674c9827cc10fe69e0841c2e0cad078b8372415f20867181e8ffbc112635d505518246c1e36089b0661839cc11e60af305c58272c1ad60c9b04f98342c63820de105738a94c1bce17b106788cb7448c57821ab608372410ce7f011f0f82ab41e2e1ff522e085fac3fd6081b0739835cc1ee60d6b0595830acdb8253c1191090702a7830d9d066e8345416aa0e6520e05b7061b3a71c1066e8345462ce41c0a2e0c3a8c15466ec1057394704e3830a4320e054706482a0e4320e0c239c1a2e5ec19b0f8e4f2dd830ed106188d87c11cd56c186ce85de41dce3d93154f8324c16360f73040d83a8c127a7140be60d030414aa44c106e483cb4da820866b260c38e411cd44c186e48219c1a727f01286083cb44e5d50c18433834e455fd40c1870b91d0418e609f906e48219c1a7235d53e8051d06e6822bd4bda0c2e746f7e0c830bde83752e68309d1069c8d754165a6d41057c90202da83177907738aa7c7b260c93058d83dcc10360ea32f809c50675662b1ea8a0c2584f70217b32e208385c1c220867111087fcc10160c0b1176839cc1ee60af306b582fac19360b1b060d90a02b8830d2d30208888410ce2d030bcd8296c3f360e5b06e3838ec134e32012f00581063fe6080b060588bb41ce60f730579835ac18560c1b162b5ee063f9a17b332c082be45d7e0e170656838441e2e08671ff7888844dc20892aac0c3b4410616581857c8ac7c403e36030739835ac19365681070b832b41c220f1704338df7c4dc22220ab40c3674e5023fa705518235410360a7d19d65ca061b3a2357043e8b132850331c105518ae1c1b3a0b93057c9620419ba1fbd056190402b1030d9d05c985e74147a1fc3069982c4a810336bb07735fc064cfe3200af80c290c11ce399d068b8283414a20a31056d8376c3f36095b055387f1c64023f8d04ce5f4061b5a2a3f18ce8fcfc6e01750186008269c47760e5b060885f846ac969018bc883502920336bf074e5c4061d0e17870fea835d28203095304e982c4abc030ef10ffa938061d3a0e1d048e8edfc11114601877885e4c5a060be10bcd8216c14b6291d0fcd8316c1cb60aad056d8361c1b8e0d070fc3838ec134e33ff04448e484123a0ad1054e897fc11da0d350569839d410460c5499ffc33b418a20a9d055a821d4106125ff877882a7419da08891c9082b441a6a0d749b7fca4745a06208119cf4abfe673e0e5b184048bfe1d460aa3072189c7a69ff0bd707068337a71ff25df068c4a3fe178a3c511db682a8a7eff0ab106dc4bdfe15620d8c9bbfc33a415d221de9dbfcc1f42f252b7f8778838ec16f6088905228334413b1257f9a81829141111297f85858e9fc1ce60a43143e4b9fe1b863b9e9b3fce5741111267f8ffa8d74a74ff0d9d05858222c1ce60f730bf583dac4f0d247f86ce82e4c11260c93051e88f8c1a660f229bdfc3004173a0a5b05dd8321c184e083d1fae82c0c13aa179506fe835043f8209189f5fc271419e12ebf857c8aafa6d7f0ef1189f85e4a757f179506a04aafe53ca326718aa48afe17261fff046683d3416661fec9c5fc3654172a083d05f2835027e7f0e5b06138229c587d273f877885e4c104e0c270fcd8396c1b8e0e3b04d38f4841d3a313f8676823b456420888971fc20f417ca36ee931fc2e4c1ca62148951fc3004563a223f8bf0830441a812c3f85ce8bf7c783e0d9304ea837541dfa0dbd041e4bf7e703a0b9c9befc367411260c9306f188d4267bf0f1707738379c5bbf0ce30bf183c4a4bbf0c0105ce827a41dd221df908f820f27dbf080106ce82e4c1b4a0ba5058f830fc11be0b551fd387f2c18560a2b073983dcc11e60c9b040d83c6c5b79275f84a98390c16c628b499afcf57c1001235f87718c0527abf247b075c4b57e173a0bbb061388bf464be302a98afc20b46079215f8606828c27cbf365f0496832fa6cbf0c2d19ae4997e152a0bcc9d2fc22641db12a5f8bfa830da64bf0ae914404897e1b3a0b9306d182e8c1625245f857882e4c17f21ff91b4583dba7f3f092d05df4be7e125a09be9bcfc92741b39279f847e82de2773f0ded118f4ae7e547a0a3699cfc2eec184e259e9ecfc5e4c15660cb305ba4967e114e0b9d16c089bbc13260d1904fe820f26d3f08e704288219a753f2c5707514aa7e16c608e3158f48a7e15e20b9305fc87fe41ede0ce310c54a27e13b60e7b0ffd85f4413320f59075249c7e798e0b929d8fc320c71e92b1f9a538807a663f0c15056a48c7e15460f33173685faa6a3f0cf906f74947e15a63ebb05534a47e15da0bf51e904847e2f520d409f0fc29544cdd2e1f96c0834626c3f0adb15fd87e6c104e2d80990fc38347e01221f86068e4f2783f08a71bf78240c1325241f840082bc412620f311e774807e51de0b929ff7c378c1dc62e0e9bf7c2e74184e08a7041e8264c117a0e929ef7c2e74152a081d056a827541d3a0cbd06e3820f45ddf1f9b04134dbbe132a0d409377c2e74630e2d8105de8364a45df081d1ab34f3be172620ef1bc782be452de34a69477cb83c3f262aae9077c36741d4617eb0739835ac19ba236f067c82eda46df0d9d05c985e74694e1f93187d8a5be13a6)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd43045a531261de20dc70fe387e6c12b60c3b06ed820c418a2704984448291468b16049a64482eb2809309a73fc4c396ce6c15f89862883cd445a94f898628833b454da0831043a82a72f7130d411c8082b6ad7135ec10717893ac1cb60a5b05dd9f626184e318716c0980441a317589877885e4c1da20831056d8276c1bb61f9b072d8256c187609070bc382a9c2f4e0ac70fe3889f4175a081d054e96a2619da08ed044482b4c148a3c1117f08d162f9130aa711dd87e6c54754c89877885e4c1da2081d054e833b411da088905698291445ca0e231e088cb4afe1317b3131f57c2614620c3104688e8caee135b09057a922443f8a0bc5131f56c2610fe1fc52d7852c2618020d2304fc8b604630e0d193008837a414c2501104ba8387412454509857e83152f2130ef10bc98244c1e5a0f0d2e0485eb410da08cf066782f7c2efe08ff168192dc42f361fbf0fcd822bc180e0d87052882ad4196a0f43040a57026173a17933bf887f741d060b830bc187e0c172e0a0f06e7828fc2ffe2d03057c9abc414b617d9072d93382efe30af923f89c64487e147f18400836741b4a0ba5040b825dca7e30f5514c487f2a87e3537106ce82e4ce3e259f106c18365c181e087f057a8a3fab3e34b71057b8345cb5e171f1b3788b40c14b60e5b04d395bc418ae0b0f05ff96bc2ade33201217859bc61ace0f3705e796bc6178a6af19c248358c1ec630eb16a88b22285e30ef10bc985e6c10b60a5b28a887e6c18b60e5b06638371c19761f87071d8269c175a2703058e833b411da088905698251472420ad1069a83d241d9a0e74a5b8c2bd4d9424890a9b8c215c1a1e437194248897afae30a9d07788247411120c5104188aab410ea178d1536565c61c220e9eb4b8c38441a9d497185c98c28c50922d22b0b8c80ac16c63848bf38c20041b3a0ce306498246c1a360f1b044d839cc1ae608f3057982aac1936098b05d5827cc1a16547106d285e945efd5471ad58961c415ee0d171424561c610021fff057a95ac49d6251b114248244414ce0d670bf38305c192e0e9705cb8315c1c020b0104738d9ac3f920de1070882b9cf6420ef906f382ac47b263ebf04d485ec419ca2fe2b4d8c3014140a0e053ff0546c610020af1049883cc4131a0c3506c653ac61c2e08f7142455ac617261f930682829b488215ab1871c834e43fae0ef5046b54ac61a763e7d05ad8369c64015cb1a8a891e42d9630ef10bc9838ec2f8e2b810bd687eb41e3958b187688d372d1630dc904ab522c6c662213b1e019af447c0d40b1bb9883a8c14860e4305968ac7aee63081b07b982c6cb8614731863a8394417820ad4b598c3004173a0dd51c5f82752c6633c0310898821c5ec15d3185ce85e4c17b217d9041c950c41cde0aaf071b82e0c2f061f8304699938414a21fc9072d8857c14b60adb076d87e6c18b6097b053d85e64124a082505828ae8413b14231861887e841a815c3185968324c1ac60f63158f550c61de217932fe885eb43f5a60312968822741e4a43d0b018c2a94164a43d1078e57f46efa20b2527688ae02efa30b9d36e8937441cb60b0306418f132d7a30ced04ce52f46103a265eb9e8c5f1c134e3201113e50f46e72217c6bee8c396c190e7350b6e8c269cdda14dd1b2a89454464020aa704d387e6c1cb60f07061390942e3a30ad507838321c3f360e5b05539bb4664027f90a768c30ec9aa20e3aab68c39cc1ad637baa368c222cc1a233c0ad68c5e4c189e0ccf05178947aa5a30ef10bc985eb43f5a0ccf0fbf833fc3f7e0c9d04068371c2f8e1f9b072d85e6c104e0c87392858346442237baa068c5e6c14b61f9b072d8371c1c762f80aba8c9e041d3967518bc387e1c3f360c5b06e383a9c44f9735186139c942a6a3327d078958d461e4a435186528c804154e09a726a8c7e6c1cb60f0731c859546101a273f3fc8945441cb60c8721285c54687225151852d8b8d41cb60e3b04d38dafc7a414e5185ce835b415ca0ad51fae82a54107a0b0d045e82132e4a30b9d21c88ec7c84a30c0105ce8375413aa0ee504f295146757e083cb228c3bc414b62e35072d824741c766d91148f82222c0a30e5b2028c296c87217f91871d85f1c134e49011e905de463fea20d6abc8c2be414063edea3c8c88fc18017b9185fa9964487224d9139c8c396ca7230c8731c8ded0445f94391860087f8414220d40b6c8cb5b42f254d918be38bad4d3215591858282222cb230a5b171a8396c1c3a69919dbf8f18293230e3b36705c64610020d9d06148820a8323080106ce92a441b4a0b1f066a87f2c1ce60c9b10b682f1415f23edea548c20041b3a4891061485e3cf822353d10415b2462f360a5b0fcd8396c1b8e0e3b2f005e2464a0e0c3105688897291234111043b82f14fa2217b3218882be4fcc20d9d0fe5830ac14560e7307b9823cc1ad6081b078d8337449920aa2a188c259479a97d1186ce85ecc5d220af90539833cc1ce60af30bf58246c19d60ea305518224c148637dca088dd0443f8a0bc506ce8907c2f3a0a43075185fac10360e7307b9835ac16360af9170789eec176d7c1190b68326c1ce61fcb3f305d046a6c241e10bd99a0428823275f05c95e0461b5217910fcc5a0465d224ba107629f782a0232ad5073a580461802377f05ce5ff86175e5fe18497830043fea0ed1061882b6c1db61f9b062d85e6c12f60a7b066c9478419d20d40bef0cba4419c20a7305b9979841ce60f7304b2989841be60d2b049585f54bac151e186d485e44133141e1b47085f141d8a6560b770cdad415b54ee1877885e6c10b60a5b0fcd8316c1cb60adb0fc3838ec130e08310fea821446836257eb670c5f1cbc014ce1873799384155d54e1987e85f42c9c30e7b15bf82c1410a21798b470c20041b3a4ba125b0885b419360e9b073983dcc3f960f6b066a8235412ca0d65066e83c542f014b61a6d09f982e6c30a5b168154d8610724ba11d6087f14f2c15d6185788290c71023221054483642cac37e613f5083672f2c3394105858222c1ce6) (ReplayFast.packedGroup 6 0xef1061d8241c1d0e1787044487f54123a0a45073a95664db7172f9860083bc42f260b1d2fbc87e6c18760907074385e1c154e71010fea8d06c14460e75056982e8418aa0aed07669c122bef30c0107788336c15b60831076082e241ca27d7904d08b40c14b64ee1072d830947d597d798600835049dc20ef9060f925c415dd657986008eecc4cfe42b9058e9aae4ab720d41373c87e6c15b6255d05975b9e61de20b9d0bc98348c187617bb048383a1c2f0e0827069387f54b77208ad3ddc830c4e2020e75076d82bf41d9a0acd062d829ecff722a0704448d1641aa60a4504915fee61de2179305c482bb42f120ad306598fa1c165d7bb98768904e2b7730ef136dc82b4411120f6d109e82eb413b60e5b05635b6e6173a71012284839d2ab730c010bc98234418620adb04ed87e6c1cb60e870bc39c404158e1fd5073a87e5418c20bad05b683db415a60cb31a2c5aae61de2179b1c5687e6c171227d0a15cc5e4c153a081d070e8247415a60ed3319c904e418020ef105ce83b4418620adb076d87e6c18b6179b061d83a1c2f0e082705d38350411121fd5144383224107a0c3d1c8d58ce618020ef10fc0904e41da20c31056d83b6c13b61f9b062d8396c18762dad079d82b1c5dd60888a09cc21bcc2e20aeeaf1cd7c641de217933fec82584a8720bad040e97c247766267f056d82a743f3608ed0676830ecd8730ad3044482514d8315439866382b1c3f360e5b04ed9a0e618620a310fc883144c0730c0113fd83bc2ffb37329060083b44eb121f91062882944bbb26dd92d6482eb41a82081d0fca82a741a6a2d03280857766d6923bb2b6ecc30041de20cc7056387e6c1cb6179b061d85eec12f624eb06a08222411320da13da457b661ada6ed9a6e492d641da26ad9041887e44b6926b49054e5ab6618020ef105ce85e4c15b60edb06ed87e6c18b6095b061d8209c154e0f3b05c382e9c3f8e0a9d048e8387411120ad3044283144555a496904d887e34107a0d411fb08288c17d25968a5acc30041de20b9d0bc997c247766267f056d83b6c153a1f9b062d824741c3a0c3b0bdd825ec104e0f3b05c382e9c15a60889044283144555a23a724b4826c41186083d06a08db9411320a23046882fa41db17c59a22c9516487920e4f044f96162a8b30f37063b9616288b30a0f051f90f22b0b37f1904b082d8419c2569932cc8269416ee0bdf059f85ecc1a725791057a82b7c7766267f2f8482b6c13b61f9b072d830ec2f0e17a7056397c64c09236e4aaccc3b3468b16599840085e0414e60b730679839cc1ee60af3048d83a6c19d6216d06ce8b4a4db920c92ab4cc20041b020e3106bb82fdc161e1fc5069c92dc415ee689904fb8eecc4cfe5f09056d87e6c187617870bd39322440316899872697c2413b60e5b05639bc6417597f19a6f494862be3308ad378cc35b418020ef105ce85e4c9b922d031dd9886cc4cfe5f09054e82b6c1db6091d070e87e6c18b60ad3046d85f6c18760827079d826ec170e0ba704448221418a22aad11d3925a4136208c3041e8350410d2085516f0837a411a20ef910b55486610020d9d21e483694174a53f0b60cc30041de20b9d0bc98eecc4cfe5f09040e82b6c1db60a9d0fcd8316c11da0ced0bcd830ec2f0e08270bd38d1641eb60bdb0569822241b620c7107248f04474660d41041e85ea459594de9840082bc41b3a0d810498834c43f8a3ebf07058342c6f260e730579835ac11363010b774c2f84e4d27e68bb74c2bd4912156e98600886cc7766267f2f8482b6c1db609db06ed90aa43f360c5b072d8256c2f3617db061d85dec11f609fb0bc38209c1a4e0b270bd383cec1df608a70403989a41a8208d133b455da611d24b68b3b4c3bc4e6d24b090628834d445a94b698fc2825e2e6d30c0105ce9e5a45b02318706f483ba410c20a61041e97aa47b3e5168bcb4c27e45c3d59698bdd825ec74bd49699c088350c1d695169870982ef415254169842882cbafcd30b9d1681820442f360a5b06ad87e6c1cb60b5b056d8301c1b0e66a8b934c371c7a062cb2b134c3004173a17930fc087e44eb525fa9075297aa49d520e71056882474153a08ed05698f044107a3de118c357ea618020ef105ce85e4c108a0c450444839c415a60ced155685f041172213904198350c107a081313cf82a4aeb530ef106b897aa4104a51a904448bc1c123a08ed054e546a61de20a0906768f5b41a895ea987528d1649d530ef1067682624555966a9871d8289c5b02460131548e4849f120ebd040a58aa6bf120ef0a154c3b44a95224eb10d98396c14b67d88aa54cb40c10226b492d645e2a61a7209f91b7f8b604184e0a27072d82d6c7e020d5b16815bca6194a32013770820c2ae530a6104ea59ca611ea22fea394d404415b61fd50fcd83a1a96530c5114505cca6531a086ea994c3004173a179307089b0a466f624eb05698396c11da0a5b05dd8309c153a0d411e0183d4419d20adb076d87e6c18b617bb04bd82e1ce4520899066c830941a32325f1c265c8a614a22d5f046183094156a1fb506ec5b0a61c8a0c0105ce8384449d60e5b052d8309c1a823c0307a8833a415b60edb0fcd8316c2f76097b053d833641bb2089906118b57c14a2083d071283d0c17521f98a1e4c7f14d5e17dc9876898722bb932d032f845b72660920cdca6e4c5e6c14b61f9b072d82b6c16760d8706e3838ec134e7d70a8e4c2bd4832161c9b3649b744cea24c49072d839d41076091d1bb659b261de2099d1f3e95d42b5930ef10bc985e6c14b61f9b072d82b6c1c761fbb04d3820c48e420c51044c8222456fe091d07118c41a91930ef104ce8f3941b8e1fc70fcd8256c18760ddb3ba4c30c414620b511de851d2613f26b88bda4c291419b15b49862890d22d6930c0106e3931243f3609a11c6050d2618020ef1048e83874ca92088906d088962ca930ef105ce85e4c14a20c510444830ec14760e3b049d834ec3f360c5b072d8256c16b60d8706bd8309c10f60da7044c82b4c1db21fb50511820f42fca)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x61d5860082e74df2a7ad50fd282194edab34ff066f834e41c22326cbd6ad79542ef20d2528aa83834c5a952d5855888a7ac5ab6455190f8d5ec1cb60a5b064399d54a9ab0c01077885e4cef223567048e8387415a60aed0444830ec3f360cdb056d828c418622507239859d5618024a25242a92322b6ab0dd504ea98d543f8217bd2a2858d5618027555070c829841a816d5586009c5541739755585ce925541baa09d5070c82f941bfa083ca4aacec7c17397155874a8b8faa2ab0a9f0bd99f95282ab7f8924c85f95668760aeeaf2ac2be4178a7654a72ac7fd4a4a97655afca9fe54153e09bf0bd9834e43fea6255209c9495610b24454b12ac25845a067329052d8396cd3223c6107228bef2c8ab6c9123c8511561da230bb3bc88f5ec18614855867682cd43f222f61211882b52ff2b0e0d2dca57e563fea78a8b7cac367417260da305d18294c2f662849068956e561a720e1139c88fc02e72b0b93052a9865414a60857068793652db2b0a0d36e853656840a08f905f755656141a5151245851656141a0a512512566561a360d7304c582b2c66be0beeb0cad7a54178a3a0ebf4accdece2c95e958fff9e2541d2e1ff70fcf82f148d2b17b32d4a5ea5661d62450ad4ac2be4d5e16a95852d92a5617760c272e4a54a5618020f51046c89af41a815c95868c9804416314c9587788296c44ba0e5b05048eaf2f12b1fc90ffa97054842a55c53b7483b7c14fe0af705a78367c18fe1fbf04cf82c5cb62a17793b8456c562fd20d39048990c52e62b0ef104ed838ec75a543158bd991594f22a0a1f0777833e44cfe3201308a94452f22b1f79133f8c8041dde0bc5288adf9c47c3d6115877885e4c2fb20c6f079787e1411d23f7b078282c1477fa0ad31d5e822241cb60d1d05dd8acca842b0a673b7483bdab82b0835057c99052982b0cf90bdb5d056180217a11cb05905615e265e504888202414ce0d670bf38305c192e0b97062b9af9417b217d905738239c1da20a513794952a4d2c96be5a6f29f794e70a09b3065292f14ebc97de5a8a89dc945a0675e4a6f2c2584c34975e5865298294640165e587789cb94caca0e3107048242414ee090f044797b9413665af0af72c5eccb5ca0d39357885f641b6e0eb705289ab92b5cb0bc533a25ab961da258e504185cb9618020ef106208290419220a910748826441a120b090fcb8395c1a7240e4ac72c2b6c1bb61f9b04ad82a9c3f8e227ca072c20c415b60edb0fcd8316c2f0e08270553829ec170e0ce705ce85e4cdaca0ad33ab2820f41c3a082306ba5b59611da08c3055a5d5961e860ba905cc59596178a5e64a2b2c25849789796587789a6c42f256965b3e291d24e2cb54393e4497c24640248c53364579961de217932e3285eb43f5a0bf7066785e7c2fbe7c65054e8371c3f36179b168194712f8cb09b335785719618020af1077882e4c9d4a0df905fc85fe43ff20805043b8213c1e3e0c5f06af85fc418a661a504b09c69413660a2506528c804154e0ea704d38369ce88a1f9b062d8396c16b60ed1056d832ec14b60d3b041887e4418a20d411f3082222e34b674535128b40ac34b0d3933e29829464026745113e53a968e4a09b3065287ecc10e67ca4bd52c3bc4154e0da717c687e6c16b60adb069d9dd22f94b1793357883cdc18ee0d77050782c3c15a60aa704d387e6c1cb60adb052d97722c14b0aa706d387e6c16b60adb069d94f12ee4b5151069c8b40cc7894725ba1282584ce8a6325063b85ecce38a2e90b192c3004173a662505ce9d4943fba5624ba92c3004173a5625069482ca4145e09dd05ee9b7441cb60bbb04938348c1a7228ed070c827e415055625869c98f12cc4b08650632824fc117e5224b512d03441de14a2585188fe3491915225a59483bc4a5626751044482b44123a0e74ba12c3004173a17b339e299d14df8a08650632835dc127e08bf0420881b414727dc8b7e2ddf141e6e6af0bbe2c34e4978a63c4b3e2c371c3f8e1f9b04ad8376cd0714bc584089e422e78b0c77357854f1666ca0ef0b1e2c3bc4ef225f091ab3833b415b6091d193055716d9420af5068b5171617260c9304498df7c1ac6235eb8e2d0b14e58951c5860083bc42f2617ad0fd682a741a720dc70fe387e6c12b6179b06ed830c469fa0a30b962c367419e62d29180e50b161b3a0a730679839cc15e617eb048d833ac11260c931b11828f45f1148c5856d87e6c18760ef10bc997c64175a081d054e823b419da6c38b3a2c2bc41726738506fc82fe42ff21ff9040282f9c10ee0a770bc78213c163e0f1f0bcf8217c18be095f06af85fc418a60a9f23c285eccf88a2e910539833cc1a724b71073982bcc133e17eb048d833acc88a0c9306d783d8c62ca2064be22d4724133e7445051c99112e88b0daf169699e12c88b0ed12342830c4a872337b11dd893ac15b60e5b0fcd82c1c187617870bd39ea14ddb26048b3c2c9f9440c9478584d682ab41a724b7129c28267ae70b43853ec254e1613f26ee92b7450e162f667190bec2dfc241002520505408260414ce0d670bf38305c192e0b97042b8315cd9420e17057a8345c1a7217b32542825848d0a298d057351a161da254a8bd42c3bc42f260b1d2d4452a167766267f2a1c97c2415b60edb04ed87e6c18b60e5b061d85eec12f609070bc38209c2f4e0f3b050382e1c174e08a7100c9dc14135a5704bb82d7b64c0915705877885e4c1da25d05058e823b419da0ad304448251478222fe11cac5741618020ef105ce85e4c153a0e1d048e82b4c11120885062887e2492d2083d0511938141d6a17c1040a53816173a179304198230c1132596904ec823f413fa0c25054954816f80a0d0f2102c5ecc86e17c0584899f16411be08f7074f82afc1b7e17bf06a7833dc19be17b3069c978e4caf20961399483b44e5f20be1060083bc42f2659f90504917e43f36179b074385e1c154e2dad06a087f5468360ad3041882704110a3d38a2fcc2b6c82d20830acfcc3004bdf21f9b066d82b6c10620ec13ebc83942bdf3) (ReplayFast.packedGroup 6 0x515126e88396c190e0a4706a38309c3ffe09b534ba939441bea517506559e0d41e2d4f6dbdb68299cbada08672836925b2f6db436d07079feb4154a6cb1072d8296ce8e9436db6b6838c48ad95d6d8fe4972c2dadb506d3fd6535b6ff5a756d845297f42aadb0b2d3578595b656da4954a2b6c2cb414ce08b705bb9abc292db0d67060b93ab41eea0ef5068b9cf44a2a27dd0a736dea94cf8a69753e02889f28cdb0801127d83672b4db6a95072d8276ceee9726d852d8b40c9759626d849c87e6284db0e5b3658938d2b8db082706138289c3f360e5b05ad82b6c1c760d5b105e5a1b63f922d4323c85c1b6e2a2506d855298144d961406d8fe49fe52ff5b0b2d2d3a57eb6140656acb7d6c3004173a1fa5043285f7c127e0edf375a8337ad75b082d3ad652eb675f60c00b9d6c5e6c1ab61f9b05ad836ec144e45acb6d6c2fd49b5b43512c5a5d6b617260ce3173d94d428b5b0b9d192f8c0ac163169ad8bd98280c573d71ad87858322c1ae608f304a58292c71416ead867c833ba9d5b0d97042b9b282ad5b0f2d30ca59ab6173a179304d187e8c10c60c6305318315c161e082f06af82cfc17fe0edd05a9962b42f7e0a0304969ce52b15b0ef12ac69cd349a5a0f07064387e6c1cb617db061d82d1c13b617c735969023411120ca5106e5acb618020ef10504993342f4274150fe8832941712099ca696c3bc4e79a462d0504944b41a723701072d820ec118e64cca896c30043f020d391b808821c1cb60a5b07038351c91ea4bf4a316c3bc4845a0e4904a483a743f8e095b06ed8eab2845b0c0107788222418760a3b071d87e6c18b60e5b066d82b6c1d8e0dc70fed8296c1d3a099d3de687e0418c217a13a0a82b543fa2093932c65ef3618020e7106a082734e1e973cd8778826cc144a0f25065282be4b99a1f9b056d8301c1c8e0dc70618828c4e82a0e4937668222414760c5b0fed83d1cc9996ecd860083bc417120b91062883a24113a0d41247a8216c182a0c5b056a87f6c139a0e70ae66c5f6c11f60b47246691334c99b4bd10738513361802086104bc92f4412e148cd877882524ee9a0c710438835fc1a3e0e2d14248f372ee9b265f06bf835c41c5a576906b785f64c2e217eeb9a6c30041de20bfd332683c94194a594d050483924811a0c312d069aa34f711594db8a683c1c81ea0c86b8a6c3004b41a6a8d06a085e6c44ba1f9b075d836ec10d20b18b326c30041de2504d05049c13413aa0c61262687e6c15b60dc704ce82e2490994c4d8bed8b6b41ce209cd074e87f1c12b60ddb2426c34e41461704db7ba8321aa09b404d069c90232809b0c0107788375413aa0c6129c687e6c1b8e0e9d04a48273411120e7115b2828eaa71b0c01077885e6c18760d4104449e7d417823360aac6c34e48b19658d859a839428b1b618d0bcd87e6c15b60a311c56821441d5d618d860097fd413660a25079282be4ca1a408d2d4683504430e21acad46ce56485196a8d860082ff41baa0bc10fe08b3ea851b21870600830c414620bc106e082b54b11a0a4d12a18391ab11b34591dd9831d43f36089d076383bb2811b0c01077883c1c110e0c870fcd8316c1cb60c3b04a38271c13b617c70444830c41462603906a482f043f220dc1044e829341dd9650dac868321c1cb67314ac86c3004f81a0d412d06884f415b61f9b047d82d1c1af20d1f0bf7826542f9a0d7f0716925c2b41b0c0105fe827543f420a6106188c5141a317c0d860082e4414620adb04ed87e6c1cb608fb05dd835e41a3e0b2d3ffa82ff41baa1fc1058c5ffd692e217eeaffacdc041cb60bbb064397bd42f660af92cfa82cb4687617eea5fac30041a826df50618828c43f420c51198f5b7d61bb6095b0fe38267419da0c15181a5e7d6450e0ef0acfac300417fa0dd504ea8346416320a610fe083502bdeb1779337a85fbc2f660b2d1a1d59bd617fa0dd5053283be42f6637bb05968347c2fde0d6b047582ac419c60e730479836ac123609ab06c683c4c2fc6090ca47ac3db4408d70f5942682b5413ca0eeca07ac7e6c1cb6179b398a5bdd61cb60d391b805ddd61da223d5061859dd61dc62e7ea3bac390cb2e97b75877885e4c3ffe17ad0fd682dfc106e0abf070682272baeb22ef1f2f5b5d6643e0e5b052d925d2aaeb0f25190088db45abd79759c7f82c62b2eb0a6d11f05a5d6194a7f00a4bac321c6af654d4a8bac2e74103a0e9d06e385f1c3f360e5b062382d1c104e0c87068694ad2b4eb7eb504d983c94194a32010fd9821cc134e0e5b052d83724a8e97475a1c8826faa8eb5db5343a83cdc12ae63b5133f5a1d6178a45b523da9bed4af6a093739ca91e44177d6fb5851b9ce548f2209beabdacb40c1dae5a94a3dad4ed44cfe0a37057c899fc1dae6af0a9dac99fc126d63b584ab9ce548f2208f6aedac3004173a1fa5043282f5ce72a76d4a2dac3d5ce72a69712d685a6d61c1a22fd24aa83464c0220cd6a0dac2fd4cc697eb5a11a952d2bd6b2587385a5bad6101a71d0a75ac7f1417263941058582a2c52fe0e73057985fac13362986a95ad2f44d662177d1ef75f2d6109e0a9f39288267a996b0dc9051b5d2d617ea0d4eaa5ad12d41b920ed6a25ada2c415f25734ac5adc2d4d16b0e5b052d9acd2e16b1ffb0be38f4841d3a0ef10bc99a64478c20ab31ede55cd68e6a673586e4824da8e6b7535051b820e4fe116b35a1c894e42966b0c01052d82eec190e0c273da08350492aa5729048c5d4d6178a0d9d05c985ecc78a20b0b044582a2c1ce60f73057985fac12360f6b04cd8948a9c6b0ef1071d85f1c9c016635860082e743f4a0865056a8337a946b0c390fd75c8d61baa6d5504ea588d61b920f56a11ac2744e72a47d5079b8213c179e0c2f06a782be4b06978359cf091712b06b6971069c85ecc643e0e5b05dd8a3b41df20b8f24b88363a9fab221f052883b6c65820998a3eac2bc4c3aa1ff106bb8343c11ee0e0d0fe2977542ef25b94aeeac34e41c225b95190f8396c14b60bbb06438309c7b264955045498d5413a9)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1ff7056787f7c9c057243b821838c4116e0b7736219f2741ded6c43841a9510c1b920d56aa21c2744982a449d205885fa42f6e0b2d3f385c10e9f067afd26d683c94bd797f83852d99a0abf073f0132b69caf29f070c770fc795e0e113e54bcb3c1c7ffc14ce17e7074b9d574f5fa635136c193ab417fa72bd2ec1c3724ca056d83868b83bd4daea6502aac1c2f64114a0ca50fff838e411ce7e8307188399c18ee5ebd0ffb5fa0e3ffe7a8305b3822dc3f1e5ebd056759a0e190e0c2738815ea0e1a5e54bcad41c7ffce5060bf504075ca0e3ffe57030bec820e49a066f0334418a97a99070ce934805d20e18020b0504289e044a9c1788386ad91674e759688387068319c16ae0dd704338255c13ae0a37333e5bc0e3ffe1f9f070683b5aae071fff3d8182fd43f3d7b038fff83724da062a5ea581c326c1d360e7307b985fac1ed637bb33945b40e1c1a6502a681c7ffc13fe0e0d049b5940e16ae0dd704338255c126e0a372a5e5c40e92aa6abd06ea83494966a0be51bdf5b80e8e525a5ca701c2be4b3397603a3019f3f2ac070bd70fe49db528c074afd06e4987f4c8064c0304eb965c41c1a7dbd041a9b7f42f667802a601c5ecc8dfa6dfd3c015900e14be457d051b5e00e119208c504e28f144491246d11bdd83dd4d33a7fad04eb965c4173e0d3929c882a54103a0e5b04ed8261c108e0c310fea8254414ea0cc338d65b7f62ef20b25077c9c7f414be08ef0ff785ecc491237bb32ce5c7f68d7a0a37221e587f61de217930bd687eb4106e1fc90706976f49cfa089ca37ec2034e1397afd859282294d16a4fbca57ec2d7c11fe42fd05929adf285fb0dc923ae5f3f691fa0c9f0bef928d4cfba68fd15c0830ec3f360f0720da5a3f61b927b5ca47ed2df416be08ff04b7830e4b6fa4391052d8396c1c7609a715c08c804f6fb0bf5322856df6fafa6b7da35e99cd296fb77bd3a3e9e5f42efe457d265a5f5f6164a2b81071d8396c14b60c2724aa92a528afb1fc9235e5e5f61de21793333e85eb43f5a4c7d2b3e83724106e7b752ede939f61b8e767d977792552acfb0bf53018599f6887a0b2504528ae0418760e3b0fcd8396c1b760a5b061383724d36a5390a63ec30e414dd747da1c885e6c14b61f9b072d8371c134e0bf527de901f464024e34a03ec3bc42f2617ad0fd6962729f7b0aa536585def61de217930602828141c0a0baf061c94ef4b2e263bca9ded0ef4c77b0dc904eb50ef63f925fe0beded6a741b3d5dbd8708838341a72589d06e385f1c3f360e5b0bcd9aaf2d37b0b9d0bc985e0c3f060e6f2c58838dafd7b0e112d3657af6c8a24e35072d8321c184e4955391a51af61c1a0d392e4e9caf2d57b0c01365e82e72e57b0c0105ce838447e020e5b052d9b2f617760c87061396d52a97b449d325ec2be4f13944bda85e8329410e61fb334ae96f74b5a150bd848985eccd2ba0d4f359e96cf4fa7a0d3907ab91274ab3a6b1d05a756cf63f926234b59ec2f6410727d3d0fe483d5ac67b1ff5063350cf612267d3da5ee825848fba593d058f83c7cd2ba0a9f1126962d2b27b0801209e82e04149e695d3dc88253a827b0d9d2b1e83d741e7e695d3dc882efaac7b0d9d251e835741c7e695d3dc8826fa947b57dd3bae9c0f4f07a483d221e82b7cc87a515106e48b40c1bad643d850692272887b449d3fd65e0f61002098134ae8385a907b0dc9201e5c0f610020d8134ae823da807b4fdd040b8237c14064a5ca7eeda57482aa17d6abeedee44cfbb0dc92c8e51f761c9e695d2deec353c1c226234a5eed8f741c9e695d2aae58f76fbba0a4f32ae5f77610020d9d33ae9dd741b9272dd06d282e941a7e0dd7046f85ecc14060af907969eb742fb217af3d2e82b7c19de0af505aa89d7414557addbace834bc15ea4595056f5cb76d2ba0e170beb939541de217932eba9b2443fea49913bc8886cc4cfe3567048e83874846a0e5b056982ff4184e0aed05199e5d46cfd775d84d29a57419bd675d852a9cd728ebb406d049b5ed7618020b9d0fd282194dab9735d860082e74db5a1fa5043283724dabb0bd71a7f8c9b2eabb0835274e55576e96a5eb4b2aec20041702695d36d68253ad2bb0a55392e52576513e626d072d829ec17760c5b050c83b6c2ff617d1046c83a92ccbb320120249a5d2f4bb0a0d3f4a569761da21ff50618529761a5a51c8b92ec5ecc14065c5d057c83cb4e3215c5d86ce82e4ce0ba0da305d18294c10ae0d0f2ece824dc7f3e7394b82edbe74ff3a09d117cf9ce52ff3b0a37041c93672df3b0af9079696e741b920957043382f14d7395b9d84e897eb2d73b0af106e483b2419920ed720f683022fb3b09d13c4a576767f3e3d5d068953676d35a09bebacec3cb4af21559d877a93ad2cb3b0b2d24b85167616b60a2724aa56676893a556cb4cecf1441c5a0b0b07398246c1926089307718378c52854e9dbd4e9b2742fce0c77044f96a72f53b1f8f364e56a761de26c9d0784837e414be0b5f0bd99f276893a609cae4ec2ff4ff596c9dba4e82294a861749db24e94b44efa1649d8652950c2893b24891bdd5e2762f66556cac4ec2274154a0f1ca44ec37241bad709db8369d5b4efa1609db58e837e417ce0a77078f9feb4154a6cb1072d8296c190e0c273e5a5ac76d23a0c1706bb83ddc193e0e3f079f99474df5a663505528f1b4d961651d857c955b41072591d870882f5ad23b0af92f0e8215c1e1e0c2f05af9b5b49ad95e1dae0e85f9c18ee0e7706278297c943a1fc904eb820e4aad94a1daab682f642fb2083904eb965c4f2c95c1d8600917b417b217d9041c900741c820d5706db83adc3f920e110528955d4d5c9401d860082e74bbda515136e88396c17760c8706139c9441a520b2907948323c1eae697127ea8389414315ded855287f24d9620f57072d90144ba6145eda4f68359c1e6e0bcf2ab6527b69eda72ed07188383c8ad941ed86ce82c2c11160e7307b985fac12360f6b04498324c1ec636233d4a83372e5db4d6d06cb93ab41b9208670fe482cb4db2a) (ReplayFast.packedGroup 6 0x17d9247e565ce3ffe61730bef82dfc3efe5ed2b0b9c3004173a1fff233987e9410ca0c9f041f824fca1a54673bd69909cc14be0e5f07af9814cd2ba17d93bde509ce90e60e830bd99a5741b7e0e1107069a1cc1cde17d9224e9e84ad0e7085934de521ced2ba76c304df85efc178a7f92bfd9c3004173a1fff069482ca41ece0cb706278333c1d9e0bcf0be7828bcfaa6083907ab9a5741a9e697107068fc041cb60bbb070c82ff4165a5834b4d9c7ffcd6a60bd90bec820e4e5660f67065b8313c199e0ecf05e785f3c145e0f57225e838349567695d06a75cace173a17930fff9274c2fba0e8305c185e0c3f0608d3066987e5c121e0add06ee83bfc1c6e0e6f0557993843f920e5b052d82eec124e726d168182ff4c2660dbf07068cdec49fa0adb076d87e6c18b60c3b04bd829ecb2660a25049282b6418320d98ac99d08cc7ef609d9058288c045741613387788348c14aa5e950541828b418e6097f211996f4cc0661f9b19bd83a747ef60c3b050e9564284670ef1041282914a52a75d30fcd82b6c18f6748306cc8222418320a3b1d238316c1af56033877896f4c3f360c3b04bd8276415b20bd1066883064ab22495cade9c300415b60c7b05fd83a94bba60b99264182862bba70c0106d483a64a9c175d38778830ec12f608891d23821441832495ca4e9c7ffceda60a970bfb85f7c16fe5ed3867f987f4d2ba0abebb69c7ffce5a6083f061b9eb4ed2ba1fff3161838441d7d72d386009b34c12820d573e69da574ed860cf6b669c300489a60a41072b9670ac9a7695d048b5134e18020b9d3fa99a34e3f4a0865064f9434e117e5603052a9dd72fea7695d3ba983a7c9ea7091333a95dd4ea98656c33e7e59d4e2f7e17d70fe499974fa796b53bea990d4c1d06179707079224a86a7449d36495f54e179e54bcaea9c7ffc152e17f705bf833fccaa77e53064b82fdc119e0bdf0bbf823fcd926571312448ebb2fca708012b2982e04166e1fcf24495594e1b3a0b93322983d741b460ba3042b8343c1e7e7c532129da574177d7c53852a85eccec061fcd057c8a1241e25645384009a14c1502098124495a14e1b3a605306ae8303c91256053bfc9831dcaf057f93abc982954e07a695d05019724aaf27080105789a64c1b0209310698835dc12020f01047b9b24c2fd256d107798382cf3261fcd2a6183844bb0579939f5f837241bc16993a8c9826942f665662a8c9d064c11be54bca0c9d5c4cb52609b319008269c1cb60a5b057c90e44ab467b42ad49d2a4c3f9a7322a549d530c87220a5b072d838ec57027b7cae49dbab4b6256c93a5899ac4cf1260e310533822dc81257893b84982cdc1b9e4893b4ae95c4ae1277f1305cb8283c812717b334895fc4ed162671327568219c13ea57138bd99198ace27695d2d89837148cc55b138bd99138ad62709d1318952c4e1de20b0905b39208ac62717b30fff9144c1c620bf70ffb9a57411ee0e0d23095144e92260a67045b9a44e15f244e2a489c5e4c3ffe421304698373c1dfe561306df838346a3e7a12ab09c29541a5a7d9ca309c2be4f42772133e0982cdc1b9e4212b909c200415020b972109da5748cc57c13b609835dc89c56c13840082bc43ffe52e30fe69ce54c9c644e3069883cc418ee1ff7050782c3c1e020df122d187f2413ee08c518af9171492c64de905628246c1a3609610739835cc1796086b07358326c17360d9b30f1820d4136a0d9d0fff88afc1bea3747044a5878e15ee692323ba88afc73026023050a822541dc60ac30799826dc13da0a3907689b80aa5c71fff2271831dc3fee0a0f05879a574c9c661c32a615938ee07a44e38fff9e274134a0b77044f82f7c3fbe0a3f059f9227413a21fc932b1829543fea0f2d1f6f82bd415be0d390697939b414a2096136b18a634495a6f28b6b1c2584531a17af150e91a12cac708df07069168c13be0e2d37315258e11560cab073983dcc19360b1b14be82e4adcc70d3907089dc8cfc85566387bb824fc8cc70af939318325c119e177f2a5e5c98e1b3a1fff23d182d741b2e0a5f071f82ffc15fe09bf3b0187f34195a0e7f06e48f144146e0b0b3bd1839cc1df2091b04f78b77c123d77a38fe4834e41c226522a3d1c20041b3a6da30614824a412ce098f1e2882c2c1ce60ccb34115b68e3ffe65a3074b952f2ab471fcd3b915968e2fd259a2a2d1c32b4d0da54c2acd1c2004a97a17e7060b8315c1c020b01070b8372410ce1fc90706834e41c225f830fe6832b41e2e52a337919a28aa5470ef9077393c8c1bce0ab1078d8226c2f6208f30579827cc1a160de11f5f5a28e6f7637df078d823cc13e60de114c69c08c15cd6f23a89183b9a9e470ef919ef5dc8e10020d9d0fff9548c1b4a17a50fef832b4f44573238400836741b4a17a5067782ac419c60d8d14c4836aaaa47449d234a5948e17ea4cb506579248cf1216923847a99b0a92470adb3b3e8afeaa2470d6b07b5823ac1ce60f73047983a2c1996091b074d8232cd7597a2384ef833bc15620ce306c6836ac175617ab0fd5839cc1ae608f3057982d2c19360d1b06c583b2cd759682386718fdfa90471f973be15c08eb8da49553f5e5808e1726095305e18228c14862acaa7e1da5742fad77c3860087ffc18820a4104888399c3fce09970bcb8295c1cae45c30fe69a574122e0cad044b85ecc15f231aaa2e1d92f4107259c3863398cf4d2ba091707089550ac3870957368187f24d0da5a750716827daed870e112a6155b0e1c220d36b361c2e4cce524b0333ba87fac12a60d7306cd91dd2c5871fff077f837fc16fe7b43075f5330e13b60e3b105e5530e2f261fff3da18268c1ea60c57072b82c3c111e082f06af82cfc17fe0dff2ba1820e4a9795743869b838343f9266acbda1c7ffcb506434306fc87f9c14ee49430fcf50d0e3ffe5543052b83c3c16be494304ff5550e3ffe51430bcb8383c14be0aff24a1d8d4484da7f82a8a1c5eccab060bc52f215f90ebf060dd6af21d990c12220e6705b38285ca97966438fff99e0ce486))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0xe19053d82ba419d2083d06a094784f0220b5905a18b54aa3171fff074182e5c147e17ff077f94a2c2f8a0ec534ae836fc195a097f06f79448c5092287aa945db24cd2ba0dbf0656825fc2f6637bb057c9448c1bdd648ba6059a22c147e17ff29795a22ea1160bdf047f94bcaa1177f0b0727830bca5e57f0ba78582ddc1e1e52f2a785c7ffc8e1609ff0fef94bca8e176d0b2a8594c2c167e0dd7041c9954aa617430b04d194bca86176553041c824dcffe56d0b84e887f24ca16550b852b9ffcaca170c0105ce85fa41a7268d3040083674e5e6720b06d282e94113e0d3f059f8340418ba08df32a985f642f8a0ec528f985ebae417620b34ae83a7ac4176c0b0bbc8309484a670f2b605da5749ea54c0b8fff8244414ce0d67060b8325c1d2e0b97062b9954c1072086739799e0f2ffe7080106ce87ffca5e609a506d282e94142e0b7707278227c17be1fdf051f82cfc1a020c5d342982f642fb21fd9041c85f141d8a17af06eb87f24e5e608df28f9d07ccccba433ca0f9c3c9414060f2d1ec9826a413160d730415919b41eaa0af504b09565415bd72f3852a9db0aa5e70c0107789a6cc2ef20d25059283094ff6670f304a0824241c1e090f3e69955cc1aad70f387789bdcc161217970fcb91274ef856f73b2b999dcc1d065573071b59dcedae66b732ea9820e4106d6b73a9b982ffcaae60d36a9b9da14c10720bd727e19a5748ae56d738fff82bfc186e5573841c90d4acae709d12cb9515cefca6) (ReplayFast.packedGroup 3 0xaf9296a83dbaa5971fff324587f34a1960d67072783b3c179e0c2f3ea985f141d8a4ab3065683d3c893a31aaa865c3bc43ffe634b05848285c132e17970fcb8295cef8664d306568225c2f660af91bdd9448c13cd634b8fff9f92c16ee080f070783c3ca2960cad06fb85ecc15f20bc536498deeca24617b6a8a5da57419ed614b870683844e8957e4b86ce82e4c3ffe518b2e258268c1b460ba30bd18217413fe65530fec85f14198a0ec52cca83c4ab897644b040b9cc8a98970bc532a95d12e92467883127e5912ed2ba0bc52b895e12e92aa0e25077c83004173a6b8b264a836a417524cc3299483504107a0e5b0bca8381c190e0c15076a5ae2e18020b9d264a9330c49fa0e5b076d82eec18b6)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x82905b3822dc2f1e0acf06e7820bc9895682b840082bc43ffe51cb06c0838c43fe20e67079b831dc1aee0bf70ffb8283c161e655305ec85f64107209b7055b8255cd2ba1fc9047b9db0c1c1a0ead065683844c296750106d6955d4b8da784aa8e5d4b2c163e085f04af85ecced9637bb35655db2e1ad60e73066582be41ede0ab1122f5ab2e165a) (ReplayFast.packedGroup 0 0x7ffcd056)))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 12 ||| neg 16 ||| pos 22 ||| neg 32 ||| neg 42 ||| pos 45 ||| neg 56 ||| neg 60 ||| pos 76 ||| neg 84 ||| pos 90 ||| neg 96 ||| neg 103 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 12 ||| neg 16 ||| pos 22 ||| neg 32 ||| neg 42 ||| pos 45 ||| neg 56 ||| neg 60 ||| pos 76 ||| neg 84 ||| pos 90 ||| neg 96 ||| neg 103) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed33Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 12 ||| neg 16 ||| pos 22 ||| neg 32 ||| neg 42 ||| pos 45 ||| neg 56 ||| neg 60 ||| pos 76 ||| neg 84 ||| pos 90 ||| neg 96 ||| neg 103)) (b12 : f 12 = true) (b16 : f 16 = true) (b22 : f 22 = false) (b32 : f 32 = true) (b42 : f 42 = true) (b45 : f 45 = false) (b56 : f 56 = true) (b60 : f 60 = true) (b76 : f 76 = false) (b84 : f 84 = true) (b90 : f 90 = false) (b96 : f 96 = true) (b103 : f 103 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [25, 33, 44, 65, 85, 90, 113, 121, 152, 169, 180, 193, 207] := by
    by_contra hno
    have : (neg 12 ||| neg 16 ||| pos 22 ||| neg 32 ||| neg 42 ||| pos 45 ||| neg 56 ||| neg 60 ||| pos 76 ||| neg 84 ||| pos 90 ||| neg 96 ||| neg 103).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 25 : Nat) ||| 2 ^ 33 ||| 2 ^ 44 ||| 2 ^ 65 ||| 2 ^ 85 ||| 2 ^ 90 ||| 2 ^ 113 ||| 2 ^ 121 ||| 2 ^ 152 ||| 2 ^ 169 ||| 2 ^ 180 ||| 2 ^ 193 ||| 2 ^ 207).testBit k = false
      have h25 : (2 ^ 25 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h33 : (2 ^ 33 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h44 : (2 ^ 44 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h85 : (2 ^ 85 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h90 : (2 ^ 90 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h121 : (2 ^ 121 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h152 : (2 ^ 152 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h169 : (2 ^ 169 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h180 : (2 ^ 180 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h207 : (2 ^ 207 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h25, h33, h44, h65, h85, h90, h113, h121, h152, h169, h180, h193, h207]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 25/2=12 by decide, show 25%2=1 by decide] at ek; simp [b12] at ek
  · rw [show 33/2=16 by decide, show 33%2=1 by decide] at ek; simp [b16] at ek
  · rw [show 44/2=22 by decide, show 44%2=0 by decide] at ek; simp [b22] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 85/2=42 by decide, show 85%2=1 by decide] at ek; simp [b42] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 121/2=60 by decide, show 121%2=1 by decide] at ek; simp [b60] at ek
  · rw [show 152/2=76 by decide, show 152%2=0 by decide] at ek; simp [b76] at ek
  · rw [show 169/2=84 by decide, show 169%2=1 by decide] at ek; simp [b84] at ek
  · rw [show 180/2=90 by decide, show 180%2=0 by decide] at ek; simp [b90] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 207/2=103 by decide, show 207%2=1 by decide] at ek; simp [b103] at ek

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
  have b12 : CertH5.Sinz.extAssign p w 12 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (12 : Nat) = CertH5.slot 11 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (11, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 11 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b16 : CertH5.Sinz.extAssign p w 16 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (16 : Nat) = CertH5.slot 15 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (15, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 15 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b22 : CertH5.Sinz.extAssign p w 22 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (22 : Nat) = CertH5.slot 21 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (21, true, false) (by decide)).mp ⟨i, (coord (q i) 21 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b42 : CertH5.Sinz.extAssign p w 42 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b45 : CertH5.Sinz.extAssign p w 45 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (45 : Nat) = CertH5.slot 44 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (44, true, false) (by decide)).mp ⟨i, (coord (q i) 44 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b60 : CertH5.Sinz.extAssign p w 60 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b76 : CertH5.Sinz.extAssign p w 76 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (76 : Nat) = CertH5.slot 11 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (11, false, false) (by decide)).mp ⟨i, (coord (q i) 11 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b84 : CertH5.Sinz.extAssign p w 84 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b90 : CertH5.Sinz.extAssign p w 90 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (90 : Nat) = CertH5.slot 25 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (25, false, false) (by decide)).mp ⟨i, (coord (q i) 25 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact Packed33Bank.L0Data.block (CertH5.Sinz.extAssign p w) result b12 b16 b22 b32 b42 b45 b56 b60 b76 b84 b90 b96 b103


namespace Packed33Bank.L1Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed33Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x1c4c0c4d0226801303e340f1b0dc605c680e343538131a0a9dc1d180d1a0a8d0e46064680a761f0c0f0d038686c302c34061bc3a180a1a090d00860706818360a0c020d0e06810302034001b83fd06fd417ea0df405f500fac3de81dea06f50d7a0e4e80bd7c19e809ea0c9d047a07ba86dd6049c0b7501ba8227075d40aeb825d079d4013a1a740a75013ac38e83e3a0fb505da01da826d7806d07ad40d6a1ab40ab50e5ac1968096a0f1d005a0f9a83cd7039a0d9a80cd43a681a6a0935804d01c74046a1c340c35041afc00683faa07d505ea06ea8175601d41ed5076a81b506b5405ab87350335409aa08d400d501aac3aa81aaa1d9506ca02ca8065787a503a54352a02940c95044ac3e281e2a07150d8a058a80c570e8a068a8245402281c2a0a15808507054182a04141be505f2f80f90779435ca0ae402e50e72c19c811ca1b650eb204b281197003206d2826943548154a1b1d8729002943e4a1b240b25058ef0192018e874943a38144a1c25810903f14138a01c41ec5068ee0ec406c50d6282b100b14398b06620262823140a38018a1f45fc1e880e8a1b4505a201a2875160544091d04a28047005143c8b8391078741c3a0644061d0d22c0488388a0c45022204228011787e103e140f0a1b840b8501c2c3b081b0a0a1d02c204c2806170742010e80a143908110a008583c101c14383a0c1c041d040ef800707fb41fda07ec1bed0182c3a081a0a0505048200828781703020502808143808180a0bed810102014000a1ff80ff903fcf01f60ef6837b437f017f203f9877e037e40bf205ec09f904f6e01f80ef900f681be07bb435f30776057c80be411f001f21f79f83de01de436f20b7803790ebcc0af012f201790f3c073c819e7053c063c81bb435d808f20879801e03ee417720aec03b90edcf06dc0176816e4037005721cb9832e073b419da04ec08ed005ce1f380f390e9c834e003b40a73049c009c870e4187008720839f001c0fec83f643ed80fb21bd982f600f643bb20dd806d90d6ce0ad802d90e6c833603db409b3046c006c8356412b002b21e59e0e580659012c81160216400b30fcc03b680e643b301b320999c1d30153202990e4c064c81266089800990f8c80c607467f8346024643c3206180a19010cc38303fd207e90df405f486db701f406f4817a413d003d20ce9813a02db411d200e81f6907b4f03b401b686da416d006d21d69835a015a412d201681e690334e1a680a690e34831a011a410d300340fd483ea437501b5205a9f04d4075481aa435503ada0d6d82aa032a409520f281b290194e1d280d290294838a018a404530fe407e4815b412d80b921ec9e0ec806c90d6482b200b2409930464006486d243a9002da0549c12903cda1e490724032481e261b881e89073683a2012241113f0f84033683c240e1034da0b0981420382404121c080c090204e00080ff103f886fc027c43de307780378829b415e005e21cf1e0cf004f10478803c03dc40ee30db8013682dc406e03ae20d71c0ae012e201710f380738819c602700c710e3687ec01ec41763e0c6c1db106d883ac01ac435630236055880ac410d839620cb1c096011620f310398003687eb61b300b310498804c078c41c63c146004620fad0e180618810c607ac08310dd683f402eb437a380eb02f4407a21dd01dad06d6c0b58135a01ad0f56075681747f04e800e887b441da00d5a1aad82ab00ab4395a1ad00ad10168e04d000d10fa883d401d4436a3072803288694414a004a20cade08501f910dc880e4076441b2302c804c8812b403201d220691c352005221c91064802488224600901f11078881c4022b4015be1f2c0f2d039686cb02c443a2302880488804443c20165a032dc1c20382204110408000887f860fe007e10df080f80778435c3c3a581a5a052d04960096803861f601e2d0716818b028b4045b83580158434c20a6002610e16c18c008c20c2d0430003087e87e042c082d07d0800b07f341f9b03e60de683a841798079a1dcdc0d401b9a05cd04e60e508328601cc1ecd025083b3022840143c3e401e42072103660d6682b3602cc1ccd0666813302334019b87d303d340e9a1b4c0b4d01a6c3a983d820ec103600d6080b07c09800e820d4d05a002a680d06094c0d4100a681500793412838790001043f020f8007810dc0c170007020d8104c0072682a0781930693405020c8004810440c149806021d01068001268140704800080878041c000c020a01808007004180208000001ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xf2307dd829ec15e60ff3029582eac09560a590b544585617260ad302898101c0be60f7a8c0ac4c9431c9101582008164c35ca0bfb0210863123bcb04fb077d82bcc1fe60ffb053d84aa235cb0593073e82bec0be60b3a8c72c100408120b930a32828941c4a0515020d8286c15e60ff302798292c168204b107f845196080204090f84857c417e20ff105a082f041c6213c5076483d4409160e8b05c582bcc1fe60e0b07fd83bec0af612a902c944c960802040907088144416220e8907a88122c1d160af307f983fec1df6162902c945f160aba05bd0cfc44f16081219c902c4457160bea159102d1447160be6059a8f62c2e4c1c461ea10962c778415a51cc5857983eea298b0bfb0c62c382c0a960ff08fa2c100408120a4105e883f4415120bf7050785a623c8b164907f84591608020a2107e083fc43aa20ed08c22c15741f7a0bbd0bc2c164c370b10d102d144e1615e604fb05668164a330b0e9305fe813ec15e60f3a8d42c29c439091285828983a4a390b0e710289452160802055d07da82e84097a0bf10982c3f6c3a0b0af307c54541609f61d308c82c2a841c71110582b28388c1e460e7b0205870161c3605148a02c2e4c1d5605ab05798102c1f760e070ab8477e617260fd30cfcc164c1db204fb057983aaa35f30af3097cc3aac1db11cf985b182b4a29f30fff072d83b6c0bda05cc8bbcc2e4c0ba604330766475e61c660ecc8abcc2e4c14560407056983c9414d11a7985c982d2c1d960af3070583eec09f6050707918164c3b730e2307e982b4a3373054902e6446e61e461eb988688164a2d730fb102c446ae608120f4b0515816240a620468885cc2be415491f3987fd865222e7304090732817940b120e490299464e6387204fb057982eac0a720ae90b6c470e60aba0b9307498164c0bfa05e3029c82eac1f560af302f986c64080e10888b6cc2e4c09f60afb077d82bcc0be60ff305d5811ac1ff60a2b05b5829ec16720f2302b2817941f4a0ad3053c8174c1f5205f902cb47e66172604f305f982bcc1fe604fb0d8c8281c39111e998579813ca2d33114902f846a661d260bfb07058152c17e1189982e48145221330b310f8cc2d04176205888d8cc15741f7604fb0791813f41d2511198569813ec2c330af307fd4686617260fbb053d82bcc1fe60ffb077d82b4c0bc60e9289f4c3b2416711de985c9813cc17e60af307f983eec09f60a070791853a61d2604b30569443a617261eb1057983fec15a60bf105258152c1fe60e0b053d82fec1e4604b30749451a615a60e0b0283441a60be61fa982f582a922f530bf107f882cc4269205888ad4c15941c4614a888d4c2f441fa20ef08b54c54041fc605188954c157426e20b928a54c157416720bab07d582bcc0be60fbb027d810ec1e46112982c9878a60b7a04bc8b14c1574172605bd073182b4c30530565071183c8c16720fbb09e4c2bcc17551dc985f1865222b9304070569467260aba0b9305a58132c1d960af307f98382c1f7604fb051d8141c2ee11b4987b1812f226930bb10ea4c12c416811549876485842329305630569445263e1204230b24c2e4c1f160a4b02a582bcc1fe60e0b07fd829ec17f6128889c4c2e4c16960ecb05798382c1f7604fb028384a261e461c8987498164c0bc6108982e982b4a3e13055d07c584b440aba054b08b88382c0b7a0bfb02c94582608120b930524839240a2a056505698398c3c2117f1859883fc237e3040105b083b84168115f182ae82e4c09e60bf3050582bcc1fe60e0b07dd813ec140e053b0bb8c164c097a137182de8398c2ae30f230cb8c388c15a5117182ae82e4c1f160a4b02a582bcc1fe60e0b07ed83fec14f60bfb025e83c8c0b260e2308d8c398c15a51eb187c582fc22d630ff3051d46ac608020a6107b082d022963044d05f082fc40bea173187258102c15351331825e874c61ec605928a98c170c1ed20fd88898c2d7415b20603072c468c6166205888918c113417c217510ca8817d22063044d0be847f461fb604bc8be8c40843e4212a10ee8c122c17160af3070583f6c1ff6057b0db044b46097a1cd1857983f6a29a305650569463461e4610d18b4883bea3ea3056302c945d4617c2044d056844d4615a21d5188a88292a2aa3040b0555465460936115187f983a2a3ca31a51057d4594615e604fa8d28c17cc1cb51251872e83fb43521145187c98121c170e0a8707c382d9c082e1a110a084564614f60ff3024d44646097a04c302d145a461fe60a7a8d48c2a741da51291850483e4c098e0ba707b38105c28220f89052e810a40b3a0455059983b4a3c230f430299458461db20b388d08c29741fda1c1182ce83b4a28230f67020b858041cb91fe1820082d0437c30ea1056844f86152205888ef0c28ec1fe60a068cf0c1574172604f30c7087c8235c3055d05c982d2c204218e185798390c0a8618808bb0c15941c711b618fc08718226c3055d025e811d43702043a88b0c1004340204088b30c3fcc17e51a618200839842b011c6182ae82e4c374205430f508610415a51ba182ae82e4c09460ea30721846861ce60ad28f50c157417260543086044a860802122105a0811441cc20ad08f90c1574172604f305f98282c15e60ff3070583eec140e053b0d6044886081204e10f20845040b11102182ae82e4c169604cb076582bcc1fe60e0b07dd828ec0a0e1ac18fc082b4c1ce61841075184306084604bc8fa0c3a74083a0f888da0c282414520e2907c44550608121a4105c9445061ca20ad08f20c3c441da116418b008297234830f5302c44490608120b93054482b4a30830e7307a18168a3f030a73071183a8a370305f3058d44e0609c20e3502fa4560609c20b408cc0c2bcc09b51181825e82d040a760e0b050544a0615e604fb0749452061f0604d88c40c3eec0945108182e282e0c14b11701879283d140a291301855c828e23a0305650a80c388c1e71190187d282f9414f20ef88b00c48041f251a018a0082d0224030b7307b983b4a28030bf307f98132c0b11) (ReplayFast.packedGroup 6 0x175b829d812f236b7055d05c98390c0a860aa28cadc12c4146a112a8f2dc3ee4161d165b8555858ac17e1125b8200810240aba111b05798122c1f160f1b07dd85d441da205f5077a83a841f820b4108b08282c1d920551070582fc40a760e150f35810d41d460afd09b04446e0812055d027982d2c1fb60ffb02c484cac39d60e8b05c585eac1fe60e0b024d815ec0bea0ef5075186bae177a0afd025e473ae080204090ba883b441f220ec905a083f04178205f50b9882bc222d70a4d025f479ae0aba05f5077a810d4176a04bc8a35c15741d060483025e47eae1f2205888bd5c122c17160af3070583fec0af614aa88d5c180416ba0ea902d483962255705510568472ae2cc20a068a55c4cac0b4518ab87c38105a21570417076983d9c20951b2b850e86a4226570b930539846822a570a8702e3464ae17620b408895c17d42e620ff08b15c102c1c951a2b8738812c422c11c2b82da82d0228570b310778460ae1f0e04668815c2b840ac2135d0fcc82d0227971251052e4772e1df60e928ae5c11541dca0ed288e5c28741da51ecb82ad83fcc17351acb82008641416711ccb82ae82e4c1c860543079147d2e1df60ff3050d8145226970f6307e64752e14b20ff302554652e1c9a049e88a5c2fec1c16054a8b25c3b9c15791a4b856c844c408860abc8a25c660409f5184b87c182af220970a9d052e47e2e0802055d0a4184e2e0aba0b93087986fcc2216197302a182d0c09ba0bdd07918594c1f760a7b057983fcc14960bf107f8838c43dc5110b8200810240a220b1105eb8140409021cb50c118108c31a21c388df9c10040812055d05c98390c32e6051105888140409021cb50c118108c327110f38200815741caa0f0102c083b74087a1fdc8cb9c100422920bf107f8846cc1c621cb50b298108c3f320b4102d0812843d6a0af305d584be40a7111b385c9850cc2e6610b30b1e8441415a605630871442ce3bf21405076c45cce17261233051983b641d560af30775813ec154a1a33857c8164a2467163d0d7c8774a28671d930d69858f43ba60af30f7183d0c34a51dd385c98106c09f6051502c98159421111ad382008157417260a330d2982bcc09f6059302de87b14096216530fcc870e43ca704a105a04594e34c6135c8d29c10240aba0b9305a583fec3dc60589056983d741d9215a88ec9c10040812055d0e09869e40b120bb1076483ec408e218290c8982bcc09e61ee305a083d74144219548c89c2e4c09f61b1907498164c1fa616148e09c2e4c2c7a110505698438c1cc61ee305798106c36320515073284f123dc7040905a582eac1fb605890f508399427d110e382c9813ec15f60efb0579817cc1fe60b4b05838286c2e7205148d31c10040aba0b9307408160429460e4302a18154c1e460fbb053d82bcc1fe60b7b052583bec17e21a8507494528e0802055d025e845241fb6043b05f882bcc0be605a10738829c4094204fb07d583dec3a0212848c11c10040aba1a83072a85b0c26ba0f29025482b3c3dfa17fd0ba145b0e0802055d07c082f5c097a114907ed84e141fe1174382008157426ba0f29025482b3c3dfa1ffd02b282e4c166214c507f88164c1f160af30f9c45e0e17260593027d82bec15e605f307fd82c1c0a660ad28d41c10040aba1fdd0a41c3ca409520b17056787bf42ffa1ffd02b28680c15e60f8b07f8814c41e1d1a0385c983fec15a6056302c982cc429891ffd8bf6814522ffb040905c981794149204a507f8872f41f151efd8204865f40b2604fb05fd82bcc1c160b4b05d58152c0b120bf1073283b241471197d820482e4c337a0ff107c58292c15e60ff305a582eac1ff60a1b02c4839941c721db9028a466f6172605630b9e8179415f21f3d0e5ec2bcc17560ffb0cb8838e23e7b0eeb055245cf61726163d0569815941c460515071c84f240835163d820483fec0a0e0af307058106c1d9615ec8feec10040812055d05c986d7408820511058882f5c097a15a907ed828ec15e60ff3027d8281c2ebb194902c946d7628ba135d82008157417260b410279857c415e60e4302a183eec1e45145d8200810240aba0b9307aa83f7c339a1ded02b187ad415e6052b075582eac1ff60ad302b28388c2fda0515052482c94298a0ff1076c83a4c08960e4b071c83f8c0be6040b028c828ac15560a69052c45fb614360ff3052585fc23bdb056308f6457b60b120e65028a447b608120b930eb682b4c1ff6050705798382c1f1604fb076582fc437ea0e928eb6c15941c4610ad0a6283fc41d260f8b02258292c1c960fe30579817cc1fe6040b029583aac175605eb050d82aac0a2a0ed9071c8146414b204f90552442b6265a0af307758106c22e9132d820482d2c1d560bab02c481024205a0515050d83fcc1496154905f8440b608120af9076c82ce41d920bf108348112a339b040905c98164c09f60afb077d82fec298a0af302f983fcc1c160b4b075582eac1ff60e5b050d8152c17e20b3102c4839941d9205150dc682b4c1c4616108dc6c75e41725138d85c986c340b2604fb057d83bec15e605f307f983fec1cb60a7b02d187e042ef20ad28d86c1024172605630f3a857d415e60f8b07dd813ec17e21f81074982b4c0a0e0e0b076586fd60b120fb10238858522beb040905c982d2c1ff605890569839943f02047b053d839ec0be60ff30205817ac14960e1b07f8845d6217205148f3ac102417261eb5057983fec15a605650fc0829ec1cf60ff302058292c1c360ff10524814523d6b0f8b0bf845ad6080219e105a044ad61c9a055e8e5ac15741eba04dd056e83b740bba1f450f8482fc41fe218150204839c414e214d50524847540b2604fb057d83bec15e605f307f983fec160e0a1b0b04447560aba0e6302de87794220a16150749453560802048105d884f123eab048705c382a1c1f0e0b67020b8590232ab040102048157417261f0905f883fc41c62042109e2839941d920fb1023886a540b7a0f430be28164c2b5211188d4ac40541cc61de50749858541c46)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xea318d0c1054448121a185bc816e40a292ea182ae83fec140e0af307f9813ec147605930bbb83a4a69430fc505cb49286315e0ad29c50c61fc080128a182598178c3c520f229f90c1574172605d307318549c1e452b2182ae82e4c1f8a3b011cc0890841f5e0a6f023c811ac14d60e6b057983fcc081604fb0503838ec0b260e93050983f8c2d7d242182048c1044b820b7902bc82c940b260589027d82fec15e60e0b02358152c14f20fb107784970608122741126083f8c78820a65074982bcc15f604eb02f98111416d60fb102c4814c4710124c18777829e408d60e6b05798102c09f60e3b0c5749d0617262941053c811ac14d60af307f9813ec140e1cf902c94a50617263c41057983fec15a60b631320c164c15f605f305b588906156204049e20c3e2c09f60593074983de40a0a0ef09820c2e4c169604cb076582bcc1fe60e0b027d829ac0a0e05930749829e416c61a669cc0c157417260e4302a18107c09de2a8110408141445012a81820a82de423712281855883bc4089605f305b58e20615c604049440c481c093a1f549040c3a4c1df60ff3053d816e439953b018e4f83f94082a2d010f4b813ba5a03040102ae86afc3d2e0faf0537867ec14261dff02c9813ec17f60af30705813cc1fb60b7b0cb3870ec0a9604bd0d4283d0c35ca0b4102e0828841fe11dff82ae85efc25fe0af307ed8659c1cc604bc897fc10040812055d05c983e2c0b960f63025e810ec14761fdb02f983fcc15d60a070a3d82b4c0b120bd30c3fc38c416920ac107f845efe0aba0b93026583b2c1fe60e0b051d8141c2d7f11b1025e46afe0802040905c98114c379e0eef07d787d7c156605e308ef862bc1fb6043b051d814ec15e605f307f98382c1f16056b07e58132c14160ef9029883cc4355e058888efc157409f60afb0579817cc1fb60b6b025e8138c0bf11f5f8200810240aba0e93027d82bec17f60af302f98382c09e60b4b07ed83cec16d6054b02fc83be409c605310798812f40b120b4105e182ec417fa0f2105f84727e08120b930ae787d3c08a61bcf077783ebc265e0af3027982d2c17960fdb0783862bc15f60efb05fd817cc1fe60e0b05b58286c0a961c6f097783be40a2a053105b28162225df040902ae81794164a058908b78619c1de204e305e4812f417860bb288b7c10041e620b4105d8849be35620bf08e37c10040812055d05c983acc156605e3028a812f4164a04e302c48619c1e621aaf85a082ec417e2052107e4462be0aba059307498138c0bc604bc8997c157417260f8b020d813ec0b260e93027183acc0bc604bd029d8382c141619b7028a46f3e14ca0fe309408659a2b9f1ccb020f813bc1f76047b0579817cc396e0b6b0592814c41df11f4f8200815741726148f0579813cc09d60fdb07fd82b4c24ce0faf0537872dc094a1a8f025e8284c1d260f8505fd829c41c160b4102a5838c4236d1a8f873183d0c15da17828a47c3e2c0ad6041b027d8164c1d260563020482e4c15a6040705038141c0be60ff3070582bac17e60a6b051d83b2c3f6e05890d7b83ebc30ee0b250298864040a291af7820487ddc0a2a1d370524829bc236d1f7787d284dda2eef04e30509812f226ef04090fdb8162430ee0a13093b81454090a142a893bc15743a6e0a6f0da4461de24ae0b2507d747ede28f60eef07d7866dc0a2a1ab10e6b466de15f211b78d5883fc23d6f040102ae82aa4232d12b787f183a4a396f040905a5813ac28f605888f9bc3e4c174e04170c0b811523a6f040902f282c9432ce0589057983ec41f1604fb0d1983bc2306f0b9305a583b2c15e60e0b07dd813ec0a0e14e907514475e202e0b928f6bc2e4c14660fd30bc244b5e174a05148e6bc10243d6a0bf102e4816223eaf0b9305d583fec2b4d13578e6283a8a3aaf0b7d07fe82af232af0409027d8531415e605310c9d4495e17260ad307fd8101c15e605f3020d83fac1eca05148ecbc2d741f8e0ee70d254465e1e1e1e97857182ac430cd1a9785c982d2c1d960af30705813ec0a0e05930ee483a4a262f0515074983acc1ec9191787a382b1c150e054705b38285c282d1c1785f182b4a282f13cb07c94605e0b4a0ed2880bc3eec09f605a302e98164a27cf0fbb02d14779e082e11cb0a084679e1e92045488f3c2e4c1e5604ab055582bcc1fe6040b07fd829ec0bf60ea30db3c168c0b260e9302598422232cf0b93027583fec0b0a1a6787f182b4a24cf0b630dd387e9c0b25186782c983fe43f4f0afb02f982daa374f0ec505b183c940bf115a788d382b4a334f0ec507874469e1c4617608f53c2f5c17ee1ccb053d8509c1fe604e1051a8126c0be91727853d85b1c1fe60be30ee54549e09fa04bc8c93c100409f60efb02fd82bcc1fe6040b0fa34509e08020fbb053d815ec15e60ff30705813cc09360b8b09a34471e15a61de1025e45b1e17260fbb053d82bcc1fe60ffb077d85d723e8f04f3074582a6c268f0b410d3086f841de9194782628384c1d251e47870983cb22c8f0b5d07fa8100c14191c47820482e4c09f60efb057983fcc16960eab05d583fec14360589076c85c041ca20ad3071182ce2290f0eb102644621e14120e69072c8171c178e0a8702c383d1c144e052707c4817641d220bd88903c28241f260b870faa83e1c1e3a04c7020b8504423960f888afdc40ac080119fb8749813ec15e6046b0275811e40b091cfb820482e4c144a0573028a47dee14120b8707c38131c082e113b07c4465ee0ae20e130d4c479ee08020409027982d2c38f71fab05a0451ee1f6204650742441ee089a055e8fddc281c265517bb820082d041c321dbb8779817cc165519bb827982fcc14160af307f98382c1f760a07029d84cac23211f3b82ae8122c2f560af3026187f422a771551052c464ee16960588889dc3e4c3eaa1b2b0a08468ee09e60af30f58470ee08d604eb023c83a1220770b7105c247f6e0802043b071d814ec0be6040b070582bac1cd60a0b05a0811e414e20e848a6dc2fc41fe204710d1547d6e1c16) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa1d07268504240f30b6902604fee614a2045102914dee60802040905e8828c44b7133b99f5c82e4a4773057502604f6e6148a0be507c24d6e617c20af092dcc2e4c6d72233905e28fce47bb13eb9909c8114c667136b982ae8168c1f760af307ed812f469720ec5055b4d2e60aba0b9307ae8f76408a625191f9cc174c08660593057d817cc1cb60bcc999ccb7640ab9233982ae812f41fb60af307dd83a8c178a11d71ef4484e665b239d89f1cc281c15a52e3982008509c1f820ed09d1cc83641d452a39827982fcc15e60ff307dd87eec0b452439827982fcc15e60ff307dd8281c47b12fd9878d8126c15e60ff307fd829ec47b3132b07514f76634323b1896ecc12f47bd2135707ed4e7660aba0b9305698475c15e60fdb1418812f40b2610d10c204cb660aba0ffb050382bcc1fe60fbb027d828ec225205a2906cc15740bea1aeb077a4dd66097a0bc305694ed664b3204e11eac82bcc72b13d59878d83eec23ae13811d8c4e5660aba0b9307ed8e1640bea049b054d83fcc08160a7b02fd83a8c1d2605930259813f450613859820081574308a0fc1025e83b441d160b8b07f98382c0936057b077a82bf41d4535998745879024b33055d05c98649c284e059302d183a8c0ba605bd1ef44ea6615e60ff307ed83fec14f6389907514d266097a0bc307514e2660aba0b93051183f0c15a61841025e4dc661f0e0fc708d54ec667bd20ea2958cc157417260fa3023182a4c0ae61b84928cc15cc2d8e05a2948cc10041e4a0b6302c98124c17060a830709829e4374e221985fc810841f512c1997f48157268330fe307d88124c1de20f7905c2480660aba18af17f4c2a0c1e0604bc93f4c1004298a0bf10cab83cc432553de982ae82e4c4dd20ad307fd8281c15e60ff3027d828ec2a4e0e929374c157417260bc30259812f466d20e929674c2e4c17560ffb05698388c0aca0b389074c15a415793f6985c983f6c1ff624a093b4c164c3f4e0bf895b4c2b8c17f133698b2883f6a46d3040905c98149414f135698c4c810224ad3055d02a5859241c1604fd05fd83a4a5cd3055d05c983e2c1496054b057983fcc1c160fdb053d82fec51420e929434c10040aba27e117648395c14ee0fdf02c083b74087a39a907e283bba5b530b190749859440a5539a995e4892a40b2604fb077d82bcc1fe6052b050d83e641c320fa5053781454164a1c469254c3e6417260a6f05b18c0a41f4a32290749813ec15f60efb0579817cc1fe604eb02ed83fec1e0e04bb050d829ec15a60515071187e041766349107914c8a617260fe3054282b4c1ff60af307c58106c5e21302985c9838644e220b2b0749817cc1fc615c895e4c2e4c15720eb9070c89c44165605930749817cc14de0fe30203873e25d93055d15f88164c09f60afb077d82fec15e605f307f98382c09e60b4b0295811ac1f3605db07fd83c1c16d60e5b025d8286c14f6054b14a482f7462121cca94a4cc12470920a791b248d28474913649855c83ae458213a49820088dc464222c110c3383cc432e60b2105a04e126080211a902044c1260aba2ff1148483d741dfa05fd020c8a2241e460ea3020082e4c1ffe3c8905a089c241d820ef1058283ec40ae20515051982b4c1d863f1105d94f2260b2e248907c683b0a4913170107028499a511304151f84889040b2d3f09820082d044612270982048531417e20e310b5c48c2608020ec102e083bc40ae20b4d07e64a4267c123109855c83ae44e213e0987cc8c8244e220fe909ae83d8432e53209820081024172605110588812040b2e0e190ad483e942e020ad297f8c100408120bd102188fb8257e304010204816e473a230f105e883f4417ee3af1055b4c7c61f16054b05798382c50620bfb095b4ebc617260b63077883e2c0a960af3070583f6c1ff60bfb12504c3c608022bb115b88732c5fa20a7b05908752a56e30ae302cb88dc670e2040114b882c840b42165b052c4a5c608023271057983cac21020ae10afd82d043b760b189938c100409e6052b05a082c6415c2138a9c38c10040aba05fd0fcc82fa41d260b4102fd82b842a752bb18774817a45fa20ae302048157417262b3102848f2c41d260fe307828a0c415e6041b028a854141fa611c69e58c2e4c09f60afb077d82bcc0be60ff31418817ac14360453053282a940a292b3182008c4c41d2604fb02fd82bcc081604f305558d7426263040105c982a141fc60f05141882bcc1f16041b05f88145415c20fd305a0872ac15a5283182ae82e4c1fb60ffb0b5f4bf4608020bd70e6583eec14f60af307f9813cc095635d185a082b84210139d185718165c64220ab702778db425da30fe30bdf4db460802055d1aa8817f4150a0fe31868845241fd2138b09ae83b041de130d1820081574172625110731816f415a610e9020382c840be60b2b070c4d5460aba0b930749813ec15f60efb05fd82bcc0be60ff30705813cc1696046b027583e6c1ff60e5b050d829ec0a96047911c8829941f4a0ad313888174c1dfa0f2291c8c10040812051505c2829c41f62057105a081624169a0a4902a483fc40b8205cc9548c100408120bd1021883be25923057107964d2461ffe0b7905c283b0c1f6205711f88c3a341c392f11828a82be41de127118200813ec17f60af30705814ac0a962fe1070c494460802055d02fe82a14097a0fdb021d82bcc0be60f8b05958884264230fc507d7488461c320b2105f84b046080204fb05fd82bcc1c16052b02a5828645fc30b2102d082fc24fc3040102048db841c82043105fb88784156e0fc502db86f3c5d42124090f0c499c156d3ee18c3382ada5dc304e30c334db860802040915908110417ae050907848d2840b2e2ea1107082d8c1e4a26409070c2e4c15a60fe30de7829941d2604fb057d83bec15e605f307f9813ac1f3605db07ed83c1c16d60e5b076d8286c14f6044502b882d340aba21a115d08c6840a2a057917d08130c177a14f897d0c3ffc0b460f8d02f682f325743055d07ff812f41786198505d983874091a) (ReplayFast.packedGroup 6 0xb93128283e1c098e0ba7136682bcc1f160eeb020d83a6c6c1a35cd02c483d2c1d9605f3070582b6c17b6050717a282b4c0ae20f33135a83bba6b9b0a090564811c41f120ef1075282ac408aa0aa5096b49b36172604db07fd82b4c1e660be30f9b83cb409ca057107774a33614120ac9023883e2417e20ea507c58115415e604e5026d8791c1ddd2d4d820482d2c1e960af302f98122c1f160b0b0568896d417e1264d97fa82d2c1e960acb0579817cc0816048b07c58106c1d360fbb059583eac0b560ad105f88cc341db20571028c8469a7b1b05e105c184e3432f61a9708f38e83408b20be316d44ba36691a368d8726883d4591a200d1946c3e1c451b04671e46cc4543b2d2c8d9d8681802691b055f13068c432711b0f6d02b18fc343d960ecc9f86c2b0c1eda0e0c9b86c157c0b0634749d86c3f84082204c09986c2e4c1e960ecb02f98382c0b760507117a82b4a621b057302c1811b455092e0d87dc828ba6c1b0a911d8a49836158a0a6e9d06c2e4c15a62ff507fd8101c15e605f307dd816ec0a460ea29806c42ac1f25200d87b38412c4ee92ff5820482e4c6aea048b05458162c15e605f3020583aac1ff6059b070d82b4c0aca0515076c8b3a41ca205890548815240a1922f585c98114c15860e0d0551838cc0a460439028a483d6170e1f5507c382a744eeb256509484edd608020409056883b4409220a910e3d4d5d60812114109f083b4252eb2f85022c8296408020bf107f88168408420b40953ac2a3c1c3e2ab4913ac10040aba2c75859487ada68eb040102ae8ced41caa0e1f02fa83c6c15e60ffb0995816e4178a2a8499dac10040aba2ab5059482a3c5d6925b5876482d42736b0409057d853140be60a490fd44bad65daa36b58cd387ada4d6b04e50f9b4ead63d320fba955ac102417260f99161a828941c4a0bb702dc82f847e6a0e15109a4fcd608022a55078d8126c15360af307f98102c09e60e8b072585d441da20bf102488794a426b2e350562811ba5c6b0515020d8286c15e60ff302798126c71293c358c5585802586b040102048fd5417a2043105808c8947f4a055d1bdc83d74098605a307dd829ec15e60ff307ed83bec178a2139100c82ada43ab05b905f08e8925dab132b07fd82bcc1e362a54956ac18045aca0b5c916ac2fc41fe204010204814c41e621f18946ac2fc40802265502044fd56080205b911ca869844aaa2195192a817d41dea0fd5075082d024aab132b07fd82bcc09160f1b076883bd409221fe0932ac3fc432b61098952ac17540be932559d0a82b4244ab34551e2acede41e862a389a2ac6fc44f292455878d8126c5fb20af307f983f6c1ff60a7b1c4c49e56080205f5077a838d438552395951c82b0c17260bf31e7c890e41fe60bc31f1c486560aba0b93078d8126c5fb20af307f983f6c1ff60a7b164ac168c09860ac31bac4e25608021bf102fa83bd417aa0fd50a4282d024e2b0eb508c04ec5609da050c958ac100408120f810220838440a220e8902dc8c052522b0fb9054b4c45616ba2725022183df41419361585618d99415a53a15824583a2c171617ab057983fcc1c160fdb024d815ec7471301582688122c1d160b8b0bd582bcc1fe60e0b07ed83aec1ff60efb02bd84cac36c20ea31c4c887960aba0b9305e28cb94097a04fd05e18839265cb055d05c983d740b7a0523025983c4a71cb0af307fd84caa61cb30c5052e4839615a605d307894bd9614ba0a9d074e895941f112b6587388752266cb2985026c48d9615620ff89eb2c2ac41f992d65824c82a645d0925658ef383e4a72cb0579023c4a59614e20e1898b2c2d2c44ca0af3026184f9a6ccb0b8b0f9d8382c1786057b0751489960aba0b4b026582bcc1fe60fbb051d8d26260cb31a5075c8fe96082a0a151c248112c0be60a2b05b58d6941f520ef9055b4d6960aba0ab71548811f417f131a585ae8c8947e4a0b950b008dee417ce0417075e82f14150e0f8702e383b9c157a113105d48bb84156d3f259bdc83af47f8a2e249392c180416ba0b8707e38119c1dce0abd0b2383e0c081a0b750281813041c420f589712c15cc178a184516a24e89615e222251912c38546689222587c58292c1c960af307f98102c1fb60a7b054d8b5e27f8b0a8d12e28ef14089a0f769de2c180408220fe1026083e343ef61451027b49716089a0f7702b982f1416ba22c507c38119c1dce0abd0b2383b545a8922c5826383d9c082e1411052e8c3141f1a04f69862c2824648a0f929fa2c2dd409812f4585c983ffc1e5a0b2d055981472668b132b07fd8741470912d4587b18b1140b252545850483e4c15ce0ee7054383e1c16ce04c7020b8504414ba3245820e83fb438220f889622c794426953445855e82ad4477138458bf88536a508b055d07498164c08261b4897c2c10040ac20ae105a04ee1609de0a7f19c2c107c15c60ab102b88384c0926114b07784a6160c020b5d02cc83a645d0b2079055e4da1671f20abc9342c382c14161ab09542c10040aba0b93072a815541c3e0fdf02af813d45fb20f1b024d82a6c15e60ff3020583fec14f605fb0db34f4166a0a04009682c2f8c25893505910c817e24a0b0b5d07e383b9c3b2e39f910744f8161d5a17269702c10040aba0e5507aa82b7c14de0ae307568a5e2580b1ccb02778d7e415c61eb89402c10040aba055507aa82b7c1dde0ead07098651c28960f2c91fcc2b0c0a653df98d3084aaa5bf30ead056b4d7e61d5a0a7e92fcc29d4095939f9854c8520253f3055d05c983e8c08c60f12977cc102417260a2502928ada408dd32f982d6816fa45f305ad075f4f3e63376055c967cc17cc161534f98726816fa49f30e4d07bb4e3e60c020447021381304173204d897bcc1574147a1ea7075f4ede617260bf3121c83fcc14463e3896bcce8e40b45357982d182c34238a047a94bcc164c3ca20fcc90bcc102417260a250292811bc15c62768953cc110c309532799eec8cee244f30589023285c0258f30ec502474d1e61f0e0ba7020b8572a50f3)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbd107e882fdc141e32251469c16e441a530d382268875241a70bc51bd183bc25ea70bc517c94dd4e56a6275387c382e1c64252b5385d383d9c28220a5d050483e4c4eea129107d98679a62a70fb905974854e0802040902268c95420623a1511128496c1da20e090f2081124548635b9025082d0416a22cf907794be4e0aba0b93188983e8c08c60b53079f82b7414a605b91f4986ac409e60af3027d82a4a7d273c93145183e34089a0f87023f816fc45270b8714ee4f24e5a460af3027982d2c56320a93057d83bec0be60ff3025d83a2c76ea0ec29589c10242c8a12310a58817d41d92049b02c483fcc6b31311382ae82e4c5fc60e4302a1828fc0b72221315a14c84e591a228c9109c118435620be1027983afc15e63a3d07dd83efc1f1a04a297f1cc78c0b7235c293f1c4cac5f053be382b98950a57c7060105c383f1c08ce0ee7188a813044e862c8307ac4c78e0b723ee290f1c284c63e13ee392418a98a5dc7040902c483c443c820f5105c682d4245c7040107ed828ec0a762b03057983fcc1c16048b07c58132c14160bf105a08102417623f2302c44f58e08120b9305a582fac0b120a491f9183a2c0b160ff3020583bec1c3613169531c10040ae62f8305a08de8c1fe20bf105d8810246b460a3b07f98132c346137a387c58152c4ad20af3070582fec0b262e6914184d68e0aba21a302a5895a41c16368290d1c10240aba0ff105f882cc41762058905a582bcc09f615050749812f409fa13889451c2824098e0f6717b24fc8e080204090224838c43ca60f509591c889451a9332385c98edd46c2a17aa9691c10040812048b07c583b4415a20ff105f881124178204a107648458254470f8b052582bcc1fe60b4b07458edd24847060105ae8135415aa0ff505af4ff0e177204ae97e1ca9f46f870a0d1a618103277870f3702c78173c085e05b905e28970a6b8705731ce14970e0ae629c29ce1cbe0c356129c382478be0c35622c029f61c2ac442f12ec385068103465860e2107be89fb2658706011c6182d641f4204c09a61c180476860b5c9c61c2d744e860a0d020682d64156a0503055e49d0e54f20b5c9da1c39d468892b4382ae82e4c1c86054302698a40a6a870ac505774950e60fa26bc9ca1c2e1c52870fc707738f90a4287053107f84f90e09b22ad5056c4d90e158a0eb69321c382c1f86175a9521c10040aba058d122a88a0c44aa2715077a4e10e1726059307498a1140ac62d0497c1cae0c0aba0a0b0fcc87d6a5707055d02798282c15e60e0b07dd813ec0a760e9302c98fc840b7a1de89741cead40945368385fd84cc24d0705fd028c4ea0e1e3204e507224ca0e0b320abc9141c163448aa25029641c3e84081934838fc582aba490705731c41c12c4298a2b0302ae8164c1ec60563025e8f7a43c892b0387ed82bcc1f160ff09e81c28241cba1917182e4940e0b1a05b5077a4a40e0ae60401020483c8c1f760a7b057983fcc09e60b4b052585ea27807048f1601c2e4c43fa359d02c9862bc16c60ad31fb48281c0a0e0af307f98382c1f160bf3076588b525bfb055d029e82cf4146e0a0f14fc887f609f60bfb05798382c09e6054b13f44abf608120b93027d82bec1df60bfb0579817cc1fe60e0b05a5811ac09d60b07050d8152c42fa0ad3053283f8c0a2a0b2502c483ec41de2396505c2485f608120b63079282b0c0a660eed113c4a9f6089a0f8d025f489f614120f93026383d9c3682056d05b682e7260fb055d05c9813ec1df60af307f983f6c1ff60a7b164a83a8a7b7b0ff5079a82af41ffa343c9cdec3eb452e929bd8cf08774435c21ab117ee4baf61f5a32bd135ec164c0ac60f63193c4caf609f60efb179e82bcc1fe604b10598813cc1d161e7b0d5882b425e7b04fb0a6289cf615e604f30d584acf614120f93171e815b416da313d1eae83e741d2a2ddc989ec3e54152a2ddd05ce4b8f6747a0a95106e86d02747b0b5d18ee887741f0e0f8302218592a687b0b1d12fc490f61fb60ffb1c4c4a0f60a9a35dc981ec3d9c082e16010a0b4bf7608120ad108a0811440b123f9d0f208b0642d692ddd994683d9a6bbb251d18ee8e7761f0e29dd82338817263bb0417186e48776613a251d0b0082f9c082e0a8707c383e9c1dce281c9e6ec3fd41f4e0467054383e1c17ce30dd8b008ddb241bb0f47124e8131a5ebb251d1e2e4dd7609161dd11daec2bcc1fb62c1899aec132c50ba1ae09eaec28241f26056d05b683d3c16fe04ff05df811740a9a0b6707b382a1c1f0e048705738e17278bb229d1bb6895141f0e385d82338d07250bb16b1160c4c1763e820a5c902ec3b9c68393f9d8200810241476053b07f98382c09960a0b02c4879041681359d87ed828ec0a760af307f98382c1f1604cb050588b524d3b04011d8e81572553b1c1702494ca761d2a229d85ca8580417ce0417124ec2a1c1f0e0fa71e464c2760a9a25451bb6894741f0e0467140e4ec761caa055505aa83d540b02043d13764d476591a251d85c387d541f0e04c7020b8c31428212e1d85ae82fb4166a0ff50b23829d4157a04cd02be828b2683b0b5d16468a9e4503b060105ae82834081a0f35025a89fb67e8a0abc9df6c2824170e1f5507c383a74098e300d143c83e2273db057114024a7b61f0e0b871646487b61696183705798475a6ddb296d07af49bb666da0f5f14768157c4c1a0bad057a82a6c08160e4b12b64a3b60c02054d1bb683e1c170e3b0c9bb6c131c1ece041718728504266db2e0d14b648db6178a058315424b5b6166204ed02e6495b61fe20ab105374a5b60c02040907868ba34155a29ad0536886b415be04611c46815cc178a3d8d0517899341fc2041107978b5340982048705c382a1c1f0e05a7026389b34519a0af302c483a6c6c1929ad82af82f846e1921ad853682b7c711a057305e28f634145e212d07978acb415e60eeb020d83a6c14b6360d1b9682a9415c63d649b96c2e4c0a2a163d0a684acb61726052b07558136c1ff60ed9056987d5c17c62c91028c484b60812) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x54b1b438d22c54d60f5e97a3c102417260ad307fd8141c15e60e0b07c5810ac09f60ecb0ca382b7c14da364705f887ad42d7136478230817841f522869095a884ea448f0b9302298b21c650e0fe3053283a4c09f60efb05fd87d2c15e60ff3070582d2c1ff60a7b02a58da1c08c205e11e2583d7c1f1a2afd0fc089c4433f5368782048531417e20a490b5c4ca1e1dde210707e28da32590f040905c9829b415be0be31f0286a5c1d2604fb057d82bcc0be604db072d812ec1e5a052d0238816cc0b120f2316b683b0a420f0e950b008105c1f0e2a7a9303cc81c5cf6207b07ab4c81e1eea37fb1a038e1ec43b53407878b8155c78760a8d07c68135c607a251d1cee4dfee0802040905c983ffc14da2e7b07c0814040a123c3b056b8e10c1f1a04fb057d82bcc0be6046b07fd82dac0a360e5b076d8cdec08a605ed02cb8157415c60ab11069810b40ae2053511b4829f45dc1337b85c982b4c0ac6397b02cb4d5ee1f263479153d4e5ee15620f25106982fe40ae22368973dc10040aba2c751a3d4e9ee20f62a84953dc2e1c591a35da913dc29bc15622e04963dce7b41ddd347b97c1891ee3562249a9c3dc10040aba0b291b5a481ee089a3c3a9fddc160c78752fbb8e688122a6f7704f3077982fcc15e605f307f983e2c0ad60aeb0265840ec4fb529bb87c3889f4514521bb9a8e8faee1f2a29ed113e4daee0802126f15b283fc255770fad10ed4caee70360b5c915dc92ec583223950d58881ca49770fdb051d814ec15e60ff307058122c09960a0b1d9dc6ac476e92b3b830082d7409aa0ad502ef838fc09be2c6b05af4a4ee1d5a3e3a989dc39344277229d1ba94f8ee17260ae3148c8aa724c7722f902b98160c5ef1323b8762829ba447704f31ad54f0ee17ae0a37158a4d0ee1f5a3be2921dc15741e5604ab057983fcc1fb60a7b0e65812f24fb704f105fc83ec4164a154091edc157435962683071c4d76e1f8e0ee70ecb89d0c66c931db8db082d4243b724ab023983c541d2a0b950b0082f9c1fce041705438161c1f0e05c707d383a9c170e0ee7158d82a340b72044d07c689e6c4846355b079b8e1ac1eed355b94ad8173c70d60ebe94adc46ac5cb60ec5114e815ba5cb73a5b152d8fb2c73853a5b9c35816fa54b73ecb1bd18be0c16ba386b1a418cc2c17e2294305f7816c41e3205450eab839624f370461104d8966c1e6e058f02e7810bc178a3c0292cdc10040812269b05e883f4415120bf705078834a4d37329b114d8b2340b7d329b964683afa45372c8d024f82f1469372f83124dc100471060b4111718d68a41370e77028f828fc1e7e0bc51601839ba5637055d05c98a86c1f46046305a983d4c141e0add052982c4c09f60af30279816e474371ab118354a86e08020409180d82f441fa20a8905fb8a34a70370e6902b48da126037055d05c98d7ac1c860543059183eec15e604f302dc82f14356226b29af5c16e453d60bc51aa54a7ae76d60bc50fc58be0c6f46254b1691849bc580626b3198583fc415e63d63165983a8c0b460fdb075d83fec6ad221e50f6b8e6d276d71ab1027983bcc17e60a0b121c8678454723c6b0579817cc1fe60e0b027d816ec140e053b10f24a9ae0a9a341c9935c39344845226b9b8c8ad4a78d729b302ae4b1ae0a9a3cdc9a35c3ee40a5d246b82b98ed6270d72f5d13a18bf0a60d704fb057d83bec15e605f307f9813cc169604bb0745829ec76ea34aa9ad5c10041e160e8b026582aec17760a7b056884a8476ea0ec302518fee40a460b411efc8bb8a69570ec302d1492ae0aba0b93182582d145c560fa307a98283c7255272b827982fcc34760af307f983ec41f1604cb10a18550272570aef02b98164c5bfa273d027d4b8ae0b7230cb05468a28c1f0e0b87023383b9c080204091e658cf2c17a20fd1054483cdc1cee30d307bb83e34683a04f699e5c3e34089a2ecb023086ac448460bf307f98281c4fc63ecb82c78eb2a5d9732cb02c78147c7597049f1a0e82a7a6597057317c18992a799705cf051f83e34089a0fbf1a0e83afa6197055d05c98f52c1c86054305fb8128c4d160fbb0f4c89aca7a97294b05db8d52e4266254b820d89cf46965294b96258a92c73862d230579813cc4c972c0319858c84254972e730d58872ac26553c4b82a68e8f258970401020482f441fa2322510694c12e080204091b1982a345616046118c582f4408620a31054483cdc1cee0bf7050782c0460c9318b93458ba2c17c2194a9745cb22c17c234f89345c157417260e4302a1816e45d061ab09645c16e46e15348b820482e4c0a2a046505328162415a60eed11fc4dc2e35620be111ca8c1ca561705b912054cc2e08020409190583fc417e20a7107d882d041c62058905a582bcc09f60e9302c98284c5da1320b82a58382c17f60e9310f18164a4817040102048efcc17a20fd1054482fdc141e3a25127c4efce172630f3133983d4c73e604f305798d50c5a4539f39a7c8293408fe2a231aa1810045a460ff105f882bcc5da60b4b07458ac4c1fe60b41024d82e841de930f382ae82e4c1c86054302698128c1f76057b05798382c09e60b4b05c589acc76ea0e1505628e1cc5c7215c49739c4cac2c322d229339cfacc1c2a3c7307268293456653c7390a9881cc60e534738527815341c9d387382b78153416dd30738726845aa40e70b9311ca8d6cc15e6048b07dd8edd40b460ecb18b282b0c28d135b385a583fec664539b387268293a53670a0b121c8f1544c853eb3852683934566623329359c29ec0af60ff307058292c171627329659c90f41d4534b3820d8286c1c360af307f98102c09e60a4b02c589cce17e22ed307f84acce093e2a75054f48cce5a460af3027982d2c1ff6132b19918ac8c097d2133820482e4c1c4a1cfa9b19cef0c55a6040905c9828941c4a0bb7028f816e40ae60bc5028a8106c14360e1b057983fcc081604f305258162c3562126f07f88bb4c51460f8d022683e1c153e2293024f4bb4e08020ed1056882f043ca52ad38200810245ea6) (ReplayFast.packedGroup 6 0x2f1f174f8a97c1c86054302bf816bc177205b902b98c57c78960fbf07c682a8c46bf0fbb02bd82bcc1c1604f305a582e2c7675315f854a86d04098e0f8705c383b9c4e862942952fc917c0ae605b91c0782efc0a9a3ab6922fc16e40ae62d9f054a81654368204c707c383b9c451a274302a68e50c701e0eae96cfcf12c5576380f128f83abc1fde0bb907e28c4ea5d3f2c8d024382e1c150e0f8705b38105c1c9a3f1f1c4f858045145389f850483e4c0ada0b6d1f1b4fc7e1f2a227c978fc282417120f9f02dc83934663f05731c078e2dc1d3d2d1f85c28a5940b09251f87d68100408122c1907ed828ec1c76053b057983fcc08160e0b07c58172c08360a5b027d8132c140e045b050589bbc14e2057107d882d04169a058907188ac0c0b8239ef0cdc8145273df0b9302f282994090a38a1056982f4c092526ef82008102417e20ef1076082d04164238ef0232868c271df1fdb020482e4c58320fdb021d828ec15e605f307f983e2c083604fb05758132c140e05150b8082c9415a6341902c44b9be591a27431337c393468dd3a6f9df68a28c1f0e046707738b1be4e8637c29a37c180416ba0fc7023383b9c5d85206f97d78febe178a213697d7cb1e44e6d37af94f68105a4f5f0fff1afb82afa575f37bb13954cebe0802040905e883f4409e135af89a8813c24b5f25f718ed4e6be1da20ad108a0812441522045108b04dabe469e046110e7892bc1c3e051f1afb8127c329637529257c10040ae6372f02a082e3c6bee368d02274dcbe0aba3d2f029e83cfc6bee368d02df4f4be0aba312f051e828fc6bee368d075f4c4be605e388f12178f0bc645e055f02dc811344d39322f955d816e46e6d3c2f8200811046bee0f569217c10041c8235f707bb4c0be1eea060105ae8da3414aa04d5056a8155c1cee380f026f815344c6e2b53058183e1c08ce0bf490e7c180416ba0f41029483aa40b520f17079b8163c1f1e05cf02178d7dc0ae60a4f05e28e03c1c9e34731c6b8ad4c16060f8707e381562469f354f07c78d7dc57ed354f9ca782e3c67ed394f98478e23c0b72057305e28b23c6bee0ebf07ab83ddc0b7e049f1c07812fc471e0aaf1bc78baf41606394307c38c1cc56a5378f85468a28c1f0e2abb05818e50a471f3a8f05468a28c4a8a0f8707e38f40c09ce0a47155d82c0c15b232bb07174ea3e537a375d19ae8bf74626e2c189647c14fc20f63fb702af4e23e14aa35f705af4c23e1eea350f07cb8387c173e045f02dc82f1455762133160c873440835350f820081024541e0e4105e883f4417ee0a0f02b982f140b722bb69507cc4ec14aa0557051f83cfc681f2b3b02b98e03e0b7225b69407c16e46fee0a8d07c68a6dc09ad37f79e1d813445f762c1895fbce6cc44d533f78200815046bee313b02274d7de1eea21f692fbc3e2c71ca3e9694fbc54ac15b131f7856288b5243ef057302c18ebdc178a046d113a4ebde0aba0b9313bb83e8c08c60b5307a9828dc141e0add07ee8294c1ca605b902268b9da4eef337702dc8113450ed337785e2811b40b722977163b811345f6e246a94bbc3e5c176e213302268952a5cef32f90589813ec1df61927057983fcc09c2223a963bc100408120bd107e88c34a50ef055d071e898ec1d7d3fb7823688db25f6f3fbb07ab4dede53f204fb0f4c8e86a576f0fad10698b064260a0ef096dbc9cdc426d35b78d588daea4b6f0f8d115d4e6de4e6e2a9694dbc9adc516e045707db82c7c0b723ab6935bc3a3c516d3ab7850482f14516e0b89021283e7c1cbe05731c5bc9cdc7fad28b7905b81654567920b7979b8f57474792f3785ca8acf26e6f0bc5139bc3eb458320fdb029d82bcc1c160f8b050586ac41fe204b111714c4de4d0a053a909bc15cc552d3e3787ce83e541739363791ab82d9a4c6f2c37070f83f7c0a7e05b905e28af9a586f3fd70294812dc1d1e0b8f181bc86ec752e3a3c9febce75c084a0f97023b8147c55760f95113e83e1c170e046707738fb2a73af24d702ab839dc16ee0f1f051f83cfc79ae2b3b121183e543056227c9e6bc1184178a05b9194b4935e178a38d79bab828dc0a1e042f072f8da5c4d2d375796ab8115c1f6e0f9f02dc8aa5a46af0a8702438b2325aaf05b918ab83c5c1e6e05cf154b4c55e772e365702e88103c592d3657934b8100417020bd71d4b8c77443ba0f8702338299c1cce056707738b8741e9a229716fc8dd9c76cd3b9791cb8385c7d76340691cbcc65c081e2abb07ca889f41f0e0b87194d4c65e6d2e05d1164b4fa5e1f163a9905254da5e7d762aba934bcaaec752f0595171e4aa5e1f5a347a994bc3eb46935229785ae829d47b792c9787d68ad9a692f0aad05368be0c412e0e17123d4825e08020409123d838440a220b11078b8115c0aae0ad71bb38e10c4c0e04fb077d82a5436820af307f983d1c098e0bab074582a1c1f0e0f5102e382e1c1dce0461153d89d0c7c860b97026c83a5c09d20fa509804af9e1ffe0a5505ab829dc0aee0f8f058f83b7c17be043f059f8fd9c152a05950da08131c1f0e0b87187383dd451ce0a6d056f8a9ec58f528e7895a8c84a61cf055f02368e9ea7ecf0fad17068ed9a6ecf29150f2d8d1ea76cf3d6715b3c385c096e05771a3d4f59e0802055d1303829541caa055505aa83d541e7a0e5707c783c040b020edd021e8e9ec1eea22471dd383bbc4f4e0fc5153d83e1c082e160117138dd4a4f4f0a6d113d4ee9e140a2f47165381184534e0f5f1e25829b458f60ade94d3c10241f1a0ac31abc887b43dae05a30548839ec0b12040b023287012594f04090cbd82b7c14da2127143487d4415f605fb05fd853140be6040b0705855e41556054b0fa582fc40b920b05022c86ae2424f23c7131387d425c4f0a8d02a68dbb24c4f0409027d83bec17f614c5057983fcc1c160b4b07458286c0a963687028a82fc40b920589022483b44151a375291e3c580417ce0417054383e1c1f4e0b8707738158c0b2604fb057d83bec17f60af302f983fcc1c160b4b07fd82c1c1436))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xf8f076f810fc0b724490bc28c16e480a260510521810dc081e5110b028cdcdcaa21405182e7881baff236591076b83bdc169e0edf02bf83dfcaa227de10a3583f6c1476053b057983fcc1c160f8b02658282c37e20bad18fb83dbacb23040124c881504166e0bcf2888526460aba0b932648814f41f460463051b8283c1e7e66911afb816facd230f7502b991204155a0a6d073f82f14092604fb05fd82bcc1c1604f32260532460802449105c081104a221449182ae92244147a0bf7288852246fe220f7512178d7dc0b067510bf88c100408127d11072082f441fa20e7707bb95444178a3b5d07c583bc4155a68c102308cebafa235e1126888157ce9014d1185e295f02ea23323b3af055446abc2691102e88385c096e5e10b488d8444166e0ecf2888cd7dcfbc16111b70883f5c1fee5e1182b999782dc230fff3308817dcb42227aeb308da8441dae0ef73a40568461eea7de0b508c1004081253e105e883f4409120e77070782a04161205731afb890bcb7c26be1346081184178a33af07c58292c15e60ff3028583f6c1ff60a7b3df083e3449ae04f6bdf0c96bc6b5d5be185568834ad7c30a8d02a69630409ed53e1aef08f0ec089a7de182b99e782bbc335f73af083854f3c175e182b991782abc30497366059786178a45e195f3884daf3c30bc528f083b5c169e057f3a40547860aba0b9307ff919841c7a054305a182f5c1f3e0a3f02ff8137417ba0aff075f9a584170654810556829b414fe796132b08e1141f16044b02a582bcc0be60e0b029582eac08d60b6b05fd8d1accd422c8d07438111c0b0e0a4707538129c09de0ab105718ee141cf20493050283b8c46d23a8305fc816bc0bca23dab2b0c118468d666a0bcb0c3f14670a04eeb4b0c732c48760fbb053d82bcc1fe604f305258e6f4a9020aad05368d6dc14fd46618200815741ffe5da1059482aa4162e0e8f05c78133c1f9e044f07879e184155a0a6d2c308153af0c3373f34605618608120b933e6082ac415c6056b05b583dac15e605f3070582d2c1ff6044b057d83d6c1de20493023882f8c1c5a0589056982bb417995da187ff9d6840bae2db6bad0c10040812748107088144408ae0557071b83d5c6fee0f8d026b91c0414da3497056b8b064d0420596b350c157417260fff051e8290c09a60bd705fb83e7c0afe05ff057f9a304155a0e6d0536815cc178a50a10da08131c1f0e2a7b1dc254286580a04ef058182ac415c63b85179e96c0454f6049307df83e1c1dc604c707638389c164e04170b00814bc14127c213310813640b8e0bc705438161c1e4e0aa705a3839e41c8a3a83058a82b94310e357b07c483fb417221486b310c180416ba0f19074c816640bb204c10734816442a625cc0be10c2d74090e0e4705438151c0b8e05e7056c813640ad23282b410c3f6c14760e3b057983fcc0816042b02b5813ec140e0e6b149d55f068f82043f139b51f060802055d07ff815cc4e6e0a55072a83d5416ae0577058f83b7c17be0b3f07d696b0415be0a6f055882b8c1f9a0a5b072d82d6c1eb60af302f98102c1c16046b07fd82bec1c560f6b149d56b0614da68c1164682e1c1f0e0e4d1f8f8a202f9830ae311b257306a5020abcb660c28440a2e0a57021b814dcf18144c182a58d6daf18305b91fd756306178a343ab460d3d0417460e37070783f3c14be0b3f02ff816e4e9014f4187ff9b604d6820425052b811dcca82059eb5a0c3ffcfa82053702878397cca820efebea0c3ffcf2820437020783e7c15fe6541994e8a6ecb881794182b9981040b727e4105088145c092e0b573a405f9061ffe54413320817dc099e0bdf324059906a48205d1025b815dc701e0af71b218e2daa4836c413d80884ec1d2a3a6eae20c2e1c87016c4187db83a3c163e7480aa20c100408120fff07c0811041c220511070b8a03c0bad6041825c81654172a0fff07dc82a5cb70205d1028b83edc74de05f6adc0c3ffcbb020497025b83a3c74de04cea1c0c119c1dce6280aec0c28bce9016d818546816e41ffe458107268167a8b030fff34c0839341dfd698187ff946041c9a04cea8c0c1004081276810220838440a220bd71bfb5da061ffe4681072682f7a8d030fff35408393415fd6a8187ff9d2041c9a05f6a940ca7dc15cd628193a18d1bc141a049515f182ad44e49748182b999202a903588119bf59206178a39b6a240c3e6456fe5881b3009bc040afe608107c68ea3ac1030bbf02a68eadc6c6e389eb780c15ccdc024b012d8083efc8e03054d181b5ec06152a6900ad80c3e3446be1b5aa580cea3c151a6501054a83a5451460f871df68119c1dce2c8d163759406d20271010b008debc4539690182ca89d4c7e3d7101945183e1c77da046707738b23470d56e0187cf82f14751e0a8d198f598060aba0b9307d18118c14c60b53072f83dfc15ba0a5336008c54c6dfd6c0185a282a541f8a283d05778287c08fe057307d283e3467fe1ab1027983bcc15e605f3027d82bac09260f7105c24cffe575e39af15118122c15160af302f982d2c09d60b6b13ed840ec63ed36ff82b98bdfc368236af141e8580408fe041707c682f146f6e0f87058182e1c591a266e97bfc131c1f0e0b8707738b9ba56ff0bc519bfc180416ba3abf026a82b541e3e05df051f83cfc7f8621bf0230816e40ae633bf1c3f83f140bde380f128f8137c149a3fd69c3fc92bc701e1601026f82f9c149a2637054382c0c1f4e0bf499dfc6d041e8e0a8707d38e03c09be0a4d131b82c0c17e921bf9a0786d041e8e0a8707d38c9aa757f055d05c98cb7c1f46046305318397c1efe0add07ee82ebc1772373f02b98d4fa6e7f2c8d05c383e1c098e04170da0858041c9a3bec9a9fcc57c78962abb023f82c0c1f1a05b91d6f83f1415de0a1f1aef8c0fc15a20ed1024882a443cf60fad05798b48a607f1ab107b08298409e60ef30bdd82bcc0be604fb05758124c1ee23db89aefc122c15160af302f9814ac09d60a2b05b58b47c0bca3d049d6fcdabc786a3942996fc15741726) (ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2c1936a85cd461fb60af302b582f1408de0ab1177c5b5461f5a0bc51f61811baaaa35a512ca8810fc17fe7850aca8dc5441f1e042f3c285c54682a2057702879e14282a30fff272883bfc17be7850a728de944cca20b3f3e2859946f8a20ba33c285e9460a6e5c50ad28c3ffc14220e17078b8175c1fae0e373e28c16e4ff215c51bc2882d5c0aee) (ReplayFast.packedGroup 1 0x1ffe48d102948125c096e0a8f026783b3c1f9e7c50a468c10241ffe575102e882a240a2e0f3702fb83fdc1c1e7c50aba8d55441c3e0b9f022f815cce6a2)))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 8 ||| neg 12 ||| pos 16 ||| pos 22 ||| neg 32 ||| neg 42 ||| pos 45 ||| neg 56 ||| neg 60 ||| pos 76 ||| neg 84 ||| pos 90 ||| neg 96 ||| neg 103 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| neg 12 ||| pos 16 ||| pos 22 ||| neg 32 ||| neg 42 ||| pos 45 ||| neg 56 ||| neg 60 ||| pos 76 ||| neg 84 ||| pos 90 ||| neg 96 ||| neg 103) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed33Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| neg 12 ||| pos 16 ||| pos 22 ||| neg 32 ||| neg 42 ||| pos 45 ||| neg 56 ||| neg 60 ||| pos 76 ||| neg 84 ||| pos 90 ||| neg 96 ||| neg 103)) (b8 : f 8 = true) (b12 : f 12 = true) (b16 : f 16 = false) (b22 : f 22 = false) (b32 : f 32 = true) (b42 : f 42 = true) (b45 : f 45 = false) (b56 : f 56 = true) (b60 : f 60 = true) (b76 : f 76 = false) (b84 : f 84 = true) (b90 : f 90 = false) (b96 : f 96 = true) (b103 : f 103 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 25, 32, 44, 65, 85, 90, 113, 121, 152, 169, 180, 193, 207] := by
    by_contra hno
    have : (neg 8 ||| neg 12 ||| pos 16 ||| pos 22 ||| neg 32 ||| neg 42 ||| pos 45 ||| neg 56 ||| neg 60 ||| pos 76 ||| neg 84 ||| pos 90 ||| neg 96 ||| neg 103).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 17 : Nat) ||| 2 ^ 25 ||| 2 ^ 32 ||| 2 ^ 44 ||| 2 ^ 65 ||| 2 ^ 85 ||| 2 ^ 90 ||| 2 ^ 113 ||| 2 ^ 121 ||| 2 ^ 152 ||| 2 ^ 169 ||| 2 ^ 180 ||| 2 ^ 193 ||| 2 ^ 207).testBit k = false
      have h17 : (2 ^ 17 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h25 : (2 ^ 25 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h32 : (2 ^ 32 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h44 : (2 ^ 44 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h85 : (2 ^ 85 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h90 : (2 ^ 90 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h121 : (2 ^ 121 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h152 : (2 ^ 152 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h169 : (2 ^ 169 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h180 : (2 ^ 180 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h207 : (2 ^ 207 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h17, h25, h32, h44, h65, h85, h90, h113, h121, h152, h169, h180, h193, h207]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 25/2=12 by decide, show 25%2=1 by decide] at ek; simp [b12] at ek
  · rw [show 32/2=16 by decide, show 32%2=0 by decide] at ek; simp [b16] at ek
  · rw [show 44/2=22 by decide, show 44%2=0 by decide] at ek; simp [b22] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 85/2=42 by decide, show 85%2=1 by decide] at ek; simp [b42] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 121/2=60 by decide, show 121%2=1 by decide] at ek; simp [b60] at ek
  · rw [show 152/2=76 by decide, show 152%2=0 by decide] at ek; simp [b76] at ek
  · rw [show 169/2=84 by decide, show 169%2=1 by decide] at ek; simp [b84] at ek
  · rw [show 180/2=90 by decide, show 180%2=0 by decide] at ek; simp [b90] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 207/2=103 by decide, show 207%2=1 by decide] at ek; simp [b103] at ek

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
  have b8 : CertH5.Sinz.extAssign p w 8 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b12 : CertH5.Sinz.extAssign p w 12 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (12 : Nat) = CertH5.slot 11 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (11, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 11 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b16 : CertH5.Sinz.extAssign p w 16 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (16 : Nat) = CertH5.slot 15 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (15, true, false) (by decide)).mp ⟨i, (coord (q i) 15 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b22 : CertH5.Sinz.extAssign p w 22 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (22 : Nat) = CertH5.slot 21 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (21, true, false) (by decide)).mp ⟨i, (coord (q i) 21 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b42 : CertH5.Sinz.extAssign p w 42 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b45 : CertH5.Sinz.extAssign p w 45 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (45 : Nat) = CertH5.slot 44 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (44, true, false) (by decide)).mp ⟨i, (coord (q i) 44 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b60 : CertH5.Sinz.extAssign p w 60 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b76 : CertH5.Sinz.extAssign p w 76 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (76 : Nat) = CertH5.slot 11 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (11, false, false) (by decide)).mp ⟨i, (coord (q i) 11 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b84 : CertH5.Sinz.extAssign p w 84 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b90 : CertH5.Sinz.extAssign p w 90 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (90 : Nat) = CertH5.slot 25 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (25, false, false) (by decide)).mp ⟨i, (coord (q i) 25 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact Packed33Bank.L1Data.block (CertH5.Sinz.extAssign p w) result b8 b12 b16 b22 b32 b42 b45 b56 b60 b76 b84 b90 b96 b103


namespace Packed33Bank.L2Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed33Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x71303134089a084c004d0fc6c1f180f1a1b8d05c601c6e1d8c0d8d0d4e81630263607fc1bfd00c682a707a3783a302ff40d1a1a8c0a8d80a307234191a048c088dc0538011a1f0d07860386c3618161a030d0e860686f814302434021a1e0c0e0d0306c1418041a1c0d06060206e080c000d0ffa83fd01fd61bf403fd05fa80fd077d7837d017d413ea01f41ef583bd01bd435ea0af41c9dc3bf805ea0dfd02fe0e7ac19e809ea0c9d047a007afc3ee81eea07750dba04fe8127601fc0b7501ba8227075d706ba02ba825d402e83ceb073a004e87bf40ce81dfbc34e814ea02750e3a063ac08e80dfa0875003a0fdae0fb41afd03da82bf06ed60bb402fd01da876d073f7c19f809fa0db502da04da806d61eb40eb5035a86ad02ad7015a0e5a832d40968116b078e005a87cd41e680e6bc3668166a03350e9a069ac0a6811fa0935009a0f1ae0e340635038e828d008d61c340c35021a820d000d7f0fea07ea81f5437a817aa03d58775037540baa09d401d5c3da81daa06d50d6a056ac05a839aa0cd5007e026af046a006a87d541ea80eab0daa05aa80d543aa81aab81550255402aa1e540e55819507df434aa0a540255f0e2a062a811541ef810aa005587e503e540f2a1b940b95c07283b2a0d9502ca04cac03283d2a0e95034a0d4af054a014a872541928092b044a004a87c541e280e2b86c501df4162a03141d1586df034540a2a09140b7df8045078541c2a06140a15010ac3828182a0415040a000ae1fe40fe503f280df06f960be403e50ef28379017978279007943afa1ee40d7d815f03b940dca1ae40ae5c12f805ca017d0e720672c09c811ca00e50fb207b2f81d906d9416ca03641d6583590159412ca01640e65c0cc83cfa1a650532073ec04c838ca067d06320232f0432003287e941f480f4b0dd205d280e9434f83b4b836901694134a01a41ea583a901a94354a0aa41b1dfe02a41ca50652812902294014b0f92079281c943648164b829f02c74064a031c1d25809f034940a4a09240125e1e241c7d071281890289602241c25061281090209700120fe283f140f88378b05e201e2831f43b881b8be05c409c500e287b1034741d8b03620d6282b140588398b811f03314098a087c08c58147003143e8a0f440745e1b440b4501a28751035160544091d04a28047005170f220722819143488148b01220e22831140888108bf00220fc283e140f08370a007d82e100e143b0a0d840585c1308030a1e8507420fdec0d08350a0a8501420e42f0642024283ef41108010b0f82078281ef40e08360b870703074083a1bbc081d800703fb40fda0bbc0b05f0df60182874141a080a0a0905804100ef43c0a0e040605c1408040a1dbd0e0206dec180817da040504020002f0ffc07fc81fe407d83bdb02de06f686fe407f03bf3837e017e40bda09f809ed807e07be4137a0af802f9fc037839f20cf90f5e027c83af608f800f90fbc83de01de70dbc05bc80de43af01af302bc04bc805e43cf01cf3c0cf034f20a79013c0e3cc18f00d7a06ed0d76023ce087800790fdc83ee06af60abc07b90ddc82ee02bb7c07703b720db9017602dc826e601b81eb9075c81ae00af70d5c055c80ae41970097306760276822e411d80173c3e701e7207390d9c059cc06703a720d39029c049ce01381cbd0f1c838e018e60cbc0a39011c870e012f7e0c380439041c800e07f641fb30fb6045e802f40fb037b382f600f643bb20dd805d98276007643db20ed806d9e1f3c1ad9056c80b6073660cd80f6d026c823600367079e0fac83d640eb036b305ac01ac875641ab00ab3e095801590f2c8396019661a58073d052c809607167062c022c8216400b03f3307cc03cc86cf437301733c0ed807321d9906cc02ccc1678133201990f4c074ce06981a99054c80a6072660c980499044c802607c67fc1e300e321b19058c018c874660d180519048c804607867070c030c828640430067b0e9e0e0c8306408301033c00303fd20fe903f4069ec37d036da03e90ef406f4e05e8053d049e827a007a6013c1ee9077481ba078f7c35d015d202e90e740674813a608e800e90fb4838f03da703b401b686da416d006d30eb406b4815a412d002d3c3cd01cd206690d340534c0c78347a0a3d011e0134e1c680c690234821a001a61fa80fa903d486ea070f7e0c3c0ba901d4876a036a40b5304d400d487aa41d500d5386aa075b41ada0aa802a9872a032a4095208a800a9e1f280f29039486ca02ca603281d290694814a024a700940f14838a40c50087b0514041e808a438501853e04280829001487f2000f41f9303e404b686f24179007938772037240b9209c801c987b203b240d921ac80ac9e02c81fdd066481320232600c81f4907a481d206d2705a401a4875241fb802db06a400a4879241c900c93f86920292404921c480c490224c0fb8109200490dee05eee1f8803dd0eee837701e261b880b8901c48177076278362016241312018809dd807707a241cda0e881eddc0d1035120a8901440e44c19100912088900440f84f83b703c240e121b080b090184c3a101a12050904840084e1e0806dd070481820282602081c090604810202027800207fc41fe207f01bf180fc077c41be205f009f1c03e035ba1ef107780378c14d815ba1af105780178fc39e019e204f10478007887dc60f7007710db8809b02dc701b80eb8835c40ae012e300b80f38839c40ce034e3c05b814e202710e6e066ec38e018e21c6d04380fd8e07b00bb1026e831b076c60db005b104d8806c07ac7c1d600d621ab102360558c056010da1cb106580258e08b000b10f9883cc01cc6006c1fad0d9882cc0237780cc074c41a6205300931804c078c41c6206300a31c04601f5a1c3106180218c01b80f5a083100180fe8ff07e80fae81f44175837a203ad82f400f443ba21dac0dadc0b58135a01ad07ae0f56c1d580ba209d100e80f68f0768036881ab43558155b03ae0156872b435a015a380b40734419a204d008d1803403d440ea21b501b5df05a801a8875441aa00aa209518054079441ca206501a51c14a004a20b5d01ae0e28c18a008a2085100280fc8f07c80eae81e443720172301c80ec8836440b201323806407a441d2206900d5d86a401574152202901c91f832401244112200901f110788c0e20115a00ad0d880f96e0f2c072d0d9682c4074460d100511048880440784782cb00cb41c220610095d82840084438220c100411c102000221fe107f003f0c37c017c203e100ae0ef0f879701b8435c20ae002e10e70c3a581cba0ce102700696e052c092d0096803807d860f60065d03b086d802d87878b038b406c21a5c062d828b075841ac205600961c02c03cc20e61052e012ec0cc034c20a6101300e30fe0c601c5d06168218001843f430216041683e8400583f9b83f30317407421da00da181680268403421ea0045de0ea00bcd01e6877301a860dcc05cd04e686a802a8701500e508328403983d9b025007668217400b83f3be08a000a10f9083c801c8436430590019083e743a401a438148078841c4206200a218088070841842079c1b9de04200821001087f003f0607c01bc105e080f00770706e002e08270403803d830760036086b0415800583f0e60066081304118001821f4183d006d041682054c1d41c1a80029a094100a00f20c1c800c821a4105ce0520f01200e20831040880108300200fc083e040f00370382e000e043b020d80039d81600260403021d9c1e81f06ce074081a0435000b3b0726054080a043900190381200267411020a4c008187c003c040e021b00019de1e9c0e9d034e82c000c061d000d01012681400240700800f0083804140004030e0006008100410000003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb9b0bcd87e6c16e61f73067982bcc159608ab06b585bac3bd617eb0bc58772c11d6161b05958226c3c960dab1ea08ec242c3a28c9136487b8413aa17710f5e8e524154a0da90462822e418f126c9926487f943d7a1dd5062a82b342c9a173106d449326163216a9060b4a3267e920af11064c5cc4182d3f498f7087b5413aa1ebd1ca4836a42e623a49063c87a3411721fe305e64e526148a0da894a4c7b143f86278890a4c200413e233091b24c774417a20cf09d24c358c2d260b9b0bcd87dcc19e608eb044d8d60413aa164c9824c84043bc609e89fc4c31747d2217929bc4cea2418b92789862e833643e9608cb05b987dcc2e360d9b0ff58328c5313169318c4c7cf42bb92189862e85e4c3e7a0d63144482d4a75130c5b0b2d82dcc19e60d9b040d8d84269130b911244c58ec13a1388986c882a2251131ec50fe18328c19b2171b1b84c2dcc3e9527098af18c0c276130823050687a8a6613080104f88317440a216f10f788a6c416e608ab0bf58316c2bba380905cd85e6c3f361f73067982bcc16b60b2b06d58c1c270130801062e85e4c152616930f9e82af41ac60b530fe18578c1946089b0679826ac2faa1dd5050687a8418a921f1852d82d4a7de308e7056b82f5c3fae0d370b9b8235c13ae203117588de4440a23d709c78c31742f261f0b064582a2c16e60cf30f7985c6c1b36081b04ad8c6427ae3080104f8831742de21ef111d88366c1736179b0fcd82dcc3ee60cf3057987c2c115617eb062d82d6c16560dab0aee8c1c64ea2160906d887ac413021ec11dd8c5f543baa0a0d062a48ec618ba169314d882dcc2fd639b18fb1857725363080112a8886c63d623eb18598826025d63179305e18a7445162205106b9823cc16e60cf30b8d8366c2cb62ad09458c5bc43de2333106b9823cc16e60cf306cd8596c686133318400827c418ba363105b985aac1b3609310549858243efa1eb117e84d8c613e20d4b0fa5824c42c1216c51e18c5d2476412c318f508775268631793054985a4c13c6303185b182d4a406334d105e189f425fa309810f60877524fa317930f058342c2e160b73067987bcc18b6089b042d8ab4253a317930f8582a2c16e61ef30b8d8366c12b62ad186518cb461526169304f18b3462ba60b529a68c31743c163de1062e85c2c75221ef30f9e8216c2d25275184f885e4c3d120989055287b1416a60d6311504954610020c5d0f0585aac1b360a930b498914419e60aab040d85774157a17d50eea828347221245184f88322c2c123051849887bc240a308010fb082b8413013791862e85e4c1ae608f30b7982dcc19e61ef30b8d8366c2cb60a1b18c8c5a4c2bba3e918f9e8358c6d230ca31348c7f0c16a53a91862e85e4c3c160d0b0b8582dcc19e61ef30bf58316c1136085b0aee8328c2d261fc31d88c358c16a52b118f0585bc266230aa50685833cc16552d11852e8c704144631e09c88c7a843d9a0c549888c29743f7a3a109f08c2c2c5c230af306d54d8462bba26118fb185a4a74230c7d05994a846180209230ffa85ecc3cc20c2d066a490463e3215d905cc82662602316690ba24804614ba16990afe87c626fc309310b0449f86147209d69df0c33cc2f352be18fc987bb4126616749ef0c577416e617ea9af0c328c4bc332610bcd4e78617c615dc94f0c2d8c2d2531e18bfe85eca43c30cf106798342a5dc31fe50aee4db8619c626e18b988793275c30af30f254ab8659c20b9a9970c2dcc1b3522e186cd8f38616e617ca9670c7dcc11d534e1856182cca49c30d3b1e508776c3dda20e18693821727ec309c906684bd8610ba1eed1e3049d863f2608db0f6d8336c13b616270f338848474412561852e87bf42dfa17b298b0c2e843da1216185ea8f98611360cf304d54d986174226618b8e85f2274c315dd06a18268a64c30cf3044d489867d020a889e30c2c743da52c6184ef82e442c5d24618af887e4c2d761f0704938799c74420a890fce82f243e3a0b65069987b4a7b4308af05c8821fa6b43099106c8824ba734315f11550827442c760d3b066d8776c19760d271b104aa8618020da115e048a8612860c329e50c57c43f26163b069d8336c3bb60cbb05338349c15121ed30f8e87e7276431e99066c4ac8618020a5d0b728279413be09ed042e88f0410e929218b6d82d1a624309db0f83484863f3a1eed1710c7c743da536218544877243f393a2184938799c64432c01042e4888619b615fa9e10c772415112c218af8824ec2d7626010b684a08613b60b7a9810c200413421ea1057c4bf0613d21f589be0c23143c0a1ef89de0c5784578317e105a04cf0617ca16b491e0ccd04168d3dc1849e836642cb2087d042c4e706103629c186798596a63830b1d051187fd27d8317930fc987b0c3f861ff505a982c7413a61ed29e60c7b143eb12cc19cc08f50269830c5d0aee8315463021fea9860c2004680209f09fa0c33cc11e52f41849a82ad26e8316db0f7d49d061002088106ab8f502668316db0f1348d0611b60b409ea0c31742f2631410bc18e9046b020b5298a0c31742f260aa30f5182e0c4c830c7305a94e90618ba17930bc182f0c2bb93c418b8e82a2258831f9d042e891062e3a09ed05444a1062be20829051482a227f0309f119c085e4a6f032c010fce49e0614ba0a830f81824f267030d530b0448e0613e21793060482d4a6b030c7304a18268a730308730fe187a8a63031f7306554860616e616ea9f40c336c19752e818aee8da0613020a1b0f7985bca55030b7306cd82a4a45030d43065a4f20611060a989640c7c346101348186a185772490309db1c40c799c58023081849d85aec124e2f0184e887b444e0315f10fce821743b9223018f2482a227a030cdb046d4b4062e0a0b03058c49406148a160505524a406147217589880c7b1442031fc3056c4f8063fd20b409700c5aec6c031ed11300c2d4415113a018544859441681320184628249411721fb89600c90043f253401940082602480316730f3987b4a500308f306798322c2c11) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa3119bac28bc46eb15f1059c82e4413a2163b0f1d8336c2db60cbb05dd8d3941511367584f88bed43d121608953ac5e4c3e160a8b05b987bcc2e360d9b04ad8328c2d2620758fe182f4c16a52fb5975a87dcc1816090b06258232c3e360b9b0f78833c476120a930f70829442eb20cf904f44bad613e2088b047585824556b178906264cad6194625e10b494f2d62f263d350552824ac1656172b05b9833cc15e60c5b0bcd8326c2d260ca30fe18c0c2466b09b10b044f4d62f261f450b6287b14118a3d550b9c8a3544daa20350b448a0d43ee6178b0b658772c14b617a9045c82d4c2ec60c78941ac8154606b16b11dea480d613e216090f858df5616e60b8b05d44ef56180215f11b6a8336c2c7609d10f6887a4416a20951054488756168216bb176ac276c3db536d59572857c24dab3cd50fb987aac40aa17710eea4f35613e2088b0bc5858243c6217a8946ac7b843baa09ab05d5833cc3de6089b04a58328c16b20d1891aac7dcc3d553d558bc98b15464aa1f7305cd85a4c16c60b53062d8596c16e60cf30ae587b2c78a932558b658772c78ab320104774b15670aa1dd5182a87aaa70ab1771102a8c1563ee62d94902ac7ffc3dd60beb0f8d87a6c17363b09054985874139a0c1296cac27c4111616090f18823ba532b0801062e85e4c3ffe2dc5069482ca43dce15e7045b82adc3e1e0d8f0fc78353c2e9e08cf066787b3c139e0b0105ae858a4734a0a930b4987b8c73ca3be5170a8328c2e360b730fa587d643d8a3030970ac5e4c2ba60b530f6287d643e96221585b98246c2e852c158f68858ec1a760cdb0eed832ec14ce0d2705448b00413da179c9df2c316c14b60b730fb985c6c181608cb1d848af1273cb1ec3041187f0c7b4a0b730f05828ac1256173912724ab9619761fbb054485c7416a217c89a72c27b41a9124e584f885e4c46ca1e2505e989e9416a60cf1052d87dcc181608cb1ad248d962be21f93055282c3c3e8a08c505c885a3c13a208850b1d878ec1a760cdb0b6d8776c19760a670bb382d1c110e2c0105b28251457c20a890f6987c742f6527a584f885e4c3d120bd311d2c2ee43c893da58bc98b69618b630309ad2ca4042e920a509cd2c27c42be217930fc98366c2f360b7306798202c3e161f4b062d82cac11363b090b9c8af143f860b5304e98c0943e8a16c50462858242d1e1689058782e4413a22c210b1d8276c19b60b87065d87eec3e8e0a670bb382a2458021ed30f8e82d442f920a7116888fb043ce20cd49812c2a94148a0c8e9fe2c27c42d8a1e250b048262418652bc584f8823643eb20cc905284b716100209f1062e8d8e45f0a1f010f08824443fce0d570b008aaa41786165d1162ca3141b360b730fa5823641ad235449462c31742f260a930b49823f413c608d90fa58232c16e61f731a5c8296c59a135458bc98366c1736179b05b987dcc19e61f4b05658316c2f161dcb044d8336419461ec50f128231416a608b90ae982ea410f20c1697c2c200413e238851d4289764730a20510ee882f441b6e203106784e6162f260d73047982dcc19e60d9b1a5c8596c65a13a85862e85e4c1746160f0b498b21640a20d9b05b9835ca710b0c5d0bc98c4144e0a25d905d18d4142d252705862e87d7466092b05901882bc2660b0c5d1482835f45a0b0a931a82c216c3de6170b0b784a4164fa216f09882c200413e20c5d05e88abe44bb22e79100282dcc3c1616ab06cd82a4c2d261f7d0eea87e343de120058bc9835cc3e160c5b0bad8f6e44fa21ef11968827c42f26179b067982cac126216090fa482324154a1fd305a98278c3d652af98400831742f260ba30fae825bc2d260d9b0bcd87e6c10b60b73067982bcc3de60d730f85822ac11360dab0b858ec243de209311fc0836c43d620c5517e84b9e613e2179312ec882e469720b7306b987c2c7b720ca313e88226c19361ef1067982bcc2f36172b049885a4c2c120bd311dcc7d2415493db98400827c418ba0b7d06be82a4c3f36085b057987bcc1b56170b0eea87bc43d8222b984988f2e613021eb10b044d2e618ba171b06cd8328c61730d7d0549482e618ba1793169c8328c1afa09c305498cce616a60d9b1e9cc2dcc18b52d398bc985c6c11360b7306798316c2f360b5304f182a4a6c7309f1062e85e4c170617830fc18295c3fee166f065185c6c11360b730679835cc3e161f4b0685881442de21ef10498858243e9235d98ba4833624bb31793155487f9c1b6e27a913cc85a4c1b36179b0fcd8216c16e60cf3057987bcc1ae61f0b045582c6c18b60b2b044d836ac2e1620510b7887bc44ab23c5905a98308c141a358092acc200413e20c5d065187a8c117a0a0d0eea87a8418aa2a5984c0836c42c6216089e2cc200413e217930be185acc154a1e890b0487ac413021ec1133449e6610020c5d0bc98358c3e7a0abd0b5e8238c493220511e8c8cc6413021ea10eea85aac13560dab05b9833cc15e60c5b044d87e6c4e3124998bc9835cc11e60b73067985c6c1b36165b138cc328c76330a930f9982d4a6633080105008c8627a331793158882dcc18b60b530b788342c2e160cf30f798226c10b60ca30f9982a4a643317931a748a7a44fd20b730b5585c6c1b3617d50eea8328c15260a0d14b449fa613e21f0b0455858243e920db1055282cac19e609ab1dd84a7a62f2616310f788782c1a160b7306798316c1656089b05a982a942d660ca29a74c27c46ed21e8906c487bc41382090b0fb9827ca6ed317931fd48328c13460a0d133482dcc2d560d9b0eea82a4c52d31ecd0f998315416a60cab0fb98296a4cd309f10bc987c2c11560b1b0b048308c1b621f33062a82a4c3baa2e110fcd4fea63e362fa98fb9858ac3c8927a98400827c418ba15dd0bf58206c14360b73067987bcc3c160c8b0b79881445d5316f10f7889aa6126221b10b044aaa671e220311bc88200413e20c5d0bc98de2442921f010f08824442c020d010ff88a52416a625290aee85fac16e60d9b14f0494a63ffe218904a185a4c1b36) (ReplayFast.packedGroup 6 0x16089309c58341a8632129509cf78c4c2132138bea8f98413453c138bac87d6410460a509209cde4471e234d11984883243de13fe38bc987f0c748227e39ce082d4a77c71f4b0bf58e90419b123e385b985c6a7bc7085b16f1c7bcc2e161ef092f1c200418ba30e30f608be8c16e60d730fa585fac13023a410aee833a469c6366314824d38e13e217930f42836143eb130e384f885e4c46c61e8506c28202414a625dd110a8e4f246c727a905e18b98a5ac7080104f882a043ba20bd1060487fdc2c1e2b049731c9f443de136639bd18366c2f360b73067987c2c400a089b1edc8328a48c70c5d055e822f460c7169312f08268a7f470b7317d1c366c6f471f8d0b4949e8e7de22803154e4ae8e15260afd06cd82dcc3c352da38be28c28a6b470c011d108276c3db60b410f48827442c760d3b066d8776c14ce0d27191048a8e2db61f3a9e51c7b4413a20b511c444928e13b617c69c51c2544168128a38f6d82d02614715f10f04879c477a92f23862e82754157a3a410f514ac8e102a09809991c2ec47a452323860982a4a7a4717b106094b48e3ec61ebc9a91c8af41ae52523862e8ff0c3ec2205106b985dcc2de60b730fb987bcc2e360d9b06058232c14363b090549829442bba3a41047e823627f870c5d19218f374118a30c3154187dcc3fd615dd1d208eb0c3baa1f7d067e8265415260d9b05b98202c3e962bc49d61c5aac1b560b7305798282c16161f9b0b7882a4c17c60c709861c200418ba31430eea85aac1b560b73057987d2c2fd60b0b0aee8e9042de20ce904508236262870801062e87e543d4215dd0b788e90e2fd62a4385b98782a6487080114418231467063f830bf582dcc3c1616ab161885bc27f070c5d0aee8e9043f2a0ca31f308775267070c5d154187dcc3fd615dd1d208d2e419460b73044d8282c19e60d0b04d585e6c59052a838b058242c3d560b9b1641c5bc43baa0a930f66831c251070801062e8977416e61e0b052585aac2e360d9b1a5c8775476120a930aee87fac14361f730f798302c189608cb0b7988f7469820a5104c087f8c3d9a17590578827a42d820b189401c200413e20c5d0bc985a143d0a098506c28245c14ee098f054f8797c2ebe080905298254c3d5e2bdd1c9e8d5f44bba0b730f0585aac2e360d9b1a5c8ec24152615dd0ff58286c3ee61ef30465832ac2de620510eea88f7418aa1ecd04c082cc415e1357d862e85974597a2a7d1028835cc16e60d9b0b498238c2edd3a7d9410824ea54fb0801195e898441b360b9b0bcd87e6c10b60b730fb9833cc15e61ef306b98202c109608ab0b0d8226c1b56170b04c08ec243baa0a51062a85d643ec61ebd0b6087aa415e21fb104f44caf63e9622bd85b98f2f61b362610965ec7d84467a1f4b066582dcc19e616ab06cd820ac13361dd5054985e5460420c12919ec8f743baa0dab057987e6c4c21393d8ff28200418ba25dd05b98782c2e360d9b1a5c8268c2d2615dd04ea87fac14361f730f798232c2de6081504c087e3415e208a10b5085d6257bb3d5d110a8977247bb08010550826842eb135dd865087d624bbb0c5d040587d2c2fd615dd1d20833643eb20ce9047e82944152625e11d844f37618ba3a5d05b9835cc3e9617eb10288f9742bba3a410eea87d641b5608fd057987e6c15253d5d862e87cf4197a169305cd87dcc3b9608790bb74f97618ba15dd1d20833f43eb13a5d8400831742d56171b06cd8ec24152616930f9e896743efa15dd0ff58286c3ee61ef3060585bcc40a217d50b9189e2415420a5092cec77542baa1f61102885c8c2ee61f7306058232c14a20cd8954ec200418ba1fff14ca85d943eca08e50572827743e2e0c9706bb85ddc109e1e9f05ef87f7c187e0a3f049f834fc1202170106ae823741b5e16291d668dcb44d5a30ed127688fb416e6092b0b9c82a9413e217930fa287b14118a0b53052d8256c3ee61ef3141a82a2c2d12160891f6c5e4c1016084b0fa58316c16a61ec5055282cac2e560cf30579826ac2f360c9b0eea82a4c76121ee105288c12249db320d0f4c8cf343ed530ed84f885e4c3ffe33ad1fd682d4c6f5a0b730f8585bac3bd6169b0b0485a2450da0aa50fa2823141ab20ca3044d85ce419e609ab0bcd8575415260a0d060985874606a09cc9436c2cac19e6179b14f04feb618b60b731bd6c24ac2e360ca306ac82a92675b1ec50fe18328c19360af30b9582a92735b179306a585d2c16e60af30b8d8796c6d2126ad84f88bf34615a2a750b0487a242f121e9906a582dcc3ed60c4c9856c7a642e860d4b05b98246a6e5b0b490b6288734108a2fcd1c968790c145e0b3905c888c32725b15f111e687f0c1946171b044d82dcc19e6084b0fa5826ac2f361dd5054987b842bc630490aef87e442e721e1d160a4bf362f260bd313e6c5a4c3d320d9b19e6c2dcc1a9523cd8bc982d4c14b61f7315ba8f3d2739b0d490f1d85b6c177521cd8552824ac5d9b0b731b66c352c3d3126cd8bb182d4a759b09f10bc98f7d43c862e0d05a4877c42d8a364d0552824ac1a560b2b05b987dcc19e6084b0fa58316c11d609ab0bcd8c8343baa15d5054982d4c3dc217230ef18bf026c9b15f10bc9821143fa6358d05a98316c14b60b730fb985aac11963cf50aea828c42e46228d066c82a242e721f91065d87b445b1b0cdb0b1d4d6363f8633750518886343ee6268c90c6c27c4121608cb1aec833c24d1b1fff0475857ac11da0c4c9146c364413da0d490b3a85eec3bb617469446c7e4c197609bb066d85f6c1ace0967160087b4c3dda0b329186c57c413a2163b0f1d8336c2db60cbb05a382a2413da16749706cd0343ee608eb068d85d0c641b17930ae985f4c10992c0d9490878ea681b0c0b06258232c3d561f1b0eea8575476121ee10b9182944578a0cd90462827a27beb17931e5a821143c4a2a751b3a82d2456ea20f51e7a87dcc11d60a5b05a982f4c45eb083304264f3d612161e9b05cd833c4152609b106d88304a41eb09f10fe18a2241946174910f08226a56eb))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x179b05494c21e4c0e0b409043c30042be208db065d89c1e16820a9105444ac1e12a21ed09983c57c42d760c7b133082a226a0f17390f684941e3f260d490bce82d1478c12107854a878827c0f15ed0f694b81e2ea20dae9b03c27b4744126078af88236c3db60cdb04ed858ec5c012c078f7687b4a680f08011aee83362700f0c5d0bc982e0c2f060ca29ffdc98442f360cf3059582a9277f71f630b264afee16320cf30b2548fee1346089b067985e6c4c2125fb840085bc43de233231f58487ee10b61ef30b854bbee114e093c9b7dc5954127926fb90b08268a75f7169910088cbee2d06093c917dc783419e61e6a967dc5eb43e2a0834927dc86041b3538fb8eed8349a51f71787041a4c3ee14ba0dad060882954710209db04238229c106a0a3505de824f25af71fff044d82a6c19e61ef304d5825ac54f53e7b84f6893825cf71e1d06d68295462263880953dc77543c19327b86008299c3cce0cdb04ed858ec3db609d1183dc7a441681207b8441824f27f770b1d0fce4beee19b60a669bddc200418ba21ab15ddc31742f262e3b1d9d8b2ec787617830fc1879742eba0ca3122d85c6c11360b7306798342c2de21ef10b188d46a5977080104f88784412220a570b00834046b663f6b05e18d78451893b3b8400827c418ba179305c18f0ec3c2209110b00834046b663f6b05e188b125c770801062e87d941202170106ae823746e953c3b8400880c42de21ef116ed858c46b66245b05e18e614130216a104508b6cc16e61f4b1b66823625bb71793106d89b6c5db624cb19d682d4c16c62e1a976dcbf34735a1e98936dc5e4c51b61fd30f4c8352c16e60a2b06cd8791471b70bb90b494a36e49962ecd19ad4836e6736395b12658cd6c16e6351b04a18e16a66b7179304958366c154a16930f628b34272b70801062e85e4c3fa6385b05b98366c2d261f3d1ff182cc448b639851462822841301245b9c0d8a92a70b709f1062e85e4c3e160c5b1a8d8582416a6165d0ba48a5226737080104f88317461362a750b0487ac42e9209b106d88a22479360b7306b98d46c1302165d0f608ad4a7937179306cd8d2e41526169305e98f64a6137179312658ceb416a62e1b06b18d46c16e6092b1a5c82a942d8a2e129a8dc27c43e161f4b0bf585824748216c51aec4b86e2d260d9b05cd85e6c16e61f73067987c2c16b60b2b1fe282a9270370801062e85e4c1602170110f582e0c2f061e53065185c6c11360b73067985a6c1a16179b0b788cc8c152521eb8400831742bba20310bf587fac2de20b730fb985a842f620bb104508366c11961e9b188088c8a7ed70801062e8e6ac3eca256b1525834a4165208cf1a9589cac4cd5256b84008317411020a570aee880c42fd63fa30f78499ae10020c5d1525834a4165208cf1a958dcac3d8a179304988f78c3de216930f0582dcc5b4927ab8bc985a4c1b360b9b05b987dcc18b60b5b061982d4a73570801062e8dd2c43570d29059487b9c119e352b13958dcac3d8a38ab05b98782c3de21e3106474e2ae2f260c5b05a982d8c2d2609311ef14dcae4e160aa49395c27c42f261e250f44859143de231cb0f054d4ae13e23c2b0b498366c10b60b730f7987c2c3e96170b0b0485bc42d8a17490bac4f0ae13e217931ee587bc43c160d0b05b9833cc3e161f4b062d82cac2c1216c50fac881d415493dcb8bc982d8c4d961e2505dc8db2c63970b730fa58316c4d221f589b65c28ac3c8926cb8bc98932c16a61ec50fe182a943eb2370904954932e13e20c5b04ad82dcc3de6092b054588c2a6e97080104f8831742f263a4b06408784412220a570aee8a5242fd6081b05b9833cc1b36165b1325cc0c42d253a4b90258a92e10020c5d0bc9826041ae6379105b982e0c2f06171b06514812e100209f1062e85e4c15ca0c3f1eb98cc2c16c62db305b98212c1a961f4b062d82d4c3d8a1fc3138582a943d120c451ef187bc43d320a93048582c2c3eb21de30fb982bcc13d2178b0f2587ea41631270b8595833cc1a1630509985c2d8c5a15230b8b0485b1415492d0b84f885e4c64160b53062d8256c16e61ef30f058366c151616f115d982a4a64171ec50fe18bbcc7bc61ef105498782c12160d0b05858778c16e61f73067982bcc10960d4b0fa5858ac16561e4b055287a643eb209e9058c836e43c892ef3957982dcc1456092b1ed94abce13e21f0b06a587d2c2c1209f117b982a9416560cf306858f0c42de12f7384f882ee43d320cd90ba485bc45f52090a9eb9c27c42f26169306cd82e6c2f36085b1ef182dcc3ee60cf30f7987c2c1a961f4b062d823ac1656170b0b78824c42c1216c50ba482a9477660b530fe18ec82776722f50bc94aece2c1209b106d88f64a7b6723a505524b6ce3c1630509ad9c31742cba1e5d04ae8357416ba2d631a688de442de21ef11ce98a4cc13e217b105d88d34c3d1223330b498366c1736179b05b987dcc19e60c5b05ad82cac4ea12333862e8358c3e7a269319d68f64c152529338400827c4130227130b088784412220d1114a487d8c2f261fff0b498366c1736179b05b987dcc19e617eb062d831ac3cd6089b1ea082d4c12860ca30411878341ada1eb49ce9c31743ffe0abd045e8918c2d26179b0679879ac11360ca30411828543fca1e0c9a69c20041a021eb117094a34e13b616bb14204834e11b61edb066d8276c2c4e1e671bc04ad4e100209f1062e85e4c69a216f10f78858c42d822e130b6285d2413620db1162987cf4128621130b498a52466712c5398c98358c4d260a931ec987f0c1946171b044d82dcc19e6084b0fa58592c163230489ec9c5e4c16a60c13052d87dcc3d3529938f2a820d2632708010b498b24c10b616c116f149a4e1b36179b05b9833cc18b6089b1fc44b24e2d261ebd05cd87dcc2c3528938fff87c342e1a0abe9f89c7ffc152e168d042b49c4e13e2331305048904a66272a130598820046a4609809a89c2fd44a271ed116c687d1a52273c410bce4c44e4946092c9089c31743e7a27cc9709c27c471e2) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd210f644febe18ba169305498238c13c615dc95d7c31742f261e0b049585c6c1b36169305498238c3dc61f330af1832cc13c61ea3048f85774101a0a1b0f7985bcc5e1e0aa49257c2b143bc62a81141b4c2be700e171f0ef785c6c3e360b730fb98843c3b960c450f1887ee25a5f0801062e85e4c7d9e0b7306b985f2c2fd60c5b05a98cf5c16de0a8f0677823bc421e164514e7857743cfa17e30549827e410b61fb105d887bcc3dde09810b85858c43de220510aeb82bbc2d1a30fa94e7c358c1286176d13d54fb3e3c1615cb049585c6c1b361693054987b8c16c609f10bc982d4c14b6165b0f2d8256c3ee60cf3057987bcc181608cb0fe5823cc3d96081b0ba582a2c489e318f0b048a93c16de398f0622878c464020aa49527cd13c15f20bb10f4c8f04c5f1d344f84628be3a489f0c5d042782a3c3d1e204f847185f8c2bb92f8f84f88c63c2c12398f0bf18b63c154a08f914234b63e18ba240f04778e6c2731f2577062282dba631f0c5d14f38287c183e0b6f0471857743cfa0d7d05f187a8c123e080d178782a9459ee20510eeb8c3ec2c3d2f0f85dc833c43de216b105b0881443bae2e7b0b0f4b43e10020c5d0b9489ada721f15ed05994a43e3bc60a929887c78742f39210f84f887c2c2f9629e70b044983e7a023a0f9de083002541f1f930f838799c7a6e0b649607c7fec2c0e28f69207c27c43c4a0c45141b8582416e609b10f058366c71b60cf095fbc31142c1133f78fdc878c42c113df78f698289416c935f78b0685d0a4bef17930f8582a2c16e61ef30b8d8366c12b63b190f514ebde5a6e1792957bc5e4c3fa60bd318314f3de78821f9c967bc27c45b6616f10fa48582251ef0cb90ffc4c3de6eee0c00907bc5e4c3e960c5b116b4ddde3da209d10f288c1ea56ef23e30f514cdde13e20d9b1ef182dcc3c622fa692bbc5e4c16a60c5b052d82dcc3ee6092b0f158371415493a77852e832ec157616bb066d85b6c13b6097b0efd8281c3ff608a70f8c832e418d20b990ffc824f43bfa1dd891dbc297416f608a71d7d4d6de12a2307a92dbc30043da2399718dbc7944168121b784128354416ca30570f6849ade191e3ab7867185cc46bad32b78bc987c2c15160b730f798366c12b61693138482a4a416f17b30f694fcde197609bb066d85f6c2c4e0967119b4ccde2bc60b52919bcca1c3f253d3786a287b4a5a6f171b06cd8268c2ba61692949bc799c7c0e3a20909bc21a416813e378af88236c3db60cdb04ed82c1c7442223784a482d92786f09a30b4982a4c3e662cd09c1bc2eec1a9128378bc985f2c18b616f917ebc778c16a537d7843487c624faf15f1049d85aec788d33d78bb18eb5c73ae169296ebc2c742f6535d78b49829e473af0b9b0fb98772a63af0c010af887b4413a21e5106a889c1a75af0b050bb18291410f122d7966b82d4a79af0b0506474b35e3f863cc09a6bc2e4413a124d7869d8e3ec10b928d7860087c343da209d104a882a4416812757862e859343e261fe51cf048d5e1136315706798578c510d255786be8577272af0b531ce08577262af17930b8d8226c16e60cf3062d85e6c4c952a5785d4859e264af17e9049e4895e19c616929e2bc24143fc60a929a2bc7b442fb238579110858ea50af16db0f1d4c15e110e1ddb069d4fe5e3c661ed297cbc7f8c3b9937978ae487e724f2f0a5d041a827f42c693397867182bcc3f36169296cbc2cb4117d35979cc28de424b2f0ab106a44e65e2d2209d094cbc7e4c19760abb066d85b6c160e1627068382d943f3a0bb30b124f25e2be208db0f6d8336c13b6163b0b5d8274413220a88978bc57c43f261edb10698276c123a16bb0f338e8847c0e0a88928bcf61c10013917840085b8468cd311785498366c16e60acb0be587ce42df13a17847382ce417cd32178af887b6c13b616bb0f338de9c15113817869685ebc14e60dad04378bf9e3f621fe3168249f9e2f0e084706238336c13b61ddb0b938299c124e0c671a934a79e13620cc5057c4879e1b8615dc9f73c596c628d2ee7852787a0c18020a5d0f94822a4149e0c990436825ec16f6177b066d8276c3bb60a6704938e88418ce2ba69db3c317412fa1ee899b3c5dcc3ee60c4a9eb3c35cc11e616f305b9833cc3de6171b0b2d8286c628e3a609b33ceb8416312667852e82f6c674e17db064185c0c194e093c9a33c23841301246785908260270cf080104c0827841ae60b730af94be9e3e1616089bd3c7e4c41a629471d104ae9e450e1f9c99d3c236c3db620d3066d8276c3f4e1e6711438e882634f080105d8826c4130230c11693835ca754f0acb0be587ce415f122a7847482602794f1fd7049c836ba694f08010ff58306c14361f73057987bcc3f9609cb0b79826043e720bb1057c48c9e2fd62a271693c2dcc5b653527852e821b410ba1f9d11438849e2e060c83049e4b89e1a721ed69b13c5bc43de20db115234a89e13e217eb040d82dcc19e61e0b064588f1a704f1ef31413c286c2bb930278598820546c8d3fc785b282c1c110e0cdb0eed8821c1a7609d091e3c58241b6216f096e3c792c748e16f092e3c20042faa0bd51d63820542f2a36809763c22f416fa15dc9363c24343e7d3ac7862e85f5417aa1fe505ca85772598f0c5d04818580c2bb938c78600829743e5208a90f8c4fd1e7a7216aa97a3c787412e137479fa08596a4e8f09db04534ed1e3d6216f095a3c276c3ccd3347858e85e72468f1e670f698249c7f7535478fa58316c62020b5294a3c57b478c131478bc9821cc4c813e478ef4857625c8f1eb104c04d91e2faa3e110f784e91e15e60b0a9523c5ec4166230c09123c365413013c478544835443da1344784c182a62488f09d11606821d2508f093106784c11e1b2208749023ce204106a2f8784ed8211a6f0f1ead154382b843ec220511cc28a92a7b0f0ce10bb08a92c730a09809cc3c2c1c110e0c87066d8776c2fb60cbb069d82c9c5e012a879bdd82eba650f2f610fce48a1e3f260b9306c9858cc13661ed29c43c33cc510f) (ReplayFast.packedGroup 6 0x1793220882fc4d4220a930ef187de487c20b73049582a94797a0bd31cab5a8462f260d9b05cd85e6c16e61f73067990f842c560b2b042982b143c8a0aa4a208c2004ffc20a9306cd87e6c16e60af306b98792ce3c17fe1840085e4c19f21de30fbc90f8416e61e0b049585bc4154a0ce105e982604c7c3374705a950f8618ba17930bf58316c46bd4de184008295c700e171b044d82dcc19e60d730b259c78613020ce116805878619c60c172e5085edc3bde76e0a770c778c41bd76e1840083174e1c208fd067c8778cf9c2203104748aeec549608c106785f38610020c5d0bc993a841ac61f3d05a98f46414b617210fb98312c3dd170e1862e85e4c15260d9b05cd85e6c10b60b730fb9833cc3de60d730f8582b2c2f960d6b062d823ac1656089b0b8587ce4b2c20ac5046282d4c90c215d30bbe8328ab2c3080104f882a943df20bb104d887ec4130216090f4687a242f121ef10560831328cc3080104f8877442fa21fb8a530c7ffc2d721ef90ba1826c43f625c61860683072d8c30aa505dc833c2e8c30a390b1c834942e4a5ac127d08338c3bdd486184008366c10b60b730f798212c2e1641c10f7453e86100209f1062e85e4cc542176306b18774c182e5ca1275082a4c1b360b9b042d82dcc3ee61ef306b987c2c159617cb0bf587a2c2e161f390aee87be415d209b104c0972042c114ea184008317411fa0cf90aee85fac3fd60b730fb98782c18966f20b150c338c182e6ca12e50c221416dd6ca18400831742f261e793b9082d4c18b60a5b05b987dcc3c160d9b062582a4c11fa0cf93790c7ba42e4216f0bb90c200413e20c5d0fff85ccc3bc60a9306cd82e6c2f361f9b042d82dcc3ee60cf3057987bcc1ae61f0b042582b2c2f960a6b06b5877ac2eb608eb068d8226c17e6170b0f9c87be42d6209b105d887ec42c121ee904c087a342c621e7d0b2e85df419fa1eb305c682fb4183a080104f887bc4fb821601056082b842c120c4d05b6825b42e8608a3040685e742c4e0cdb06638371c2f4e1e13067787bbc15de098d06d6858b2fb83080104f88260413c21e110688828342ee945c184008366c10b60b730f798212c2e1616e920e0c5c842d4216f0af60c5e4c2b961dcb05b987dcc2fd60c5b05cd99a02b583080104f88774417a217d106788242c2f6e1f730ee587ee29983080104f89bd042d0217d10ffb903042f6e0885043b892bc9b022380a060ccf5c2f6d7f419aeb85edabe8308e31aeb5bd06100209f134408320414ae1601068082fc43fe27181060b9ea048d024d8126a085d8c148a3dfea6a0c5e4c16a61de3125782b1415260d9b05cd85e6c3f36085b05b987dcc19e60af30f7985f2c1ad61deb0bf585d6c3b960b2b044d82fcc2e1615f90fd887a3418ba7b81302091e04154a0ab90f78921041a8608bd13465a106183a1eb2a420cb24c134609d504f05810618ba1fff0aee8270c57461eb3060e825d43d4647818b928e7faf7030c5d0fff8238c137215dd0f788270c57461eb304f08265418394d81862e8316c2cb60b7306798366c10361693102782a4ae30308850b0b5460615961ecb04e582dcc19e60af306cd8596c183666819fd782d4a8d031639048c5ea062f260a4b0f2582dcc15e60c5b0fcd90a062d26277f05495720671be0800b640c7ccc13c6318906515520618ba17930ae98358c4aae0ca2b440c31742f2608851b9f8edfcfa020b6f047787ce415961ecb04e582dcc19e60af306cd8596c18361693054985f8c3bc6235ebe80c27c465fe7e010b5c82ae4188a16930b048366c10b60b730f7982b2c2e1608b92080c26c419e17e0184f89e004f8021de31f7f82b1415260b7305cd85f2c3ee615f90ee5826c42c121e31153f5f006183e08b905658272c16e60af306cd8306c7f5d78018bc98dffc11720acb0f6582dcc19e60d9b0b2d89b342d2537ff8bc98fbfc16e60c5b05a985d8c7bff169305cd87dcc3b9639ff8b98859e253ff1f93053385d9c416d3eff8f058366c2d260a9304dc82de419e132ff8bc987c2c19160a8b05b9833cc3de60d9b0f658256c2d260a93045c89dfe2ec62fd69dbfc31742f260add05c185e0c2e3e1def18bf8d1fc16f23e7e98bfc5c942d7232b49f3fc5cc419e2090b0fb98772c54ff0ce30b3c4c9fe5e2e0d1d10694f1fe61022ed512db4d1fe100209f105498366c1736179b05b987dcc19e60d730f8585f2c3d16089b1c038228c1a4a17250406834dc2bf216b104d882ec43f62160919bb8260412fe16890f1887d0440a21f890b5f825b41b5a085d0b138bcfe19b636d49b9fcd47c1a4a1725119f8eadc3bdd233f8400831747abe3ab705b7823bc622e17e31bef85a4c1b36085b05b987bcc1ae617eb0b4d8a0dc754e170b0aee8cc8c12862c9304c082b043d821ef09befc317441be2ddf05b985fac506e0d630aee4b77e100209f1062e85e4c3c16168b0fb1857743fd6081b1a5387dcc19e61fcb0b2d8a79c16a616090ee98e37e2c621f890fa087bc241bf0c5d0bc98322c15160cf30f798206c12b6235f9d88857727abf080104f885e4c10a624af060f82dbc633e08b304f18ae7c7f5e17eb0ff58206c14360b730fb9833cc3de61e0b0ae58362c191616f30fdc878c41a62386f0b044ae7e18ba0d9b05cd82dcc3ee617eb0ee58577411c6087898cfc200413e20c5d05498366c1736085b05b987dcc3de60d730f8585fac3c361dcb0b85821e43f7208e30f18834c42bba160904c08270c3d620afd0f9085bc26a3f09f10bc98c2bc5a5e085312578307c16de2baf05b9835cc3e16098b0bf58786c2eb63faf05cd85e6c10b61f73067987bcc3b960b2b044d85c2c62de25ef0fdc82a943c6209c50b04497be13e20c5d0f12831142c121fcf05a48b3bc6bae0cf10471823242bba09c30f594b3be10020c5d0bc9828c41a6209810f5885bc416c220510f90834843bae161f0f6485a3415662375065182bf469021e1e98b7c200413e20c5d0bc9832cc116609e3055285774188a08e30b048d75c1a62386f84c087ac42de2)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6af10fd7546a62be2163b0f1d8336c2db60cbb05dd82e9c16ce0a890af68d68410ba0b331283835342dc552a9849d89f5c1b2209d0be54c31742f2648a905a98316c2cb60b7306798366c103625570549522a618ba179304e187ccc2bba62f1054957ca61ae20d60b794c2564406235972a9455ca6100209f1062e85e4c3c220911381482dcc1b36169304718ff8c518a15dd14a489f8aea530d6d0619554a618020a5d0f0c9f0a42dca1ee5044b82ddc6f0e46c90b6f829142ec620470b49836b41b360b9b0bcd8777c16e61f7306798cadca4530acb0ee582cac83917c298400827c4d6921f010f088244413ce160106808deecdf9275093814c5e4c3e960c5b05a987f0c3d8a0cd8b7e4c5e4c3f26085304e985d8c2d260d9b05cd85e6c3f360b730fb9833cc15e617eb062d823ac11360bf313a08278413aa7f7132048b0043da60b1d0bce825b44dc141c984f882a94118a16c52764c22e42c121e31063c59b2618d2093ca364c31742f2660c90b2e8238cee12169304118366c2f360b7306798316c1656089b05a98328c3d8a2113055289e24188a0c511709583267fc6225705cd85e6c8a921f7306798346c11361ea30651830342e856b498f3a9e62415aa4a493b848ff8c8a922256aea4c21743f3a0aed1e305d5262f2617eb062d99a028a9309f1062e85e4c1b360b7304058352c3e9617eb062d85d6c2bba0b530f628278c3d661e991df18d01c15920a50a524c200413e217930fff8214c148a17630b498366c1736179b05b987dcc19e61f0b04c5877ac2fd60c5b0ee582d6c16561e6b044d8f504c4e21e0d05a18328c18663a410fb685cd4592609a93ac4826042c1208510b62901c43d9175898400827c43ba217d1063c5e626100209f11b2498622931316931ceb831e2a3130ce3063c58626fd124df105275fa26fee22c012ff899024bc12650926f89dc247fc67509062e85e4c3ffe17eb062d85d6c2bba0b53169c882e43d8a3faf04f18e6041736179b0f5987dcc19e60bed0475879ac2f3a1e0d04b687cd46dc177098bc987ffc11c6169306cd85e6c16e60cf3062d879ac11360b531cc087f0c3c1a0d4306515d42616e60d9b112b594262ec633d70b498366c2f360b73067982b2c165608b9046289402bc130801055487c642d32201104b49dbc41a7a48090bb199fc42d260a0106cd82dcc10160d4b0fa585fac3d323a4115e2590261a4e4bf10eed82544d0130d3b0f6852026100237bb0660826041a4237d5297857fc616f644f104ed82d4412761ed0b3f8c5d8c2d260b9b0fb985e2c17514bf18b138349c19b61ddb069d87b4413a20b511043537c640a237babaf8c292449ae09d0b2f8c2c1485e145f1860085a6415321fc11f00527c614ba1f19054c85ef4ede2161312b08b03c13b61f66bb78c29741646093d04c185c9c19b60aa6b578c30043d220d91184354bc66a8e1792b178ccb842fd542f1862e85e4c170617830b5f829cc1a060ce3195a513c62be2097b05bd8336c13b608db065d824ec51ae0a88bfb8c57c414ce1e6704b38336c13b617db0b1d87b6c13766b718f688a35c4c0173718ba887e4c82e21ed10f0e858ec1a760cdb0eed87d1c14ce1767069387fd458021ed30fce85f34184a17b2a0b8c7e4c2ea21ed10b1d8336c2f4e0a670bb38244c58021ed306128b75a94e309f10bc9826141171627184f887ffc2c3a16c905525b1c6178a5470a638c5d8c2cf1747185b185932a8e317510ef487f642bf61dfb066d85b6c2c760adb1d0787b4280e323b904f85fec618ba170b13e887bcc1afa085b054959ec618ba17930f058342c2e160b73067987bcc2fd6089b042d9b20415256db18400831743d4a17a526609a0c43eca0d77061f824042e020d5d046e97ac4110a0c1eaf58c5e4cc46260b10b498366c1736179b0fcd82dcc3ee60cf305798212c18b60d1b05958226c17e61e190f74823146e9608ef128082d4c3f86398104f08d7dc194560b18f0c95cc2816330f70f1d893842db609ed06c88e0daae631793047785d8c8c6208c5209882a4c1b360b9b0bcd82dcc3ee60cf30be5877ac18b6175b068d82cac11360b53055287f0c73021eb325308328a826317930ef1833e416a60c5b05b98782c12566c60a318c5e4c3dd24861062582a4c3ee61de310f8588c62f260a390b1c87ba490c20c4b0b4982a4c3ee608ef0ef18296c4d996831862e996442d260d9b05cd85e6c3f36085b05b987dcc19e60af30f79835cc10161f0b04258352c15960d6b0ef585fac18b6175b0ee5823ac2c360d1b05958226c17e6170b28e885d74c4a23806a8e8d8b44e5a208b937689c604eda16ed1851c858e48b8176d184009e244b94245c11aeb834c47876172104c05cb461002364904f858b4618ba6d912528859742efa1769047e82ba492a20ca30f51820042f261fff2da882604bca208c1067885de413621fb1055287f4c16a617432e3087acab6a3080104f885e4c3ffe16010ff88305cb2a20b53056287acc2e86160d0606827845fce0c1caca8c940412f233d6a4a8c5c94c2a239ff060b58546100209812b289794613e23de30b78858c44669565184008230415820cf10fd89a9463d1a164ca528c31742bba7c513128c28e42c724860be28c20042f261e1923c89218411d22a4b04628f0ec158208c10f5e833c412861e99067c826c416a629490fe18e60414a20d750f5951e46100209f10bc98784412220d01060b87ba4529208c5128082d4adb23080104f8877442fa27f40b2c8c200413e2746130f090a443ba20bd10ffb95a442f6d41918f0585c2c16e61ef321f08216c521d56918bc985d8c19e21e0b0b8582dcc3de617eb062d8216ccd014291840091444c922380726f08226c2e422bfab248c338c182e7891a98882004c12217210b508b71c16316091840091c4416e60a4b1680833844a2e098119b3857a28e23080106b98212c130215e906708aeeaa6230801062e823f4730a1f690549826043f360ce11b3359446a3021792a288c2da42ed24de10671827c418ba) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1e8cb522c35cc11e60b73067985c6c7dce09a2be22c7c34c8121f9cb622c35ccdf0a08f2ba22c2d0c3bca15d5224299e12f08b0801137d8c84c3f2a2b22b822c3174128608bd0f9e85f54e60a6784b7c2c2dcc19e6171b0b2d9ce12cf0b16ab04d582dcc19e60c5b044d9ce16628e1ea2a9c2c57c413a2163b0f1d834ec19b616db0eed832ec14ce0bbb05a38349c2cea179d042e85c74129a250705445fa165a724778af42c5774f9522b770bf55da1618ba179305a98ebdc16e617eb21f0857742d2625e11ac058a1618ba0c5b0b2d82dcc19e6171b06cd8206c531209a2a242c31742f260b7d04e1857547e8e0b52a842c31742f267b050aee87fac10361f73067987a6c2cb60c132a825ec1618ba09430f9e8f64c3e2573058bc985aac1b560b7305798316c3f360b530f9987c4aaa0b2cd10f895941610021ea30b8d82dcc1ae60a6b04c0834842ee961058f6485822820b0c5d0bea8bb1c17a96e058aee8270c16a57605852e87e4c1886164305ec5e81614ba1f9306318598c2e99720584ed82dec718d620593c085a62840b2d8d1b6a5f01614ba1f930f6982c7453fe0a2304918f702880b163b069d8336c3bb60cbb06938f3daa00b08d50f1182fd2800b15f104249d7c2bff31ed104e88e65c13223a00abfcc2974166a0ac30b3a9b6a42cfa1e58a5fcc57c43f26163b069d8336c3bb60cbb05338221c7bee0a88aafcc30043da239971c515e7e6580e179cacfcc7e4c1a763ca10eed834cc41c161f98661824f283f315f10fc99fdc4c8121ed3058e85e743bda0c2705138336c2db60cbb0f1d8d802a5f308db065d8e80285f30c01052e858ec12760cdb04ed8236c2e4e0b7b054c85a6418d20869049e83064168160f98f6d82dec1532169905f4884da9ef316991d3e82742aef31f650472857528ef37ca90f515ede614e6315704d15ade6436e0b651fe38221c3ca21ddb34045f5e62c4e3d0139ac5b5e62c763e8125f45d5e614ce0967066d85f6c2c76162704dd8bc0292f30c5d06cd85e6c16e60cf30bf58226c13461ea306a18879aacf31fb10afc599e610020a450bb185a4c19260b030f0187f8c11723ad73e3cc31e42d820ba8b63cc317488f2169305498238c73c14479bfdc83172f0f308e30aee561e63bc609b10649833c413721ef8b03cc31747f5e7fb98f018280c2bb96fb985338799c12ce0cdb04ed85f6c2c761edb04dd8c75a977315f10bc9879d4ad7209590ba89cb643da209d30f39858ec1a760b53066d8776c19760887069392fa42f3a1e1d0b8e82a24168a0b6505e293ce2ad730c0104f885e4ca4725d390bd787f9c1b6e088f3fb897fc4c8122c010b4c82a641552573905228311416a60bcf0b04821a4169268591e4b87e7416820dad0ff493ce6ffd20ce3064955ce613e21793055294ce416a60ac504e2822e467ed53398bb18eb5c19260d79045c574e6ec726539052285d8c16867528b29cc27c42f260b531ff187b14b4721e991a0387d6419b209e905288778c15921eb2bb1cc7ffc3c1a7fd91ff185d0c2d455a398400827c43c220911066c548e6180209f1052e85b943dca089705bb82ebc2dbe20470b988338c1b5a0cf120e48777c1b622bf6b01cc336c12f638c6bfecc29142ec6758920e48279cbfe21699055485cc498e15bd98bc987ffcde52575904298274c148a17630b498366c1736179b042d82dcc3ee60cf30f79835cc3b961f2b0475879ac1136170b3ac4879d4a1b272d90ff391d6440a21e0d1ac08268c2fa67f58b96cc300414ba1f930ba887b442c760d3b066d8776c2bf616470fa38299c2ece088706938b004e33150d985a1835b44f5540d98fd8833c2feb308010b98859e43c9a0cc10f0a55d66ca225ec126ac51d6610023de30b788cddc1a622e46b9acc589c1a4e0cdb0eed832ec1a7631d6b6accd224179d4d5984f885e4c3cea4f990ff3836dc175e088f3fb89902458026f9905a98895c1b360b9b0bcd8216c16e61f73067987bcc3e160d6b047582cac2e160ce3302c82a94188a1609342c85e7412da17310678829341b621e8cb42cc787410de0db10b98833c2c0b309f10f1282b14138a4ec8b7ccdd42418b54f998600829743f2617510f68858ec3c76093b069d8336c2db609db0eed832ec2bf616470fa38299c2ece0b6704138221c1a4e2c0120cc9c6663da6409904f29f7a2833308010af88317497d27d190bce821741a020bed0b8e8787415120d9705a282d943e8a0bc50b0b87ec478ae1fe306cd82dcc2f9608ab0b75857e4179a0cfd05c68215415aa0c6ca04cc57c43f261ed3058e8309412467de90bce8a7fc16ca1fd916889c1a4e6e20d3505fc8252477a97d198400827c42be24be90bce82fb42e3a1e1d054485a24168a0b650fa282f148c320bd10be8821dc3dee3c570ff18366c79c21ef8a30cc31742f266fe90b2e8238c2d260d9b0bcd8216c16e60cf30f79835cc3e160c5b0bad82cac2e160b533ff487accadd220511ef18f1642de17fe98af18778c123d6fe9be54937a416e6171b06cd8328c2d261e4304b19b7a297d315f10fc9857b41a6621b705445f7a6163a09230bfa5b7a6168a390ea6f4c27c418ba17930fc987c2c2fd60c5b0bad858242bba0b5304e285ccc13c61eb30f6982fb42bda179cab74c300413e20a5d0bc987b0cf9520d3d047185a4c1b36179b05b9833cc1ae61f0b04c58316c16561e6b044d82d4c2e660ab30be185acc154a084506228582416927b690f7282794175e17511a895eda63ffe77a90f0682cd410020c010fc99c1a4fee26409160087b4cc2d21f910ba8825443d920bcf0f588f25c1302174105a0585a6180215f1052e87b442c761e3b049d8336c2db609db046d832ec2c8e1f470b9382eec104e0a89069a824f42bda0bf5042e85d5411aa165505a08821cd0d30c6d04588941ae0d30c01052e822a41952088f0ba887b4470ae0bd8bbd4c300414ba09a30f218350cdb521f2906548223c2e1e0c590ba887bec50ae1ed0b6d4c7e4cfee26409160087b4ca3521ed104e885d4412a2) (ReplayFast.packedGroup 6 0x5475852e941d4baaa0b93051a858d42ffa0c7d049e541d6424e0a5cb03ac31741526169305f18e6c2df6b08010bb083384130157b584f88367c11ee0a970b0456ed62e6240d8b5dac8b84b0a94bb58ef7825fca76b171f067185cc43f621fe30649887ec19e175b586cb8305c2c2e0ce30ff18324ab36b0c01052e820643fd251b5bdaa824f2c36b6035049e506d61b860995047a57ad610020c5d0bc987d9411ca0a9f061f82b7c2baa67850b55826ac1b560b73067982bcc18b6089b0fcd8f0dae96b0b5305a185d8c4f5544b5b85a82002f16b15e313f1562d6164217210afc522d6168650d4b85adf1e410f150b5852e82dec114e23b7309a99b22de6b0b2d11ab53cd612fe38070b8f9a4d411361fe31c4356cd610020c5d047282b942bbe0c1f059687f8c78ae24fb0ee6534d614ba09bd043e85a62ca6b0c8d04e8514d6b26a0cad045f564d62e5a2d96b49ac2cb412fd4935852a828b2e26b099905ec544d62e1a0936b09ac5fa47901413584aa824f2fc6b0c5d0bc982e8c2f460892bb1ac27c42f26168504c2946242edd5a358656826fad46b0cad0b5f528d6161a0c36b91acf59c18b952358f798350c504d42358afe83012f86b09f10bc987c2c115616eb062d85d6c2c120b53066287fb43d660bcd0be182152c06b0c010aed85dec16820c19054c53f5616f608a73dea55f563f260bb306d987fd2f7ab0867052e89e0490aa0d93054c87ff4127943d585f38264411cd5dd58bb18238ca1a94dd5858a82d02ebab1fff051c829bc63ae0936bceac31742f261fff05d187e8c10c60c530b4982e6c2f361f7306798772c11d615eb044d831e42c9a0a4d0b92823b42e6a08b504d150b5613e217930b42826142ede0ce324c455356127609fb0f838234410b21ed905b252356c4e20bccb86ac5a0c40f550d5bf4295952c1ab1e95041a5035615c67528bfaac2c1417dd5f558b04833144a014f558f69980e414cd57558582857baceab15ed05868e882f6ab0a6905a056d5615aa6194b5aac9e0415314b558b1d90be419b6172713c050d562d1a3880beaac323469ad5d5584339e9542e060d92baaac27c4148a25010571835e4198a0c790f9885822e2ab17930bf18278c2d2626cd05b757956100209f10ee887f449f295655bdca85e4accab0be30af190b92f4ab0a5d04538219c127a0d9306de8264ac4ab0a5d052a87874106a0a350fce82ef42c4e093d222ac336c2e4d78558f2a82d02b0ab1df90492827e290ab0a5d310289e0414fa0b92a02ac7874f8897f958f0282be2bf2b7579320488cda9f2b179335ca90f943e0a79953f425ee5685ca08532a4a5ae5618ba09a30b8d82dcc2fd615dd36ca82c142f6d6d95862e85e4c2cba7e8504299ede4f32b15d30be985a4c17361f73047582932c32b15f1062e87e4cde2a0b850bc287e141abe0b65053985c1c2db61efb2f8a98a542cba6494b14ac5e4c85ca08532a4a88fec3c860d43284a55256bd0a0c5cb24ac5e4cbe2a7e8504299ede43c860b43284ac7e7c185e165905c885f5abe2b0b050fb75bc56100209f1062e973943c220d11044b8295c2cae0b570680829cce42a165d228a8268c11360cf30bcd9285453c27e84a28ac5e4c11ce4a153f428214c13a60b430ae98ebdc3d2e169305b982a342f3617eb062d833cc11363d41396c87f9a942b0b05060b5c85618ba4fe504d185c6c11360b730679822ac14d617eb04d585e6c2bba1f050bc98918c85ca0a930aea87ccc2bc608b30fba831529fcb1e43047390f941a861e9705f382a34172209d10b1d8336c14ce65e4a1f2c31742bba17eb05b985c6c3d461f0529725979618021f93069e8350c3d2e0be705c8827443c7616db0f7d85a1c168e1f05217285ccc3da61eed06a294e142cea1e590b1085a52a5cb3af73e5458b9616860b52a172d8a14ed097ce58b2d82d4ab9cb4ce53672d97c43bdd4ce58400831742f260a7321e291494a2ca0c5b0b2d82dcc19e616ab0fb58246c2e360d9b047982dac10361ea32ab285774c50a08bd0f9e824142baa1f130f90969143e6609813d82823044ead5565862e85e4c2cba0b7d06be87c4c2ba674450ba15459618ba7ca50b2e9b994ecca15d6b732dd994e7494e65b902824eaeccb080104f8831742f260b053f428ebdc730a2af704298574c16e6391718ab85a4c3e160acb0be587a8c17361f9b05be85df41afa1f73057985e2c3b960dab0aea82b0413020ba905908eb5c98e208b90f98857e4198a1608b9d2d9a9417861ea30b8d87c6c11360b730fb9833cc1a961f4b068d85e6c18ba17930f4c97a942ba61743107b833f4e8895ea5862e87c4c2d2608fd049287d62cd4b179321528270c16a609d30f8687fbc17de72d9055750a96d88a2050be52c200418ba5b2533c29b1143d46171b0f8d8226c16e61f730679835ac2fd608eb0bcd85774117a1f3d0aea87c4c3e425a4504c0823042c995b25862e85e4cda4a09430f9e82d4c3e662c850f8957496c812085cb692c31742bba0a1b2a92c7bcc2de62050a292dc114ec4a7224ac92c31742f260b7d06be8270c17aa0b5306d58574c15e61f9b0f895d89618b6165b05b9833cc2d56171b040d904143d457225862e85e4cf04a0bd50b55836accf0a0b73057985fac3f3668c50aee5e09610020c5d3fe287e5416fa678536228ac8c2fa97fc5862e857742fd60b730b5585c6c1b3625c70f5192f143e0a7ca8a5e2c5e4c10a63af7048294212878b0c5d35228268c2e361f1b044d82dcc3ee60cf30f858262c2f560d6b0ef585fac3c360c5b0bad831ac11d615eb0b0d82d6c1356179b256285f54f08a2ee0a562c200418ba179331a2857543bca08150ff2878d4130215dd069082c842e4260c53462c270c1afa0b5305b187c4ac18b09f10bc987ffc15fa650504f182f8c16a67b79040e82d8c124a0b25061987b242eda1608b1a2c200413e20c5d0bc987ffc2daa1f2104c087d0411820cc116918577416fa099505ca87df4126a1e8d054985ad4189a74710492823b416a61df1342056916199a))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xaf306b987c2c161616f12e2ec7bc4604e22b8a62ec77942fa9745d862e835cc11e616f305b9833cc3de6171b06cd8596c14360a932b8e85772bf3b0c5d0bc985974bb3a0b730b5585c6c1b36169306b187cf4157a08a30bea85f0cc7c22050aecec35cc40a2699d04d5836ac19e60af3044d87e6ce819699d840085f5417aa0c1511235867610020c5d0bea82f5417ca17e5218e5da76d48a0b430bc9823cce46a6c4506798270cf9c9729d862e85e4c2d5609ab33c282dcc19e617eb062d8226cc93b09a306a182d0cdc09589d8b55826ac1b560b73067982bcc2fd60c5b044d87e6c1526631d2b8ec31742f260d7d04f198b9411456b1d862e85f542baa1f7d388e58c76e81a15dca18ec3654132a2e80ae8ec2974197616bb066d8276c12f608a713c09881415320c69192b5c47618ba20510b6a85bcca46a16b4af0ec200413e21fff0f808220419020a110b088344414120ae704f38345c112e1797042b8595c16ae1601068099ab418720a390b1c832941a4a1f250ff382f9c11ce16293b7683044741e15e1046d82b6c3db60cdb0b6d8276c2c761627043d8361c118e16bb0f238799c58021f0d2776834d42be217512fc685b4487aa0a89041285c742f9217f50efa87f343c460cd4a776c2e44ee9976edbf569a9b42cca1ea50bd282214182e16173c7685cc419c616ad0b4987e6c10b60af30f7982fcc2e1644ed84f087bc2f1db0a5d0fc987ab4db624d81055487c34df72556d0f4b94aa4172209db04e88229c2c761e3b066d85b6c2bf61efb0f2c82b0c19861ed3049e85fa42c4617510fec555b62f261f93059a85d443da2163b066d8591c3e8e0d353ef487b4c13a60b530ef182a4c17361f730bc5831acee1a0ba8b536dc9b4d29a4c6cb936c2a5c7e2650b504ed824ec4fae43d504e8531b63e1a15f10bc987e4cfaf20cad0ba89cb643da2175304e9835142c761e3b35bc886dc19b616db05e2832ec3df60b470b0b92fa41512179d21ea82fb43c3a0d971e2b87f8c1b360b9b05b987dcc18b6175b063582d4c3d661f233e548cf04aff21e96bf56c321496aa1f0d12db87b441aa23c96b356c7864f29a74cd053995f34c05a0d2d2b9682a5c1b5a0d970f828239c46ae665505498fc4c3d460d9b0fcd87b0c16e60af30bf58316c17e62cc104f087f9cd8e22fe70b0b55cb6b85a08e734a696d54175a0d970f86938b42e361f1b044d82dcc3ee60cf30bf5831ac1356612d2c968cf049459592d862e85774172a15d50ef2928b2c25b0c5d3d1685774172a74452516538b613461ea3311687f9cb45a7a2d86a1928b2b45b3fe305a1928b617ce1e972916d2d5469ad622d8ba887b4496aa0be6ae16c3174140a166506428305cdb625dd50b4985e6c19e6089b04d1832f49999602da9e682b54cf9a1665064287ab4b59a08e6abe6c34e417cd67cd847385ce4d29a4bcd0f569bc52979b08e70b9c95232a79b0a973ae6825cc190a08e70b9c8fc4cd49975cdb2e69db3411cd65cd8b329173612ca2c0105338799c19b609db0bc388edc161a7ecd852e9f7d42d06167d0b1a5db362e723f130b5696b343e0a594cad66c2814182e5dd536d885a4c2f360cf3044d8268c929a4ccdb3f894352e99b0b613fa68239c741e08db0f6d8336c13b616270b5d8799c58025f8cbfa6c34b414e6574d377a9cd32ee9b17510b6855d363e0a50d52b2a8ebdc16e60c5b31a69cd36152e0c11047358d3618ba554d33c287a8c17aa089b0fbe8e21aaa9b0c5d2c9282df44df5794d8b148239ab29b5bd9060b5a536c21a2c00a4a6c350c17ce3a170f4b82a34172209d10b1d834ec19b61ddb05338349c58023e7b042e5a93610da7c7513f39b5d46101624d86008799cdf7209db0ff0877845145744d8b4882d02a89b085d3226dfdd43f39444d8b2387d1c1a6a17f4b426c5d442bb1484d85ea85f543de216f10f6087a8413015f8d8af887c349f1b1f9d058e85c74b61a0a88a3c6c57c43f263a0f0af08236c15b61edb19d38336c2db609db05d6858ec1a8e162706c38231c2d761e67334682a245842171d05a885e74951a1eed06da87b4c3bea0a23066a59a3613da0d910bce829d42dea16d0a546c57c42f3a09ed05448b08416a20db50bfa5b236674e3a0f124093f52a91b4fd504ed8b202891b09f10bf58206c16e60cf304958322c4615608d8fb8857e42e423b66af86c20dc2d1a16dea786d66d41531770d86a18cf02ae1b1731053c59c362e62164ca386c2fa42fd251b4ad86ca4dc3f256b0d855c87ce2961b0b2305bd85a9c688d630d8af885aec17f60a890412835442fb1750d852e82dec114e66c90f8c5e43617621ee8ac86d2d5411a1690d9507820941511710d8486828daa21b29970544584363e1a7f70a086c78e42e7209d6af06c2c34c4a96e0d856287be29c1b0bc50bfc5d836901a16393306c5c943e4a72d1048587dcc2f161dcb3e0682ea43f7217b6be06c31742f6e46610b5e831e2e81b0c5d0bc982a4c2d261f3d21f087ccc1145480d852e97bd4a7ea096516009795414ce1e67069e87c1419b609db04bd8229c127a2011055497d042f6d53f5af2a834f49dea61f4befac300414ba1edb05bd8211c114e093d13cb8220c146a0b55040182d042c420c98b0fac29cc3e0a24633eba57bd6114a5374b77ac7c149ee94ef58af882034c5ea52f5047b8583415ee08d71f9b95dd4741d52f586088235ac5eb6cf5047b829cc3e0a64f4b67ac583415ee08d70b9c97e52c9eb0a5d307a8276c108e08a7049e89e5c2bca7d74b07ac235c2e724354bfbac57c4fcea1f92b7bac2d5416814f7592319c114642557758f6d89d8413b63607054456dd612aa0d55049e822541681537598a38316c548672d0bebac7d8ca4ea1692b6bac276c114e08672a3a555d62be21f930b938229c19b609db0b1385aec3cce3a210fce9f9d613da1eed171082a229ceb1fff11ab87d8cc0ea2c9306518268c2f360a15041188beaa4eb2ae11dfd589d6127a08953c2a5f1d618022667363ac77843fc20b40ba3acc1446c4d) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb610b988f78ac74708010bc987ffc2c1a712305a99cc8cc94670a3050882b9c13ce0d17044b85e5c10ae165705ab858041a020be72b94858a413c20c110ff398934e4da2c0104428585c2e626db1047882ea43f620a1535285328e170a17850fc2940f2c947080104f8877443fa20a4d0b9a85932e147080104f885cc4c0b23de30552833c4188a0b210b04826041b621615352856c8eb7b216652591db88c100173238fff82a5c157e0cf70b4b85b7c149e0b9f065f87afc1b7e08f72311858a4fee22c013f115c48e2f2608530522835b4cc797e23840096f64dc47173136d891d6419e20cc112335188e16c24758bd11c26ec7e6e17db04b38b002e4475d4320119b08c3e1a0b0d048696f0ad8471fff0bdf83434126d5423a9819200ac8471629066b5108e2be21f930b5d8249c50820a6d0b3682672c04717511a2b5008e18ba179306cd85e6c16e60cf30bf58316c1136649d0f5156f0e8a6a5d430bcd833cc113609a3301e828dafb8776c339ac8c3dcb48659f8bae1d670c13460d4305a185ab4a1a959c3844d833cc2f367d42b8e1c27d42f220821041a5070e18020a5d0b1a96dd414694ec385da82172ed8730f720589001449c146c3852e87e4c18720a393aa1879bc115e0b3704218310c2c860ad3386e82e442c5209db329a87b6c2c761e3b066d85b6c2bf61efb0b2c821942d4a09451cd085f62ee870d910f488e802ce870c010f6d82dec108e0a99051a858d412c24dd4b1a1c7b4486870a6105a05f50e2d5a5d438b4982d8c3ec650d4baa1c57c43f267e430536859b4a2866b8306ce859948485514386b2829948486099cbf21d390c14ca6f8314205390e14ba5c4336218276c11061683177d5690e13da085cb521c787492694a4384ed9c90e124e1e67160088cda84875ffd04935f10e108e6a82ae21c799cbf056c43bb8194c0c58020a670f338336c13b6178704539040a908708350bc38211c19b609db053397e0e58027402b7c1c32ecbe0616babbc1c2dcc2fd64478b3c1c7e4c2f1e0b4f0ee793d52d70715f10fc9829b42cda0b4f067f85bfc177e0b9d04468589c124e0cdb04ed8236c2e4e084738815260e11b61edb066d8276c2c4e16bb162057a0e48821f9cb741c7d1c118e0cdb0b6d8589c2cce2336bd41c2f64134a0838b541c229ce2054a838afd877ec19b616db0b1382aec2cce544cb641c5fac10360a1b05b9833cc3de61e0b064585bccfeb94883999b8324ae10716652841c259458020a670f3397c0e19b609db0bc393ff2ee07088d2aba9d00ca6067b0384ed8211c82056b0386768245416997303bbfe94c0e3db620d304ed85aec3cce7f751d105340e14ba0ced048a820d44f2e0a55049e836341b7a0b4cb881c2974effa70d52081c300414ba1635051a83454162a5603b7ba824f2cc0715f10f6d8834c13b6171d0b5d91ff4ceaa0a88b101c7ec4b669420384ed9f00e3db677fcae01c7c2c4bee0b731d7b5d00e2d7609270f3399134744178038f8697492b0071f05068197ad290076c7506005c00e19c6670ca801c2c34e7fa77fd2dfe97ff613b66ffd842393ff6fd9a23b6bbfec300417c2081105a051ff6468e1f92bdfec276cb7fb09271fdd9f7f297fb094505445cff63db620d304ed82c74fbfb5b0d1230577f62d766cdcb6fedbed41a320b19040085bc43de216a10b6082602d3fb1fff05fb85d3c3fbe63dcb0fec200418ba0929168757bf610020c5d39be87d9419ca0d77054f824042e0217d50b5587aac1b560b730fb982bcc14160c5b0ff9831ac16161f9b18a392df43e4a09f10bc982a4c2d2616f10f789edf416a615e30ef1831c43be20c910bc682ad2f6fb179305a18774c19694b7d8f8297ad2e6fb0801062e979f41252098f36be575f679c21e0ab6bed04f479ae2d0ebabec300414ba523d3d1e82d02f2fb08db0f6d8336c13b616270b5d97e32c2fb55f90f6882d44792d5e7d84f885e4c3c325b3d053b85fc41012095325de9c1f414e6487d0f829317418ba16ab04d5836ac16e60cf3057985fac11361f9b0aee8c2e43d45487d85f28984ae0fb0c5d0539881443e0a0d730b7982dcc3de6171b06cd8286c13461ea305498350c4aad4bbd865287c94dd7a20510570835cc11e616f305b9833cc3de617f30b55821ac2e360d9b0fd58286c19220a930ef29ac74e87a0934b75ec77942faa16ab0f55836ac16e61f73057985eac3fe60c6b058587e6c3de216930bc687d8c166264bd06488bd02c97b0801062e87ffcc33a16ab06d582dcc15e60d730535877ac2fd60b0b04c0857742de217b104508287483695b3d8400827c49c7a1dd10be887804bdea660d062e979542cba0d4304d185c6c11360b73067985fac2f361f052172981e42f6d413d98a38316c16e616ab262e538f6ac7a41dcbb1ec5ce45c4d563d85399f0f2cc7b74b50bc9518f62dfa0a98bd1ec2fa43ca2750d054c85bf43fb1523d843485a443cb1423d8660859e2f87b20513b4e87c94c7b94c3d9289877d2e87b15d5062e826542bba0d433f2e82dd41145483d860091c3414b9503da01e826bac07b0d43245a500f6185e0c010f8685d443da2163b0f1d8336c2db608db0afd87bec2bb251dd05f482d02c7bb20510570835cc11e6745d05b9833cc17ca5f9d0bf9821ac3f5609353f2e5277616464d350b615477610d21691042c50776a6ba0ca50f9295972ddbb2fbb0b1d53b762be208db056d87b6c19b616db04ed858ec118e16bb0f2385b441a6a09913ef49a432d9bb09272fc6533763bca465d0bea553763cde70dd0457513762be21f9305c285e1416c948dd98db82342e1bb09fb31868251413221658bfaec5bc49eba1ef0b7aec77a49c194f5d8400827c43c620d311e5c51d7696ba16f0bdaec200413e217b1152c52d7610025c5d04f854d7610020c5d3b4e98574628e0c5b0b2d82dcc19e616ab040d85f5417aa0be50bf2857743f2a0980b0aedca7498b9415d8f6d8e83afcbb09f106a188a0467820b8906485597698ba589d062e51976100209f10b55836ac16e6) (ReplayFast.packedGroup 6 0xb730f7985facf497085b1b085692e2bc2648b35455292e11fa09e8b925c5834bcf9524b860097fc4c812610d3b69858ec3c76093b069d9602c19b616db04ed8776c11b6173b065d85fec180e09070fa385c9c1b4e17a70bb382eec3c0e086704439e22c1682095131c554e2e3bd24d8ab1c5c57c4ab1650d306c8836d452254d8b85e287fe2eb1709ed12cb5562e18020a5d2f4589e04c40a0c190ff48598412c2093d250595f548d155e8b86429ad52dd170819049e53a2e11f615fb389a55a2e62221f430b3a51a2e1a260a7d0f4956a2e13221e2eb545c2974741e17e1046d87b6c17b60cdb04ed85f6c2c760a8706a39f02ac9171627130792fc2f1170c01052e87e4c1b021e91308592c2c16ca4a0b2905825c416a2171d0bce87bb43da62d11049e8c044c4094b0b8600857c414ba1f930be287f14151209710f69827b44a0e0a21065c88c3414661f43049e8284c846a1e92b085c57c416e24a0b0b529182c15124bf90b8e87bb42f39460b8af88782413da33470b125282e16ca36d52905c57c413da0c4912835f02e2d760ca713c091e34f0162c21231987ef42d29780bab19857c2b0171751200594aa4bfe209db0f6d9d0ca80173a0f0bf098acca7656ff38b9c83214d91a278104538329c13b617db1c4082f6c741d73f384b28b004ddba16d0a1f9c258414697df3b571832145dcd6df386c88ac829be737bb0bd75d7ce9006610caaf9c24e461ed65f38539993ca8be70c01052e87e4c182250f33ebc94aa43da609db0f7687b6c16f608a70bce82d0461ee1e5105f4858ec3c760cdb0b6d823ec2bf60b472279826642bb21ea5054c984d465f564f385989a5ca89e70b91285a82b0c3d4a0a75057a87f62a1e70c25060082974182252a904ed87b6c114e0b41187b8794417d2163b0f1d8336c2db608fb0afd87bec2bb21fd904cc8588ca16a0b91049e85e9419860c690f2c5a5ce7bc66e73062e85a4c3ec60b630aee9f2a45cc56e738bf582dcc3c161ef0ab39d734ca62566738ba89beca8ce73a0f3b695e9ce4f3215dcad39c236c3db60cdb04ed858ec1b760d470b1385aec3cce69e2a639c5834bdf9747385d785d4458c216d10b1d878ec19b616db065d87d1c14ce0b470efa9fdd410e96fb3b5d99710cdd06453304ed877d41176171d17a35aece2be2085d1f9b97a0aa76715f10fc98236c3db60cdb04ed858ec2d760cfb0f3385b449dda0d9104cc82a24c61a171d04919e7e2836715f1042e8d68c2c4e0d27066d8776c19760d3b3d59c7b4413a216511c4452ace190a6232b959c20942bb152b386c8932cac5670c010b13914cc19b60ba111a0532ce180215f10b8e82c74d1660a890bd088752d16715f1052e87e4c17220d910544832ec157616bb0f5d826ec19b616db04ed8776c2fb60d470efd8229c15f6096704cc87b4c17b20af50f11824f4192a1f430fda514ce2be2162706938336c3bb60cbb069d85b441b227e338544820946da96e33a2e9831b29c671e673b19c276c82b9563386c885ed45225463386c8827b4608e16d10b7a85e72e4670b411e80858eac467522d05e794aa413b61edb05bd9d0ce114e620513c0920f4153178338af887e4c2ea216d10b1d824ec1a760cdb04ed8776c197609870fa38299c2ece0827069388cdc18da1e1d0bce94f4e13da1eed054487b4c104a2d1115088db52eba70a6737dc8336cdab145d38af887e4c2ea21e1d0bce827b43dda0a890f69820945b46092316889cdc2eda709d10f6882544d5e146d38400827c41946171b044d82dcc19e60d730f858342c5d515cd38400827c4628e0c5b0b2d8256c16e60cf30f798782c11e60a8b17545434e18020b23064289e04c40a0a99241e8306412c24c3d05fa82c741a455b5385fe83352d6a715f10fc982c4c3d5a0b8d2729829b43cda0d4f05a782f7c11fe0aff1d079e78c11b60bbf066d82cbc150e0d4705c8829d410ea0cc30b4a5394e14ba1f933229858f41b06084306218590c2cae080f0667828fc2ffe3a0f0f8294c4c3db60a3904ed95372c8a71f052c29987f48d2558538400827c42be20c5d0bc987e4c3eca08e50f8b835dc109e0c3f049f834fc3baa3a0f0b55836ac11b61edb05b982bcc19b609db0f858316c16161f9b0b1385aec3cce1ef10b7885a4c5802093105b18582416a60b4906d885ccc151215df0f69857b4621d469384009e24c1aae160f3f1a8366c10b63de305b987bcc1662093106b987c2c2e163f811da382602f1276f1330498295c3fee1fbf0b0693372c12779e3057b87a5cf7c616eeb789d0c4c741e1edb04ed8799ce6260b570f0782ffc96277be30ff75cc4e58024a12a989c2004da2609f0a189c279c196e0acf35095b44efc2616933a89c366c10b63de305b987bcc1662093106b987c2c2e1609811da385822fc27080104f882d8c3ec67ca913d48e6145cc629d113548cc12d4277be305475284e2be21f93046d82b6c3db65303066d85b6c13b61fc70b13821ec118e16bb0f33831b4621e089d04f687bb415121ed305128b08416a20db50be487f343be947e3bdae85bc2f7c717933b719b20c2d263faf0bb182d4cea92165b04ad82dcc19e61ef30f05823cc15167f5cbcf1c5834bc3a5e7cb4f1c5e742be2171d0544836442da225070b7a82534608d4ee3860882e7aedc70d9b042d82dcc3de60d730b8591d62d5c70c11052752b8e2f264d812140827c42f260d9b05cd85e6c10b60b730fb9833cc3de61f0b056585f2c16b60b2b0b859ed8c16a60ac50ef182a94188a160904d8833c4d61a1ef8bdb1c27c42ec60a4505a1830cc3eda5f54b1b1c58ec7d024d62beb1c291c2fb61f7ab6b1c2bb48ff94d638af89e00cf88a16ed1e205158e8d921763052285a4c1b360b9b0bcd82dcc3ee60cf30f85948a2dcc70801062e8338c2d260d9b05cd85e6c3f36085b05b987dcc19e60af30f79835cc3e160acb06b58316c2f161dcb047582cac17e6170b303187d9415ca670cb031c7ffcec7a63a3057b85bdc132e17bf053f87a5c177e1f9f043f858a4b646))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa6d0b3685e742e72162706938336c3bb608db069d9a01e3da235b704e85c01e18ba16f31cc28e09a800f0c5d06b985bcc16e61ef30b8d8366c14360a930b49952043e7a2498a5fdc58ec19b60cbb0af887e4cc6560c6d0f0e85e743dda09ed3f0d597ee13e2179334bd82a142d0a1e8506c28245c14ee1e7704c782e3c153e169f062f8797c12be175f0faf820241b3e557b0539983ec40a20d730b7985ce4f3c60b730f7985e7c2e360d9b050d9ddec2d261eaf0fb18bc8c4a4560fba63985e7cdef609393bbd5bdee3d5e3ffb3abd5ddee2ea26bbb0f689386cfaf26fb92954858ec13b60cdb05c3832ec3e8e176725dd9f7acdc65757b92f18948aaaf71fad05d685ce4f3c6497b0bcf5a5eea2f6617aa4bdc3214b496524aa8bdc29ccc3f9617b862e85e4ce8f60cdd056e8295c3fee175d0f2985afc14e638070b8d8226c16e60cf306b985a6c1a16179b1028897ec1525747b84009f4ec3e020c8105738279c1a2e08970bcb8595c1aae0b572f0e82a5c2c1a1e970b9c829ccc7760b6135dd8deec3fcd6bbb8ba89002a977715f10fc982274a7a563bbb204984349c3676d30b1d878ec12760cdb0b6d8276c197608fb0afd8261c3e8e17270bb382eec2d0e0b4705b38219c5b8a46bb0fd69eaea8d7743eb37195eaee2be21f930ba89d2ec113a1eed04f687b4c15120a2516888a84477a974bb8600857c414ba1f930bce82c742e3a1ed3054482d141b220d492b45824f43c46673b0b3a828842d29673b852e87e4c14660ac304cc93a2c2fb215fd0ffe87a943d257d3b862e924ec3dba160f329d826faaa770bed0ae6594ee100209f105399f8d4750a7512a49dc2c4c82d60adf047b82e7c197e1ebf06df8293c19ee16df053985ce486361f3f37ad82d849be617513ced85784180215f10fc995f6c3c124fdb066d8236c2c8e1f4705338821c16820d353ef487b4c2da20bc105a28e7329fb7163b2d4585b42afb70c0129ed8336c1876163b0b6883704e1b61790a9edc57c4197609870b2387d1c15120d350b8e820943bea65ab302d5e76e180215f10fc982274a5b60cdb065d8261c2c8e1f470533911341a6a7de90f11877d43da61fa1066a857b43f9a7e32a96dc30042be20c3b0b1d85b441b821e490bc89c36c17423a0f0f6d93b7413b61ea519835c36e18020b41276e822142c3e4ae305775bd6e1802640930869266c113a659b2fcd82d04c6b60cdb0b1d8e65c3c5d635b8af8829743f260b23065d823ec130e16470fa385c9c1b4e0d352a2d826b4e8b61ed12226877d43c760bfd0fe685f342db61efb392d907e4151236d50ba9820941a45725b8af887e4c3c9215ed04a487b4c1b667c050f175d16e2ea24b1aaa2dc57c4c0b60b51054485bb451ae0c6d049d8276c104d605b852e91134b6a61df4afcdc30043f2609510f68858ec12760cdb04ed8591c3e8e444d0413834d43bea1f550f30831b415da16ed0f69836cc6da9659b8af88236c4c0e0cdb0f248922293371f930bce87874163a171d0f698274cd1364b1b0600857c414ba17510f68858ec3c760cdb0b6d8236c197616470fa385c9c16ce0b410544834d4a00a1689049e834f4dfd1689b8600857c41b024b1b0ba887b442c761e3b049d8336c2db609db065d8821c17760827343482a22963717af22b182bbaa6370c0d24bc9750a8637632b0af887e4cc4360b61270d831b43c3a76d33204984342c76179d066d87bb413da0cbb3f0dc7b4c15120a252c655386e3f8e0827066d8276c12767a1b8f6882744d4371e9106c89c86e180252f90af85886e9be60c010ba89e0cc3d220d9105c89006cffd653b3063682d043c3a1f550bce836d4741e4c3ca00dd8accc8117feb8600857c43f8e0827066d8276c11b60cbb047d857eca5520b410544826642f4272b2a1f5c33b4fbd75a732c7585d44f3d616d10f4894accc566179cbcf5c30042be20a5d0fc9858ec3c760d3b066d85b6c3bb60cbb0b938299c17760b4705b38349c2f3a171d058e82a243da60b4506c88941cad1608b106a6824f4168234e10f11828649d1558eb8600857c414ba1f933b6999024c21a163b0f1d85e7419b616db0b8e82c74197608fb0afd85c9c17760b4705b387b4c15120b4506c88941ca70a568b0458825341586093d05a089e8c13321e2304a88286417b1416bb3359d9acf4d6084f0f4f9c9aaecd70cb70b3b9c9aaccd7080f051f9e9ae14e65a6ba989881446b2e682ab935c57c43f266f2b05b087d8415c246ab22d585d942eee0bdf069f829cc2e7258030b0687b7cc812610d3b69858ec12760cdb04ed832ec3e8e1767041398cacdc660c6d13d1878742f3a1eed04f6826d43da60a8905a882894987a65ab8fe68db528b57080104c0835cc11e616f305b9833cc3de60d9b0b2d8286c628e0c5d1acb8e614f4e61692a355c20042d0215d105bb857dc3c1e5ef50b9c9e78c15ee70ab0f7b99024c21a76d30b1d8336c19761f470bb39174c5b8970ab84669db4c127609db041390cac18d96f2ba6399bf2cd29656730bb285ddc17be0d3f05398deec794e77cb3195c26b486570ced0600857c414ba1f932d398e83cc8125ff130869db4c2f3a163b0f1d85c74163a0cdb0b6d87b4c1076173b065d85c9c1776167b05a382d9c15120b4506c88941ca70a568b045882b0c127a0b410f348235440220c1904a882214be51682b86b98e61416e627a906cd85a4c18ba165d13cc5bf2e3dbe0af72b395df2e100209f10af8831742f2656730fb2823943baa0a732c0185aac13560dab0506858345af60b73067982bcc3dbe1f0b06a587d2c18b60b2b058587e6c152616930f7885bc412c60b63049882d4c2c12173304e287ccc169240710ba48328c108a1e430f4c8a23419b20a892086836bc1b227832ac65c30042be20a5d0fc999024c21a76d30f0e858ec3c76179d066d85b6c3dda09ed046d832ec3e8e17270bb38db543fb60b3b0f6982a241962167104e48b444d5e20b41049e829a4420d694b8400827c418ba16810ee882f44bdea08f10f0585c2cff62) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1dcb225a85fba9a6f0c5d0bc987ffccfae0d8305c185e0c14ae1e570ffb8303c159e0d5f0b1f823fc17fe1eff0b149b39418720a39065287c942cde1f2f311b920dcd86d6237840685834942e1fbeae1bdf5e4ca4d6c3784008228c2e36089b05b9833cc1ae60d0b04d592132906f0b611028835cc16e6171b0451820342c1a7d79359387efaafaf340704f459f5e3ffe559704ff877fc10ae0c5705fb85fdc3e9e0a5f0b2f820fc3efe71d705399175aabaf7ca914e85975e80465d42a2ebc7c14b4d579d784ed9675e3db669d785bd8229cc72d71d78fff830e414720ca50f92829bc2e5e6797326b82d84741e4c73046d87b6c2f7e0cdb04ed82e442c7616bb266b85d441a1a16d0a66bc57c418521fc905445935e2be20a5d36ab836943f4a0c290fe482a2419760abb0b5d9747419b616db04ed825ec2df61dfb0f6d8229ceafa639704de9dbc42bfa16fd100885e643bb16d57b5cb82e44c4ae0ba504329655c1a1a7d96acabc2c8c2ea208d12c86858ec3c76093b217c8336c2db609db0afd85c9c3df60b7b0b539d19ceafa4d3504c185e6440216257bfcb85d443ffe08d10b1d824ec1a760cdb04ed8776c11f615fb05bd8221c16ca24110af7877a4b72d7f978fff82f14f72d6f9786008794413b237d705a059e5e3ffe08853dcbc57bcb72f5097058f5ae5e3ffe17bf263985834d3f96397854c920f42d317d978af887b6c792e09db0f0489f5aab2f16290f869545c9a2e560739258277c14fe0af70b2787e7c10fe0bbf0bcf8265c952e0a050539822142dde50970f0f5aa5eba921f92a54bc78642e720b13364b58a5e2be2093b0b5d9adc2b92f0bc51f235b25e14e645a7244b8787c2dde0b0530868b004de2e5f16a44bc24142dde5097a6c09fc5c812f20513df15fc5e844e1792af8bdb98cb6a96f178af887e4c14721faf049782f143bd26b7906a28251474ee1ed313eb82a2413b61f1d05bd927c29a2f0ae7392585bdaaa2f0b350f829245a8a2f0b050fdb5e45e1802086118b05a45e9cca09d0a48bc27c4902e0a11050482b9c13ce0d17044b85e5c2cae0b57210b830e414721fe705f39285e2ea20b9139f99002cb64d4217bc0b9505cd2f61fb304b29a41cb02d5417a9819361c741e5816bc0bc2d84c28d581784b29ce1c580148178600857c4e6ce50670f20825042ba20c31058485c243cee0a0f06879d79c3f66096516008299c19b6163b04db82e4413a21fb705b09ef8aebcf0a7320f385ce4b3ce49e729895679e40a2720724f3c28e4176e09b705c89ad9a83cf5b6705b085ce4cbf60a3905db826dc172209d10b1d878ec19b616db047d8301c2e4e0a670f7d82d9c40a20d73047985bcc16e60cf30f798366c2cb60a1b054985a4c3dc609632bb387a942f4a7c050f768d382aecf0c5d29c587edce2aa7878adb3def8c3f6d6b678ba89659c2da173678600857c414821641058885c443e2208910f848222412ae1f570b9c9059ab2cf163b069d8336c3bb60a67069388cda82cf16d10b1d878ec19b616db0fa385c9c14ce1efb05a385f9c14ba1f93363387b4c90ce093d058e8288c2fe96c678f7682b0c14e97467852e9219c127a17e90aec9ea0c3d4a463ca433c330c18d20a58a833c300414ba5ec7061c828e4194a4ba70b7287b9413ca099f0bef878fc2e7e7472a5d3c300414ba59a70f94822a4171e178f05a785f74187a088f3cd39169e16c26906bcd3dca1ca55159a7852e87e4cd78e54a704218310c148616430b69877743cde3da104579c37413b61edb0f438e83c13a21e3b0b6d87bec168e0a59053a831d410d20ced0b4a5529e964e4f27245382a142cee7be30fb75229e741e08db066d858ecde4e4eed0f579a41ade4f082f348353c9e8e4e5b270f0787d7c962547278af89328c3f255b27aa839ac9e95666526a593c2d8416265d27054287d7caa0e6526ae93c57c43f26678724939328cca4f4e1b3ae99db4c58024bfb35d95249e14ba17930fc982c8c19a61e0f05ee820f41ade5ff129548276c2d4e09832213877a4193e1fef102893604844f0d730b7982dcc3de60d9b050d85a4cc0f226cca213c5e4c11324b0d0554822143fde0c9f26c0881441ae616f305b987bcc2b960d9b1f7f8286c75ae607905a95af1e2be21f930536859b43cda0cff0b7f831bc165e0b91052e85d442da2163b0f1d8336c2db61f470b9382d1c2fea0a750f11987e2bd8f15f10fc99331c14da166d0afb82d3c18be17df3e6385e742c4e0cdb046d8e83ca40d7cc78fd99c81cd98f205129895331e180209f10af885e4c9c8e0a850b4287a141b0a0a7705c785a7c12be1f5f04049851c16c271470fd982e9412ca2c0105338599c3cce096737bd8336c2db609db0bed85d442c76087b0f6d826ec2da21e9106c882d046cc20a88b8a3d97ecb10e3a0eb0a3c5ce4aa0e73871600997ec466d4e47b2c387ecc12ca16730f399e11c16c274470b3b9c61ae48f15f105338259c64f60cdb0bed858ec13767ab2ba23dce1ce30e080f0f078b002f08f1f932989832dc2cee0b7704078783c3da60a670f338336c13b6163b0f6d919cacf0f162706938336c3bb608db069d9b61ae70f0a6704b38336c2fb6163b04dd9c41adb0f680706005361ea60617391d079441acb0f4f0705b0997eca30e167705399c61ee40e2050a8c3c300414ba5487052e93a1c2c7a7486a743c300414ba74870f94822a43b9e17dd061e9710ce50f09db05bd85a9c164617391c6382264190a0982ba43c5ce4a20d54878f72827943c7e173f38435621e930615f0b443c27447cf641b2b843db7cc2be27a23374182a2416a2171d0efa53c1e18020a5d05399241ccbf65d070f728279416ee1e3f0b9f83104550e093933395741e9a0e0cb729895341e2e72690728835541e2c4e0d27066d8776c1a767a1ab483c5f84d6a549078b3b94c4ae20f3ca30af85441e2be278033b699f11413da163b0b8e88982ec0f76f10b4c5581ebc3a160d0f4b5181e2f2616930549981d416c678b4b903d001ce00d52078600857c43f26) (ReplayFast.packedGroup 6 0xd9b0bb58593419261fe30f465a07e2dda7a04a40fcb3ec106a0b150ef65807e2c76162717805ffbe19b609db046d98a5a9fdf0c010b1a828d410424342a3f7c276c2e723080adf7c5d4451261ed0a5f7c57c43f261fff0536859b43efe1e37065f85a341b3975ef90089d81aabdf4055229a597beeaaa2fd6a2f7d0d5413b61edb2d775a7be2cca2c0115a3942d2a3df0c5d1a039292c3eb17eefa78685a62bddf0b7b045388edcd9ee4f0cab77c2594e8de2c00a377db83416a57aef84b29a532b5df08473abc9efda95df0a5d0f0e87e742c4e0927066d8276c198e0dc70b938211c131a592ea277d74bc3f660ba504328599412ca2c010b39879cc14ce16670f338336c2db609db04bd85bec3d4e1dfb0f6d8229ca8de080d2d57935bc196e08d723d7984329adf716f051c87c94ed5e71af2f9b82f5c1a6e173734d75c5bee95e4a6f2737999bc2e6e5f372401826fa9cdf0d372f9b9200c2d7d666f9d0782f5c3e0a72073bfe931ba94df746f3086834dc3e0a5083308682f5ce40e4c6fb663830dae8df610d0b9b551be90de15cf059f85cdcbe6e69b704df521be100209f139d7877442fa21fd10604832dc16ee1ff70f009d8348f5f08d72f9b9200c11ed6baf8434831a4c36973afb6d782b3c2c7e0d372f9b9a6dc2d7d6dafa557828e43e4a5aaf3b579c6bcf35f4d3705eb9a6be2bae4c77204b5c6be2f5e0a4f061b878bc741e6fb93abe82a3493b976af856a9eabc2dae6ae31c635eabeeffa572ead57c3004855e0a5ca557c300414ba4b2f265790abe2dca1ee5041b97cdce81d4cafa2579d2be2dae5f37357199e0a895f50af05b09dff4e15e1f0529895c2be741e0c36a857c7c14e40e784f2e0193cbc40a2475ca797d1734c21a0c36ab97d420cce5f168d11db9b3dc1532483d04eb52cbe171e169f05eb97cdcebe60d9ebe97c2c34cb1d5d2fb0c7944bada5f72053467534be111a4842ba97c2e2c2b962a56b297c5e2c3b962a56bc97c34e43e5d592fb5219070c3dfa6254b897c5bf42be9512fbae78281418ca17370400980bc2c720ca5069282f5c11ae0d370442832143bae15d73567931dcdb6240973df196bdc16421721067891c3c2f721692bc17c5e4ceaaa502eb417c2e3c1b3e71030bcf540be10260b52b017c34dc17ae43cf041b85b5c14e6720704428775c2bae69cf25719025c16c20a37061b822349c8543cf8400827c43ba20bd12f7a9d33aeb9f5ccf069b85cdcf39d45cfac5a82002f39f4a353cf19c432d39f080104f89ab3c3de216f105d8826c4130216310b0487c2c16e60d9b054985a4c2fc64ee0b567c5c2c3de6085b05499693c2d2542cf858689b1af99f0b0d05275733e2dae0bd7046b9933ae99f1f053c27833c2c99f1f0527a75133ed19e78cf84ed87b6cae9d68cf8f838249c74421f9d0af887e4cfbfa246105d9888da9e9f1737069b99d3aae9f77fd37fe59d3ecc9e0b61041b829ccba9e0c393dfe9bff4186e2051263b8575aba9f72071028830dc9b1e09db04238229ca29e7df5367b822542c69714f85399975aa29f0c010f6d82dec108e08a73f6682d04d9ee43f3064c5993ed49e0ca53df18575ab49f17e320c85a93ecbe6080105399c81c1302784f0f7885bc43d6209f13fc78206c19e60c8b1bf05e13e3c16170b3fd882dcc3de6085b0b4999ec487c17f8f862e95e3c2e167fb10f799e92aaf1f09f1062e87bc42de209310f58858243e160b7306cd8f2f4152615dd06be8a7429b1f15f10b5d8249c9f19658f8600829742dca1ee5041a85b7a931f1e3905d75c63e2c6a46f7051a5863e18020a5d2f9b9543c11520ca9065b82e3c159e15cf052785a343e0a1e1929475ca3e77c24606a947c2004d5c67df30b9c829cc86aa09db05bd8e31c3d4a08850f4782a3cdb624e7704479b43c1a4a7be32d7b85c8416425177238785a4c489e0a92a387c366c10b60b730f7985f2c2e1671773fca58c3efaaa0b910f1d8dd0410b16d0fa5718593c9506684caa87c27c4c41e0c0905bb87fdc2c1e08f70b4697bd4fc1e0a052c5b5f83e2e720c112c5b90d54190a09db0f6d82dec108e08a736d89b3dc15525ef7051a5883e18020a5d38db9e03c2dca1ee53a07d7c342dbe173906088811af01f46770502831942f4a74f70b469003ac01f1731216a5003efb6e43553abc8276c3db608472cfb9efdacfef0b43052290352f7ef0c010af887e4cf0067c450b8e82c743da615ed0544832ec19b60c3b0b1d827443da255f938e1567de180268872adb906cae3ef1635051a97bdc2c42167d2b0157bde18024af7044c82584168156f79e2b87f8cd76946f78600933dc14b95af784008330470cd4af7852e9b3dc2c6a0a35044c82254b9ef0803049e5b3dee1aa0a5ca67bc5954c4e974f786cf85afc14e676770400830043f260c8504428587c15de4c7736d89360415524e770bd79c1dcacee4ae3066085c9413021e2f049087c3478fe75793ebc9f65c3c76085d05a085b6c12da16910f7d998f43cb217331fcb5c5de3d720cf0a8bbc5fac3fd60b730fb98fbfc3f967f94a73bc28e48ac57677bb19977f2acef0aef3b718895a8cef1f05223b830e414720ca534db8367c2d7e17af24db951dcd8ef1f0d23db531de11e629c13f8b551de16c27be30577511de936e4076bc3bc5fac16e61e0b05259b7f2e0ef17af0f9f824e4d66d4077b4db8367c2d7e0a730b9c87c34f76e4b1b23dbc2564bb6d7bb785b08e83c9be61edb04ed9f7f448c20c251f1b5f6def2fa4802aedbc5d44e5b2780336bc87b42ab6f09ed05da87a4449c26343041a5a6de2d1a58b6a4dbc7c34dfe571b7862e85e4c174617a30fd18354c167e09bf0b469c2dc140a0c65325b82d8414e61f1306cd82dcc2dd60885044f90154f88a0b7f05f687ec42b9964b7853987c4cedc617eeac5bc5ce418225ffd1c405c2def2fa48032efe8276c2e726ffcaf9bc5e4c15aa4d3706a98355c2c1e7b36a39bc2a34b8857b37b29d834142fdd6b37854694c0cfb857337854682e44d10d633785cd87dcc2f16))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x81b054985a4c3ec654812aeb857738883080137da9e1dcc9e6578f04c066107f7020a5745808239c2c5216ad239b94c0cd88609db042382b1c138e08a70fff879d4f5de4d030f0692bbc3cd6728f06cb6de07cf020ae763c08239bcf03878153c0c304419adc7818b149508b0f03ba8155407ee075502bb818f329f90bb7032747367b66e0614ba0847045388edcd9ee0c691b7d828d3a70316bb04ed942d3c703166536d868e06101a7222e1c0c200410e256f70f7c826843c4a48d4f6c0c7b6ceffa5eeee6c0d880c183d8d81af9b820dbeb0372472a839ebbc92762336f2c0d7cdc11ada581840095de418b985818b90827a3f30359d75cc0c276c12765beeccc0c578c3d8af700d4c0c7b6c741ea080c4c0c2ce43cb1f181866d85b6c12f61f27367b82a63430320d30b8e8c85b030309db22119363b7d03172704538329c19b609db0bed858ec2d760bdb18eb75a061aca0a650f3297ff48845c6818b148c9fc9005fa81b981aea061aca4203221166a062c5269b6f540c7ec45f2daa818b56913bb95030d730b7982dcc3de60d9b050d981d3c5030d03718068a0613e2168904f6858242f3a0db12a9d672061b621ec8f640daebc14b9ac8185b187ce48ddd8c818600829742dca1ee50bef878fc13be4d2f0b6f61206165acf00fc40c5fac10360c1b05b9833cc15e60b8b0ae58366c2cb609cb0596b3c043fdda081b07c83003810308db05ed8336c2fb6097b0653a1c03de030b0d5780d420c899dcf018bc98338d8e01f7018bf687acb6e0317930fff857bc19c60b2d6380d99e491058701852e984d4cd921698ed80c31742e7a0b3d0b3c6ac061a72172ee580c2c1411dd8b01852b8355cbc39b3018bc982b14f6c60b52f180c7ab49a6da301852e87e4c1b460c6305318598c3cc608d305ab8783c139e1f5f069f82ffc17ba1f535c80836fc1a06f901865697cdb720315f1056a946fc2d62757f530085e1c108e0cdb04ed85cec19760dc7049d8249ddc027b3f0544825946f2dee018600857c43c125cff04309e45c19a209650f24821734c0315f123ffb70043c12f2010b9c8c20413b608bb0be3973fb140316ad38a77c80618020d810b9c8c204800a09db0f6d87a1c138e681f3b2f770062be2d40104e4857243f3a0d270eed834ec6a0dd4018600857c415120cbb055d85aec19b616db04ed830ec2c760c270b1387cec3db61f9d042e93ffc1b021e6104309e45c106a0cd1059c986fa9fff0c0104b882d04105a481ea3ffc57c43f660ba50b32825943e0a72ff066d858ec150e16c70b1387b4413a2791704e4947fc15120abb0b6d87cec178e5cfea8ffc30042be21e4905488364410920d9d05a09a07c15b61e950b6d820d43e76082d04b85cbfe2e760c0706e3993fcd9fe5cffb521825c2d9ff0c010b3087fe4d4860d70b27fc200413e215f105a48572496fe09210b38829c42efe0c9f04568f15cd59e0d9b05b9835cc3e1609810b04858c419e14b7fa49a85dfc16e208ad29c5835bcbaff0a3922b187fba9aff61df06005d5fe180215f10601989fc2cca09652f3f8782413927b3f0f68980fc997e7232af3fdd9fc2f0e7fef04235d9fe1802603f265f82d0411b63c97066d829ec12f61e690b4c589fe180215f12bdf87824ef7e0a350f30921fc19b6163b0b13821743c924fbea43fc5cec410e0971041687e741a4e1ddb069d93efe2e7209d0bbdfd1fbc108d57bfa3df85ce4f67d47bf8600857c42c6a0a350f30956fc19b616270fce85724105a0a8904b888a8c157555bf8600857c411b60cbb05a082a24eb3e08211fb0546fe2e7241beb0dfc2ed42f2141bfb35f8236c19b6163b04e88981c13220caeb35fc3004c9be1fb305d2821942cca1f05209f9ecfcd97e0b4121028ac1ad97f3bd53c5f532fe18020c030b1a820842c424f78bc5fd081418021ed104e8820842f820835379f87d345e7e16c6b79fcdb54c81209f5066d83674184e1decbd9fc30042be217870fc38211c19b616db04ed832ec3d8e0a27049d8249c15121ed104e89c86c3b9208210f4885f041b3a1f4d0ef6504fedc7e084704ed98a5adc7f0c012bef82d04c07e28d70b1d878ec19b616db06038371c16760bbb0b4387b1c100a0c9f381f9a07c14621e550f1685dfc115a1fb13567833c2e07f7c5f06c89d62ac07f0c010601828d414c209610f688e9f4153157df860085d04152209d10b1d878ec12760d3b066d85b6c13b61ddb06038371c17761efb04d382dec1a4e0805064f97b7c2d5a7edf06019877e2c6a16210b4c5fb7ed59e66deaf6fc27b4162a244706ce833d4106966df840082c8c2d864cdf06a4832743fde162d263b85cc42efe09810bd8833c299bf0c01061087964195d64df8400827c42be230811cc38276c16f616070f438211c138e17c7264f829cc3e0a4a9f0b569717c2d124005340f9d97c2e820a9104e8834ec3bb60d270fce8217417da094905b287d143fde4c770671826042d260d9b3b7182dcc16420d210f858262cc209765f860082d0494be1ed104e8829841b2260d4a52fc34ec3bb60d27042e827b4f8bf1e9514c95717e180209f10af89967c9b3e0b4135cf858ec1a760cdb0eed832ec1a4e0a890fce82d241a3a0bc90bbf82014656e0c9f0b049ab3c3f622846b5cfc30043da209d1390d8298419b608350b1393b0c3d294d9faacf9d67e880a15f0aacfce65c195d659f86009ac0cc6c61ed104e89467c3e2a7d1ea8cfc30042be20b41390d831842ca21e51066d830143e320a8914cb830ec3f321790a54fc30041806529f8b1a828d41532169904b08588416814c9f850287a942be26d1f065d8336c2c760c270b1387b4413a2085d27f78792418060a730ff79ec7c9cee0d6f1e3f832baf63f0c012e8f822b42efe1e2d06aa87f5416827d1f8be087d32ba3f51070ef65b47ec03e0cdb1b6a85a24ac3e09f104428327c3fde0a730b569ab3c2e620ce30b498366c16e61f0b208085822ac3f0c030b1a85794110a0a73223c85ab4193e1fef0bf58306c2e620ce305b982bcc3ed6) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa47160087b4413a2b3e1061a87a54176a0d911e1085e7367c315f104fa82d444602179cd1f0f5b8418ca0a650b6b9ab8c86aa2821044c7b7861a0a0a8ed6f0f45041a5a1f0572f0821b4149e55970b6b7978614e6d86139039e13c149e0dad04a78cadd2282460751c0a2d842dae0d9b05b085ce416e60acb7f70bdb843d1dfee1840087ec4e99e0b310b98826043e7217212b7b7db86110a5bd9054775b87f5c209650f39859cdb0c2936133c17eb8616269141627085ce42dadeae18b9c8339b55c30cf7061b85ce599c1f2e18f868339b65c309db36b18e88325c309d10f68917c4fac64feec170ca24dc341fce18fffb4684157ddce18fffb6184157dece1852285d8c8391cce18589b138319c309b115fb7d386100209f10ee882f443ee1e4e18f4c88b5b49c347e337397138746c20b6159b08317511c21edd059fb6184a00609bec470c317541c20add0b1fb6184a00616bed070f2d8524c2fb6167b087b7d5ec253031d0787f5b5ec30a8d0feb73d87b0c21f3f216794c0ce15dd761840083205b0c20a96d3b0c20042d02d861047b7ed87d6c21f17056f8340dcf41eb61ec309d9dc186dcb61e6609400b16c308ad23f187bc366c3084f6c30a4d86149e0c110b6b68d87fac2084f6c30a9183fac3dd610fc7b1183bac30801062ea898524c2a1610fb282394127e1fd7056f829cc1a061f050f56ac58414720daf77d087b7c11de160d0aea8ce5c1b55b161f6d0828bc2c1a73370f6f68587b0c20a97061b9b1dc2be21f932af79e5f43e1a5dfd3c0197fc4c21a7c450b8e82c74c31e09db0f698300c114e15ed06999fbbca219aa61840082aa4198275ef069e82ea3a4c342f957d0649862ecad8610b6f6898615aaec60e130e6a044fc18261cd4085cdbf8c3084704539c63bb8c30c01463082973d8c30c01052ebbc0518c316e50f72820dcbe1a2046ca30c2cd51f81e4618f189d4bb48c37ccf36977118610021e816c30bbc04189dd861856aa9e8330c354d544c08276c3df60b7b0b6d87c643c76170704688276416c9c0619600938ccf5ddffa1af9b8b31c1436552536417be86151a5c36d7d0c5d452f41cfa18f028341416ddf7a18f02a0e84dce5d7a186829fd732f431f0d0f6879e86155a4c72d3d0c29cc1a06dba10f8287ab4c3f9dba1d5d085cdcb46a5f36d5d0fce841a6e6a352f9b7ce863e0a1ead71408235c11ce79aed1d0dab3c3de283a18b7882cc4634dbda18634934d418b19da1d18087cdbdb431ead2c016b686160e1f07066d8276c11b6172705bdb9686741e7eeed2d0c3045d341c5a1ba67911e474860cf0dcd0c7ec4118a331106787a6862be2289304e8b52842c922606d8d0c3234a551d1a18fffbe404126de1a1ff50b0a8583431fff729085efbfd430b3571508295576421fff7b50aaa054e420936fb50c29741acad5210f0e9108c508209db055d87aec108e08a70b6d8776c8386083504638251c177a0d353897824f3c543f8a14150b0a87ad02aa80c150c7ffc3cfeff210fffb5484126e173937fe8276c127616bb6a50c30042be21ed104e882d4412a22706fc50c236c3db60bdb066d8276c2fb6097b0bc38329dc1420d652211b5483c1431fff5540879fd5e42ff218fff82214163e15ef045692b8b5e430a5d367b828d42c6a1655049e859f4ec7a1698d390c29553a4217397990aec8611b60bdb066d85f6c2f0e0ca7367b828d3e643d3212ffe824eba6430c010f688274416a20951104382d0419b60821147d674863ffe0885058f857bc2d5a4ae2fa90c5f6c194e6cf6ea90c7ffc14ca8520f290c7ffd6c42f9214290ea484126df921cc9087ffc2e720936cc90c7ffd12420936d490c7994df064cd6c490dbff413b6093b6410b808417b60cdb0bed825ec2f0e0ca76f10c2974d9ee1635051a82a641a2a5cf6fb10c7ffc2bddb621852e87ffc18ca0a656010b608411b60bdb066d85f6c2f0e0ca746108300c88f21635051a85fac1a2a088505b9824f4163e15ef06cd8338c2d5a0955064987f8c3cfd8c218fff857bc3ffef8210f3f87ffc110a0b1f0456b4903f0430a5d367bbbb03b0431fff3e218276c126ec821849d85aec180215f10f689dd0cca69e0218f689a86cca69c0218fff828e414de172f049b94aa57d027d97367b9ec0b1f83c7c17b60adf061a2e16770f4fa1f054f83a8c163a071f061b1ef6c0c3e0c57c43e0af6c1064482a141abe08df52e087ecc2cca096506b2b6b041806674304ed824ec2fae7d550f68994d43d22a0c1066d829ec12f617870b4c858d41a2a1e68d2e0c5e4c14e6dac1223c85fac10360b7306798572c12560d9b06458596c2fae16290b9ca5d042d5a0885040f87dbc19c665ef06497bb062c6a0a35068a904d31d830c0355407db07ad821e653aa175b07cd826b83272179b0612ca7542d360d39dc17ddc6c186ce835941339fac1fd40aee049c85dac1e16082a14122e1e770b4faaa041aca442304ed87b6c108e08a7341770b0719821f7704cfb33051902658f06b28be1c8845ccc18608820db19831f0562608355c121e15cf046fa1e05f701c4c1eda08345c2cee09770bc78357d9182a8c18b1485f5b9183c7410beb93b8c2e72b740e860c5ab4f09e7207622068306180208db0b93a3d0416826cf70523831842fb61f7b054c63d0611b6172738816dd063ede16ad53a065d0689ba312137fe69d068ac64726e3a0c30e4147217d7277191c9bb6830c0144a0830e4147283410f208335c176e09b70b148304546830b9134f79ad9b06830c01052eae504a6065c4304ed82dec108e08a7388187ca411520ca90b8785b5cd5c6630f0bd287c6372830d650b149108c2dae09db3e0191b0b1283e14104f385adda283aa8148a0c58a42dade141dbc0a6104181e0cd70b1485ab42e72724304ed8211c114e6cf7052e858d4146a0d15049e82554100609f7452082a6416f609db049d8e884176a09d0c520c221418ee1fb76920c7ec42e6274cef120c200413e264f30f7888ae42de1bc41862e87c2c19160b73067985c6c1b36) (ReplayFast.packedGroup 6 0xd071c22887ce43ffe17516a508981c14de16890462b42448919efb18fff8281414ca08855298857bc163e093745d8911e42fd6081b05b9833cc12560d5b06458596c2d5a8450c5d8c7ffdfe42a7210f3f74ec6180215f145988574416120ab70bbb85e041212e1b10b7bb26c4140a8cc1223c85fac110a0b730fdb831dc3c160d9b0b988338c2d5a0cf10649823e59921c9b1866b858a49486b1b185bd8211c114ede20f0d8c2cd4c8460b134b588599458020a670f338336c13b60c3b0b1d8335c13a29b810bc865ac619ae45174d58beac4eb8586b1b67bb02c3f5631e190fdb85ab4dcc59ab18400827c418060b0305018780c88f217eb0ff58206c18360b730fb9833cc15e61e0b05c58572c12560d9b06ad8312c11961fcb0fad8322c1696165b04e5a02c4110a1fb7063bacc0599220aa50b8983115db2216097c28826c41572608ce058e7cc414b980b1852ea9cc5ee6209db4f98c7a1c108e23b70b1a859f43d29f731849387e743c3a09f7424087edb4e63b2e16398c297416f6084704539b3dc146a1635054c85c54b9ed8b31e198a13455e0216654f0864cc63db69530f198ce205b702ea10e198c59dc1b1e1e9f66186f4c63ffe0ae7068b8215d28c284d13841917bdf861b531861c85ce5f261953184238229de861a5318fffb30c42cbec1a0fc98c7ffc19aeeae17e18824dbd2631fff449882c342fed89318fffb28c414721f255118a68c52c625134e098c297416f608a7367b824f418d20898f718c2fa4e899ae318600825141322523d246e6d8c617b6f5216040658c62d1a0ce7056b87f5c11ce08d70beb834dd2aa19a318fff8297c2d1a0bd6e518c7ffd64620b0d052f6c8c63ffe51354918c5a3419cefc30d118c7ffc2bfe168d0b9b7f0c615ae1fd704738235c2e6e0d376618f10c59fa20cbefa18db3ddb422163506329453c112a7df4e218ee0c59fa20b9efc18c2c0da181b8318539a60c3b063bbd14468660c79fa21f05061b858a42e72aa810601b76442c3e088555708b00414ce1e67066d8276c12f61edb0453b96839fa3bbd1646863f4618020a5d0fff85b943dca099f0bef820fd0fa308370b149d03b77a3d8d15668a0f45c7a217d7277185a35b0a20b357968829cdfba1e3d18539b1345e5a2fdd0c1e8c357d56a1fdd1eae8a7744161af8d0cee8c2c359ba2a1813bfe73746a106aa810601b98449b1dd5d18600857c43f260b850fc2834242fae4ee30b1485a342e726ffd04ed87c141476093b04fd82745ada217910410a7b44103e08c55e6887dbb3da38ed10fb78300c2d5a4562c768c58d525c23d010bc375b4614ba55f9046d82f6c19b617db04bd85e1c194ebda1367b824f415320803051a7cb46140a0a650442a73441abe1f6f040f829cc118abcd18b56b32449ced9cd1db08834dd7ca1acd18af887e4c14da166d0f1b858a42d1afb917aa88367389a3088d7d606134614caf8d18f329e33d38a1d8d1846f82bfd04c20a657da8723463e0a88d1dfa88267c2fbe498f6660b718450820cbb066d85e1cfa5dbf51dda88237c15fe096f0f1ca1d451ea377fd0f6d8276c2d761e6714208b0058ea30b0d330161d4796a2fb51db0885cdb76a3ec517528b0d4411feab51d1a8834db96a30a651420bcd462d7609db69a8c7b6c114e6cf734eb68d462c52b610e1a8c57c43f2695510536859b534a2d5510f1b92fbdf722f5518b13ad54688aa6cf6eaa8c2c34a2859551e728bc54414ca1e651420832ec2d760cdb04ed825ec3db608a733979bff3e2a3410d5f28a6a0599c209d71600aaa043cce0c033ceb6f946110a0a735540ad8455ca3dd910eeb739461872c65155408300d6c2209d70f6b9a7bd8c21c6518532858a45082c26169c087b5b34a31e3906377a946effa08db0f6d8336c13b616270f3382c3538a2825116009363b04a315f10fc9829b42cdac6c0ce28c35948845ec518af887e4c170a17850fc2826bc3c72a451277185f5b48a317d76228c58a480798451d980b3243f0a31ef93c8685be3b0a387c10fcf661462be21f930536859b42fbe0cff0b7f832fc160644790bf587fac10360c1b050d82dcc3ee60cf3057987bcc3c160d9b0fe58322c2cb609cb0b79a6e443c6efb91860885a342e72e390cdc8c5e4c1a5a0dad0b3f87ec43fc6a4e16b88ab2041925e391e3608589c124e0cdb04ed8236db421dd918b56b16433b23423d3a977b64613e2179312808311416a63fe30b0487a643d660ac9066c71646100209f1223c85fac10360c1b050d82dcc19e60af30f798782c2d16092b0fb58366c1916165b0bb585bcd55220bb10fd8826c413021e8d0b04858c4dce60ac163488aad41549c6918bc987894158a08f92e4082d4c3ba60c92d548c200413e216f1067882304130217217648833146fc1c291852e87e4c188616430f379808c166dec91e6488d29b59230c117cc07324613e21793223c85fac3fd6081b05b987dcc19e61e0b04958366c3f960c8b0b2d82a944a020c4505a9961e42c11d0918400827c5ef42ef11059085dc4136209810b0482b045569ef118400833c4ff2a0b3111537dc463f621fe31be075c4613e217930b98b544419e21e0b04858342c16e61f73067987c2c109617cb0ee587cac11d60b5b05959e0bdea221e25056283315b6020b530b0499fdc15c6176d3fac7d4468b9e3b672b3c754462f2617310678ae6843c160d0b052282dcc19e60b530be582cac3bc60c5d0462ae6844a0215f922e78311412fa7c34c088c57c4151217c552d082d933c23660326c78276c108e08a7367b9c63b6c23168d0b9ca3b05d421e611b3018276df8c1c61185869363c13b61edb6d08c3005a4220a5cf508c300414ba0c111c408276c3db6d21185bd8211c114e71f6d108c300414ba1fff06a087ca411521de70b5b85e3c169e1f4f0b678773c3f0217dd56f08300ddbc215f16c30911e4149e17eb05b98782d47c20d2d0bd6836b4129e747505b085b5c2d1a16290b9c8226412f60d7b05bd87dec19b616db04ed85f6c19760a670b43824ec124e)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4cd7049b6e4a6100228410b14b2d441b5a16bb0f5d8276c3bb608a776c088edcd9eeec8167d0a78a419020a737314678a614e60801062eb18a411ca0ae506d78577dcf920c1ef314f3e8417cec629d728a77230c531fff06c18357c11fe0bff0f7fb28241a5a0dad053987c15045228410b5d8276ddb024bb4c114c2c3528520d36de14c297411b60bdb066d85f6c12f60ca70b4c82a6418d26e8aca14c7cbcc2faa4298b1dad54485f184298bf58206c18360b73067982bcc171615cb06cd8596c13968480e814c577c11de17310671859343ed608eb067582bac16e61f73057987bcc15960c5b05cd87e2c17968480f3e4c23143f62ea810b7587bac13d60b730fb987bcc3c16092b0b65830ac19e20aa53586bdc43c7930ce32b8668f2618ba15dd1d2082f8c194625e10f89677263e0a8dc8f6e4fb82410da8fd0e6e4e3f4598618dc98589829cdb0c2784f3903aa5250b920dbf4bc46172614ba1f934364878f414c61e63066987cdc182216290b4685ce594120dad0bbfaf1048c0ee24106cd82dcc1596fee1064f82214bafe0d6f29c58281c2c0e16db04ed82b6dd41186c9ce648267d1fa20dad0eefaf1048c0ee24151c0820dd99820d9b0b1485ce416e60acb7f708287c110a5bd906776732788620dad7fa4858dc2faebc412303b89041b360b730565bfb843bae08851713bb60451a6ed8104ed87c1c3cce2c0140648275c178a0b650422b0327d71215d6c064d39dc2badff498bc985ce4182216290b46ac92410bebc41379a9181dc4820d9b05cd82dcc3ee60d4b056585fac18b6175b0bc5bfb84103e088576c08276c12761ed10fc896fbc135e4e774aa48e9041946f54905a982d0c185e7d550fcf7d5262f2608534cc0915232a930c5d0b2ea15243d322948c2a4c20042f260b5304a1939d419820da8d4a4c7ffc3bfe165f041fbf384126e17390608b19257882e2415b24827c43ffe0885058f857bc2e62eb894670833c36c9396495cc0b4d432c931fff0537939dc2bddc6498fff8299499ae16bb04ed857bc114e4563367b9675c14ddf24984abbe22364930a730f829e13ce40ebc41712082d842e727aef462487bbcb7b20ce3259185a4b189309f10af89181c1b360b7304c582b2dfdc29f892dec82dbddb0209db049d85aec3e0e1ed104e8a04443f221e490b2485a25c9120b650b0482fb43e8a9c80cfc4d2c8cb941ef89df409b3dd5921cf898bc982d4c3f860ca306a1915232f13d8610f5f82e7c197e0a97061b858a489de1f0d56c47ae262e620ce30b498366c1736085b05b987dcc3de60acb0ee585c2c18f216790678929c417625af6d6c4c34b5eb12d86106cf7d62765120c39051c858e4194a17250f92bc6251312e98905cf85afd6311e989af9ba12242faeb188c4c4e36042dbdf189f2c0823db63130b1360c497cdc149e0a9740c470627b0c20c36c0c4c58a4be6e17af0f17bca2415de7be30b988338c98ee0b610b499f65c1736085b7d0487dcc3de609db0bc58772c2e160b7b0b3c92c8d54c1f289aa3b9ebbb6513d861047b85b7c173e0a4f0b5f82a5c186e1629053987c14f09e17395e20924ece40ee241160082d84fee1e4898b5d8249c5082179cc244d7cdc1a6df8898600857c43ffe0a410b2082844162217110f8885b9c162e0c570f2b85d5c3eaef1090696b1425b0c2169706d682e5c14e61f0523038cadd95020d9b042d82dcc3de60acb0be585c2d16c20ce705b0858a419a2eae10b1d824ec19b609db0afda7425fdc21e172e4b8285c8ac60816ce84c28e41a4a08170bf3942d4b92e1ea50f0b857643fc609692b3c71426101ab909058685a5b7213e1092f3e8265b32130ce77970b61842d2e0c1152047c427b0c216976884f282418220ce6f084c2a3419cda109846ba48c42c52c6812277822b43ded9e098608b2823dc13086d66186b82618221f36e704c7c1514018e098fff827fc3bfe1f7f7e0482afbcc131fff0b2f82d7c19bec330fd04c30042be2093b0b5d97fe3d413093b0b5d8c75b94131f930fffbf02419a61f570687877fc3e6e168d0b14a8c03f8131fff7498a3024150a0b170f3ba602414bd8c098fffa90242eae090f046fa60242bfda4098fffaa0243cae0c0f06af87bfd3013708340c0a4cc350130a730fffad4c55ee20a39069287c956fe20c570bfb8597c126e172f0537a4cc413b6093b0b5d9335cfb2e75d4dbf8c30042be2bcf17cf882c442e221f110f8482e04108208170bf38339c15a269ef0b14858ec3c76093b069d8336c2db609db0eed879ec2bf61727053385a1c16f60847285a8349cb92e6cf7051a858d43d4ae5710fce7e7c765e2e9f10b148335d8ca1e9f1ed7882edc136e0cd734f7a47c5730250b4c8f8c22143f6e0c772df7858ec12760cdb04ed85c9c108e6cf7051a85954bc1ac13104fb85ab412d21fb10ff1959e42e625d7d067876bc755e2caf1719882b5b55e3e3310feb72bc7c66208e7046ba234365e315f10fc982e142f0a1f8504bb85f5d88a209aede78c2cd599e2171704bb8363d6f81ccf1d278858a411ce1fd7056b8339c19aece50d278f63c528c20bb704dba8d0419add8f18600857c4162217110f888205c2fce0ce73eaa858ec3c76093b066d85b6c13b615fb0b9387bec16f67466d7b8c30042be21fff5f3882c442e221f110f848315c1702084174b8829942cca1ea565b89659de2e1cb71867382b442c761e3b049d834ec19b616db04ed8776c3cf61727053385a1c16f60847069387e74d9ee08850b1a828d5cae30a5d354b87bd42caa1e953011858642cfa0898f4b8ec5c5636209db049dbc5c615a20ce6d8b8c339c15a2163b049d8336c13b617276398a1ac37ce31fff5e98b4ec417ee17f70ba78597c3fbe933104ed824ec2d76efb10fffae9c4aeaae520dd38c7ffc2f7e1fff0f82824dc99ae1ed141708300c88f217eb0ff58206c18360a1b05b987dcc19e60af30f798782c171615cb049587dac1b360d5b0fe58322c2cb609cb0bb585bcc2d5ab7010f46b41c4163e8ed10af29c00c2bdd) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x801646c87c041902ce58e46cc317501b20add0ffb858fd21b3d8610b5fa596410dacfd0c06cedd642cee1e9f572cb6184173eedc9053982c0c3e0afd68dbacf1d6415aaa7616c308340ddcb1c7598400827c586b216810ee882f4416ee08f7572c87c14ef061e0b0678834b594120b617a7070d673ab217650b6fbb72414e6f318ceace3965aab20adf0f0c829cc16261f0575b475567cab2ee094b2c79567a2b21fb30b328259412e62c010f3382c0c13b61edb0f829dff5f8120d2d41747456782b20d2d0f8282c0d1951c159e5049dff43db609db0b5d8a1058ea1ee59e580b99635cb3a6597d2c73967b0c2f658c72cc29cd14b1f6598589a59636cb30a73762c7596610da96598539b4c63ccb30a73402c699662be208890af3bc923f4b30a73752c857442beecc58f52cfc96415ce0ab7452cc7c1500b1f2598fc9b896415a67f55462c789663ffecc590bcb8353c2fbe1f7f0b7fb6185d8b30cbf7704b4c6398b31f05462ce5165f0b208b70667b116328b308010f808595d88b30b136c30b4c63f0b3d85905bba0163b0b3c85906969e13ce5a28058e42cc7ffd00b2167705fb8203c3c1ed8617fcca8425941180598589b7e63ff330b1353b0b7e663ffe95990bb285ddc3d3e0bdf0fef828fc1a7e1fd70b14bf66415aa1f0d0f5697ad42c1a1edf0b9c828bdeb020b9105b0b8e646f762e0739f978e6616c237bb06d78f29cd775fd99856f85a35e9d215df0456878642e720c115578abea4110acd80caccc29743f261fff6c30bcc643c32849906218290c2c860ad30b698283c13fe1ebf70cc83044166de199859b858a42d1a1739734c835fc1b5a6409052a878742beac6c10fa39966c19b6163b699079a66115a72073c2785e4cde6a46073a3a8366c17360b730fb982b2c2fd60c5b0bc5bfb843e3eec99059ab3824a6366e633638a6c643cddec99843fa32654d821e6ec64cec684178a1de904ed877643db615fb16c6957cb0933b899067bb4c6371331fff744c85fdda631e8998600857c5a6320831061885c241a1e0cd70b9c8304594120d2d06d69c81cf09e09f723039d1d514820d9b05b982b2dfdc20c77438c82edc9cee1fb6c38cc77a4deba0c0778c08281b3633cf89042982d8c1686854951e47cc663eee1e3f698cc20043ffe1f056b0c85e5c1a9e17df0fbf823fc2dfe0cbf6618834b41b5a167f7c18b4464e40e46073c27af10516c20d9b05b982b2dfdc24a7104f7b77a42e625af705909d33ba2330c03223ca6144464e0d1f05b0822143c6e16290b4685ce5db0209db049d82cbd785255f8eb0cc31742f261fff63f485b74170617830fc18295c1abe163f05ff87bfc2d7eafe90581b60c41a5a0dad04bfa7fa5bfd274750f058242c2e160b730fb987bcc10961f4b05658772c10b6792f43149dff415b615db0b6d8776c140e08070ef785cc419c64bb5065c8324c3cf21ee3253894e2c18f2166f0f12947bbbfd30b6173f467fa6110a53b50ef76bfa7b0620d2d06d691b4c9e6a0b610442b9fa61a6e1739431471fa610020c5d0fffb47a4125217290f738363c3f1e174f04e78313c191e83e90696836b5bbd21e4ec1f4e3d459411fde98f278323dbbd309f10bc9b8f242e620ce30ae58772c17960b730fb987bcc3e160c5b048582e6c15d60cf10649836c42bc616cd0b0482d4c2eda0a4ce8f4c7ffd19d21dff042b8597c107e0abf0f0cb33a43c0644790bf58206c18360a1b05b9833cc15e61ef30f058572c12560d9b06458596c139616f37e7482d8594120937069685ce505d208850af7beaa4163d82e9ef94b1ea3f9d31fff7b10b5e841a5a8e090608824db99d316ad4ee4633a63c32d4e8fa74c36b58d02ca08ea74c2005d6d20d17044b82d5c2c020d01054b8239c2c52168d0b9c83045c6620d2d06d68365d41d2db696bb4683a6110a0c174db48585c2e621f9b042d87ec415e61ef305f985c2c13c208f0ebb4d11e4c0ea1f9b057982fcc13c237bb77c487f9bb6d38429060b66da6110a75b4f5b4c29743f26fd690f1e8334c1b7e1f370b1485a3418229da10696b22a3fad3cdc962b48359414ca1e650b1487a742d3a0a9d0bebb0624106ee4892101b7ca38ad3cfa944b485b7d1fa20dad06968777d515284290677625a788620d2d4ee4aa2a418060a036ec885fac3fd6081b060d8286c16e61f73067982bcc3de61e0b0ae5824ac1b360c4b04658322c1696165b04e585bcd54d2763d59346a9a6110a5ca10b0f836b57951b269c834abea42c3e0aef4034ab68416c2d069783485ebcb3ae1de905e28276c15321e6704bd8b00419b60b650bfd8301c108a0cb926c595ce4deba1ee30b588324c2f720cf0f834c5e4dd9c2e4e0e834e1604100190698aebb0625af420b6163d4601a610026e730b78824c416622e472bda6bea61822c7a8e7d4c267c173ee60906d6834b410bea8a9421487dbb8f530801062e87ffd47528ba90fb282b943fbe0dad681462ea75152e3a906d6858dd275384290aeb78ea63ffe0936d1d4c5e4c3ffe8ca94ee4aa2a418060a030f0185fac3fd6081b060d8286c16e61f73067982bcc3de61e0b0ae5824ac2cd6091b0b8d8366c1ab60c0b06258232c3eb60c8b05a58596c139616f37154857bdaf42faa9058fbb60413b6093b2df7829bdd9c21e9905a98ff8c59ae1ec52beb7eaa6100209f10bc9b32443c4a0ac5066295ce416a61609066085d8dc8c1e2a986d685a35bb22dca905b7af2a70852091eee54fb60413b64bb9314baf0a42f9d8ca98400831743eca0ae5048085c0411de173106718593411d61f730ef98242c89d9a8a9a23ca772391531fff05ab8783c3ebe0d3f0eff836b42efe0a730f82a7725f1024478ef94c7ffd9e521dff0b1487cdb9e531fff6b9487dfc2c521e36eb94c7ffd94120d2d4394aa3042cbd87298400827c5665216810ee882f4418125ef50bdb834158b41b3298fffa8ca414be162905eb68ca63ffeb929042b87f7c14e6e529058f878142bde9dc96648824dc118a4cd779a8829bbca531fff76c08276c2d76) (ReplayFast.packedGroup 6 0x885040f87dbd7d0beb8951d077a174852b63112db7ba17ff421f6ed742f61856d0ac8396b2c836fb6d0b0c39051c858e4194a0d250b9287c957c0a086d0bd6836b50509ea85a23c87fac464e84290fb99728418961fcb660278a16d9ee17a50442bec13050bb4850b1b834ddd90a93a9223c7b2168c0e085b0f7985c2d81927474da42c58a42d1a0c115c4282ffc2cde097f4ff4bbe23710be8850bbfb80143fdde885ff82bbe2410dec08523038216c3de6170b3a3abae24155dc085a23ca10a4155dff058b3285e94110a9d050601911e43fd61f73062587f2d060a624d5f40bec141a5e84290be77ec1618020a5d62829f65c10d20c697504917cc1682093d04ed82d543d0e08470f4a830d3060b0aaf0b57821bd980a6c82ce82db6c41552e5056a8282abc2d5eeb891c0b754177d026cf76282794162f9ea505f5c49ef8b8a0b0c01052e9f65dd41225b704ed878ec16f616db044c87bec2fd20be9049e82d04a3ba523d0b6c8230c82e1be058b5f836fc2f5e1e2f061ba5e242c520c0305898780c88f217eb0ff58206c18360a1b05b987dcc19e60af30f798782c3ed60c4b0fe58322c2ed616f3403482d85a4c2088577d08587c15de1f3f4602b30163fc6f510c602c7a3419c617310b2685854ea5de4058fff8360c2cae0a3f0bff827fdfff21639065285c943e4ad8610f5f836b41afe0bef7002e10a4d8f2447975c49db8bfff3ae596c3087afc1b5a0d7f0539911e43e0a842905f76dfe743f2a7f9051f85ffdf1f1a7f9fdfc82f7c15fef8f8fdfce6fe4109e15cf7c7c66fe797f217770487be3e397f31fff69fc857fc3fbef8f8e9fcf8fe42e6e9ef8f1fcc58a507f217574f7c60fe618020a5d0f0c85ce5e1720801062ea13e553f21f65047287a7c127e0d3f04808357415bec839051c832943e4a82f906d76a7e713f2d86105cf627e7c3f20a050b3287a957bb2e0f8f0fcf61857e71a1f984f38225c2f2e16570473a13e5aec19ef98400831743ffef8f90bb287d9411ca0c970bbb8213c3d3e0bdf0fef828fc1a7e090106aeb236418720a390b1c832943e4a0daf0feb858a509f20adf417cef3e580c2cce0de7cc5994190a0d030f56b8e041752178b0fb987aad4b021dd50b0682d84d66e1edec27cc2b553c11f8f98600857c5f8f20a050632829942cca1ea5573cb83e412821709559c783e6180215f10fffbbde42c820889062b8255d3171ef79e3bc82cddc7521e370f9b820dd8312d86153ec828e57ea1c7798fff87864110aab790bef87dfc19fedcb8d5bcc300414ba1fff61bc85b943dca099f041f878fd2171c379da5cab5e41abe0b5f066fa0365b0c2a7c0d6bce65e41b061f1f0539b61843d7e0c110b46ae5e43cde0a396ec8a316372f309596148765e615aadce0ccbcf61853c1216bf06df82bbd6eb21725040085ab42e620ce32a87a05e63c0644790bf59b20c16e615cb4ec86b9e618020a5d0fff87ca411520ca90ef385adc2f1e0b4f0fa782b3c2d9e1dcf561c858e42daed86105279ab8c2d1a388104ed82dec11320c030b5694a3bf8f31fff7b9c830e41472a4790ef385adc2f1e0b4f0fa785b3c3b9ed6e0f23cf6184149da479852e87e4c3ffee2b9051e8360c10860c430b2182b4c2da609570507877743fba09ff059b879bc115e70dd0b148276c3db60b7b0b53aa604741e0c0341dc87afc2d1a7d7912db858ec3c760cdb0b6d832ec2bf61efb69dc82e9410ca1dd90b8c83163a773f9b935bc85f64128a27011cd060ee62be20b23056a99f5c13061f2d04b9835fdf372d6b940dc8336cfaf21f9d35bc832ec1a3a4bfcfcdcc57c42d4a082537cbaaae419b6163b0b7dab8c418b20a890b8c82aecec0a16db0efd606e62be2d6b9066d832ec2bf617d90eec87d441aa2171925fea6183ad730c010b1d85bec160e0b656d5c82965dc621f18ed5cc300410d21f99246e6aae62be20cbb0afd82a24ec0a09910b8ca6183c5731fff565c87e5c3bee17df0fbfb72e62dfeacd16c30832fb59731fff525c820fc126eb4b9ec3087ffd1c120c11055f692e61802f8b904a0b2ce3f1730c01545c8590531731f574c847a2e7b0c21696d45cc300414bac0b9785cc5b943dca099f485cc5cfd0fa20ad54930702e7b0c2df3905cfafce61626ef38ef9cf28255c12c8d0f79cc36fc186e16296030b1383ee731fff561caece50e720d830f2b8303d98718739d72c8300db671bb39867fae0e3b6730c01599c8250556730a0f659cf618419eea78165046cce614ba1f930fffb28e4147a16d304ab827fc14e6d8610f82911e43d7edd910bf587fac10360c1b0f8f82dcc3ee60cf305798572c125608cb064582d2c2cb609cb409ca78e568720b37060885ce5cc722ed51840604e6174a096506b2bb8e53c73168d059b7b8e6166e0c11731c8236c19b6097b054c825a5d471e6398600a4b84127609db05bd8211c15324d7f1f007a8e78522f06905f7728e616261fff511c8315c14e6d8610f82b1fa344730c010539b61843e0a0b036a7485a5c2c82d108d61cc2b3d4421cc398b1f82ffd21b21efeda1cc30043cca9c5104ed87b6c16f608473bfe94a7b70731fff0fcb877dc3efe16ff641ce9f642f2e15f706a782f7c2fbe08ff057fab9656cb22cc70bf58206c14360b73067987bcc3c160c8b0b7988144155ad7a104f769f661002dbd90f40822dc3d9ece58edecc31742f26d8d90f6e82e8c2f461fa304318355c2c1e08df059f87d742ca6ddd95eecf6184137dddd9856a829cd9fa20d2d06d682dfc3e0a0c9306cd82e6c2f36085b05b987dcc19e61ef306b987c2c109617cb0b75877ac3b960b2b044d85c2ce8ea0b6137da85cdd446216290b9ca1365cdb286d906019b3dc3d46be8104b78208db9b1e6d9ab77a6b64180686d9aff885a641552e3c90bf766b67b9b20c0d063f9541d4502a2d9044f87ec5ee2248612b7b68b67db0209db049d85aec3e0e8110ee6ce5364113eed8104ed98a5c4c0e17ef0b4485cc4f3a994d98fd8bdc44adeec3810f7461366110a089f2dda85fbbb1b3))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0xc0f05078243c1a1ee0c5056a836b413ee0a730f8287865618a0c39051c834942e4a0bb7066b83045918aea85528287edb918b8719063ba29143f6db0c5d72c911e508521fb6f062f618419eda0c58fffb8d142f2e0bdf0bef87dfc11fe0cff057f85bfd70720c39051c858e4194a17250f92831bc165e1e370b14aad1413dd9b458b4683045bd09ab45ffd0832fc2d1a0c116f42a2914110a0d1ef1a2c7ffdf28a1765044b820fc2c7e1e3f059f85cfd90721639065285c943e4a9261056a833bc2e620ce36922a9413f28b0c5d0bc987ffdc80abe4506d182e8c2f46086304ae857fd90721639065285c943e4a633706496f9163ffee4450f7f877fc10ae165f0fef87ffc3c32d979055fb191556029244e322c7ffc140a0c85044282c7c2bde0a736b0c85c95148b0ce30b98afa15a48b81790400649163ffe0b130539b4c641472cc45053785cbc126e0c11521496fbb988b1fff051c829bc126e0c1179a89335bc88b0801062eaee143e2e1e9f061f834fc12020d5d641c830e414721639065285c943e4a0daf0feb858a519520ad505898340d6f0a0b610bf09ad4c98e60a8d0f6f6de17df421edf0477858342e620ce352c088d54ca5dbb858400a361416ae16010680b20e418720a390b1c832943e4a1fe705f38239c2c52d861054b8fc4c1b5a0c116f42a83a41b2d8d85d7428357c19bec8390f0c830e414720ca5069285c943e4a09af061785f5c2c52ee8505cf93b8c1b5a168d042fb7a15d50a) (ReplayFast.packedGroup 3 0xbf704078783d90720c39051c836dc3d6e08d76c30858a411ee9e090b4685eb41b5a0c114da29893410da69ef5f40b8a13df8bebc5054f8797c2ebe0a734be2911e5778997c58bf582dcc2b961f050bb785cc4ec69bbc58b5687c14c01e176ef5e2c300414ba1fff5bfc834b55d8a1f2904548279c3bce16b70bc78213c169e1f4f05678573d58720c39051c858e4194a0d250b9287c94111e170f0b6b858a5c8f20ad506d685a341822094f60e29181c10b61ef30b859d1d5d7120a8ee0e2c300dd50a0899348b82dec132209db13eb6bb162be21fff656282224192e0c570f2b8255c2eaef889745c836b4172e0a730f82911e508520a16e562c30042be21fff50628250410620c31057385ddc2fee)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xab704c787e3c1a9e174f04678333c3d9e09cf6c308313d90720ca50f9282b5d3c120d2d06d6bf7a3b84b080104f887ffddf8a16810ae8830242dce0cb70b3b82ddc2bee) (ReplayFast.packedGroup 0 0x400831743ffedc250f40878a4125217290f738579c116e))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = pos 8 ||| neg 12 ||| pos 16 ||| pos 22 ||| neg 32 ||| neg 42 ||| pos 45 ||| neg 56 ||| neg 60 ||| pos 76 ||| neg 84 ||| pos 90 ||| neg 96 ||| neg 103 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 8 ||| neg 12 ||| pos 16 ||| pos 22 ||| neg 32 ||| neg 42 ||| pos 45 ||| neg 56 ||| neg 60 ||| pos 76 ||| neg 84 ||| pos 90 ||| neg 96 ||| neg 103) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed33Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 8 ||| neg 12 ||| pos 16 ||| pos 22 ||| neg 32 ||| neg 42 ||| pos 45 ||| neg 56 ||| neg 60 ||| pos 76 ||| neg 84 ||| pos 90 ||| neg 96 ||| neg 103)) (b8 : f 8 = false) (b12 : f 12 = true) (b16 : f 16 = false) (b22 : f 22 = false) (b32 : f 32 = true) (b42 : f 42 = true) (b45 : f 45 = false) (b56 : f 56 = true) (b60 : f 60 = true) (b76 : f 76 = false) (b84 : f 84 = true) (b90 : f 90 = false) (b96 : f 96 = true) (b103 : f 103 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [16, 25, 32, 44, 65, 85, 90, 113, 121, 152, 169, 180, 193, 207] := by
    by_contra hno
    have : (pos 8 ||| neg 12 ||| pos 16 ||| pos 22 ||| neg 32 ||| neg 42 ||| pos 45 ||| neg 56 ||| neg 60 ||| pos 76 ||| neg 84 ||| pos 90 ||| neg 96 ||| neg 103).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 16 : Nat) ||| 2 ^ 25 ||| 2 ^ 32 ||| 2 ^ 44 ||| 2 ^ 65 ||| 2 ^ 85 ||| 2 ^ 90 ||| 2 ^ 113 ||| 2 ^ 121 ||| 2 ^ 152 ||| 2 ^ 169 ||| 2 ^ 180 ||| 2 ^ 193 ||| 2 ^ 207).testBit k = false
      have h16 : (2 ^ 16 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h25 : (2 ^ 25 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h32 : (2 ^ 32 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h44 : (2 ^ 44 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h85 : (2 ^ 85 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h90 : (2 ^ 90 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h121 : (2 ^ 121 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h152 : (2 ^ 152 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h169 : (2 ^ 169 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h180 : (2 ^ 180 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h207 : (2 ^ 207 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h16, h25, h32, h44, h65, h85, h90, h113, h121, h152, h169, h180, h193, h207]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 16/2=8 by decide, show 16%2=0 by decide] at ek; simp [b8] at ek
  · rw [show 25/2=12 by decide, show 25%2=1 by decide] at ek; simp [b12] at ek
  · rw [show 32/2=16 by decide, show 32%2=0 by decide] at ek; simp [b16] at ek
  · rw [show 44/2=22 by decide, show 44%2=0 by decide] at ek; simp [b22] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 85/2=42 by decide, show 85%2=1 by decide] at ek; simp [b42] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 121/2=60 by decide, show 121%2=1 by decide] at ek; simp [b60] at ek
  · rw [show 152/2=76 by decide, show 152%2=0 by decide] at ek; simp [b76] at ek
  · rw [show 169/2=84 by decide, show 169%2=1 by decide] at ek; simp [b84] at ek
  · rw [show 180/2=90 by decide, show 180%2=0 by decide] at ek; simp [b90] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 207/2=103 by decide, show 207%2=1 by decide] at ek; simp [b103] at ek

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
  have b8 : CertH5.Sinz.extAssign p w 8 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (7, true, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b12 : CertH5.Sinz.extAssign p w 12 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (12 : Nat) = CertH5.slot 11 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (11, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 11 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b16 : CertH5.Sinz.extAssign p w 16 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (16 : Nat) = CertH5.slot 15 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (15, true, false) (by decide)).mp ⟨i, (coord (q i) 15 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b22 : CertH5.Sinz.extAssign p w 22 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (22 : Nat) = CertH5.slot 21 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (21, true, false) (by decide)).mp ⟨i, (coord (q i) 21 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b42 : CertH5.Sinz.extAssign p w 42 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b45 : CertH5.Sinz.extAssign p w 45 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (45 : Nat) = CertH5.slot 44 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (44, true, false) (by decide)).mp ⟨i, (coord (q i) 44 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b60 : CertH5.Sinz.extAssign p w 60 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b76 : CertH5.Sinz.extAssign p w 76 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (76 : Nat) = CertH5.slot 11 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (11, false, false) (by decide)).mp ⟨i, (coord (q i) 11 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b84 : CertH5.Sinz.extAssign p w 84 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b90 : CertH5.Sinz.extAssign p w 90 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (90 : Nat) = CertH5.slot 25 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (25, false, false) (by decide)).mp ⟨i, (coord (q i) 25 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact Packed33Bank.L2Data.block (CertH5.Sinz.extAssign p w) result b8 b12 b16 b22 b32 b42 b45 b56 b60 b76 b84 b90 b96 b103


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
  have b32 : CertH5.Sinz.extAssign p w 32 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (31, true, false) (by decide)).mp ⟨i, (coord (q i) 31 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  exact Packed33Bank.L3Data.block (CertH5.Sinz.extAssign p w) result b32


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
  have b56 : CertH5.Sinz.extAssign p w 56 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (55, true, false) (by decide)).mp ⟨i, (coord (q i) 55 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  exact Packed33Bank.L4Data.block (CertH5.Sinz.extAssign p w) result b56


theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 :=
  (Packed33Bank.R0.main (Packed33Bank.R1.main (Packed33Bank.R2.main Packed33Bank.L0Proof (Packed33Bank.R3.main Packed33Bank.L1Proof Packed33Bank.L2Proof)) Packed33Bank.L3Proof) Packed33Bank.L4Proof)
