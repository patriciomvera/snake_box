import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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


namespace Packed34Bank.R0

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
((∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) ↔ True) →
  (∀ z ∈ ([(7,false,true),(35,true,false),(61,true,true),(31,false,true),(31,true,true),(55,true,true),(47,true,true),(52,true,false),(42,false,false),(42,true,false),(63,true,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
((∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) ↔ True) →
  (∀ z ∈ ([(7,false,false),(35,true,false),(61,true,true),(31,false,true),(31,true,true),(55,true,true),(47,true,true),(52,true,false),(42,false,false),(42,true,false),(63,true,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro A B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
  by_cases en : ∃ i, q i = (fun h : Fin 6 => (7 : Nat).testBit h.val) ∧ (s i == s 0) = false
  · exact A s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun _ => rfl, fun _ => en⟩
      · exact jall z hmem)
  · exact B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun h => False.elim (en h), fun h => by cases h⟩
      · exact jall z hmem)

end Packed34Bank.R0

namespace Packed34Bank.Shared0
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def bank : Replay.Store :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (.fork (leaf 130) (leaf 469803011))) (.fork (leaf 1275109379) (.fork (leaf 2348851203) (leaf 4496334851)))) (.fork (.fork (leaf 1275125763) (.fork (leaf 2348867587) (leaf 4496351235))) (.fork (leaf 2348900355) (.fork (leaf 4496384003) (leaf 2348965891))))) (.fork (.fork (.fork (leaf 4496449539) (.fork (leaf 4496580611) (leaf 638797008801739530532833755139))) (.fork (leaf 9060786307) (.fork (leaf 9329221763) (leaf 9866092675)))) (.fork (.fork (leaf 13087318147) (.fork (leaf 9866109059) (leaf 10939850883))) (.fork (leaf 13087334531) (.fork (leaf 9866141827) (leaf 13087367299)))))) (.fork (.fork (.fork (.fork (leaf 10939949187) (.fork (leaf 13087432835) (leaf 13087563907))) (.fork (leaf 955748349207967563039883952259) (.fork (leaf 1089541) (leaf 7147429601283)))) (.fork (.fork (leaf 11545476112387) (.fork (leaf 20341569134595) (leaf 37933755179011))) (.fork (leaf 11545744547843) (.fork (leaf 20341837570051) (leaf 37934023614467))))) (.fork (.fork (.fork (leaf 20342374440963) (.fork (leaf 37934560485379) (leaf 78582687194285503361908741))) (.fork (leaf 90718904295555) (.fork (leaf 81923079708803) (leaf 108311358775427)))) (.fork (.fork (leaf 90719709601923) (.fork (leaf 108311895646339) (leaf 108312969388163))) (.fork (leaf 117273036364967636236304517) (.fork (leaf 1105927) (leaf 8246941245443))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12644987756547) (.fork (leaf 21441080778755) (leaf 39033266823171))) (.fork (leaf 12645390409731) (.fork (leaf 21441483431939) (leaf 39033669476355)))) (.fork (.fork (leaf 21442020302851) (.fork (leaf 39034206347267) (leaf 39035280089091))) (.fork (leaf 79187223900077411688054791) (.fork (leaf 91818415939715) (leaf 83022725570691))))) (.fork (.fork (.fork (leaf 91818818592899) (.fork (leaf 109411004637315) (leaf 91819355463811))) (.fork (leaf 109411541508227) (.fork (leaf 109412615250051) (leaf 117877573070759544562450567)))) (.fork (.fork (leaf 1122313) (.fork (leaf 13745036271623) (leaf 22541129293831))) (.fork (leaf 22541666164743) (.fork (leaf 13745036271621) (leaf 22541129293829)))))) (.fork (.fork (.fork (.fork (leaf 22541666164741) (.fork (leaf 22541666230281) (leaf 79791760533807327459983364))) (.fork (leaf 79791760605864921497911300) (.fork (leaf 79791760605869319544422404) (leaf 79791760605869320014209028)))) (.fork (.fork (leaf 84122371432583) (.fork (leaf 92918464454791) (leaf 110510650499207))) (.fork (leaf 110511187370119) (.fork (leaf 110512261111943) (leaf 84122371432581))))) (.fork (.fork (.fork (leaf 92918464454789) (.fork (leaf 110510650499205) (leaf 110511187370117))) (.fork (leaf 110512261111941) (.fork (leaf 92919001391241) (leaf 110511187435657)))) (.fork (.fork (leaf 110512261177481) (.fork (leaf 110512261243017) (leaf 118482109776551452418818180))) (.fork (leaf 1138699) (.fork (leaf 14844279480323) (leaf 14844413698051)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 23641312026627) (.fork (leaf 41233498071043) (leaf 85221614641283))) (.fork (leaf 85221748859011) (.fork (leaf 94018647187587) (leaf 111610833232003)))) (.fork (.fork (leaf 1155085) (.fork (leaf 15944059559941) (leaf 24740152582149))) (.fork (leaf 42332338626565) (.fork (leaf 24740957921293) (leaf 42333143965709))))) (.fork (.fork (.fork (leaf 24740957888517) (.fork (leaf 42333143932933) (leaf 42334217805837))) (.fork (leaf 80999653353768227677749252) (.fork (leaf 81000833945388945089052676) (leaf 81000834017446539126980612)))) (.fork (.fork (leaf 81000834017453136398098442) (.fork (leaf 81000834017453136196747268) (leaf 86321394720901))) (.fork (leaf 95117487743109) (.fork (leaf 112709673787525) (leaf 95118293082253)))))) (.fork (.fork (.fork (.fork (leaf 112710479126669) (.fork (leaf 112711552868493) (leaf 112711552835717))) (.fork (leaf 112711552966797) (.fork (leaf 119691183188135269071143044) (leaf 1171471)))) (.fork (.fork (leaf 17043571204103) (.fork (leaf 43431850270727) (leaf 25840603766799))) (.fork (leaf 43432789811215) (.fork (leaf 43433863553039) (leaf 43432789794823))))) (.fork (.fork (.fork (leaf 43433863667727) (.fork (leaf 81604190059559036492267526) (leaf 81605370651179753903570950))) (.fork (leaf 81605370723237347941498886) (.fork (leaf 81605370723245044522893318) (leaf 87420906365063)))) (.fork (.fork (leaf 96216999387271) (.fork (leaf 113809185431687) (leaf 96217938927759))) (.fork (leaf 113810124972175) (.fork (leaf 113811198713999) (leaf 113810124955783))))))) (.fork (.fork (.fork (.fork (.fork (leaf 113811198828687) (.fork (leaf 120295719893927177397289094) (leaf 1187857))) (.fork (leaf 82209907429036952849072140) (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752)))) (.fork (.fork (leaf 114908697059469) (.fork (leaf 120899075936032527735685256) (leaf 120900256527653245146988680))) (.fork (leaf 120900256599710839184916616) (.fork (leaf 120900256599719085723467916) (leaf 120900256599719085723467912))))) (.fork (.fork (.fork (leaf 120900256599719085723451528) (.fork (leaf 1204243) (leaf 14844816416771))) (.fork (leaf 14844950634499) (.fork (leaf 28039358603267) (leaf 45631544647683)))) (.fork (.fork (leaf 85222151577731) (.fork (leaf 85222285795459) (leaf 98416693764227))) (.fork (leaf 116008879808643) (.fork (leaf 1220629) (leaf 15944596496389)))))) (.fork (.fork (.fork (.fork (leaf 29139004497941) (.fork (leaf 46731190542357) (leaf 29138736029701))) (.fork (leaf 46730922074117) (.fork (leaf 46732801155093) (leaf 46731190509573)))) (.fork (.fork (leaf 46732801122309) (.fork (leaf 83417800140907063963435012) (leaf 83418980732527781374738436))) (.fork (leaf 83418980840616371656237074) (.fork (leaf 83418980840616371454885892) (leaf 86321931657349))))) (.fork (.fork (.fork (leaf 99516339658901) (.fork (leaf 117108525703317) (leaf 99516071190661))) (.fork (leaf 117108257235077) (.fork (leaf 117110136316053) (leaf 117108525670533)))) (.fork (.fork (leaf 117110136348821) (.fork (leaf 117110136283269) (leaf 122108149311589196837830788))) (.fork (leaf 122109330011298504329281668) (.fork (leaf 1237015) (leaf 17044108140551))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 30238650343447) (.fork (leaf 30238247673863) (leaf 84023517546404981246148614))) (.fork (leaf 84023517546408279781031942) (.fork (leaf 87421443301511) (leaf 100615985504407)))) (.fork (.fork (leaf 100615582834823) (.fork (leaf 100615985488007) (leaf 122713866717087114120544390))) (.fork (leaf 122713866717090412655427718) (.fork (leaf 1253401) (leaf 13745439023113))))) (.fork (.fork (.fork (leaf 48932092846103) (.fork (leaf 48932092846089) (leaf 84626873552489231146975240))) (.fork (leaf 84628054144109948558278664) (.fork (leaf 84628054252200188107210772) (leaf 84628054252200188107210760)))) (.fork (.fork (leaf 84628054252200188107194376) (.fork (leaf 101715094462613) (leaf 123317222723171364021371016))) (.fork (leaf 123318403314792081432674440) (.fork (leaf 123318403422882320981606548) (leaf 123318403422878472489566344)))))) (.fork (.fork (.fork (.fork (leaf 123318403422882320981606536) (.fork (leaf 123318403422882320981590152) (leaf 26))) (.fork (leaf 154) (.fork (leaf 2080612379) (leaf 1946378259)))) (.fork (.fork (leaf 1946378251) (.fork (leaf 3959660571) (leaf 6107144219))) (.fork (leaf 2080595987) (.fork (leaf 2080595979) (leaf 698225385127853240133640929290))))) (.fork (.fork (.fork (leaf 10671595675) (.fork (leaf 10537361555) (leaf 10537361547))) (.fork (leaf 12550643867) (.fork (leaf 14698127515) (leaf 10671579283)))) (.fork (.fork (leaf 12550660251) (.fork (leaf 14698143899) (leaf 12550627475))) (.fork (leaf 14698111123) (.fork (leaf 1015176725534081272640691126410) (leaf 1286173))))))) (.fork (.fork (.fork (.fork (.fork (leaf 15944730714125) (.fork (leaf 33537051025429) (leaf 51129237069845))) (.fork (leaf 33537051025421) (.fork (leaf 51129237069837) (leaf 51131384569883)))) (.fork (.fork (leaf 85837127663781805736230924) (.fork (leaf 86322065875085) (leaf 121506572230797))) (.fork (leaf 124527476834463938610626700) (.fork (leaf 1302559) (leaf 17044242358287))))) (.fork (.fork (.fork (leaf 34636696870935) (.fork (leaf 52228882915351) (leaf 34636696870927))) (.fork (leaf 52228882915343) (.fork (leaf 52231030431771) (leaf 86441664369572614550765582)))) (.fork (.fork (leaf 87421577519247) (.fork (leaf 122606218076311) (leaf 122608365592731))) (.fork (leaf 125132013540254747425161358) (.fork (leaf 1318945) (leaf 53330676293663)))))) (.fork (.fork (.fork (.fork (leaf 53330676293661) (.fork (leaf 53330676293657) (leaf 53330676293649))) (.fork (leaf 106113677910169) (.fork (leaf 106113677910161) (leaf 106113677893785)))) (.fork (.fork (leaf 106113677893777) (.fork (leaf 106113677861009) (leaf 1335331))) (.fork (leaf 54428308889603) (.fork (leaf 54428443107331) (leaf 54428711542787))))) (.fork (.fork (.fork (leaf 54429248413699) (.fork (leaf 124805644050563) (leaf 124805778268291))) (.fork (leaf 124806046703747) (.fork (leaf 1351717) (leaf 29140078370853)))) (.fork (.fork (leaf 24741763391493) (.fork (leaf 55528357437477) (leaf 29139809902597))) (.fork (leaf 55528894308389) (.fork (leaf 55528088969221) (leaf 88255274378863047984037892)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 88255274414891845003001860) (.fork (leaf 88255274414894044026257412) (leaf 99517413531813))) (.fork (leaf 95119098552453) (.fork (leaf 125905692598437) (leaf 99517145063557)))) (.fork (.fork (leaf 125906229469349) (.fork (leaf 125905424130181) (leaf 99517413499013))) (.fork (leaf 125906229502117) (.fork (leaf 125905692565637) (leaf 125906229436549))))) (.fork (.fork (.fork (leaf 126943852662114104741478532) (.fork (leaf 126945623585576177102004386) (leaf 126945623549545180858433668))) (.fork (leaf 126945623585573977877397636) (.fork (leaf 126945623585576176900653188) (leaf 1368103)))) (.fork (.fork (leaf 30239724216359) (.fork (leaf 25841275035655) (leaf 56628003282983))) (.fork (leaf 30239321546759) (.fork (leaf 56628540153895) (leaf 56627600613383)))))) (.fork (.fork (.fork (.fork (leaf 56628003266567) (.fork (leaf 56628540137479) (leaf 88859811120685952419553314))) (.fork (leaf 88859811084653856798556166) (.fork (leaf 88859811120685952352403462) (leaf 100617059377319)))) (.fork (.fork (leaf 96218610196615) (.fork (leaf 127005338443943) (leaf 100616656707719))) (.fork (leaf 127005875314855) (.fork (leaf 127004935774343) (leaf 100617059360903))))) (.fork (.fork (.fork (leaf 127005338427527) (.fork (leaf 127548389367904913555996806) (leaf 127550160291364786691915910))) (.fork (leaf 127550160291368085226799238) (.fork (leaf 1384489) (leaf 22542605918217)))) (.fork (.fork (leaf 57728185999399) (.fork (leaf 57728185999397) (leaf 57727112224777))) (.fork (leaf 57728185999369) (.fork (leaf 89462576903014139050622984) (leaf 89464347826477860678582308))))))) (.fork (.fork (.fork (.fork (.fork (leaf 89464347790445215167578120) (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896))) (.fork (leaf 101716168335525) (.fork (leaf 128104447402149) (leaf 128105521160329)))) (.fork (.fork (leaf 128152926073696271925018760) (.fork (leaf 128154696961127348041973896) (leaf 128154696997156145060937864))) (.fork (leaf 128154696997159993552978056) (.fork (leaf 128154696997159993552961672) (leaf 90068884532266470469812234))))) (.fork (.fork (.fork (leaf 90068884532267569981440010) (.fork (leaf 128759233702948603344208010) (leaf 128759233702949702855835786))) (.fork (leaf 1417261) (.fork (leaf 59927477723173) (leaf 90671650296583557193433100)))) (.fork (.fork (leaf 90673421238059478307651620) (.fork (leaf 90673421184014633310388236) (leaf 90673421238059478307651596))) (.fork (leaf 90673421238059478307602444) (.fork (leaf 95119232770189) (leaf 130303739125925)))))) (.fork (.fork (.fork (.fork (leaf 130303739125901) (.fork (leaf 103915460010125) (leaf 129361999467265690067828876))) (.fork (leaf 129363770408741611182047396) (.fork (leaf 129363770354696766184784012) (leaf 129363770408741611182047372)))) (.fork (.fork (leaf 129363770408739961713229964) (.fork (leaf 129363770408741611181998220) (leaf 1433647))) (.fork (leaf 61026049810471) (.fork (leaf 34637770743823) (leaf 61027123585067))))) (.fork (.fork (.fork (leaf 61027123585063) (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894))) (.fork (leaf 91277957880799342247591950) (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102)))) (.fork (.fork (leaf 96218744414351) (.fork (leaf 105015105904783) (leaf 131404458746027))) (.fork (leaf 129966536164050399005032590) (.fork (leaf 129968307114532419996565670) (leaf 129968307114532419996565646)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 129968307114532419996532878) (.fork (leaf 129968307114531869905174670) (leaf 1450033))) (.fork (leaf 62126769446959) (.fork (leaf 62126769446957) (leaf 62126769446953)))) (.fork (.fork (leaf 62126769446929) (.fork (leaf 106114751783085) (leaf 106114751783081))) (.fork (leaf 106114751783057) (.fork (leaf 106114751766697) (leaf 106114751766673))))) (.fork (.fork (.fork (leaf 106114751733905) (.fork (leaf 92487031319405306755432466) (leaf 92487031319406406267060242))) (.fork (leaf 131177380490087439629828242) (.fork (leaf 131177380490088539141456018) (leaf 33538661834773)))) (.fork (.fork (leaf 29140480991253) (.fork (leaf 64324987412517) (leaf 64325255864341))) (.fork (leaf 93089501971846011145191444) (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364)))))) (.fork (.fork (.fork (.fork (leaf 93091568025196665124454420) (.fork (leaf 93091568025198314593222676) (leaf 134702322458773))) (.fork (leaf 131779851142528144019587220) (.fork (leaf 131781917195880447467733156) (leaf 131781917195880447467733140)))) (.fork (.fork (leaf 131781917195880447467618452) (.fork (leaf 1499191) (leaf 65424767508503))) (.fork (leaf 34638307680295) (.fork (leaf 34638307680279) (leaf 65425170161715))))) (.fork (.fork (.fork (leaf 65424633258007) (.fork (leaf 34638307581975) (leaf 65425170161687))) (.fork (leaf 93694038668630720082395158) (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638)))) (.fork (.fork (leaf 93696104703966975552176150) (.fork (leaf 93696104730989123407757334) (leaf 93696104730988573316399126))) (.fork (leaf 132384387839312852956790934) (.fork (leaf 132386453901671256282251430) (leaf 132386453901671256282251414))))))) (.fork (.fork (.fork (.fork (.fork (leaf 132386453901671256282153110) (.fork (leaf 1515577) (leaf 35737953558581))) (.fork (leaf 35737953558569) (.fork (leaf 35737953558553) (leaf 66524816023607)))) (.fork (.fork (leaf 35737953542185) (.fork (leaf 35737953542169) (leaf 66524816023605))) (.fork (leaf 35737953443865) (.fork (leaf 66524816023593) (leaf 66524816023577))))) (.fork (.fork (.fork (leaf 94300641405253634983526424) (.fork (leaf 106115288719529) (leaf 106115288719513))) (.fork (leaf 136902151184567) (.fork (leaf 106115288703145) (leaf 106115288703129)))) (.fork (.fork (leaf 136902151184565) (.fork (leaf 106115288604825) (leaf 136902151184553))) (.fork (leaf 136902151184537) (.fork (leaf 67624059232283) (leaf 67624193450011)))))) (.fork (.fork (.fork (.fork (leaf 67623924949019) (.fork (leaf 67623924883483) (leaf 138001394393243))) (.fork (leaf 138001528610971) (.fork (leaf 138001260109979) (leaf 138001260044443)))) (.fork (.fork (leaf 1548349) (.fork (leaf 35738221977645) (leaf 35738221977629))) (.fork (leaf 68723839311925) (.fork (leaf 35738221912093) (leaf 68723839311917))))) (.fork (.fork (.fork (leaf 68723839311901) (.fork (leaf 106115557138605) (leaf 139101174472885))) (.fork (leaf 106115557073053) (.fork (leaf 139101174472877) (leaf 139101174472861)))) (.fork (.fork (leaf 1564735) (.fork (leaf 35738356211759) (leaf 35738356211743))) (.fork (leaf 69823350956087) (.fork (leaf 35738356146207) (leaf 69823350956079)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 96114251522628260181950494) (.fork (leaf 106115691372719) (leaf 140200686117047))) (.fork (leaf 106115691307167) (.fork (leaf 140200686117039) (leaf 140200686117023)))) (.fork (.fork (leaf 134804600693310393056346270) (.fork (leaf 4362592317) (leaf 4362592313))) (.fork (leaf 4362592305) (.fork (leaf 4362592289) (leaf 4362575929))))) (.fork (.fork (.fork (leaf 4362575921) (.fork (leaf 4362575905) (leaf 4362543153))) (.fork (leaf 4362543137) (.fork (leaf 4362477601) (leaf 792320313167227029817276104736)))) (.fork (.fork (leaf 12953575613) (.fork (leaf 12953575609) (leaf 12953575601))) (.fork (leaf 12953575585) (.fork (leaf 17248559295) (leaf 12953559225)))))) (.fork (.fork (.fork (.fork (leaf 12953559217) (.fork (leaf 12953559201) (leaf 17248559293))) (.fork (leaf 12953526449) (.fork (leaf 12953526433) (leaf 17248559289)))) (.fork (.fork (leaf 12953460897) (.fork (leaf 17248559281) (leaf 17248559265))) (.fork (leaf 1109271653573455062324326301856) (.fork (leaf 1597507) (leaf 54430456635395))))) (.fork (.fork (.fork (leaf 54430590853123) (.fork (leaf 54430859288579) (leaf 54431396159491))) (.fork (leaf 124807791796355) (.fork (leaf 124807926014083) (leaf 124808194449539)))) (.fork (.fork (leaf 124808731320451) (.fork (leaf 1613893) (leaf 55531042086981))) (.fork (leaf 46734412128261) (.fork (leaf 97926681115943860034904130) (leaf 97926681079912863791333380))))))) (.fork (.fork (.fork (.fork (.fork (leaf 97926681115941660810297348) (.fork (leaf 117111747322053) (leaf 125907840344261))) (.fork (leaf 112713432342661) (.fork (leaf 125908377215173) (leaf 117111478853765)))) (.fork (.fork (leaf 125907571875973) (.fork (leaf 125908377247941) (leaf 117111747289221))) (.fork (leaf 125907840311429) (.fork (leaf 1630279) (leaf 56630151012359))))) (.fork (.fork (.fork (leaf 98531217821732469624815622) (.fork (leaf 127007486189767) (leaf 113812943986823))) (.fork (leaf 127007083520135) (.fork (leaf 127007486173319) (leaf 137221566992414602499211398)))) (.fork (.fork (leaf 137221566992417901034094726) (.fork (leaf 119310502125765) (leaf 119311039013063))) (.fork (leaf 119310502125705) (.fork (leaf 119311039013061) (leaf 119310502109321)))))) (.fork (.fork (.fork (.fork (leaf 128106595131529) (.fork (leaf 128107668971721) (leaf 137826103698209809360273604))) (.fork (leaf 137825513366366805143617672) (.fork (leaf 137826103662177163849269384) (leaf 137826103698205960868233352)))) (.fork (.fork (leaf 137826103698209809360273544) (.fork (leaf 137826103698209809360257160) (leaf 50033081294923))) (.fork (leaf 99740291233316286277107722) (.fork (leaf 99740291233317385788735498) (leaf 138430640403998419151503498))))) (.fork (.fork (.fork (leaf 138430640403999518663131274) (.fork (leaf 1679437) (leaf 42336231399437))) (.fork (leaf 51132458688525) (.fork (leaf 59929625468941) (leaf 100344827939109294114947140)))) (.fork (.fork (leaf 100344237589254090412032012) (.fork (leaf 100344827885064449117683724) (leaf 100344827939109294114947084))) (.fork (leaf 100344827939109294114897932) (.fork (leaf 121509793849541) (leaf 130305886871749))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 112713566560397) (.fork (leaf 121509793849485) (leaf 121510062301325))) (.fork (leaf 139035177109791426989342916) (.fork (leaf 139034586759936223286427788) (leaf 139035177055746581992079500)))) (.fork (.fork (leaf 139035177109791426989342860) (.fork (leaf 139035177109789777520525452) (leaf 139035177109791426989293708))) (.fork (leaf 1695823) (.fork (leaf 52232104534087) (leaf 61029271330891))))) (.fork (.fork (.fork (leaf 52232104534031) (.fork (leaf 61028197556239) (leaf 61029271330831))) (.fork (leaf 100949364644900102929465414) (.fork (leaf 100948774286038799349235726) (leaf 100949364581849158054887438)))) (.fork (.fork (leaf 100949364644900102929465358) (.fork (leaf 100949364644900102929432590) (leaf 122609439695047))) (.fork (leaf 113813078204559) (.fork (leaf 139639713815582235803861190) (leaf 139639123456720932223631502)))))) (.fork (.fork (.fork (.fork (leaf 139639713752531290929283214) (.fork (leaf 139639713815582235803828366) (leaf 139639713815581685712470158))) (.fork (leaf 1712209) (.fork (leaf 62128917192783) (leaf 62128917192781)))) (.fork (.fork (leaf 62128917192721) (.fork (leaf 114912858317001) (leaf 114912858316945))) (.fork (leaf 114912858284177) (.fork (leaf 114912724066449) (leaf 140244250521373594172883144))))) (.fork (.fork (.fork (leaf 102158438020456222074355730) (.fork (leaf 140848787191138354948751506) (leaf 1744981))) (.fork (leaf 64327403610181) (.fork (leaf 48933972254741) (leaf 64327403610133)))) (.fork (.fork (leaf 102762974726248130400632900) (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852))) (.fork (leaf 102762974726246480931749908) (.fork (leaf 102762974726248130400518164) (leaf 121510599237781))))))) (.fork (.fork (.fork (.fork (.fork (leaf 121510330671253) (.fork (leaf 141453323896930263275028676) (leaf 141452438435198677238186132))) (.fork (leaf 141453323896930263275028628) (.fork (leaf 141453323878914215296663700) (leaf 1777753)))) (.fork (.fork (leaf 66526963769429) (.fork (leaf 53332287332377) (leaf 66526963769369))) (.fork (leaf 103972048106303450790821912) (.fork (leaf 136903762026697) (leaf 119311307448473))))) (.fork (.fork (.fork (leaf 136903762026649) (.fork (leaf 136903761928345) (leaf 142662397308512430458568856))) (.fork (leaf 67626206978075) (.fork (leaf 67626341195803) (leaf 67626072629275)))) (.fork (.fork (leaf 138003542139035) (.fork (leaf 138003407855771) (leaf 138003407790235))) (.fork (leaf 1810525) (.fork (leaf 53332555767885) (leaf 68725987057749)))))) (.fork (.fork (.fork (.fork (leaf 53332555767837) (.fork (leaf 68725987057741) (leaf 53332555702301))) (.fork (leaf 68725987057693) (.fork (leaf 139103053717709) (leaf 121510330736797)))) (.fork (.fork (leaf 139103053652125) (.fork (leaf 143871470702081848601378972) (leaf 1826911))) (.fork (leaf 69825498701903) (.fork (leaf 53332689936415) (leaf 69825498701855))))) (.fork (.fork (.fork (leaf 105785658223678075989245982) (.fork (leaf 140202699514015) (leaf 144476007398866557538582686))) (.fork (leaf 1843297) (.fork (leaf 53332690051161) (leaf 53332690018385)))) (.fork (.fork (leaf 53332555800657) (.fork (leaf 53332555800609) (leaf 53332555735073))) (.fork (leaf 53332287299617) (.fork (leaf 106390194929471084095537232) (leaf 106390194929471084095537184)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 106390194929471084095471648) (.fork (leaf 106390194929471083827036192) (leaf 106390194929469984315408416))) (.fork (leaf 98) (.fork (leaf 226) (leaf 6913040483)))) (.fork (.fork (leaf 6778806339) (.fork (leaf 6778806307) (leaf 7718363235))) (.fork (leaf 6913024067) (.fork (leaf 6913024035) (leaf 7718330403))))) (.fork (.fork (.fork (leaf 876496006111077417330701516834) (.fork (leaf 15504023779) (leaf 15772459235))) (.fork (leaf 16309330147) (.fork (leaf 15369789635) (leaf 15772475619)))) (.fork (.fork (leaf 16309346531) (.fork (leaf 15504007363) (leaf 16309379299))) (.fork (leaf 15772442819) (.fork (leaf 16309313731) (leaf 16309313699)))))) (.fork (.fork (.fork (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 1876069) (leaf 59930430972003))) (.fork (leaf 64328477483107) (.fork (leaf 57731139264581) (leaf 64328745918563)))) (.fork (.fork (leaf 59930162520133) (.fork (leaf 59930162520101) (leaf 64328209031237))) (.fork (leaf 64328209031205) (.fork (leaf 55531981545509) (leaf 107598678076773038304034852))))) (.fork (.fork (.fork (leaf 130307766132963) (.fork (leaf 134705812644067) (leaf 128108474425541))) (.fork (leaf 128108474425509) (.fork (leaf 134706081079523) (leaf 130307497681061)))) (.fork (.fork (leaf 134705544192197) (.fork (leaf 134705544192165) (leaf 125909316706469))) (.fork (leaf 146289027247455171178430628) (.fork (leaf 1892455) (leaf 61029942616163))))))) (.fork (.fork (.fork (.fork (.fork (leaf 57731273482311) (.fork (leaf 57731273482279) (leaf 65428391780451))) (.fork (leaf 61029808365607) (.fork (leaf 65427854876711) (leaf 56631493189671)))) (.fork (.fork (leaf 108203214782563847118569510) (.fork (leaf 131407277777123) (leaf 128108608643271))) (.fork (leaf 128108608643239) (.fork (leaf 135805726941411) (leaf 131407143526599))))) (.fork (.fork (.fork (leaf 131407143526567) (.fork (leaf 135805190037703) (leaf 135805190037671))) (.fork (leaf 127008828350631) (.fork (leaf 146893563953245979992965286) (leaf 1908841)))) (.fork (.fork (leaf 66528037642343) (.fork (leaf 62129454243881) (leaf 66528037642341))) (.fork (leaf 62129454227497) (.fork (leaf 66528037642281) (leaf 108807751456828358694338600)))))) (.fork (.fork (.fork (.fork (leaf 136904835915977) (.fork (leaf 136904835915945) (leaf 128108608430249))) (.fork (leaf 136904835899593) (.fork (leaf 136904835899561) (leaf 128108474212521)))) (.fork (.fork (leaf 136904835670185) (.fork (leaf 147498100659037338362216616) (leaf 138004616012003))) (.fork (leaf 138004750229731) (.fork (leaf 138004481728715) (leaf 138004481728683))))) (.fork (.fork (.fork (leaf 1941613) (.fork (leaf 68727060930661) (leaf 62129722662989))) (.fork (leaf 62129722662957) (.fork (leaf 68727060930637) (leaf 68727060930605)))) (.fork (.fork (leaf 62129722466349) (.fork (leaf 139104127590605) (leaf 130307497500845))) (.fork (.fork (leaf 139104127393965) (leaf 148707174052606756505026764)) (.fork (leaf 148707174052606756505026732) (leaf 1957999))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 62129856897103) (.fork (leaf 62129856897071) (leaf 69826572574799))) (.fork (leaf 62129856700463) (.fork (leaf 110621361574202983892762670) (leaf 140203773452495)))) (.fork (.fork (leaf 140203773452463) (.fork (leaf 131407143362735) (leaf 140203773255855))) (.fork (leaf 1974385) (.fork (leaf 62129856946281) (leaf 62129856913489))))) (.fork (.fork (.fork (leaf 62129856913457) (.fork (leaf 62129722695761) (leaf 62129454063665))) (.fork (leaf 111225898279995991999184976) (.fork (leaf 111225898279995991999184944) (leaf 111225898279995991998988336)))) (.fork (.fork (leaf 111225898279995991730552880) (.fork (leaf 111225898279994892218925104) (leaf 67627817787491))) (.fork (leaf 67627952005219) (.fork (leaf 67627683438675) (leaf 67627683438643)))))) (.fork (.fork (.fork (.fork (leaf 138005152948451) (.fork (leaf 138005287166179) (leaf 138005018599635))) (.fork (leaf 138005018599603) (.fork (leaf 2007157) (leaf 68727597867109)))) (.fork (.fork (leaf 68727597867093) (.fork (leaf 68727597867061) (leaf 66528306044981))) (.fork (leaf 66528305913909) (.fork (leaf 68727329300565) (leaf 68727329300533))))) (.fork (.fork (.fork (leaf 68727329169461) (.fork (leaf 64328208916533) (leaf 112434528969722038816768052))) (.fork (leaf 139104933028069) (.fork (leaf 139104933028053) (leaf 139104933028021)))) (.fork (.fork (leaf 136905641205973) (.fork (leaf 136905641205941) (leaf 136905641074869))) (.fork (leaf 139104664461493) (.fork (leaf 134705544077493) (leaf 151125025727869210456785076))))))) (.fork (.fork (.fork (.fork (.fork (leaf 151125025714356761367576756) (.fork (leaf 2023543) (leaf 66528440279095))) (.fork (leaf 113039213253971786519593046) (.fork (leaf 113039213253971786519593014) (leaf 113039213253971786519461942)))) (.fork (.fork (leaf 113039213249465437307715638) (.fork (leaf 140204444672231) (leaf 140204444672183))) (.fork (leaf 136905775440055) (.fork (leaf 140204310323383) (leaf 151729341059218685667492022))))) (.fork (.fork (.fork (leaf 151729562420147570182111414) (.fork (leaf 2039929) (leaf 66528440393817))) (.fork (leaf 66528306077785) (.fork (leaf 66528305946681) (leaf 66527500640313)))) (.fork (.fork (leaf 113643749955258445950943320) (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216))) (.fork (leaf 113643749955258445145505848) (.fork (leaf 113643749955257345633878072) (leaf 136905775554745)))))) (.fork (.fork (.fork (.fork (leaf 136904835801273) (.fork (leaf 152334099125940578825339096) (leaf 152334099125940578825339064))) (.fork (leaf 152334099125940578825207992) (.fork (leaf 152333840858011647692439736) (leaf 152334099125940578019901624)))) (.fork (.fork (leaf 152334099125939478508273848) (.fork (leaf 122) (leaf 250))) (.fork (leaf 8523849851) (.fork (leaf 8389615707) (leaf 8389615675))))) (.fork (.fork (.fork (leaf 8255332443) (.fork (leaf 8255332411) (leaf 16980599003))) (.fork (leaf 16846315739) (.fork (leaf 16846315707) (leaf 16846250203)))) (.fork (.fork (leaf 1252872095844639916863203786938) (.fork (leaf 2072701) (leaf 68727732084845))) (.fork (leaf 68727732084829) (.fork (leaf 68727732084797) (leaf 68727732019293)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68727732019261) (.fork (leaf 68727731888189) (leaf 114852675792886373586534460))) (.fork (leaf 141304224768237) (.fork (leaf 139105067245805) (leaf 139105067180253)))) (.fork (.fork (leaf 139105067049149) (.fork (leaf 153543024963568506460930236) (leaf 2089087))) (.fork (leaf 69827243728991) (.fork (leaf 69827243663455) (leaf 69827243532351))))) (.fork (.fork (.fork (leaf 141304358985975) (.fork (leaf 140204578889967) (leaf 140204578889919))) (.fork (leaf 140204578824415) (.fork (leaf 140204578824383) (leaf 140204578693311)))) (.fork (.fork (leaf 154147487882384119948886206) (.fork (leaf 141304358969537) (leaf 141304224751809))) (.fork (leaf 154751987681179281534091488) (.fork (leaf 4210947) (leaf 4235779)))))) (.fork (.fork (.fork (.fork (leaf 4243715) (.fork (leaf 4268551) (leaf 4276483))) (.fork (leaf 4301323) (.fork (leaf 4309251) (leaf 4334095)))) (.fork (.fork (leaf 4342019) (.fork (leaf 4366867) (leaf 4227333))) (.fork (leaf 4210951) (.fork (leaf 4227337) (leaf 4260105))))) (.fork (.fork (.fork (leaf 4276489) (.fork (leaf 4309257) (leaf 4227341))) (.fork (leaf 4243725) (.fork (leaf 4292877) (leaf 4210959)))) (.fork (.fork (leaf 4260111) (.fork (leaf 4227345) (leaf 4260113))) (.fork (leaf 4292881) (.fork (leaf 4309265) (leaf 4342033))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4227349) (.fork (leaf 4243733) (leaf 4276501))) (.fork (leaf 4210967) (.fork (leaf 4260119) (leaf 4227353)))) (.fork (.fork (leaf 4260121) (.fork (leaf 4276505) (leaf 4325657))) (.fork (leaf 4342041) (.fork (leaf 4210971) (leaf 4243739))))) (.fork (.fork (.fork (leaf 4292891) (.fork (leaf 4325659) (leaf 4227357))) (.fork (leaf 4243741) (.fork (leaf 4292893) (leaf 4210975)))) (.fork (.fork (leaf 4227365) (.fork (leaf 4243749) (leaf 4210983))) (.fork (leaf 4227369) (.fork (leaf 4260137) (leaf 4276521)))))) (.fork (.fork (.fork (.fork (leaf 4309289) (.fork (leaf 4210987) (leaf 4243755))) (.fork (leaf 4292907) (.fork (leaf 4309291) (leaf 4227373)))) (.fork (.fork (leaf 4243757) (.fork (leaf 4292909) (leaf 4210991))) (.fork (leaf 4260143) (.fork (leaf 4292911) (leaf 4358447))))) (.fork (.fork (.fork (leaf 4210995) (.fork (leaf 4243763) (leaf 4276531))) (.fork (leaf 4325683) (.fork (leaf 4227381) (leaf 4243765)))) (.fork (.fork (leaf 4210999) (.fork (leaf 4260151) (leaf 4276537))) (.fork (leaf 4211007) (.fork (leaf 4260159) (leaf 4292927))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4227393) (.fork (leaf 4260161) (leaf 4292929))) (.fork (leaf 4325697) (.fork (leaf 4358465) (leaf 4227397)))) (.fork (.fork (leaf 4243781) (.fork (leaf 4211015) (leaf 4260167))) (.fork (leaf 4211019) (.fork (leaf 4292939) (leaf 4309323))))) (.fork (.fork (.fork (leaf 4227405) (.fork (leaf 4243789) (leaf 4292941))) (.fork (leaf 4309325) (.fork (leaf 4211023) (leaf 4260175)))) (.fork (.fork (leaf 4292943) (.fork (leaf 4342095) (leaf 4211027))) (.fork (leaf 4276563) (.fork (leaf 4325715) (leaf 4227413)))))) (.fork (.fork (.fork (.fork (leaf 4243797) (.fork (leaf 4276565) (leaf 4260185))) (.fork (leaf 4276569) (.fork (leaf 4211039) (leaf 4260191)))) (.fork (.fork (leaf 4292959) (.fork (leaf 4227425) (leaf 4260193))) (.fork (leaf 4292961) (.fork (leaf 4325729) (leaf 4342113))))) (.fork (.fork (.fork (leaf 4211043) (.fork (leaf 4243811) (leaf 4276579))) (.fork (leaf 4309347) (.fork (leaf 4358499) (leaf 4243813)))) (.fork (.fork (leaf 4211047) (.fork (leaf 4227433) (leaf 4260201))) (.fork (leaf 4276585) (.fork (leaf 4211055) (leaf 4260207))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292975) (.fork (leaf 4227441) (leaf 4260209))) (.fork (leaf 4292977) (.fork (leaf 4309361) (leaf 4358513)))) (.fork (.fork (leaf 4227445) (.fork (leaf 4243829) (leaf 4211063))) (.fork (leaf 4260215) (.fork (leaf 4276599) (leaf 4227449))))) (.fork (.fork (.fork (leaf 4260217) (.fork (leaf 4276601) (leaf 4325753))) (.fork (leaf 4358521) (.fork (leaf 4227453) (leaf 4243837)))) (.fork (.fork (leaf 4292989) (.fork (leaf 4325757) (leaf 4407683))) (.fork (leaf 4432411) (.fork (leaf 4440451) (leaf 4465183)))))) (.fork (.fork (.fork (.fork (leaf 4473219) (.fork (leaf 4497955) (leaf 4505987))) (.fork (leaf 4530727) (.fork (leaf 4538755) (leaf 4563499)))) (.fork (.fork (leaf 4440453) (.fork (leaf 4473221) (leaf 4407687))) (.fork (leaf 4424073) (.fork (leaf 4424077) (leaf 4440461))))) (.fork (.fork (.fork (leaf 4407695) (.fork (leaf 4424081) (leaf 4456849))) (.fork (leaf 4489617) (.fork (leaf 4506001) (leaf 4538769)))) (.fork (.fork (leaf 4424085) (.fork (leaf 4440469) (leaf 4407703))) (.fork (leaf 4456855) (.fork (leaf 4424089) (leaf 4456857)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4473241) (.fork (leaf 4522393) (leaf 4538777))) (.fork (leaf 4407707) (.fork (leaf 4440475) (leaf 4489627)))) (.fork (.fork (leaf 4522395) (.fork (leaf 4538779) (leaf 4424093))) (.fork (leaf 4440477) (.fork (leaf 4489629) (leaf 4407711))))) (.fork (.fork (.fork (leaf 4456863) (.fork (leaf 4424101) (leaf 4440485))) (.fork (leaf 4407719) (.fork (leaf 4456871) (leaf 4424105)))) (.fork (.fork (leaf 4456873) (.fork (leaf 4473257) (leaf 4506025))) (.fork (leaf 4555177) (.fork (leaf 4407723) (leaf 4489643)))))) (.fork (.fork (.fork (.fork (leaf 4506027) (.fork (leaf 4424109) (leaf 4440493))) (.fork (leaf 4489645) (.fork (leaf 4555181) (leaf 4407727)))) (.fork (.fork (leaf 4456879) (.fork (leaf 4407731) (leaf 4522419))) (.fork (leaf 4424117) (.fork (leaf 4440501) (leaf 4407735))))) (.fork (.fork (.fork (leaf 4456887) (.fork (leaf 4407743) (leaf 4424129))) (.fork (leaf 4489665) (.fork (leaf 4522433) (leaf 4407751)))) (.fork (.fork (leaf 4456903) (.fork (leaf 4424137) (leaf 4456905))) (.fork (leaf 4473289) (.fork (leaf 4506057) (leaf 4538825))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4407755) (.fork (leaf 4440523) (leaf 4489675))) (.fork (leaf 4506059) (.fork (leaf 4424141) (leaf 4440525)))) (.fork (.fork (leaf 4538829) (.fork (leaf 4407759) (leaf 4456911))) (.fork (leaf 4424145) (.fork (leaf 4489681) (leaf 4407763))))) (.fork (.fork (.fork (leaf 4440531) (.fork (leaf 4522451) (leaf 4424149))) (.fork (leaf 4440533) (.fork (leaf 4473301) (leaf 4473305)))) (.fork (.fork (leaf 4424157) (.fork (leaf 4440541) (leaf 4407775))) (.fork (leaf 4407779) (.fork (leaf 4440547) (leaf 4473315)))))) (.fork (.fork (.fork (.fork (leaf 4506083) (.fork (leaf 4555235) (leaf 4424165))) (.fork (leaf 4440549) (.fork (leaf 4407783) (leaf 4456935)))) (.fork (.fork (leaf 4424169) (.fork (leaf 4456937) (leaf 4473321))) (.fork (leaf 4506089) (.fork (leaf 4424173) (leaf 4440557))))) (.fork (.fork (.fork (leaf 4424181) (.fork (leaf 4440565) (leaf 4407799))) (.fork (leaf 4456951) (.fork (leaf 4424185) (leaf 4456953)))) (.fork (.fork (leaf 4473337) (.fork (leaf 4522489) (leaf 4555257))) (.fork (leaf 4407803) (.fork (leaf 4440571) (leaf 4489723)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4555259) (.fork (leaf 4424189) (leaf 4440573))) (.fork (leaf 4407807) (.fork (leaf 4456959) (leaf 4489729)))) (.fork (.fork (leaf 1204235) (.fork (leaf 1138707) (leaf 10200743947))) (.fork (leaf 10201686040) (.fork (leaf 286731) (leaf 1335307))))) (.fork (.fork (.fork (leaf 1138723) (.fork (leaf 1335435) (leaf 11274616843))) (.fork (leaf 11275427880) (.fork (leaf 11543085067) (leaf 11543863340)))) (.fork (.fork (leaf 11677319179) (.fork (leaf 11678081070) (leaf 12080021515))) (.fork (leaf 12080734260) (.fork (leaf 12214255627) (leaf 483339)))))) (.fork (.fork (.fork (.fork (leaf 1531915) (.fork (leaf 1138747) (leaf 1532043))) (.fork (leaf 548875) (.fork (leaf 1597451) (leaf 1138755)))) (.fork (.fork (leaf 1597579) (.fork (leaf 13422362635) (leaf 13422911560))) (.fork (leaf 13690830859) (.fork (leaf 13691347020) (leaf 13825064971))))) (.fork (.fork (.fork (leaf 13825564750) (.fork (leaf 14227767307) (leaf 14228217940))) (.fork (leaf 14362001419) (.fork (leaf 14362435670) (leaf 745483)))) (.fork (.fork (leaf 1794059) (.fork (leaf 1138779) (leaf 1794187))) (.fork (leaf 1925131) (.fork (leaf 1925259) (leaf 942091))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1990667) (.fork (leaf 1990795) (leaf 16643981323))) (.fork (leaf 16644137080) (.fork (leaf 10200743955) (leaf 10201751576)))) (.fork (.fork (leaf 286739) (.fork (leaf 1335315) (leaf 1204259))) (.fork (leaf 1335443) (.fork (leaf 11274616851) (leaf 11275493416))))) (.fork (.fork (.fork (leaf 11543085075) (.fork (leaf 11543928876) (leaf 11677319187))) (.fork (leaf 11678146606) (.fork (leaf 12080021523) (leaf 12080799796)))) (.fork (.fork (leaf 12214255635) (.fork (leaf 483347) (leaf 1531923))) (.fork (leaf 1204283) (.fork (leaf 1532051) (leaf 548883)))))) (.fork (.fork (.fork (.fork (leaf 1597459) (.fork (leaf 1204291) (leaf 1597587))) (.fork (leaf 13422362643) (.fork (leaf 13422977096) (leaf 13690830867)))) (.fork (.fork (leaf 13691412556) (.fork (leaf 13825064979) (leaf 13825630286))) (.fork (leaf 14227767315) (.fork (leaf 14228283476) (leaf 14362001427))))) (.fork (.fork (.fork (leaf 14362501206) (.fork (leaf 745491) (leaf 1794067))) (.fork (leaf 1204315) (.fork (leaf 1794195) (leaf 1925139)))) (.fork (.fork (leaf 1925267) (.fork (leaf 942099) (leaf 1990675))) (.fork (leaf 1204339) (.fork (leaf 1990803) (leaf 16643981331)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16644202616) (.fork (leaf 10200834072) (leaf 10939990040))) (.fork (leaf 92369177608216) (.fork (leaf 94568200896536) (leaf 95667712540696)))) (.fork (.fork (leaf 98966247473176) (.fork (leaf 100065759117336) (leaf 10201030680))) (.fork (leaf 12550602776) (.fork (leaf 10201096216) (leaf 13087473688))))) (.fork (.fork (.fork (leaf 109961363914776) (.fork (leaf 112160387203096) (leaf 113259898847256))) (.fork (leaf 116558433779736) (.fork (leaf 117657945423896) (leaf 10201292824)))) (.fork (.fork (leaf 14698086424) (.fork (leaf 15771828248) (leaf 10201489432))) (.fork (leaf 16308699160) (.fork (leaf 136349643374616) (leaf 11274616867)))))) (.fork (.fork (.fork (.fork (leaf 11275624488) (.fork (leaf 11543085091) (leaf 11544059948))) (.fork (leaf 11677319203) (.fork (leaf 11678277678) (leaf 12080021539)))) (.fork (.fork (leaf 12080930868) (.fork (leaf 12214255651) (leaf 12215148598))) (.fork (leaf 483363) (.fork (leaf 1531939) (leaf 1335355))))) (.fork (.fork (.fork (leaf 1532067) (.fork (leaf 1597475) (leaf 1335363))) (.fork (leaf 13422362659) (.fork (leaf 13423108168) (leaf 13690830883)))) (.fork (.fork (leaf 13691543628) (.fork (leaf 13825064995) (leaf 13825761358))) (.fork (leaf 14228414548) (.fork (leaf 14362001443) (leaf 14362632278))))))) (.fork (.fork (.fork (.fork (.fork (leaf 745507) (.fork (leaf 1794083) (leaf 1335387))) (.fork (leaf 1794211) (.fork (leaf 1925155) (leaf 1925283)))) (.fork (.fork (leaf 1990691) (.fork (leaf 16643981347) (leaf 16644333688))) (.fork (leaf 94569274638376) (.fork (leaf 95668786282536) (leaf 98967321215016))))) (.fork (.fork (.fork (leaf 100066832859176) (.fork (leaf 11274772520) (leaf 12550733864))) (.fork (leaf 11274838056) (.fork (leaf 13087604776) (leaf 109962437656616)))) (.fork (.fork (leaf 112161460944936) (.fork (leaf 113260972589096) (leaf 116559507521576))) (.fork (leaf 117659019165736) (.fork (leaf 11275034664) (leaf 14698217512)))))) (.fork (.fork (.fork (.fork (leaf 15771959336) (.fork (leaf 11275231272) (leaf 16308830248))) (.fork (leaf 136350717116456) (.fork (leaf 95669054717996) (leaf 98967589650476)))) (.fork (.fork (leaf 100067101294636) (.fork (leaf 11543207980) (leaf 12550766636))) (.fork (leaf 11543273516) (.fork (leaf 13087637548) (leaf 109962706092076))))) (.fork (.fork (.fork (leaf 112161729380396) (.fork (leaf 113261241024556) (leaf 116559775957036))) (.fork (leaf 117659287601196) (.fork (leaf 11543470124) (leaf 14698250284)))) (.fork (.fork (leaf 15771992108) (.fork (leaf 11543666732) (leaf 16308863020))) (.fork (leaf 136350985551916) (.fork (leaf 98967723868206) (leaf 100067235512366))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 11677425710) (.fork (leaf 12550783022) (leaf 11677491246))) (.fork (leaf 13087653934) (.fork (leaf 109962840309806) (leaf 112161863598126)))) (.fork (.fork (leaf 113261375242286) (.fork (leaf 116559910174766) (leaf 117659421818926))) (.fork (leaf 14698266670) (.fork (leaf 15772008494) (leaf 11677884462))))) (.fork (.fork (.fork (leaf 16308879406) (.fork (leaf 136351119769646) (leaf 100067638165556))) (.fork (leaf 12080078900) (.fork (leaf 12550832180) (leaf 12080144436)))) (.fork (.fork (leaf 13087703092) (.fork (leaf 109963242962996) (leaf 112162266251316))) (.fork (leaf 113261777895476) (.fork (leaf 116560312827956) (leaf 117659824472116)))))) (.fork (.fork (.fork (.fork (leaf 12080341044) (.fork (leaf 15772057652) (leaf 12080537652))) (.fork (leaf 16308928564) (.fork (leaf 136351522422836) (leaf 12214296630)))) (.fork (.fork (leaf 12550848566) (.fork (leaf 12214362166) (leaf 13087719478))) (.fork (leaf 109963377180726) (.fork (leaf 112162400469046) (leaf 113261912113206))))) (.fork (.fork (.fork (leaf 116560447045686) (.fork (leaf 117659958689846) (leaf 12214558774))) (.fork (leaf 15772074038) (.fork (leaf 12214755382) (leaf 16308944950)))) (.fork (.fork (leaf 136351656640566) (.fork (leaf 548923) (leaf 1531971))) (.fork (leaf 1597627) (.fork (leaf 13422362683) (leaf 13423304776))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13690830907) (.fork (leaf 13691740236) (leaf 13825065019))) (.fork (leaf 13825957966) (.fork (leaf 14227767355) (leaf 14228611156)))) (.fork (.fork (leaf 14362001467) (.fork (leaf 14362828886) (leaf 1531995))) (.fork (leaf 1925307) (.fork (leaf 942139) (leaf 1990715))))) (.fork (.fork (.fork (leaf 1532019) (.fork (leaf 1990843) (leaf 16643981371))) (.fork (leaf 16644530296) (.fork (leaf 13422362691) (leaf 13423370312)))) (.fork (.fork (leaf 13690830915) (.fork (leaf 13691805772) (leaf 13825065027))) (.fork (leaf 13826023502) (.fork (leaf 14227767363) (leaf 14228676692)))))) (.fork (.fork (.fork (.fork (leaf 14362001475) (.fork (leaf 14362894422) (leaf 745539))) (.fork (leaf 1794115) (.fork (leaf 1794243) (leaf 1925187)))) (.fork (.fork (leaf 1925315) (.fork (leaf 1990723) (leaf 1990851))) (.fork (leaf 16643981379) (.fork (leaf 16644595832) (leaf 112163608428616))))) (.fork (.fork (.fork (leaf 113263120072776) (.fork (leaf 116561655005256) (leaf 117661166649416))) (.fork (leaf 13422518344) (.fork (leaf 14698479688) (leaf 15772221512)))) (.fork (.fork (leaf 13422714952) (.fork (leaf 16309092424) (leaf 136352864600136))) (.fork (leaf 113263388508236) (.fork (leaf 116561923440716) (leaf 117661435084876)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13690953804) (.fork (leaf 14698512460) (leaf 15772254284))) (.fork (leaf 13691150412) (.fork (leaf 16309125196) (leaf 136353133035596)))) (.fork (.fork (leaf 116562057658446) (.fork (leaf 117661569302606) (leaf 13825171534))) (.fork (leaf 14698528846) (.fork (leaf 15772270670) (leaf 13825368142))))) (.fork (.fork (.fork (leaf 16309141582) (.fork (leaf 136353267253326) (leaf 117661971955796))) (.fork (leaf 14698578004) (.fork (leaf 15772319828) (leaf 14228021332)))) (.fork (.fork (leaf 16309190740) (.fork (leaf 136353669906516) (leaf 14362042454))) (.fork (leaf 14698594390) (.fork (leaf 15772336214) (leaf 14362239062)))))) (.fork (.fork (.fork (.fork (leaf 16309207126) (.fork (leaf 136353804124246) (leaf 1925211))) (.fork (leaf 1925339) (.fork (leaf 942171) (leaf 1990747)))) (.fork (.fork (leaf 1990875) (.fork (leaf 16643981403) (leaf 16644792440))) (.fork (leaf 16644923512) (.fork (leaf 16643981427) (leaf 16644989048))))) (.fork (.fork (.fork (leaf 42334217707533) (.fork (leaf 25839664226311) (leaf 113811198697607))) (.fork (leaf 29139004465157) (.fork (leaf 46732801187861) (leaf 48929945346069)))) (.fork (.fork (leaf 48929945346057) (.fork (leaf 48929945329673) (leaf 48932092846101))) (.fork (leaf 6107160603) (.fork (leaf 88521357615255) (leaf 125736550106432867944038544))))))) (.fork (.fork (.fork (.fork (.fork (leaf 88859811120682653817520134) (.fork (leaf 128154696997159993552978084) (leaf 1400875))) (.fork (leaf 103915460059277) (.fork (leaf 61026049810447) (leaf 135802505322663)))) (.fork (.fork (leaf 140244250521373594172850320) (.fork (leaf 1794139) (leaf 57731139264549))) (.fork (leaf 65427989127267) (.fork (leaf 149311710749391465442230478) (leaf 8389615731))))) (.fork (.fork (.fork (leaf 4309261) (.fork (leaf 4309293) (leaf 4243787))) (.fork (leaf 4243795) (.fork (leaf 4227417) (leaf 4325721)))) (.fork (.fork (leaf 4456865) (.fork (leaf 4456897) (leaf 4407791))) (.fork (leaf 9663807499) (.fork (leaf 9664815120) (leaf 9663832080)))))) (.fork (.fork (.fork (.fork (leaf 9866182672) (.fork (leaf 83572547584016) (leaf 9663963152))) (.fork (leaf 10939924496) (.fork (leaf 92368640737296) (leaf 94567664025616)))) (.fork (.fork (leaf 95667175669776) (.fork (leaf 98965710602256) (leaf 100065222246416))) (.fork (leaf 9664159760) (.fork (leaf 12550537232) (leaf 9664225296))))) (.fork (.fork (.fork (leaf 13087408144) (.fork (leaf 109960827043856) (leaf 116557896908816))) (.fork (leaf 117657408552976) (.fork (leaf 9664421904) (leaf 14698020880)))) (.fork (.fork (leaf 15771762704) (.fork (leaf 16308633616) (leaf 136349106503696))) (.fork (.fork (leaf 12215017526) (leaf 14698315828)) (.fork (leaf 1597531) (leaf 1597555))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem bankLink {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) bank :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 0 1 (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 3 (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 11, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [7, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 5 (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [1, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [1, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.sepC 6 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [2, 14, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))), (sz.lift (by decide) (m.sepC 7 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), ⟨(sz.lift (by decide) (m.sepC 9 (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 1, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 26] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.sepC 11 (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 11 0 [10, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.pinC 12 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide))), (sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.sepC 13 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.sepC 15 (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [7, 31, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide))), (sz.lift (by decide) (m.sepC 16 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.sepC 18 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.sepC 19 (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 17, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 19 0 [18, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [17, 27, 51] (by decide))), (sz.lift (by decide) (m.upC 19 0 [17, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 19 0 [27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [27, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 21 (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 5] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 17, 53] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 21 1 [20, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.sepC 22 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 6] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 22 0 [18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 1 [20, 18, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 30, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.sepC 23 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 0 [24, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 17, 57] (by decide))), (sz.lift (by decide) (m.upC 25 0 [27, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [17, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.sepC 26 (by decide))), (sz.lift (by decide) (m.upC 26 0 [27, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 26 0 [24, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide))), (sz.lift (by decide) (m.upC 26 0 [30, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.sepC 27 (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 29 (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 30 (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), (sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), (sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), (sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.sepC 34 (by decide))), (sz.lift (by decide) (m.upC 34 0 [38, 50, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 43] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 39, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [34, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [33, 39, 43] (by decide))), (sz.lift (by decide) (m.upC 35 1 [33, 43, 3] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 35 1 [33, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 36 0 [37, 38, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.sepC 37 (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 33, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [36, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [36, 33, 45] (by decide))), (sz.lift (by decide) (m.upC 37 1 [36, 33, 53] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 37 1 [36, 33, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [36, 45, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 45, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 38 (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 46] (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 46, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 38 0 [36, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [36, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 38 0 [46, 54, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 34, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [36, 34, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 39 (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [38, 47, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [37, 47, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 0 [47, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 35] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 37, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [38, 35, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide))), (sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.sepC 41 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [43, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [43, 33, 9] (by decide))), (sz.lift (by decide) (m.upC 41 0 [43, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [43, 45, 9] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 41 1 [45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.sepC 43 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [47, 59, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 45 (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 37] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 41, 61] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 37, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [47, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))), (sz.lift (by decide) (m.sepC 46 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 47 (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 43] (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 43, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 47 0 [45, 43, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [45, 43, 15] (by decide))), (sz.lift (by decide) (m.upC 47 0 [45, 39, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 47 0 [43, 39, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.sepC 51 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 53 (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))), (sz.lift (by decide) (m.sepC 54 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 55 (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 51, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 55 0 [54, 51, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [53, 51, 39] (by decide))), (sz.lift (by decide) (m.upC 55 0 [51, 39, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 49, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.sepC 59 (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 57, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 59 0 [57, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [57, 43, 27] (by decide))), (sz.lift (by decide) (m.upC 59 0 [51, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.upC 59 1 [58, 57, 27] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 59 1 [51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 63, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [63, 60, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), (sz.lift (by decide) (m.conC 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 1 (by decide))), (sz.lift (by decide) (m.bitC 0 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 3 (by decide))), (sz.lift (by decide) (m.conC 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 1 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 2 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), (sz.lift (by decide) (m.bitC 3 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 3 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 3 (by decide))), (sz.lift (by decide) (m.bitC 5 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 2 (by decide))), (sz.lift (by decide) (m.bitC 6 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), (sz.lift (by decide) (m.bitC 7 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), (sz.lift (by decide) (m.bitC 7 0 4 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), (sz.lift (by decide) (m.bitC 9 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), (sz.lift (by decide) (m.bitC 11 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), (sz.lift (by decide) (m.bitC 12 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), (sz.lift (by decide) (m.bitC 13 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 2 (by decide))), (sz.lift (by decide) (m.bitC 14 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), (sz.lift (by decide) (m.bitC 18 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), (sz.lift (by decide) (m.bitC 20 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), (sz.lift (by decide) (m.bitC 21 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 2 (by decide))), (sz.lift (by decide) (m.bitC 22 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 2 (by decide))), (sz.lift (by decide) (m.bitC 22 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 1 (by decide))), (sz.lift (by decide) (m.bitC 24 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), (sz.lift (by decide) (m.bitC 25 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), (sz.lift (by decide) (m.bitC 27 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 0 1 (by decide))), (sz.lift (by decide) (m.bitC 30 0 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 4 (by decide))), (sz.lift (by decide) (m.bitC 33 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), (sz.lift (by decide) (m.bitC 34 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), (sz.lift (by decide) (m.bitC 36 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), (sz.lift (by decide) (m.bitC 37 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), (sz.lift (by decide) (m.bitC 38 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 4 (by decide))), (sz.lift (by decide) (m.bitC 40 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 40 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 3 (by decide))), (sz.lift (by decide) (m.bitC 41 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 2 (by decide))), (sz.lift (by decide) (m.bitC 43 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 43 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), (sz.lift (by decide) (m.bitC 46 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 46 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 0 (by decide))), (sz.lift (by decide) (m.bitC 47 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 3 (by decide))), (sz.lift (by decide) (m.bitC 47 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), (sz.lift (by decide) (m.bitC 49 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 0 0 (by decide))), (sz.lift (by decide) (m.bitC 51 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 51 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), (sz.lift (by decide) (m.bitC 54 0 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 54 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 0 (by decide))), (sz.lift (by decide) (m.bitC 55 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 3 (by decide))), (sz.lift (by decide) (m.bitC 55 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), (sz.lift (by decide) (m.bitC 58 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 2 (by decide))), (sz.lift (by decide) (m.bitC 59 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), (sz.lift (by decide) (m.bitC 59 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), (sz.lift (by decide) (m.bitC 61 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 3 (by decide))), (sz.lift (by decide) (m.bitC 0 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 6 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), (sz.lift (by decide) (m.conC 7 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 8 (by decide))), (sz.lift (by decide) (m.bitC 0 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 9 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), (sz.lift (by decide) (m.conC 10 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 2 (by decide))), (sz.lift (by decide) (m.bitC 2 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 3 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), (sz.lift (by decide) (m.bitC 5 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), (sz.lift (by decide) (m.bitC 7 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 3 (by decide))), (sz.lift (by decide) (m.bitC 7 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), (sz.lift (by decide) (m.bitC 10 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), (sz.lift (by decide) (m.bitC 11 1 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), (sz.lift (by decide) (m.bitC 11 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), (sz.lift (by decide) (m.bitC 12 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), (sz.lift (by decide) (m.bitC 13 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 2 (by decide))), (sz.lift (by decide) (m.bitC 14 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), (sz.lift (by decide) (m.bitC 17 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), (sz.lift (by decide) (m.bitC 19 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), (sz.lift (by decide) (m.bitC 19 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), (sz.lift (by decide) (m.bitC 20 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), (sz.lift (by decide) (m.bitC 21 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 4 (by decide))), (sz.lift (by decide) (m.bitC 22 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), (sz.lift (by decide) (m.bitC 24 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), (sz.lift (by decide) (m.bitC 26 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), (sz.lift (by decide) (m.bitC 34 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 34 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), (sz.lift (by decide) (m.bitC 35 1 4 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 1 (by decide))), (sz.lift (by decide) (m.bitC 36 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), (sz.lift (by decide) (m.bitC 38 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 39 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 39 1 2 (by decide))), (sz.lift (by decide) (m.bitC 40 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 40 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), (sz.lift (by decide) (m.bitC 41 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 2 (by decide))), (sz.lift (by decide) (m.bitC 43 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), (sz.lift (by decide) (m.bitC 46 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), (sz.lift (by decide) (m.bitC 49 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 49 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 1 0 (by decide))), (sz.lift (by decide) (m.bitC 50 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 1 (by decide))), (sz.lift (by decide) (m.bitC 51 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 51 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), (sz.lift (by decide) (m.bitC 53 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), (sz.lift (by decide) (m.bitC 58 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), (sz.lift (by decide) (m.bitC 59 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), (sz.lift (by decide) (m.bitC 60 1 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), (sz.lift (by decide) (m.bitC 61 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), (sz.lift (by decide) (m.bitC 63 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 11 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 19 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 38 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 11 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 19 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 38 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 42 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 59 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 38 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 19 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 38 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 42 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 25 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 26 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 42 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 38 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 35 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 38 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 38 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 41 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 42 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 38 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 38 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 38 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 41 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 42 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 52 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 1 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [13, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 0 [10, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [9, 3, 43] (by decide))), (sz.lift (by decide) (m.upC 11 0 [9, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 10] (by decide))), (sz.lift (by decide) (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.sepC 20 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 21 1 [20, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.sepC 44 (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 5 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 3 (by decide))), (sz.lift (by decide) (m.bitC 36 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 40 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 0 0 (by decide))), (sz.lift (by decide) (m.bitC 43 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 15 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), (sz.lift (by decide) (m.bitC 54 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 7 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 7 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 8 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 8 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 16 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 59 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end Packed34Bank.Shared0


namespace Packed34Bank.L0Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed34Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0xf5e075e81af43578157a02bd872f032f4097a18bc08bd005ee1f3c0f3d039e86cf02cf4067b0e9e069e814f43278127a013de1e3c0e3d031e868f028f4047b0e1e061e810f43078107a003dc3fb81fba07dd0dee05ee80f761ddc0ddd02ee867702777c03b83dba0edd036e0d6e82b7602dc1cdd066e81370637411bb803707d741eba075c1b5d05aec06b83aba0d5d02ae0caef04ae00ae879741cb80cba1a5d82970097438ba0c5c045d0c2ee085c005d0fce83e701e74373b05ce01ce876741b380b3bf0cce04ce806743d381d3a069d86a702a74053a1c9c0c9d024ee189c089d004e87c703c740e3b0d8e058e80c743a381a3bc0a38323a091d008e0f0e83876061c1a1d050e808707074183b810706074103a001c1fed07f6c0fd837da0bed01f60ef6f837b017b433da09ec01ed0f76c1dd80dda1aed05760176873b706760276863b411d801da1f6d83db01db436da0b6c036de1d6c0d6d02b6865b025b402db0f360736819b434d814da026dc38d818da046d0c360436801b61fac0fad03d686eb02eb7f01d60ed6836b40b58335a09ad806b07ab41d5a06ac1aad0556e02ac1cad0656812b062b4115b00560f9683cb40e58365a0b2de032c1d2d0696814b064b4125b00960f16838b40c58345a0a2dc0458385a0c2d02160c16820b6002c1fcd07e681f306f37c1798079a1dcd06e602e68673609cc01cd0f6683b301b34359b82b300b34399a0ccc04cd0c66c1198019a1f4d07a603a6f0da605a680d343a981a9a054d865302534029a1e4c0e4d0326e1a4c0a4d0126871303134089b0c260426801343f181f1bf03c60dc682e3407183b1a0d8d816306634131a018c1e8d0746e068c1a8d054680a307234191b02460c468223401183e1bc1e180e1a1b0d05860186874360d0c050d0c868243004343c1b838301834341a0a0c020d0e06c1818081a180d04060006f87fd03fd40fea1bf40bf501fac3be81bea05f50cfa04fa807d70f7a077a81bd435e815ea02f5873d033d409ea18f408f5e00f41f7507ba81dd06dd416eb01ba0eba835d40ae832ea0975c02e83cea0e75033a0d3a829d602741c75063a811d061d7f821d001d43f6a0fb407b50ddac1768076a1db506da02da866d704da00da87ad41d680d6a1ab582ad00ad4396a0cb404b50c5af045a005a87cd41e680e6a1b3582cd00cd43a6a0d3405350c9ae093401350f1a838d018d4346b051a011a870d41868086be18340835001a87f503f540fab0dea05ea80f543ba81baa05d5c33a813aa01d50f6a076a81b561ad40ad5016a87350335781350635411aa00d41f5507aac0ea836aa0b5501aa0eaa8355702aa0caa8255402a83caa0e5581950695414aa02541c55f83150115430aa085400550fcac1f280f2a1b9505ca01ca8765706ca02ca866541328032a1e9583a501a54352a0a940295e1c940c95024a862502254012b0f8a078a81c543628162a0315c3a281a2a05150c8a048a804561e140e15030a868502857c0428382a0c15020a0c0a8205600141fe507f281f906f9417cb80f9077941bca05e419e504f2c03c83dca0ee503720d72f057201728739419c809ca18e58239003943eca0f6407650db2e0b6403650eb283590159432cb04b200b2879941cc80ccbf86990299404ca1c640c650232c30c810ca00650fd207d281e970dd205d280e943b481b4a05a5866902694034a1ea40ea5e06a41aa5055280a907294194b02520c528229401483e4a0f25c0e48364a0b2501920e9283496052419250492804907897c1c480c4a1a2505120112870960c2404250c128209000943f8b83f101f14378a0bc403c50ee2c1b880b8a19c504e200e2f0f62076281b143588158a02c5873103314098a18c408c50062e1f440f4503a286d102d14068b0ea206a2815143288128bf00a20f22839140c88348a0a45809107114188a044418450422e00441f8507c281e106e14170b01c20ec2836140b08330bc1308030a1e850742034286a160a8402850e42832101214310b8221002143e0a0f0407050d82c1608060a1d0506820282f864102414020a1e040e050302c3408140a02050e020602810170c020402800143ff01ff217f981fe06fe417f203f81df9e0df805f90cfc827e007e43df3077c037c86be415f005f21cf9c19f009f218f9047c007c87de60f7807790dbc82de00de7fc3af01af205790cbc04bc805e61e780e79033c869e029e404f3871e031e408f218780879003cc3f701f7207b90ddc05dc80ee7876e036e40b7219b809b900dcc3d701d7206b90d5c055c80ae70e5c065c812e43170117200b987ce03ce40e721b380b39f019c0e9c834e40a7032720939804e078e41c7206381a39051ce02381c39061c810e060e41073001c0fec83f640fb037b3c17b007b21dd906ec02ec8676609d801d90f6c83b601b6435b382b600b6439b20cd804d90c6cc11b001b21f5907ac03acfc36b016b203590eac06ac815661958095900ac8796039640cb386960296404b21c580c59022cc30b010b200590fcc07ccf03cc0dcc82e6407303b320d99816606664133201981e99074ce06981a99054c80a6072641933024c0c4c8226401303e33e0f1807190d8c82c600c643a33068c028c86464123002321e19c1c300c321a19050c010c870660c1804190c0c82060006787fa03fa40fd21be80be901f4c3bd01bd205e90cf404f4807a70f74077481ba435d015d202e9873a033a409d218e808e9fc01d03ed20f6903b40db482da603681d6906b4815a065a412d3805a079a41cd206681a690534c04d038d20c6902340c34f0434003487ea41f500f521ba982ea00ea43b520da805a90cd4e09a801a90f5483aa01aa4355305540154872a419500953e18a808a9005487ca03ca40e530d94059480ca43a501a520529c3250125201290f140714818a61a280a290114870a030a7810a060a4105200281fc907e4c0f9037920bc901e40ee48372702e40ce48272403903d920ec981b206b24159202c81cc9f833201324319208c800c90fa4c1e900e921b4905a401a48752706a402a486524129002921e4983920192434920a480249e1c480c49022486120212400930fc407c481e24371017120389c3b101b1205890cc404c4806261e880e89034486a202a27c051039120c8902440c448222600881f09078481c206c24161380c2074241a12050819090484c02103c120e0903040d04f05040104870241810081218098202000243fe20ff007f10df8e0bf003f10ef8837c017c433e304f800f887bc41de00de3fc35e015e202f10e780678813c618f008f1007887dc03dc40ee386dc02dc406e21d700d7102b8c32e012e201710f380738819c7869c029c404e21c700c710238c30e010e200710fd807d881ec70dd805d880ec43b601b6205b1866c026c403621eb00eb1f03580d5882ac4056039620cb1812c062c4116200b01f310798e07301b31059880cc074c41a6302980c98824c402603c63c1c600c621a3105180118870c60c3004310c18820c000c43fa383f401f4437a20bd003d10ee8c1ba00ba219d104e800e8fc3da01da206d10d68056880b461cd00cd1026886340234401a387d403d440ea21b500b5101a8c3aa01aa205510ca804a8f00a80f28839440ca034a20a5180940714418a2045018510428e00501f9107c881e406e44172301c80ec8836440b203323e099001910f4883a401a4435230548014887244192009221891c112001221f110788038886c460b1003110e8883440144786440244402221e100e110308c3420142202110e080608810470c080408800443fc01fc207e186f802f8407c21de00de1fc0bc033c209e100f00f7083b8606e01ae1057080b80738419c381380638411c200e01f6107b0c0ec036c20b6101b00eb0f06b002b08658412c002c21e6183980198434c20a6002610e30e0c6004610c308218001843f4307d003d086e8417400743e1da00da102d086680268403430f50075081a843540154202a1c3940194204a10c500450802861f200f21039086c802c8780c8074841a42052019210490c02403c420e2103100d108288701100e1083084084030420821800807f041f8207c01bc1f82f000f043b820dc005c10ce0c138003821ec10760036086b0705600160873041980098218c18230003043e820f400741e1b400b4101a08750035040a830ca004a0805043c801c820641c3480148202410e2006208110618400841002087e003e07c0f0037020b8101c00ec0836060580198104c0806007a041d0381a006a04150202801c810640c09003102088100400f80f0780038086c04160006021d018340014043202090001010f00e0e0006010d008280008043803060002008600410000003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x20a98a5982acc3d16178b1394c29e43af13b298eae8300c7a1133298559854aa46530c2105404f4a6179208d105404d4a66ae2156a9294c31ac4ae21e6a9494c7acc163531298ad4879b2425336d1047c4f8a63fd62e298ad9879aa6c531eb30b35498a6397216210f5c4a8a62c8a1e45052c488a63e2a1df89e14c791428f12c298a598212c160924298a868e0a63d361efa9414cf1246462099304b185eba5f930c010a6482d743b2617230f918528c3ffe08ef050f8c7242e9234890fa44c726180215db0eed87f6c3d36159b062d85a6c3af61dc70f2082a4c2fe21fd50be24e326586232209464c22cc3b6614b305d9877ac3ed63ee093a4c3004710214c895a4cc6c4644133498ba4876842bb61e9b0f2d4d52618020b5d1610826c43d3608db0ec382e6c127a0bdb0afd876f42e9209a105064f1263b26323104c987a4c18c628498af18554a609308010eae823643eb21edd05408ee263ed62b8985d9876ca67130b9b0fe38c8c27b130b5d042d8a22418b60847049e4a62610021d5d0540822cc3b6614b305d9821cc29161f6b04b087b743a321eb89a44c722449131df10bf88c20251131d930b4d8766c47621e9b05cd8578c2d8e1fc70aa98318c13253d098b0187b725a1314c90ba487d24391215f105944c4262bb617489084cdb4439153e098ab587b725c1314b30ef54d8263e9608cb0a5982acc3bd61d6b1f704f02616da24309604c22b4681315510ad8490263e5a38098f18826c2501308010a74873543d9615cb0a5987acc11660a8b0b5c88fc610c2166105404b7c65de21cb90a4582a2c29661eb30ab585fac7dc12ef184008d3c47dc2156b0fb5852cc1766148b0ed98bdc269e308010ef585fac29661eb3045982a2c5ee30a8105a085ae24ee3159b052d4edc616ba09c3049e8720c3b0e1e9b04a34d5c629660c6a92b8c52cc2b66156b0ff58fb8242e3159904cc8b9c6127a08390f20499c63b961e230ad987faa64e31d5d0a7487db439aa1ecb0ae58772c29661eb30ad9855ac16361feb0f6e82c4c57631d7d0b114cec63c8223b18b4d8766c3d360b9b0b6387f1c536332310f494c6c63b0e22110ba44fac618020b5d159885bb428f23b91049e8766428fa1e410b4d8766c3d360b9b0b6387f1c7e63323104c94bcc63c820c51059449cc63c820a510f7c4acc62dda27909998c75743d9609cb0a5982acc2ad609730bc587b74172217830fbc4b8c63fd636318e6a898c62b661dca9d18c2ca414623e109918c764c2e660b330aa94b0c65e0217869a18c9b443f5524318ad185b1470a217129818c2d74127a3e511be84bf463d36175a9be8c532416ba093d1ea882e1c2f0e08310acd82e6c3962167b051d8794429f226109f68c738c2e492ed18ef58788a6da30ab30bc549b4615661d6a9d68c26642b3239509968cbc443c8122d185cd85e1a79a3147b05cd8596a69a314c90bad87d6c3d36159b041d821ec16521f150f7c49d463aba1f4b0ab585c9446a314e30f6e4f54618020b5d0b4c87a6472a31e4114a8c24f462a3085b062d8211a7ca3175b1728c7a6c3b0d36518f8a85fe24ca314c90e5885a143ca21f9505944f14614020b909628c236c2b6134518f6e891462966156a9c28c746c1566174a9828c22cc296608729fc8c75e416f20c4305c849e4660223e909dc8c300429921d870bc38211c3d360b9b062d85d6c2bb60a3b042d8e2427d230c010a6482aec3d7609bb0f4d82e6c3f36169b041d8236c2fb638918f2085d243e9209c110884fc46157608789788c5a6c6e231e9b055d49c4616f21e231588c5e2c66230ab305f548c463c461f3d0b894b4463e9614b305a54944616521e790b1d87e6c2f7521118af88e1827c2314c9041d829ec4c230b290fca8521254231f490ec3888463d3615da9e08c5d0c2c4609050ef5852cc109528118f4d829ea60230abb1c608ff863d36083a97f0c53243bb20831043c872c446c21e511ef0c761c2f0e1e9b05cd8576c147631e18ba48878629120b289f70ce5843ab92ee185a187b726dc30c010bad8236c6e021e9b05cd85a6c3b0e0bdb0f5d88d842e921f49043c877043d421e409bb0cd5843c812761855d82ee276c31e9b0ec388d8266c30839049e48d8616ba08830581824f26ac31dd905dc495862e5a32809cb0c588c3c460b4305c187b727cc31dd9043c4b9862eb636618f4d85a6a4cc31d5d04018280c3db932618a64829443f821cb10af8828c4165138618594825a43961306184648564c13da15ed0f2e4de863aba1edd05be82ae42d7208650e4c4f6861192159304298314c179139a18464828fc3a3e0bc890d0c300469421f4905ed85f6c17361f9b046d877ec2b6215c10a864d286180209c105e08a2862b623a210a8648286299215b104d8825443fa20b289d90c30044242174905ed85f6c17361f9b046d877ec136216a104864848618021ca104d08d8861362090d1d10c236c54430b9b0afd4c88616ba17030a81824f258430c010bad8576c13621ca10ba44c0862d361d9b0f4d82e6c2eb615db051d8af062e921f4911e0c53242b6209b104d4825a4165139c18a968310c3c4531c18456821d42a193ec1860082d746a821e9b0b4d820ec3b0e1e411c60851e469831f030e81824f271830c010a6487aec13760b9b0fcd8236c2fb617490fa48728429121cb104d482ca26a830c010aed82aec2e92147905dc8740c3d422c410f2049906151217d90ba482ee4448317db1e20c7e6c13752c4185ae85a6c10b61e9b062d82aec108e14790f81824f26f030c010b4d876ec14f61e410b3c830e4106214849ac0c59442fe239818fa48a60616ba15db0eed87a6c2b361d87052d824f43aea1fc09940c3004299209b10ad8830c42c6238818b288254461031e4105948766c5e030b9b051d4dc0616ba175b046d87a6c17361d870f5d851e417720afd0441824f252030b5d0ec982a0c130609f906174d806180214c90a8887444396132018f598582a440308c90e6787f3c1791340184008232411660c0b05408537c1791) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc0105ae827743d322c410a3c879043d7609bb198a8294417361f9b0bde8236c2b8e1cb1049a8264a732b0c0105ae8a254792a1479043c85a6417fa1e410b168266c2b3615069e4ac270c2d7633150acd87d1c1285289585ae8f544127a14791b888761a6e2b0c6b0ef587974119a0a22998ac3004157616bb0f5d87a6c2b360b9b0b4d821ec11b61e41052885a646b4926158eae8288c16861e1d0f6e8f056167a0ad2960ac300416ba3ee50f2085a6c3d360abb0a3c821e47aa21dfd0f4f88ec257cb170d0a59828aa47cb1d5d0635829ac29660ab30ab5854ac3dba0b830ec64fb9629921d93052885a6428f216bb10728566c17ca0815043d87be249cb14f90a424e39628f2087905ec8f54241cb0c01055d87aec3d360b9b0b4d820ec11b6226491b2c99841406156b0a5985f2c12560c6b0f468557416da17b49732c5f842cbd3665933087db474cb156b1ab88557264cb1f9b0ae3489963c8222190528872c268cb0c0105ae8764c2e461f230b1785a4c2d8e15c70f4d87e6c2d3609bb11d2c99a43c813da58f2087664127935a58bfc85f54396139a58bf0830fa534b17e10eab4c6963b0e093c90d2c7a6c2d8d3ea5841782b3c166e162f16524ea9644321cb09552c2114148a1f4e9152c5f843bc21eb69652c57a47d6134a58f35856cc3fd625849452c5ed43d5a0ad29052c566c10f53f258efc82b541509372584008757411860b430fa18570c7c8a09af0f6e82cf43c3a0ad30f1f875542caa1d150a8a878542fc21d9104a28cb141402081f0f6c8fb42484b1e5d0e4e823343b1a092b0a9582cac29660ab30ad98302c15d60a9b13424f7163cba08cd0f464d71611920c0b0f0e87974393a08cd05e487a3439520b2b0569856cc153532c58aec82e5410f23bf90e424d316100208c90eae8302c3f060a2305f582acc2a161fcb0a95878743cba155d05c6872742e7a0bc90e8a87aa4135a2145856085ed27c8b1d5d05a18570c3dba173d1522c78741719324585e488916393a3c458f0e87972588b08c90eae87274119a0bc90b0587acc16d61edd0b9e89e163c3a1e8c9dc2c2324730a1c9d05e48f61618162d858a598d6163bd625858fc18288a730b1e5d0b4682a34144615cd1c7c877aa6d0b151505bc49a1611920bc91d7c87454780a155c9e42cafe43ab92c858400823243aba08b30605828ac2e5628b9054082c3473f21e210f6682fac2fd609cd0e4e82acc3d660b431d7c82f2429360bab0f6e855743a2a1d8305698768c154608ec9e02c75742b860ad3050982cf41205280584008232429a20ad11c6c4bfe6159a37f98a8e879724ff3097d0fba4efe66e220a7a95fcc27341446097d0e9e87b725bf31cf305d98206c73f31d5d0b118788c16863eb89f7cc23242aba36f98a54859224df30a8504d74ebe611920c0b197cc5474179122f99254877aa79f309c30f7d8251c7c7124f996bc822c271f314b30b954a3e6128a08a4987cc300429921efb0efd87a6c3f36169b041d85f6c63c21e409ebccd1a411652d79861085cc26af30801045982a0470d20c211b5c485e618020c7504e08d9e62a1a1f490efd8a9e63f3617da993cc5db44e7122798b328f1e668d22398963cc7bec68f336610f20491e611a6155c9c3cc5db47e7128798635879ac296615b30ab587fac5c7127b9860087bec2bf61e9b05cd85a6c107608db105087902737323f104004a6e6179231b9990082daa437317431f5cc760c3db92eb98512855126d731731135cc206c17661cf2955cc20043f420a6105404f2e62c0e2cb98acd827ea697321e10f20492e6140e38b99ff08886251730801063085e8415013f3984598bce629660c6b139cc28742ab93b398a4189b62567314c90e76828344a722d39857487ba416512539860085d243e9209a1109cc7fc43c813e398e41854325c7326611c344d8e62dca2dd8931cc2f2416e21648951cc566c3bb532398ac982db44cc22c398f118d0e616a61712921cc20042eda1649052487dc43a120a8097ecc21ec2b3616ba93ecc31ac2966156b1d948bd6247b31eb30bf94f7663d76087896ecc5bb42bd225d99d908fda273b31e6b14ecc56cc3fd6386890ecc77c43e913ed984b485d225db30a490434825724db31fb50a768543255b30c010a3c821e4133217d90f204d36639aa16250aa24e3661792089105404c366180209e10a70879025eb31d5d0b35879ac3d6615b3054587fac42b13d598eae823cc39e61eb305d982a2c103621598b5c87ae43c46162305be8e966297a1edc952cc5db42c3a155c912cc73cc4f313c598400823242ad60b6b0fb5852cc3d660bb30bb98582c3b6627998f98822c429220a911e9448e6610021d5d0459855ac70d217eb0f5982a2c3d7216b90a8c8746415023a998a6c87b725533094d0aa687ed441313c998635879ac296615b30ab587fac61333b291c3448266103a167f178cc5db42ab9371985e4855c42c913b19846487c444e9208f905d482454179135198b4d8946644221f489c8cc7904186231198a7a830b2423308c90a6487d442c620b050594826542e520bc8910ccefa429913c198a648cfa4186214f506168241c2a0e1e9b0acd85d6c187632811df4c5ba413d20b2899f4c3004299232e9194085ba413d227490594820ec14761e9b05cd8281c3b36094d1574c31d43c8132e9860085d6c3eb61e9b0acd85a6c2c0e1e411874c31d42ca2094c9fb4c3004604221a10f2049da618ea150c9db4c23243bd60beb0a5982acc1816150b193482f242b221ea898b4c300413821dc11734c2fe417aa15f89334c5a6428f13a698f1882a1254d31e1d0aae4c9a611921f69047482f2258d30c0b1a34c52cc3bd6386984218788a50d317eb0f5982a2a40d30a15048c89ea439a937a98ed482ca24f531ecb0ae5852cc3d66156b05458eca4397135a98b89896a6525217ea9cd4c232417161ecb05bc8735414f216950ec582f242b661e0a9954c52cc3d9522a9922887b2a79531e5d0e4e82f22695308ed0aae492a629660a2b0b9582c341399) (ReplayFast.packedGroup 6 0x14b30be5824ac18d6089b0f0e879747b8a155d1b8a8b1142e7a1d8d0e8a82644514938839ae2878744849308396c2855aa41073a030ab5852cc3bd60a230fc187cfa560715d10fba827324607175519348302c2c1614b30f59877ac11360b6b1d948e0f4109d360384568b7624c0734bd16044e80e7652164e9501c727465f1320393308eca42e9d3c039c3c8e6e44fb13403860082d746382150d0486824f418ea1cf50f204dff63aba1d3d059e8288c67fb0ad313ee82faa7bfb15930ef589af26bfb080104648564c5ff20acd05e487e443cba0c690f688287439a61cd50540876d410ca17390b32822e43de216c0987ecc9943bf520fd9d948eaf42ad60b6b0fb5852cc3d660bb30bb98582c3b6632bc9abec7ca43f59257d8fda8783272fb0b5d0ec987bec3bf61e9b0fcd8761c178e15c7113e824f264fb307d0464489f62aa6323104f187a4a68fb0c0105ae873d42bfa33b0983ec2b445ff20bc89fdec2d74127a2895189e8761a777b15cd0b66874843ee923bd8a648764c2fca08150ec78317c697a3fcd0eec821e477f214849b5ec566c2c0d26bd84698288a757b3b291dc48aae2657b353d0f9848af612ba155d0e4e8ebe2697b08db131e88554173608391eec482f616ba083b051d8ec743d360b9b055d85e1c28f208790f4c8cd826a7b28050458494f62aa23aa49c9ec20ec763a313d8f4d877647e213e3d84c98b8f63cc6093c9b1ec7c543e39263d85ae85d6c11b61e9b05cd8761c3d76225d049e490f610aa15529c1ec7e0c4c29283d8eae8dc5414461e8d05a185cf43db927dd85598526a77bb17730495831ac2e6216911dc282d0c2b862c449ceec7a6c3f360bc70ae38a6c27dbb1deb0ff5852cc2b661e6b16424ab763a2a0ad2996ec74743ba522dd840e8f376113a1e5c966ec20043aba1ea905c6856b4397a2144906ec20046cba1d5c97aec2574393a345c93aec75742b4a16e5057285d9429ca1eb70fc7827bc2cde39b90b5c87ae411b217190f6e4d9761186150504e687df43e421f74912ec7a6428f13c5d8f718544a58bb3c850b114d1763bd634ed1c2ec52cc75f1285d8604876a260bb16e505f887d245f3b1da90eed89e762b36153a9dcec99842e261f551cfc48e7618021efb04fd87a6c2b36169b0edd821ec3c8216991b164ba763f2e09d7110c49a76453a14c89d4ec53242aa21e51114ec52fc3e3e0b28964ec2efc293e0b3f0fef8a27644322c08984ec22b42b61209d8adf82dfc3d3e1f3f138ec88644ac13b1d8600820ec14761e9b05cd82aec3b3623a4928ec90b42dda17370f18856da423b1d5d0ec18f0543c45361d8f0e8d3b24c3b221d15d64e87664d2095c950ec7e0c3c45321d8aa287312443b0c010a648787469da2f6d0b3e85d0c7aa2242d0a3c8b104157616bb0f5d879043d36159b05cd8294410761dbb05e3821ec29f6362d05df8527c395e3231110c828c416521f150a9a87c143df134ed8ef587fac296615b30605879ac64d2155c97b6c757474da14b30605828ac2ad632690b8687b742aba0b83053582acc2a561e8d0b9e826d43c46158511564e9b63aba092b06358557429aa32690b058782c3d6615b305b5878ac3dba170d05c187a342e7a1e2295d6ca0b4495a2a690eae831ac14d63e2d0a5982acc455a0a2b0ab5854ac183a170d0f6e82e0c136a1e8c9156c90b429da09bf0f1882aba495b0c010b3e8f54428f22c41055d85aec3c821e9b0acd829443b76087b1c964f4b63c3a1f830aae8f8a41045392d8f0e855747c5a2e2d12164f8b62b0a34a49716c56fc6c5b14c90ec9878c43e5a15b10bea87be4102a1e789a16c53b438fd242d8fef878c4115d282d8a6a8f61464d1202d90d2820ea7f9b08ff1de64bf3629aa326915fa8588a779b0c0105ae82dfc7dca2c150f20875b42d36099b0ecd87a6c2b360b9b055d87eec11f61d07046385b1c2a0e0a3b040387f1c28f208791c728f54415321e990aac827f43fb2167d0efe82ff42c1e214d16a6c78b42a5a16b104d8855443e3e221890a6c53246f1a2a4d1e868247c789a155e9526c53242f3e1fbf1e26cc8c444321cb10aa8879442df21f0d0594854d43ad2162c9bc6c75742b2609c30ace85d346e1a09230a918748c1646179f0ad78307c3ede2219054a87694396209b10b9285544295a1f4b055f853b42dda14b30f3f851dc3d560c1d047885eb26e1b3d0d048f88864396215510ea98cbd27a1b14c90ec98ffd42aa216b10e5885cb42ed217d5110c82054165e086f05778527c3bf215850ed282a5411861583051187fac3c2a36309ffac7c34556a1d5319fa49fd629661df29dfac77cc18912bf597048302a67eb30f50ba68cbd4165e1f1f0ac28230c43ea31f59a528a9a243eb09c30ace85da429d209b10e5b85bb4295932f584e185674646222190e49826c43ec614ed0a564c3d629921d931bda8edd418ce33b50a734edd62d3e2fb50eae8c6d478ea2a750f6e8b9d4185a1f2d0ec18288c2b0a08ae973ac72bc167e158505c18288a54eb156b0a59831ac66a93c758eae8535464d20a230b118582c3a7a1eb305b587b725f6b39b51eea4ded629921d930fcb87d5c676b1553110c8c95439621e9d12dac7944165139b598da8760c7e6931b58ef587fac296615b30605879ac64d23354955ac23242b2609ed0af6877b4133e08bf052e8886447ca1f110e584fcd67baa169f199a87d5c185a1f2d0aab4ccd63aba26350bb48535464d21cb10f118302c3e22173d0a598df5412562a44931ac757466aa0c6b0535852cc15660a2b0f75854ac2e1a25550ac28788c2e7a27851beac2cfc2fbe1f2d06164af5629660c6b153448f5614d21e049eeac75743dba156b0eb582dac29660ab30f59831ac16e60c4b04f58582c2b16169f0e3c8a35411861e970a578c9a454d128d58400895542b0a33550fb48555464d21e050a808774266ab095d0aae822743c3a3995059f495563b260b2f0a6182f4c2aa52155860085d6c11b61e9b05cd85a6c3d7623a4992ac2d74792a399504fe821e268ab))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3d5b8e868834c14d60ab30a4d82b4a52b714b31b8a4c56e18d6215b9228899827cb71d5d0495854ac29660ab30ab582fac44b71edd05a18288a58b71e230ef582fac2fd61feb0a5982acc3d6615b30605855ac2a16152b04d58526c17560b1b0ee5879ac60c21e5d0aae8727471d63eeb1ef58c86c3aaa169f114d4ca6e394a1564914dcd26c11da161305694d26e3aba371b05c6826d4135a1edd0f5487f5c7b41371b8400823243aba261b1c8d82ec410e21fd70fd68946e3b461edc9c8dc23243aba159315d582f2412461d231abe4986e3aba09b50fbf87b72643739eb0400823243aba37eb0fbf8b9ac3dba0bb10438826d43b461fac9bf5c75742b2608ed1e758248c2a4615129ef5c20043aba0b350f9a87a3273d708c90ac987b9413ca1cd49f75c757429ba1cdd197549bae10021e8d0a608763265d715930fc98f3ae15ae2baa9675c2f1c2aa534eb8bd1878542d8938eb840082324142209110ec64fdae168608030511823b42fd61eb305d54cdae11b217590eca4f5ae2c060ab305f58788a4ad71d5d1a2885f2c12561deb0bda881aa5cd72a6915d58583c41a53a6b8ec985a6c3b361e9b05cd85b1c3f8e155319188d98a50d71de31ec44c1ae3f06206b9ee28288a7f570ad30f5687a326f573bab0b5d49eae108a36929dd5c566c3af52bab9f258d0ac5b56160f18154b6ae100208c90eae875542c1e360914648b42c7dc21e6505d2859943bd60beb0bf5852cc15661eb30a758586c2a161fcb0a958526c1756222b0fc1878743cba0ad30e4e85b8c17923fd305408f8ac29b21edd0ed1823b27c571d5d04768768c3d5a1edd1ee285dd411f9222b8a4e87974183a08ec9a15cb92c1815242b9dc888d8270571eb30bf58a872605708010464875746c1228c916858fb843bd60beb0bf5852cc15661eb306058542c3e161fcb0a958526c15160bab11a58cd2c3dba224505e4824743f061d1505698ff4c150214d90b5c872e4737208ed166e85e8c2b221c9899a5c2e0c4da5234b85b68c52c1706294b048e82a8c55b9294b99228232262971d5d132587b727c97156b1725c52cc3f062ed09325c23243aba0b430b11877ac17d617eb0ff5852cc15661eb30ad98302c3996172b0a7587f2c2a56149b054582c6c3b963c8b16f8823642efa17590a898c914119215930e64824743cba149d0eca87d4c39a93c8b840082324140214d90bba85ed411fa16b90609830843b9a1f830f0e87274171a0ad30e5482f225a1708010464875745fa61f830f0e8788c3cba1deb05f585fac3fd61c9d0a5982acc3d6615b30fd98302c11161e8b04258792c3996172b0ab5853ac2c36150b0f8585d2c3f96152b050d8526c14e617f30a6582eac3b960bc90e8a82b4c7fa60a8114d9879545ce6175d05a185dd45ee60c13047e8736415b21d9497b9cc5cc15b208fd0e928e5cc11da1ead166e87a342d2214cd10994e5ce64f237d304314c5ce2dc61d950e6c823f25ce708010464875743dba0ba305518768c397a09450e7182e347b8a1e8d0ac887ca4299a1c791ed9823b43f1217090590854143b293db38400828842c42150504528765253671d5d0e6a8584c5e661edd0ed1872f4171a3dc50f46856443e9a14cd0e3c8741411da17890bd282e242db208a09799c75742eba0b430bba8c8cc171a1e8d0b48853347c6608fd0b7185e94184a213385b0822827c670ad91d198c9e42f4615649d19c218c18ca08ec9919c20043d5a08630ed2853142dc61ea9047e872342a4209cc9fe9c264459b92fd385c98564a6fa708010464872743b3a0bc90f0a875c439aa3b690f5482644150208990bba82b64398a1e25047e49b4e11921d5d0f0e87974393a0bc90e8a82b4c3b460abd04768c34e73721eb89069c200411921ffd19298eca4180616030ab5852cc2f96092b044d8c20c2b862a690f0e879746e2a3dc516228763429821ca914524c94e3aba291305a18570c4b2608011330855ac2966092b0f0e890946e2a3dc50a6088d9257270c010a64831c414e20b490e8b4d64e4cc208ec92c9c8c4c2e7a0b3d1c41852cc12561e1d1ee24da4e2bb208789349c285416f13a9385ae85a6c10b623b10f4d8316c15760847043c8a24e3bfa093c9849c20042b4a176504c785a54161214a50f34854843db123139689875727a2739a50b274b44e3dba09030ab5852cc39d529138f0e87974393a31a318418998467061e4513b1853fa64271d330aa94884e18020b5d0418828c47aa236e30bdc85c146fc61675053a8e5426fc73de30f4d87eec3df61ef90a58854327bc70c010a6485a6c10761e4105948294418121ef91e6887f026dc70c010a6482d74157616bb0f4d8566c2d36083b0ec38296c3c820b29049e829443cea0c090fe049d8e15ca39a519b14ad8e2fc20bf699b1c5dfc11fe0b7f1ab14b58e3cc6166c9ab1c783c3d3e17cf046f8279c5cc521638a3c8bf643df12e638b6b8998a6cc70a6304c94998e417a34bd1e318f08a64c70b0705cd87aea78c71f510464853243aba1f830511877ac29660c0b0f458212c698a0bc90e3c872a42e5237fd059487b742afa1505051885aba634708c906218288c3bd614b3060582f242b2234c49951c2aec73ba09ba9e51c236c4c7a0b9b05ec8f76271470b5d0ec985c8c68ca1daf0b49877642b8e3c41043c4ac8e44321e510e5848c8e180214c90f2882ca410760c3b051d87a6c2b360b9b055d859ec3b361e410eec893942f71222385d482ca27847080104648757463ea1d6d1ac2852cc11660c0b0f0e87974393a34c505e487c44395209911bfe82a043dba08210b3e8a25468aa1cb10eff8317c443126c38400823243aba0b430ae18e90c18d60a6b0f35852cc156615b304598302c1616156b0a958526c29e61feb0f6e8f9143c3a1c91140285a44423a0a810f9882f24588a16550510879a274871d5d182187b742e7a0b3d1c41852cc12561deb0f0e8a0f26087156b05b5852cc3d66160b193e8ef7478892b838f5685ed26707208305a18570c3e7e35838eae8e80c2ad6) (ReplayFast.packedGroup 6 0x1e01046e8c9a4181614b30f3982e2c2f96092b0635877ac11360b790511876443c3a0ad30ec682e34119a2b83052e4ee3e1002318f0f338295c12020b011a00852cc12561e1d1ef54c63e3efe3e8e90c7c52cc18153e8f8b4f8a23c3f3a1d7f1a478788c17d60ab30a958e3ac621d348f96878c43a491f156b0a598226a511f2b0f0464875742b2609ed0af6877b446ee0a5c9587cc43c6a1e1e230f0e8b43e40761d5c9a87c2fac1566152b0f0e8e3aa621f0ad71087c232417920c0b0b058d0ac29661eb30ef58226c16d626149607c2b84681f17610f204903e664e1f7f056b8bfda601f0c491007c55747fef36290bf94bfde119228f70b6487b241392091d0b078a7da7bef15610b244b7de2dc21f610f20497de16e21d7104314a7de3ebe21f698fbc5ed43d1921f797358dbdc3ffa25289b7bc75745cd635db129485cf4167a16030e8a8dd6a69ef0c010f70823843c8128f790eb87d7c11921d5d0ac98a5dc13da1ded04878c18446ef252905358d76c1566173d0a9587a3252ef160f10bb4c5de2f4a27e690bbc5a7c7cef080104648757467ae2e6b0635829ac2cd635db1294852cc15661eb30bae854f42e7a0b3d0ffe8280c2c061e1d060582c2c11161e4b0fa5855ac2c3609730a958526c2fe6375b1a5282f243d1a0b8d060a875542caa1e150a8a8750c118626c31622873343e221d910f34855043e820b090b24875b429fe35830f2285fbc686e3e37109b85b5c4c6d213795b18e2ea7c6f0b5d0ec98260c6e49263785ae8764c734a2c370f918585c71452c3785bf8e0da686f165f17328baea706f39a50f4f8279c2d5e17cf0eb78ea4c55b23fbd0ef18ca8a67af080104648284412223afb0eae8d76c2eba1e1d11f24875e100215a5146b85c043e022cd7055382b943c2e3927114b4b35e3c3a38eb0a958f5ac7cb528d7934b8c65c534e14b3060582c2c11161f4b0ab58586c52ae3e570e7b873bc6b4e1d650ac74a55e121e1fef0bb28f45a7caf08c905e4872745cd60a6b0f3582acc2b66149b0ff58788c144608c30fa182d0c3c3a3b97047b85d943aca24469dcbcd76c4cc23b29108e82b8c3c2a399705728c24a732f32030fb2853ba632f16ef1d338a9a42eca1f6d0eef49a5e53ce3c970eef8e99c452f1f6d15344f25e534e14b304598302c1616088b0f2587d2c2ad627e71ed38f45c622e085f1cf5899844ce13d1784648564c13da15ff18308d9944a513117846482f24393a16950584879a413a21ed1160b825743eda3f86960bc757412d635db05d985d7417961ed90e6a82c943c2a094493f3c200411921d5d0bf48206439ee090f05e485a5416120b2494f3c200411920ae50a728839c39021cf7048785ddc534e2e6b0a59825ac18160bb30f0a82f2417962b869073cb59c534e3c670a5987ff41166156b1ed38793c2b1e3c4696b3c20043c3e090105808e99c3c3a3deb0f2e824ac393a14b31a004e99e14d60ab30f0e854ac7bd53c678eae8a69c296608b30ab58f69c3c9e158f0f478b9ac6bb625290f0e878541746173d1bad4f69e737239a71ad3ce7ac765226709cd3c9f647d4d29a78f65831ac73d63ea798308b9aa5d4f0c0105ae8211428f2087905ec877647b493ca78bb682dc454b217ad053582acc135530a7841d82ca2414f0c1d178c4fc9e3cf60b7b0ea285a924e4f0c010af0873843c8133278f0e8d11a464f1e030f328788c4b5215129293cb4e4299139279aed8280c4a513127931887faa424f30d9042d8af1c584d36278b7682bb4107d3a278ed88795c5cd532278ec98771c104e227c9613c909c16b934278e48822c2484f169b042d8e9ac47621e9b062d82ccc13c616c704238f8f2578f0c5b04238c882478f1da5050a873525b8f0b5d0b4d8766c10b61e9b05cd8316c2d8e1fc704238c8c4518e1e931d358264c13c62e3c9663c566c187534c785cd8931e14760b289c63c7a64127928c79a6082d72618f0b5d0aed8ce1c3d361f030e818c692768f169b0f204ad1e11921deb0ff5852cc2b660c0b0f358f2a2728f1f5905ac87652628f0c0105ae8fb0428f216810f818ee4412792a478f2087fc43e912247919d87632788f252917354b11e7cc238e49a23c583c508d24478a478780c2ced2847962d87ff4667627869fc3c217c3c2e1637173549e1e3efe3e869dc3cce1c3e912b878b4a87352670f15db0fed87a6c18b60bc70ee38fcc2730f1dab05358d2a2630f091913494861e55721f309f43c841c10061e0305018c21c6bb6155d05b68f21e3aba3e5b0f6e895ac2ad6295b13754c21e10021d5d059a8799c14ae1e1f0a6f8f7ac1256152b0a5982acc14d60beb0aae8288c142638829083ccbec60c220070b0187d7c440d3a078fa48a8e43af5320785cd8236a440f3b291f2d855ac71d614b30f658e7ac15ae20d29003c757453f63afb1cf58272c3b960ab30ad9854ac3fd60a23103582d0c2e7a231294fdc75743eba1cdd1ef58240c2a560ab305754ebee15ae1ee717354cbee3aba0c6b0535859ac3cd6096b0a5982acc3d6615b305d9827cc18160b0b04458792c3e96161b04b9854ac29360a730a7987fac179638eb1ef58288c73d635db046187d0c168616030b9e87a34171a1d0d0e6682334423a16550e8a878542a2a2dbb0400876444d861f310a80875825b7708010464828042c021ed905e4825144e761e68975dc300416ba14b50e5a85e3c3e5e1eef0f0689eac69770bfb062d856ea71770c0105ae830642c321e770abb8aa9442c5273b8e7185c943e112b3b8e5687eb266771d551e9d48cee66520bea9e9dcd0ec64760ab30a95875ac29363deb0fbf87574782a1d5d0f6e8d76c7ed6155c991dc76ac14d6155d0f09823b26877169f0faf8757457b60c17101dce3ac16563e5b0ad982cf415360ad295edc7dfc5db635db183082b5c5cd535db8eae831ac3cd614b30ad9855ac3fd6225a976dc200411921d5d0b0185cf4167a375b05d8821c43f5a09ab0ad582acc3d660a6b05f5874ac60d5375b9ead87a342a560ab305358c18464a5)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x15db0f2087fc4a1416ea186009ea843c82099b0acd92a042d5d7aa185ae9e284155e167f04bf92a042b36087b0ffd8581c130e0b87049e9fc84111a174d21905e2863fe216af258087a6c2bb650a1857087d22c1430b5d3fe08764afe431f990ace875442c861d750bfc87534112a363cbd90c302c2c1614b30f59877ac2a360b6b191c50c862d5e6fc1209082f3c188a0c01254092c042b361e9b04cd8576c3c821ff10fa48c364139d4121860087e1495024b010acd87a6c1336087b04c382e1c2bb61e413720830fc18020b5d0ec98567461b277810fa4824f413821ff10af8877042e7e09bf0b2182cb4c60217f90ae987c72ff8317230451855b2df83163512938b31c950157c1a7c0820eacf831ff10fe051f061802155105f08d57c60422138b9e0da7043d3614bb0edd829ec3c7275c10b5753706155a156cbae0c2d743b264b010f4287e1413061678b4e0c576c3f7608fb0f7d8281c3d0e76c1216057b0618d6414113ec53b066442090cbb60c5abc3f0a17ceb360c22bc3f0a09cebd60c2f3c185e4100b560c564c7bfa0b930a6154b062ee624511eac50b06998216aebe60c234c3c455cc18b96855443d614cc1860092a042b36099b061d87fec170e17c70f208949cdc824f40b060c7e4c2b2540c1843282e942f5d5f418a598522c2d714f41a3a099d04ef025e40b3a0c5ab4c68147418ae7858bc3b9e09cf191082cb461b22768b1a0c23fc16ba159d049e8c8c42a6a08950f8a87c743e7e1d750ea88590c3a9a0b4d044682cb4187d41418a59822cc55715e41ac2094902dc830c0105ae8764c150609830e5f830bc62d21d510fa487b042bf1524185ae824f46462153504e785f7c3f320895058a87c543aa2164332c056106180230d90fa487fc41782167f0b9f826fc64426f818596854329f031e9b0fdd5de0610fe16bf0ed7854fc2c5e097f0fc282cb43f6a4b01254087a6c2b3615db0f7d8266c187630d9159c5960618020b5d26408273c2fbe08af041f87e1496021e9b0a4392a042b36099b0f8382e1c3c820aad049e87fc42aea6c80a540c72ec2cf65300a940c2d743e0e0b870556824f4d9031e630ab6532062b3a5a01208082abc2e7e09bf05e787e14165a4b010f4d87eec140e1e87046385b1c2ff21f1d0fea98c04169a08750ffa87d8c13254b018a5d829eca6031e390b4258c06180275010b42878e4297645010e5d5d40618020a7b0b3d914063d36159b0aed8281c13361f4905a682f043c81410186008849c65de32210ec38211c3d360c5b0aed8216c548d5a018bea858d44a4e083b061d858ec3d36159b0fcd87eec3976167b0bdd85fe43c7216790a4287d3ad00315e91e17520063d660b6ab800c29247fee095cb000c20043aba1deb05f585fac3fd614b3055987acc2b6608b306058222c39960a2b0b95855ac2c3616f30a8585fcc15160bab058d879ac3d7216b9183082fa43c322fd30f738b9fc74be233f0fbf8200411921d5d1d7c85474143a16690fd4825746d7e1f890e608c5fe13e20a810b8c8ea625cff08c90eae85624747e1f7f1f5f876c43a4e17170fcb8595c13ae0bd7041b8572466d6359f0e8c852f4157a0a9719fe820743c3a0a1d05ab8535c2bd215510b228877c2aad3ebf919f876746d7f08010464875742b263af90ba987874143a08d304ca85a5418d20b0d1d9f85d7413b21f210f668ae7a767f1d5d0f6e85df4753d233f8400823243cba166905e48e51c15021cc1046087aa27c7f0801045887cc4118224ae9d1fc232412ba155d0b348cdac3efe1d5d1d7c876c43a4e17170b2b8d67c3a321719055e82874152e15970b898535c2aae0b150472858dc39da15e914e74877e16ba09c3045687ed417c21ced0ad885d6c3eb608db0f4d8566c1736169b041d8761c2c0e0bdb0afd8751c169a2b391a01828342c8616e50e7e8720a6abf08ad05f087d242b62315f990382f6a42bf1f890a92822225cbf09b104868e32444313a5f840082324176217b10fc48545a58bf0c011810826c42eb608db0f4d82e6c10760bdb1bcfc5d245a120a890f204ae7e67fa1d95050e8c47c43dd2d9f8b3485a726b3f08010eae877ac2fd614b30f59855ac15161edd05f487ae2753f151304764aa7e3d36159b041d854ec6f512c9f8400875742b261edd0ec187c642d7a1719055e8788c15021feb0fac856cc3b961cd50e698745469da0af1159d8c47e78ba08ec908fc564c2b9617eb0e6a8534c3c453a1f854587ae2543f1d5d13ec8c1847c961edd05c18788c3bd60beb0bf5852cc15661eb30515854ac1516170d0f5c878742d7a1e8c96f7c79e43bf135ef840085bcc2e963d2e94f7c2464142a0ac490f7c2324715e2eef8b34825726ddf1ff105f88d2e275df1489049882da265df0c010a6482d74584e3eaf0fa485d243fe20bf10f20852246f5d2f6f8600892242991276f85ae8576c3fb61e9b062d8761c178e1dc719188e5be3d263c490ef1824f242df0875049e4f9be11ea093c9737c302c141614b30559831ac3f56169d04ae4f1be2992175b046d87a6c1736083b05ed8876416513faf8a9a822542aa537af8594820ec14761e3b0f4d82e6c18b616c70bc38209c735f323114d7c264c3cc60a6316574fabe16ba15db0fed8ce1c3d360c5b0f318298c3b0e2caf9913824f2695f0b590540492be2a420a809c57c31ac2cd61e6b0a5987acc2b661eeb054587fac2d7216230b028530a7a5f0ac50b62873042de1252f85ae82fc43e9215db0fed8c31c3d360c5b0f318298c3b0e093d14638c89a785f16450f968b764644215031dc8830c46a91202f8f968520c5bb12fcf85068df3e29ea1e4093e7c52cc2f56169c95e7c2acc3f56169c91e7ca31c41793dcf840082d04113135cf856285b143982089894e7c20242ac61fc50abd875ec3d36159b0b4d8776c61b21f489167c20042d720b410e5c4d33e10020a810e4c8833a519f0b2105404c33e15660bf29067c98a410013f4f920787da411d21ce90baa85a7c10021d5d1dc78720417d21fe90f9382c5c121e) (ReplayFast.packedGroup 6 0xbb72b44c5bb4187d66898aae8d3b418d60a6b0f11852cc15661cab0fe5826ac395a4c88ae44c2edc15da1c7ea644c20042b266f090fc182d4cf1131dad0bd682b041769488984008232411221f2905408248410915f09be608564ade131d5d045e87cf43b5957098af18778c2aa6093d2d84c8b443f8d6b0985ae8ce1ce613166304b18b2bac61315510af48d57afa1327d92d04574262fe61eb30b358c9e2ea1314b3060582f22ca131e6d0fda85d5af2131f4105405642611922439131c5242616e20bc8b884c51f4512551098acc87f64127941098fda9be02fc1338690400823243bd6081b0a5982ecc11660c0b112c56826d8c2155cb504c200411921deb040d852cc176608b30605873cc8fe14c098f3c87be2e8130bfd049e550262a7271f0b204c558c2ad94409a9609f0c4543958098a7a830c46c4148099d10826c2e01320cf05405402629921fbb043d87a6c2b36083b0fad937c2efe322470f1155fc63c46233b0ac651fc6116269f10f9856fc62992150d145087bec2bf61e510f4d82e6c107608db26f8c2ca4ebe3163104d8557c6100208c91d5e8861c116269f19a1385a447a5171f18a469218489621ffd0f018580c1806177f3d7882fdc3f6a15e937b85ebc695e215e93bb85abc681e208c8a578d8bc4af421fb53b5858bc62dca2c2736788949c91e16cf1841d828ec3c761e9b05cd8316c2d8e17870413951c291e30c0137b895ac42aea340ea078c29a439a26ac10f2e5bdc6eee2155139b85ddc6180214c90620831c414e21e370b728fabc3a917371beb89f9c2a6e30bc90e69859a439a97d718eae87da411d2717134b885bdc2bee1d0f0f6e8c6e464d16971bb58925c6a16256b0b8b8c757414be39a120b8cc6e43db97e718a64936c4f7621e9b0aed824ec3f7616c72f9882ca418760a3b0f1d8566c17360c5b04ed85e1c104e44713b58951c616ba16e51cd7511c618020b5d0ec9830642c320bf705c08723c5cd216e519188790c3d2615530af18262417c21748bdd8c532410761707059482ab417e20b1d2f98879b43a760b9b0543536c611921d5d05d49bac42dee15f70e8787b743ad60b6b055987acc2c160bc90a8e8e61add6366b12b589dac6c2a257a0ab58c5b9465dd66b1b0a8830043a7e16e516138b03a95631d930b4d8766c3d360b9b0fdd82eec3f8e1e790aa98790c3bf164b185e682da289636e110ebf830fc3f6a60c10faf9f4c2a16316e51093582c62bfa093ca058c2fc443c17f31862a8554abe631f1505f898cc29e631e230ef587fac296615b30ee5878543d461cd519fe85a5475f16331858e876a28663385104e25f4c618020b5d211885da464d20c0b0a59831ac3bd61e230ac19f3441742463130a8830642c32164539685b8c6820232ef0a7a8c884aec20a0ca318c300429920c710538879c4ffa216450aa88d57a846316d73ce85f0c63bd617eb0a5987acc11660a8b0f5c8f8fc2d71783199108fabab0630b5d04e1828342a1a1cfd1910856f439057fd185ae820d4186a1dd50b72823942a921ddb0bed8566c3f36087b0e438531c3bf61e6d0ab6874742ec615bd0a3e8590c2a1a0a4d0bfc5e746b9a214b30635877ac3c4615833e6882e84cda26150af68d5f042ff16ed18ec982f1c2c4e3212ab68cff844a4d66d1860082d74183216190b22857a4e5a315511604857e485a320a50fad5f346d3227690ae68c300416ba0c0b30a883064143216190f8782324299216450af48554417c22c09382885d6c3eb608db1a6887a6c2b360b9b05d48315414f6087b05ed82f243a2a15f90f7c8560c3baa1e230ba487fac391209690ad9853dc290a1dcb05bb82a5439a9615185f09794282a30a8b3f28c7acc423d5e5185ae8270c2c8a15e90aa8822b45812175b0fad8236c3d36159b05cd85a6c1076087b05ed857ec3a8e2b390506854343baa16e50e7e9f18439054851859682832e0a31d930b228b024df22175b0f219ee42df231d930b228b024b4c2175b23c8c7474f7231e9b167556e462b2632691cfc82e4c11a64911108f50e463d421684bec8c54c4291269c0b6c8c30042992169b041d82cec3c823aef0594566463b061e22b4c8c757429161deb0b5c82df42c4541918eae8c9a45f9a0c0b05be97d02ed23159305c987e4c9e221e230ef582fac2fd614b3055987acc11660c0b04458732c1456172b0e55855ac2c3616f30a85826ac15160bab058d8c9a43d7216b9164f859547d7d4f118eae8564c3b0614d3046987b742ad61d6b05b587dac29660ab30f5982ecc1216148b0f6582b2c2c161db30f5c85ae464d26911919f87352922345610f2e5c4463e2a0b28a888c532414620855059487c542a696e118ac985e4c3ebe08010eae8564c17261f933cb0917842aba34ed0635859ac12d627d90f118588c29661eb305d982e8429a60b530ec18750c1166156b054582c6c17961edd1cfc85c4c39aa167d05be85d0c392a22cf054082084ddc20bf70eab99b043fbe1d3f1216857a42e5a16e5162f996828bc308c90ac98234c39a61e230ff58d1742b661dcb0f358bbbc39a96ee18400875742b26155d1a76831ac2cd6096b13ec8788c2c4614b30f5982ecc174214d305a98760c3a8608b30ab582a2c16360bcb0e6a85c4c3dba1c9505be85d0c459e0a810410853fc2dca6760abb0cb9443df5676186008532416ba16450af485544115a2c091aaf85d6c18e21e9b23e0829ec143216190e4282dda8ac32d9f04645e5862b261f6919348d17418160a0b0b058788c29660ab30f598234c18d61fab05b58297473f2169cad30c59142bd2155104568b024169a42619b5e87d6af8c3164305de85fe2d8c315932030823242b26155d04ae97e8475f1586194948847ad0c324790f115218639da0c3eb830c52cc3bd6151b161c5018629661deb3e6057e862cd21753108f9de8652521712abd0c780c3a7d67a1860082d742eb61f5b0f4d8566c2d361dbb0ec3821ec3c821e79049e875443f32164317345968618026ea10a5785cfc95024b010acd87a6c1336)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1cad228c82eb4397a43d8b31cc20042eda161d05b896424601e0bad0ba0828842ac1423986008532418e21e713284530e63c0665d9340c550e6115a1fb50a86510e63df60bfb0f4d8316c2d361d870add9ef62c07315611f7c500e612ca16650ba757f66115a1fb50aa885434514267d99c5c87bea8fb31f6d2c6c5ef6618020b5d0f228f0a4e7b308790fec85f647b4943d985a99d3643db95dd98b639f3242b8d4dd985ea87f12ebb30c450a425576678062a58b2ecce6e48bb308b30e5985acc3b6614b3055987acc17660c6b0ef587eac2c161f6b1d949ad62adb31f890b12873528db3163f0eff8520c129d6ad98ec985b1c8f227918a96cc290c65b962d98a64820ec16760b6905945b3662d361e9b04ad5d3663aba0a230f3e8788a89b33bbd04005e3662a8a16c4ac6cc54742ab968d9b86c8ebe43cb970d98ac987f4c2d3960d98459872cc2d661db30a5982acc3d660bb30ef587eac2c165b598fb59ad66b7221e22a5acc200411626c9904488248415017d59ad8c823242aba3ef9055485fcc11621eb304795e5667652156b05b587dac29661eb305d9877cc2c161db33b2c9f2629cb31d150f545d9662cca779916138d3da8cb31d150569873543d526499284c5c966100208c90ac9852a43ae208a90ab8897dc3cba1cd50540820cc728e14b905698210c393170598fda83032a0b308c90ac9859247df214a90454824b4bc317799bccc8592497320ae71a7b823c4f0d20ba6a5ccd642438fd73998a8b8599474bd6399b4cc8f44a8733080105248592412427908a6ccdb264149223d9047959666d0d20bb6a2ccc2f84b33179998bb6871fab33322a50e9b5a66611923b290ab582dac29661eb30f658582c179234f70ecd88ec4f0d20b9b0fe38c8c450d640c10bf785a5439aa1e150eb75f26617c20bb6ae4ccb09c107d6c998e9687cc2993314b9175c87312a933174505925926610021f890f54824841502215f0460852e2a13308010ae18210c3f061c790bc882c3441ba0a01158159c661192179d1b7c5ec66fc321592ad8cc31ac3cd614b30ad9822cc29e64319846487cc41162488905548803aea3317a904689e424109145198b0e8f29af23316c70f6387a6c2b3617070e4382ab42cd941198b2e9f86639a61cd4af0cd98642cb96e1985728b71a9c3308c90f94872a43d8966198e6a820cc2d397a198a5b85edc64d16a198b3b87784126d72198b018300c127e0b670efb8555ce2e16c1996fb8300298331e312e605d066162a0a9905e2590668bc2155ca20cc29247df2086905e45a066170a7d08a40cc55b4163a1e08a80cc2d743b2651e905bf98fa42c7a1e3d0b9187c8c2c2e0a370e3b854fc3ffe1693186c8d9842d8d63e98a7f875bc13ce177f046f8783c176e1e9f3c3485b5c61b20c3eacf4cb03c180169e984b185e642c860a7ca8f4c783cc3d30b5d0ec99d3a42c7a17230f918594c3ca61617051b871dc11de1fff0b4985b1c3b8e1e9b062d85a6c10761fdb2674c949c8b5174e9846f8279cc9d30bb73fd485dfc29fe1d6f05bf87a7ca1d3516905ae583a618020b5d0b639f2a42b8d6f698f1885ac29ed30c010a6485444162216a70bd38269c148a0a99058a8858aa6d317db22d458da616ba09350b1a8949c10760a3b0f4d82e6c157616c70bc3851e410f21e9338848264aa2d37a69049a8949c10760a3b0f1d87a6c17360c5b0b6385e1c85517a69bdd48c8c4f5524da905ae8576c2d8e45a904c9828ec3c7609630b3182e6c18b6178716575e1a63b3633893d545a1a6187e1fe10b275c1a6ed1214fea834c264c405a2526a034c216c3c817fa98a64854a43a525428a7d4c2dfc3ade1e9f2ed48c8c4f7530bc70fe38209c3d360b9b062d8576c3b361e3b22d4576a6f55251a926d4c7a6c10761d873a94916a6180214c90ba487d242fe21df11a5c546a6180215db055d85b1c2e921f4904c985fc42b8a1e410f5087ee2f5530b5d0b4d8216c3d360c5b0b638211c8553730904c95f2a63d361f9b0ec3826ecda5174a9860082d742cce0c570a8f8567c3f3e1f1f058f8317c3b1e16ed0f22857a4115a3b2110d0879042d36085b0f4d8316c15761efb0423821e46382740904865f4a6454a0be10fc75b4a628f22171043c5d4a63fb60c5b3584594a6118609d1162e5e4a63c8a202f1b0182cfa9253174f05ff87afc28fe1e451b7089582bc53156b05b5852cc3d660c6b0b058e8728c53095d0f35856cc3fd66c28a514c585c146e16bf05a7854fc3ffe1e451b015b0a614d60ab30a4d94522a85317d70ecb878dc572615db0fed87a6c18b61d873584580a614ee15370e3b821dc2d6e1fb70f5b874dc3a2e1cb70b93826dc2e6e17e1057287914c79308ad246450f26293e41090f8f577263f1e094f0ba78553c169e178f2a64925c4149d59c984008757417d21fe90f008fe42c3931ff105f88c3e2fd930843056957b26122a0a910ebc53b26100208c90eae8220429020bb10bd887b74189227f50ab554b264f3a1da8b164c576c2fb67cc98f4d87e6c2d3609bb156c5d32610863684aa64c74dc2dda174ea264c2c9c2dda1e16ac64c545c2dda1636a464dfd24136215b10518820c44e917f498bad8236c3d360b9b0b4d8761c3d762ea6a3a4c82f4697a5b49910c8ca02d6934d490e5b87edc3a6e15b7059b826dc454a34bd12b0535262dda0be10ba7851fc175e1e2f0eff8317c3d7e3ca312b054526829208430511505263aba15c30f3e87b74167a0a1d0a8a82b4acc932f390ab5519263b460ad2bd24c2004557237a1055c9c926118208b0a924c764c15761ebb0f4d82e6c178e14fb19188febaa89317270e7685b9a88931d5d0ac98788c2c4608d30ec182d4c2aba1edd0b35875f43d666988a7c4c7e0c6c3a1e22abc4c23243aba15930bf587fac69da345d0f59856cc2ea60b1b0f358244c12ba1ee3053485d0c2efa0b04a2c4c564c18d61deb34305a62616360912a4c4c88642b6171898ff5856cc3cd63278a0c4cd89c3d6e14ed0edb5ba26b9124e89850e99a22ed13) (ReplayFast.packedGroup 6 0x6910bc8ac20043aba15930a5e87b7416fa14d90b1182a0417d608c10e6082acc2a1608d3272c5185610d617eb0b118788ca42a14b33e0a548562b26699105c993c42f82b156b1cfc9a362d82b08c90b348847ae82b08010eae9a05417d217e9327282ae2d02b15933bf2900543f266fe4b00ac2d44be6140159830857fc3cca27d8b7f2d15943cca14febbf2d6f942b4a16e536b2983048ac95be58b6b95794fbca6d653060915942cca6e88bef2c56242dda0a3f0b4f9ba22ebcb0a430ee9557968bca0adf28f251796180269e50b2094792d3cb08ff2f728547ca3cb0b7f047f8783c3d3e6ee4af72c237cddcb7b65297282f9c39fe306113ec82194174a0b6f0ff792394147d52e58b4f9159410ca0ba5061f8279c2efe1d6f2a72d23942fdd64e58ac982a2c3d66166b0bf59a18291cb6765186c943a464421d870bc387a6c173615db051d95d964a4e56a4b3b2c216c578e7868bdb2db594aaca14b70b328e7ac3d9615cb0a5987acc11667c64b6b2c5edc60c2166513ec55596176e166522b2c9f64c83179658ec382f1c64423f30a4b2c24d44a4e202d0549585963f6a6e30a0b2c849c101250e919108761c2f0e1e9b05cd8576c147625270fa45a99664420be115085c9962caa60012f845899681624100a132c5ca482497c65840085fcc15164c658b24829243d7216b90e608a33af0cb08c90ef9831ac5db14865859885ca48a8950658aed8b94416ba15db0bed87f6c670e1e9b0fcd8316c178e09bb0ee38c8c4974b1479043c9c4243d2563a58600885c416b97da58f9689762bb4b0a6904ae5b6962c420a80a6d2c3004299223610e768761c2f0e08470f4d82e6c18b615db051d8216c4a4e5ea5859485d243e921489109c55a966f3e0c00b352c2d74b24a4aa51e149442410f14aa5855d87aec3d360b9b041d8236c4e395ca584649429417920c0b0b05852cc3d6617730ef985acc11624399364c542961192572504ae9c0043cd617a90ad9853ccd93157258464821a414d24d98bd92c31ac2cd614b30f59822cc181617f32c8450c9629da2dc73d0257496119216690fd49c002ea4b0a3b05cd8766c2f0e6c1911e7564963b0e17872492c7a6c1736175b051d89c72824b45450ffe87dfcf9896e258456958929c4b16650e5c5d896e1b21622ab12c30043c8a17e111b08761c2f0e08470f4d82e6c18b6175b051d8216c44324c258ad8882849d8954258e4b8520c3c6d4425848b8520c2d4d5825a8128520c109e3c470627540963d7e147f1294993e2ff8b09b135e2858c43c5e147f1cec993e2cf8b175b197487a6c2ff6088cb5e2c30042c8a15b104d8829443fa21e40bee2c7be45cd20c150ac1912e43c4555c585ae85dfc127945c58456828343df615fb0f4d82e6c107608db144e507162eb616c71604824d415254ec58b2887902ed8b097f0fda85afacd8b14c919108761c2f0e1e9b05cd85d6c14762e5f0b1882ca2f98b14c9061f8783c3d3e16d7047f8279c11be177f05bf8583caef214ff0a418c8842c9e1d870bc38211c2cca45d91cdc89f6444f21e9b05cd8316c2f9e175b051d8216c2c8a221905948d3dc58121f3f340287cb4ebe145458eae8564c187e1f7f0f0787a7c2dae08ff04f38237c2efe0b7f0b079a9143ada57790a7f914e468595a459a16853fad48b14c92382854e42cca55d922ec9b9e473721c7f0a7f89f64930a08e10f708d3dc2d36099b0ecd85e6c584e1e9b0acd82e6c3f360c350b6a853942eca0adb0a438276c2e760a3b0443875bc3c1217ef0f4482ca4155a16153b3c9aae42b7e1f3f0b1887ed416d222dd0f365261616ba44850ba687cb48d0a668504868543411ea7205053a8a542cd0b53790a6451a16188a16450b5785f3c122a22791d94855ac3ad614b3055987b2c3f561cd50aca85a746ff1448585ae856fcecf248050bf7950e4aaf217650f7d877ec3c6a1e9b0fcd8761c178e15c71cb751c1616ba164f0f2285f84a20a15a504b285e9418ca14ff0bf7875bcf0d22ad9307482aec65461e9b0ef18761c178e2829049e5441689f257790e3f853fc15ca2dc72abc87cfcf40a15bf0fc18bfdaf40b1f2d39029c0148872090cb902c300411ea14f50f20859d42a1a1efb04fd87a6c2b36083b0e438886469425280b402cb9ac2b7d4805973587cfae00b0c0105ae824343df615fb0efd82fec3d360b9b0fcd8316c107614bb0ec382f1c11b615c70add888645d4e323104d8821e43d260aa10efe824e2cbf308010eae82fa410321e010e80859dc3eca17770eb885854398a174b0559831cc17e60a6b301c51be63bfe0ae504a756be6a8721fb5045689ee42ca228a0b17cc59d42c120b99052887f0479a217f8ba7cc7a642d322e70b27ccb9ac3d7d44f9952c8e1e418d60a6b0b35852cc15661eb30605872ac13560a730bf9872b4cc7157798fb691f6418d614b31d7c8d1742ad63665222454de63df615fb0f4d82e6c107608db059488864ebe15579aa1c822b43df615fb0f4d82e6c107608db110c856c42ca227b8bf3cc8864b9815e798b18828b2dcf31f6d261c539e6165a7058bb3cd19e4e4f2148d1735519e6fd721e230b1187d0c16864f10b93cc580cb8f1527985ae8764c2e461f230b49571e6100208c91d948300c2ad61d6b05b585dac29660ab30f59856cc3ce61df3048585c2c29160b4b0f658306c11360b730af98312c15960c2b0f958562c2c561d4b05869c9643f12170905409c6e48b7216a9232c516e639aa0a951581854742b860ad2b8dcc218c3a2a0b19264c87352fd7308010bf587acc151616b91869823643eb2359f2d5cc7c6415016ab98ac9824743cba7cb90a5982e4cd9717cb98fc1942e2b973156305e25b2e62f56156b0b4e8eca473f244b98ff5980046c6158b98a5982acc3c96174b3c6c542e63bd6089b108e8788ce9b20a231d948f21c686270d8b39cc270c297e08ad2a1c87ed43df609fb0f4d8566c107616070e4387d1c3c9a164d16b18ea742a8545398b0e82dc454b271890635829ac29660ab30e55855ac1356)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1712bf96c75fc9d12772cb796c55fc39da1d3ebb96c30fc39da1c7eb396d10641191472d8a9c9ecb6e82a1d6d0b4f8583c3afe625505bf8783ce45a15a50f328599410ca0ba53c2a594b63d360a7b05425e4b69832409505425a4b643721d5ca496cb024115a4e34a896c7ed4bca1612d8acd87d6a825b0b5d0ec982a0c13062228a716c5cb4d6ea256118108236c78de0b9b0bd782f6cad49722d8400823242b2627d91e3c9255417920ba90be797b348b9a50cd05c99b1343cba16690e4e8847c3d6616b30f7982a2c155615ab05d582dac12360b1b0f5c85ae4593e14d90bac8236415020b190b3787adc2ece1d57058f827bc11ca6294a2e6c52345cd62a1f04009a644296608b3051585c34d89a7d4caf66c300416ba784d0a5a872d43ace09570a8f9e334291a440917358757cd29a6f550b2287cb42d6e1f2f0af482f843c62480905065e33612be50cd0b5b923362c8a0be122e254336100208c90eae85db4d89a1e5d0434859a482a27955108f87ae42d721f890f59873042d661ef305b58c5fafa9b1e5d360a87e0c3d6677f1054587ae42d7208c10a6c82a02d29b6c4d0400823243cba08690b348a87cf2aa1f83108f9a6443f121e230f59852cc17d60a8b051582acc3d72170d04b9873043b2277f0b626dd1342b254c4d8a7a828b2e89b08d30e699c9945c621e22bc26c300429921d930b22952d4291a668d0bf2820542cce0c570acf87e7cad1a174d0f969bd54165e1e3120c6829ec2cf61e9b0acd85d6c3df6099b05c38d3dc2d6209b10528857a43c821cb70a7a87db4121a3221062f50636150a75d90ea1855642c4628690b5c55a36734e149eb346d1c34e66a79350bbf9a2342c2e0a3704bf90dd4be1a176d0ba687cb42bd216e537aa876bc3c626e55162f8287ad11b16d73ccc8279cd00a0bb72046c57a42dca3c2eaf86c25fc2eda1c76a786c5b9c2eda1726ab86c745c2eda1cd6a386defd413ce4b0d0f969a012961b68050ba69bd54b81a450ca186c5d6c3d617d0d84d8974362eb608db0f4d82e6c3b0e15fb2760514362efe16d73706823843dc234f733fa85a6c3ca21e9b0bad9a7d2dc1b14c935ba82ca43ca215b10bad8236c3d360b9b0b4d8761c2bf608ff19109c81412195c0d8a64827a411fe16d70594828ec17361d9b0bc38d3dc2efe600d19109c812c01b6685336282432ffeb17230f9182a4adfeb0b5d0ec985a0c130626f8b3fac3004610214c8bdfad7ad4d00a174d0f969bd5413ce14c924fa8d3dc2d361d9b0f4d82e6c2eb60a3b0594888643ca269f5b04a87ac293eb0c0105ae9f5d429ea08f5327a827a444326685041d828ec2c761e9b05cd87e6c2eb61fbb0ecd85eec3c820a510b3a85ac42a1a3cf90aee82ef46c5964f5860085324138679b535ba82ca43ca215b10bad87d6c3d36159b0b4d8296c3c821675060496fc43f821f990e415add6107653b50f4d829442eb615b0a1bace69c10fd7d75860082d741386527504f488864cd0a083b061d828ec2c760a0d048687a6c2b360b9b0fcd829d42cea09470a838766c180e1c830f2085f7429fa0c310f86830b2a4eb79b53a3a828342bf6668505cd8794458a1747586008532416ba09c3053a859d4a76a0b290f28856c42eb608db0f4d82e6c2d3617fb0483857ec3c82090d06188720c29fa0c2d0bee87c32a76b0c01041d828ec3d360b9b0bad8766c13620c310f20596d6122e1f6d0b935e6d6299209470ea387a6c1736083b046d906d616521e510ad857ad6180214c90638829c43c6e1f6d0e8b857a417c2154905ed82e6c11b674b50ba687cb4deaa09b10f188265ae96b3a27046b552d62dae08ff385a512d63eda0b6d0e3b825fced8a6150b85ac5dfc13ce7f34b05ade5942b8a0908bf9ac7a7cc66a158905f096cd43e7e67358456964d28e6b14c93eaa8cbbab66b73350b56950243e7d73358e3f94cd616da14feb19ad48d4946a08ad229a9b4d6aa6a1db70fb6855faaa6b0b6d0bb6829da8a6b59353c9ade664f9315935a71a8b0244432083b051d87a6c17361efb0ecd85e1cd4694e358bad8236c3d360b9b0b4d8761c2bf66a3599108d00a946b173f0bb6826daa46b6dd5381a9d0d43e7d7c358f5c970d62d721719058c8c122e86b15512fec822b4f6aa3221110c8761c5fa215b0b81ac2d7489aa15512fec87ed48b8a1cfd1db882ef42c866bd5160485f54bda22218b5eac53242eb61f5b0f4d8566c1076087b1b2882ca2dbab14c90f708d3dc2d361d9b042d87a6c17360c5b0bad824ec3e761fbb0f7d8281c14760bbb04038211c44320b291d4e87c54b1aa44d50fda822b4163a1e4d05a6876a4111a16430504930643cb21e793ee2513563d7e1f6d04db5635664421f3f246ac7ed4115a0b1d0f2687ac4181a17cd04465bd56132a211f150f87acc2eb20a8b0b5c5ed5610760a3b0f4d82e6c3df617871910950e286ab15750fe05f55664426a650bc382fc4698d75558b3a87f02aaab17af0e8c8546460917955bf2885fcab2ab09192dca87ae292ab0c0b0a59877aca42a1e22a0aac78c43d617e558b22879443df16e5584649da44143a08d934c8879742d7214b305458302c3d666c1505e45895611921cc93f8a856943cca1665043282e9416fe1e0f3c2ac5b5cff2a14feb42ac2d743b261d8705e3824f43ac61552bfcac237c176e08ff0eb787a7c13ce177f2a72830faf72b0a2b0b8656e5615161eb30bf58e1a2e72b16c70f1a82a4ac72b0b5d0ec98761c178e093d05f18554aeb2b1fc7041382e6c18b61d9b0f1d95d92d32b1d9305e38754c2aa551958ec98c8c465ba1552bf4ac2a4c2d2632312d848c882ed2b1fbb043d87a6c2b36083b0fad9f9e2d52b17910f5452a5618021e41366c82042c52b17df04e787f7ccd8208af0b2f85cb43c6215e92e608b17c2eb636612cf4522562c5e76c52f28542563f6a6150b04ac78c42d5d4095940885d6afe2b27d90ac9918543d6616b3054582dac3d7216b93c8a8788c3bd60beb0ff5852cc156615b306058732c2a161dcb0a8e82e4c3a2a) (ReplayFast.packedGroup 6 0x1f350ab38795c123e1cdf0b6f8277c171e172f26b68273446c243bd0aaf50c0e1002787d0fc182c34139a15cd0b90872749d79450397e985a72f2070b31350187d7c82054903860e826343d1a0c430ec85040edc064d7d0b079e1f2dc070c6b0a59855ac2c1e4602b301dfd244811460393309e1f4b67a0822b501c7a7cbafa1e450bf087d7c2c1e787d319e935f418d6166b0a5987acc3ae6082b0b9585fcc149260ad347e82dfc11be7afd0f1b8245c3ffe0bff0abf8587caaf21d650f5f976b488722585110c856143b0a0baf0f178f28c4f5615d905ca82aec2d761ebb237687a6c2b360b9b058a82a642d360a7b05bd8761c10f60a470fa3853eca2da1534bd7ec2d743b260ae5047f9e3f42d060983040b85f5c2cfe081f1962955e4135e1cbf0ac289612f1fb09e70b6b9c3f2d1fb0b090b8493af2e1fb1c7f2abc87cfc4b0a15850ec29e9f42d5e17cf0fc18b11c10460abb04dd939f43d361f9b0b8482f1c2b8e606d0bf7575f694fa6a7d0b27535f62aba095d0e4e8ebe429661df3052499cb414161e0b26ae82acc2b660b730f95878acac794e7d8464875749d7a086913fc87732f4fb0801049093972d4fb1f5f2c5e529f610021d5d05f485fa42cee0b850a5c571f629160a8b0b45852cc3d6615b3060599972f0fb58bd383e8783c3d3e507cb83ed0af42b25507da03e879142c9d407d846f82dfc2dae164f32de87ff4884a14830b1187ffc17fe147f0ac2935b446c20baf21dec761c2f0e1e9b05cd85d6c147622191204596f62fc208ff04f385dfc29fe0ae50adf90c94c67a1c7ea0ded2274954a54bd224e5baf6794616b0a75ec200411920c6b0b35852cc3d6608b3060585fcc6e320a80a95ec53b4aaf162bd973090e72857b48bd0635852cc2ad626611a1c8208aa97b08472c928316c10b66c18ac5edb8f4867a5e28a45ec557412ba423d2f9e99cb470ba1df2af9ec564c2c162e6f0f5985f4c16d65e3ca39ec546c431e7a5cad9ec564c2cd61eb3058d82d4c7739633dbd928c9e2867b0b85371e89f642ad60b6b0a5987acc3be6160b33965e4f62f0a76ecac9ec27a43d360b9b2c04944f62d3608db0f20831442b615e3d933082c4adc7b153905c28eca4f659563d84008564c54d20b0d046982734144609210ac285e142ba1423d8464853242b261d9305d497494f0ca08690e4e852cc1492156b0bf98754c3d6615cb0b358557464f2081d0f0e8734c11a61cd50411826142b0a1d8505c285e143ffa26610bbf982b42dae49dd0bf687fb42fce094f053f858fc3bfe17e1339c5277613ce08ff2d6e87bdc2a3e1d8f062f82b3c165e149f058f85f8415ca1e3111de56b7618020b5d3a6e9a374296a1cb50bc78b9942cbe095f22e287b3ae9bb1e7715b1855dc141e0bf72fec87fdad1bb4f5d061a9837415ca164eb06ec5d3c3d7e157f0e9f85f84b5f14f5d9e899ed743d7e157f2abc874faf6bb164f31ae87f7c2fbe09cf0b9691d22c6bb7d5d2192871fafabb0b3f04df9d0d43b9d4d5d8400875742b260c0b0505852cc15661df30635830ac1492155d0b9087dd412fa08d3041153976119217a90ae855976dc326c18b32ec59ac3fe6599cbd2ec2c6c3e361eb305d9859ac1016599cb12ec23c41891425d8ace87bb4b8bb1fb53b8e5b17617520bc8a62ec20042a8217410ac659176147620bd05cd85e1c46c1685db164946b4bb5a0abb1b30916a280bb0abb0ecd85e1c46c22ea6a7cec25141649779d8a768b09aaf3b5cc10aa8930642c621e7933fa888a43e2a7e550b2187962873b0c4520aa5f6763bd617eb0ff5852cc3d6615b3060585fcc3cd6599db39682572d33b1f390b3082e442ef1519d8f8882ac2c33b16ed3d345067616ba1fb50e7682024dc621f490aed8776c2fb61e9b0acd87e6c2d361d870ebd877ec168e34030506960c439fa3b7105de87f12c93b1d4104f851276dc4a1f652c4ec21e4c74a1478a44ec5a6c924a1d9aa84ec5544f839609d86359ec94296608b31cdc5bc76644216ed23f65dc76180214c905ae830d42daa1d6512b085d6c3eb608db0f4d8566c1736169b0f6d820ec167614bb052d8581c2bf6160d0a7a823d43c821e89049e859443b321fc10bdc831b4181209390f2682ca43c6264b0ad0ec302c2c1614b30f59877cc2d6639b90b245f07618020b5d110c827a410760a3b0b1d99a143d360b9b0fcd85d6c3f761d9b0bdd85ac41862362d0f2087e6418ea093d33f6c23d42c1947eda71a89584443209e9051d99a1417361d9b1a0150fb6640e2560bef6c77ac2fd614b30f59822cc181617f322f6ce6e4b21179ed8611877aca6da17eaa4f6c232439924264a8f6c78c4564561ed8bad8d2f4fddb1e9b0ec38a31adddb14ed3a1a53bb62a820850bb76df564b94956ed849f85f843a9d46ed8600853243b2609c30ace8d2f4bb5a27ab110c82aec2d761ebb0f4d8566c1736169b0f3d82dec7e4e087b0a7d8249c3a8a0aa52136872c439420a310f2082ca42d321f150bfc854d4186616d30f9952db66b9e0800b9b6c7a8c1589536d8a5987acc11667d6d9cdc9f192badb14e90fb69c5b29adb236118a889c9aaadb088311b082c0c3b0e30310f4d89d8292db3d8938d65c5b6ef5a47aca8b6c2d74ccda09dd053a82d8c44260a7d0e5882be42909666d85ae8764c1386093d2a368269484da17f90b698250a84db0c010a64829443ca21e410b4482ca2a8db0b5d0ec998e542bfa16fd0b69824342d0a14b10bfc581b6646214ed1e248264c65460a6331ca5deb612ca266111548e7aa8f5b1d5d04b28e7ac64e215cb0ee587acc2b660b1b0ff588c42bb5b0c0105ae820ec14761e9b05cd82aec3b36178739ec851e2935b16ed38d6c9dbcad4951ad85ae851e410f22ad90acc87f6452a14ead8f3c8766c17360bbab356c59e4290946ad8bf099a92f55b676513938ab64bbb20abb195187a6c2bc61de3342a9e592d95b7f2d0ebf952b2e95b4189053b552b69d1260ad22c4852cc2ad670ad04b282edae15b444922f08d3b2c15b5a45061f502b612ca))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x326906058282c2c1614b3055987acc29160b4b0ef58546c113608cb0b5982dacdda61ffd0b118788c73f238690ea18560cd25a5f3305d09294c109e0c4f054785a3c2e5a1551315e967a2be671f3f061f822b42efe49d325e98c8e4b86643330ee7878bc3e9e3221062296492866715510b22964d45812147f05d785d6c11b6489d35ba878c43d360b9b3b4a829ec17b666330b6a877542d0a17f90aac87864397166338eae8b17c2e9245a90b0f8542429de6f530f6e875f4f8670b7d0a52570ce18020b5d0ec985c8c3e461fdd043f876bc2c5e1fff0622878c42dca256120e28b17c11b61e9b05cd829ec17b609c70ba482a4c2baa439139e052f4ea7a673d3a44a825faa7a765d336e9912c42c8a59350abf5b74e3b9e1e2f05e785b94c2c965d384099a74cf3a717cf22589ccd2d3a734390ac95274e169e0c4f0547902342e9e323928968293adda762d31cfc88c0c765232030fc785b94d8a67d291b0185914a2920a8eb169c593c765216230f118e1a4d25a4a5305d085dfcaca67f530b5f85f7c2e7e15cf059f9023464721ebebfa9d254c64725b52b7a9c20043aba1f3d0a5e8833c138a1cf1054056d4e187e08ad3ea985914aaa61fff0b728d80afaa71f4f0ee7878bc188a16e53ed25554e180216452c9a8554428fe4e5314505254e18020aaf041f826fc179e0c45045696fc49ca75809244e8aba2aca77a53061f87ed4c4a57a538bef8573c2c8a6452a529c75743d7241911d2c5894ebca26453062287d3ab8a761c90fa45b14e73f262e31d94977243a6d6453b5f19938cc3264de2ac29c582cd0a748011d945214ee15a45e11d325414e2eca14e50af79ce4c3cdd5f938600878b4125a5a632bc9d678cb0121efb0afd99a143d360b9b289e5ce4eacc614b30f659164c3d66160b24f682324179255938b4a9964e3c2a1cd4a2c9c5acc16d64662acc9c2464142a1cd5054a8210c7351619386008532416ba1d930520876c418e20a710f388549c3e2e1e57061b876042c521c970bab82e14115a1fb52a1c87bec13f615fb0efd87a6c2b360b9b0fcd82d6c29761d870b2382f1c2c4e1c87046d85f6c8472156d040e8747439461553290985694186a0a350b6a826c4581215490b4b8745c29d25a132309878dc3cc61f130bb2824f49c2608d70e98824b415863c991e6e874ca9c2724090e61823d42c7217fca309c780c3eda1712ad09c746c1566149b3909c5454fd91521384008ae4c29d2166527f1878dc3c061f6d0b898546c2e361f1b0a59856cc176608b30b458202c73724c64bff1c7914d7c677e336f153f8e3cc6397cbbf1c300416ba0c19050c87fdcf8c617b8b5f1c3004299215110e888239c115a54391d1085ac2dbc716d726f1d538c3e7d75e38f969678c3df615fb2c9e99a12b3c70c0105ae85434121a1675053a823d429ea3950af71c73942bd27da4a771c75742b260b5305518bb8410457ae384d188d42b5c71feb17148bd7295c708c913308a80cbc5162e386058582c29661eb30ef582dac4cc239f8aa71c237caaf164e385ae858f4146e55790b5f5a38e2c9e0ae50f2295d8c141e1cd70baf85cfc137e54bd045691fb2aec74b6326b185d5c84725439165c8721a96c70c0105ae8306414320c0f0ffb85ee469764108a6b1d558c12be6d22aab1c300416ba09c30fda822b4aaf254392fec82ad417ba09fb0acd8581c3e8e15430b265d98e53723b28ab31c22cc2ad646639d9496e8af4c73cb90f265698e137e5579059f5298e2cca58bd22f08e6e477123b28be31cd2eca8715c638b58830c447394c638b328eca42ad614b30f659ec62f0c71d6d36565618e8f461d3f0b1f878fc3aae165f0a9f82fdc163e17670fef85f7c3c8a54bd146351e8eb7461f8ebdd1c593cb74739b93d965ae8e29920b5d0a9c8791429060883058191b64a84a44250f178723c18be1fff05ff82f7c127a6e2526b68761c2f0e08472c1287a6c17360c5b0f9685d6c1476085b110c9ff1483696aa38f7b8547c18be1d8f058f82a7c3e3e1e450a76822b43f6a150d0f7d82fec88721e9b062d82bbc2d361d870add85e94152a3c29043c87354c74a0a15043759c8e29921d930bf687fb43bae0aff04948294c2c7e1dff053f853b4ce716d23aabc9de74f40a0b3eaa91c30843ba165238aa98730cdda1792384b28744ab2470c6b0b35879ac29661eb30ad9822cc2fe614f3145c9be0a9c4741090e3f5d88e6cca26610ab5978a429661ecb2a115a88ef27a28b9045985acc29661eb30f65831ac2c16155d04ae9508e119215930a8e94dc2f047148d17fb5608e2fc226032411dd494443170238ec29d322a047303105dc5808e8db251c305ae8520c3a061f030f1f8755c2cbe153f05fb82c7c2ece1fdf0bef824f43c8a54bca1e1d8e0c2b4a1f550b328259418ca17a52061855748d8646d90f0e8593ccd8651c38e9f8723c18be1e37048b87ffc17fe0bdf371287afacd871483061f51b0e2efe164f0f078279c3d3e1e45061f85b5c11be14ff047f82dfcb1854cc384cd8766c2b360b9b0b3d82eeccd5958c38bf7875bcc1867aacb861c232439924864b061cc9e4c15940c38eae831ac2cd61e6b0a5987acc2b660c0b0425828ac2e56156b0b7587fac2c460a230ffe874f49a861cdd04815350e3aba6543056e8240aca870c010eae82d743dba097d0abe9ee0c187e177f2a2183064394e08970f7b82c3c3cee2b6306078f0a43c8a1f2d055d87aec3d360b9b041d8236c4432240904d88846416ed544384f385b5c2c9e1e45047f87a7c11be0b7f0bf7875bc2b7e46ad1a5287cfadf070801046490c64d93208b13a8c82f22f70708c939c18727490ca0bc8b9c1c5b3463ea0b0cb1c1df6748e7a5c7d061f8783cf2061ffd0b118208c130a158505c285e14cd0614a70f8b82bdc13ee150f0b878223c94fa6e250fc185fdacd074c832d41935f4f0f95a838e9a8559c3cae091f0e6f85b7c13be0b8f37128a9a43cbd4c8384008757418d6166b0a5987acc3ae60a2b0b9585fcc14927a7d2181874d42e6a) (ReplayFast.packedGroup 6 0x1d8ebecdc54e4e336159f0fcf872dc99e60c5f05729d4949336699b8bf082c7a933761ed104e5c66e3aba551b0aae82074143a64eb278d97c243bd614b3045987a2c2ad645e10e3c87b742b4a1e5505bf9326cd95a599926799ebaa9937701b26799e62c3f4a09b70adb87cdc116e4aa5054c82ee42ab215d91e0885cdabe3761ed378dd208c4ac14f1b85ae8764c15061e8304a9872fc2f7e15510b9685534140e16070f4d8566c2d36083b0fad9b0649311551b8eae831ac2cd61e6b3039852cc3d6615b304598302c3956156b0bf987fac3dba1e230b11911242cfa17430ac185dfcf03609ff0a5f877fc177e1eaf237c855442e5a1e310b1f85f84c3da16b0bc0dd8bacfdd64deb24f99c06ed7d66feb0b9f85f7c29065feb8a769ff8adfd767eb04bf854fc290652bcb3f5d87b49046752512b08b272d7d71fff0f5f851fc3a7e15512a5e85cb4bed623613e0e537ae16ba1dd5057287ffc3d7e0baf0a3f855443c6254bd3b4a824f43d3217f8bf75c2e84d95a7aeb0ad2830d415ca1db92c8498372f5d74e892d75c5f84d832153f2c31972643a7d62eb8e3b826dc14ee15b705729208ca97a28c73014593ae2b265ae33e605e3ae2b12160f24755a3ae2dda48e4a475dfcb4ecd570eb8aa9826742e3a0a2d04fa82d32bed76ba313015bdae29921d93056a87c54112a0b290aa987a743a656b6b860085a6c14f61e410eec85a1286d71fbb043d87a6c2b361d870b5d8a31c28f1656b86008532418e20a710bab85a5c11ae09970af4859149832315f04a45b9ae12fe1ced0a9f5d9ae2dae09e73e35599ae2eb608db0e6d87a6c17360c5b0ec382f1c138e28c72a385f1ae3d3e0b7f3a355b1ae2bd2164524965d1ae11be606aaa35c56c43eb6159b0b03825343c9a1583040e8d3b43c45606b8f0793a24ef9669b3060082d74d4561ce50f229f8aca3560bcf0ab7859fc2e7e0a990af489e4478520bb9057e8c51c6b02157f242987e94f8960bef04df89904913a1e40a8d5c57a44f2246ab0ae78233c10121f493e2582f6c87da1dcea355c300481561cbf0f379792c10120b15054c87afc3e920bb9242987e942bb61ddb0af787a6c2b3626410aec85a6c3b76087b0f3c89cc2815715513995820242ede5e4b0a779214c3f4a17af3e25825bc2e5a5fcb27165ccae180214c90fa48576c3bb60bdb0f4d8566c1736169b041d8296c2a7608db300a872c416521fd10f2085a6486a97e2b85ae8764c2e4614a30b17825fc11de15e904048e81ce8316a2ba61585afc2c5e097f04778591411ca08093184854fa9857164f39d99bf2c2efe69cb3815820fc2e7e41f30abf5c0aeff961ebf0f37905942fbd7fcbb739830fabf971631162f5bf2e2dca08e50a775df2ef3167c4b34d990f2c2b4a16e528c5855fc3c5e1ebf0fff9502287977ecb0a9c821942efe65cb0a9f9cf4c2d7d65cbb4e59c72c107e6e730b9f5a72e139e6e730ae75c72e89621ebf059f9a0042fbd7ecb85ae8764cb89658cb0f2291d2c15061e830617859fc397e17bf0af4855442e5a25610fad8236c2b360b9b0b0382f6c129a154d053687d22b1970c010a6482a3c109e0a4f062785cb42bd2164519409add460421f5b38a58236a8e971e4521a582f3c2e7e157f04df857a4c3da2560a1a5c300429925e4b0f1787afc28fe15e9244e895842e5a1f5b046d9add4e297159b05cd854ec17b660152f525792e180214c916e3993cc2bd256b1129785d243e9228c70ff885e1c3c820b9b0a448931af897404b0ac95712e16ba15930ec985c8c3e460b4f0b5f858bc3ffe097f24b287914bf16087f2025d81ccb5c66860afc5c53244ac2172d0bad87d6c11b66b750f4d8566c1736153b05ed8271cc02a17490fa482a4c16521ff10aea855a4db21658ba8459f22cbd15798b85329214ab317156f0f37825bc9b4a4108a8c5c56942dca1ce5242985d3abd1708c90ac98234c3c460beb0ff58206c68ba0ab30ad982ecc12e61e6b0e7997694a0157c8b846487324e9156c8b8ef587dac73f1748b9d7c852cc8b11648b855d826ec3d361f9b0b4d820ec2fb65764a845c557469da0c6b0535859ac3cd6096b30398788c2c4614b3055987acc2b660bb30459875cc18161e4b0fa58732c2ad61eeb04b985bcc2a161f0b0ba582a2c299614f305e59a4b4bbe644493b055f82e100217310458830842fa1760b8400823243aba159305c98760c16a614d30a6182df43afa7a49300582f24a01608d1063485ea415021cd539f9876942a8a1ec505a09c922a01751f304005802e100208c90e6487aa411220a81044c94fccd7e61cd504e28a3e43b296bf38f2a90fcce7e70945194d54fce10020a2125ac50fce9c327df38ed285512bbe708010464917cc150216f10f94893e28be70801050087d04dde61730a4f9c72b48de571f3850e8d3b2a3e71731277687cc283e71645339a5fbce1742472d2ccc5bbce10020a8105e8875043e8208b0a379c28742aba34ed05358788c15661fcb04d59322285e716231cfc9c362b9e70c1d20798557299e7096524295d3ce2ad61feb2224593ce2bb67eed28325e3cecce61e22ac79c764c3df217f90a9a879e43c86243ca079c79ac2b661feb150e5bdce2aba34ed0635852cc2ad64448a3b9c2d443aa20908adb9c2d743b2609830e5f85efc135e155112b0878c42eb676950f4d877e414f60ad537fa5e5ce180214c90ad88c0842eb61e410f4d857c4614d7e7386009aecc16b96e73845685dfca4e672730be7599ced25a1622a339c2f3cf58256b1239a929ce29122b48b939c5914b2695273b3d99b1cce8e60a8f284a8293ad8e7157f284a878bae8e71e653ce99cecac8e71dfb153c9714af0e7159b1db88790414b60bbd0b2899f02c0e70c6b0f35852cc2b66156b0ff58e7e2ef6708db151082832cf6716ad23d9dccd42c9e73b30a7f5aece177a4bb38ee087962e7671e65242954ece3c06177f2ad9830fcbb6708ad0be785914b26a14feaad9c54fc2c5e1fff0456859146c7169b385f0830fa936717690aaa85d5411aa)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1e9b05cd87e6c42f2083b046d85f6c15623ed905945099e16da5cf2be33c523481e656872dd35319e8f4e7ef2ba33c20043bd617eb0a5987acc11660a8b38045219e2b361546b833c20047af26da535135019ebf4e0b5cbfd3c30843cd15fa785de876f43f814fa7add3830faef4f6a27046c9189acf4f1cc30e9951e9e1742472d3e9456e9ead8e53a705d091cb48b3153a78f078279ce04e08ff3ad35769e3c4657f115f2877aaeb4f08010eae9629c2d6e1d3720a391cb42c8a0c45059b85cdc7af239c106219449c132a1deb05f5852cc1566084b0515855ac2a56149b0b869317415020c210b1082c143c3a17430f46854543dba1cbd05695629e180214c905ae857a42dae69270a5a872d42d6a1d5f0baf878343e5a1efb04fd877ec3d36159b0fcd820ec390e17db3293820d42c8a1f490f6782fc444465126b293c53245142668504d48c4a2d24f64270e3f9d09cd009512784648b1a473820c4305e4877ac123a15910a599ee54efe14627adca82464419e7226b513d6e5412321cb8b913c200473820c43048c8285453120beb0aa0884a2e84f0c010f9695e4ac84f08350b6b871fcc8e668052413c7cb4b3c5702786008532418ae151f0fcf830a43c521cb70a4f82a7c2bd21f2d2cf187bec13f615fb0efd87a6c2b360b9b0fcd85a6c3db61d5b046d85f6cc38e08350b2287d243fe21e410ba8830c4156161c78600960243c8234a110d08552416ca0988ab63c3004454a44c70b338315c3dee151f0fcf872dc293e0a9f0e72879142bd21f2d2c048868458f259e2a263c300416ba5347060c8729c112e15370607873943c8a15e90f968f0a415761ebb04dd87a6c17361f9b041d8236c2fb62bc0a9a3c279cc28d6347841d828ec417a1e9b05cd87cec15761efb0ecd85e1c28f208790f0698e9414ea167504ac5851e3c8a4e46a0a3c30043a2e15b73af1876da9c8f08df05db873942bd216d73ed29a012b48f0b5d0b1e828dc38ee087f3123c7914bdc542478ac49041c3ada1f6d0bb694c1c2a7208ff0a648764ccd0e56870bbf9c21cdf0e0bed0bf391b64734a6722b7c3c30fcb30e1667062b8547c3e3e0c5f054f82b9429061e450bf0950e43df60bfb0f4d8316c2d361d870add96c1c5d4e588705675661edd0e6d350f1b8245c17be1ebf3712879142fc24de2b743c520c7a267fe33ccc55a1e291a3c46b343c2dfc2efe1e0f0a7f82b9413ce1e9f3361830fc11be39a50b6b9e6642b7e2c270f229e812c90f14c90ad89af144b69588785978e1a4624e6aa2b843c2fdc391e0a0f15b18520c3c8a77e2b783c22cc3b6614b305d99b22ace0f0a452d8351c1e3b0e15bb2d83c300416ba08793a7c851e2a60f6d070b2758c1e10a208b0a183c79cc2ee6500aae83cb92c11656d07ab31859948b265ba30a5987acc3b660c6b0ef58582c10d60bb32dac5841e53b21dcaa083d781cfc0f40f315345781e99e66f7b1cec8b1a42aba095d040e85dfc81f650fb0a9c85b5c3c8a4407236c9901cc00e1483062f8723c17be41fab203d10942ecd440784f382dfcc00e17e13ffd87bdc2a3e51fab003c597c17ee51fabffdc300416ba43fb28fd852d4396a095f0eaf85cb42c1a15fb334282e6c13d20951162850fee18020b5d060c828643fee1c8f060785ee42e5a15bb062d82fec76720a1d0507547ee16fe1e9f20fdd4bec3a7e153f0bef87f7c15ca54bd14638e694913a4aa53dec827bc2f4a45e0a97dc5f84f1f61fff0f5f851fc913a54bd25529127429de0c6522f05e3ee290608ff050e8754cc15a68e2a87ddc0ec2c9d60fbac928c88281f708c90e4e908ec17916f7b8bbf9cdecd6f6703b0b5382a3c392e1e77359d5adee2a721e4522bd5cdee18020b5d0a5a872d4156a1d6704ab8547c15be095f32dd87b3a8af717cf060082d7494f60c19050c858643fee0bf70e478ad8cd7460ae50aa887ee442c61ebb0bea82e6c11b62c08a53dc5324b77615290e94828dc2eae1e3714d28755ca84a0ae50aa8822b48f7671f3269d8788c2c4608d733dd8265c2e8627390eae831ac29661d831f0459eee79466f68a3ddd7fac39ad7bbba47582cdab7770c0105ae9baec296a1cb5055a8759c13ee151f056f8257ccb7648eb0b5b596ee99e60bdf0b2f859142aa208ad2f5d8b9942906160d33ec951aabd77703b0bc75baee180214c9359d854443a2217110a538205c2c2e08e72d9d933cc122e16450bb3932ece07616a6a65dc54e415ca0b5d221285f84115a16b10bad8236c4c7a1e9b05cd8241c3d7615fb043c8ece413fa0bfd0b73830b49a761ce6ad9dd23ac2e4d6b3b8b229e3ac2c1e4d5b0a9e98b6c99e64e893a9d5b4ee481214aea69dd81cc4e71753badad85dfc8c761f9f0f8f8527c18be0b1f054f82cb429da1551371d9c0ec3b1d6e3b85728520c2fc234bd2e3190f228c7714c90ec995f6cd0761539261d82fb48db26722a11dc2324399217293e629c30a987759911a76982b4c04608ff27ae856948bc1683bb81d8253cffb5703bab31852cc18d64a630aae5ff6e3f1e174f052782d3cddda084eabedc2e848e5a6cad0bbf93b6c2e9e0c4f0fc782d3c109e094f1a7b823843dc2169b0ecd8216c3d360b9b062d85d6c3e761fbb051d82eec108e22192bce8c88429ca7868a76dd5b6c2fc2163eab6dc760c3c461deb3ece852cc2b4a08b32d755cb6e18d6218f2c9158b6e396e1fb70e3b821dc136e4b5b0a9c9666416ba575b24299e62cf8961fa50ad287cdc2b6e08b7054c952f4954a093d0fec82ee2aeb70a770572987b4d6b65b5bad7196642d6b76f1b0adb52d6e3a6e741539d982e8414ee6d5b0f5b5756e9d12658ab6addc1a4ce694d5b8eae82d74f8967d9b22c4852cc1166156b0f6e859f4c7367ba30fdb871dc10ee09b70adb874dce82a73b305d0829dc3d6e5925339a82cb42aa2093d19109d2b410ea509d38f989584a8d61e230b1185d6c11b6692d0ea18754c3d360b9b0b9b8947429760a7b05e39a6542bf63231042a858342d0a14f505e6878e42bc66ed0b1cdc72dcb746) (ReplayFast.packedGroup 6 0x61070f07963dce69e16ad2d3b85dfc187e0c0105ae8270cd99e14b5055a82f74bece095f30878254413f6159b0b0387d1c129a1e4d0b8e8550ab99f0951184e5b33e3e7e09510456823fcb19e3869399a9c7cab19f0c01345b938d43e9217490558857c439421e410b4d8216c3d360c5b0f7d8211c6442090d18e08d1f4ab89734f861f9883c291a568706218e7043bd60beb0a5982acc1456152b0b8699a3c38fe0bf10fa48576c3bb60bdb0bed87f6c3d36159b05cd87e6c18b6169b0b838761c14b608bb0e438236c3bf60b470ee39843cdb1e4fa734279113c46c2578ea227c532416ba790f0ec95a13e16ba1d9304e1878d43c8a578f0b9187c8c3bba1fdd05498720aaf1f78310b2787994d71e1f2d28125ae3e10020c0123969317415020aad041099c5c3c816d8f85ae8764c13860c3d0b4187a0c2bba17dd0bdf87cb49b2e0c510b3a856c43f82150d0f228a8a439060aad320459a3e16ba1d932047828f42d061e830bdf859fc3e5a0bf10fa48576c3bb60bdb0f4d8566c1736169b26cb8296c11b60c513b07856c43c8a154ea047c532416ba1d9327d3871fc17e21f490aed8776c17b617db0f4d8566c17361f9b0b4d8761c14b61c87046d877ecc21e4e0f0f2288d84f21f172304519b39c12da1f2d0ad4856c2c21f0c0105ae852d4396a5f6705065383e2c9e760f8400830048e5a4c5d05409d19c10421e190f2083144eaa9620f8bbf93fdc3e7e095104569a7dc12fe175f2ffb82abc188a15b11aaf8f1bc9c6a79730abf820c458be7166affbc2654dfef15150e6a53fdecbee173f04af85afc17e247350fa487afc2bb60a650f3287e943d361e6f0427857bc3b0e1e4511b09a172cbef095104569abdc83ee69f785f882c746abe1f4905ea8be7283ef097f0baf855fc14ca1e650fd2855bc149e0bef0f229b894d0b96af7aa7b825fc2ebe4e35345b856c43e921e450ef88293c10ca156eaa7bc2fc4163a305d05ea8d57ab1ef15a5041a8775439ca16e5047282d94eeee09ef0b3782854570d7777a9bb822b412a26ab70ad89c59c3eb60bf1058e94b22a6ef5d770af7879bcfcce6ab6aebbd5a1c188639c10ef582fac29660ab30f25828ac2a56170d0b27820048e5a4c5d05409d19ce0ce16210e8c9bf2c2f5e09450b4a89d42b4ef568706218e704183a5cf30ef595d9c17d57c778f07961dab8ef1deb05f5852cc15661e8b0bc5911de14f27022bc3bc31144811587784f39a1de2dae57b6a43bc7ed4a872156d11b0960c280ef0b5d35328c8c4121a31c1305887a4aaf6f0b7f21db59ede2c8a2c090aa887d6c6d7a1e4ca5dbcbf44120d73b786009602458f2090ca1dbd36dc187d7db785e982672bb6f0a890e4499fd29b6f08df0ec9857a4f9ce43970a4685dfc896e15a50e7285b9411ca0b65235b923accd6e73350f29942542c5d66b78f4f9b9ca8d6f6ab70eb79f99c2fdd6ab7b7e585d3c2c3e0a15048c9a89c10861d590f1189c443bd60a790a5987a2a896f5dd7047f87a7cbe6d68b78aed85f6c3d361f9b0b4d8761c3bf66a34af9bc300429920b5d261b970dc3f6a64732a1c828349b4a1cfd37398edc473b20bbd04de908dcf46e15db0eed82f6c3d36159b05cd85a6c10760b3b0bfd8581c11b61e41059488284111a16a104d087b542c9a22dd05b45e8de18021749129c8268413361ef50acd85bea846f16510ff88e602b86f73353e25856fa986f0801271a98f5cf7ae09410b2882ac42b621f510f2283114dce63d790540856fc2c9e16af23968e1a411861e21117c5ef5e180214c9187c9535c3c823de1351a58f5e8e6a41012539925c2bbaf08ff28eb5b75e18021fb532398283429ea25390f208776c3fe2159b0e43855b2a3af1e9f06009de5cdce62c693dab938d4c2ca48d7187c9535c3c8214f504869a99464421d870bc387a6c17360adb0aed828ec8b520908aa6bc5a6cceca1e9b3c6bc2b6c2bb609090fa45235e29921651063a82ac42c620b29041d828ec3d360b9b0f7d85e1c6442150cbdabc2d748f661fb5323990424141a08f50a7a8edc4e7ce15bd0f1a87b5417aa79570b2895e5af2af0c010464853243b261e4133fa85a6c13361d9b0bcd82ea42c621e9b0acd82e6c3f360bc90bad8576c290e0c2705638789c3f8e0887048a82ac42e921f49296c82ab43e2215690e44825c42aa6166d0bf1820743a661ea90ea18542c66221622bbcbdb894c48d579785ae991cc3fe24109050687d249b4a08f514c082ef476e143978f9f95a1ce9ce177f32cb5365e1802169b04838e462cb2f08ff34cb5165e2d3630210f4d9ce52d32f1e9f060085324b62e15a5041a85b5439ca16e5047282d94cd0a4f89399a8593c3ade17ef23969de9c2f9e49f50b18826c42eb61f5b046d87a6c2b360b9b0b4d8796c2ff609070b838761c390e1d470f8682ab4ce2e6d910f20855a429ea64e6b38bc7fc42cea58310ab656c5ef02e59173ed2879142c8a0c450a7f8593c2f9e16af287491cb43ade0865351385d648c4d591786009985c2d0214f50618853fc811a32212e868761c15621e9b0aad85d42cc2f0c010a64853fcd4ca32210ec385e1c108e1e9b05cd8316c2eb60a3b042d82ca43c82163104e082ac2f02f14c904099099c9f127c67399a93694c8e6164f23969879ce7ce16450be79449c175267f5059487fc44a32083ab9f3c300416ba3b911810879043fe216750fa4828342bb61ddb047a87a6c2b36093d0b838721c2b7a4dc0b0f3c200416ba08210a7a830c4b2ce0a0d0aa085d0414ea5da71db88310c15fa17cf19a48591429127d74be73c22b43e5a74e6b673c5afcad0e087eba73c7cfc81e66804b273c200410420c31188c9659c3b421d4305a0855642c4628690e5c57d9e115a1f2d04af95a1c3abd57678a5982acc1456152b0a4d854542e1a3faab9b3c5944cf8a15b0b1b3c7bec2bf61e9b05cd85a6c107608db32435559e115a0c750b289e59eef6615b0acb3c20041502305104b05c59e90a60b6d05f7855bcfccf084327985799e29921efb0afd877ec61f2))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x166f04f78597cc5fe176d041f82c74ddfe15b10fad8566c2a7608bb043d876a444520c090fde87962ddff0c0105ae87b04952a0c312e609da543eb622290acd87ef411761e58b17fc20041802557f041f82c74befe0ba10f6087ae4952a148b0b4582084296615b3045987fcc150217710b2457dfe2b621f5b0acd854ec1176416f0ed482274fce65a9eb5bfc75b411264dbf0f0c921fc2f9e1e5130bf859bc13de60ad2abfc2324edbe08f118699687411660bc90a5982c2477e9617f8adf939fcc1597e7f8f2c824f42f8267eca73fc300416ba76df0f5c82e842b62175b0fad8236c3d36159b05cd8761c1176087b0afd888a43f7a1e590ac085f042c1a08f5047f824f290ff0c0104bc9acfc2fbe407f8fef859bc13de095127cf822bc485a439d0bad87d6c3d36159b0a5d829ec11766c5f0542831642d8616810f1c536fe119215bf3f9f85564dd7e5ebf359f859bc13de09191034938942d2a75090a4557afec57e72beb75fc30043ca27e551a68982fc3f76439d0a5087a6c29761638b95fc273c29da0bceb15fc2324edbe16b905d08e6e4116616b30a5987acc3be6160b05e4982fc299e08cf058498972c17f1e511a68856c2fe7f763f359f85f7c2cde09ef04a893e7c115e6c5f204a90e72d67f08c90a76904fc737208b30b59826cc29661eb30ad9877cc16961ecb0b058752c1792713f36d7875bae27f156f05f785a5492bd413faf1f9db7cc1595e3f8b5c87ae412325554bb1fc7cfc12a260ad3b6f970fc139e09ef0f7c8d344ed2a15b139ef890b2f87f1d590b5c570fee87e15b11a6885f3ae87f0ba10b5c85f3c887f1ef91a6887eec873a1e9b0b4d8d3dc3e5e1d590f775ff7e2e5a3408afefc54b454396fdfa3ef9717a9fbf1d59296f5df7e2eda7ded3b6f98f7a8fbf14c90fdd9da54d7bf1e9b0b188c29ae7bf1d5905d085ae2c7bf151536ef50f7e188a4adf17e889022dbbf08013cef8e6e461a616b90a8c8d2baf3bf1d5d0459876cc29660bb3044d87dac83bf0a1d04218308c15a61743128d5db7e2916168b0a59856cc11660c0b0ff9917b295bf14c9041d8e8c2a5bf0c0b05058582c29660ab30f598522c1196154b04a29637a89bf1e4b0fa593e72b1bf08010b5c88b3c164a0a212cb35837e3d9609cb0ae5852cc15661eb3045987a2c3c96178b0ba582a2c86bd6b5f8a648764c10760bc73f9882ca286bf0801048c872e4419e1eb90540875042a8261af0ebc855143ab20a78a4afc20042b260919050a873543d9609cb0ae5852cc15661eb3045985e2c2e960a8b0f5c8833c15021d410aa08271416a608f8ae2fc55443df16c5f8f189d76298bf0b1d0b365d17e17421f11322fc2464142a1eb90a45882a43915485f8a64855449832175b1a6887a6c2f923e10b7cfc58c4b9814f9f854a8756440d1579f8f1a9f6bacf3f15e90b7282f848b2e6dd6b5cfceca42cca58bd0fb598e7e571239b8a1cfd2edc18597d9f8af485b94ad622c272cf45d67e85e6095caacfc2e142c9d659f8bad8b944dedd799fb6b787b8469ee169b0bcd8216cef3a1e9b0fcd8316c29ca0adb0f7d8521c110e0847055692dbab53f0b5d350f820d4186a0a350b6a8775429ca592512b085d6c3eb608db0f4d8566c1736083b057d8241c2e0e0bc70b6d8721c144e09c7055690c7c8e3e461f0afe8524a8e3f0c0105ae824f42dea1e6304ba987bc2d024818a18fc532416ba1d93388f824f43cc652d930f78524c2aa60b1d0519979e41651711f85ae8764c8c3e14930b7e8278c3f9a155328ca874743f1a166ca30fc764c14c61f1332915a87e16ba1d931613913bc2c6a1e350f6a831142c8a08af04e79abbc2d8e1ec704e387a6c2b360b9b041d8241c2e0e1d8705e38589c390e08db0556907bcc3de093d3af798fbc2cda0a630aa98278ccf4d63ef8600855d43c820c31055882134105975ef860082d742bfa0af50f7e87904dda21d330aba8298cd5b161ef84ba8b58a83df0c010a6482c7416521631055898b642ca20c4d0f208268410596aef85ae8764c13261e930ab18298c3cc6166f050a953bcae1209eeaa77c7564152a2808a277c2d74b24a6f6f194096d24126a083b0f1d87a6c18b616c714d75bdbe16ba175b046d8736c3d360b9b062d82f1c138e39aea5b7c2d743f6a4e79047a824f43cc6481916b15b5be904e1efb0efd87a6c3f36083b05e38571c443232313a13820d4c2df5daf04c9505be1192172904a882c74d8de1da90b4a825c4b43a0bc8bd37d559ce76d5a6f84649b1bc3f520bc90b05968743d661d890b599f192d8df53af29b697ebae8df7fe30b27551be3966098b04a58e6e414f215450fbc92db2e0df159306358546c2cba1753205657ebe2b2615cb0b3590462ef5f08010579877cc3d960a490624873543a821e1504f854ebe2b261ecb063590462fb5f30fd0a49576be14c64fe2b6d7c23c4142a61af1a6c83122cb5f0bad0ed6825c439463b86b4d7c2bb4c6d232eeb8d7c22b44bb151af99108d80ac35f09190e62506be984a0c00bf57c210cbd5f15150fbc5babe152a23c6a757c5cb4701176af8464859a4788966af8a6492abcc55e0a292c3b87eda955f14c90614961dc396d62afba5782eda855f08c92ffb82f22b95f552304005b2be122a161d0f545d2be299215e9343b85f242e525dcf389785dfc91d6572f041a873942dca562f2de7858bc896a16beab97df39c9a5e733505f887d242bb60bdb0f4d82e6c2d36083b046d85f3cda5f16453243534be2f9e16450f288b7642b62175b0f4d8761c925f08ff19105c4be291a5a2f0b56973cc2efe74e7399a823fc811a17ceab17c20d439ca16e50fff96f3ab45f67cf3e739d39cd85e0c2f0b22879442b6242d120965b0bec05e502f0b2287944811a15b104bf8236c17e20b9b05ed87d22a05f162f2339580beff9e16450be75ff3e604263cf047f85f3c6dc26b75324359f3e106a1ce50b729cf3ab79f4bcf373987cfa979f148d39e7dd39cf9ce63cfa7c49ccd493ea17ceaee7c232412f239d916348f5e41792) (ReplayFast.packedGroup 6 0xab50aef85e04107a095f0aa8b45843d6215b121ce87d4417429ba10f977458629921d930bad87d6c3d36159b041d876ec178e16070594879e43c9a1e310b8e92c05acc31ec30aa9659874cc21f3ef330c2384cfe9a661dd308ca0498324ead1a7b6e987d74239b90459852cc3d965592e530c25fced8a14ed262f6c98611920bc90eb885855a8c2d6a1058c85c64609216b90a458722c29660ab31d7c825cc2a166a94ea30ce6e42cc208b30a59879cc121617917bd06e1861192153f0bef859bc13de165f5810aca8412f215515bd08e6e42cc208b30a59879cc12161ecb0bc89564c17921d710b0abde862a3a1ea8dbd0c23258b42172905e485a541612eba10f5887d44485a9ba1ef409f0fbd743175b0f4d876ec3cf21ff96ad087ae429160a8b0b45b7a0429661eb30ad9875cc3e9615cb0ff982f4439aa1f890fac95263ab430b190b8c8c1243c2a2808e2d0c232429920b5d0ec991f7d5542175b0f4d820ec3b761d8705e382ca43cf20ba905e4875c42c2ad6a10f0c85fe42c861e43049e8554c2d861e9d04f19bb43ad431eb90e4582a2c2d160ab30f59856cc2e9615cb0ff995b643989aaa18a6487ac49832163112886ca862cf209cf0edd824649f3ec2410f4d875c42eb6c0a105d08ca03d943be417e90854fc2fbe1fdf0b37827bc2cbe9f2104e7824649f3ec2410457875c581420ba11cdc8ca041166175b0a5987a6c29164adf0aac93893814308010f5c9917c2916e5c10b4567c8618020b5d0aa89bf7c8fbe1df90fde8790db6421ec1254a87964186208bb309697303b64314c90ec98ca04d6ea175b059487a6c2c620a7b05e3be2042aa608af0f6182a13fa43e3c104bc856fc16bab5217310823bc14dea5210f376d48616ba1eef050f857bd4a43155137ef91f7c3bf215830fdebc48411c21ee17c009be7ccfe9f1218a6482d74cd0a6b752c92964d4ffbe0b291910824f43ada175b0b18823d4f3da1e9b0b068750c120e1f8d06167988618020b5d5fe099a156042ca210a5a872d4141a08930b0672886119214c935ba82ca4175216317c4082f2413621d710b0a85d6c3d36169b0a5d8761d16821d6d6c108e6e42cc208b30a59879cc121617910f54858746859d8218f9f85924dfbe1ff30f0c856cde043168b0f5c6c0861816160b0a5987acc291616b318698e6e4b869bfc18600823843dc29bc133fa879042c62169b04cd87a6c2b36175b0e5d859ecb982dbc17c40852bbb783f4c13aec66f0629920b5d05ee8257cdfbe1e597c0087cecd7be5cc0f1e0c2005c9820ba1047087b8533821ecf053787bbcbc7e4f9f61208522c2d16645f0eb8b9706296615b30f48822cc3fe60a810b8487e2333830c01046499fd43c820ba90b4d8266c3d36159b0bad872ec2cf6bcc12f1f8522c39160a8b0b45852cc15661eb30ad98302c2a16174b0ae587fcc17926719048a873556582096f0ef7824643ae21cc50b1287e2365831631466087ac43e221ea90eb885ebca9de092ede60c533c119e1dcf0b18a3305f1021f4ec660d330de9830a850b61878e3a9831d6d209f85f3bc9830c0105aea9505e18214b50e5a8757c3d9e0a6f334293e7d7a820a0cf860efd050182c34161208573c2c5ec6410ee7603063ada6b3f0be76fd062f9e09152a77af5050e820b3f043f872bc9c6a15b104d8859441462083133fa61d06cd0aeb410f4d85d6c65026d3af5a0c5a6c29761d8745a0c23fcc01a6a35047a853d4295e1e3921ef70d0611de1e6f6320825bb7a831d6d209f8e6e4116616b30a5987acc1716158b053c8210c630e1d6ed2a0c7bbc143e17af0ef7857bc299e66852c929227412323221351a89b643ada0bef3b6f9df7c9c4a152f0aac90f7b7c8314c90be485ca4d6feaf017a40aea05ef0286410f778287c3bde15ef6320d38d465018641d820856c42eb608db0f4d82e6c2d361d870afda890584821ecf0ae7858bcd469a2418537a210384830801050a824649f3ea4412f1f9917c29161c8b6f40852cc15661d7304b98f14417a1a4419cdc85984116616b30a5987acc3ce60b8b0ac582e444e51884184779a8d43cddb04186008254418a216bf0ae7879bc167e095f27cf852bc3c6224093e8685d6c29ea3478fbc0c2e8411c2bb810f88825442b9e15ef0f3793e7cc8bdbb81c9c08757c3bde1dcf1a7b978fc2d36de810f4d87d44861993818464be6043dde17af0a678d3dc142a5e3f0b4d8522c15161e9b0a5987acc2eb60c0b0ae590e7417921cd504ca854bbf3030b5d48c085d6c3d36169b0a5d829ec69ee083d6340878e4d8bd91818f5890e743ea2de812f1f85ae43ab21f4eef40c23242916168b0a59856cc18160b0b0ff982f2588020b0905ce829238d031ecf053793e7c3e5dba81860082d743ca27e55305f87eec38f60ba10f4d8316c2d361e071a7b852d4156a1d5f04af87934887e0b1d0b5c85d7cf33276defa40c54fc2fbe1fdf0b37827bc2cbe09515c40be2063c2a54eedc40c2d743b2608af121690e742eb61f5b0f4d8566c14f61d8705e38289c150a16c30f61824f42aa60c630b8e9d7935e030c010f0cba4052e0217df203f8273b2e03830155809733c136215cf0af7879bc167e1e317580d3e7c295dab0185ae87d6c11b6159b05cd822ec2bf60a590b81871f42a19830186008232417421ec10f5c8316429160a8b0f9d852cc3d661e9b06058572c2d360bc91a7b87b3c14de1eef0b4a88f1bd20308c90f289cffd8402ee0105d087ae42916168b0a59856cc18161ff305e4b7806149208692d377b80618020b5d0ad885d6c3eb608db0f4d8566c17361d87045d821ec390e15fb111487ef43cb215810ee085f042a1a3221047798284143e557f04bf70806173ab00106008232417421ec10f5c8522c29660c0b058582f25f0021eb10fa885fbd880316950584879a3f0030b5d0bad87d6c3d36159b0b4d822ec69ee0bdd0f2c6c00618020b5d0ad885d6c3eb608db0f4d8566c17361d87045d821ec2bf622290fde879642b0217c1249785432e7ff0b5d0a9f85f7c3fbe)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x151504a28544db16234cf0f6e85df4459dd8b18400875742eba3c5d2c6f87d643a7209610ba087af321630801228185275de6216010a80a1cc412c21515365c7bcc6568e4c670b949f1ddee631eb70b938745c396e1fb70a9b85add93a187318ed88749c2e2e1f970b2b8275c16ae14d70aab8545ca12a0a96e998e34c5aa6208c90ee4bbf442ee61cf30a5982ecc2f56156b040d8b7e4ec498d31ea98bbf444d729530ea98c2b5dca619531c4988788bca637b2d2f6098364557185318eae85eac2ad61edd1cfc875f48ac258610a89624c63aba1593046982d4c3b061e5d0635859ac3cd614b30f59856cc2ad60b1b0ff587b7457621512fb18d3174684db6318b8689bac46c99631d318b98c63c06164ed318c20043aba15934fe8a20c43caa1d5504b287e943cca0a6505538525c3a6eb1d124758a1e42aba45897e18c52cc3d16084b0b0d8e1a417d617eb055987acc3e16178b058d82e4c2ea608d32bc48244c14f21ee30fbc89c442eba08c10a4c620c62b2680310aae9c1842b26156b0ba98d6a4889180318635879ac296615b33a7967f462f261592f7e8c200411920a110b0885cc3efa3664913306df46b95e16b8ebe8c2324f6420bc8f3e8c30043e9236790aed85f6c18ea1e9b0fcd85a6c3bf61e410a7a82433e7a31ced323987d246cf2090d0aed87a6c2d361d87060082d742cea0a750f20873d412798dd1eae88c9a3eba31d8505c282a3baba30c0b0a59877acbfbda5d186008764c2b3a1e4126cb830c429ea082d0f198267393a348530eb698abbe3a308f504866c7462a5a4f88e8e8c5d6c2af64dd912b068746180214c92b1288d84167e1d870bc38211c3d360b9b062d85d6c1476085b04d8856c418621631179861b4618023ad105ae6eb4639da64730fa49678c76c215dae568c74642f061cb906118201416f192d1955c91cb3c5a341df0eae68b463aba17430b02828143dba1d1905bc884243971acd1854a87565f1a214b30f2587d2c128a58df054587acc2b966ff6fc68c7b2cdfedb8d18ec98754c108615530611b23462bc61d430e997c34629920b2935af87e543c862deed068c764c3e2a153505ca85e543cf215530f21888a35ea3082563a8854b4848e4c6773a8a5d46cd5e0c3ef3a8c75b4b9e64188e3a8ead44187edb510496856fbb6a342472633bad46ed1262aed5a8c5d3552a21f3ec5a8c300416ba09b10bad8236c3d360b9b0a5d876ec14f61d870e6382f1c2bf609c70b3c85214150a32211918b6f04147215a10f61824f43fc6160d043e8724b32a30be10b769023352a30b5d0ec985cb5c72217230f918228c3fba153f57b0a3e4412f215517c28871dde22255b30b7698c244ac2679f20e287d6c11b6097f0f4d8566c17360a7b045d821ec17b609c73f3985d24152615d50fea87be42ff21e790ac1878c548a21d430611877ac3fd614b30ad98772ccb2616550b4a8ebe42f4633fcd228c30042d0a1ea125807e146119242475810ac98417521cc90b4a82c25792214c912b09add43eb60b290acd87c5410f61c874b309f95594c21e190bb6955fb1f23162f0b3c824649f3e8c110ed7872543c62b0e10bad87a6c14f614850aac872e429161c8b0a5982acc3d16178b708878e47fa2242475810a2a45532209cf595082464142a4f9f6120890b4115e17290eb8ac385ad42175b1cdc87a6c11663e110a5985565d323148b0e5c6a6477d222561271ab5304737208b30b59852cc3d660b8b0ac5b84442f9dbe9185d08d3dcf86ad4c1042d8522c3916168b062d852cc156615b30423822cc3d16178b0ff98c885c2222c275930890e4179d8a918464825e42aa2b26105d4873242d2a0b096448ad24579230ba11a7b9f0d5bd02169b0fa887a6c2eb65cc0da48c5324b24a256131b39add464421f5b05948566c3e2a08bb043da598545c1c8918a64bdc441742256135ba85d6c3eb614db059487a6c2b361f9b0f8a876ec178e153b045d821ed4621f711be1ab7a0415161f510f5997304ed2a15cb0bad87d6c29b61cd50f4d8566c3f360c15041d876ec178e153b045da8c46144e1cfb1918aaf83fa23fe1105d09f0d429161c8b0a5982acc3d16178b7088b0445e2221eb72cf485d8415c2169b0ecd87a6c1736175b0f9d87eec1776579cf888cd3dc17c2169b17e8b7383c223091927cf911db82230b3705f08273bfc23592512b0922742eb61f5b046d8536c3d36159b05cd87e6c3db6083b059d852ec3b760a7b04838561c178e16270b6d854ec1176087b0b038289c17b615fb0e7d8c8c5bfc216795a08854d4392a8c11059b9bc74139d8c11850a9837c478db41185ae82b55f0223221351a946bdd5c20b36fc08c30043b261eb704e793e7c115e242d6de082a14ebb216810f6187a842aa6174904a48525415da0908eff0c53243b2615515af087add57c20ad5044a87c542aa60b290b1887a7475de9be133d0b6f863d864b00cdf0c730c13c66f6ad5f0c54d4b1e61c950f0ca8f84115e1d5913d49964b47c30c010a648764c3f2a085505948554c2e3a1e430ee9876a418c64bb2daf0c53243b26159d19109c9cca35ed1e1059487c542a6a58f35170873e43cf21e31044282154e1d5d1e185ae8764c2c62b6e1056a822542aa61e9d05b487a2429ea160d0516821d43986093cdb70c54d545c21f950f3c79b86106a0a350b6a8775429ca17650b72a4384176deae1a7cf85cdc4a3adbc17970c2a1429ea16c310b785833c5c315410bc868b8618020b5d0efc87be42c867e7eee70c7adc115ad8e1059b8b02498ce08e10f708d3dc125a169b0adb87a6d5ec2f8e18f9d87eecaf39d8e1848c93e7c2e6eb0e10adb824b4b8ee3868d870cca04e8be439cc870d091c3c5a092d0a9685dfdd94215bf5c3085fbdcec21d6ed7b0c76ec17761e9b05cd85d6c3b3634f7194079d876042dd610b3c876ec17761e9b05cd85d6c3b36d3611a7b8ca044812eb010ae774d863d9ec681048c93e7d848224090eb882e858141dd6186008232416ba0979593082ea4399216950584a5984296a) (ReplayFast.packedGroup 6 0x7e550f8285c1417721ebb292482e6c166614fb28886fb26296617aaef64c300416ba0c19050c85864161e15770ffb82ddc181e1e31242f69b263b260adf0f6f8577c12be1f2f0eafac3249d5e1ec33dc885d6be5931e310a64987b4a3da1cb10594829443f2aacc9055d949243d361ec335b56b32618022c4714638740c3e06084728118316c3bb24068e264c77842c9d84c985f8976dbf19314e919348745c2c1616e50f5982dacd25a39f932b56c32618020b5d0e5a82ad412be1ecf0f978757c3f0abb70efa4d091d5e919f49a12396eecf775af49a4759eeec2d6e15370e8b9baebae9309850ac287614170a14d504aa82d543eaa0c3f0ac9a0d242ad614b306358546c2aba17530b8964d261002170905248588416498349cfe8a0a242a361d1b058d87c6c29660ab30f5982ecc1166088b0f2587d2c3dd61f0b0ba5859ac2fd6080b0aae82574103a089d58a48783dfc91b14985d09166417c23a5f0bf08563c154e473cff24c593d80921e9f0b4f8237c2f9e08ff056ba09254fe21e1d43248549c3bce1fe75e786192616ba1d93115e85b5d9492c249054196dcb949314c90ec987fb414fe0bbf0a5f87cb43f6a67b6e124f53c43e7d824984ea85f542dd209e95624ad1242d5dac4986088549c3bce1fe760f86d126457a1e1d0b6b8279c3b26f84904a9a07c3f09314c90ec99917583e2269d1d4e87fb414fe0bbf045687ed43c9a1e31213085ac380930c35051a85b5439ca1f650eb2a36243d3e87896bc482e7d03121cceebc4c75742b2608d30411875f5d7118789f2c4875758512d3890baebae263dce22bd0ac982e4c11a614c3041174e263aba1edd61c487b9dfb11c3898bd78551496d9fd898464875742b263af90469821a4f8660822c6c4c200411920bb10bd8831242a2de5898400823243aba15930af28219c2f2e1faf0e77852dc2e4a1f250b8482a043db217710bae873147b9e1648c0c4c564c11c617d30fc98757416ba15930ec98754c3c3a08d304118750c3afa14c37144822b42aa22c090bad87d6c3d36159b0b03a4a2415061e83154c821db25130b7f376878a263ece0b57115e70a262ea61592c144c53243aba1d93058985c4c11c61ca3578485f943fca1ef70a8f8567c3f3e1d8f059782b3c2fc2c8890fb28759410de7ae30577722263ababd0904378268c3dba14e30577857642d4a0b7b0bbd87a6c2b360abb05c3a93c35e130c0105aebf42418320a190b0c8729c112e0b0f0abb879dc16ee17e1498482ee5d6130abb0b5d87a6c2b364adf043d87c54fca993098eae87d943aca1f773d71853dbfa1316d76a846f426e8320a990abd875ec3d36159b0ec385aec46c23c28ea84c593c16fe0b5d0ec9bd82429460a170b0b820dc173e162f0ed785f843d4608ef0fb282a64162a0bc50abd875ec3d36159b041d87d6c443224091604821fddee216befb04c237ddbe2a7f16804ab0242fc2aa08e304c216cda5d860992049fd246e0208830581856e46061aa098b4fb08243d4ed4f10fb382a8c3aba1edd0ebe8f4b384131d5d5e0482a8c3db9bc098eae875f47a5adcf16d786b02618020b5d0ec982a0c13060c2f0b3f826bc2fc2b009054c82c54c5f209f90fdd821ec3d36159b0b4d85aec6ec1b0098f5185dbba0131f650eb2b5fc5bfe2aff10eae87ebcf5c61ceeeff8c7574174e7ae30fd36bfc7b5e21d5d0ebe87b7413461d6eebf8c75742b2e7ae305cb69fc6180214c90a88874441622081704d38769c2fc21cb10bad87d6c3d36159b053d8761c10f623611e5185b543baa148504dc87be3dbe30c010a64827542faa0c3550f8830443a220b110e938299c102e1da70bf0b6bc43aba1d430ebe82a143dba167b04d18566c9ed20b8711b0687c703e2faf0e0f8d9174443181f185ae8764c2d0609830617826bc2fc22219041d830ec727a1e9b0acd87eec2cf629010adc87213f5e317e1657888863b5e315930ba982d4c69da0822e578c20ec1476645d0f4d82e6c80ba1f4ef178c75fd85e1a2f1b24589eab85e3b4f10a6a87b9dd9e1bcf1ea7887d9bb9e30a976a7882d5bd9e3169f056ba9dc399e3080105a0855043af1b4f18b4fa53c3a9e36e251301653c615aee4f18f73b13c349e3236113d5713c62d460a1d37b9855743eaa9f70cc78c7574143a155d0635829ac29660ab30e55855ac1356149b0e5687b74de124648dfb8c78142985df71a19885c4b3ee377a10b357bdc654d25ae30635859ac29661eb30ab582c6c9dc63b9cd3b8c7da411d208d56be87edc629061e0cddb8c78c42e5a439f3fef7adc62b2e0a1530d772dc7a6e215894ab87cdc629920ad74cb874dc712e20ad7212378dc6174217e139cc8525b06e3382b0bf97f5c63b6217170fcb8595c13ae0bd7041b858dc2aae0a974ca887d5b2ae3f9710a648749c10524c673e3b7e5c615ae14c92633a65c6f8ee1fc9046f8783d2ea189718f5b85c9c2a2e1d170a9b85adc98ce66aee0b8c20041192164f0f32b4cc5bb62b2710608828443c22152704538319c12ce1de7057382c9c3ece0b674a9887ed417d661510559a24c43d4e178b2f576c9c760e2287930838b1a43cba08010464a24c42a2a151d0f11873542fd61eb33000829cc1742c47105e4858042a020960e238c2324299215c905d4bdcc4f8ee1fc90414830a41452f0718f749773b60e308c90eae8564d0e624c677b989f1dc2e5295310ef582fac2fd61feb0a5982acc3d6615b305c9a24c411660c0b0f258586c3e160a8b058d8772c3cd60bc90f2e85d4c39a623270e6a85a542a8a3c5d1af785d742efa22cf1a67776c611921d5d0ac987675ad621e230b1187f4d4362084343989319dee627c770b948534c16a61d834298852cc3d96151b0e6a8544c2cd21d7d20b882f2343630c110a938229c18ce09670ef382b9c164e1f6705b387ed4c2a208430f5375ac63bd60beb0bf587fac29660ab30f59856cc11661e4b0fa585eac2ad6161b0f85823ac14e60a8b058d8772c3dce08c90eae8564d216215c9054e859a4f65a1cd532c987d4c29a6))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc0105ae85f85b332f49960cc8573bb333e1990ee76666691922219041d828ec3d360b9b055d8766c2f0e2ea6f0cccd2f4417a2c9ce0ccd52f4913a4aa5574c821e418ea087517386ba6618020b5d2a5e92274954a1479434c8583411ea14f51ed261a662bf6668505cd827a411b65ccef54cc2dac16362661205662a66b426721320568856c113592998f0a823c418ca17a30b24b926415a5bc9994248724bb9330b870bc38566c17361e270fe3ae343e93334bd105e8b53583e2c498f24ccc33c2935a4998b5e82ed3893315b10b188ea73f13316a3050e82b4bb1332d110592662673052c12956f48523508321d6d598cafc6415ae65990fb69091ce18663990a7f6fc663f06cb194b8c9de7415ae0bb7386187914f40a3e770adf65c66176ee7198fb6853fb4e330b5d055d826ec3d361f9b0ec38571c127a1e633cb272c66f3320bb6c58cc535c2eda1516d98cc56243fc2cd1931b4af464188633270f22a64637a3317cf0522993cc2e9227914d7473466a66ae119748c87e0d883226610ab582dac3c3a14b30f59824ac2c56b630cc8cd7b8c2b7de919856b8b9ac18d6166b0a5987acc2ad60bab1ac978466ba0e40f31a15b2dc475f6c419056ba78663f061e230ef582fac2fd6081b0a5982acc3d660bb30585828ac2c361fcb0a958526c16361cf30b86bd8c4100208c90eae9a82415020a210b10830842e62169105e49dabc3cd21d9d054e87a342f6a175d055182b4c3aaa1e15226f8f1738833b4a90abf61066fc0e0ad747f4875743c3a1f831b0e85574e9b233270635829ac29660ab30515855ac2a56170d0f6e85cf43d199fe985e38571c2aa60a633cb263fa654d20c6b0535879ace5b614b30559856cc1456156b04b9854ac29361feb69f4b2fa63c3a1f8313759e08c2e19d3e98eae878743f0674d90f6e85cf4167a211d05c69c84c3a2a1d90d6f4c2b5d1352424749b485d34de0eb3690eb69966529d21e4505dbb4ba5e3d2252731b4991743c5edfa905e77c7a6e66a1f3f30ce993cc2e9299690be7a6ba4157616bb04dd8ca8c3d36159b0fcd82bec298e15c73cb2a1ba5f6e208750ea987d8b0dd30c0105ae826842bfa1ef4cd74c300428f208790b4c87a643d423a930f2074ba70d52af690be7bf3a43c1a1fb50f9f7f3a616ba8ce90f4d8576c15767a3705fe821e319d3169b0ec396c1c44822538ca74c200411922c6941b48e1a4fc121deb05f58206c29660ab305d987a2c2ad6178b0e79a7da429220b410b9885b4415a20a792f6482f233ed3357914028fb735ed30c0105ae858d44a4e083b061d828ecbb5a63470f4d8566c17360abb0e5d8766c2f0e2ea7043c8568417fa0938d9b4f7d24b5c63868c9b4fb5a522d217e13c31a0da6299289712bdb85f242e52f070f6b4f7d243ada0bb70ff0a65a42f9e15bf0f9f82914165a150d0486821d411ea14f5144a665a63df60bfb0f4d8316c2d361d870add99c1c2f9d9169bf049841c58d23d7905d0a7ea5bf52ee693b9682edbdcd30bb76e348e1a43bd60beb040d852cc15660bb30eb985e2c39e6aa6975348299590d29ca8f534fcaa4855daa69de5487bec3bf61e9b0fcd85a6c107617db129395a948b520bef3757855bbb8d394695e5482abc3df60bfb0f4d8316c2d361d8753d4651a739522527041d828ec3d360b9b055d87bec3b3617871753aa4a390d31635129387ba410760a3b0f4d82e6c15761efb0ecd85e1cb13a598aefd4c2db5c9e19fa9e3d49c1a4176e386905f582acc293614ff31b4a62a49f51a7a98add8ba9b8f539da966d4823252d52173f04df855fd19520b2d287498da4142a9ea973e882fbc12e223c70b4a82a541792ada948d4676a6e95a418937966b6a76b52cda98edb829dd1252d528dad4c23252d52baa90b9f826fc2afe8ca9287498da4142a9ea90e6a82fbc2d2a32f8c4d4fa2a42b121fe16a54bb2a323530a910f548242c2a1614b30559875cc3ee67e0acf54d922c4ede75950ba48c8c41512aaa90f6abcf232d5369af0f5f851fd8d5341094354c7becada26472dd54e32a4155e1da5517882fbb55535dad043c87f6492d9f2a98400823243992091505489f82c39aa17310602adf237953173f2711826fb395364736c947b2a6ee5af828d654c57a4e35dcca9b57890c1b1953156f2874855fb695369af0a7f752a74952266105b699923495370690f22857a4e35e1f3edc54c7b14fbe609c4cc54c28759151e8a9c194bc2a4176dc8a98bd19c84b1153221920d77c2a6e312176d7be89c30c119217e10f22a6ca44e720c6b0a598302c1456172b0ab582f24161a1c9d3294918a595e222195d9487afcc7920baedd94c7cfcb04617cecd94c9ce418d60a6b0a5982acc2ad6149b0f9f856fc115a474928a485f3b06533d135e947f4a63edaad28de94fe0a43ada0bb72d22ab4a612cacd29933082dac3d66160b3b11754a6136e41090adb794a63df60bfb0f4d8316c2d364706dc94e24a5b2531f3f2084856fbd2537fe30edb6a4a6395e41090a57624a63df61dfb0f4d87e6c178e15c71918985bb825308c90bb487da411d214e90baa823542fc2f229056b82f242c161eb305b589984176eea29383487914bdc615bf4d14c7e0c421dea29b83487cfc3c8a71aec514c7e8c1389f229856b8232417928dd117e68302c2c162c690a5987acc3c8a1deb0a8d82dac3c4639f93496ae0a548526b493c94924a34853d7d134e9875b5f053746f0e3f6e0a6136ed4f1059b660a63ffa148311b0935b43b0e17870f4d82e6c2bb60a3b53e4b5f25df9214e90a8ba3744dc4a09b6f7e4fdf242a2e09650fb6a20c3ef93424705db6df2799e22328ebe4c29dc2c6e14e9212369f264a4e14ff6de4875b5c5e2772cede4c7d25979273357178871fb97930bf126d262f263ee21560f9e4c2cb5079208f50ef187f64121a38291f9360f2618023d8924b68790410760c7512146b7262d4e09170b9385b9c2bd21e450ef0999ac6c01a5c9c2e4828c4e22185c986008532410620a310594a27242d3232d156646272686d6) (ReplayFast.packedGroup 6 0x1d6545fc820043aba0be9040c85ddc11ee65f955fc852cc1696736cd5fcc302c3e963176c5fcf4fe5e7f3b4f1050e8d993a7f3d749050182f0c4cc236655d5c90f0c2ad60b6b040e852cc3d66170b05a58582c7b9e1d6f0f9f85f3d0bf2c28904e2617e6119209710a549b17533f314c90aa88b0242eb62a9f0fad7c7e63a7e1f6d0f5b747e7c5e2d748c8fcc30fc3efec1f8d0fcc7cb598b1c1f98400853fc3afeecf9557ca6be54df21f01050ba2be43c5a092d0a968539d99721f66d37cc20042d3eccf90a40820ddc5f29e58cd7cc7c9c162eccf8d57cc259c2caeccf8c57cc7b9c2d3eccf9041ba6265c5f315a50e7287d942a2e15970a7487db52f328d88f67cc7f9c17aeccf98400875742d3ef6790bb487da411d214e90e74855542eaa08d519348302c1416160b0a5982acc3d661e73057982e2c12561eab0ef582dcc18960b6b6dbc878b4125a152d062e82175f6f20b35045a82405dd721dad05d68568c15e1fb798bbfaf5e59fb1db79dabca2de43ebe177f5ebc98b8b16f383790e9a85b7c13be155f055b8797c3e5afd38c1bcc5dfd9f72bd7984fb8223c126e59c904bb85fdc39ca1e456a786d5e610021d5d0a46b39e582f28e790bf487fa413ee170f044787404126e59c90407825dc3ba21ce50f22878150c121d76e0bcc20043aba0b350f9a824042abe49030f96bbae39cf31f831fa7639e64cc22a1cfb3cf8ae548f2160f663c87d7d74f29eb9495cbaee5ef71ba798eb682db43eda08df613c85dfdc4f29e590e72856dc165a09b6f13cc21fc165a16bee13cc523503721ffd4e3c87cb42b6d9c798e7285dfc11fecd18e63cc237c3ebed8790fb6ac1e5fd7208ad04db691e7ff72160f046fa21e43ebed879b171a7ae566d24ae31d328998310f31f6d703c82edb60f3148d17358c56cad0de0798e7285dfc3ebe08ff4c4c7fee7e572160f42dc87d7dd772424767dcc237dfd720bb6fbdcc20043aba15934fa49e62d1062287922c4879543aaa1fa57e1885573d7731ffd1330bf4a42ad60b6b0a5987acc3d960c6b0b05ad6e42aba095d2a118569411bedeb90e3b85afc10fec05904bf6d6e63ada08df0bbf9691dd2521ce54c4c616e6291aeab9775ca7ae43ada08df40dc87ff5c37208770e3ba6264106a4146f0dcc739411fe177f598c606e742b2cb70ff5cc739411fedeb98bbfa62633d73bab927c47bae63a6a16df04ef8557c156e0b5f0e72873b50d5259e326d2b2f243dd2bad0dd5cc7d7db57326611a948a9a3d5731f6d27c4878743ebe3664f95cc2db43ebe160f495cfdf4589e1e2b98f16824b42a5a1d2d7c5c874d42dbe09df0f2f8557d997356250f22a1a64a97a489d412cb316468060c350e72ba4e3f173177f4e9cba2e531731ce505db7a2e611bee5d8d45cc28742d46165d5f9c8745439aac0b90b89ab5642a35c0b98be189984491ef898df9cc200411920bc90b34873543c2a9b390a5985f2c3d56151b0b898280c4cc2176b0ad985aac395a7888cd9cc20043956156b0e56899842e261d1b055985bcc13561dad0bd682b0415e1fd39ab1287395ba731e45662c674e62b121f6d04b2aa4e413ee088f0bfb8203cac4a1e45662ca1a6504b254bd244e830d46806e939eeac89583527308c90ac9a65653bb2ddd965ecb3f65ffb21cc917e9bd0e42caa16690fd4826542d2a165d0ba98234dd5321eb30ab987e2c2bd617eb791c855ac3ad614b305598546ce0de1e1b0e898200c3dc5f2398eae89985ecb20c230e8da20e429860ab34bccaae642ee2175d0f8585d2c14920b912a377d0e6119215930e6a8734c3ea61e150b2ebaa6410d21eb30bf5a20e5ecb2156b0a599debb107308010e8d87c6c15660bb30b798202c1892649d05247ff661192159305e482e4c2a3aa7d90b2e73f661816160b0a5987acc3bd6151b05b5bd9634fb3ebd913e7877ac2a3617130589aaf652cb1ebd99330aaf66579e1d6ae5ecc7b2c2b96cdd90ee56cf6618020b5d0a5a82ad412be1ecf0aa899edc49721e4ceeeceb36573b19dd98635859ac3cd6cdd98a5987acc2b66156b058d87fadecb1e5d9847fae9634bb308010fb887624ff4e1560dcecc564c17260a1d0b51a2a65d5321eb30ac58292c2b96086b0b35857ac2fd61c790b2ea5b64100626610ab5875ac29660ab30a8d8786c3dc67922cb6cc200411921d5d0ac985c4dbb32151b0e8d852cc15661cab0fe5826ac395a169d22b0876b414d21cd50ba08534c176a1561061185d742c42bf70d66cc20042b26df5905c9828742d46ea990b89b76643d66151b0e8d821ac2cd614b3055985974395609ab0e5685a748ac21dad0bd682c242e8208f1226f858842ac1df598be1899842ad61d6b0bb5ace6429660ab30ad9877cc16961eab0a8d8226c11961d4b0b55b8d64128a0a1d0b51be2642caa1cad49a4a2f242f59e3598ad1823c43a260c4904928d3ab7ab334036eacc236c17361687212e6b5677d924560e6acc235464d20c0b0b05852cc3d661deb0a8d82dac3bee0a5f7b2c6e56616ba0afd70ac6656610e60a730b39852cc3d6615b30ab585fad22b3171b7b2c7856639fa1da0d0acd03ccba0e342b4f0c93e237cb30843050ea4a633cb398990f16824b42a5aba58c72ce8745cb31f659af1e899842e2696598eae8564c15460b530f6e875f41845ba59c92c88d849ada178705cd828ed64b18a598e6a8281416f1b2598f228886543a192598f2285f843e7ecc590adf6096615761ebb0f4d82e6c2d36083b046da22a398b30c0160cc82d73e8b3080104648568d2f321d13754c831242c92151b0e8d87acc14420b090a5982acc2c16af9905e48792c2e960b410b0aae2a380b31ced63546016616ba08f50a7a824f5373224290ec36be6610020a810459852cc10e61df31efb65e663be6080b0a5982ecc2ad61f1b133087a8c81599b998600a2e6416b9ab998a8d962e43a358b99863a821d472a1b3998ab582dac3ed614b30f5982ecc3be6160b0ed996423bb3340ad754c8546c3e361eb30a5982ecc2c1608b3040596423cb33)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x963104c282e1416aaf5d10e4b8213db00ad749052787ff4bfb21f8ec4b2c78b4125a1d2d0b2782e143c061e654eecb2f659fb2177f0b6ba229411be1f3f05aea11942c6a15e904f485ba444321eb70e3b856dccd0a083b061d96494913a1e9b0acd8d00c2eb60a070a83ab19490a20875063a824f4cfea14fd0618830b4109a16b0d632c300416ba08f50a7a8edc43c82274904de8c3a42f9a16b0c232c30fc176ea9a5043faa1943f6aff24d432c30051f4a16817f9287fc580caffa50506b2294aacdc065b229820d5e7a1ffa585ae873f476e20bbd04de908dc106a7366c7d2ffc94c2a21dcf53d282835914a27b8d3d2c3005db4a1e9b0b4d85c1c3b0e1e41055682685074a15490eed85f6c2b361f9b0e43877ec168e4876c1d2c25c41012096f048c828550149eda5860082d742eb615db0f7d950e439fa7a37041a82d9413625ccf0ef785a84cfead0c50518872bb534b0c0104648532416baff250fda98545514a0a0d2084823d429ea9ca50f2085a6c3b36179b244e87a6c17361f9b041a85d6c2bb614871e7c828ec110e1f490eee856f4155a0971040482fc42cda0b29040e82ea42c620bc9055887c443d5209150b0a8233b394b0b5d0b2887fc5094a3b7105de9019c846e0a5b041a8566c3eb63280c252c2d7413861ddd30508720c90ce1c86d452e1a65914b08354354622961216150b0a5982acc2ad60beb0e8dbd963814b089d0b2e602963d46df70ff92c23fc3e7e08df05db871fc2b7eab250e6abac942fde0b654392831142d5e1595545c61c9658be1631061889d24f2e6355ef592c7a555171ab25860082d74182ada250b40831d42ca2a525047abb895a24a08350472ac714b24a28a10eb7877042be2093d050a94024137a17f90be769496919a48513cb385f3c3df61dfb041a828543d361f9b0eb785a6c10765368e892c2d75dc4a08350f2496494650228a1049e87d6c4ee24066f712c23258c4a1d6f050a858542f9e0bc90b2298c2417527972e312cd6042fe208591db8b9f43b44b0c010464a4f15584a14f50f2085a6c913a1e9b041a859142bb617cf0fa482854122a1d6f05e482ea45eddac25860082325ef8a88250622859142d5e17cf050a82455a18a1d6f05e485fbc17520a890f208bdbc6a318825860082d742b3a7a6f244e8ca043c82175b0618852246a921e9b0a7e8241c2b0e0a2d3edbaa2e3ef8b0c01041a823943c928699244e8ca043ade0a0d0f2085d6c142a14890f4d85f3c120e15874cfc85e354ba193c5860082d75538a1e410a7a830c5738a1e9b0f2d8761dcb8a08353d37a1a6572b20a0d0ede824f3cb8b17490bed87e6c3bf6dac504866e7162eb615db1940820d42e91a9c58b4d922743d36083518846c71618020b5d0aa48576c3bb60bdb0bed87a6c2b360b9b0fcd85a6c3b0e0a5b046d877ec65023403041ab6b1411ea14f5049e879042ca24066ed62c300416ba0a0d0ede831d4127a1e41057e830c4669192c58b229ff7bc58b1d6d05b685b5c11bee4c50a96bb315698a1f8ef662c2e143c06472d2e838aae596e1b4c585989567dcc6262aef262e6314170af5d10fc7874dc149e512d0427663179a8a1e2d049685dfc187e1f3f48629ccd3a18b4f9f5668643163f6a8d450adf8300416ba164f05db823fc3cca15e963a2955e50d32489d1940828343eb61cfd0a7a9e1cb8e8b0c0105ae82f54106a0c4543549067580b216af0506875bc39fa14f527cf8edc42fde0bbd211b879042d361e9b0aed87d2509921748e6a2f98c582e18d458f9f87ed4176e61510be7655162ed214e9046a8535464d2fa4506058582c3ada0b6d062e852cc3d6662e30ef582dac64068e791c349e3cc5f9a1d435864bb91493660bb6f722c28dc392e1d170e6b85d5c89621696eb22c54e42dae8a44f322f5d25be91a6458a96b6ae5ae924f88fd22c235429aacfd919346691615320b150ee28deac28f18a45c8fc826142b0a1d850bc28535416aa1f557042878b4125a152d0fe1ab2157f0a1ccf04e7878bc3d4e09770517830bc2c5e1fcf054b85b3c2b9e1dcf2b12b3164837a8699412c952f4913a34030e728233c3ada0b377b4297174179dbf85861fafa15f70a1daf0a57872bd9e0a8e5950e8a1a6504b254bd244e8b02439cabd58fdc2ef61411feb3056782a396543a27fe30adf890242eb608db0f4d82e6c3b0e1ebb0b43909743e7dbd85b99a823fd660acf05472ca8744c6ce16d50fb2875950b0a09bf0adbbea1428fd858585ae856743c6224090bad8236c3d360b9b0b4d8761c3d761687614287bb414a228a10486879d47cddbe8585ae8764c150616830f41872fc783217befb42c23c42b4697991e0485c4c1892ab990492bd163f50b1fbf0ef7825bc29ce1f570edf8557c113e080f4bcc823c5e8b23c09049283123850b0c0105ae87904d6d61dd90b618e31c2f71ac85860082d743b2614b5055a87b3c3e5e1d5f04af8597c3c62155159ec85ac42eb61f5b0f4d8566c10761607110c8253413a6a6c8f042c7dfc11be0c3f4782b9c642d5e17cf05db823fc2efeb304e782c30d583e18f05c082853fbee0b08c9060e98cf4395a44f905e4872754bb29b0505d6856d55f319b0584008232414420c210624879a49211b3058e72857a5f80acaf1568288d84aada080d0423856e418b6370163046b416fe922c47055d85aec3d36159b0b4d8796c14f60a5b324382fd42beae9050b4c8c983d20b0c010f208776410621da11328872c456463e110a4482214464581058fafa3814121e30610635852cc2ad6266168fc638163dce0ad77402a6814111e1c776c02b5d24dcd6097f0ffeaeae4ffc59a058b4fa08142e1e08776c02b5d2439ca167f0ffeaeae439daaca90e5f608162c1eec04fe02c9e446dc22c4717f0890abd80bd8056ba487ff5757226610ab582dac29661eb306358582c2aba4ae34c5cbbfe3b00bb4f10401a63c3d00b15890b4fb3fe42c1ef3f96ba4899846cca1ffd5d5c82dac3d66160b257185dfc11feeff98f9fa87e5b331cff9861a877543eca) (ReplayFast.packedGroup 6 0xa15048cadf9492bef5350421a34d745a20c22fa9ac5face8ce1eb30b308e87bca6bcf650f59855cc2c161d0b0ac587e2c2b9617eb6b1aa44d4142a09190421a2964184591358400823243c2a1cd504ca82f243ae2151d48f287aa43fe617910ad9859841182f020eb1ac29e5f46a2219560a87d3cf0ee1dcefd1ac2464e991ba3584648564c143a165d0419859a43b298a35910cab055986a1d6d0adfb88d618021f3f20d782f54f332ec350fda9235c5f9dec3584a8a3d94f331cc35e7b287acc2c161d0b0ac58292c2b96166b0bf5b20d412de08cf3c3b824bd33aab2d50bd7720d63b269dd50ee78573c38f278772c9287d3c3daaf7d5054abef54299e0bcf395f8754c2ac628493f4a7df5611921cd569ea8533cbf5e1d150eac88f544401fbd58464853242caa0a1d04ca82f242e520b710594a8b543d51d3d58ac98764c39aa1d530a6997ebc2aa60c23044eb23433bab91d54ceaa3b54835ee5d50f6a828742cba089d6e4c79756180241af05ea83114395e0aaf6ceac53b585a999d58a8a87354392a08c904ca82f242a3ac0a55c6864756168aaed50af7877bc835e787705ea854bda5aa77df05f76bb5765aab6d5476ac2cfcf0ee14aedb6ac2324299241af05ea83114395ed2d505578545439aa169505e485ca416e26caf516a82ca365ab15152a7774b571eca5cb90b288596345ab163128ce70b563f6a8f650506859446f9ddcd58ac485bb44a4ee6e50ba487d24ad4a150904b890305a6aa0a570f0f8557c18de16ef560a9e1dc2d9e172f050a82464152a1d590e5c8522c151614b30f598302c2b9632690e6a77d5610e6148b05a5a2f94f869cf558aaa85d5410ba326906058282c2c1614b3055987acc10e6148b05a585f2c3d5608cb055582dacf86a93e54ef274d56100208c9560a85a7c47820c456aaa87ec5fae20b970f4b8565c142a0a950eacb6264c35dd555ecaa85f3d42aa0a15306f873542fde0a950b57765562aaa326940aa8302da4aa15cf0a57857bc296609190eacba64342ab17af5668824bb02ab1555042e8c9a418160a0b0b058782c29660ab30f59856cc29160b8b05a585f2c3d5608cb0b598552c15561d8b692ab1154299e6dd30fa7875653bc9d2558bd793f7c125de255e7f2859746a523b28c12ac30042dda15e97f72afb949c6a68b773e8825443df617490af882ac43d361ca11da371156142a435ec22ac54e415ca148305bfbd654291a1d7f49ca87914115a82592c11a666410f215594fca85a7da72a15850ec287d3b3f2b0801046485c043e0216110f0882444182edd950f538569c3b0a08c30a828212c1896164b0a5982acc17661deb0eb5852ac58b9d3958fbfbe653272b1e2d0496a3655bb2a9d9504c287615cb31dd95ee9c8539b3b2b169f6e9c8203c2abe9e58c6caf74e43f7df5958f22b72543c5aa9950fbf87b9c3afe169f7ccac7d7c2c1e9898eccac2c9c2f6e14b75e0a6a6562b0a1d850bc28535412aa1f556578888643e5a1f7f0ebf85a7c3dce160f434a9c1a4a0ca0bb7060085d24566208794d7487a843e9e0bd91f5261a562b121f3f414a85f3d852aca95162385abb952b1d93055d826ec6546a7190f4d87e6c13c69fe8e14ade665792982958eb6853b5792bfd150e3f772562d3ee9150ebfa94543efee7155a4a7d2563ebe9898da4ac2cc45bb2b895784abf0542b0a1d856578b8c53712b0b274c8a856143b0acaf10b9bb5454166df095e38abf0542b0a1d8504aa87d5595e222194f8aa34542edac314cf8ac3004ef3a892932cf85434121a09b10b3a85a843c81e7158496854b4167dc7158eb6853b5f82a15850ec2825543eaacaf1110ca3455c62ac3150496854b51cb1e3158ebbb545412edc3158f7387cfdfa2b20a70b3587acc2fe68d890fafb30542b7d8d1585e782abcc3da9514ea8adfd252a2b2c471788ab0534a2b17690a7485355d42a991516ec851db322b2dd95e0a7a4562e9a1d7f448a724562c6267f4c48ac7dfdac2a1d6d7e0a856143b0acaf1110c9980c2e5e15a70ebb852bc3d2e1f4f0a96987b413620c31130e75857f82a15850ec2b2bc4443266032c0487d3d942ae52978e87a856899225d90593728562b0a1d85657888864cc061f4f30f68f5445882ac14c10ae24a4b3c5fc158f73a7053782b0ab7049ba7963382b160f0fafa7963582b221936977305664f2176d2e84831ac14d6166b0a5982acc3d660c0b0585872ac13560a737b827a0563d2a4560d40ac300416ba3b2110d0879042d361e9b055d87becf1ae3541043c8243417fa86d0cff2c2dfddfcbd6450ebfbcf939fcb14e967b28d8a42cb9b7e58ab582dac2ed61f6b0a5987acc2b660bb30a4582e2c1696158b0ea5876cc86bd8be5c9f2872e3e7cb169f69f26cf9795a21edce9f2ebb9429fd93e58400875743a721621046c825843dba1d41451467796b1be1cb91167823143e8aa6e5159d6d7962ad60b6b0fb5852cc3d660bb30bb98582c3b6655f0ecf2decb4ba0e2ab8f4f2c31143c624eaf57b085d6c2cf2652ce8f2d6ae43db991e5840087aa5c5c21648e0f2c53c43d226caeff72d799d7dcb090d18e0a01633dcb0a7735cf9041b5dcb1f7f0fafbdb931dcb0c3126267db962c1e1ee7637275b963a3217830bbc79b9611ca45a8d372e92643ab9c6e5856ba4b930dcb1d5d0bf587acc15160b1b0f5c85ae42e260b13055e85df46b3dd2e58a748312325cb954543b287db412ca559f4eecb2f659fb2a8e57318a93942c9ecf650f59821ac2fd6a0e540728e6e349cb08c905e48593d9eca1eb30bf5a03947372de00d472c77cc2fe6080b0a5987acc1766156b0bf5abd9341cb08c90e649416301cb08b30ed9852cc1766151b0fb5bd9635ecb1f1b7b2c73d962d667d6cc7b2c300429920ab10b18830c416521e41058e8a1730ecbe2c575b2854b54c8adab971787ad97aaca8b650f328593b16cb559f4b18824b52c629dd965ecb3f64176e9d653b967f5962eb217431614be3433acb159305c9aa2e35acb148b0b45852cc2b66156b48ac7559712ca)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa110f08875e3799b0b8b51a685e2b399bb74d586687ff47652156b05b585dac29661eb30ad982e2c2b161d4b708885514c35e29ef04b88728c670e1f49049a941a3619b3d792caaa433655728368f066c200411920bb10fd8badc3fe9b50e933b28c8843b0e17870f4d82e6c2bb60a3b26746dd36100208c90bb485d5464d20bb10fd8986bc2b2e7a6933b28c8843b0e17870f4d82e6c2bb60a3b472664d361696174b51a6c52cc1566156b05f58c2637a9b160b34298b1a33a9b08d50b3282e9410cae14d78a6b1535b29a1cef0a5b9a3ac3f5dc54da26482c9c3f4e48e505d3765361662eb510ffe9da24c3d1c94d8b76943a43addf14d8a8b8565c172e58c9247278536156e0c6f347585bbb029b0b31110ca19351c9aeb51055b831bc2ddae6e4c726c545c2b2e58c97372759363c5a092d0a96874b43dce9c4cc326d1324164ee6e505d376937949a156b0a5982e2cfd5dca4d9d94b89342caa08430fbc8ac451a69e24d8eaebf5943dbad6e50bc582acc13966ff6ce26c23242b26edb5702687b9413ca17970e7b8787c2e3e089f6edaa0954393e14b70a74859942eda1cd56426c7b2c2b9614b30f59855ac7652cf64f026f5c357719a04d8fc2afe3415aaa3e12c796fe36180214c90ec9854d43e2a0895187c82ca4644e15530b40854c5b7c1a78d8a868243410ea8058fdc6f6e35a319bb8de4c6b2e33b71b0c452c92a1a643c62c38ce5c6c56fc3e7ea98d0622878c4b24a86990be7b0e362aa27695284e85ac55ec26b750bad87d6c29b61e9b0acd87e6c3db60b3b04838561c178e1627045d8581c144e1cfb1918a6233531bd18d0fa7726363ff215bf0f9f85f3da31b14c90ec9859142aa25925244ea1a64f83aaf6112b09add43cf2175b0fad8536c3d36159b0fcd87b6c16761f7b04838561c178e1627045d821ec2c0e1cfb1918ab23415aa1f15044a82c54165215535af0858c43d3a0b690b44a6f84cf41ac8d8600853243b2615352c79bc34545c217c9506882e6414aa1e410499854cd1dc9988d8ec9b023415aa085505cabc3442aa6b5e10b8e8598c3c861dd2e046c53243b2615350f8a82254162a0b290aa9ad7843d3a1ec30af1874cbae1b097953fabc035341a1665056b8583c3e7eddb50adf87d7d061aa30d1d948545439aa15cb0f599e6659ec9a30d8ab5852cdf1a1830d8464872542caaf10d0be18eca42ad60b6b0fb5852cc3d660bb30f39877cc1716158b0ed9829e473720b790fbc8546417221f293ccc85923e21bb60d0557831143c625925434ca2834f3328b5167b287acc2b161f8b0bf5829e5681afa350ab76d8362eda609d67b287acc2d96086b050eae8d5d02acfe4ed06c914476519a0de606ba7d42b6ef40d0e576283616ba22190b74820ec1876163b0f4d8566c3f36175b0b3d85eec2d621679797089d23981b09b70a57bd036188a2dd8da06c2d74f0eee9e50bad87d6c3a8616c30f4d8566c1846093d1bc08291c2b06087544fa7c03611d214e90baaa07d5ffea17f70407a0954126dfff599348302c3c1614b30ad9879cc17161d8b7bfac29e4108674c90fbc854641721a7f5c7daac7d5f7e987f58b329df7bf7eb85f50a74859943ebe8df572fab76d438fd8bf58eae8735450121ecb04e58572c3b9617590a5982acc3d6615b30ab585e2c15161feb59f2637d6100208c93bef82ec42f62ef34f2fac2cfc2e7e14ed410a617d733ea1f3efcfac5d0c2eb2b7d10582667d62b7ee9f5c12a82edb53eb1e35049a8958313eb0963042c829f363eb17c30ee18300c2c06b6756f7aa07d63eae0b57412a8545bbdeb1d5d537a8797c136e1edd0b76943a4fb3e156b0f37a39d42e7da6f5840087575bb6abcf50bb48217418ba326906058582c29661eb30f5582dac76520b35045a82adc16be16ed32d76f3d7d9ea8255587a876dbd9eb1d5d0aaf856dc3dba16ed2874857a42ad6176b345b825bc296615b30fa482194142a091927cf82d2c3a960971190e6c3d63aba8255055b87b742ad61d6b05b587dac29660ab30f5982ecc12160b8b0f658226c1896160b0ed9a0dd586ea1d530a8a8287415a61cd50e5182e942e720b39045b823e4160abe750f8887d4444320ab0e1badc1a49c6983758400823243b261655054a82654143a08b705e4b07943aa698a9056982a043e6e1ca3041082d657cea2219108ca45d42eb608db0f4d82e6c178e09c7453a645d615621f111d8c9b2bc3c320971793a6f9d63b26083b0f1d87a6c18b616c7653a639d62966089b4c546d9d62b1214e90b32a69d5f4e9a6758bb6b19d63ed6639f59cc7e9d63aba1e5f05aba31d334ebddb5703a87d7d98e9ca758413a29d66462bc98f93ac764c44325b4968e8878d417aa1e9b0fe282f1c3af615530acd8578c3d8e1c92e63ac757518eb1edd0ab582dac2ed61f6b0a5987acc2b660bb30ef982d2c3d960c1b044d8582c3a961db30a8a87354152a0995503a781d716324ec8d03ac23247372154505e499c6415a625f70b24986bc2eda0862c7dac20043aba0be90bf487fa43a0217f70407b1ad504aa09370b329389494fa17c30ee1b0ed429661d730425824142a0a09950ee870ed63ce60b8b05bc82454d339ddb58a76a24a44db1edb58400875743ffa170319108761c170e17870fc38211c3d36159b05cd87e6c18b6175b0aed824ec3e76157b0f7d85b1c3c4e0a3b0fe3825ec10b632315d5a82fa42fd21fe9110cab05412eec6b50e5c93894174a0937047b85bb4ad49c6b58e4582acc2f1674c8dd5ac23242b26dcd50fafbe2d43dca09e50ef285e5c3d92171f044f852dcb24aac150a7485994188a1ccf1cf58a0243a5e1ecb0ae585d6429661eb31998822cc1516151918697e2d610020c010464b6cd4176217b10fab82d5c5d3a15172c92ab054f0ee14e90b3282f54152e1e97779ab675429adef358bb6b4b943be60bf30bf9852cc15661eb30ab58526c2b9617eb37fb85955c5a1db3585db853a42cca8a35729a875b42eda2219619ab88d57a6ae5d5738a70cd64432ac15711a8773b7a6b) (ReplayFast.packedGroup 6 0x159f0fcf830a43b1e1cb70e72879143bc2a19d062fbe914c5c62661473c875b4293e2c690f8f82c7c159e36e14962686761026f69d0ffe82c7ce95216ed0a46a68a4e04e149f0b56a2473ed3b8dd11cfc8b1a43e3e149f0567987b52589869de94e85f9c3bae0aff04ff87edc129e1de14ff28204d08aa163ee94ef2c74fa52cc9d4ff28585c2ece09170b53899843c8a78f31634a9fc3993b0c010a648204c2dcaa89d704e831c414e217d70e4b8755c129214830f2285bb4a0c9a89d8b0b82d3c2a7e14830b76928a534525a46f04ec300429928f1d0a8887444102e1e81041485d9c2d4e16ed5e8e63c77b63a148d46e8a68a43ffa0c3f0b76aec742a9e62470bdf6ec77eb2aa26ced8ec5dfce0d249b3558ee1154187dcb1d8b938745c38ee08770e9b87adcb332d9950572a7f93063b08ff422a7f476148a225cde8eeb7243c8a15e90b56872c4c9e6175b0fad8236c6e021f490f4d8566c173616db04e3982d3723b177f0b6b8279c11be08ff05bfa17b3123b1f2d540a7c4763d3ebe1d508e85d9dec3aea1cd08ee7f95ec3a1d570b2faf7b37c3b9631048b87ffc3c6e0bff0eff82f7d73d9f61d8ff0b6875743a88ed0fff878dc17fe1dff05efa13b3743b16b74ef676876122e88ed0b937a876180214c94ff287e042a221711048ba23b52c621539647687ff5b5722661495c8239c2ad60b6b0b739512429661eb30fda831ac2c16155d25718207439ce4e2305969e98b303b0c0105ae826142b0a1d8505c282d55cfda0c19050c85864394e08970f7b82c3c16ee1e770abbbac2456c617b905dc87ff415caab6d0e4779fb7e7da08df04f387a7d3fca08137af6aafb5d7db1d575ef66afb611fe16d70bbfa1153e7db8ded51f6b0fb42d4e17e10bb368fb65cca178ee1f6fd7b4534a17e15ef6c78fc2a7ee5eccef6c71dc3a2e08770fdba13b31bdb699b0ec77d7b6169e154f0e4b8253d73d9e5ed8b1fa17b34bdb0c011b77853230bdb84ed0fafae7b6ab3e96314a76bcbb58dda1f8f7ee687adc2dcaf6ed0ffe8eca42ad614b306358226ced122a69776685f7c107e50194c5494ecbeddb74154b769da25e6e196edce169756c7af22ab8e376e89b42b4a0835061a828d42daa1dd50a7285b942ecadd6cf976c2e842c9e7b2d1d94bf7343ffa156b05b5978a429661eb30f65831ac2c16155d3b44830fcf2b215a52a11653b7dfca174f0e9f82f853dc984ed8a9ca43b561daefe50fafbedb511da22a4e476d3e25ef7188ed84b2b34a4848db0ed8572bd254187d90ed84c2856143b0a0b5573b68204c15ca39a5422a8273c115e75252411987b5e592d36d52e485323cedbefe505d0badb576dafb6d8bf0874fb76dbab6d45b6856244549eb6d8bf08297b56dbd8055322b991316db0bc321e188a9366db286b11d874db61386159d04d8872c44a7a0a510a568c98d5991dd6d85db823242b26856d64b6827b42bda15e70f6b8537c2dfe1e4f05c2b89530adb08670bcb8787c3b3e158f05c2b213473d5c96d8fbf87b9cab3e8e6d0e9687d7c100208c93511858041592149746c4b77358f5a1df36d06a0dc31cdb0ad70b2787d7dfb9a1e2d0496854b574dac6751d94a438374db342d7936769b62ad60b6b0a5987acc1716158b70887c9b721c21ffd2fc99698d04da173ed136c75fdb8da164ec136e1a64913a5925351a771b6170a1f7f7636f5935579a160f4bd6853a42d3e886d0f7387d7d70da0ad719349614d1ba1b86dd436926cc152e6c6b05ab6a1b6166e41f304db621b63ada16ed2c64a76a489920ab73d0c82cdce3e6160b0b2287acc16d63b291cfc8a8742b6e09b70596983edf71997adf41685a7c15ae8bace3d6c545c3cc2739905f985fcc15661eb304b9823ccc60d8bad8f7387d7c11929aad0ac4bf734acc64593212385db43ada14b30f5987ff4180616031d9485ecc3ce60af30f6585f2c12560c6b0b05858ac115615eb3861875ac3ed60bc9055982ecc18561db35d56bbab4291a2e6b3b5785c3498c61f8365f48c7dbdd5b0b0d63568727489b235fd0f6682dd50d5a892912be920138d5bb9294356c2f3c83e6173edd56eb0b5385acca8cd56c5325185a76895616a70b4176eff4d7b9687ff42a06322123968761c2f0e0847155c87a6c17360c5b0459876cc15b615db0f9d87eec1476085b0a5982ecc4a4e1deb0fb595a943e9217490f119e3cc2c467e730ac18750cc4ca14c90be787cfc2b7e16af23b987e142ff20ad50f8a9f6441651f72df766a64b48e5a2ab90459876cc29660bb30ef587dacf1e617cf0f9f856fc2d5e0b2d53c687bec13f615fb0efd82fec3d36159b05cd87e6c18b6169b041d876ec178e16db0a9d822ec10f60a270a7d85f6c4a4e32310fa4926b48ee6a04ccc96ceca4757a156b0eb587cfc29660ab30bb98232c11621f110be7856fc165aa78d0f7d827ec2bf61dfb05fd87a6c2b360b9b0fcd8316c2d36083b0edd82f1c2a7608bb043d8289c29f617db0ae38949c6462174924d687a4c2a1217ef50268238c2d5e1d59054a85293385bd9e55af28eca3585b20fd3783a4b43185b0bb70b76bad447652156b0a59831adf05a5db30f9f7e0b6291a2e6b0be7902342b7de82d8b3282e9410cae14d62a6b80b4296eebcd0fd7780b7ef9a1ffd19108761c2f0e08470f4d82e6c18b615db051d8216d0299f7cdcde682cc5929a0b373b44a25c476521645339a855ac57aa09b6cde6c75b4c9d1ebcd8b76bfd33579b160f4ea6b7b342b1214e95ee68219c2f2e1e1f1cf58caa4acc5fdcdb5cf9091b7b9b0ad77ae6777363be617f30a5987acc2ad617eb184c7d7363dce08c90faf8f2657a9abccd2b319164c848e14b30f5987ff476521e730f658562c3ed670c305d982f243b66e2cd0a8a87354ed5e09957bfa77b362d3e1f5f67667bb36d9e22527197773b377a9a934d5e66a9b342a2e58c97fa6b83334d9b8acd3b44b6b34164eff4d05d376b3664d2aacd0ffe987a3559b3d7948668f1e3159b0a15048ca8b34ed129ccd05db78b3655723c58d166c20041192)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1e9b05cd820ec17b645a92b5287d242e92166f04f7a97b59eaa083ed501c75742c8a0c4504e7822bdf3eab3e4c901c5dfc174217612cf485ae43d72169b0aacbebf43d3608af1216a300e2eb60c4548016d00e2efe80030a7a823fd17fa0ba105f08d3dc2d721eb90b4d85565f5fa1e9b0b9b85d6c188a1e314801d30649986439d6001c7e544e91800385ae8764d4ffa17230f91871dc17c216e50506bdff63bf686990fcd878d42b8e0a92d3fec5dfd17fa34f70b4d8216c3d360c5b0f7d8211c64420c0cc5fec5dfdd8da0835413674ff616fe08ff0a7fbf7f469ee86fd613e7f7f62efe1d9b042d82e6c18b60a3b0423888646442e6e116139e6632bfb0b5d0ec9a7bf411bea1fd0b9187c8c114616530b5f871dc12fe08ad05f0a7f94cd5e679f0496821fb43fb81fd3e4ca7f9303fb08135f7e7fbf617c296fcdf7edf26416fee6fccf7ec28dc3a2e0be14ff28204c18020a410e8ba5bf62dcac27cf37ec5dfc11beec6d437ec30d5cdc1fafd84008757416b2175968f27abf63aba87f50e8cad8343dba1cd505be855e41845e2fd840087db551ca86e556b285924149216b90f5c87304164280e505407d3f618020b5d04c2856143b0a0b8577be877a418320a190b0c8729c112e16f70587879dc16ee15777584830fc2fc20bb9061a8739591bab03d0496854b5bd91ef7d8b4f8583c3ebe0c010a6485dfd6afa08410608854443a221d270b0b85a9c3b4e09a766be830fd4fe217e10af485c9d7afa65b54c0e878b42d62175b1db08f28b7afb177f0409b32f429061e2d375e735f6186aa7f10bb37d5f62efecddcdabef9b753fca0813721e795f62efe84555136715f613ce08ff515e8593b72fbb67d053cbe8d332fb08c967b287acc2c161f8b0ae585fac3936151545fa826541792151d042182b4cf3da8d35452c855ac3a3214b3060d8218b6cfb0a1524afadf9410868d350ef582fac2fd614b3055987acc11661e8b0f2585e2c2e960a8b622a749f62cca87f50bb6b19d47651c27d8b6b85dfc16fea26cde3ec300429921539495e876c418e216710a94874a42a4e1f17042b8575c13021d814ff28204d50faccbd0f22b72f350fb0b5d0bbf878b4125a152d046b85d5c3aaea83d2a12879142d5af9bd43de87bec3bf60bfb0f4d87e6c18b61d8705e38571c2b76323125d29e5930f7b0b5d0ec985dfc121a31c1047a824f43b0e0b870bc387a6c2b360b9b0f9d82aec2d8e1cbb0b3d82eec3f8e08790a3c859e46462095904c987a4c2cc615530b198578c14663a69049c7e6f616ba1d930bbf85545348a67bb4b5e82434638208f5131e824f5258a1d870bc3824d42faa1e9b05cd87eec118e16c705dd8264c3cf21f630f69877e32d7b0b5d0bbf87bec3bf60bfb0f4d87e6c18b61d8705e38571c2b763231043cbf47451261e92c95ec7a7d4579e2bdcc0ebc473457b177f4ff28204d5639fcbd857285b943a6ddcbd8a6485dfc3a52a8dd0e4b732f62b12e43d0a9c82e142cca1e9f046487d7dfb9a45932b319091c76521d6d0bb687acc29661ffd0fb58582c2b96162b0e95859ac15e61df3386182ecc17921db305d48e6e416629c3d0ea98783c29921d93046faa4f5aa7adb3d05f685f9cce45db3d861f85dfd667a4f0d0473822b5067a6be2d99ec5dfdfa7a570d0bab822b4c326833d841ab76d3fa7b177f486e820d429ca1765322985dfd0d5a0bef2cc9855bbaa7b0b5d0ec985c8c3e4616530b0b854fcbe1a16bf327195e7ca871a93d847f85b5c187e14c90ec98270c2efe08e10f70ae8f417da17ed0ff685f9c14fe14bf1a7b87ed4115a169b0f4d8281c290e17470f26859345ac615510aa16e8f613ce177f486e8d3dccfea0835061a9414c2d361d9b13a487a6c1736175b0f7d8281c100e48d53ccc670f6119276af0e6a9318c3cba08690fc48785597d209f0f21ec7a7c2c9e1e0f1cd2830fc2dae09e70bbf8237d0639a83d8a64874a43aae542523dd6c0f63c1ed03d8f7382325d7ba0b85046fb1f75723a15c90a8b859951b121df30bf9852cc3d6617ab0ab5859ac2fd63b293acf71f762efe1567052b8795c39be09df42f67af762efea3dd0e9a8559c14ae1e570e6f8277d09da0b8ed1eec5dfd6bba981d0ed88749c2cae08370a4b8555d9bbb17e14ff28204d08a9b5dd846fb7b7413ce0801046485dfd7dbae1dd0ed882ec42f6209d7041b8545d313215a50572b4b9551ca1636f0eee847416fe177f0b6b823fd61d9bedd8a4bbd7b3bdbb17670aabbafb3ddbb14e90a6a82c9c2d6e09370a5b85edc2a6e80dcf36ed5bb42c9e0c010bbf85f845cca22a50fb085b843bc229a515b182d9c147e0b1f0bb3854fc3a3e163f0aab8273c3bee1e410b4d8766c3d360b9b0bad828ec4432f8dd75f6875b42edaf1f92b2e820fbf1bb092d0a96890b43fbe5cc10bef6a376c9e62b92e46ec2b9439ca1c8f0fb6854dba1bb1eb322c964376c732a26cf06ec30fd3cb2164ee06ec22343c9980dd8bb487da411d214e90e7485d5411aa1f5f0a648764db73a153976aebf9742fca08150fcb8c9a41816160b5ea6852cc3d660acf0ef582dac2c8a3b291cfca37445f9a78f30a4f87c7c3a860b2f0f189e4b3dabb14c90ec982fb43fda09d719348302c2c16bd4d0a5987acc105e1deb05b585914765239f946e88788cf1e60bbf0a5f8560c3d5e172d0aa88553484c24c18ff2ee69742c2e0837051b871dc64d20c0b0b05852cc3d66148b0ef582dac76528dd10f119294c1742bb9d4ff266976180214c9056b8c9a41816160b5ea6852cc3d66148b0ef582dac765239f946e88bf343c4678f30ea18560c94a60ba10bbfb41742a221d11058885d9c3b4e1ce704d387e144812175b0fad87a6c2b360a7b043d8fc93a0bb9fe50409be325773a1eb704db856dc2e6e0b376e36aa1b42aa21f850f188775429ca176520c49da542ff21f37045b87865bea9bb9dbb44926cbb73ba39d0ed88749c3f2e09d705eb820dc292e15170e72a7964187da39d8a648c9a41816160b0a5987acc3bd60b6b434e8599c18ae) (ReplayFast.packedGroup 6 0x17b7051f85995d1c7f57d0f276a38e2d3e1f5f0f7387dfc2c1efd634071859942efe08ff706e6038f46c69f63658eb13258af99f638bbf82e9410ca0c3f53b1871dc3e6ee57d1a7b9da24cec9a76385ae8764c2bd20be1598185bb43e4614a317e48287c151287255ce287b543d360b7b0f5268d8f3fca0a7705f0874fbfac708130f32825953fca7d29658e6b58fd886f9a34ff282e84187e17e105f08d3dc11c2169b04cd8766c3d36159b05cd85d6c3f76167b051d82eec4432dc634131bf98c2f6e0b27055bb318bfcc71f6d040087d7db0c61701060b820041192177f6c31828442c221e110553b8d0c3c0686e556b287ae42d721e190aaca2e8c2efe16790f53b69342b4e1e3121ceb000c290982638aff8777c3c2ecc62ee31c73dc296e085f0fb6a15b398c7d8630eb6954d5f0c6e719049b8545cb3320a770f01a57f3f0c717ff0fb6851dbb0c708010eae8564def4616dd04918548c3fae17ff0ea7851dc3a261e030a8d85c6c3e3614b30ad982ecc1166168b040593193ef47177f46d1a568c126e5999053b8780d0dcaad650f5c85ae43c32155949d18591517471551260cb2a8c162a4c08c9d1c5dfc2cf20b370e8c85465378630490b9b822dc188a1e3105ca852131b4708010440858dd51cae370cad1c593c2c1e85a30f01853fb0b47e2fd0a7f7e68e1026b543061f87b9d934608ff4ea17268e3efe1f5f0b07b0a8d963a08ff0bbfbd5f5454608350a72abd843d1e9aa305d08d3dd9546085b05478316c108e32217d51af964149e14ed49a17ea8e3ada176d49a18293b3547177f4136875b58dd9caa38bbf87b8469ee08e10b4d87a6c2eb6f8e0d151cf44dcaf9c2a38bbf854e542461e35041a85914188a169f0ebfac28c2a2e1c77059b85cddcafa0ba11a7b8216c18b608471910aa28ced127958d451c5dfda18a08b73b44acdb361470801046485dfd0e460bb10bd8820dc152e1e9772be8d3ddc6e2085b0ef98316c296608470ab58c8847652779d779a8535b0e479d230eb6853b5e386cf650f598562c3f1615cb0bf5bf48dcafa0ba141919cafdea860aaec191e1f0c2f9dfd238b17876bda4fa097ece91ee20c2efe0ba11a7b85a6c10b61e9b062d85b1c108eb1236491ba48cceca32213bceacdb5d585e92385ae9ffd43b25c9238bbf87ff4a4f27958d891c5dfda7fa08ff0ffe9e5634247af610ebfbf30c2d3e08ff0bbfb95f417421ee11a7b823842d36099b0ecd8216c3d36159b05cd8316c2eb61f3b0fdd823ec188e1cbb0b3d8791c3c4e1fc704238c8c46442779d6b61875b43bea17f559e1bf50c100208c90bbf859e4176ee02305d885ec51b120a970a6b877cc3fe614b30ad9855ac2d163b290b5cbbcd42ab21e970f1882e549985e023f8e1b3d943d66160b0ac587e2c2b96166b0bf585f3c3b26177f4cea829e5f46a87c30ab782abc455aabc2c3e1e99d4edbe1eb9757e85ae337870b590bac8a62357870b950a9a82a142e2ad660d9e1c5dfda386167905dbb970c172e8d89054b877cc3fe614b30ad9855ac2d163b290f5c85ae43a3208d9703a7970fe386cf650f598572c2f9e17ef596aaa70d6c1a6ff6d4e1c5dfc155e22ad7b617c70e7652a6750e3f7470e16ba1d930bbf85544af3a0b1534f4930642a6a4ab1049e858e4126616330bfe7db0e873ac003466075b0e2efe676559b682b5caf3a79353cacbab0c116efd110f9b7ab0f9eca1eb30b058562c3f16a2c32f1f9db7d72fa156ed161c5dfc299ebe9104677f30e29ca1765746185e5c173e39eb0a5b873bc3f5e856d0f658572c3ada14b30f59a2ff42ad60a8b05d08eca4f869e8c3847f85dfc15aee6e10ffe8eca51e861d6d0a76b1bb43dc234f7047085a6c3d36175b0f9d87eecaf3a9b42c7a1c5dfd17fa1ee11a7b823842d361e9b0bad87cec3f76579d49a1a6d0fe686a675045b87cddb4da0b36f9a1c2fbc179eda6d0ab764d0e2efe799ef1a1c5914188a1ea76d268569bfa8715512e60a834592299d43861a827a42dd2e57d0f70b9983ea87b97d4cbe6d50e2b1215e90b7287dfc3dce0b5d0ec9b710c187e0be10b76acc0c2e461f23041b8223c173e09df22cbbdff57c861ffd0a41ab90c169dbe438600adc0c121a0c751be76b90e2efeea430bad8236c3d360b9b041d82f6c138e56a522d482a4c143e08ef0f1aabd43d48792c554fa9e1dc2c5e0a930ed785b1c3b8ed0c50f4d8316c143e083b0fed95a93b8871eff4e21ecc0c147dec438bb487da411d214e90aaa85d543afe169f0eae8564d9b061d6d50218248c2a460c170feb851dc7b420c0b0a598546c3a2617ff0b76824fb4087d8830409afe0c89920b66dfc1d5a241192eedd049b8545c156e1c7705e4b2c743d6e418906058582d760614b30f598522c2d660b6b69c1b95f429ca17650f9bb3d54116dd3838bbf82e8469ee08e10b5c87ae42d3615597d7e87a6c2e6e251d46017360e3efed8830409a160c126e0b2744c1b2c757606eb02c2c1c5b9553068983758187ff56e060c3ed4c1c285d66060b66c4c1c7ad4100208c90eaea5a0c17d217e9058b8223c126e0bc90b728302d660614b30f398522c1716d903390c872e32d0708c90eae85dfd01ba085d062e830fc3f6a8483658e8545c156e1c775d81876dc2a720bc945fe8302c2c160ba10470852cc3d669b9905798522c3d560b6b0b3e87ae43dba0abd0f8c85c6415e2086cc241c2f842dcab883847fb95f3b10708c94ff282e85be060be10ef082d9c2aae0bc90605852cc29164a7d406e831759ab21d3eef81fbb74126e0b27053b8545c156e0c5d7d226dc0e16ba1d930b7282f856606150d0b9187c8deff9bb0384648545c156e7662f581f4c0c106e15170b728555d66070be172be74c0e11920bc906058282c2c1614b3055987acc29160b8b0ef582dcc189616b305b587d7d6206fcbd658e9f4a4187ee57d05a78520c9451d9038bbf8223cb3921677350c825dc3c8a5f1ad881c20043aba1539408182fa42fd21cb8c081e03756806275d0f5ba480d5406489d12b085d6c11b6))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x92b0b05858ac17929c3d05d487afc165227496671822b43f6a0b1d606e6cf8e1026e5e361f18295c3c3e95e2e1f1ed78c2f2e0b9f0a5b8747deafa158f2b318599429661ecb1cf56d78e15aeccbd05db6578f997a0ab6f2f1c76c42a4e08570aebb32f43a2db9e386008532585c60c710538874a42a4e1f17042b8575c146eece30bbf857a535c61e2d0a9685d5c3aae0be14ff285b942dda09490aed85f6c3fb61e9b0fcd8316c3b0e0bc70efd8771c80ed9ae3c06ea4b8c3c6e16e551718755c2ddabc7d7f7e64b8e10269fe55171c2f843aadc2e3fe719a6cd3fc9fce3840985b9411fe0b7f56717b38e29aaf4fcd671ecc0c187dcce38ba685cb4291aad630ad2aa38c2dfe1eff7eb1857fd3886) (ReplayFast.packedGroup 2 0xd0dd0f276684e3dce08c90ac9acf8d3fca0ba16609a084c3dca09e50f0f975b4296d8213e81e875b5e3f21f6d0bf082addcc628970e609c23242992177f0eef878dc14ee1d3f042f877fc2c6e1fff715eb5f2469eef57d047085db4da6a1ffd190185a6c3b36174f201c9c30c2ad60b6b0f4d82e6c4fb214b30f598281c147608070579877cc3d96)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xe11305c2bb38c2bae1eff7471828fbc227ee130496854b43a5a16d705bf87cfd99c615bef709fbb742c1e0b314d098579c3dae15d70a6f87bfc147e30610bdbbd5f42cd6) (ReplayFast.packedGroup 0 0x7a7c3c1e09e7046f87dfd73c6))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 32 ||| pos 36 ||| pos 43 ||| neg 48 ||| pos 53 ||| neg 56 ||| neg 62 ||| pos 64 ||| neg 72 ||| neg 96 ||| pos 107 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 32 ||| pos 36 ||| pos 43 ||| neg 48 ||| pos 53 ||| neg 56 ||| neg 62 ||| pos 64 ||| neg 72 ||| neg 96 ||| pos 107) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed34Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 32 ||| pos 36 ||| pos 43 ||| neg 48 ||| pos 53 ||| neg 56 ||| neg 62 ||| pos 64 ||| neg 72 ||| neg 96 ||| pos 107)) (b32 : f 32 = true) (b36 : f 36 = false) (b43 : f 43 = false) (b48 : f 48 = true) (b53 : f 53 = false) (b56 : f 56 = true) (b62 : f 62 = true) (b64 : f 64 = false) (b72 : f 72 = true) (b96 : f 96 = true) (b107 : f 107 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [65, 72, 86, 97, 106, 113, 125, 128, 145, 193, 214] := by
    by_contra hno
    have : (neg 32 ||| pos 36 ||| pos 43 ||| neg 48 ||| pos 53 ||| neg 56 ||| neg 62 ||| pos 64 ||| neg 72 ||| neg 96 ||| pos 107).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 65 : Nat) ||| 2 ^ 72 ||| 2 ^ 86 ||| 2 ^ 97 ||| 2 ^ 106 ||| 2 ^ 113 ||| 2 ^ 125 ||| 2 ^ 128 ||| 2 ^ 145 ||| 2 ^ 193 ||| 2 ^ 214).testBit k = false
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h72 : (2 ^ 72 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h86 : (2 ^ 86 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h97 : (2 ^ 97 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h106 : (2 ^ 106 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h125 : (2 ^ 125 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h128 : (2 ^ 128 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h145 : (2 ^ 145 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h214 : (2 ^ 214 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h65, h72, h86, h97, h106, h113, h125, h128, h145, h193, h214]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 72/2=36 by decide, show 72%2=0 by decide] at ek; simp [b36] at ek
  · rw [show 86/2=43 by decide, show 86%2=0 by decide] at ek; simp [b43] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 106/2=53 by decide, show 106%2=0 by decide] at ek; simp [b53] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 125/2=62 by decide, show 125%2=1 by decide] at ek; simp [b62] at ek
  · rw [show 128/2=64 by decide, show 128%2=0 by decide] at ek; simp [b64] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 214/2=107 by decide, show 214%2=0 by decide] at ek; simp [b107] at ek

end Packed34Bank.L0Data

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
theorem Packed34Bank.L0Proof : Packed34Bank.R0.H1 := by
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
  have extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48) := by
    apply CertH5.posOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u1.mpr trivial
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have result := Packed34Bank.L0Data.last (CertH5.Sinz.extAssign p w) (Packed34Bank.L0Data.link m sz extraU0 extraU1)
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b36 : CertH5.Sinz.extAssign p w 36 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (36 : Nat) = CertH5.slot 35 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (35, true, false) (by decide)).mp ⟨i, (coord (q i) 35 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b43 : CertH5.Sinz.extAssign p w 43 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (42, true, false) (by decide)).mp ⟨i, (coord (q i) 42 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b48 : CertH5.Sinz.extAssign p w 48 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (47, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b53 : CertH5.Sinz.extAssign p w 53 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (53 : Nat) = CertH5.slot 52 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (52, true, false) (by decide)).mp ⟨i, (coord (q i) 52 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b62 : CertH5.Sinz.extAssign p w 62 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (62 : Nat) = CertH5.slot 61 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (61, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 61 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b64 : CertH5.Sinz.extAssign p w 64 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (64 : Nat) = CertH5.slot 63 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (63, true, false) (by decide)).mp ⟨i, (coord (q i) 63 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b72 : CertH5.Sinz.extAssign p w 72 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b107 : CertH5.Sinz.extAssign p w 107 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (42, false, false) (by decide)).mp ⟨i, (coord (q i) 42 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact Packed34Bank.L0Data.block (CertH5.Sinz.extAssign p w) result b32 b36 b43 b48 b53 b56 b62 b64 b72 b96 b107


namespace Packed34Bank.L1Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed34Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x1ebc06bd0d5e82af072f60cbc18bd045e005ee1f3c0f3d039e0d9ec1678067a0d3c053de193c093d009e828f008f61c3c0c3d0c1e041ee1fdc0fdd0dee05eec07b83bba0ddc05ddf0cee04ee87b741db80dbb0ffe056e80b707377066e07fe81370637608dc00dd0fae07aef0dae0eae8157432b83cbb072e052e809707177042e07ce81e702e76039c199d04ce00cefc0d38153a1c9d064e024ec2ff8013a1f1c0f1dc0e38363a0b1c031d8747014743238123bc02381c3a1a1d050e010ec3838183a081c07edc37d807da1dec05ed867b027b403d83ddbe06ec1aed0676813b063b608ec00ed0fb607b6e076c1b6d01b60eb6c1ad80ada196c096de016c1e6d07360536c08d810da006c1fadc1f580f5a05ac01ad82ab072b41958095bf862b002b41e5a072c0b2d80cb074b41a580a5b864b024b402583c5b07160d16808b070b7830b010b4305a082c002d87f303f340f98379b82f300f343b980b9b0ce604e6807307b37c1d98059a0ccd02660c66c1198019a1f4c074dc3698169a07fc034d87530353412983c9bc1c980c9a1a4c024d87130313437f817fb80ff077f41bf80bfb0cfe04fe807f07bf7e0efc06fd0d7e82bf00bf61cfc0cfd027e0c7ee08fc00fd0fbe0226c3098109a004c1f8de078c0b8d01c6876303636058c198d00c60746e1a8c0a8d01460e46c1918091a1f0c0f0df0d8602868643412181c1b03060d0682830083707be03be810306036000c1ff507fa03faf0dfa05fa877d037d609f401f50dbe027ae08f41f7507ba03bac16e806ea05741975fe01740e750e3a831d021d600741fb507da03dae1bb40bb501da0edac0b6816fa19b41eb5e0eb406b5055a80ad072d618b408b5005a079ae07341b35059a019ac3a681a6a05341935f049a01be818d43468146b011a0e1a830d010d70c1a041a83f502f5603d41ad50e6a066af026a046a803507d560f5407550daa05aae03541d5506aa02aac12a83caa1a540a55f87150315408aa18540855801507e541f280f2b86e502e5407281b2b02ca0cca82650065787a503a540d2a1a940a9580a50725419283afb8125062541af8112b004a0f8a81c5015f7c36283a2a0d15028a0c8ac1228022a1e140e15c32f80c2a1a140a158085070541828082bc3028102a00140fe581f906f9417c807cb8779037940bc813cb00f2037286b9025f7f01720e728339409c811cb0fb203b286d902d9701b20eb28359015961964096500b20f32f073203328299404c838cb063202328219001970fd207d281e906e960ba403a50ed200bef816906694134a01a40ea581a902a940548394b8329012943148114b00520f9283c906c9782c900c9412483c4b0712051286090209700120fe283f101f161bc40bc501e206e2fc0b88138a01c50f620762c3cf80d8a1ac40ac5c0588398a0cc418c583d101d141688068bc3a881a8a05450ca204a2c1c880c8a1a440a45c0488388a04440845801101e143708170be03841d8506c281610661601841e8507420342e0a8402850e420642c1108010a0f040705e1b040b0501820e82c1a08120a01040e05c0c081cfa1a0402058301010143008100bfe00041ff903fc86fe00fe61df80df90cfc04fce01f81ef90d7c017cc39f019f204f818f9e08f800f90fbc83de01de61b780b7901bc0ebce0578197904bc00bcc1cf004f21c780c79f023c0c3c821e400f00cfb0fdc07dc81ee02ee701dc02dc83ae01ae61ab80ab9015c0e5cf0d3e065c812e431701173005c0f9c83ce02ce7009c071c818e068e60a3802390e1c061cfc087030720839001c0fecc1fb00fb21bd803d9c1bb00bb201d81ed983b601b6435b015b3c05b039b204d90c6c046cc01b03eb20f580759c16b006b21d580d598156029f412b002b3e1e580e59032c86960296602581c59062c042ce0f9807990dcc05ccc07303b320d980599e1998099900cc013ec153005321c980c99c0930163203181d1983460146432301233f8046078641c3206181a198286070641830083381fa06fa417d007d30ef406f4817a067a7827a007a41dd206e81ae982ba00ba439d009d3803a06da406d032d304b400b4879a039a7c0cd034d21c6906340234c30d010d200681fa9c1f5037520da805a9866a026a43d501d53c0d5035520aa802a9862a022a40150365380ca074a41a500a530c940494878a038a7e1a280a290614810a020a600280fc903e40de4e0bc80dc902e404e4c03903d920ec806c9e1ac80ac9016487320132618c81f4907a403a4e1b480b4901a40ea4c1a900a9201481e49f0724032486924149004930e240624811206127042407c4871f06e260b8803890ec406c4f02c40cc487a203a261a880c8902440c44e0888008907840384c36101a1205081909fe09080e090d048282008261c080c0900040ff8e0ff007f10ef806f8c0be033e209f001f1e0c7c1ef1077882bc00bc61cf00cf102780c78e047c07710db801b8c3ae032e209700171f0f380c3e839c40ce034e3043e0c38821c001c70fd803d8836c016c619b00eb103580d58f05580158872c032c6007c04b10c580458e00b01f3107980398c3660166203300d31f814c038c4146202301c31830c010c430601063800c07f441fa00fa305e801e887740374781740674413a21ed00ed181b407ef439a009a386340234401a03ea307a807de875403547c0aa032a2095100a80f28c1ca00ca202500c51c08a030a20850005187e403e440f203723c3b203d2207bc0e9181a406a4439201923812406244112001230f880188874403447f02880c88824443778177b008801de876f0384701080e088304010461810081107f003f0f01f002f08678413c003c30f70077086b802b87017006de8738016f60ce008e100700fb0f83d806d8416c203601d6183580158432c012c387180318408c000c30cde06d081680068783a801a843540154304de01508728012870c5005908348014861920092100de0f10fc1c400c421a2105100110c3840304208200021c3f801f820bc005c1867003b040d803983c1980118200c10fa007a0c0e8036820b400341c3a801a820540194181900690404801883e044018410420801007e060f800b8101c006c0e0580098100c00f40c1d000d021a800a81e02801c8106400240c31000e0205001901c02001c0202001c0181000600410000003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x30a986f6839b42fea0b75056583b2c1b960a5304a98234c3f660f6b044d8d3c24a530ded0bfa839d252530b090fd9826b41bda0e6d0bfa82e241cea0f4906e58324c785308d3044d4b0a61b3209e506ec896c41ef12829840082c243fda1fb3057e8260c1bd6095304b98392c1d9609ad06f685fb41eea0e6d0bce82e241cca0cc906268db2616820cd49364c2d2c1796086b06da883c245930801058487fb413560dab05d585eac14a6095305a98234c18a61fb305a582f2c10d60b1b047582ccc2fd60db5194082d4441e20b810ffe8220c11020bbd0be082e741c1a0e6d05c48d2c44a1134498ff687ff411060f1d0bce826b41ee93f898fd98be2617123789873689e26135a0dec9dc4c2c243fda0e6d0bfa82e2418e60b53053583c742f3a09ad073a4862616122289073682e243f663a898529827ac65130afd04c148a261bda0a75063a8260c1a1a30b104f54a2261c660b509844c2c241cda370904648d4226e130b0905c482c4414e608d305f9820e45a130a65049c4d4261612250987a48324a721308c907a48c3c262131fed04c1836741e3a08d506ee8ebc4581239d107298cbc41aa52c0984718efc42f96095304398ffc416260dec9ff8c2c2411c60e6d06c68c7c277e30b09047182434161a0db507368332c1b1a08d305398c7c6171208c904a48384c2fda0b4d05e64ebc610560c2b1978c254c16a617cb04658858269e30b0905c48d2c41cca30f19fd885fb241e339b10ff64fdc61bba0f1c97b8c200416121fed062987ecc16960bcb1ce8822041b6a26b10be0838341bd60beb0486839b412a60b530ffe8d2c417120b1b079583c742fda0e65047e8324c19860d4305e64fec63fda0883064982e8c173a0bbc95d8c20041612099105c88de425b630c0d05d6837b24b633c4104dd4e6c6121a098306ee836741e393eb1879982b4c3fd626b18ff68360c17061ffd1be848ac6161217ed05a48282269630b090fd98e2c6175a0b889458c94c41ea130b1852982f2a41631ff905224fcc618020f0905bd833ec15360f9b064d8236c16b6238104c04d4c661c20c529298c27041aa1393184008314c11023f6104e089f425c630eb50684833ec74630f9b05ad4a8c6139a36d09918c7e941991223198708b84278630b130bf64b0c6139a21d09a18c26ac2f560a530469821ac2fd630d09fe8ce88410012fd184018df4611fa0f1c93e8c354477a31feb056983cca67a3080105508368411012dd185fd8266c1ef525d19ec08260273a3080104d083284110121d186298fb4614a609ab1b68c2ab42fd926d1878487f34116a2cd11168c22a419520a489668c300412120d0906908a3462f6209809868cca047ec120d1847183b346502375185c18384c1cc53b51875d8266c1275335186c68253246a309ab0529821ac7cc2239092a8c2d4c176539518400826ac2f560a5304698314c166628909328c234c2fd63f609528c2c241c660b3305298234c3f6617ab124882e2250a30c0105ec8376413d2085904c04de4617120de104404ee4618020e6106308260247231fed05d585eac16a608d3077985fac552131918ff6834cc1e660b53056983bcc3fd62a91866c82b6417060d830fee829741e39249184e683ab42fd9289185a883d4415223f1185f0822025e230f3314884dc4610020b090435829ac12d60a5305a982b4c1c660c7306698a44616a20f5105f087f8458c12e11840087fb418a6086b1fb082fac16a60ef3056c8336414d20e69044082c641e39201184d585eac14a608d3043585fac57c33e611fb04cf8613aa0eb491f0c2c2413d60deb05298254c3f6609731a7082e241c220cc89770c300411820cc11d70c26e4192a0ab89970c2ba417b122e18529838cc1ea12ce184d685fb269c30b090494834a4171128e18fd98c38614a609eb1fb0c3bf417052f618bd2831a4162a0d8b07c58294c16a6086b07798f9841eb1256187318c18417d5296185298362a62c30bcd0bf6485861b6a090c9f30c7fb4157a23209b30c2f6413b20bf904ac4a98612a60eca9930c35441ea23c6184e08220258c30b8905488220248c33ec104354e18613562ec10bd54c18616a60e1a9030c234c2f553fa185a982eaa5f430eb51bd0c2a6c16f527a194d08f5041ec60823063748e8618a60cd3052982b4c13d6096b16c04a68619c63d4107b182d8c1b860ca3060949a8612d60ad306694aa8617360a471ea048a86103a085b1c508316c1e0e0e9c9c50c338c19360d9b1a6082a6c17360ca304c38291c18260dc307b148c86137a0f1c9e90c3c2412120d0905b883ac41491292184458322c14a6095304f5831ac5b012621869a832d274430ea105d0822026443302107ac82bcc1de60a5305a9821ac17d62d809810c200447822d810435825ac14a60ad305798334c638123c18400827ac17d60a5305a98314c1de631c184408210419b13ec18529826aa5d830a530469821ac2fd62d809560c37a413d222c1874e8296413012cc18bee8360a69830c9b06cd82a6c1736098705238fd067a820b6297a0cf5041ec537418ff68302c10d60f1d076e88d0617ba0a789ea0c338c10a60f9306094950613d60b829ca0c3004103a0ae907748f90613022e41874e8d90610b60c5b07834e906153609069520c3c7464830a530435489061c760dd89e20c2a6c1c752c41849c82e0c3fe6095306f54a1061e1208db04dd829241bca0b789bc0c360c14f209eb15c0c294c18153381854d8236a470309091ec0c35c414912d819f4087fb26b030a9b04838a60273030a59074e4a606103a0e7d043e83a727d030d8305c187ff419fa0f1c9d40c2e641bb12a81854d8326a65031fed065e83af41e392c8185848238c1c5a092d06f64a2063fda0f1d0fee8236419b209c5047449c06161208e305f185f8c171123018584820fc163e0b889a80c207418fa17bd074e4a406191a09fd05c14840614fa1fbd074e4b80616b6360187cd82cea4c03081d064d8216c15360c5b071d83c1c17b20a7d074e4e00613020a4906cd82e6c15b5) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd9d05ce8260c68eb0c93101c837aa70eb08e304f58a31260eb3281065e821ac14d60a5305a98274c1c660e7304d5827ac11960db5151a8bad2736b2dd5048b8d2d41e9d21b595d28e3127d6b0de114d44bad618d60a6b04b58254c16a60ad30be5831cc19a638549a5acf984528a086b0535825ac14a60b530569838cc18e60cd317c24acd645920d50999ac252416992335840e8338c16f60cfb054d83e6c120e084705c38d8d41d392e3597ea82c226c6b0c131ea08228c16c52a358584821ac14d60a5305a985f4c1c6609ab05b58346c18e627d517eac2e445b620b8893eac200416120b5106a882e0472120b1096eac30041e060b6d06ac8245c432a31950435831ac14d6096b05298254c16a60ad304e9838cc1ce609ab04f585f2c18e608cb0669836d470aa17fd04418a89414262e3907cc82e645c4a26e906fe838ec12760d3b054d8266c17360c9b077d82fec2ff609810bda826341e221fd5057a4e15610020b0904718ae9413060b130789837b42fda3f69073682e24664a0b5106a8824342f820b810fd04c65665020cfe90cac268c7a4a2ba517b28294c18a61fb30ff68207419c60a13138a83074133a21251712824f412060dd91d628304a4e2b0801060082c241e121fed040e8338c1e060b6d078e8daa415ba0b9104c88b8941712088106fe83ba41c920d8105ec8980414920981071d824ec1a760b3b06f282e641536099b05cd83e6c5c722841052d83bec190e084705fd8381c1cf617fb05c382c0c1b2617b51ea082d8c12c61fc307ae821b411ea0ef504c683ce4166a0f95051483c825ecb1fed040e8238c19c609ab04f58260c1b3a0b13078e8284c2fda0add05668b8941dd20bd9071d82cec1e760a9b07cd8316c12f6084705c382bec18263d4107b182d8c1eba0d93171c87f7c1732262095d2c2c243fda08e30435831ac14d6096b05298254c16a60ad304e9838cc1ce609ab05b5827ac2f960c7304658334c13060db506ce82c4c1e260bbd06f685fb41bba0e6d048682e24664b099115d88a6a27a4b17fd0ffe8849410d60a5305b58e4e4177921258ff68e4e41e392e25840e83a74603229b904834a8961802086b05298346c14262e3907cc82e644dd230191ca0838ec12760dfd076a82a6c13360c9b077d83aec17f6088704c085ed419ba0f11077a8250c1b7208ad05d28324a758b0e3b054d8211a658b0dd912d882de2798b0f911c628294c498b39d913644e31613d635f89462c2c4c130530c59e828b914428a0a031b828d8144a8a3e6106de821ac192e0a5314a28a2224a8b36f919408373a528b3e6113508cf42428b0d8f06de821ba5c8b09a31bc28363c7cc2086b0535825ac14a60b530569838cc18e60cd31a708279c67a22f859adc82d426f0b0a031b828ba1414a609f306058252c16960bcb043587f641b6a3e6119cc83e4415cd2e858400838cc14960a2b0695826ac13d6091707c882d441aa20b811884825ac6df20ad306698cf426e0b1fed040a8d3843f6608731a82829ca7a0b0d5913028a8126a0b0a5304a98234c13d60a0b05f98a8643fb223409b02c3e44122d2605848b83e44175d2a059b7c8ca0457f209eb052987ecc13e60c0b04a582d2c179634e10fec836d473b2339904f34afe6122e0f291afc8294c743226c89afcc5f4c1c6617f30525828ac1a5609ab068d8e2e26df308010584821ac18d60a6b04b58294c12a60b53056985f4c1c6609ab05b58346c14160d4b0be5831cc1be608cb06698d3843fb20db519cc8279c16a20d5105c082c4411020f49046485f042fda090d0ffe8fec278f3081d046d82b6c49320a9b05cd838ec160e0bd906ec83ba4730127b9879489ac413d60a53062987ecc67a235b995d883d424b7308db124c8a6e615360b991120486e61ec63eb98fe183a725d730a0306c1827ac14a609f306058252c16960bcb0fec836d4673138b9840082c243fda0b5106a882e0462120b11050187ff4110608c9078e837b43f3a0b9d18444e4e61426099d171c82e641f323018971cc338c1bb20e3b054d826ec108e0cf91e1cc2f9418252c398ff689fa413060e750ffe85e741e39203984a982c6a7fb30e330565826ac1aa2081110c487ff411063b889eecc2a6c1f36084705c38fd0273b308010584827ac1bd60beb0bf587fac14a6095305a98234c15a60c530fd982d2c17961fd3058d8374c11d617ab0799836d416a20d511ce882e0416221fa1044485f04121a1ffd1a784a56610020f2905a88354417022c5913588e96613d617eb05298234c2f562f70962cc2c245b0238610408827ac14a63f88902cc399419253f99840087fb419920f750526839746d91339984008d6643fd93d9985f6839b4793135998501839e4121a0c3d0510828d243330f2306314fa6610d60a6b052982d4c13560c730bf682eb446013c9984f58f46414a634b0924cc300411b60adb054d82e6c1c760d9b13344dc663fda08fd11f482e0a563309ad1e8c4cc6669c20bec918cc2bf417053d1984f585fac14a608d30fd985eac69c217ec908cc5f343f7d3e1984f98302c3fb20978930ccc9a411b53a19850182eba54331fed068a8d38413060d8306398367416a60a6b078e4c066103a3941074e82f647882090693f4c26ac13d60ded0bfa8260a47d30b9d06494f7a6176a0a5305a54d7a63fda09ab06d58294c12a6086b076583c7419fa0b749374c2f641bb20f991ca04cba665020ebd04358294c14960acb04d5839d42fda0ecd066a4fda665020dcd1bb4c21ac7d8217ec9db4c3d8c1f360b8699b4c3004103a0ce305218390c1e5e0d6304c382e1c15360f9b064d82cec4cd332e104c04e9a613020be9074e4c9a6153609869134c266c1b0d3c6985fc85fe4179d3469850b835841ecd38698bd58234c2fd632889034c7fb41796086b1fb8828324f530cd504268324a57530c9b074d82a6c13360abb06dd83ae41e2a08f894d4c20041ea20cc904f883e043f4136a98ff682d2c1796086b06da83c741bba090c9654c26ac2f560a53046985fac4d91) (ReplayFast.packedGroup 6 0x1ffd0bce8f6327dc71fed050e8347468060bbd07658254c1ed522e3841b83a9c71f92ce38ff6826ac1b560bab0bd587eac14a6095305a98234c15a60ab30fd982dcc19e60e0b04458306c3fa60ecb058d8374c166617eb06258e7f46806098318018c08c14060c030ffe826f42f3a0e7507ba826d4101a17f51b8c85f941cca086505328e68c10020911158682d441a021fa09cd1c200416120a01070082a6417121ff91151830a275470afb062d83cea65470d61057348a8e1a46084507384b28e1b1a0b4c9a51c3054714524a39530837aa714731231a918254c1d960c6b058d8d00c1efe1fed11f487fb41e3a30231f7e85fb26a470b2b06d585fb43f460bcc9891c327c14be1fed16118219c73fa0dcb1ba18234c173a089b06494b08e1efe2bc318118b204106e38fc9811c7fb4135617ab05298234c10d617eb16a14af0e10020b090ff6826f42f3a0b9d19618334413a20b4d0715824ac12a60b5306d5837ac1396357c9961ce30c1cea0ecb04a9836ac590238cc9c61c26d4679a0dab04a982c6c19252f43852989fa26e871fed056583b2c14a609530435837ac5a870f1d0ffe8260a4a870b8304f5837ac17d617eb05298254c16a608d30fd9821ac12e60ecb071582c6c1e560e1b042585eac59020ded0bf6839b473fa37fd1a018f40c182a0c9f16c14f60e128a0c2496c1ce60c179a17a306494e60e3fda3a8307ba82d54189a0f1d066483cdc4e013a83840082c243fda2b0318418334413a20f3705a68330c1e393083858487fb411c6297d05c483e0c188633349581c7fb416aa0f7f078e4f40e60060801058487fb474060f7f1c7e83c7419a209d105aa8330c16993a038ff68238c179a35fd07c18210c18c53403840087fb418aa0a55073a4c00e161208e3065282a94162937fd8ff6824741a3a3dfc95fec20041cea094105ba4f7f611c60de31afec20dc52f925fd84238304a73fb0801058482d8419c20b749f7ec7ff4197a098305e682fac16a60f2a997ec7fb454820a4b0565827ac19aa257c9c7ecb38452fa0f0f19e6483f644d20c069fbec338c19360d9b054d82e6c130e0a4706098f5046d192d7d855188a826afb0afd12bec94a41305397d85fc8f13252fb22dd1b9e8b9f41e1e2b3c973ec200416121fed060a83c3c524223a11f4e8b6043f8a0cc50be2827ac1bd60beb05298254c16a60d6b060d825cc1c960ecb058d83cac417a0afd04d6837b419260e6d059182e24465a08811e5e82c641e3a0cc305e64f2f63fda0bcd0661821341e3a2529061a828f2417b0a6d06f6832b41799373d9e6e87eca4e7b0b5305f588c62567b0801058487fb4524223a11f4e8b60413d60deb05f58294c12a60b530fd9825cc11e60e4b076582c6c1de60f2b18ee8a7741e3a378905c4836b415fa0e65064988cb411020b19066c83d647fa20bcd1fcc83b0c1c2208e894eec33f4685931dd87668ab7419fa3add06d68350c40b13add97c482c2255bb1fed1a6e83c7245bb086b1e6ec294c15fa25409a6ec2c243fda1ffd06c1827ac1bd60beb0bf58294c12a60b53046987ecc1d160bcb06b58392c1d960b1b07798386c1096205d191083464107a0e1906318be24161208e30444836b41bda0a6d07728344c1629205d840082c2414020b19061a83354147a0cd906d182704161a0afd04d6839b41eea0c9307a482e227d3b0801058487fb47a5a0afd04d682e0c1bda09eb06f582fac2fd60e6d05298254c16a608d3076987ecc19e609f306058382c1d160bcb0435835ac18360973047983c2c1c960ecb040d82c6c1ba60bb3054583cac10960b8907328324c465a08811d3687f9479da0c1d0ffe830d47bda0da3051e83c6411320ee49ef6cabb411320a3d05c289bb4179a084d1fcc839d410221ff5195649bb654622d2d04e14abb616460ee5078c828f279db0801058487fb41e3a0ac306a18330c1cba1ff9069183dd44a520e750708825243fea1fd910b682f342fe20a710610839e41dc9216d84008370417820e79052283b9274db1fed058a85e8c7b5a0f1d0661839741eea2529073a8384417ea1ff50fec825e4179a0bf1056283bc419320e209ed6c7fb4183a1ffd061a8a2b41eea0e75040887fd4455a0a3d059182b141d0a32ad843083882455b089912568a8c41d860c249256c270c1b8a0bcc9456c2004109a09c304628381416460cc9051e821d41042090c9196c28447f313d2d85718238a5a5b08010584839b41eda0b890432830c4162a23e106648284411020b69061a82264120a0d85051e4d0b616121fed04d6837b41cda0b8907328324c1986095d05e68ff4415b133cd840082c24719a3e61055e826f410d60a53052582b2c1a3624f504418b384135a0ded13f4894a477120b7504a083d244f5138cd8ff68a6343ffa08831726820046502086b052982b2c135a30a913f4894a4128232e892a6c30041e120dd105e8838241d2d3e4d994082f325c9b3d8d0bce82e7459ea0a530565826b44a513c4d86cc83762589b0dd9171c82cec10a60bc31db44c136103a0c9b042d8d30415360c5b071d83c1c1bb2238d859e83a727b1b1fed078e82ef410d60a5305b54a636122e3a8918464863617260c129f46c5fe41dcd2e8d8fe1823326d1b0bc307b149a361c763dd9059d4aa36103a0ce305218cda43f5e0d6305cc82e1c6c020dd89846c2c243f6609ad06f6839b45052081105c44ac3610020b090ff687ff4110633f504d5836ac2f560a5304a98234c18a61fb305b9821ac1d960b1b059985fac1e3a344904d685f84576208111b8c8220416a20b891dc485f941b820c2899fac7fb47dea0f1d0bce82e7459ea0a530565827ac135a2c389f7ac21ac14d60a5305a9831cc5c6a3fd913c448bd61d7e0dbd06a74b3d6525209ad1854493d67512086a9c7ac7ed4618a2b75107ac3ca4122d3f7584d58e1d42fd9377587368e2c24eeb32811f308373a56eb237506bf8e6d246eb0f09067183a94134a0da50ff38d2d4189e3675171283e646589367586fe83ba417b23b51065c4c9d63fda))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x29fb856c8912c19b121fb95bd8294c135609eb05c18edec122e33d107298354c19a6095305a982b4c15560c7304b58a6ea7ef70ce304238351c4319277b99c08a74a76f732bb125d4adee18a61fb30655821ac73762351194d8245c10020b0904718ea4c1ea227b91fdd87f2417120de107a48220410420cd9077982d4c1f160b1504c98f56a7f7708010584837b411920b89054885f2411020e41056c83bcc16a6270a9cddccf44122d29bb84718d3844d620ae305898db6c4e1526bb84a8835c467352abb847e82e0a65771fed0579827ac19b21fdd06c1492ee11c60ae306f18d0ec170609eb06f582fac14a6095305a98314c3f660cf3074582d2c17961fcb04358306c19660973071583bcc1e560e1b1a7082b6419b2298b0bf28932a68771fed0471823f41e260b13078e821ac18d60a6b04b58294c12a60b530569839cc15e60d8b04c5831cc19a60ad9066c8d3845db7364b058a4db6e7ab60dec936dc238c13c60a5f047182b8c1bc62d5b19ad8936e161208e305898224c170617eb1e4c8234c109617ab1c8582c5266b717ed14cd8245a7ab7258b05844b56e11c609291a708f2643f660873063982e0c14a6095305a982c4c13560aab053583bb44d620d6c9a2dcf0c41705245b8529827ac14363750982dcc1841cc5205b8fd9831cc14a60b5304f58286c14d620d099cdc356c15760c7b05bd837ec140e219b1e4d4a66e13562feb11a84866e175e0df904974ba6e155e0df9041749a6e11c63875154dc2b8c1c05329b87198c90463213c9b85d7830045356099b074d8336c13f60d0706238260453a63beb158d4ec6e1bc608e2958dcb46c7a36336b13f54f46e1f1a3e1a968dc30bc1e5e0a2f04178d4041d1a3b9119f04f86e11fe081d05b683a747a820f9505b28359410da0f3f0fea83c441bfa0ef504fa85ed41d1a1fde97f5c294c18a633d093f5c93ac43d53beb86008207419c60d7d05be832fc165e2ee10788834241e820ab890f5c20741d3a3d4107ca820bc17be17e905b2825941aca0f1106fe8f1aa49d70c011dc8834242f620ac1063f82cfc137e35011db5c3a341d692b6b854d82aea66d70bbf055f87ebc127e0f2f053f837e41d1a0ad51e958a6ac1536099b06ad82dec1d360cdb1dc889b4278d70c01040e8faac105e0bdf055785f7c1bf23d2b054d8201c5356099b074d87fec1a0e098105c683a742f6217d510d54a6ae14760dbb1a95486ae3f860ccc9f55c2db46796382b06d782cfc137e0e2f06fc83a347a560a9b055d837ec140e0a8704c3836e410da0e951295827d41daa0f35071183d8a7a570c3b04dd8d4ae1cb20cf89295c30045c560cf9072c830ec74560a3a9715c300413760dbb1d15c2a6c13360d5b06fd83a6c1a1209f505608260270570c0118e98c42c6a020907078382a6c18b60d5b042d8ee4a67970a9504ca8a74c11b60cdb076d82a6c13360f9b055d828ec1b760cbb06dc8396418720b7905e748b2e162608e29e65c2d4c14d52ccb8604892cc17d924cb9b2583db410020b090ff68238c6962091304d682ab416260ae5047285f241b6a214b060e8266414420e0d11c54852e3fda0f1d041e8e62a6c9708010584837b410520b891bc9822041a820e4106644912e10020f5105a88390466e5204b840082c2419a20ad10bf882a5a771709091e9083dc41301238b9a3a83b94155a370b1a854962e10520d6c9cc5c318c1799298b840087fb411c60f1d047e835a41aba096904ae82e0c110217eb048c8234c10960b150449839947a3208b116518dc2e43320bcc9385c238c1f160beb058a88c2e1e260b829e85c31a42f4a0d049a85c2c2446e6390b841482fb252170e99063c4c42e18020f09040e8cb4c71e60d09048485ec41b62098106b88c7ca5817081d06ad83d6c15360c5b04838211c1f0e3d4105b18a68415460e9c95f9c280c1f220b5107198294c7c3135f3840083d4416a209911f884c7ce149208db056d8276c15360b9b062d8261c160e0e471e79cf5041ec61fc305e18adca71e7081d06ad83d6c73260a9b062d87f0c1786090715b9c9b4c1d39337384108220246e709ab05d585eac14a60b530469833ac1de617eb066c8360c10f20e029339c7ecc10e60a5304a9826ac15560d6d06f64d1ce10020b09116982d443f920a9106f68220413560a5306294eece1612084b06258234c15a60b330fd582d4473671fc906f64a6ce12a60e5298d9c38cc13d60b5106068360a6d670801042082da275670c29052982dca65670b1514b08314a79670c2104404b2ce14a61fb29a59c5fb449673fa105d94e2ce14be0b090ff68238c4a660e2d06968323c5902386106d58c08c12a6179d0765839d24a670f0f064f8a4ce746638fd18118e184137a386915868245a74670801058482d8419c222e30ff68c08c183a09ad1af44a0ce4eea0e2506f7480ce1802081d05fc82f641bb20f9905cc8e9a267a70bbb043d8301416892dd386008258414c209809ce9c26b47b2529d3916883c2263a73b91042d8dd4c65a52ed38616820b42fbd26d3867183e1c1c8e36349969cf34c103922d38bf083d4279a70c9b042d8fdf469820a9b062d83e4c114609870783886e26ea70c5b07838d40276a708c50bd282c5266a7081d064d8366c10b60a9b05cd8316c130e0a4707838f50464a60b631fbe83d8c11463eb89929c8404103922538400827ac3fd60a5305698314c1e66088104c882d427f270b331030837b26f270919050c83b92772709810bd883422672738611c7e48e4e750226e89ec9c3c3c4a8634a307bf8ca4a73270d5b07ad82a6c18b6084707c38bd026d270b2b06d58c582752733d105a84aa4e166232309949ca84c197a0dbd075e8ec4c604617ed076687fb46e860f1d197e821ac5e862bfc9d89c20043fda0c5505138335c123e095f1a0182b2c1d960a5304a9836ac1bd617ed04c182e8c59e92a1396718b2046fc609bd052f8f9846e86086b1cfe8294c1b163003041b8cf326fc71fed1f7188b8c60060b8b04258254c11a60ecb0bf58260c4afa) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xcb30ff982ecc3fd61ff104c182ac41dba0e0305008350414820e99063c82ce43fb12faf93578fcba6f5f21cf0604895441a652baf840082c24162a0d8b04258294c11a60c5305998873c1ea209c905488fb3c110126af99698cabc555f3037067b4cabe695e09171e57c2a34495e0bec9a57c27343f7d24af858487f24439e3d4f0fdf482be68d217b69f97cb74c1e9d2f2f858482af47cc2086b0635829ac14a6095305a9838cc13660d8b0575831cc1712222f1d17837b44c5f0a8d048b4e8be16121fc910e78245a445f2dcf0546823b4405e09c50be28f73c476e0de69017c2c24479e0b1506e483024155a3dcf196987efa479f089304714f73e77220f6696e7c245c11c634b510e78e1d41b222a9a90e7c2a3416a13ecf84008238c148217f105d982d4c1f160bab058a8224c1bd934cf840085fc4162a1fc10672825c2419f0c1506f8833225e9f339907724dd3e135617ab05298234c18a60b331ca74f53e614e0b3296a7c2c2411122a511ca7c2c2416a20f5114e38232469652e4f84e482a44770e1ff09d27c7ecc10e60a5304a9838cc135609eb055582d4417da17ed11658260c181a26c69bc7c9e1c17d9278f86c88380a771f0b0904a483d241609238f86f68f63e162a099306b64d63e7d32328092c7c238c171208c918c7c37b415c60d6c9f47c259419d20a849b47c936c2fd9268f860488ac417920b889947c207419c6360f06bf88c3c193a0a9d05218390c14ce0ab706fb824fc3ffe0d631dc88aa04130d230f867f833bc134e0b7f072f8223c19ee0a9f11db830dc77221fde9b07c223c4c1f081d06718b7dc193a0a43072187f8c10260a67055b837dc13de1fff06b18261c1f0e0a9b062d8326c11b60f5b1efbca74c672d2df7872f8269c19ee315705bf833fc19de0d7f054f8dbde72ee081c937bcb3dc19ed3af791db8b74a55ef0c01040e8261c412e0b86967bce3dc114a0b2506e74e3de111e2db6947bc2074172a099514e98236c15b60a9b05cd838ec130e0b0705ec8376416c62b8707b14e5de44ee0b9514e98236c15b609db054d82e6c18b6098705838c25a44ef22571ea088a5c6f2e081d06ad8261c672e0f63056d8276c104617c305cd8316c160e2b7291dbc366c5542229696dbcff5c636e2c370bcf835841c9d31b7840e8badc193a2c36975bcb0dc18020f09040e825541aaa0d2704eb8347c2f3e0f5f066f8377c1502089d0727825bc75ce0cb505bd833ec15f60a9b07cd8316c11b60c3b042382d6c170e0f3b14e98f50412120d0907b1826c4110a0a4905b88d982586f303717eb4d0de187e0d6106674e0de10ae0d6105eb4c0de3fbe0d6107a74ff5e644e0cfe97ebc207419c62d5705ca8265443ae0a430ff18204c14ce0ab70fff8a75e1ec6261914e94875e62ae2cd706bf8269c16fe0cef040e83d3c153e271714e94b35e1802081d06e785ffc12ce0bff05cf837bc53a608db056d82a6c17360e3b06cd82c1c7c2d2d57867f823fc62ae09a7172b83d3a62af0f09042483124502d2e5785bf8d95e1afe0cef054f8fe5c7a82225784238291c1c8e0a9b05cd8316c1ab60d9b04ed8ce5a7f2f22971ccb8de5e153608db04838d85c672f0c010784824241a120bb104d889742732f0c0106ad838ec130e0909068483d8c1762088504c08248413b12297840e8326c10b60a9b062d8261c1e0e30979c6383d8a412f0a9b07cd8241c16763e16938bc236c15b60a9b05cd838ec130e0b0705ec8376416c60de911c64c45e68d232a304a74f85e17b22ac106ec4d85e1eb60c5b1a634e85e10d60a6b052982d4c13560c73198c4d05e1b560953058d8d39a502f0b37072b826dc4a9a0d5b07ad82a6c18b609071a634cf9e3fda0d9d0fce824e25bcf233519c34d79e2f620db11f984e79e1dfa0c9294f3c31943fc20e3890f3c2a6c1f360c9b059d8a1424dcf0efd16844eb9e1bbe0c2d04bb4cb9e158e0c2d07334f39e152e0c2d075b4d39e71ce0efd04c14e39e3fda0883076e83c74173a0aad05328324a4ecf1fed0471839946e320f1d18b383b741c26098292b3cfb4410d53967847e8330c19253167840082c247c4e094906988c9824ccf080119e88a20411b22267872083d4278cf0ec70fe682a9a68cf1fed047182e0c1b060b13047e8384c2fda0f1d05d585f7416a628a699d3c2bf456320b829ed3c2c243fda08e305f585fac7a323c9905a98234c12260e1b0bd58218c17da0f230fe48200c107a0d789a53c238c494f09ab04f58d16a514f0e1b04314c29e11a617ab15184fc9e105e0aaf0ff7835bc129e2e9b04f28366412ca0ce9067c836e456d609ba9493cbb4c1aee17cd047b4f89e10020f4d06648250411a93a2793e38a89e155a3c269913c33dc185a1fde9e13c5fb47a3209ab06d582e0c14a609530fe58392c1c560d8d15e349f1e19ee082d0fdf4af1e100208e3116382bf41c260e4d06a682d0411a929c7840082c241bc20949044087f043fe126c785848238c1d261fc906b648b1e3fda0c5d042e83932698f081d1cc98e31e2f86082315b94c31e1b8a17c5072b8215c12ca097d1ea34ed1e16a60bb305044cd1e14a61fb305c44f51e16da08f10562837142f8a082506ab8395c10ae09b7067485fe4190a17bb0fdd82a6c133608470bed824ec14f60d871ea082aa41db20b6306a283e524f0f1fc905a84ee1e1482088095c3c237447193387856a8edaa470f3f611ec3c2004161209eb0ff58294c15a60c530fd98bc427d0f08010584827ac3fd60a5305698314c3f660f3312434b21e170624a306ba4921e1ea2370705a84a21e10020b0914a28ea4c1ea2370791698204458c13b07988382c22560f08db056d8276c15360b9b062d8261c160e0e471a034c41e3f920d91134d837b25c0f09df13ba8325c10d6294511704c81e17120893041482c52580f2ffb1c034d01e103a08a51e794e01e114a310a9403c9b6c12fe3b1b052f8cfea5ff708a518e94dfee1b623d8093fdc35941b6217ad05644cfee41ea21fa91fdc27ac17d60a5305a98314c1de6) (ReplayFast.packedGroup 6 0xd82a488c846419fd7111857383c94192d6111877482ba445817e11841285f141b9d6e1186ec8316410b23a68ab08c261c43ce0b86a308c238c97820f450ff283054104a17c505628371415c64c10ae08c29e4570275c0a608c223c153e08010ff693284123a0b1d056e82eb4d3c209ab06d585eace5420a5304a98234c159a0bf10629825cc166617eb10678873cb54209e106f087f8419220f7d044083b041d2252e1045e8360c2ffa52611f935a786492217ed06f682b3417e27ce10529832ac10d60d6d0ffe98b8457e652e1045e8360c7d62225306f083d42a5c308ff2fb058b861dfa3d8704c15f3861c6609eb07a88873c13c20de10ff08204419225aa107be8284cbcc20d83045e823fc92c25f6187a78f1a41cbe09a705bf833fc18020f090fef9f5841ba217d1062483e24618e0c56beb0c35fc19de23b716e98abdc125e0baf060f8b89450a23ac513d05258610020f910748835b4110229b3055557986100217fd040187ff47e4e0d6d05558254c1ca60881076090184a4c37c6104e7825f43ffd7c61840e83d3c12fa3c69073e8377c2ffe09b704b3822bc1bde0e9d04b28e50495020906a030c3d3c78d20e5f04d3830dc103a0ce33750823fca2022dd3064d8366c10b60a9b05cd8316c100e0987052383c1cf3420b7d05978aea42f5d79a187848207419c60e9d13d082cb41e5a08bf043f83b545d196ea1bb508cda43ffd76a185bf835fc175e0c1f06cc8b8e2b5431fed04c183b74170572a184d585eac14a608d3062982ccc73a2394ea650c3dfc3fda6821070e97c8413560dab0bd58294c12a608d31a5882c6c2fd63718af90d890416120bf124909ec84119222e11a585ec861bda327506c1827ac1bd60beb0ff58294c12a60b5305698314c3f660cab04b98374c1e660d6d19928873a92430b090ff69f08411060b9d23108294c1c660b6b068d83d4411923fb0a310c32ac69620ded0649835b416362db104a9824cc439d7c21ac108294c1956086b1a58837b41ada3eb116d88a562b04309eb155d5a0863fda0f0f078e8f63410d60c6b04b582eb414a609530569826ac15560cd306f68e74463660d6ca5e0c3c3c8b8173c185ec838ec12760a9b04cd82eec3f760a051f475d70616d609eb05de8360a8b830f7f28e087f7ab3831fe10632834e293830a5306298e742a3831fed2e208e7442f4209a106298394c1aa60f5306698b0c414a6095305a98234c15a60e3307b985fcc16160d8b052582b2c135609eb068d8322c13160aab0639837cc11960d0b04b59090478fe5a4104c1836741e3a0cd505ee82774c68275410408836b412ea357d05da58d0611c60c310fd28384c1dfa0b6907825d5063ff20f6928a087f8418ca29e706a882c5417720838a8a0c238c175a3f7506f682bc415c60e650522835b4162a0ee507c8886d2b4831fed076e8f634175a0e651b8c58906175a17eca120c373465023466ae20c200416123b3f151f89244159a0dcd1e7f822f4c4020c5307298354c19a60a5304a982d4c15a60e3304d983dcc16160d8b04f58346c1d660aab0639825ac1ea221cf1f30827841bc21fe10408825241e9208c9064885fc4699e0b1506f687f041ada09711b8c837d41f222e3504c282da41306090507be9ca041cbe7080a540cadac1b717281860082074175217a90fd48371c172e090f074785fdc3fee0c0f1d708f1a415760a9b14205c206134e5b010bff87ffc136e0dcf075f821bc115e283328808f1a44b722b74ad80da404186e0f4f040e8338c1e4a3c6936808390c55196d0185bf91404125e0baf06bf8bd928a030f1f0be788dd4195d6901861b823fccc02510186e7837bc115e2dd31e348259419d20db915b58326acc035a01069283c94171d5a0187a7833bc1afe0a9f05bf8ebdac4030801058487fb411c62fbf1ebf838cc12660d33059983ccc14a6095305a98234c15a609f3060583a2c12960b4b05e5832ac10d60973072583b2c163608eb042587fac7cc234b106f68cbfc2fe20d49041882c5458fe0880997fc33c41cca3ebe9e7fce5fc5f7e3d7f071983ccc14a60ad30655821ac3fd626b106c18edfe66fe34b106f64cdfe11c60e9306b64f5fe16120f51105f825242fe1397f86298394c1aa60cd305298254c16a60ad304f582aac18e6227f84b58f1fe53760b82963fc264c1ada371904c882ef419aa0edd1abe89b225f7f0b090471826cc17660a5305a987ecc19560d3307c583d44439e0f4904648aec4471d3ebf858a8200411c60cc906f6837843fc2081104c9822043fb20db506b687f0414e22f4e905fc20041ea221cf06f087f0411013b3f840082c2413560bab0bd58294c16a608d3062982ecc16660f5110e783784129208810fe085fc2547f374f058485fb4456208c905d983d4416a60d32941fcaabc695e2f5f05468b3bc19360d9b1a6088edc15360b9b04c38291c7a820f6316be8250c1c2e26ef1b6f82d1c693d36df8ff683ab414620a0904d9836cc14a609530fe5825cc1c960e2b058d8e67c2f3a0f4c97afc7efc10020b0910af83d84178e2dd305a388edc439e1fc70699838c41b8a3b4690afcd27c58622d4f048b4d97e10020b091f30821ac18d60a5304a9838cc1b1609ab05558245c151a21cf07a883d84693e34b5044483d2411920ded12cf827142f8a230e92cfcf63c11c5399f875682004191a0a83154f8b28c11aa09411d4fc399419912a9f858482d241a920c929e4fc2a5c2f8a204a9a4fc200416123c1f04d582eac2f560a5305a98234c18a61fb3043582ecc16660b891f308245c151a21cf07a88272415220881052083d3c1ac22dd31969833dc695e1ff09e0fc2c245e5e2aaf17d782e243f660c73052982d4c1c6609b306a98245c57df0a8d10e783d447e5e0d9b1a6088edc65a60b9b1a578291c7a822d7d157789bbe158a0dc506374abbe10020c09050487f04770d2cef96e982b9a69df0801058487fb411c60bc90fe4825b41cda0f6d10e7838cc12660d3307998f53c16260a5304a982d4c15a60cf304f98302c19d6)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbcf077e8d7ccc5c25aa10701510a610020e91044082f84125d482987848338ccb920b2d07968357c162e0d2f2744820941b8a0bff0777830fca79217ed04d58b2ccab1153c984d682ab4117e087f061182b542f9a0f63107e82332cb930f7f2e648245ca5921fcf0471907243f660a5312535072611c656490bf682c4c170609eb05f587fac14a60b5305698314c17660f33312454b2614be62c991c38d4c473a17cc98fdc83542b9930a5f0ff68238ce2921fb30439831cc14a6095305a9838cc136617f304d582bac1aa60a6b0bf682fb4650209171ce89b22416a20edd07498db44181a3d8d04d68380c133a1f9d050987ee4b91208af0417828bc1c5e0c2f0be68afbc5bcd7149b8c487f94182a082506e282b14142609172124824baac9309ab05d585eac14a60b5304698314c17660b333124ce744f5e14249858483bf4ab1217ed05f682eb4135a0aad063682e2469de0e6d2ad88228473a20c530529827ac13065aa10bfe8f634133a7d89069f83afc1cfe0e1f0bdf8ce1c16f60a9b30988fdeafb1323350fef9b6261e7e0dbf3ac4cce1c3f7d55898584826ace5420a5305c48314c73a23950b8c4d3a24122d51899fb48ca0410d63a1705298362cc5114e89b0788e74418a60d53052982d4c1b1609ab063985fb417da628985848238c175a3206ae44c2be44dcd6c89be7883d141c2a1fe5060a85f14104a0dc505629f7c42fda0bed2684822f41b0609eb05f587fac14a60b5305698314c3f660bb3079983d3cba127d0904ef9ebc4192d7d0984be87f7aba13098f04be8343a9a130b7f07a78223c134e0a9f061b87f7c122e0a5f05849bfc4bc12098f280495fc2bc1308ff072f820043fda5c091b6895fc4922209a906d482a3c1c1e0a0f1bc09eec417f2080eae04c35fc801208010ff682fe4e01209a906d483874163a5c1104075c026161250099a779fdc417114009860f833bcefe27bb0b7f8c2c2411125990bbf8ca8c4ab6157f186c1827ac17d61feb1d278294c16a60ad3062982ecc1e667af0bef8c7fb413560bab0bd58294c16a608d3062987ecc176608eb059985fac1b06098306ce9bbc41a3a0bbcb778c7fb4ade20b1d05de55bc6f5e20916b378c307cf7620ceebd78c20041612394f10e783d445c9e0b88b178c2aac7a5a0d6cbe78c297c1e1e60f1048b533c6bee23a17077c97dc446a2086b05358294c16a609b30639926c2c1e309f93138503c665020a62bfb8c27e4749d5f71877c8f984e3614f7184fc8245aeee3080105c0831041ae94771856d8f1e417360b0714c052dc611e60f0b38b854dc61c760d9b05838a60440655d718ffc83e12dae30b091d498cf443f920f51046482e22f2e317cd1969565c6185a2276b4b8c3764a5220bd8b8b8cdacc1e095171854d8241c64a5417185c082c42fce30b090719826ac6f1d4e718584821ac14d60a5305a9838cc1b160c7310e782c542f920b88b138ca8fc9e2142719fe897642f8e329811b208b74ad8e322a13fd8531c617067471ad508f632a8e30c01040e8236c15b60a9b05cd838ec1b360b07370882f6280e30c2d3fd8cb02cde215fb1840e82f641bb2285106f4831645c8147b186168dbdaf7637c5116e98a144ac220e3b134682a6c19460aa329989be42db63292705fb536c668ce24db1e8c556c692221fdeb2d8c20941cc545b1873f87f341a7d59b18fef87f343f7d49b1934782c22e36341d105668327c1e1e097f2f98835fc111e5cb107a287f142f8a09c5066292cc2d5633e87118c52ac65fa21fecb958d8544115d52b185c88873c1c6632411f58572c646a2329b24588245ae9630b9110e7552c6180238010784512c63f7e78b18766833fab1630c69249882b6291630b092bc888fec439e0b8930e882e0abe630b0904449a8c41e8a1fc50be282714198a0d7f044792cc6186e4d31067f54cc6103a0ce304838211c1d3a0a230609534c61cbe0cf7047f833bc153e09a705bf905443fbd4931877982d4c17d63f60b098c207419c60907042383a741d460c12bb18c291c1c8e0b9b062d8366c13b64250b518c8d4411c65dd105a98354c1de60a6b056c83364dfa20b8304f5837ac2fd60a5304a98234c3f660e8b04b98212c175a0ae307328bb6adfa308010ff68238c14ba0f1d0fee82c641b06088106f5839041a82095304b982c4c753d5dd1875582fac1b060b8322e88294cd3a145d184718caec15c6343ab4e8c21ac4d623b7eb8e8c2c24439e61d191658e6ca83a308010ff695b441d5209a93f2882362ada308e321689ab441bc652d0ad68c22444ff56ad19640837fc3f8a2350a968d7e443f8a0cfea168dd3441e8a08a538288ec6cbf2174d1861b9034491a270511d8d97e442f8a3a26a468c23c4185a083f064f8e89a81a35f5107af91d42bea30c013ba883a048ea17751847f92d441a3e475186bf823fc111e0a9f39a852d461cbe7351b628915442f4e0aff164088d44138a0cc505778287caca2083ea2a8c327cbf2209c5066287f7c134e0b7f30a8c33bc82a35651060f5f94611c60ef305a982eac17d6345aab28df144772236f71a808241c160e0a9b05cd8356c15b6425194e99bc42f8a3085b1ba988edad8a370512028829dc2f8a300306c583e2c14a60b53062997642e0a30af7164085f1446a14051867b85f14bf2323511b475be46120e08471a808bd02af231fb306398294c16a60d5331c85ae4613d631b305c188b2c1bd96391871982bcc53f57d919bfd8e0aabb23080105d983bcc14120c09056c833641a823cb2acc8c39248c220916a4c8c39248c21719186ad8e904103a0d5b05ad83d6c73260a9b07cd8316c108e0b3b07c38f50417b20dd915c382d8aa5230c0115608207285231fc905f65f24618020f0914c087f34120e0b07078382a6c17360c5b06ad82b6c10b629d30524824241a120d7114685bc4677160c00a788c2c2486220b890fd9831cc14a60b530719826cc1aa60f5115778873a86230b09228882fb4599617ab04e48234c166621cea288c2c2417921fc91bd75a44666fe) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x907058382a6c17360d5b056d9a5e48af27b79059483ca41ecd7b79b9bc82a5c104a0dcd361c5cde692b20cf6a9bcc20046726290104fe83044f6b209eb06208294c72616579abdc8f1828af30bf7075b82ca492b1697994e9833fc82f20acd303c966c282f30d09273c912c4c0f21fbea73cc36c4f92176798746929e41c6a0aa3062c82ad46f4233d2a53cc300445426c7104c08236c13aa2fa0ae3cc2ab472cd6c79a4ac9dc6298f3080105848334415a20809054b5e1e611b60adb23b882a6c1736537105e7581e612fe7fb8a03cd986472f97fb9bddc834541d4e0c9f041b9b6e2af730801042082e041c717bb9864f820dcd7730ea739dc52ee665020d3eb9dcc2d0c155a76690bf68385460b60baab6dcc24a41a5209153bec556e612fa0cb4b2dcc295c2f4a74d8bcdcc9cf4176559b987a787f14122e5ab9395c82c2413124039071983ccc14a60ad30655821ac3fd63eb1348856ae6e57240391de894ae2e5730837315c54ae6b9720b82b15cdc6c45336397f19e8572e63fda08e305898384c11fa0ded04d582eac2f560a5305a98234c10d60e1b0bf583c7459820c62b79cc2c24a1320b88bb9cdddc445a5573985da8aff465d14739ad9c9ece61b7a0f4ead9cc20043fda08e3301c9b0e43fca0c15041283b143f8a0bc505e383e5cdbb277191a1885fb4694e49398529827cc18160c1b1fb0837ac17d6095305a9823cc3fe60e1b05718244c16263da70431820e41e460d391620830741c820f68b61cc238cd07217ed122d8238c10d6091312b08d19ad07309ab0bd58294c11a65568b01cc278c11c54039840082c2416c20f6106a853f664ace3280bbecc2c2440b60b88b3ecc30041a122e3106ad82d6c13aa0a9b07cd8326c19f60981049a82ad2dbb30c8d19d3537663f9a6269068498ea46b020d5abcecccf44e36159d986349ab64c1b149d986818f4aae3b30c0107848338c1bca0be505248304c3f5a0bfd054982b241b864468bd6cc382c11165d70b56cc3d9418322f60b96cd35a417d952d9877c83d3ac5b35cd907b150b661cda0e0cbe6cdbe44b9b30bc329d45b366105a28f718855d36618d20904aa6cc3d9476a564d98584820a44f1178d985849c364171168d9863283ab4199170d9857282994162960d9841c9722281b30f7105b8952c2beb30c0104848b3441a420e9b069a8266c1af57b5985c18b21c7bd209eaa5acc236c15b63c79054d82e6c3fb60e3b05bd8366c160e0bd906ec832d4a5220dd505ea8206292b35699056683734139a4b99048b98b24ab3273993e2c823fc16fe0a9f06bf830dc111e0e5f067f8269c1e7e0f25222c5f166f8d27d991ce89316618a60cd3052982b4cdc3144598fdf8cd4cfa12705906df521662ff24798b82cc7f7c125e2dd30bfc8ce1c16f60afb054d8316c120e0f3b23ccc3004103a0dd9308882f629733799907a75ce66e1320b08a9ccc2c441ea163998be9838cca5d17d99858494ac4668e6b90a6ccc27247d9e0b10aaccdaac473a245999e6e8314af33362a90be29aea489520a5305a98334c135609eb063983aac15a6227ebb4cc994410955699a34c99a66bcd22ce0a34cdca646a6209171ce888e1a953374992c4c5ca66c1320f0f3c4c9d264122d7c99b1548294c13566ca90bf65d266d13217ed324cc26ac59665648bc4cc3d9cb1332a27358c5a26616125d19384cc2224932150998fe494ba2c13308f107879dc62fe330b0905c483644a5d14f19861695942ee332a27358c8245ace330e170773901a48ee229d2b58cd4864fc325d18b98cc2f14ef515319847782dbc1ede7c9119c357466161208e3058982e0c1bd617eb0ff58f26412a608d3056987f4c2f560f33214894ba2fc330b0904449d862dc3309eb04b589ac2ec3334b105298d29acc330e3b059d82a6c1f360c9b046d82d6c84a152198bf68f46413560dab05d585eac3f567c6905c18360c14a6095305a98234c15a60c53061987ecc1c16088b0745821ac19d61fd30659825cc11e60f0b077982a2c16660c4b255897da468ce75e8bef4c20041aa20f5104e082942ebd30801058487fb411c60ae3047e8384c1e260e030fee85f744cce62e905c494ba4152217c904e482204162a70e9046282014160a0841113354ba6e6d20800b174c20041612088906648378411020b6928749a3a4162a0f05105883b92d1d31fe520749c3a63ff23d82a874c20041b8220bea074cee3cfed308c5040257da610020b0923b48220419620949145851da610020a01052098da41aa14b6985568f462e6d30d5120b882d42c6d308010440831441f020a4107a8535a61b0626b119bf555a610d617eb1a33515a61ab6517138c8565a6a4d20b82b4b4c338c11720db907ca828e417fa3c38bf34c3e445d715e698bd58234c2fd62318bb34c5fb47a3209ab0529821ac68cd5a69844883c4410e14a698600991a410395269a5588360ac4d30cfb1d189bea2f8d309ab0bd58294c11a6086b0bf589ac2c8d30b5d2234c33043fd17869848a8d38418e60b53053583d3c7cc22806a034c225c1e2e3807064b5bea66bce0d08a7d4cf32c7cc177a9a6d88936c6ed167a9858482e2411ca5ba9843282c52d7530d5305359f2a2e7530a651cf354ea63f862334b1d4c3004103a0eb5055a82f541baa0e35049a8f902cb5317eb10308f662f3530b0919408ddd4742d49a98fd9831cc14a60b5304f5829ac650226b0b754c280c130609eb052982d2c179634b106da839b410a20d0cb954d6a84133a3d8cb154c314c10d67ca99f30912a2b9532dd1067a5b2a62f8a4cf1126d8ff444d423e60a254cff44e36178a9851283c941f1d68a9847182b8c1dc65729048b582a61716084b04a98234c163617eb1b8c931c2ae530a5f05849bfc4ec520b8905d78364415ca6529047183db411266e2915d78873c1de23ab30719594a6125e4529853283bf4dc523d8710e788e1cb54209331ec68254c16363718b714ce74417e232b2bb14c7ecc10e60c7305298254c16a60e3304f582bac1aa639d110e783d448852) (ReplayFast.packedGroup 6 0x3b0731cc590d6f7aa67d53bea87efcd9b217bf045783afc2ff23c7919c38a74cc4d16fd584778dbdc1cfd77d58616916c2afab6cd9067f59f5611c60ae335ea5ef56b8aa1fcd070b5af5611c646d532ea82c4c175a6ea920828f1a4f0f20bed14e982b3489f165d58ff68da4c1bda095304d585eac820a0f4b058d8294c11a60e6506da85fac6e323d8d076e881a28dab0801058487fb411c60e6d3d2a8da4c12a60e530439825cc11e6090b0785831ac16360b8907328b6dcdcaa0a53044583a2ccaaa65a90bf68dc64175617ab0fd58f63460460b53046982b4c1dba09dd05ee8384c15160b3306258b2a4798a62e904c8824c4110165558ff682f341e5608ab05a98234c1a660beb05e98cc946e32652512625b95613a60e3304d5827ac6bf233250bf65e95611c60b1305d68d2c41eda0a5332d48fdd4b5424ac4ae2acfa34ce316c55b30a93454812a0e6d3c2a82ab4d0a97855994083b344acd6855840082c244dee086507618245c894a17ed274a8294c13a60e33073983dcc16160a2b04f58346c6e320c930441886d41322499505c4831cc16a60d530615822041b1a0f31375282d32932b080105988fad416d20881357283d4c11a60d0aa74ac2c243fda0c530fd987f2c17120b31264a8931411060edd06498f6341e365f2505a9824aa992b080104c88aec411020cc904b9835cc12a60b530499824acdd4a2ca2a04ac2ab41bda09ab06d585eac14a60953046982d2c10d60b1b0bf5836d4650226f7043283b0c6e320c930441881a29a2b5615137b85e94155a0ec3255283bf41a36089b1a3a96a8413060a5304698f634140609f304059eb92ac2b0ecd2a525985610020b0904719be94159a0ecd137b8245cb5ca17a529f2822241c920ead395287f841ce6097305298254c18a60cab049982e2c1b560f5106a8837b413820d6d04408264c1b023b53067f8a3dccd4a0909206c8307aa7cb08e3057182ab41d864aa5077e9f19468ea0d1b078d96a84130660a9052982d4c7b1a1fcb0675824acb64a0e030fe882b9476a60cff147b99a941a117ae5841c8cf9ab5cb0aad39725ab96160a7f6907825cb9610020b0929b2837b413560dab0bd58294c12a608d30629830cc3f661fcb0fe9825cc1c960e2b05999ed94171252e93f8c82a4411026369375283b0c59457b658fd282cc4be4a0cc907619fe92a6cb0b09047182b8c10ca0ec336329f1943f920bc9041498e6414a609f3044587f64ecca5c79058d8226c12a608d30499820cca5d176658ff68f6346e820add04ee82f7478d2787914e990994c54a0cfea132c23141c897c658584899cc17116c6585848222416620d6d065582aac14a6095307398292c1456082b066497c94ff4b2ca306f082352df4b4b6923528959c122e080105848db4413560dab0bd58294c12a608d30629830cc3f661fcb0fe9825cc1c960e2b058d82cccad4a0b893f8c94ba41522088131b49ba94155a3350b752c20041882094107a855a961d5a2766b352cb02c183d46a59b68826ac14a6086b1a0b52a96155a64a4b952c2cc43fc268d8b152d15a4183e76312a388f504d8e14ca5a99291c9419ed54a59a188db42c94b0ec339d45129613560dab0bd58294c12a608d3062987ecc12e60b33279257c961d5a0b312d9253c96820a2b3515d883ab45525472584e69cc94122d5b258ff685e74173a2ca2b992d926454615325bc92822845ba60cf7229292444aa4a283f073f55496f2e20cfeb292c3b747b19452586e69c492f24b5e250566833dc9222712584129449665020a6b05a9831cca3115e25a812827ac17d617eb0ff58294c16a608d305698314c3f66086b079585eac1e6632813a129bf12d84b0b7719c383ddae84b3d99048b82f34161273991ce89d2c41711482585fc85fe4d1515025aca297314122e4b4539cc91f12df8b0cff0fdf92814af8b0f3f19c3836fa8f8b08e305718284c11260f13053282194b54209831ec682674838a0ded256291714466a6d88a2e2c22bc2f7e0ebf06f785fe419d275891d5182f62838b09ab06d585eac820a0a5304a98234c3f660ceb0fe982cccfe320e02a562c2c24546a0e6d060682e24596635f8ae62c2c2411c60b77047b83d9c968a0bf727a292814670e0f7720828224c6d260ded04a9839b410e60b88a7a2c31943f4a1fb7063b85fe419d20c233dd89cf02968b32810435829ac14a60b530be9838cc13560c7304718224c14ca0e65379c837b2b28b64851940821ac18d60a6b04b58294c12a60b5305698274c1c6617f306c5826ac2f960c7306f98232c19a60db53a4282ddc11ee0f67334283ddc670e0b7b07bd82bec1536099b062d8326c11b6090705ed83cec4066087721c291e6417b20dd90fdb821a4a5220efd2e44831dc130617b905e282c52870b0b09078482654192a17f90fdb83bf41306768505c483b241b220ae5052483544162a17ad04f082f1415921fb1063b5da163fc27cc92ce059a1660ea35f3077e820041612098305018b8d4107257b92ce087e84171217c1216c5d216104a0dcd28c45921619fe0917388283654112a0bf90bfc97c14d1524828a042c26bc670e0eaeaf82c7fb416ee08f7043b82b54b20a33872adc83ddc106a0a0307c88260c595226c91d788367414a60e330525828ac1a560d5107aa8b022b20b0cfb07cd82e1cc5b17105867b9ce64f40a1fbea082c2c24135617ab05298234c3f660b3305c482e4456697a05879f9b014b9f20dbea502c2dec19f60a9b07cd8211c170e3d41316c5b01616120df524029bbe42f560b89046982e4416662b34a402c2c2415aa42f9377c82e2417220e6d06f69f7e414a60b4b05e589b241b6a1ffd0509838347b1a083504ce88cd4ab717df9847185f4c1c6617f306c594ba4162a0b13057282394b542098305d78307c7b1a17fd161485f6467cd6ef98fd9831cc14a60b5307198354c73a235f305a8832441f2278791c7a824ba85f30dc5056299bc2b9f3338705bd833ec15360f9b05c39f36289f30cff160387efab1f308bd04be8a604f8e2))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb530569838cc2fe60d8b04d5827ac14660aab0575831cc19a6561d0bf682fb4c5120f45072f96fb41bee0abf05df963b414fd561d8fd18397ce43a0b7f044b83d9c164a436cb90ed48d4de6a3710b10ed27b497da6bed05668397ccfda08bd1940821ac14d60a5305a9838cc159608cb05da93fb4803b0f67057e826b4ee7232e8a7f6c2c9411fe0b7f2d5659fb6d5da0916a3f6c2c9411fe5bed85bf90db2d7db79ed19d352fb610aa08df056f87e7c1cee085f059287f348b6a63a93e48939e419524dd8bcf6c297cb3db328112308b38293db0dcd19d3826b414be3f68a0f6c3b3414be0f0f3776d3f64e7714eed8fd9831cc14a60b5304f58286c14d67cecb576d79a48b32373d33e68ce9ac5db09cd399250bb64c5e436cbe76d03c465020e630ff68238c1a860e13078e85f741d0558ed8fe6996d2d1db081d071a824d41d3a4b6d17d08241afedb0e0b044587fe418894f6d84d985ecc14a60ad304358246c65020f4332d852db61802081d04ea83b547c81436dac7c883d4849a48cd056696ab4a2da08a1041b8aabc1b9a495937f88d27c19fd516d857e9eab4935a09a33cb892814106e0cf724ac94eb4142609ad2412824bc875a67ad05d79a1b4835a0bd906ec833a4728208591377833bc183e086507b29a6b2d0db0c010671838d4ab720bd504c0829641bb20e3b134682a6c114625fcb3d6c30049b5a239304c0906b417aa0e35065a54eb6135a7dad048b50eb652660dbebed6dd0b47b1a51ad2d50536b6103a0b99072883764589a41ad071e89a32d35b60a9058a526b619ee0dcd067f546b613d649c11f43506b6103a0e3b059d82a6c1f36090705c383a743f866f90bd56cd2bc19ed5aad8478835848c5a09a3366c8dbdc51ee5cacbe56cac3470d15cadbffa87efc106e0cad2856827f42f4a0917366683b0ce85a34753a38542b6125e17f922b48342412121fd128c6838ec12760b3b330c82a6c13360f9b048b8307c1d0e0b8704629be4412860afd3c968284c10ca0e231a3a9caa2f25b0b8304f5837ac2fd63e8705298254c11a61fcb07158212c59460b5525b885f94b751462dbc58900b4885a0afd2e668ca0410d60a6b04d68294c16a60acb046595ce2e85b4ccd0ff6550b616960ecb2a66510b6106e38fd04d582eac14a60b53043583cac7c99402da2cc979a46e7a0917117197334106e67cd857e82e0c13d60deb05f587fac14a6095305a982b4c16e60b4b060d8392c1d960b1b070d83ccc176a7739040082c243fda3e87044083704178209c106a882044171264d9061483db412da0e75066a830741a860c93060a82194f5b22198ae66d5f541cfd6ccda9bc88e1a999b1f9d05ce99332a99b0bb530665933618220a65059c9cea47852080aa466d9a64106e5d4d3fa6583363fda0d9d3ea65fd363fda09ad057e8ac642fda5aa11ce9826ac1b560a5304a982d2c10d60ecb05da83c74fa9b179d073a5753659c209ab06d585eacc9320a5304a98234c1696086b0fe983b2c163617eb3b26826b415fa2bfd1c5982ed2ec9b1fed04d682bf4b5420f1d0bce82e746e320f7539d4839941221424d841b941d492b2460d06fa93164ac1a0acd155791234a91a0cf73b469be3453a628f723b8822bcf6ea0e2eb7c6d12c41e7e597122b482424f01a092f28c6838ec12760b3b134682a6c13360f9b04bd83a1c170e6f912cc6956e41daa0a130711566361802081d0690834f41a69518d860082f641bb20ae9077482484609a0980bb46d16d4ba1a092f3546832d415aa0f3eb546c2074b91a0a9b06ad838ecbeb20f3d06ec572361936090723cc8b80459a1548d9f469f9a478d1448d840082c2451c209171fb088e1c13d60deb0ff58294c12a60ad304f9821ac3fe60f33218682f8410820d5107c882e44107229e705c450c3672622bb11d2c574361802081d04ca8a74c11b60cdb056d951c496b20a9b04cd82e6c1c760a3b06cd82c1c40660dd9059083cf412b1560db63c996a47ec1460dad0697fd4122d5a0db63c82b3419ee0d613c06824bc1b7e0f3f0bfc83a341d6a0ab5076a838d4126a3018bc06c2dec15f60a9b062d8326c120e0f3b242c824baffeb28f71b2b57fd6470e769914708d4c411425b753dba9afd4b3620cf6b5fac33dcf5ea3f6104f5837ac3fd60a5304a982b4c18661ff30799927d4d3ea0bc5387a984d2d3eb73353c6c527d6926a0b7b067d82a6c1f360c9b046d82d6c53a66f1119cb8207ca9b208eebd7ad73d4926a0daf05bd82bec15360c5b064d8241c9ae95cf5b09a8a74c11b60adb054d82e6c1c760b7b06cd82c1c40664084b87ac265453a60ca9046d82b6c15360b9b071d82dec1b360b0734b894c62f6eb0ecd35dc56dd6eaea3fd7067b8fd841bd60953058d833fc51ee4aa51b2b535d61e762032babad69d4e4ea0b0926da82cfc137e0e7f37ea83a346dee28f70bd292ed4cfb2081f0fe88ed4c11ca0f6505c4929d49f695a75b6d88a49c8b614a75a13a9c9d611ee0bf725029b09284eb0b0926da966d4167e09bf073f9bf546dee28f70bd292ed4162a081f04728e2c2a0eb4ca5047883584d8aa41352f5a9fad29f6b1fe10664839cc12e60a5304a9830cc12667de8a5dad98645816763104848f5041ee251b5044a9d9e29b6b6cd9075f85efccb6b338722dac2dec4ef66268acdadbf541b5e08c5203c8207aa36b547106ec83164d8e17eb5abea87efabd6b3281065e8d0c410d60c6b0535825ac14a6095305a982b4c13a60e330bf98362c13d60a330be582bac18e60df304658334c1b6a59b1305a942d4122d70b58be482c52a16b4b453342582d6122e3711349a954d4de6b0b0904719ccd417120ae3053283bf4162a098305728380ae66b080105848222418ca1fe13ef482c541aa20bb932bc554d6178a0ec506778307ccc325fb0b49ac2654a2694935859f9d624137d51358fdf984d6c4d257c4a09ad90d465020cbd0435831ac14d60a5304a982d4c13560aab0575831cc122e523585848238c60ea4c35044482eb4631d4c35858482e24a86b) (ReplayFast.packedGroup 6 0x8a107a79c6c47cc27c99045e821ac14d63a17052982d4c1b1609ab063985fb4644e1fdf1b2f83d14c5116b23b41e8373c114271b11f30821ac14d6096b1d0b8294c16a60ad3064b838cc13560c7306699b5c42fd9712386ac98f0ce786683d04508297cb4460d3f21b6835841e8a71113e6e82fdab4476bc31a3499f0c197a59ed194091f0c10d60c6b0535825ac6e22436d05298254c16a60ad3183a83d141c6617f306c5826ac13d60a33055582bac18e60cd3390e59f0e674e789ca3e1cd63c977232413f385af0e104a512524ac5cf0e1e4a423d0fef58f0e15f209f936e19e8f4142d6dc3b41e82284102e0c973ce193374d9b979c386419b22468d169c3867b82c2411c646c33161838b4125a0da7051b8257c1dfe08cf077c958f28d870c2705ab8247c1d3e084f077c9dcf4600562c387bf83a9ca5b2091705468297c10020b0927448380419120f97263c99bf4fa8609b3289e9e6e28187097f07a797d0e1df20f7f1317927f41e1e5343059483ca4193e0ea7052f8359cf0d15343a0018327c106e5942bea1c2a5c2f423c9f06d982ecc12a60b530fe9834cca731594387538297c16124a4331549aea492b20a5305a982af413560c7307759bfc41712091728019200ca8694a4387848245c644e50032401833dcbf7a7e83045e85ef46a0271b1048382c1c1e0e33d1054d82e6c18b60c5306698396c1ab61fdb055d82b6c10b60a5305698a74c13d6096b37888342412120b832cb48360c94d20f7d0bfe9f6441e12092f079f836fc175e5a6906fc836e41e2a0d65135d82922fd07477d25819c6c467a20c5306698294c15a609eb04b5965a4125e0f3f06df82ebc1d1a693d05bd83dec11f60cfb057d82a6c13360b9b07cd8316c193608db045d8211c12b60bdb041d83aec128e0e7b05ad8a74c7a820d092038969a4d6794b039f308a51410d60c6b079f8294c12a60e33064583d4413c2092f06df83a34d27a0b7b07bd823ec19f60afb054d8266c17360f9b062d8326c11b608bb042382f6c10760ebb04a3839ec16b60b8714e98f5041212407105b1831c4183e6b3d049182ebc18320f6507225200ea7ba77dd1f305400e696a4c593cec5000e2f8a0cc504e2982f4857a4cbd3dfe829dcd3fa0a6ebdfedcff487fa0acd30a8833dae7fb0de707b393c6417cd43fdaefe94f7495315dfd9f3082d64696a086b06358e85c14a609533f3898bc2d3fb0c2d2fde527f61e1e76bd2bbe82ca4adfa0c2705ab8247c60062961315455bf6106e72fcb37ec26cc17660a5305a9821ac17d62be0b97ec3a9c16120a5f10089baf49cfa62a935d49256414a60b531f3085f4c1b160df304b59bfc415a60b890669985f414ca0b15326c82b94c279577d864f8297cb6f9477d95838a74c62155b7db75e9c6f49cfa7d7d054b8f39cbf7a507cbebed65f4644e557d056397ef43f8d557da2be822f44c1d457d9a988e6ec4461597d8bd2831a482fa32272b3e833dac2fb33d11b88505f610020b0905b0823841c714e7d8bf9986f43fe5567db5de921f4117a3e610435829ac1cd60a5305a98234c2fe60df3068596764100a74d91e8587f4412863993068482e5453ad487d9a988e6ecb161507d840082c2419a20ed132dc57ef66dee7c511a808241c160e0a9b05cd8356c15b63df6b5dec200416120e29050a8d38419a20ed13a6c8295c44ee7c511a808241c160e0a9b05cd8356c15b65f3cb8dec2c2c1e1661bd85298254c10d60deb15f05baf618e64fa914705daf6122a17c5066282714c17a4cbd215e912f417de0a77278c829ba857b32e705638209caca21fc6a65ec2a5c14ae09571e7395942897b70bd045e8f98416b23711271e5c2f66a6239bb38d8582f61cee0e6f278c85fbabe7b0a97052b8f39ccbb9773d86c583e2c14a60b5304358f9849db96b3d86fc98cf41e2a71d934b458cf618020f09067183e541aca0b651f98829244da60c1306408254493b1693d875a82ad41daa68eca89ecc9047cc1613d841c83bf44dce0d390534834429c7b0f6723d88379aac7b703d04f6891847cc17a3d86ac83c941afe623ca51ec2b1c15ee0a773a1e588f6193e7c3ca11ec297c86d97c3d84bf83dfc9ee20ea7321e5d0f61cee0db72176590f61e1e0a5f21765e0f613f262ecac1ec35fcd07b62dd04bf9bf72e07b0b29276e8fe8413d9403d879482a3453360decb7eec327c87ba0cfebbeec21ac14d6096b052982d4c15a60e3306398334c510d53ddb8d89166467a143dd87bf8297c1e1e6ddd8753917729bbb0f33056987fac463165dd84928ce5a8bbb08372cee5e77616520808aceedab74adb969dd84d982ecc2f660a5305a982b4c10d60beb048d9f3b29dbb0d5321385db7615360ddaab6edeb741df209f905735eb764c5e5addbd9c966e2d5bb0b29068a9937415da7868b16ec3564186e58dcbe6ec27e4151a4e88b66ed3dc4d8f14cdd8646967b49ee233a6b26ec24541a2a4eed1a70563769ee21fdf07bf8200419fe097f28ae98d74e6ba675d05809f574151a0b46b3aec2004193e415d0780822dcaaba42ecb9aec271c132e415cb1aec389c15ae415cbeaec3a9c193e415d045b90db4aabb0f45059283894152e0a570594837349eda4c78a8aec7e9c1a6e415d840087fb4193e705d069482ca41e5209151a7087ecc14a608b305159a1741e1a088d0576833b4b0ba0c55072a8240497da0e4d04a68230c1161585d847393bb2d0bb0817047399272e0bb262f3f4e83c3cdd3a0a5f2bce9afb4ddda771d3c4e55e761d9a0dcd072f9767416fe439d217682c941eee0e8d05bb50e76177e0e8d055f57676cfda08bd1940821ac14d60a5305a9838cc159608cb05da90074164a0b7f047f918b2fd3b7c9d07879ba761cbe6a9d052f926a4d7da560d3cd48dda465016a9d86e6833dc164a0b7f052f823fc86d97c9da0f683c3cc43a0a5f3b8e92564c93b0e5f23f6833daf13b08010ff68238cd8f27319361c8d0c4694e1fe5060a83b14927217ecbb8ec22f4197a32812292821ac18d60a6b04b58294c12a6)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbab37f882b4c19a63fd13cf98223c1cbe0897058b87f7c1e8e0b6705bf91f4c1a4a0a2506f399ea417cd618b854f83d3c111e1fdf061b8269c16fe0e5f317159a2e1d4e0b093f8583be41cbe688b217183a24152e17c5263c826cc17660a5305a9832ac10d60bab05f58f984e5b1688b85bf8249c19ae0ed706af82b7c8b457f0b85bf96c2c10aa0927066b83b5c1abe0adf38918293ab617730b04fc8359cdf45730b872f9582c134e0801058482dfcec16410b04688334415a20e37045b82a5c86da0f4507929e774d3ba0eb6a085d4d8c1afe0b7f061b823fce785760b87cb9b68aac170f2706eb9de8a8c170b29068a82b1c12ee0db7053b82bdc176e47e2a105c397cf817780b06ac85e84186e0d7f0fef9030c114a0cf6bc05d402c196e0edf071f9e8f41d9d500b872f830dc193e0f4f07929e8f4187e45e2bbf9c2c24146e093705af82bfc13fe0a8906c48b20413560a53062987ecc67a223013d1e8233aebe7097f075383dfc8be70f0f3cf9c327c106e7e73052f9e3cc111e6ef3079282c94935a7b62b779d5bccfae65add06e755bce134608a52d79923cc2f6d5af3bc1e83d3c16125f7124019c6c410d60a6b24718294c16a60d2b063982e2493220bccbc79c269c11fe0a9f3879523cebee60b08b879c35fc111e0b09072f98dccbee75f712801821ac18d60a6b05298254c16a60e3304d582aac18e6258f07a858dce186e0b7f3de95f5ce16120d592fb89c6c4a006086b0635829ac1b7a2e0705298254c16a609ab0555831cc4b1d7e73858483b2411120a5f04d3823fc111e0e5f054f911cc159a7b633f388268c14a6086b2fb89538cef460c2d0be698e8cc9323caea239d3ecc1e8a507304d19e74ce4666bd2a839d6d8cb07a0cff06e696b741ab22aaea7d9dc6cc1f1a47b3225896d8a8f6709a338199e6ccbb660ccf38d8822f491c609cd2519988cabb670b7f061b9f0cc934609cd3de99a8cce36179b386ac835fc16fe0c3722f15c6cef9667eb304d19e74cd7a57eb3adb1960f4c9665ab3395982ffc187e0dcd06b083bdab5675add06e799d4ce3a572b386ac9178c136e0dcd2c995f2ced2665b632c1e994cc916640b33259c5ffc1b9a0a3f2d6e8358413ed48b385ff837343f8a3437077b502ceaa667e112d6e839fc1b9e0bf72fb89200ce3620cc504e2834fc6e2222f5073083184772272b12a588326c195276dd2d68554ce1ab245e2b299c26dc1b9a1fc52c99ce0dc1d2d693384d1830dc1afe0b7f0fef938cc1ab271b12d1997d0a9c6742ed05a79030c5ff617b724ac968ce117a349eb519c22f4946709c519475c8ce1cbe0a9f3119c35fc186e7c3385bf9168c159a09cd2fe983c941a4a08a5063b85edcbee2086527385c0ce90063e8706568d1ccb0264ddcafe9def4c1ab2235138d8822f43fbe47d39e0f9030af7a71fdf217683d3ad7a7085f063f82c3c3fae0c5f0553829fc10fe089f22d19c74ccea60b4f07929178af3a70f8d05bf8223c153e7ed2b8e9ceeccf6260b15376993e4afda70e5f06bf96d4adda7080105848238c77667b1334c982c541c660933069982ccc1e66086505298254c16a608d3056982b8cc5260cf304f98302c10d60ceb060d832cc176617ab0ff5837b417920e6d304985fc414020ab0b3a9c238cbee20893273856d4ed4a60f7f07879654c161241930be4820a4439e0d33059982d4c11a60f2b0bd582f3417d959538471823c43fbe08ff061b8297c134e4959045e9584c3f6a089320c9939c411ca5f713c549be4ad4a73bb33d8982c541efe0f0f052f93e4c11e2495934c987f7c11fe0c37045e838cc134e0a5304329584c10d60cef0fda97dc41a4a6f93a65283d3a9f2708e3057183c4c14ca6393069982ccc16a608d3079585eac62c16393858482d4468e666930fe4837b4807a17ab046985facb54241c504c15a64e16120b511a3987f24f2266292a0c9c238c15c6089327f182c5414a60ceb398959a4e161208e305a887f241bda17ab046985fac461562938584827243f920ded06d582eac2f56095305a98234c19660bb3059985fc41ea23ecf05585824e11c65f710789914a4b54209830fec8348c1c067f6d14855ec4e161217c904148fe4c439d731384258312c11a60ad3059985fac3f5671d105a896a8413060b9113c75e44e16123bb306f682c541b5617ab0bd28254c11a61fd3059994ba49b320f50ab09d2564e8260bdf2a0982af446a25f7135d49400cc552371105a98294cc7320eeb1d835d04e90067812aa09c353c2fae0f2521b65e04e7d0e5813a97182bf4135a5aa11a398f6341c66093305298254ca8594fe38584838cc1b1670b505a851f8e16520f29052f94f8c1ab208373c3454f8ef3c608d1066383d5c1c6e0d37045b83e5c152e0b2522f1d0bb43fbd79e38ff382c5cedc6311730f183d1cb07961e3844b82d9c1e8e0b7f3c349e8f43fbd76e3876383a5c1bee09f70bdb835dc415e4a3d0792960f2a5c77cad1c7e58b8e11fe7a3ca171c2dfc186e09a7072f823fc1afe45a2aa71c5f1c139e0e4f05678215c199e49a2a471cf984528a086b05358e85c6e220a5305a985f4c1c6609ab063998904de717b63854f96d8ebac6536307939e58cecc55363ac1e9e58c17ae179f39d15758e8e7209670fff826dc2ffe0bff06ef9668af2c70d6137319798cd7861fff04db85ffc17fe0ddf38915798e12ee63a2b731c259cd7860ec6bb31c30041e12583d057083b8412ce6bc3239c83564cf8608bd2cf68ca04ddda08a70435829ac154e3c67052982d4c15aa09ab063985fb4f35208ad06539d6241d1a5ca8b7d1c27e419ce57a2bbd1c2f5ce74557a38ff38305c1e8e0b67058b83c5c112e45a2b9d1c28fc127e65a2b1d1c37dc1d2e09f7077b9c48adb4709cf05678215c199e59a2b2d1c30fc8b477123052f9668ea5b2473924d1dac8c894674a304a79f26485463e610435829ac12d63a17052982d4c15a60e3304d5831cc19a617ed36b88285a854741d1048b9200cb132353119e85d28e81860f4504529a70a8947) (ReplayFast.packedGroup 4 0x153e088f04d38397c1efe7bcb27b8898bc8c160f0f33159d7cc1142583d29158268c144e0cd7048f8257c90960e76b315c345c1ece17e705a399a2c1b9a5fcb3125548aeb07a09a327e5930ac90564f4b068b530ae16fe0c6705a382b1c164e75f33d1e85e84178d482bb0158267cc89617e6b015d7f2c8c9608b729a557f2e1ece0d67242553f2e11a208c7046b824dc90960e96bde5c23c4eb9608c706cb83b5c126e0ab727b882d9c1e520a8d28a5917caeb9778cb2c1e822849ee20f0f3f658289c123e095f131791f8cf3e60816bf65d9b2c1bfe0d9f0733898bc8fc6624ab365deb2cc9960d16bd65d0b2c151a34690bf38359c168e714b30a550b2ea99617e705a38285c8fc60d6130a55532e1e5275f2b265c3ca4151a75f2bc65c268c114a08ff27b883c3c9a960a5f3ba58345c1e520a8d27a5de12cebe5774b931792d2c168e0f293af982284d8960b26a5a5d4d2c2fce634aa9a5c3ca4d295634ba3f187f7cd89608a13af98245a9a970a2d05d38357c162e4f71079482a34d29779f304509912ae2970aed326e5452e1142744ab0a5c2dfcdbba624b048b82a341cbe79f30450823fcf815464b85bf82a341cbe79f32425822841bee7c0ab125c325cb07a0a8d04509e7cad8970b7f3d1e9030ae897583d04d19912e16fe420b3cf95e12e1b4e0c8f04af9dfca9097618b06ac83be42f8a0a9f052f9f264d75249591f3082b3416a608bd04b5831cc1f16)))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 32 ||| pos 36 ||| pos 43 ||| neg 48 ||| pos 53 ||| neg 56 ||| neg 62 ||| pos 64 ||| pos 72 ||| neg 96 ||| pos 107 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 32 ||| pos 36 ||| pos 43 ||| neg 48 ||| pos 53 ||| neg 56 ||| neg 62 ||| pos 64 ||| pos 72 ||| neg 96 ||| pos 107) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed34Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 32 ||| pos 36 ||| pos 43 ||| neg 48 ||| pos 53 ||| neg 56 ||| neg 62 ||| pos 64 ||| pos 72 ||| neg 96 ||| pos 107)) (b32 : f 32 = true) (b36 : f 36 = false) (b43 : f 43 = false) (b48 : f 48 = true) (b53 : f 53 = false) (b56 : f 56 = true) (b62 : f 62 = true) (b64 : f 64 = false) (b72 : f 72 = false) (b96 : f 96 = true) (b107 : f 107 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [65, 72, 86, 97, 106, 113, 125, 128, 144, 193, 214] := by
    by_contra hno
    have : (neg 32 ||| pos 36 ||| pos 43 ||| neg 48 ||| pos 53 ||| neg 56 ||| neg 62 ||| pos 64 ||| pos 72 ||| neg 96 ||| pos 107).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 65 : Nat) ||| 2 ^ 72 ||| 2 ^ 86 ||| 2 ^ 97 ||| 2 ^ 106 ||| 2 ^ 113 ||| 2 ^ 125 ||| 2 ^ 128 ||| 2 ^ 144 ||| 2 ^ 193 ||| 2 ^ 214).testBit k = false
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h72 : (2 ^ 72 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h86 : (2 ^ 86 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h97 : (2 ^ 97 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h106 : (2 ^ 106 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h125 : (2 ^ 125 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h128 : (2 ^ 128 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h144 : (2 ^ 144 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h214 : (2 ^ 214 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h65, h72, h86, h97, h106, h113, h125, h128, h144, h193, h214]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 72/2=36 by decide, show 72%2=0 by decide] at ek; simp [b36] at ek
  · rw [show 86/2=43 by decide, show 86%2=0 by decide] at ek; simp [b43] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 106/2=53 by decide, show 106%2=0 by decide] at ek; simp [b53] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 125/2=62 by decide, show 125%2=1 by decide] at ek; simp [b62] at ek
  · rw [show 128/2=64 by decide, show 128%2=0 by decide] at ek; simp [b64] at ek
  · rw [show 144/2=72 by decide, show 144%2=0 by decide] at ek; simp [b72] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 214/2=107 by decide, show 214%2=0 by decide] at ek; simp [b107] at ek

end Packed34Bank.L1Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed34Bank.L1Proof : Packed34Bank.R0.H2 := by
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
  have extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48) := by
    apply CertH5.posOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u1.mpr trivial
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have result := Packed34Bank.L1Data.last (CertH5.Sinz.extAssign p w) (Packed34Bank.L1Data.link m sz extraU0 extraU1)
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b36 : CertH5.Sinz.extAssign p w 36 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (36 : Nat) = CertH5.slot 35 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (35, true, false) (by decide)).mp ⟨i, (coord (q i) 35 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b43 : CertH5.Sinz.extAssign p w 43 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (42, true, false) (by decide)).mp ⟨i, (coord (q i) 42 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b48 : CertH5.Sinz.extAssign p w 48 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (47, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b53 : CertH5.Sinz.extAssign p w 53 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (53 : Nat) = CertH5.slot 52 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (52, true, false) (by decide)).mp ⟨i, (coord (q i) 52 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b62 : CertH5.Sinz.extAssign p w 62 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (62 : Nat) = CertH5.slot 61 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (61, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 61 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b64 : CertH5.Sinz.extAssign p w 64 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (64 : Nat) = CertH5.slot 63 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (63, true, false) (by decide)).mp ⟨i, (coord (q i) 63 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b72 : CertH5.Sinz.extAssign p w 72 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (7, false, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b107 : CertH5.Sinz.extAssign p w 107 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (42, false, false) (by decide)).mp ⟨i, (coord (q i) 42 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact Packed34Bank.L1Data.block (CertH5.Sinz.extAssign p w) result b32 b36 b43 b48 b53 b56 b62 b64 b72 b96 b107


theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 :=
  (Packed34Bank.R0.main Packed34Bank.L0Proof Packed34Bank.L1Proof)
