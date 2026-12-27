import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
  (∀ z ∈ ([(14,false,true),(13,false,false),(59,false,true),(59,true,false),(6,false,true),(12,false,true),(37,true,true),(42,true,true),(42,false,false),(31,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
  (∀ z ∈ ([(14,false,false),(13,false,false),(59,false,true),(59,true,false),(6,false,true),(12,false,true),(37,true,true),(42,true,true),(42,false,false),(31,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro A B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 u2 u3 jall
  by_cases en : ∃ i, q i = (fun h : Fin 6 => (14 : Nat).testBit h.val) ∧ (s i == s 0) = false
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 4496351235)))) (.fork (.fork (leaf 1275158531) (.fork (leaf 2348900355) (leaf 4496384003))) (.fork (leaf 2348965891) (.fork (leaf 4496449539) (leaf 638797008801739530532833755139))))) (.fork (.fork (.fork (leaf 9060786307) (leaf 10939834499)) (.fork (leaf 13087318147) (.fork (leaf 10939850883) (leaf 13087334531)))) (.fork (.fork (leaf 10939883651) (.fork (leaf 13087367299) (leaf 13087432835))) (.fork (leaf 13087563907) (.fork (leaf 955748349207967563039883952259) (leaf 1089541)))))) (.fork (.fork (.fork (.fork (leaf 20341837570051) (leaf 20342374440963)) (.fork (leaf 37934560485379) (.fork (leaf 78582687194285503361908741) (leaf 77524764762243)))) (.fork (.fork (leaf 81922811273347) (.fork (leaf 90718904295555) (leaf 108311090339971))) (.fork (leaf 81923079708803) (.fork (leaf 90719172731011) (leaf 108311358775427))))) (.fork (.fork (.fork (leaf 90719709601923) (.fork (leaf 117273036364967636236304517) (leaf 1105927))) (.fork (leaf 12645390409731) (.fork (leaf 21441483431939) (leaf 39033669476355)))) (.fork (.fork (leaf 21442020302851) (.fork (leaf 39034206347267) (leaf 39035280089091))) (.fork (leaf 79187223900077411688054791) (.fork (leaf 78624276406403) (leaf 83022322917507))))))) (.fork (.fork (.fork (.fork (.fork (leaf 91818415939715) (leaf 83022725570691)) (.fork (leaf 91818818592899) (.fork (leaf 109411004637315) (leaf 91819355463811)))) (.fork (.fork (leaf 1122313) (.fork (leaf 22541666164743) (leaf 40133852209159))) (.fork (leaf 40134925950983) (.fork (leaf 22541666164741) (leaf 40133852209157))))) (.fork (.fork (.fork (leaf 40134925950981) (leaf 40134926082057)) (.fork (leaf 84122371432583) (.fork (leaf 92918464454791) (leaf 110510650499207)))) (.fork (.fork (leaf 92919001325703) (.fork (leaf 110511187370119) (leaf 110512261111943))) (.fork (leaf 84122371432581) (.fork (leaf 92918464454789) (leaf 110510650499205)))))) (.fork (.fork (.fork (.fork (leaf 92919001325701) (leaf 110511187370117)) (.fork (leaf 110512261111941) (.fork (leaf 92919001391241) (leaf 110511187435657)))) (.fork (.fork (leaf 110512261177481) (.fork (leaf 118482109704489460334379140) (leaf 118482109776547054372307076))) (.fork (leaf 118482109776551452418818180) (.fork (leaf 118482109776551452888604806) (leaf 1138699))))) (.fork (.fork (.fork (leaf 14844279480323) (.fork (leaf 14844413698051) (leaf 23641312026627))) (.fork (leaf 41233498071043) (.fork (leaf 85221748859011) (leaf 1155085)))) (.fork (.fork (leaf 42333143932933) (.fork (leaf 42334217674757) (leaf 42334217805837))) (.fork (leaf 80999653353768227677749252) (.fork (leaf 95117487743109) (leaf 119691183116071077963448452)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 119691183188135269272494218) (leaf 119691183188135269071143044)) (.fork (leaf 1171471) (.fork (leaf 43432789794823) (leaf 43433863536647)))) (.fork (.fork (leaf 43433863667727) (.fork (leaf 81604190059559036492267526) (leaf 81605370723237347941498886))) (.fork (leaf 81605370723245044590043146) (.fork (leaf 87420906365063) (leaf 96216999387271))))) (.fork (.fork (.fork (leaf 113809185431687) (leaf 96217938927759)) (.fork (leaf 113810124972175) (.fork (leaf 113811198713999) (leaf 96217938911367)))) (.fork (.fork (leaf 113810124955783) (.fork (leaf 113811198828687) (leaf 79724190736521))) (.fork (leaf 114908697059469) (.fork (leaf 97316511015049) (leaf 114908697059465)))))) (.fork (.fork (.fork (.fork (leaf 114910844559503) (leaf 114908697043081)) (.fork (leaf 114910844559497) (.fork (leaf 120900256599719085723451528) (leaf 1204243)))) (.fork (.fork (leaf 14844816416771) (.fork (leaf 14844950634499) (leaf 85222151577731))) (.fork (leaf 85222285795459) (.fork (leaf 1220629) (leaf 15944596496389))))) (.fork (.fork (.fork (leaf 29139004497941) (.fork (leaf 46731190542357) (leaf 29138736029701))) (.fork (leaf 46730922074117) (.fork (leaf 46732801155093) (leaf 46732801187861)))) (.fork (.fork (leaf 46732801122309) (.fork (leaf 83417800140907063963435012) (leaf 83418980840614172431630340))) (.fork (leaf 83418980840616371454885892) (.fork (leaf 99516071190661) (leaf 117108257235077))))))) (.fork (.fork (.fork (.fork (.fork (leaf 117110136316053) (leaf 117110136283269)) (.fork (leaf 122108149311589196837830788) (.fork (leaf 122109330011298504329281668) (leaf 1237015)))) (.fork (.fork (leaf 17044108140551) (.fork (leaf 30238650343447) (leaf 47830836387863))) (.fork (leaf 30238247673863) (.fork (leaf 47830433718279) (leaf 47832447000599))))) (.fork (.fork (.fork (leaf 47830836371463) (.fork (leaf 47832446984199) (leaf 84022336846697872777953286))) (.fork (leaf 87421443301511) (.fork (leaf 100615985504407) (leaf 1253401)))) (.fork (.fork (leaf 18143619768341) (.fork (leaf 13745439023113) (leaf 31337759301653))) (.fork (leaf 31337759285257) (.fork (leaf 48929945329673) (leaf 84626873552489231146975240)))))) (.fork (.fork (.fork (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107210772)) (.fork (leaf 84628054252196339615170568) (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376)))) (.fork (.fork (leaf 123317222723171364021371016) (.fork (leaf 123318403314792081432674440) (leaf 123318403422882320981606548))) (.fork (leaf 123318403422882320981606536) (.fork (leaf 123318403422882320981590152) (leaf 26))))) (.fork (.fork (.fork (leaf 1946378251) (.fork (leaf 3959660571) (leaf 6107144219))) (.fork (leaf 3959676955) (.fork (leaf 6107160603) (leaf 3959644171)))) (.fork (.fork (leaf 6107127819) (.fork (leaf 698225385127853240133640929290) (leaf 10671579283))) (.fork (leaf 12550660251) (.fork (leaf 14698143899) (leaf 12550627475))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 14698111123) (leaf 15944730714125)) (.fork (leaf 51129237069845) (.fork (leaf 85837127663781805736230924) (leaf 1302559)))) (.fork (.fork (leaf 17044242358287) (.fork (leaf 34636696870935) (leaf 52228882915351))) (.fork (leaf 52228882915343) (.fork (leaf 86441664369572614550765582) (leaf 87421577519247))))) (.fork (.fork (.fork (leaf 105014032031895) (leaf 122606218076311)) (.fork (leaf 105014032031887) (.fork (leaf 122606218076303) (leaf 122608365592731)))) (.fork (.fork (leaf 1318945) (.fork (leaf 35736342749209) (leaf 35736342732825))) (.fork (leaf 106113677910161) (.fork (leaf 123708011454623) (leaf 106113677861009)))))) (.fork (.fork (.fork (.fork (leaf 123708011454617) (leaf 123708011454609)) (.fork (leaf 1335331) (.fork (leaf 54428308889603) (leaf 54428443107331)))) (.fork (.fork (leaf 54428711542787) (.fork (leaf 124805644050563) (leaf 124805778268291))) (.fork (leaf 124806046703747) (.fork (leaf 124806583574659) (leaf 1351717))))) (.fork (.fork (.fork (leaf 29140078370853) (.fork (leaf 24741763391493) (leaf 55528357437477))) (.fork (leaf 29139809902597) (.fork (leaf 55528894308389) (leaf 55528088969221)))) (.fork (.fork (leaf 88255274378863047984037892) (.fork (leaf 88255274414891845003001860) (leaf 88255274414894044026257412))) (.fork (leaf 99517413531813) (.fork (leaf 95119098552453) (leaf 125905692598437))))))) (.fork (.fork (.fork (.fork (.fork (leaf 99517145063557) (leaf 125906229469349)) (.fork (leaf 125905424130181) (.fork (leaf 99517413499013) (leaf 125906229436549)))) (.fork (.fork (leaf 126945623549545180858433668) (.fork (leaf 126945623585573977877397636) (leaf 1368103))) (.fork (leaf 30239724216359) (.fork (leaf 25841275035655) (leaf 56628003282983))))) (.fork (.fork (.fork (leaf 30239321546759) (.fork (leaf 56628540153895) (leaf 56627600613383))) (.fork (leaf 30239724199943) (.fork (leaf 56628540203047) (leaf 56628003266567)))) (.fork (.fork (leaf 88859811084653856798556166) (.fork (leaf 88859811120685952352403462) (leaf 100617059377319))) (.fork (leaf 96218610196615) (.fork (leaf 127005338443943) (leaf 100616656707719)))))) (.fork (.fork (.fork (.fork (leaf 127005875314855) (leaf 127004935774343)) (.fork (leaf 127005875364007) (.fork (leaf 127548389367904913555996806) (leaf 127550160255335989672951942)))) (.fork (.fork (leaf 127550160291364786691915910) (.fork (leaf 127550160291368085226799238) (leaf 1384489))) (.fork (leaf 26940786663461) (.fork (leaf 57727112241189) (leaf 57728185999397))))) (.fork (.fork (.fork (leaf 89462576903014139050622984) (.fork (leaf 89464347826477860678582308) (leaf 89464347790445215167578120))) (.fork (leaf 89464347826474012186542088) (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896)))) (.fork (.fork (leaf 128104447402149) (.fork (leaf 128152926073696271925018760) (leaf 128154696997159993552978084))) (.fork (leaf 128154696961127348041973896) (.fork (leaf 128154696997159993552978056) (leaf 128154696997159993552961672)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 90068884532266470469812234) (leaf 90068884532267569981440010)) (.fork (leaf 128759233702948603344208010) (.fork (leaf 128759233702949702855835786) (leaf 1417261)))) (.fork (.fork (leaf 24741897609229) (.fork (leaf 59926403964965) (leaf 33538124849165))) (.fork (leaf 59927477723173) (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620))))) (.fork (.fork (.fork (leaf 90673421184014633310388236) (leaf 90673421238059478307651596)) (.fork (leaf 90673421238057828838834188) (.fork (leaf 90673421238059478307602444) (leaf 130304812884139)))) (.fork (.fork (leaf 103915460010125) (.fork (leaf 130304812884133) (leaf 130303739076749))) (.fork (leaf 130304812884109) (.fork (leaf 129361999467265690067828876) (leaf 129363770408741611182047396)))))) (.fork (.fork (.fork (.fork (leaf 129363770354696766184784012) (leaf 129363770408741611182047372)) (.fork (leaf 129363770408741611181998220) (.fork (leaf 1433647) (leaf 91276186993368266130636814)))) (.fork (.fork (leaf 91277957943850287122169894) (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102))) (.fork (leaf 131403384971407) (.fork (leaf 129968307114532419996565670) (leaf 1450033))))) (.fork (.fork (.fork (leaf 35737416622125) (.fork (leaf 35737416622121) (leaf 35737416605737))) (.fork (leaf 106114751783057) (.fork (leaf 132504104607919) (leaf 106114751766673)))) (.fork (.fork (leaf 132504104607917) (.fork (leaf 106114751733905) (leaf 132504104607913))) (.fork (leaf 132504104607889) (.fork (leaf 92487031319405306755432466) (leaf 92487031319406406267060242))))))) (.fork (.fork (.fork (.fork (.fork (leaf 131177380490087439629828242) (leaf 131177380490088539141456018)) (.fork (leaf 1482805) (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380)))) (.fork (.fork (leaf 93091568025198314593337364) (.fork (leaf 93091568007182266614972436) (leaf 93091568025198314593222676))) (.fork (leaf 103915996995733) (.fork (leaf 103915996881045) (leaf 134702859460773))))) (.fork (.fork (.fork (leaf 134702859460757) (.fork (leaf 134702322458773) (leaf 131781917195880447467733156))) (.fork (leaf 131781917177864399489368212) (.fork (leaf 131781917195880447467618452) (leaf 1499191)))) (.fork (.fork (leaf 30239992635415) (.fork (leaf 65424633258023) (leaf 93694038668630720082395158))) (.fork (leaf 93696104730989123407855654) (.fork (leaf 93696104730989123407855638) (leaf 93696104703966975552176150)))))) (.fork (.fork (.fork (.fork (leaf 93696104730989123407757334) (leaf 135801968418983)) (.fork (leaf 132384387839312852956790934) (.fork (leaf 132386453901671256282251430) (leaf 132386453901671256282251414)))) (.fork (.fork (leaf 132386453901671256282153110) (.fork (leaf 132386453901670706190794902) (leaf 1515577))) (.fork (leaf 35737953558581) (.fork (leaf 35737953558569) (leaf 35737953558553))))) (.fork (.fork (.fork (leaf 35737953542185) (.fork (leaf 35737953542169) (leaf 35737953443865))) (.fork (leaf 106115288719541) (.fork (leaf 106115288719529) (leaf 106115288719513)))) (.fork (.fork (leaf 136902151184567) (.fork (leaf 106115288703145) (leaf 106115288703129))) (.fork (leaf 136902151184565) (.fork (leaf 106115288604825) (leaf 136902151184553)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184537) (leaf 1531963)) (.fork (leaf 67624059232283) (.fork (leaf 67623924949019) (leaf 67623924883483)))) (.fork (.fork (leaf 138001394393243) (.fork (leaf 138001528610971) (leaf 138001260109979))) (.fork (leaf 138001260044443) (.fork (leaf 1548349) (leaf 35738221977645))))) (.fork (.fork (.fork (leaf 35738221977629) (leaf 35738221912093)) (.fork (leaf 68723839311917) (.fork (leaf 68723839311901) (leaf 95509714816837451367415836)))) (.fork (.fork (leaf 106115557138605) (.fork (leaf 139101174472885) (leaf 139101174472877))) (.fork (leaf 134200063987519584241811612) (.fork (leaf 1564735) (leaf 35738356211759)))))) (.fork (.fork (.fork (.fork (leaf 35738356211743) (leaf 35738356146207)) (.fork (leaf 69823350956079) (.fork (leaf 69823350956063) (leaf 106115691372719)))) (.fork (.fork (leaf 106115691372703) (.fork (leaf 140200686117047) (leaf 106115691307167))) (.fork (leaf 140200686117039) (.fork (leaf 140200686117023) (leaf 64))))) (.fork (.fork (.fork (leaf 4362592317) (.fork (leaf 4362592313) (leaf 4362592305))) (.fork (leaf 4362592289) (.fork (leaf 8657575999) (leaf 4362575929)))) (.fork (.fork (leaf 4362575921) (.fork (leaf 4362575905) (leaf 8657575997))) (.fork (leaf 4362543153) (.fork (leaf 4362543137) (leaf 4362477601))))))) (.fork (.fork (.fork (.fork (.fork (leaf 8657575985) (leaf 8657575969)) (.fork (leaf 792320313167227029817276104736) (.fork (leaf 12953575613) (leaf 12953575601)))) (.fork (.fork (leaf 12953559225) (.fork (leaf 12953559217) (leaf 17248559293))) (.fork (leaf 12953526449) (.fork (leaf 12953526433) (leaf 17248559289))))) (.fork (.fork (.fork (leaf 12953460897) (.fork (leaf 17248559281) (leaf 17248559265))) (.fork (leaf 1109271653573455062324326301856) (.fork (leaf 1597507) (leaf 54430456635395)))) (.fork (.fork (leaf 54430590853123) (.fork (leaf 54430859288579) (leaf 124807791796355))) (.fork (leaf 124807926014083) (.fork (leaf 124808731320451) (leaf 1613893)))))) (.fork (.fork (.fork (.fork (leaf 46734412161093) (leaf 55530505183301)) (.fork (leaf 42336097181701) (.fork (leaf 55531042086981) (leaf 46734412128261)))) (.fork (.fork (leaf 55530505150469) (.fork (leaf 97926681115941660810297348) (leaf 125908377215173))) (.fork (leaf 117111478853765) (.fork (leaf 125908377182341) (leaf 136617030286625992909299906))))) (.fork (.fork (.fork (leaf 136617030250594996665729156) (.fork (leaf 136617030286625992707948676) (leaf 47834058006599))) (.fork (leaf 56630151028807) (.fork (leaf 43435608825863) (leaf 56630687899719)))) (.fork (.fork (leaf 47833655336967) (.fork (leaf 56629748359175) (leaf 56630687948871))) (.fork (leaf 47834057990151) (.fork (leaf 56630687883271) (leaf 98531217785703672605851654)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 127007486173319) (leaf 137220976660575446774595718)) (.fork (leaf 137221566992414602499211398) (.fork (leaf 137221566992417901034094726) (leaf 1646665)))) (.fork (.fork (leaf 44535120453701) (.fork (leaf 40136939708425) (leaf 57729796874311))) (.fork (leaf 57729259986953) (.fork (leaf 57729796874309) (leaf 57729259970569))))) (.fork (.fork (.fork (leaf 57729796874249) (leaf 99135754527527676485877828)) (.fork (leaf 99135164195684672269221896) (.fork (leaf 99135754491495030974873608) (leaf 99135754527523827993837576)))) (.fork (.fork (leaf 99135754527527676485877768) (.fork (leaf 99135754527527676485861384) (leaf 137826103698209809360273604))) (.fork (leaf 137825513366366805143617672) (.fork (leaf 137826103662177163849269384) (leaf 137826103698209809360273544)))))) (.fork (.fork (.fork (.fork (leaf 137826103698209809360257160) (leaf 99740291233317385788735498)) (.fork (leaf 138430640403998419151503498) (.fork (leaf 1679437) (leaf 51132458688525)))) (.fork (.fork (leaf 51132727140421) (.fork (leaf 59928820162629) (leaf 44535388872717))) (.fork (leaf 51132727140365) (.fork (leaf 59928551661581) (leaf 100344827939109294114947140))))) (.fork (.fork (.fork (leaf 100344237589254090412032012) (.fork (leaf 100344827885064449117683724) (leaf 100344827939109294114947084))) (.fork (leaf 100344827939107644646129676) (.fork (leaf 100344827939109294114897932) (leaf 1695823)))) (.fork (.fork (leaf 44535523139655) (.fork (leaf 52232238784587) (leaf 61028197523471))) (.fork (leaf 61029271330831) (.fork (leaf 100949364644900102929465414) (leaf 100948774286038799349235726))))))) (.fork (.fork (.fork (.fork (.fork (leaf 100949364581849158054887438) (leaf 100949364644900102929465358)) (.fork (leaf 100949364644900102929432590) (.fork (leaf 131405532684431) (leaf 139639713815582235803861190)))) (.fork (.fork (leaf 1712209) (.fork (leaf 44535523156041) (leaf 101553901350691461298454544))) (.fork (leaf 132506252353743) (.fork (leaf 123709085573265) (leaf 132505178595473))))) (.fork (.fork (.fork (leaf 132506252353737) (.fork (leaf 123709085524113) (leaf 132505178546321))) (.fork (leaf 132506252353681) (.fork (leaf 102158438020455122562727954) (leaf 140848787191138354948751506)))) (.fork (.fork (leaf 1744981) (.fork (leaf 64327672045651) (leaf 51132995624981))) (.fork (leaf 64327135158341) (.fork (leaf 46734814781461) (leaf 64327135158293)))))) (.fork (.fork (.fork (.fork (leaf 64327672045589) (leaf 102762974726248130400632900)) (.fork (leaf 102762974708232082422267924) (.fork (leaf 102762974726248130400518164) (leaf 121510599237829)))) (.fork (.fork (leaf 134705007239381) (.fork (leaf 121510599237781) (leaf 134705007206597))) (.fork (leaf 134705007206549) (.fork (leaf 141453323896930263275028676) (leaf 141452438435198677238186132))))) (.fork (.fork (.fork (leaf 141453323896930263275028628) (.fork (leaf 141453323878914215296663700) (leaf 141453323896928613806145684))) (.fork (leaf 65427317923927) (.fork (leaf 52232775720983) (leaf 65426781003847)))) (.fork (.fork (leaf 103367511432038939215151174) (.fork (leaf 103366625961301253300994070) (leaf 103367511432038939215151126))) (.fork (leaf 103367511405016791359471638) (.fork (leaf 103367511432038939215052822) (leaf 103367511432038389123694614))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1777753) (leaf 48934106603593)) (.fork (leaf 48934106603545) (.fork (leaf 48934106505241) (leaf 48933972287513)))) (.fork (.fork (leaf 123709622493385) (.fork (leaf 136904298930389) (leaf 123709622493337))) (.fork (leaf 136903762026697) (.fork (leaf 136903762026649) (leaf 136904298930377))))) (.fork (.fork (.fork (leaf 123709622395033) (leaf 136904298930329)) (.fork (leaf 136903761928345) (.fork (leaf 142661511833270045606740120) (leaf 1794139)))) (.fork (.fork (leaf 67626206978075) (.fork (leaf 67626341195803) (leaf 67626072694811))) (.fork (leaf 67626072629275) (.fork (leaf 138003542139035) (leaf 138003676356763)))))) (.fork (.fork (.fork (.fork (leaf 138003407855771) (leaf 1810525)) (.fork (leaf 68725718556749) (.fork (leaf 51132995575837) (leaf 68725718491165)))) (.fork (.fork (leaf 105181121531399715726983196) (.fork (leaf 139103322218709) (leaf 143870437670901272314216604))) (.fork (leaf 143871470702081848601313436) (.fork (leaf 143871470688569400049107100) (leaf 1826911))))) (.fork (.fork (.fork (leaf 69825364418639) (.fork (leaf 52232641437727) (leaf 69825364418591))) (.fork (leaf 69825364353055) (.fork (leaf 105785658228184424664121374) (leaf 123710025097375)))) (.fork (.fork (leaf 140202833862815) (.fork (leaf 123710025212121) (leaf 141302345441489))) (.fork (leaf 145080544100153216969932960) (.fork (leaf 145080544100153216969867424) (leaf 145080544100153216701431968))))))) (.fork (.fork (.fork (.fork (.fork (leaf 145080544100152117189804192) (leaf 98)) (.fork (leaf 226) (.fork (leaf 6913040483) (leaf 7181475939)))) (.fork (.fork (leaf 7718346851) (.fork (leaf 7718363235) (leaf 6913024067))) (.fork (leaf 7718330435) (.fork (leaf 7718330403) (leaf 6644326435))))) (.fork (.fork (.fork (leaf 876496006111077417330701516834) (.fork (leaf 15504023779) (leaf 15772459235))) (.fork (leaf 16309330147) (.fork (leaf 15369789635) (leaf 15369789603)))) (.fork (.fork (leaf 15772475619) (.fork (leaf 16309346531) (leaf 15504007363))) (.fork (leaf 15504007331) (.fork (leaf 16309379299) (leaf 15772442819)))))) (.fork (.fork (.fork (.fork (leaf 15772442787) (leaf 16309313731)) (.fork (leaf 16309313699) (.fork (leaf 15235309731) (leaf 1193447346517305449837751713954)))) (.fork (.fork (leaf 1876069) (.fork (leaf 59930430972003) (leaf 64328477483107))) (.fork (leaf 57731139264581) (.fork (leaf 57731139264549) (leaf 64328745918563))))) (.fork (.fork (.fork (leaf 59930162520101) (.fork (leaf 64328209031237) (leaf 107598678076773038304034852))) (.fork (leaf 130307766132963) (.fork (leaf 128108474425541) (leaf 128108474425509)))) (.fork (.fork (leaf 134706081079523) (.fork (leaf 130307497681093) (leaf 130307497681061))) (.fork (leaf 134705544192197) (.fork (leaf 134705544192165) (leaf 125909316706469)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 146289027247455171178430628) (leaf 1892455)) (.fork (leaf 61029942616163) (.fork (leaf 65427989127267) (leaf 57731273482311)))) (.fork (.fork (leaf 57731273482279) (.fork (leaf 61029808365607) (leaf 65427854876711))) (.fork (leaf 56631493189671) (.fork (leaf 108203214782563847118569510) (leaf 131407277777123))))) (.fork (.fork (.fork (leaf 135805324288227) (leaf 128108608643271)) (.fork (leaf 128108608643239) (.fork (leaf 135805726941411) (leaf 131407143526599)))) (.fork (.fork (leaf 131407143526567) (.fork (leaf 135805190037703) (leaf 135805190037671))) (.fork (leaf 127008828350631) (.fork (leaf 146893563953245979992965286) (leaf 1908841)))))) (.fork (.fork (.fork (.fork (leaf 57731273269289) (leaf 57731139051561)) (.fork (leaf 108807751488355205487820872) (.fork (leaf 108807751488355205487820840) (leaf 108807751488355205487591464)))) (.fork (.fork (leaf 108807751488355205353373736) (.fork (leaf 136905372803303) (leaf 132506789404873))) (.fork (leaf 132506789404841) (.fork (leaf 136904835915977) (leaf 136904835915945))))) (.fork (.fork (.fork (leaf 136905372803301) (.fork (leaf 132506789388489) (leaf 132506789388457))) (.fork (leaf 136904835899593) (.fork (leaf 136904835899561) (leaf 136905372803273)))) (.fork (.fork (leaf 136905372803241) (.fork (leaf 132506789159081) (leaf 147497805479605312215908520))) (.fork (leaf 1925227) (.fork (leaf 67627280851043) (leaf 67627415068771))))))) (.fork (.fork (.fork (.fork (.fork (leaf 67627146567755) (leaf 67627146567723)) (.fork (leaf 138004616012003) (.fork (leaf 138004750229731) (leaf 1941613)))) (.fork (.fork (leaf 68726792429645) (.fork (leaf 59930162339885) (leaf 68726792233005))) (.fork (leaf 110016824881924623630630956) (.fork (leaf 139104396091621) (leaf 132507057823917))))) (.fork (.fork (.fork (leaf 139104396091565) (.fork (leaf 148707174052606756505026764) (leaf 148706731317236538923385004))) (.fork (leaf 148707174039094307952623788) (.fork (leaf 1957999) (leaf 69826438291503)))) (.fork (.fork (leaf 61029808201775) (.fork (leaf 69826438094895) (leaf 110621361578709332567834702))) (.fork (leaf 110621361578709332567834670) (.fork (leaf 140203907735783) (leaf 132507192058063)))))) (.fork (.fork (.fork (.fork (leaf 132507192058031) (leaf 140203907735759)) (.fork (leaf 140203907735727) (.fork (leaf 132507191861423) (leaf 149311194236051052899713198)))) (.fork (.fork (leaf 149311710744885116767158446) (.fork (leaf 132507192107241) (leaf 132507192107217))) (.fork (leaf 132507192074449) (.fork (leaf 132507057856721) (leaf 132507057660081))))) (.fork (.fork (.fork (leaf 132506789224625) (.fork (leaf 149916247450678124873580752) (leaf 149916247450678124873580720))) (.fork (leaf 149916247450678124873384112) (.fork (leaf 149916247450678124604948656) (leaf 149916247450677025093320880)))) (.fork (.fork (leaf 1990771) (.fork (leaf 67627817787491) (leaf 67627952005219))) (.fork (leaf 67627683438675) (.fork (leaf 67627683438643) (leaf 138005152948451))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138005287166179) (leaf 138005018599603)) (.fork (leaf 2007157) (.fork (leaf 68727329300565) (leaf 68727329300533)))) (.fork (.fork (leaf 68727329169461) (.fork (leaf 64328208916533) (leaf 112434676557187077582389332))) (.fork (leaf 112434676557187077582389300) (.fork (leaf 112434528969722038816768052) (leaf 139104933028069))))) (.fork (.fork (.fork (leaf 139104933028053) (leaf 139104933028021)) (.fork (leaf 136905641205973) (.fork (leaf 136905641205941) (leaf 136905641074869)))) (.fork (.fork (leaf 151125025714356761367576756) (.fork (leaf 2023543) (leaf 69826975162455))) (.fork (leaf 69826975031351) (.fork (leaf 65427854778423) (leaf 140204444672231)))))) (.fork (.fork (.fork (.fork (leaf 140204444672183) (leaf 136905775440055)) (.fork (leaf 140204310323383) (.fork (leaf 151729562420147570182111414) (leaf 136905775554793)))) (.fork (.fork (leaf 136905775456473) (.fork (leaf 136905775325369) (leaf 136905641107641))) (.fork (leaf 136904835801273) (.fork (leaf 152334099125940578825339096) (leaf 152334099125940578825339064))))) (.fork (.fork (.fork (leaf 152334099125940578825207992) (.fork (leaf 152333840858011647692439736) (leaf 152334099125940578019901624))) (.fork (leaf 152334099125939478508273848) (.fork (leaf 122) (leaf 250)))) (.fork (.fork (leaf 8389615723) (.fork (leaf 8389615707) (leaf 8389615675))) (.fork (leaf 8523833459) (.fork (leaf 8523833435) (leaf 8255332459))))))) (.fork (.fork (.fork (.fork (.fork (leaf 8255332443) (leaf 8255332411)) (.fork (leaf 8255266907) (.fork (leaf 8255266875) (leaf 8255135803)))) (.fork (.fork (leaf 935920755438411884356153589818) (.fork (leaf 17114833147) (leaf 16980599027))) (.fork (leaf 16980599019) (.fork (leaf 16980599003) (leaf 17114816755))))) (.fork (.fork (.fork (leaf 17114816699) (leaf 16846315755)) (.fork (leaf 16846315707) (.fork (leaf 16846250203) (leaf 16846250171)))) (.fork (.fork (leaf 1252872095844639916863203786938) (.fork (leaf 2072701) (leaf 68727732084845))) (.fork (leaf 68727732084829) (.fork (leaf 68727732084797) (leaf 114852675792886373586534460)))))) (.fork (.fork (.fork (.fork (leaf 139105067245805) (leaf 139105067245789)) (.fork (leaf 139105067245757) (.fork (leaf 139105067180253) (leaf 139105067180221)))) (.fork (.fork (leaf 139105067049149) (.fork (leaf 153543024963568506460930236) (leaf 2089087))) (.fork (leaf 70927023825015) (.fork (leaf 70927023825007) (leaf 69827243729007))))) (.fork (.fork (.fork (leaf 69827243728991) (.fork (leaf 69827243728959) (leaf 69827243663455))) (.fork (leaf 115457138711701987074490430) (.fork (leaf 140204578889967) (leaf 140204578889951)))) (.fork (.fork (leaf 140204578824415) (.fork (leaf 140204578824383) (leaf 154147487882384119948886206))) (.fork (leaf 141304358904001) (.fork (leaf 141304358772929) (leaf 141304224686273)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141304224555201) (leaf 141303956250817)) (.fork (leaf 141303956119745) (.fork (leaf 141303419248833) (leaf 4210947)))) (.fork (.fork (leaf 4235779) (.fork (leaf 4243715) (leaf 4268551))) (.fork (leaf 4276483) (.fork (leaf 4301323) (leaf 4309251))))) (.fork (.fork (.fork (leaf 4334095) (leaf 4342019)) (.fork (leaf 4366867) (.fork (leaf 4227333) (leaf 4243717)))) (.fork (.fork (leaf 4210951) (.fork (leaf 4260103) (leaf 4309255))) (.fork (leaf 4227341) (.fork (leaf 4243725) (leaf 4210959)))))) (.fork (.fork (.fork (.fork (leaf 4260111) (leaf 4227349)) (.fork (leaf 4243733) (.fork (leaf 4260119) (leaf 4227353)))) (.fork (.fork (leaf 4260121) (.fork (leaf 4276505) (leaf 4325657))) (.fork (leaf 4210971) (.fork (leaf 4243739) (leaf 4292891))))) (.fork (.fork (.fork (leaf 4325659) (.fork (leaf 4342043) (leaf 4227357))) (.fork (leaf 4243741) (.fork (leaf 4210975) (leaf 4260127)))) (.fork (.fork (leaf 4227365) (.fork (leaf 4243749) (leaf 4210983))) (.fork (leaf 4260135) (.fork (leaf 4227369) (leaf 4260137))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4276521) (leaf 4309289)) (.fork (leaf 4358441) (.fork (leaf 4210987) (leaf 4292907)))) (.fork (.fork (leaf 4309291) (.fork (leaf 4227373) (leaf 4243757))) (.fork (leaf 4210991) (.fork (leaf 4260143) (leaf 4210995))))) (.fork (.fork (.fork (leaf 4276531) (.fork (leaf 4325683) (leaf 4227381))) (.fork (leaf 4243765) (.fork (leaf 4210999) (leaf 4260151)))) (.fork (.fork (leaf 4325687) (.fork (leaf 4243773) (leaf 4292929))) (.fork (leaf 4227397) (.fork (leaf 4243781) (leaf 4211015)))))) (.fork (.fork (.fork (.fork (leaf 4227401) (leaf 4260169)) (.fork (leaf 4276553) (.fork (leaf 4309321) (leaf 4342089)))) (.fork (.fork (leaf 4211019) (.fork (leaf 4292939) (leaf 4309323))) (.fork (leaf 4227405) (.fork (leaf 4243789) (leaf 4211023))))) (.fork (.fork (.fork (leaf 4260175) (.fork (leaf 4227409) (leaf 4292945))) (.fork (leaf 4211027) (.fork (leaf 4276563) (leaf 4325715)))) (.fork (.fork (leaf 4227413) (.fork (leaf 4243797) (leaf 4211031))) (.fork (leaf 4260183) (.fork (leaf 4227421) (leaf 4243805))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4260191) (leaf 4211043)) (.fork (leaf 4243811) (.fork (leaf 4276579) (leaf 4309347)))) (.fork (.fork (leaf 4358499) (.fork (leaf 4243813) (leaf 4211047))) (.fork (leaf 4260199) (.fork (leaf 4227433) (leaf 4309353))))) (.fork (.fork (.fork (leaf 4227437) (leaf 4211055)) (.fork (leaf 4227445) (.fork (leaf 4243829) (leaf 4211067)))) (.fork (.fork (leaf 4292987) (.fork (leaf 4358523) (leaf 4227453))) (.fork (leaf 4243837) (.fork (leaf 4211071) (leaf 4260223)))))) (.fork (.fork (.fork (.fork (leaf 4407683) (leaf 4432411)) (.fork (leaf 4440451) (.fork (leaf 4465183) (leaf 4473219)))) (.fork (.fork (leaf 4497955) (.fork (leaf 4505987) (leaf 4530727))) (.fork (leaf 4538755) (.fork (leaf 4563499) (leaf 4424069))))) (.fork (.fork (.fork (leaf 4440453) (.fork (leaf 4424073) (leaf 4456841))) (.fork (leaf 4473225) (.fork (leaf 4424077) (leaf 4440461)))) (.fork (.fork (leaf 4424081) (.fork (leaf 4456849) (leaf 4489617))) (.fork (leaf 4506001) (.fork (leaf 4538769) (leaf 4424085))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4440469) (leaf 4424089)) (.fork (leaf 4456857) (.fork (leaf 4473241) (leaf 4522393)))) (.fork (.fork (leaf 4538777) (.fork (leaf 4424101) (leaf 4440485))) (.fork (leaf 4407719) (.fork (leaf 4456871) (leaf 4555175))))) (.fork (.fork (.fork (leaf 4424105) (.fork (leaf 4456873) (leaf 4473257))) (.fork (leaf 4506025) (.fork (leaf 4555177) (leaf 4407723)))) (.fork (.fork (leaf 4489643) (.fork (leaf 4424109) (leaf 4440493))) (.fork (leaf 4407727) (.fork (leaf 4456879) (leaf 4407731)))))) (.fork (.fork (.fork (.fork (leaf 4440499) (leaf 4522419)) (.fork (leaf 4424117) (.fork (leaf 4440501) (leaf 4407735)))) (.fork (.fork (leaf 4456887) (.fork (leaf 4522423) (leaf 4424125))) (.fork (leaf 4440509) (.fork (leaf 4424129) (leaf 4456897))))) (.fork (.fork (.fork (leaf 4489665) (.fork (leaf 4522433) (leaf 4555201))) (.fork (leaf 4424133) (.fork (leaf 4440517) (leaf 4407751)))) (.fork (.fork (leaf 4456903) (.fork (leaf 4473287) (leaf 4506055))) (.fork (leaf 4538823) (.fork (leaf 4424137) (leaf 4456905)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4473289) (leaf 4506057)) (.fork (leaf 4538825) (.fork (leaf 4407755) (leaf 4407759)))) (.fork (.fork (leaf 4407763) (.fork (leaf 4440531) (leaf 4522451))) (.fork (leaf 4424149) (.fork (leaf 4440533) (leaf 4473301))))) (.fork (.fork (.fork (leaf 4424153) (leaf 4473305)) (.fork (leaf 4522457) (.fork (leaf 4424157) (leaf 4440541)))) (.fork (.fork (leaf 4489693) (.fork (leaf 4424161) (leaf 4456929))) (.fork (leaf 4489697) (.fork (leaf 4522465) (leaf 4538849)))))) (.fork (.fork (.fork (.fork (leaf 4407779) (leaf 4440547)) (.fork (leaf 4473315) (.fork (leaf 4506083) (leaf 4555235)))) (.fork (.fork (leaf 4440549) (.fork (leaf 4407783) (leaf 4424169))) (.fork (leaf 4506089) (.fork (leaf 4424173) (leaf 4440557))))) (.fork (.fork (.fork (leaf 4407791) (.fork (leaf 4456943) (leaf 4489711))) (.fork (leaf 4424177) (.fork (leaf 4456945) (leaf 4489713)))) (.fork (.fork (leaf 4506097) (.fork (leaf 4555249) (leaf 4424181))) (.fork (leaf 4440565) (.fork (leaf 4407799) (leaf 4456951))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4424185) (leaf 4456953)) (.fork (leaf 4473337) (.fork (leaf 4522489) (leaf 4555257)))) (.fork (.fork (leaf 4407803) (.fork (leaf 4440571) (leaf 4489723))) (.fork (leaf 4440573) (.fork (leaf 4407807) (leaf 4456959))))) (.fork (.fork (.fork (leaf 4489727) (.fork (leaf 9663807499) (leaf 9664815120))) (.fork (leaf 1204235) (.fork (leaf 10200743947) (leaf 10201686040)))) (.fork (.fork (leaf 286731) (.fork (leaf 1335307) (leaf 1138723))) (.fork (leaf 1335435) (.fork (leaf 11274616843) (leaf 11275427880)))))) (.fork (.fork (.fork (.fork (leaf 11543085067) (leaf 11543863340)) (.fork (leaf 11677319179) (.fork (leaf 12080021515) (leaf 1531915)))) (.fork (.fork (leaf 1532043) (.fork (leaf 548875) (leaf 1597451))) (.fork (leaf 1138755) (.fork (leaf 1597579) (leaf 13422362635))))) (.fork (.fork (.fork (leaf 13825064971) (.fork (leaf 13825564750) (leaf 14227767307))) (.fork (leaf 1794059) (.fork (leaf 1794187) (leaf 15033171979)))) (.fork (.fork (leaf 15033524320) (.fork (leaf 876555) (leaf 1925131))) (.fork (leaf 1138795) (.fork (leaf 1925259) (leaf 16107044875)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16107266160) (leaf 942091)) (.fork (leaf 1990667) (.fork (leaf 1138803) (leaf 1990795)))) (.fork (.fork (leaf 9663832080) (.fork (leaf 9866182672) (leaf 83572547584016))) (.fork (leaf 9663963152) (.fork (leaf 10939924496) (leaf 92368640737296))))) (.fork (.fork (.fork (leaf 94567664025616) (leaf 95667175669776)) (.fork (leaf 98965710602256) (.fork (leaf 100065222246416) (leaf 9664159760)))) (.fork (.fork (leaf 12550537232) (.fork (leaf 9664225296) (leaf 13087408144))) (.fork (leaf 109960827043856) (.fork (leaf 113259361976336) (leaf 116557896908816)))))) (.fork (.fork (.fork (.fork (leaf 9664421904) (leaf 14698020880)) (.fork (leaf 123154966773776) (.fork (leaf 9664552976) (leaf 15771762704)))) (.fork (.fork (leaf 131951059927056) (.fork (leaf 9664618512) (leaf 16308633616))) (.fork (leaf 10200743955) (.fork (leaf 10201751576) (leaf 286739))))) (.fork (.fork (.fork (leaf 1335315) (.fork (leaf 1204259) (leaf 1335443))) (.fork (leaf 11274616851) (.fork (leaf 11275493416) (leaf 12080021523)))) (.fork (.fork (leaf 12214255635) (.fork (leaf 1531923) (leaf 1204283))) (.fork (leaf 1532051) (.fork (leaf 548883) (leaf 1597459))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1204291) (leaf 1597587)) (.fork (leaf 13422362643) (.fork (leaf 13422977096) (leaf 13825064979)))) (.fork (.fork (leaf 13825630286) (.fork (leaf 14227767315) (leaf 1794067))) (.fork (leaf 1204315) (.fork (leaf 1794195) (leaf 15033171987))))) (.fork (.fork (.fork (leaf 15033589856) (.fork (leaf 876563) (leaf 1925139))) (.fork (leaf 1204331) (.fork (leaf 1925267) (leaf 16107044883)))) (.fork (.fork (leaf 16107331696) (.fork (leaf 942099) (leaf 1990675))) (.fork (leaf 1204339) (.fork (leaf 1990803) (leaf 10200834072)))))) (.fork (.fork (.fork (.fork (leaf 10939990040) (leaf 92369177608216)) (.fork (leaf 94568200896536) (.fork (leaf 95667712540696) (leaf 98966247473176)))) (.fork (.fork (leaf 100065759117336) (.fork (leaf 10201030680) (leaf 12550602776))) (.fork (leaf 10201096216) (.fork (leaf 13087473688) (leaf 109961363914776))))) (.fork (.fork (.fork (leaf 113259898847256) (.fork (leaf 116558433779736) (leaf 10201292824))) (.fork (leaf 14698086424) (.fork (leaf 123155503644696) (leaf 10201423896)))) (.fork (.fork (leaf 15771828248) (.fork (leaf 131951596797976) (leaf 10201489432))) (.fork (leaf 16308699160) (.fork (leaf 11274616867) (leaf 11275624488)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 11544059948) (leaf 11678277678)) (.fork (leaf 12080930868) (.fork (leaf 12215148598) (leaf 483363)))) (.fork (.fork (leaf 1531939) (.fork (leaf 1335355) (leaf 1532067))) (.fork (leaf 1597475) (.fork (leaf 1335363) (leaf 13422362659))))) (.fork (.fork (.fork (leaf 13423108168) (leaf 13825064995)) (.fork (leaf 13825761358) (.fork (leaf 14227767331) (leaf 14228414548)))) (.fork (.fork (leaf 745507) (.fork (leaf 1794083) (leaf 1335387))) (.fork (leaf 1794211) (.fork (leaf 15033172003) (leaf 15033720928)))))) (.fork (.fork (.fork (.fork (leaf 1925155) (leaf 1335403)) (.fork (leaf 1925283) (.fork (leaf 16107044899) (leaf 16107462768)))) (.fork (.fork (leaf 1990691) (.fork (leaf 1335411) (leaf 1990819))) (.fork (leaf 94569274638376) (.fork (leaf 95668786282536) (leaf 98967321215016))))) (.fork (.fork (.fork (leaf 100066832859176) (.fork (leaf 11274772520) (leaf 12550733864))) (.fork (leaf 11274838056) (.fork (leaf 13087604776) (leaf 109962437656616)))) (.fork (.fork (leaf 113260972589096) (.fork (leaf 116559507521576) (leaf 11275034664))) (.fork (leaf 14698217512) (.fork (leaf 123156577386536) (leaf 11275165736))))))) (.fork (.fork (.fork (.fork (.fork (leaf 15771959336) (leaf 131952670539816)) (.fork (leaf 11275231272) (.fork (leaf 16308830248) (leaf 11543207980)))) (.fork (.fork (leaf 13087637548) (.fork (leaf 109962706092076) (leaf 113261241024556))) (.fork (leaf 11543470124) (.fork (leaf 14698250284) (leaf 123156845821996))))) (.fork (.fork (.fork (leaf 11543601196) (.fork (leaf 131952938975276) (leaf 16308863020))) (.fork (leaf 11677425710) (.fork (leaf 12550783022) (leaf 13087653934)))) (.fork (.fork (leaf 109962840309806) (.fork (leaf 113261375242286) (leaf 11677687854))) (.fork (leaf 14698266670) (.fork (leaf 123156980039726) (leaf 11677818926)))))) (.fork (.fork (.fork (.fork (leaf 131953073193006) (leaf 11677884462)) (.fork (leaf 16308879406) (.fork (leaf 100067638165556) (leaf 12080078900)))) (.fork (.fork (leaf 12080144436) (.fork (leaf 13087703092) (leaf 109963242962996))) (.fork (leaf 113261777895476) (.fork (leaf 12080341044) (leaf 123157382692916))))) (.fork (.fork (.fork (leaf 12080472116) (.fork (leaf 15772057652) (leaf 131953475846196))) (.fork (leaf 12080537652) (.fork (leaf 12214296630) (leaf 12550848566)))) (.fork (.fork (leaf 13087719478) (.fork (leaf 109963377180726) (leaf 113261912113206))) (.fork (leaf 12214558774) (.fork (leaf 123157516910646) (leaf 12214689846))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 15772074038) (leaf 131953610063926)) (.fork (leaf 12214755382) (.fork (leaf 16308944950) (leaf 548923)))) (.fork (.fork (leaf 1597499) (.fork (leaf 1531971) (leaf 1597627))) (.fork (leaf 13422362683) (.fork (leaf 13423304776) (leaf 13825065019))))) (.fork (.fork (.fork (leaf 13825957966) (leaf 14227767355)) (.fork (leaf 1794107) (.fork (leaf 1531995) (leaf 15033172027)))) (.fork (.fork (leaf 15033917536) (.fork (leaf 876603) (leaf 1925179))) (.fork (leaf 1532011) (.fork (leaf 1925307) (leaf 16107044923)))))) (.fork (.fork (.fork (.fork (leaf 16107659376) (leaf 942139)) (.fork (leaf 1990715) (.fork (leaf 1532019) (leaf 1990843)))) (.fork (.fork (leaf 13422362691) (.fork (leaf 13423370312) (leaf 13825065027))) (.fork (leaf 13826023502) (.fork (leaf 14227767363) (leaf 14228676692))))) (.fork (.fork (.fork (leaf 745539) (.fork (leaf 1794115) (leaf 1597531))) (.fork (leaf 1794243) (.fork (leaf 15033172035) (leaf 15033983072)))) (.fork (.fork (leaf 876611) (.fork (leaf 1925187) (leaf 1597547))) (.fork (leaf 1925315) (.fork (leaf 16107044931) (leaf 16107724912))))))) (.fork (.fork (.fork (.fork (.fork (leaf 942147) (leaf 1990723)) (.fork (leaf 1597555) (.fork (leaf 1990851) (leaf 113263120072776)))) (.fork (.fork (leaf 116561655005256) (.fork (leaf 13422518344) (leaf 14698479688))) (.fork (leaf 123158724870216) (.fork (leaf 13422649416) (leaf 15772221512))))) (.fork (.fork (.fork (leaf 131954818023496) (.fork (leaf 13422714952) (leaf 16309092424))) (.fork (leaf 116562057658446) (.fork (leaf 13825171534) (leaf 14698528846)))) (.fork (.fork (leaf 123159127523406) (.fork (leaf 13825302606) (leaf 15772270670))) (.fork (leaf 131955220676686) (.fork (leaf 13825368142) (leaf 16309141582)))))) (.fork (.fork (.fork (.fork (leaf 14227824724) (leaf 14698578004)) (.fork (leaf 123159530176596) (.fork (leaf 14227955796) (leaf 131955623329876)))) (.fork (.fork (leaf 14228021332) (.fork (leaf 16309190740) (leaf 15033172059))) (.fork (leaf 15034179680) (.fork (leaf 876635) (leaf 1925211))))) (.fork (.fork (.fork (leaf 1794155) (.fork (leaf 1925339) (leaf 16107044955))) (.fork (leaf 16107921520) (.fork (leaf 942171) (leaf 1990747)))) (.fork (.fork (leaf 1794163) (.fork (leaf 1990875) (leaf 15033262176))) (.fork (leaf 15772418144) (.fork (leaf 131956428636256) (leaf 15033327712)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16309289056) (leaf 16107044971)) (.fork (leaf 16108052592) (.fork (leaf 1990763) (leaf 1925235)))) (.fork (.fork (leaf 16107069552) (.fork (leaf 16309420144) (leaf 113))) (.fork (leaf 97) (.fork (leaf 17) (leaf 2348867587))))) (.fork (.fork (.fork (leaf 9866092675) (leaf 9866109059)) (.fork (leaf 10939949187) (.fork (leaf 120295719893927177397289094) (leaf 114909770817673)))) (.fork (.fork (leaf 98416693764227) (.fork (leaf 116008879808643) (leaf 122109329903209914249134212))) (.fork (leaf 100615582834823) (.fork (leaf 122713866717090412655427718) (leaf 48930482233365)))))) (.fork (.fork (.fork (.fork (leaf 2080612379) (leaf 1015176725534081272640691126410)) (.fork (leaf 29140078338053) (.fork (leaf 126945623585576176900653188) (leaf 88859811120682653817520134)))) (.fork (.fork (leaf 92919941079177) (.fork (leaf 91277957880799342247591950) (leaf 105015105872015))) (.fork (leaf 131404458745999) (.fork (leaf 29140480991253) (leaf 131779851142528144019587220))))) (.fork (.fork (.fork (leaf 131781917195880447467733140) (.fork (leaf 105015642841239) (leaf 135802505322675))) (.fork (leaf 135802505322663) (.fork (leaf 132386453874649108426571926) (leaf 68723839311925)))) (.fork (.fork (leaf 69823350956087) (.fork (leaf 134804600693310393056346270) (leaf 136616439954784637960077444))) (.fork (leaf 1630279) (.fork (leaf 59928551710789) (leaf 42336231399437))))))) (.fork (.fork (.fork (.fork (.fork (leaf 44535523139599) (leaf 122609439662223)) (.fork (leaf 131406606491791) (.fork (leaf 121510330671253) (leaf 140202833862863)))) (.fork (.fork (leaf 144476007394360208863641758) (.fork (leaf 123710025212113) (leaf 123709622460577))) (.fork (leaf 65428391780451) (.fork (leaf 136905775554777) (leaf 16980598971))))) (.fork (.fork (.fork (leaf 16846315739) (.fork (leaf 140204578889919) (leaf 140204578693311))) (.fork (leaf 4227429) (.fork (leaf 4243835) (leaf 4407695)))) (.fork (.fork (leaf 4456847) (.fork (leaf 4456855) (leaf 4407707))) (.fork (leaf 4440475) (.fork (leaf 4489627) (leaf 4522395)))))) (.fork (.fork (.fork (.fork (leaf 4538779) (leaf 4506027)) (.fork (leaf 4473267) (.fork (leaf 4407743) (leaf 4456895)))) (.fork (.fork (leaf 4473299) (.fork (leaf 4407775) (leaf 4456927))) (.fork (leaf 4489695) (.fork (leaf 4555259) (leaf 11543928876))))) (.fork (.fork (.fork (leaf 11678146606) (.fork (leaf 12080799796) (leaf 12215017526))) (.fork (leaf 14228283476) (.fork (leaf 11543085091) (leaf 95669054717996)))) (.fork (.fork (leaf 100067101294636) (.fork (leaf 12550766636) (leaf 12550832180))) (.fork (leaf 16308928564) (.fork (leaf 14698332214) (leaf 14228611156))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem bankLink {f : Nat → Bool} (m : CertH5.Model f) (extraU0 : Valid f (neg 56)) (extraU1 : Valid f (neg 48)) (extraU2 : Valid f (pos 38)) (extraU3 : Valid f (neg 8)) :
    Replay.Claims f bank :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)), (m.pinC 0 1 (by decide))⟩, ⟨(m.upC 0 0 [1, 2] (by decide)), ⟨(m.upC 0 0 [1, 4] (by decide)), (m.upC 0 0 [2, 32] (by decide))⟩⟩⟩, ⟨⟨(m.upC 0 0 [4, 8] (by decide)), ⟨(m.upC 0 0 [4, 16] (by decide)), (m.upC 0 0 [4, 32] (by decide))⟩⟩, ⟨(m.upC 0 0 [8, 16] (by decide)), ⟨(m.upC 0 0 [8, 32] (by decide)), (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 0 1 [1, 2] (by decide)), (m.upC 0 1 [1, 16] (by decide))⟩, ⟨(m.upC 0 1 [1, 32] (by decide)), ⟨(m.upC 0 1 [2, 16] (by decide)), (m.upC 0 1 [2, 32] (by decide))⟩⟩⟩, ⟨⟨(m.upC 0 1 [4, 16] (by decide)), ⟨(m.upC 0 1 [4, 32] (by decide)), (m.upC 0 1 [8, 32] (by decide))⟩⟩, ⟨(m.upC 0 1 [16, 32] (by decide)), ⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)), (m.sepC 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 1 0 [0, 5, 17] (by decide)), (m.upC 1 0 [0, 9, 17] (by decide))⟩, ⟨(m.upC 1 0 [0, 9, 33] (by decide)), ⟨(m.lowC 1 0 [3, 5, 9, 17, 33] (by decide)), (m.upC 1 1 [0, 3, 5] (by decide))⟩⟩⟩, ⟨⟨(m.upC 1 1 [0, 3, 9] (by decide)), ⟨(m.upC 1 1 [0, 3, 17] (by decide)), (m.upC 1 1 [0, 3, 33] (by decide))⟩⟩, ⟨(m.upC 1 1 [0, 5, 9] (by decide)), ⟨(m.upC 1 1 [0, 5, 17] (by decide)), (m.upC 1 1 [0, 5, 33] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 1 1 [0, 9, 17] (by decide)), ⟨(m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)), (m.sepC 2 (by decide))⟩⟩, ⟨(m.upC 2 0 [0, 6, 10] (by decide)), ⟨(m.upC 2 0 [0, 6, 18] (by decide)), (m.upC 2 0 [0, 6, 34] (by decide))⟩⟩⟩, ⟨⟨(m.upC 2 0 [0, 10, 18] (by decide)), ⟨(m.upC 2 0 [0, 10, 34] (by decide)), (m.upC 2 0 [0, 18, 34] (by decide))⟩⟩, ⟨(m.lowC 2 0 [3, 6, 10, 18, 34] (by decide)), ⟨(m.upC 2 1 [3, 0, 6] (by decide)), (m.upC 2 1 [3, 0, 10] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 2 1 [3, 0, 18] (by decide)), (m.upC 2 1 [0, 6, 10] (by decide))⟩, ⟨(m.upC 2 1 [0, 6, 18] (by decide)), ⟨(m.upC 2 1 [0, 6, 34] (by decide)), (m.upC 2 1 [0, 10, 18] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 3 (by decide)), ⟨(m.upC 3 0 [2, 11, 19] (by decide)), (m.upC 3 0 [2, 11, 35] (by decide))⟩⟩, ⟨(m.upC 3 0 [2, 19, 35] (by decide)), ⟨(m.upC 3 0 [1, 11, 19] (by decide)), (m.upC 3 0 [1, 11, 35] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 3 0 [1, 19, 35] (by decide)), (m.upC 3 0 [11, 19, 35] (by decide))⟩, ⟨(m.upC 3 1 [2, 7, 11] (by decide)), ⟨(m.upC 3 1 [2, 7, 19] (by decide)), (m.upC 3 1 [2, 7, 35] (by decide))⟩⟩⟩, ⟨⟨(m.upC 3 1 [2, 11, 19] (by decide)), ⟨(m.upC 3 1 [2, 11, 35] (by decide)), (m.upC 3 1 [2, 19, 35] (by decide))⟩⟩, ⟨(m.upC 3 1 [1, 7, 11] (by decide)), ⟨(m.upC 3 1 [1, 7, 19] (by decide)), (m.upC 3 1 [1, 7, 35] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 3 1 [1, 11, 19] (by decide)), (m.upC 3 1 [1, 11, 35] (by decide))⟩, ⟨(m.upC 3 1 [1, 19, 35] (by decide)), ⟨(m.upC 3 1 [7, 11, 19] (by decide)), (m.upC 3 1 [7, 11, 35] (by decide))⟩⟩⟩, ⟨⟨(m.upC 3 1 [7, 19, 35] (by decide)), ⟨(m.lowC 3 1 [2, 1, 7, 11, 35] (by decide)), (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))⟩⟩, ⟨(m.lowC 3 1 [2, 1, 11, 19, 35] (by decide)), ⟨(m.lowC 3 1 [2, 7, 11, 19, 35] (by decide)), (m.sepC 4 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 4 0 [5, 0, 12] (by decide)), ⟨(m.upC 4 0 [6, 0, 12] (by decide)), (m.upC 4 0 [0, 12, 20] (by decide))⟩⟩, ⟨(m.upC 4 0 [0, 12, 36] (by decide)), ⟨(m.upC 4 1 [6, 0, 12] (by decide)), (m.sepC 5 (by decide))⟩⟩⟩, ⟨⟨(m.upC 5 0 [1, 13, 37] (by decide)), ⟨(m.upC 5 0 [1, 21, 37] (by decide)), (m.upC 5 0 [13, 21, 37] (by decide))⟩⟩, ⟨(m.lowC 5 0 [4, 7, 1, 13, 21] (by decide)), ⟨(m.upC 5 1 [7, 1, 21] (by decide)), (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.lowC 5 1 [4, 7, 13, 21, 37] (by decide)), (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))⟩, ⟨(m.sepC 6 (by decide)), ⟨(m.upC 6 0 [2, 14, 38] (by decide)), (m.upC 6 0 [2, 22, 38] (by decide))⟩⟩⟩, ⟨⟨(m.upC 6 0 [14, 22, 38] (by decide)), ⟨(m.lowC 6 0 [7, 4, 2, 14, 22] (by decide)), (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))⟩⟩, ⟨(m.lowC 6 0 [7, 4, 14, 22, 38] (by decide)), ⟨(m.upC 6 1 [7, 2, 14] (by decide)), (m.upC 6 1 [7, 2, 22] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 6 1 [7, 2, 38] (by decide)), (m.upC 6 1 [7, 14, 22] (by decide))⟩, ⟨(m.upC 6 1 [7, 14, 38] (by decide)), ⟨(m.upC 6 1 [7, 22, 38] (by decide)), (m.upC 6 1 [2, 14, 22] (by decide))⟩⟩⟩, ⟨⟨(m.upC 6 1 [2, 14, 38] (by decide)), ⟨(m.upC 6 1 [14, 22, 38] (by decide)), (m.upC 7 1 [6, 5, 3] (by decide))⟩⟩, ⟨(m.upC 7 1 [6, 5, 39] (by decide)), ⟨(m.upC 7 1 [6, 3, 23] (by decide)), (m.upC 7 1 [6, 3, 39] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 7 1 [6, 23, 39] (by decide)), (m.upC 7 1 [5, 3, 39] (by decide))⟩, ⟨(m.upC 7 1 [3, 23, 39] (by decide)), ⟨(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)), (m.sepC 8 (by decide))⟩⟩⟩, ⟨⟨(m.upC 8 0 [9, 12, 0] (by decide)), ⟨(m.upC 8 0 [10, 12, 0] (by decide)), (m.upC 8 1 [9, 12, 0] (by decide))⟩⟩, ⟨(m.upC 8 1 [10, 12, 0] (by decide)), ⟨(m.sepC 9 (by decide)), (m.upC 9 0 [11, 13, 1] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 9 0 [11, 13, 25] (by decide)), ⟨(m.upC 9 0 [11, 13, 41] (by decide)), (m.upC 9 0 [11, 1, 25] (by decide))⟩⟩, ⟨(m.upC 9 0 [11, 1, 41] (by decide)), ⟨(m.upC 9 0 [11, 25, 41] (by decide)), (m.upC 9 0 [13, 25, 41] (by decide))⟩⟩⟩, ⟨⟨(m.upC 9 0 [1, 25, 41] (by decide)), ⟨(m.lowC 9 0 [8, 11, 13, 1, 25] (by decide)), (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))⟩⟩, ⟨(m.lowC 9 0 [8, 13, 1, 25, 41] (by decide)), ⟨(m.upC 9 1 [11, 1, 25] (by decide)), (m.upC 9 1 [11, 1, 41] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 9 1 [11, 25, 41] (by decide)), (m.upC 9 1 [1, 25, 41] (by decide))⟩, ⟨(m.lowC 9 1 [8, 11, 13, 1, 25] (by decide)), ⟨(m.lowC 9 1 [8, 13, 1, 25, 41] (by decide)), (m.sepC 10 (by decide))⟩⟩⟩, ⟨⟨(m.upC 10 0 [11, 14, 2] (by decide)), ⟨(m.upC 10 0 [11, 14, 26] (by decide)), (m.upC 10 0 [11, 14, 42] (by decide))⟩⟩, ⟨(m.upC 10 0 [11, 2, 26] (by decide)), ⟨(m.upC 10 0 [11, 2, 42] (by decide)), (m.upC 10 0 [11, 26, 42] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 10 0 [14, 2, 42] (by decide)), ⟨(m.upC 10 0 [2, 26, 42] (by decide)), (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))⟩⟩, ⟨(m.upC 10 1 [11, 14, 2] (by decide)), ⟨(m.upC 10 1 [11, 14, 26] (by decide)), (m.sepC 11 (by decide))⟩⟩⟩, ⟨⟨(m.upC 11 0 [10, 9, 15] (by decide)), ⟨(m.upC 11 0 [10, 9, 3] (by decide)), (m.upC 11 0 [10, 9, 27] (by decide))⟩⟩, ⟨(m.upC 11 0 [9, 3, 27] (by decide)), ⟨(m.upC 11 0 [9, 3, 43] (by decide)), (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)), (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))⟩, ⟨(m.lowC 11 0 [10, 9, 3, 27, 43] (by decide)), ⟨(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)), (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)), ⟨(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)), (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))⟩⟩, ⟨(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)), ⟨(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)), (m.pinC 12 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 12 0 [13, 4] (by decide)), ⟨(m.upC 12 0 [13, 28] (by decide)), (m.upC 12 0 [13, 44] (by decide))⟩⟩, ⟨(m.upC 12 0 [14, 28] (by decide)), ⟨(m.upC 12 0 [14, 44] (by decide)), (m.upC 12 0 [4, 28] (by decide))⟩⟩⟩, ⟨⟨(m.upC 12 0 [4, 44] (by decide)), ⟨(m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)), (m.upC 12 1 [14, 8] (by decide))⟩⟩, ⟨(m.upC 12 1 [14, 28] (by decide)), ⟨(m.upC 12 1 [14, 44] (by decide)), (m.upC 12 1 [8, 28] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.upC 12 1 [8, 44] (by decide)), (m.upC 13 0 [12, 9, 5] (by decide))⟩, ⟨(m.upC 13 0 [12, 9, 45] (by decide)), ⟨(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)), (m.sepC 14 (by decide))⟩⟩⟩, ⟨⟨(m.upC 14 0 [12, 10, 6] (by decide)), ⟨(m.upC 14 0 [12, 10, 30] (by decide)), (m.upC 14 0 [12, 10, 46] (by decide))⟩⟩, ⟨(m.upC 14 0 [12, 6, 46] (by decide)), ⟨(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)), (m.upC 14 1 [12, 10, 6] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 14 1 [12, 10, 30] (by decide)), (m.upC 14 1 [12, 10, 46] (by decide))⟩, ⟨(m.upC 14 1 [12, 6, 30] (by decide)), ⟨(m.upC 14 1 [12, 6, 46] (by decide)), (m.upC 14 1 [12, 30, 46] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 15 (by decide)), ⟨(m.upC 15 0 [14, 11, 31] (by decide)), (m.upC 15 0 [13, 11, 31] (by decide))⟩⟩, ⟨(m.upC 15 1 [14, 7, 31] (by decide)), ⟨(m.upC 15 1 [14, 31, 47] (by decide)), (m.upC 15 1 [11, 7, 31] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 15 1 [11, 31, 47] (by decide)), (m.upC 15 1 [7, 31, 47] (by decide))⟩, ⟨(m.sepC 16 (by decide)), ⟨(m.upC 16 0 [17, 0, 48] (by decide)), (m.upC 16 0 [18, 0, 48] (by decide))⟩⟩⟩, ⟨⟨(m.upC 16 0 [20, 0, 48] (by decide)), ⟨(m.upC 16 1 [17, 0, 48] (by decide)), (m.upC 16 1 [18, 0, 48] (by decide))⟩⟩, ⟨(m.upC 16 1 [20, 0, 48] (by decide)), ⟨(m.upC 16 1 [24, 0, 48] (by decide)), (m.sepC 17 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 17 0 [19, 21, 25] (by decide)), ⟨(m.upC 17 0 [19, 21, 1] (by decide)), (m.upC 17 0 [19, 21, 49] (by decide))⟩⟩, ⟨(m.upC 17 0 [19, 25, 1] (by decide)), ⟨(m.upC 17 0 [19, 25, 49] (by decide)), (m.upC 17 0 [19, 1, 49] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 17 0 [16, 19, 21, 1, 49] (by decide)), ⟨(m.lowC 17 0 [16, 19, 25, 1, 49] (by decide)), (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))⟩⟩, ⟨(m.upC 17 1 [19, 21, 25] (by decide)), ⟨(m.upC 17 1 [19, 21, 1] (by decide)), (m.upC 17 1 [19, 21, 49] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 17 1 [19, 25, 1] (by decide)), (m.upC 17 1 [19, 25, 49] (by decide))⟩, ⟨(m.upC 17 1 [19, 1, 49] (by decide)), ⟨(m.upC 17 1 [21, 25, 1] (by decide)), (m.upC 17 1 [25, 1, 49] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)), ⟨(m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)), (m.sepC 18 (by decide))⟩⟩, ⟨(m.upC 18 0 [19, 22, 26] (by decide)), ⟨(m.upC 18 0 [19, 22, 2] (by decide)), (m.upC 18 0 [19, 22, 50] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 18 0 [19, 26, 2] (by decide)), ⟨(m.upC 18 0 [19, 26, 50] (by decide)), (m.upC 18 0 [19, 2, 50] (by decide))⟩⟩, ⟨(m.upC 18 0 [22, 26, 2] (by decide)), ⟨(m.upC 18 0 [22, 26, 50] (by decide)), (m.upC 18 0 [22, 2, 50] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 18 0 [19, 16, 22, 2, 50] (by decide)), ⟨(m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)), (m.upC 18 1 [19, 22, 26] (by decide))⟩⟩, ⟨(m.upC 18 1 [19, 22, 2] (by decide)), ⟨(m.upC 18 1 [19, 22, 50] (by decide)), (m.upC 18 1 [19, 26, 2] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 18 1 [19, 26, 50] (by decide)), (m.upC 18 1 [19, 2, 50] (by decide))⟩, ⟨(m.upC 18 1 [22, 26, 50] (by decide)), ⟨(m.lowC 18 1 [19, 16, 22, 26, 2] (by decide)), (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 18 1 [19, 16, 26, 2, 50] (by decide)), ⟨(m.lowC 18 1 [16, 22, 26, 2, 50] (by decide)), (m.sepC 19 (by decide))⟩⟩, ⟨(m.upC 19 0 [18, 17, 23] (by decide)), ⟨(m.upC 19 0 [18, 17, 51] (by decide)), (m.upC 19 0 [17, 27, 51] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)), ⟨(m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)), (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))⟩⟩, ⟨(m.lowC 19 0 [18, 17, 27, 3, 51] (by decide)), ⟨(m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)), (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))⟩⟩⟩, ⟨⟨(m.upC 19 1 [18, 17, 51] (by decide)), ⟨(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)), (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))⟩⟩, ⟨(m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)), ⟨(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)), (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)), (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))⟩, ⟨(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)), ⟨(m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)), (m.sepC 21 (by decide))⟩⟩⟩, ⟨⟨(m.upC 21 0 [20, 17, 5] (by decide)), ⟨(m.upC 21 0 [20, 17, 53] (by decide)), (m.upC 21 0 [17, 29, 5] (by decide))⟩⟩, ⟨(m.upC 21 0 [17, 29, 53] (by decide)), ⟨(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)), (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)), (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))⟩, ⟨(m.lowC 21 0 [20, 17, 29, 5, 53] (by decide)), ⟨(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)), (m.upC 21 1 [20, 29, 53] (by decide))⟩⟩⟩, ⟨⟨(m.upC 21 1 [17, 29, 5] (by decide)), ⟨(m.upC 21 1 [17, 29, 53] (by decide)), (m.upC 21 1 [17, 5, 53] (by decide))⟩⟩, ⟨(m.upC 21 1 [29, 5, 53] (by decide)), ⟨(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)), (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)), (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))⟩, ⟨(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)), ⟨(m.sepC 22 (by decide)), (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)), ⟨(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)), (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))⟩⟩, ⟨(m.upC 22 1 [20, 6, 54] (by decide)), ⟨(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)), (m.sepC 23 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 23 0 [22, 21, 31] (by decide)), ⟨(m.upC 23 0 [22, 19, 31] (by decide)), (m.upC 23 0 [21, 19, 31] (by decide))⟩⟩, ⟨(m.upC 23 1 [22, 31, 7] (by decide)), ⟨(m.upC 23 1 [22, 31, 55] (by decide)), (m.upC 23 1 [21, 31, 7] (by decide))⟩⟩⟩, ⟨⟨(m.upC 23 1 [21, 31, 55] (by decide)), ⟨(m.upC 23 1 [19, 31, 7] (by decide)), (m.upC 23 1 [19, 31, 55] (by decide))⟩⟩, ⟨(m.upC 23 1 [31, 7, 55] (by decide)), ⟨(m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)), (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)), (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))⟩, ⟨(m.sepC 25 (by decide)), ⟨(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)), (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)), ⟨(m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)), (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))⟩⟩, ⟨(m.upC 25 1 [24, 29, 9] (by decide)), ⟨(m.upC 25 1 [29, 17, 9] (by decide)), (m.upC 25 1 [29, 17, 57] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 25 1 [29, 9, 57] (by decide)), ⟨(m.upC 25 1 [17, 9, 57] (by decide)), (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))⟩⟩, ⟨(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)), ⟨(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)), (m.sepC 26 (by decide))⟩⟩⟩, ⟨⟨(m.upC 26 0 [24, 18, 10] (by decide)), ⟨(m.upC 26 0 [24, 18, 58] (by decide)), (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))⟩⟩, ⟨(m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)), ⟨(m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)), (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)), (m.upC 26 1 [24, 18, 58] (by decide))⟩, ⟨(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)), ⟨(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)), (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)), ⟨(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide)), (m.sepC 27 (by decide))⟩⟩, ⟨(m.upC 27 0 [26, 25, 31] (by decide)), ⟨(m.upC 27 0 [26, 31, 19] (by decide)), (m.upC 27 0 [26, 31, 11] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 27 0 [25, 31, 19] (by decide)), ⟨(m.upC 27 0 [25, 31, 11] (by decide)), (m.upC 27 0 [31, 19, 11] (by decide))⟩⟩, ⟨(m.upC 27 1 [26, 25, 31] (by decide)), ⟨(m.upC 27 1 [26, 31, 19] (by decide)), (m.upC 27 1 [26, 31, 11] (by decide))⟩⟩⟩, ⟨⟨(m.upC 27 1 [26, 31, 59] (by decide)), ⟨(m.upC 27 1 [25, 31, 19] (by decide)), (m.upC 27 1 [25, 31, 11] (by decide))⟩⟩, ⟨(m.upC 27 1 [25, 31, 59] (by decide)), ⟨(m.upC 27 1 [31, 19, 11] (by decide)), (m.upC 27 1 [31, 19, 59] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(m.upC 27 1 [31, 11, 59] (by decide)), (m.sepC 28 (by decide))⟩, ⟨(m.upC 28 0 [29, 12, 60] (by decide)), ⟨(m.upC 28 0 [24, 12, 60] (by decide)), (m.upC 28 0 [20, 12, 60] (by decide))⟩⟩⟩, ⟨⟨(m.upC 28 1 [29, 12, 60] (by decide)), ⟨(m.upC 28 1 [30, 12, 60] (by decide)), (m.upC 28 1 [24, 12, 60] (by decide))⟩⟩, ⟨(m.upC 28 1 [20, 12, 60] (by decide)), ⟨(m.sepC 29 (by decide)), (m.upC 29 0 [31, 25, 21] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 29 0 [31, 25, 13] (by decide)), (m.upC 29 0 [31, 21, 13] (by decide))⟩, ⟨(m.upC 29 0 [31, 21, 61] (by decide)), ⟨(m.upC 29 0 [31, 13, 61] (by decide)), (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))⟩⟩⟩, ⟨⟨(m.upC 29 1 [31, 25, 21] (by decide)), ⟨(m.upC 29 1 [31, 25, 61] (by decide)), (m.upC 29 1 [31, 21, 61] (by decide))⟩⟩, ⟨(m.lowC 29 1 [28, 25, 21, 13, 61] (by decide)), ⟨(m.sepC 30 (by decide)), (m.upC 30 0 [31, 26, 22] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 30 0 [31, 26, 14] (by decide)), (m.upC 30 0 [31, 22, 14] (by decide))⟩, ⟨(m.upC 30 0 [31, 22, 62] (by decide)), ⟨(m.upC 30 0 [31, 14, 62] (by decide)), (m.upC 30 1 [31, 26, 22] (by decide))⟩⟩⟩, ⟨⟨(m.upC 30 1 [31, 26, 14] (by decide)), ⟨(m.upC 30 1 [31, 26, 62] (by decide)), (m.upC 30 1 [31, 22, 14] (by decide))⟩⟩, ⟨(m.upC 30 1 [31, 22, 62] (by decide)), ⟨(m.upC 30 1 [31, 14, 62] (by decide)), (m.pinC 31 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 31 0 [30, 29] (by decide)), ⟨(m.upC 31 0 [30, 27] (by decide)), (m.upC 31 0 [30, 23] (by decide))⟩⟩, ⟨(m.upC 31 0 [30, 15] (by decide)), ⟨(m.upC 31 0 [30, 63] (by decide)), (m.upC 31 0 [29, 27] (by decide))⟩⟩⟩, ⟨⟨(m.upC 31 0 [29, 23] (by decide)), ⟨(m.upC 31 0 [29, 15] (by decide)), (m.upC 31 0 [29, 63] (by decide))⟩⟩, ⟨(m.upC 31 0 [27, 23] (by decide)), ⟨(m.upC 31 0 [27, 15] (by decide)), (m.upC 31 0 [23, 15] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 31 0 [23, 63] (by decide)), (m.upC 31 0 [15, 63] (by decide))⟩, ⟨(m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)), ⟨(m.upC 31 1 [30, 29] (by decide)), (m.upC 31 1 [30, 23] (by decide))⟩⟩⟩, ⟨⟨(m.upC 31 1 [29, 27] (by decide)), ⟨(m.upC 31 1 [29, 23] (by decide)), (m.upC 31 1 [29, 63] (by decide))⟩⟩, ⟨(m.upC 31 1 [27, 23] (by decide)), ⟨(m.upC 31 1 [27, 15] (by decide)), (m.upC 31 1 [27, 63] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 31 1 [23, 15] (by decide)), ⟨(m.upC 31 1 [23, 63] (by decide)), (m.upC 31 1 [15, 63] (by decide))⟩⟩, ⟨(m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)), ⟨(m.sepC 32 (by decide)), (m.upC 32 0 [33, 48, 0] (by decide))⟩⟩⟩, ⟨⟨(m.upC 32 0 [34, 48, 0] (by decide)), ⟨(m.upC 32 0 [36, 48, 0] (by decide)), (m.upC 32 1 [33, 48, 0] (by decide))⟩⟩, ⟨(m.upC 32 1 [34, 48, 0] (by decide)), ⟨(m.upC 32 1 [40, 48, 0] (by decide)), (m.sepC 33 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 33 0 [35, 37, 41] (by decide)), (m.upC 33 0 [35, 37, 49] (by decide))⟩, ⟨(m.upC 33 0 [35, 37, 1] (by decide)), ⟨(m.upC 33 0 [37, 41, 49] (by decide)), (m.upC 33 0 [37, 41, 1] (by decide))⟩⟩⟩, ⟨⟨(m.upC 33 0 [37, 49, 1] (by decide)), ⟨(m.lowC 33 0 [32, 35, 41, 49, 1] (by decide)), (m.upC 33 1 [35, 41, 49] (by decide))⟩⟩, ⟨(m.upC 33 1 [35, 41, 1] (by decide)), ⟨(m.upC 33 1 [41, 49, 1] (by decide)), (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)), ⟨(m.lowC 33 1 [32, 37, 41, 49, 1] (by decide)), (m.upC 34 0 [35, 38, 42] (by decide))⟩⟩, ⟨(m.upC 34 0 [35, 38, 50] (by decide)), ⟨(m.upC 34 0 [35, 38, 2] (by decide)), (m.upC 34 0 [35, 42, 50] (by decide))⟩⟩⟩, ⟨⟨(m.upC 34 0 [35, 42, 2] (by decide)), ⟨(m.upC 34 0 [35, 50, 2] (by decide)), (m.upC 34 0 [38, 42, 50] (by decide))⟩⟩, ⟨(m.upC 34 0 [38, 42, 2] (by decide)), ⟨(m.upC 34 0 [42, 50, 2] (by decide)), (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 34 1 [38, 50, 2] (by decide)), (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))⟩, ⟨(m.lowC 34 1 [35, 32, 42, 50, 2] (by decide)), ⟨(m.lowC 34 1 [32, 38, 42, 50, 2] (by decide)), (m.sepC 35 (by decide))⟩⟩⟩, ⟨⟨(m.upC 35 0 [34, 33, 39] (by decide)), ⟨(m.upC 35 0 [34, 33, 3] (by decide)), (m.upC 35 0 [34, 39, 51] (by decide))⟩⟩, ⟨(m.upC 35 0 [34, 51, 3] (by decide)), ⟨(m.upC 35 0 [33, 39, 51] (by decide)), (m.upC 35 0 [33, 51, 3] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 35 0 [39, 51, 3] (by decide)), (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))⟩, ⟨(m.lowC 35 0 [34, 33, 39, 43, 3] (by decide)), ⟨(m.lowC 35 0 [34, 33, 39, 51, 3] (by decide)), (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)), ⟨(m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)), (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))⟩⟩, ⟨(m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)), ⟨(m.lowC 35 1 [34, 33, 39, 51, 3] (by decide)), (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)), (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))⟩, ⟨(m.lowC 36 1 [37, 32, 44, 52, 4] (by decide)), ⟨(m.sepC 37 (by decide)), (m.upC 37 0 [36, 45, 5] (by decide))⟩⟩⟩, ⟨⟨(m.upC 37 0 [39, 33, 45] (by decide)), ⟨(m.upC 37 0 [39, 33, 53] (by decide)), (m.upC 37 0 [39, 33, 5] (by decide))⟩⟩, ⟨(m.upC 37 0 [39, 45, 5] (by decide)), ⟨(m.upC 37 0 [33, 53, 5] (by decide)), (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 37 0 [36, 39, 33, 45, 5] (by decide)), ⟨(m.lowC 37 0 [36, 39, 33, 53, 5] (by decide)), (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))⟩⟩, ⟨(m.lowC 37 0 [36, 33, 45, 53, 5] (by decide)), ⟨(m.lowC 37 0 [39, 33, 45, 53, 5] (by decide)), (m.sepC 38 (by decide))⟩⟩⟩, ⟨⟨(m.upC 38 0 [39, 36, 34] (by decide)), ⟨(m.upC 38 0 [39, 36, 46] (by decide)), (m.upC 38 0 [34, 54, 6] (by decide))⟩⟩, ⟨(m.upC 38 0 [46, 54, 6] (by decide)), ⟨(m.lowC 38 0 [39, 36, 34, 46, 54] (by decide)), (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.lowC 38 0 [39, 36, 34, 54, 6] (by decide)), (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))⟩, ⟨(m.lowC 38 0 [39, 34, 46, 54, 6] (by decide)), ⟨(m.upC 38 1 [34, 54, 6] (by decide)), (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 39 (by decide)), ⟨(m.upC 39 0 [38, 37, 35] (by decide)), (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))⟩⟩, ⟨(m.upC 39 1 [38, 47, 55] (by decide)), ⟨(m.upC 39 1 [38, 47, 7] (by decide)), (m.upC 39 1 [38, 55, 7] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 39 1 [35, 47, 55] (by decide)), ⟨(m.upC 39 1 [35, 47, 7] (by decide)), (m.upC 39 1 [35, 55, 7] (by decide))⟩⟩, ⟨(m.upC 39 1 [47, 55, 7] (by decide)), ⟨(m.lowC 40 0 [41, 44, 32, 56, 8] (by decide)), (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 41 (by decide)), ⟨(m.upC 41 0 [40, 45, 57] (by decide)), (m.upC 41 0 [40, 45, 9] (by decide))⟩⟩, ⟨(m.upC 41 0 [40, 33, 57] (by decide)), ⟨(m.upC 41 0 [40, 33, 9] (by decide)), (m.upC 41 0 [40, 57, 9] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 41 0 [45, 57, 9] (by decide)), (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))⟩, ⟨(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)), ⟨(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)), (m.upC 41 1 [43, 45, 33] (by decide))⟩⟩⟩, ⟨⟨(m.upC 41 1 [43, 45, 57] (by decide)), ⟨(m.upC 41 1 [43, 45, 9] (by decide)), (m.upC 41 1 [45, 33, 57] (by decide))⟩⟩, ⟨(m.upC 41 1 [45, 57, 9] (by decide)), ⟨(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)), (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)), ⟨(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)), (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))⟩⟩, ⟨(m.upC 42 0 [43, 46, 58] (by decide)), ⟨(m.upC 42 0 [43, 46, 10] (by decide)), (m.upC 42 0 [40, 34, 58] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 42 0 [43, 40, 46, 34, 58] (by decide)), ⟨(m.lowC 42 0 [43, 40, 46, 34, 10] (by decide)), (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))⟩⟩, ⟨(m.lowC 42 0 [43, 40, 34, 58, 10] (by decide)), ⟨(m.lowC 42 0 [43, 46, 34, 58, 10] (by decide)), (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.sepC 43 (by decide)), (m.upC 43 0 [42, 41, 35] (by decide))⟩, ⟨(m.upC 43 0 [42, 41, 11] (by decide)), ⟨(m.upC 43 0 [42, 35, 11] (by decide)), (m.upC 43 0 [41, 35, 11] (by decide))⟩⟩⟩, ⟨⟨(m.upC 43 1 [41, 47, 35] (by decide)), ⟨(m.upC 43 1 [41, 47, 59] (by decide)), (m.upC 43 1 [41, 47, 11] (by decide))⟩⟩, ⟨(m.upC 43 1 [41, 35, 59] (by decide)), ⟨(m.upC 43 1 [41, 59, 11] (by decide)), (m.upC 43 1 [47, 35, 59] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 43 1 [47, 35, 11] (by decide)), (m.upC 43 1 [47, 59, 11] (by decide))⟩, ⟨(m.upC 43 1 [35, 59, 11] (by decide)), ⟨(m.lowC 43 1 [42, 41, 47, 35, 11] (by decide)), (m.sepC 44 (by decide))⟩⟩⟩, ⟨⟨(m.upC 44 0 [45, 60, 12] (by decide)), ⟨(m.upC 44 0 [46, 60, 12] (by decide)), (m.upC 44 0 [40, 60, 12] (by decide))⟩⟩, ⟨(m.upC 44 0 [36, 60, 12] (by decide)), ⟨(m.upC 44 1 [45, 60, 12] (by decide)), (m.upC 44 1 [46, 60, 12] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 44 1 [40, 60, 12] (by decide)), (m.sepC 45 (by decide))⟩, ⟨(m.upC 45 0 [41, 37, 61] (by decide)), ⟨(m.upC 45 0 [41, 37, 13] (by decide)), (m.upC 45 0 [37, 61, 13] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 45 0 [44, 47, 41, 61, 13] (by decide)), ⟨(m.upC 45 1 [47, 41, 61] (by decide)), (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))⟩⟩, ⟨(m.lowC 45 1 [44, 47, 37, 61, 13] (by decide)), ⟨(m.lowC 45 1 [44, 41, 37, 61, 13] (by decide)), (m.sepC 46 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 46 0 [42, 38, 62] (by decide)), ⟨(m.upC 46 0 [42, 38, 14] (by decide)), (m.upC 46 0 [42, 62, 14] (by decide))⟩⟩, ⟨(m.upC 46 0 [38, 62, 14] (by decide)), ⟨(m.lowC 46 0 [47, 44, 38, 62, 14] (by decide)), (m.upC 46 1 [47, 38, 14] (by decide))⟩⟩⟩, ⟨⟨(m.upC 46 1 [47, 62, 14] (by decide)), ⟨(m.upC 47 1 [46, 45, 43] (by decide)), (m.upC 47 1 [43, 39, 63] (by decide))⟩⟩, ⟨(m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)), ⟨(m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)), (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)), (m.pinC 48 0 (by decide))⟩, ⟨(m.pinC 48 1 (by decide)), ⟨(m.upC 48 0 [49, 50] (by decide)), (m.upC 48 0 [49, 52] (by decide))⟩⟩⟩, ⟨⟨(m.upC 48 0 [49, 56] (by decide)), ⟨(m.upC 48 0 [50, 56] (by decide)), (m.upC 48 0 [50, 32] (by decide))⟩⟩, ⟨(m.upC 48 0 [56, 32] (by decide)), ⟨(m.upC 48 0 [56, 16] (by decide)), (m.upC 48 0 [32, 16] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)), ⟨(m.upC 48 1 [49, 50] (by decide)), (m.upC 48 1 [49, 52] (by decide))⟩⟩, ⟨(m.upC 48 1 [49, 56] (by decide)), ⟨(m.upC 48 1 [49, 32] (by decide)), (m.upC 48 1 [49, 16] (by decide))⟩⟩⟩, ⟨⟨(m.upC 48 1 [50, 52] (by decide)), ⟨(m.upC 48 1 [50, 56] (by decide)), (m.upC 48 1 [50, 32] (by decide))⟩⟩, ⟨(m.upC 48 1 [50, 16] (by decide)), ⟨(m.upC 48 1 [52, 56] (by decide)), (m.upC 48 1 [52, 32] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 48 1 [52, 16] (by decide)), (m.upC 48 1 [56, 32] (by decide))⟩, ⟨(m.upC 48 1 [56, 16] (by decide)), ⟨(m.upC 48 1 [32, 16] (by decide)), (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 49 (by decide)), ⟨(m.upC 49 0 [48, 51, 53] (by decide)), (m.upC 49 0 [48, 51, 57] (by decide))⟩⟩, ⟨(m.upC 49 0 [48, 51, 33] (by decide)), ⟨(m.upC 49 0 [48, 51, 17] (by decide)), (m.upC 49 0 [48, 53, 57] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 49 0 [48, 53, 17] (by decide)), ⟨(m.upC 49 0 [48, 57, 33] (by decide)), (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))⟩⟩, ⟨(m.upC 49 1 [48, 51, 53] (by decide)), ⟨(m.upC 49 1 [48, 51, 33] (by decide)), (m.upC 49 1 [48, 51, 17] (by decide))⟩⟩⟩, ⟨⟨(m.upC 49 1 [48, 53, 57] (by decide)), ⟨(m.upC 49 1 [48, 53, 33] (by decide)), (m.upC 49 1 [48, 53, 17] (by decide))⟩⟩, ⟨(m.upC 49 1 [48, 57, 33] (by decide)), ⟨(m.upC 49 1 [48, 57, 17] (by decide)), (m.upC 49 1 [48, 33, 17] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)), (m.sepC 50 (by decide))⟩, ⟨(m.upC 50 0 [51, 48, 54] (by decide)), ⟨(m.upC 50 0 [51, 48, 58] (by decide)), (m.upC 50 0 [51, 48, 34] (by decide))⟩⟩⟩, ⟨⟨(m.upC 50 0 [51, 48, 18] (by decide)), ⟨(m.upC 50 0 [48, 54, 18] (by decide)), (m.upC 50 0 [48, 58, 18] (by decide))⟩⟩, ⟨(m.upC 50 0 [48, 34, 18] (by decide)), ⟨(m.lowC 50 0 [51, 54, 58, 34, 18] (by decide)), (m.upC 50 1 [51, 48, 54] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 50 1 [51, 48, 58] (by decide)), (m.upC 50 1 [51, 48, 34] (by decide))⟩, ⟨(m.upC 50 1 [51, 48, 18] (by decide)), ⟨(m.upC 50 1 [48, 54, 58] (by decide)), (m.upC 50 1 [48, 54, 34] (by decide))⟩⟩⟩, ⟨⟨(m.upC 50 1 [48, 54, 18] (by decide)), ⟨(m.upC 50 1 [48, 58, 34] (by decide)), (m.upC 50 1 [48, 58, 18] (by decide))⟩⟩, ⟨(m.upC 50 1 [48, 34, 18] (by decide)), ⟨(m.lowC 50 1 [51, 54, 58, 34, 18] (by decide)), (m.sepC 51 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 51 0 [50, 35, 19] (by decide)), (m.upC 51 0 [49, 35, 19] (by decide))⟩, ⟨(m.lowC 51 0 [50, 49, 55, 59, 35] (by decide)), ⟨(m.lowC 51 0 [50, 49, 55, 59, 19] (by decide)), (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 51 0 [49, 55, 59, 35, 19] (by decide)), ⟨(m.upC 51 1 [50, 55, 59] (by decide)), (m.upC 51 1 [50, 55, 35] (by decide))⟩⟩, ⟨(m.upC 51 1 [50, 55, 19] (by decide)), ⟨(m.upC 51 1 [50, 59, 35] (by decide)), (m.upC 51 1 [50, 59, 19] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 51 1 [49, 55, 59] (by decide)), ⟨(m.upC 51 1 [49, 55, 35] (by decide)), (m.upC 51 1 [49, 55, 19] (by decide))⟩⟩, ⟨(m.upC 51 1 [49, 59, 35] (by decide)), ⟨(m.upC 51 1 [49, 59, 19] (by decide)), (m.upC 51 1 [55, 59, 35] (by decide))⟩⟩⟩, ⟨⟨(m.upC 51 1 [55, 59, 19] (by decide)), ⟨(m.upC 51 1 [55, 35, 19] (by decide)), (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))⟩⟩, ⟨(m.sepC 52 (by decide)), ⟨(m.upC 52 0 [53, 48, 60] (by decide)), (m.upC 52 0 [54, 48, 60] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 52 0 [48, 60, 36] (by decide)), (m.upC 52 0 [48, 60, 20] (by decide))⟩, ⟨(m.upC 52 1 [53, 48, 60] (by decide)), ⟨(m.upC 52 1 [54, 48, 60] (by decide)), (m.sepC 53 (by decide))⟩⟩⟩, ⟨⟨(m.upC 53 0 [49, 61, 37] (by decide)), ⟨(m.upC 53 0 [49, 37, 21] (by decide)), (m.upC 53 0 [61, 37, 21] (by decide))⟩⟩, ⟨(m.lowC 53 0 [52, 55, 49, 61, 21] (by decide)), ⟨(m.upC 53 1 [55, 49, 61] (by decide)), (m.upC 53 1 [55, 49, 21] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 53 1 [55, 61, 21] (by decide)), ⟨(m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)), (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))⟩⟩, ⟨(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide)), ⟨(m.sepC 54 (by decide)), (m.upC 54 0 [50, 62, 22] (by decide))⟩⟩⟩, ⟨⟨(m.upC 54 0 [50, 38, 22] (by decide)), ⟨(m.upC 54 0 [62, 38, 22] (by decide)), (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))⟩⟩, ⟨(m.lowC 54 0 [55, 52, 50, 62, 22] (by decide)), ⟨(m.upC 54 1 [55, 50, 62] (by decide)), (m.upC 54 1 [55, 50, 38] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 54 1 [55, 50, 22] (by decide)), (m.upC 54 1 [55, 62, 38] (by decide))⟩, ⟨(m.upC 54 1 [55, 62, 22] (by decide)), ⟨(m.upC 54 1 [55, 38, 22] (by decide)), (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 54 1 [52, 50, 62, 38, 22] (by decide)), ⟨(m.upC 55 1 [54, 53, 51] (by decide)), (m.upC 55 1 [54, 53, 39] (by decide))⟩⟩, ⟨(m.upC 55 1 [54, 51, 39] (by decide)), ⟨(m.upC 55 1 [53, 51, 39] (by decide)), (m.upC 55 1 [53, 39, 23] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 55 1 [51, 39, 23] (by decide)), ⟨(m.lowC 55 1 [54, 53, 51, 63, 39] (by decide)), (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))⟩⟩, ⟨(m.lowC 55 1 [54, 53, 63, 39, 23] (by decide)), ⟨(m.lowC 55 1 [54, 51, 63, 39, 23] (by decide)), (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 56 (by decide)), ⟨(m.upC 56 0 [57, 60, 48] (by decide)), (m.upC 56 0 [58, 60, 48] (by decide))⟩⟩, ⟨(m.upC 56 0 [60, 48, 40] (by decide)), ⟨(m.upC 56 0 [60, 48, 24] (by decide)), (m.upC 56 1 [57, 60, 48] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(m.upC 56 1 [58, 60, 48] (by decide)), (m.upC 56 1 [60, 48, 24] (by decide))⟩, ⟨(m.sepC 57 (by decide)), ⟨(m.upC 57 0 [61, 49, 41] (by decide)), (m.upC 57 0 [61, 49, 25] (by decide))⟩⟩⟩, ⟨⟨(m.upC 57 0 [61, 41, 25] (by decide)), ⟨(m.upC 57 0 [49, 41, 25] (by decide)), (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))⟩⟩, ⟨(m.lowC 57 0 [56, 59, 61, 49, 25] (by decide)), ⟨(m.lowC 57 0 [56, 59, 49, 41, 25] (by decide)), (m.upC 57 1 [59, 61, 49] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 57 1 [59, 61, 41] (by decide)), (m.upC 57 1 [59, 61, 25] (by decide))⟩, ⟨(m.upC 57 1 [59, 49, 41] (by decide)), ⟨(m.upC 57 1 [59, 49, 25] (by decide)), (m.upC 57 1 [59, 41, 25] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 57 1 [56, 61, 49, 41, 25] (by decide)), ⟨(m.sepC 58 (by decide)), (m.upC 58 0 [62, 50, 42] (by decide))⟩⟩, ⟨(m.upC 58 0 [62, 42, 26] (by decide)), ⟨(m.upC 58 0 [50, 42, 26] (by decide)), (m.upC 58 1 [59, 62, 50] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 58 1 [59, 62, 26] (by decide)), (m.upC 58 1 [59, 50, 26] (by decide))⟩, ⟨(m.upC 58 1 [62, 50, 26] (by decide)), ⟨(m.lowC 58 1 [56, 62, 50, 42, 26] (by decide)), (m.upC 59 1 [58, 57, 51] (by decide))⟩⟩⟩, ⟨⟨(m.upC 59 1 [58, 51, 43] (by decide)), ⟨(m.upC 59 1 [58, 43, 27] (by decide)), (m.upC 59 1 [57, 43, 27] (by decide))⟩⟩, ⟨(m.upC 59 1 [51, 43, 27] (by decide)), ⟨(m.lowC 59 1 [58, 57, 63, 51, 43] (by decide)), (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)), ⟨(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)), (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))⟩⟩, ⟨(m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)), ⟨(m.pinC 60 0 (by decide)), (m.pinC 60 1 (by decide))⟩⟩⟩, ⟨⟨(m.upC 60 0 [61, 52] (by decide)), ⟨(m.upC 60 0 [61, 44] (by decide)), (m.upC 60 0 [61, 28] (by decide))⟩⟩, ⟨(m.upC 60 0 [62, 56] (by decide)), ⟨(m.upC 60 0 [62, 44] (by decide)), (m.upC 60 0 [56, 52] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 60 0 [56, 44] (by decide)), (m.upC 60 0 [56, 28] (by decide))⟩, ⟨(m.upC 60 0 [52, 44] (by decide)), ⟨(m.upC 60 0 [52, 28] (by decide)), (m.upC 60 0 [44, 28] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)), ⟨(m.upC 60 1 [61, 62] (by decide)), (m.upC 60 1 [61, 56] (by decide))⟩⟩, ⟨(m.upC 60 1 [61, 52] (by decide)), ⟨(m.upC 60 1 [61, 44] (by decide)), (m.upC 60 1 [62, 56] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 60 1 [62, 28] (by decide)), (m.upC 60 1 [56, 52] (by decide))⟩, ⟨(m.upC 60 1 [56, 28] (by decide)), ⟨(m.upC 60 1 [52, 44] (by decide)), (m.upC 60 1 [52, 28] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)), ⟨(m.sepC 61 (by decide)), (m.upC 61 0 [60, 57, 53] (by decide))⟩⟩, ⟨(m.upC 61 0 [60, 57, 45] (by decide)), ⟨(m.upC 61 0 [60, 57, 29] (by decide)), (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 61 1 [60, 57, 53] (by decide)), (m.upC 61 1 [60, 57, 45] (by decide))⟩, ⟨(m.upC 61 1 [60, 57, 29] (by decide)), ⟨(m.upC 61 1 [60, 53, 45] (by decide)), (m.upC 61 1 [60, 53, 29] (by decide))⟩⟩⟩, ⟨⟨(m.upC 61 1 [60, 45, 29] (by decide)), ⟨(m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)), (m.sepC 62 (by decide))⟩⟩, ⟨(m.upC 62 0 [63, 60, 58] (by decide)), ⟨(m.upC 62 0 [63, 60, 54] (by decide)), (m.upC 62 0 [60, 58, 54] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 62 0 [60, 58, 46] (by decide)), ⟨(m.upC 62 0 [60, 58, 30] (by decide)), (m.upC 62 0 [60, 54, 46] (by decide))⟩⟩, ⟨(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)), ⟨(m.upC 62 1 [60, 58, 54] (by decide)), (m.upC 62 1 [60, 58, 46] (by decide))⟩⟩⟩, ⟨⟨(m.upC 62 1 [60, 54, 46] (by decide)), ⟨(m.upC 62 1 [60, 54, 30] (by decide)), (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))⟩⟩, ⟨(m.upC 63 1 [62, 55, 31] (by decide)), ⟨(m.upC 63 1 [62, 47, 31] (by decide)), (m.upC 63 1 [61, 55, 31] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 63 1 [61, 47, 31] (by decide)), (m.upC 63 1 [59, 55, 31] (by decide))⟩, ⟨(m.upC 63 1 [59, 47, 31] (by decide)), ⟨(m.upC 63 1 [55, 47, 31] (by decide)), (m.bitC 0 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.conC 0 (by decide)), ⟨(m.bitC 0 0 1 (by decide)), (m.conC 1 (by decide))⟩⟩, ⟨(m.bitC 0 0 2 (by decide)), ⟨(m.conC 2 (by decide)), (m.bitC 0 0 3 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.conC 3 (by decide)), (m.bitC 0 0 4 (by decide))⟩, ⟨(m.conC 4 (by decide)), ⟨(m.bitC 1 0 0 (by decide)), (m.bitC 1 0 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 2 0 0 (by decide)), ⟨(m.bitC 2 0 1 (by decide)), (m.bitC 2 0 3 (by decide))⟩⟩, ⟨(m.bitC 5 0 0 (by decide)), ⟨(m.bitC 5 0 1 (by decide)), (m.bitC 6 0 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 6 0 1 (by decide)), (m.bitC 9 0 0 (by decide))⟩, ⟨(m.bitC 9 0 1 (by decide)), ⟨(m.bitC 10 0 1 (by decide)), (m.bitC 11 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 11 0 1 (by decide)), ⟨(m.bitC 11 0 2 (by decide)), (m.bitC 11 0 3 (by decide))⟩⟩, ⟨(m.bitC 12 0 0 (by decide)), ⟨(m.bitC 12 0 1 (by decide)), (m.bitC 12 0 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 12 0 3 (by decide)), ⟨(m.bitC 12 0 4 (by decide)), (m.bitC 13 0 0 (by decide))⟩⟩, ⟨(m.bitC 13 0 1 (by decide)), ⟨(m.bitC 14 0 0 (by decide)), (m.bitC 14 0 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 17 0 0 (by decide)), ⟨(m.bitC 17 0 1 (by decide)), (m.bitC 18 0 0 (by decide))⟩⟩, ⟨(m.bitC 18 0 1 (by decide)), ⟨(m.bitC 19 0 0 (by decide)), (m.bitC 19 0 1 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.bitC 19 0 2 (by decide)), (m.bitC 19 0 3 (by decide))⟩, ⟨(m.bitC 19 0 4 (by decide)), ⟨(m.bitC 20 0 0 (by decide)), (m.bitC 20 0 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 20 0 3 (by decide)), ⟨(m.bitC 21 0 0 (by decide)), (m.bitC 21 0 1 (by decide))⟩⟩, ⟨(m.bitC 22 0 0 (by decide)), ⟨(m.bitC 22 0 1 (by decide)), (m.bitC 24 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 24 0 2 (by decide)), ⟨(m.bitC 24 0 3 (by decide)), (m.bitC 25 0 0 (by decide))⟩⟩, ⟨(m.bitC 25 0 1 (by decide)), ⟨(m.bitC 26 0 0 (by decide)), (m.bitC 26 0 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 26 0 3 (by decide)), ⟨(m.bitC 29 0 1 (by decide)), (m.bitC 31 0 2 (by decide))⟩⟩, ⟨(m.bitC 33 0 0 (by decide)), ⟨(m.bitC 33 0 1 (by decide)), (m.bitC 34 0 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 35 0 0 (by decide)), (m.bitC 35 0 1 (by decide))⟩, ⟨(m.bitC 35 0 2 (by decide)), ⟨(m.bitC 35 0 3 (by decide)), (m.bitC 35 0 4 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 36 0 0 (by decide)), ⟨(m.bitC 36 0 2 (by decide)), (m.bitC 36 0 3 (by decide))⟩⟩, ⟨(m.bitC 37 0 0 (by decide)), ⟨(m.bitC 37 0 1 (by decide)), (m.bitC 38 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 38 0 1 (by decide)), ⟨(m.bitC 39 0 0 (by decide)), (m.bitC 39 0 2 (by decide))⟩⟩, ⟨(m.bitC 40 0 0 (by decide)), ⟨(m.bitC 40 0 2 (by decide)), (m.bitC 40 0 3 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 41 0 0 (by decide)), ⟨(m.bitC 41 0 1 (by decide)), (m.bitC 42 0 0 (by decide))⟩⟩, ⟨(m.bitC 42 0 1 (by decide)), ⟨(m.bitC 45 0 0 (by decide)), (m.bitC 45 0 1 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.bitC 46 0 1 (by decide)), (m.bitC 48 0 0 (by decide))⟩, ⟨(m.bitC 48 0 1 (by decide)), ⟨(m.bitC 48 0 2 (by decide)), (m.bitC 48 0 3 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 48 0 4 (by decide)), ⟨(m.bitC 49 0 1 (by decide)), (m.bitC 50 0 0 (by decide))⟩⟩, ⟨(m.bitC 50 0 1 (by decide)), ⟨(m.bitC 51 0 0 (by decide)), (m.bitC 51 0 3 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 53 0 0 (by decide)), (m.bitC 54 0 0 (by decide))⟩, ⟨(m.bitC 57 0 0 (by decide)), ⟨(m.bitC 57 0 1 (by decide)), (m.bitC 60 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 60 0 2 (by decide)), ⟨(m.bitC 60 0 4 (by decide)), (m.bitC 61 0 0 (by decide))⟩⟩, ⟨(m.bitC 61 0 1 (by decide)), ⟨(m.bitC 62 0 0 (by decide)), (m.bitC 62 0 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 0 1 0 (by decide)), (m.conC 6 (by decide))⟩, ⟨(m.bitC 0 1 1 (by decide)), ⟨(m.conC 7 (by decide)), (m.bitC 0 1 2 (by decide))⟩⟩⟩, ⟨⟨(m.conC 8 (by decide)), ⟨(m.bitC 0 1 3 (by decide)), (m.conC 9 (by decide))⟩⟩, ⟨(m.bitC 0 1 4 (by decide)), ⟨(m.conC 10 (by decide)), (m.bitC 1 1 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 1 1 1 (by decide)), ⟨(m.bitC 3 1 0 (by decide)), (m.bitC 3 1 1 (by decide))⟩⟩, ⟨(m.bitC 3 1 2 (by decide)), ⟨(m.bitC 5 1 0 (by decide)), (m.bitC 5 1 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 7 1 0 (by decide)), ⟨(m.bitC 7 1 1 (by decide)), (m.bitC 7 1 2 (by decide))⟩⟩, ⟨(m.bitC 7 1 3 (by decide)), ⟨(m.bitC 7 1 4 (by decide)), (m.bitC 9 1 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.bitC 9 1 1 (by decide)), (m.bitC 11 1 0 (by decide))⟩, ⟨(m.bitC 11 1 1 (by decide)), ⟨(m.bitC 11 1 2 (by decide)), (m.bitC 11 1 3 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 11 1 4 (by decide)), ⟨(m.bitC 17 1 0 (by decide)), (m.bitC 17 1 1 (by decide))⟩⟩, ⟨(m.bitC 18 1 0 (by decide)), ⟨(m.bitC 18 1 1 (by decide)), (m.bitC 18 1 4 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 19 1 0 (by decide)), ⟨(m.bitC 19 1 1 (by decide)), (m.bitC 19 1 2 (by decide))⟩⟩, ⟨(m.bitC 19 1 3 (by decide)), ⟨(m.bitC 19 1 4 (by decide)), (m.bitC 20 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 20 1 2 (by decide)), ⟨(m.bitC 21 1 0 (by decide)), (m.bitC 21 1 1 (by decide))⟩⟩, ⟨(m.bitC 22 1 0 (by decide)), ⟨(m.bitC 22 1 1 (by decide)), (m.bitC 24 1 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 24 1 1 (by decide)), (m.bitC 24 1 3 (by decide))⟩, ⟨(m.bitC 25 1 0 (by decide)), ⟨(m.bitC 25 1 1 (by decide)), (m.bitC 26 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 26 1 1 (by decide)), ⟨(m.bitC 26 1 3 (by decide)), (m.bitC 29 1 0 (by decide))⟩⟩, ⟨(m.bitC 29 1 1 (by decide)), ⟨(m.bitC 31 1 0 (by decide)), (m.bitC 31 1 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 31 1 2 (by decide)), ⟨(m.bitC 31 1 3 (by decide)), (m.bitC 31 1 4 (by decide))⟩⟩, ⟨(m.bitC 33 1 0 (by decide)), ⟨(m.bitC 33 1 1 (by decide)), (m.bitC 34 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 34 1 1 (by decide)), ⟨(m.bitC 34 1 2 (by decide)), (m.bitC 34 1 3 (by decide))⟩⟩, ⟨(m.bitC 34 1 4 (by decide)), ⟨(m.bitC 35 1 0 (by decide)), (m.bitC 35 1 1 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.bitC 35 1 2 (by decide)), (m.bitC 35 1 3 (by decide))⟩, ⟨(m.bitC 35 1 4 (by decide)), ⟨(m.bitC 36 1 0 (by decide)), (m.bitC 38 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 40 1 0 (by decide)), ⟨(m.bitC 40 1 1 (by decide)), (m.bitC 40 1 3 (by decide))⟩⟩, ⟨(m.bitC 41 1 0 (by decide)), ⟨(m.bitC 41 1 1 (by decide)), (m.bitC 41 1 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 43 1 0 (by decide)), (m.bitC 43 1 2 (by decide))⟩, ⟨(m.bitC 43 1 3 (by decide)), ⟨(m.bitC 45 1 0 (by decide)), (m.bitC 45 1 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 45 1 2 (by decide)), ⟨(m.bitC 47 1 0 (by decide)), (m.bitC 47 1 1 (by decide))⟩⟩, ⟨(m.bitC 47 1 2 (by decide)), ⟨(m.bitC 47 1 3 (by decide)), (m.bitC 47 1 4 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 48 1 0 (by decide)), (m.bitC 48 1 1 (by decide))⟩, ⟨(m.bitC 48 1 2 (by decide)), ⟨(m.bitC 48 1 3 (by decide)), (m.bitC 48 1 4 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 49 1 1 (by decide)), ⟨(m.bitC 50 1 0 (by decide)), (m.bitC 51 1 0 (by decide))⟩⟩, ⟨(m.bitC 51 1 3 (by decide)), ⟨(m.bitC 53 1 0 (by decide)), (m.bitC 53 1 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 54 1 0 (by decide)), ⟨(m.bitC 54 1 1 (by decide)), (m.bitC 54 1 2 (by decide))⟩⟩, ⟨(m.bitC 55 1 0 (by decide)), ⟨(m.bitC 55 1 1 (by decide)), (m.bitC 55 1 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 55 1 3 (by decide)), ⟨(m.bitC 55 1 4 (by decide)), (m.bitC 57 1 0 (by decide))⟩⟩, ⟨(m.bitC 57 1 1 (by decide)), ⟨(m.bitC 58 1 0 (by decide)), (m.bitC 58 1 1 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.bitC 59 1 0 (by decide)), (m.bitC 59 1 1 (by decide))⟩, ⟨(m.bitC 59 1 2 (by decide)), ⟨(m.bitC 59 1 3 (by decide)), (m.bitC 59 1 4 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 60 1 0 (by decide)), ⟨(m.bitC 60 1 1 (by decide)), (m.bitC 60 1 2 (by decide))⟩⟩, ⟨(m.bitC 61 1 1 (by decide)), ⟨(m.bitC 62 1 0 (by decide)), (m.bitC 62 1 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 62 1 2 (by decide)), ⟨(m.pairC 4 0 7 0 (by decide)), (m.pairC 4 1 7 0 (by decide))⟩⟩, ⟨(m.pairC 4 0 8 1 (by decide)), ⟨(m.pairC 4 0 11 0 (by decide)), (m.pairC 4 1 11 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 0 16 0 (by decide)), ⟨(m.pairC 4 0 16 1 (by decide)), (m.pairC 4 1 16 0 (by decide))⟩⟩, ⟨(m.pairC 4 1 16 1 (by decide)), ⟨(m.pairC 4 0 19 0 (by decide)), (m.pairC 4 1 19 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 4 0 21 0 (by decide)), (m.pairC 4 1 21 0 (by decide))⟩, ⟨(m.pairC 4 0 22 0 (by decide)), ⟨(m.pairC 4 0 25 0 (by decide)), (m.pairC 4 0 28 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 1 28 1 (by decide)), ⟨(m.pairC 4 0 32 0 (by decide)), (m.pairC 4 0 32 1 (by decide))⟩⟩, ⟨(m.pairC 4 1 32 0 (by decide)), ⟨(m.pairC 4 1 32 1 (by decide)), (m.pairC 4 0 35 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 4 0 38 0 (by decide)), ⟨(m.pairC 4 1 38 0 (by decide)), (m.pairC 4 0 41 0 (by decide))⟩⟩, ⟨(m.pairC 4 0 44 1 (by decide)), ⟨(m.pairC 4 1 44 1 (by decide)), (m.pairC 4 0 47 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 1 47 0 (by decide)), ⟨(m.pairC 4 0 52 0 (by decide)), (m.pairC 4 0 52 1 (by decide))⟩⟩, ⟨(m.pairC 4 1 52 0 (by decide)), ⟨(m.pairC 4 1 52 1 (by decide)), (m.pairC 4 0 55 0 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(m.pairC 4 1 55 0 (by decide)), (m.pairC 4 0 56 0 (by decide))⟩, ⟨(m.pairC 4 0 56 1 (by decide)), ⟨(m.pairC 4 1 56 0 (by decide)), (m.pairC 4 1 56 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 7 0 8 0 (by decide)), ⟨(m.pairC 7 0 8 1 (by decide)), (m.pairC 7 0 11 0 (by decide))⟩⟩, ⟨(m.pairC 7 0 16 0 (by decide)), ⟨(m.pairC 7 0 16 1 (by decide)), (m.pairC 7 0 19 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 7 0 21 0 (by decide)), (m.pairC 7 0 22 0 (by decide))⟩, ⟨(m.pairC 7 0 25 0 (by decide)), ⟨(m.pairC 7 0 26 0 (by decide)), (m.pairC 7 0 28 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 7 0 28 1 (by decide)), ⟨(m.pairC 7 0 32 0 (by decide)), (m.pairC 7 0 32 1 (by decide))⟩⟩, ⟨(m.pairC 7 0 35 0 (by decide)), ⟨(m.pairC 7 0 38 0 (by decide)), (m.pairC 7 0 41 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 7 0 44 0 (by decide)), (m.pairC 7 0 44 1 (by decide))⟩, ⟨(m.pairC 7 0 47 0 (by decide)), ⟨(m.pairC 7 0 52 0 (by decide)), (m.pairC 7 0 52 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 7 0 55 0 (by decide)), ⟨(m.pairC 7 0 56 0 (by decide)), (m.pairC 7 0 56 1 (by decide))⟩⟩, ⟨(m.pairC 8 0 11 0 (by decide)), ⟨(m.pairC 8 1 11 0 (by decide)), (m.pairC 8 0 16 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 8 0 16 1 (by decide)), ⟨(m.pairC 8 1 16 0 (by decide)), (m.pairC 8 1 16 1 (by decide))⟩⟩, ⟨(m.pairC 8 0 19 0 (by decide)), ⟨(m.pairC 8 1 19 0 (by decide)), (m.pairC 8 0 25 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 0 26 0 (by decide)), ⟨(m.pairC 8 0 28 1 (by decide)), (m.pairC 8 1 28 0 (by decide))⟩⟩, ⟨(m.pairC 8 1 28 1 (by decide)), ⟨(m.pairC 8 0 32 0 (by decide)), (m.pairC 8 0 32 1 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 8 1 32 0 (by decide)), (m.pairC 8 1 32 1 (by decide))⟩, ⟨(m.pairC 8 0 35 0 (by decide)), ⟨(m.pairC 8 1 35 0 (by decide)), (m.pairC 8 0 38 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 1 38 0 (by decide)), ⟨(m.pairC 8 0 41 0 (by decide)), (m.pairC 8 0 44 1 (by decide))⟩⟩, ⟨(m.pairC 8 1 44 0 (by decide)), ⟨(m.pairC 8 1 44 1 (by decide)), (m.pairC 8 0 47 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 8 1 47 0 (by decide)), ⟨(m.pairC 8 0 52 0 (by decide)), (m.pairC 8 0 52 1 (by decide))⟩⟩, ⟨(m.pairC 8 1 52 0 (by decide)), ⟨(m.pairC 8 1 52 1 (by decide)), (m.pairC 8 0 55 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 1 55 0 (by decide)), ⟨(m.pairC 8 0 56 0 (by decide)), (m.pairC 8 0 56 1 (by decide))⟩⟩, ⟨(m.pairC 8 1 56 0 (by decide)), ⟨(m.pairC 8 1 56 1 (by decide)), (m.pairC 11 0 16 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 11 0 16 1 (by decide)), (m.pairC 11 0 19 0 (by decide))⟩, ⟨(m.pairC 11 0 21 0 (by decide)), ⟨(m.pairC 11 0 22 0 (by decide)), (m.pairC 11 0 25 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 11 0 26 0 (by decide)), ⟨(m.pairC 11 0 28 0 (by decide)), (m.pairC 11 0 28 1 (by decide))⟩⟩, ⟨(m.pairC 11 0 32 0 (by decide)), ⟨(m.pairC 11 0 32 1 (by decide)), (m.pairC 11 0 35 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 11 0 38 0 (by decide)), ⟨(m.pairC 11 0 41 0 (by decide)), (m.pairC 11 0 44 0 (by decide))⟩⟩, ⟨(m.pairC 11 0 44 1 (by decide)), ⟨(m.pairC 11 0 47 0 (by decide)), (m.pairC 11 0 52 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 11 0 52 1 (by decide)), ⟨(m.pairC 11 0 55 0 (by decide)), (m.pairC 11 0 56 0 (by decide))⟩⟩, ⟨(m.pairC 11 0 56 1 (by decide)), ⟨(m.pairC 16 0 19 0 (by decide)), (m.pairC 16 1 19 0 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.pairC 16 1 21 0 (by decide)), (m.pairC 16 1 22 0 (by decide))⟩, ⟨(m.pairC 16 1 25 0 (by decide)), ⟨(m.pairC 16 1 26 0 (by decide)), (m.pairC 16 0 28 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 16 0 28 1 (by decide)), ⟨(m.pairC 16 1 28 0 (by decide)), (m.pairC 16 1 28 1 (by decide))⟩⟩, ⟨(m.pairC 16 0 32 1 (by decide)), ⟨(m.pairC 16 1 32 0 (by decide)), (m.pairC 16 0 35 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 16 1 35 0 (by decide)), (m.pairC 16 0 38 0 (by decide))⟩, ⟨(m.pairC 16 1 38 0 (by decide)), ⟨(m.pairC 16 0 41 0 (by decide)), (m.pairC 16 1 41 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 16 0 44 0 (by decide)), ⟨(m.pairC 16 0 44 1 (by decide)), (m.pairC 16 1 44 0 (by decide))⟩⟩, ⟨(m.pairC 16 1 44 1 (by decide)), ⟨(m.pairC 16 0 47 0 (by decide)), (m.pairC 16 1 47 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 16 0 52 1 (by decide)), (m.pairC 16 1 52 0 (by decide))⟩, ⟨(m.pairC 16 1 52 1 (by decide)), ⟨(m.pairC 16 0 55 0 (by decide)), (m.pairC 16 1 55 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 16 0 56 1 (by decide)), ⟨(m.pairC 16 1 56 0 (by decide)), (m.pairC 16 1 56 1 (by decide))⟩⟩, ⟨(m.pairC 19 0 21 0 (by decide)), ⟨(m.pairC 19 0 22 0 (by decide)), (m.pairC 19 0 25 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 19 0 26 0 (by decide)), ⟨(m.pairC 19 0 28 0 (by decide)), (m.pairC 19 0 28 1 (by decide))⟩⟩, ⟨(m.pairC 19 0 32 0 (by decide)), ⟨(m.pairC 19 0 32 1 (by decide)), (m.pairC 19 0 35 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 19 0 38 0 (by decide)), ⟨(m.pairC 19 0 41 0 (by decide)), (m.pairC 19 0 44 0 (by decide))⟩⟩, ⟨(m.pairC 19 0 44 1 (by decide)), ⟨(m.pairC 19 0 47 0 (by decide)), (m.pairC 19 0 52 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 19 0 52 1 (by decide)), (m.pairC 19 0 55 0 (by decide))⟩, ⟨(m.pairC 19 0 56 0 (by decide)), ⟨(m.pairC 19 0 56 1 (by decide)), (m.pairC 21 0 28 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 21 0 32 1 (by decide)), ⟨(m.pairC 21 0 35 0 (by decide)), (m.pairC 21 0 38 0 (by decide))⟩⟩, ⟨(m.pairC 21 0 44 0 (by decide)), ⟨(m.pairC 21 0 44 1 (by decide)), (m.pairC 21 0 47 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 21 0 52 0 (by decide)), ⟨(m.pairC 21 0 55 0 (by decide)), (m.pairC 21 0 56 1 (by decide))⟩⟩, ⟨(m.pairC 22 0 28 0 (by decide)), ⟨(m.pairC 22 0 28 1 (by decide)), (m.pairC 22 0 32 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 22 0 35 0 (by decide)), ⟨(m.pairC 22 0 38 0 (by decide)), (m.pairC 22 0 44 0 (by decide))⟩⟩, ⟨(m.pairC 22 0 44 1 (by decide)), ⟨(m.pairC 22 0 47 0 (by decide)), (m.pairC 22 0 52 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 22 0 55 0 (by decide)), (m.pairC 22 0 56 0 (by decide))⟩, ⟨(m.pairC 22 0 56 1 (by decide)), ⟨(m.pairC 25 0 26 0 (by decide)), (m.pairC 25 0 28 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 25 0 32 0 (by decide)), ⟨(m.pairC 25 0 32 1 (by decide)), (m.pairC 25 0 35 0 (by decide))⟩⟩, ⟨(m.pairC 25 0 38 0 (by decide)), ⟨(m.pairC 25 0 44 0 (by decide)), (m.pairC 25 0 47 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 25 0 52 0 (by decide)), ⟨(m.pairC 25 0 52 1 (by decide)), (m.pairC 25 0 55 0 (by decide))⟩⟩, ⟨(m.pairC 25 0 56 0 (by decide)), ⟨(m.pairC 26 0 28 0 (by decide)), (m.pairC 26 0 28 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 26 0 32 1 (by decide)), ⟨(m.pairC 26 0 35 0 (by decide)), (m.pairC 26 0 38 0 (by decide))⟩⟩, ⟨(m.pairC 26 0 44 0 (by decide)), ⟨(m.pairC 26 0 47 0 (by decide)), (m.pairC 26 0 52 0 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.pairC 26 0 52 1 (by decide)), (m.pairC 26 0 55 0 (by decide))⟩, ⟨(m.pairC 26 0 56 0 (by decide)), ⟨(m.pairC 26 0 56 1 (by decide)), (m.pairC 28 0 32 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 28 0 32 1 (by decide)), ⟨(m.pairC 28 1 32 0 (by decide)), (m.pairC 28 1 32 1 (by decide))⟩⟩, ⟨(m.pairC 28 0 35 0 (by decide)), ⟨(m.pairC 28 1 35 0 (by decide)), (m.pairC 28 0 38 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 28 1 38 0 (by decide)), (m.pairC 28 0 41 0 (by decide))⟩, ⟨(m.pairC 28 0 44 1 (by decide)), ⟨(m.pairC 28 1 44 0 (by decide)), (m.pairC 28 0 47 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 28 1 47 0 (by decide)), ⟨(m.pairC 28 0 52 0 (by decide)), (m.pairC 28 0 52 1 (by decide))⟩⟩, ⟨(m.pairC 28 1 52 0 (by decide)), ⟨(m.pairC 28 1 52 1 (by decide)), (m.pairC 28 0 55 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 28 1 55 0 (by decide)), (m.pairC 28 0 56 0 (by decide))⟩, ⟨(m.pairC 28 0 56 1 (by decide)), ⟨(m.pairC 28 1 56 0 (by decide)), (m.pairC 28 1 56 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 32 0 35 0 (by decide)), ⟨(m.pairC 32 1 35 0 (by decide)), (m.pairC 32 0 38 0 (by decide))⟩⟩, ⟨(m.pairC 32 1 38 0 (by decide)), ⟨(m.pairC 32 0 41 0 (by decide)), (m.pairC 32 1 41 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 32 0 44 0 (by decide)), ⟨(m.pairC 32 0 44 1 (by decide)), (m.pairC 32 1 44 0 (by decide))⟩⟩, ⟨(m.pairC 32 1 44 1 (by decide)), ⟨(m.pairC 32 0 47 0 (by decide)), (m.pairC 32 1 47 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 32 0 52 0 (by decide)), ⟨(m.pairC 32 0 52 1 (by decide)), (m.pairC 32 1 52 0 (by decide))⟩⟩, ⟨(m.pairC 32 1 52 1 (by decide)), ⟨(m.pairC 32 0 55 0 (by decide)), (m.pairC 32 1 55 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 32 0 56 0 (by decide)), (m.pairC 32 0 56 1 (by decide))⟩, ⟨(m.pairC 32 1 56 0 (by decide)), ⟨(m.pairC 32 1 56 1 (by decide)), (m.pairC 35 0 38 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 35 0 41 0 (by decide)), ⟨(m.pairC 35 0 44 0 (by decide)), (m.pairC 35 0 44 1 (by decide))⟩⟩, ⟨(m.pairC 35 0 47 0 (by decide)), ⟨(m.pairC 35 0 52 0 (by decide)), (m.pairC 35 0 52 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 35 0 55 0 (by decide)), ⟨(m.pairC 35 0 56 0 (by decide)), (m.pairC 35 0 56 1 (by decide))⟩⟩, ⟨(m.pairC 38 0 41 0 (by decide)), ⟨(m.pairC 38 0 44 0 (by decide)), (m.pairC 38 0 44 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 38 0 47 0 (by decide)), ⟨(m.pairC 38 0 52 0 (by decide)), (m.pairC 38 0 52 1 (by decide))⟩⟩, ⟨(m.pairC 38 0 55 0 (by decide)), ⟨(m.pairC 38 0 56 0 (by decide)), (m.pairC 38 0 56 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 41 0 44 0 (by decide)), (m.pairC 41 0 44 1 (by decide))⟩, ⟨(m.pairC 41 0 47 0 (by decide)), ⟨(m.pairC 41 0 52 0 (by decide)), (m.pairC 41 0 55 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 41 0 56 0 (by decide)), ⟨(m.pairC 41 0 56 1 (by decide)), (m.pairC 44 0 47 0 (by decide))⟩⟩, ⟨(m.pairC 44 1 47 0 (by decide)), ⟨(m.pairC 44 0 52 0 (by decide)), (m.pairC 44 0 52 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 44 1 52 0 (by decide)), ⟨(m.pairC 44 1 52 1 (by decide)), (m.pairC 44 0 55 0 (by decide))⟩⟩, ⟨(m.pairC 44 1 55 0 (by decide)), ⟨(m.pairC 44 0 56 0 (by decide)), (m.pairC 44 0 56 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 44 1 56 0 (by decide)), ⟨(m.pairC 44 1 56 1 (by decide)), (m.pairC 47 0 52 0 (by decide))⟩⟩, ⟨(m.pairC 47 0 52 1 (by decide)), ⟨(m.pairC 47 0 55 0 (by decide)), (m.pairC 47 0 56 0 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.pairC 47 0 56 1 (by decide)), (m.pairC 52 0 55 0 (by decide))⟩, ⟨(m.pairC 52 1 55 0 (by decide)), ⟨(m.pairC 52 0 56 1 (by decide)), (m.pairC 52 1 56 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 55 0 56 0 (by decide)), ⟨(m.pairC 55 0 56 1 (by decide)), extraU0⟩⟩, ⟨extraU1, ⟨extraU3, (m.upC 0 0 [2, 16] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 0 1 [1, 8] (by decide)), (m.upC 0 1 [2, 8] (by decide))⟩, ⟨(m.upC 0 1 [8, 16] (by decide)), ⟨(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)), (m.upC 7 1 [3, 15, 39] (by decide))⟩⟩⟩, ⟨⟨(m.upC 8 1 [12, 0, 24] (by decide)), ⟨(m.upC 8 1 [12, 0, 40] (by decide)), (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))⟩⟩, ⟨(m.upC 10 1 [11, 2, 26] (by decide)), ⟨(m.lowC 10 1 [8, 14, 2, 26, 42] (by decide)), (m.upC 11 0 [9, 15, 43] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 12 0 [13, 14] (by decide)), (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))⟩, ⟨(m.upC 17 0 [21, 25, 1] (by decide)), ⟨(m.lowC 17 1 [16, 21, 25, 1, 49] (by decide)), (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))⟩⟩⟩, ⟨⟨(m.upC 19 1 [18, 17, 3] (by decide)), ⟨(m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)), (m.upC 22 1 [18, 30, 6] (by decide))⟩⟩, ⟨(m.upC 22 1 [30, 6, 54] (by decide)), ⟨(m.upC 25 0 [24, 17, 9] (by decide)), (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)), ⟨(m.upC 26 1 [24, 30, 10] (by decide)), (m.upC 26 1 [24, 30, 58] (by decide))⟩⟩, ⟨(m.upC 26 1 [30, 18, 58] (by decide)), ⟨(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)), (m.upC 29 0 [31, 25, 61] (by decide))⟩⟩⟩, ⟨⟨(m.upC 30 0 [31, 26, 62] (by decide)), ⟨(m.lowC 30 1 [28, 26, 22, 14, 62] (by decide)), (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))⟩⟩, ⟨(m.sepC 34 (by decide)), ⟨(m.upC 37 0 [36, 33, 53] (by decide)), (m.upC 37 0 [36, 33, 5] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 38 0 [39, 36, 6] (by decide)), (m.upC 38 1 [34, 46, 6] (by decide))⟩, ⟨(m.upC 38 1 [46, 54, 6] (by decide)), ⟨(m.upC 41 1 [45, 33, 9] (by decide)), (m.upC 46 1 [47, 38, 62] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 46 1 [44, 42, 38, 62, 14] (by decide)), ⟨(m.upC 47 1 [46, 45, 39] (by decide)), (m.upC 47 1 [43, 39, 15] (by decide))⟩⟩, ⟨(m.upC 50 0 [48, 54, 58] (by decide)), ⟨(m.upC 59 1 [58, 57, 43] (by decide)), (m.upC 60 1 [61, 28] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 60 1 [56, 44] (by decide)), ⟨(m.upC 62 1 [60, 58, 30] (by decide)), (m.upC 62 1 [60, 46, 30] (by decide))⟩⟩, ⟨(m.bitC 49 0 0 (by decide)), ⟨(m.bitC 60 0 1 (by decide)), (m.bitC 6 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 6 1 1 (by decide)), ⟨(m.bitC 10 1 1 (by decide)), (m.bitC 12 1 0 (by decide))⟩⟩, ⟨(m.bitC 12 1 1 (by decide)), ⟨(m.bitC 12 1 2 (by decide)), (m.bitC 12 1 3 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 12 1 4 (by decide)), (m.bitC 20 1 3 (by decide))⟩, ⟨(m.bitC 24 1 2 (by decide)), ⟨(m.bitC 30 1 0 (by decide)), (m.bitC 30 1 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 40 1 2 (by decide)), ⟨(m.bitC 46 1 0 (by decide)), (m.bitC 46 1 1 (by decide))⟩⟩, ⟨(m.bitC 46 1 2 (by decide)), ⟨(m.bitC 60 1 4 (by decide)), (m.pairC 8 1 21 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 8 1 22 0 (by decide)), ⟨(m.pairC 8 1 25 0 (by decide)), (m.pairC 8 1 26 0 (by decide))⟩⟩, ⟨(m.pairC 8 1 41 0 (by decide)), ⟨(m.pairC 16 0 21 0 (by decide)), (m.pairC 21 0 22 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 21 0 26 0 (by decide)), ⟨(m.pairC 21 0 28 1 (by decide)), (m.pairC 25 0 28 1 (by decide))⟩⟩, ⟨(m.pairC 25 0 56 1 (by decide)), ⟨(m.pairC 26 0 44 1 (by decide)), (m.pairC 28 1 41 0 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end Packed313Bank.Shared0


namespace Packed313Bank.L0Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed313Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x71e031e868f41478047a1c3d830f010f4107a003c1fddc1fb80fba1bdd05ee01ee877760ddc05dd0cee82770077787b703b740dba1adc0add016ec39b819ba04dd046e006ee1f5c0f5d03ae86d702d76035c1d5d06ae815706577c12b802ba1e5d072e032e869760a5c025d0e2e831701177042e002e87e741f380f3a1b9d82e700e743b3a0d9c059de199c099d00ce87a703a740d3b0d4e054e80a743938193b812702274013a1f1c0f1d81c706c74163a031c1d1df834701474123a011c1e1d070ec0c38343a0a1d010e0e0ee0c1c041d040e800707fb41fdb03f60df682fb407d83bdbc1bd80bda19ed04f600f687bb60eec06ed0d7682bb00bb70e760676813b411d801db0fb607b681db436d816dbe036c1d6d06b6815b065b412db00b60f36839b40cd834db829b009b438da0c6c046d0436c00d83f5a0fad03d60dd6f05d601d6876b41b580b5a19ad826b006b43d5a0eac06adc3558155a02ad0e560656c0958115a00ad0f960796fe072c1b2d059680cb074b41a5b02960496804b43c581c5b818b068b4145a022c1c2d0616c0858105a002d0fe607e6f03e60de682f3407983b9a0dcd817306734139a01cc1ecdc1d980d9a1acd05660166c3998199a04cd04660066f87d303d340e9a1b4c0b4d01a6c3a981a9a054d0ca604a6e014c1e4d0726819306934149b01260e26831340898109bc00983f1a0f8d03c60dc682e36038c1d8d06c681630663704c600c687a341d180d1b0d46054680a343918191bf02460446802343e181e1a070d86c302c34061a1d0c0d0dc0a18121a010d0f060706818361a0c0a0d0106870303037810302034001a1ff40ff503fac37e817ea03f50efa06fae05f419f504fa807d07bd60ef406f50d7a82bd00bd7c39e819ea04f5047a007a87dd60f7407750dba82dd00dd70eba06ba815d432e812ea0175879d039d40cea1a740a75e02741c75063a811d021d400eb0fda07da81ed43768176b80ed076d41b6a05b419b5826d006d43d6a0eb406b5fe1ab40ab5015a872d032d4096b045a005a87cd41e680e6b86cd02cd4066a1d340d35029ac1268026a1e35071a031af0d1a051a808d43868186a0435820d000d43faa0fd407d5c37a817aa03d50eea06eac0ba833aa09d500ea0f6af83b501b5435aa0ad402d50e6ac19a809aa08d5006a0faae0f5407550daa82d500d543aab06aa02aa8655412a802abc3ca81caa06550d2a052a809561c540c55022a8215001570fca07ca81e543728172b01ca0eca836540b28332bf04ca00ca87a541d280d2a1a9582a500a54392a0c940495c1128012a1f15078a038a86c560b1403150e8a8345014578245004543c2a0e1406150d0ac1428042a1c15060a020ae081400150ff283f901f961be40be501f2877903797c0bc833ca09e500f20f7283b9606e41ae5057280b907397067202728239401c83eca0f6581d906d9416ca03641d65e0d6405650cb28259005943ccb073203328699414c804cb87190319408ca0864006587e903e940f4a1ba40ba5fc07483b4a0da502d20cd28269601a41ea5075281a906a9705520152872941948094a08a5802907c941e4a07241b25e0b2403250e92834901494124b00920f12838940c48344b828900894384a0c2404258209000943f8a0fc407c5f0de205e280f143b881b8a05c5867102714038a1ec40ec5c0d88358a0ac501620e628331604c408c5006287d103d1781d106d14168a03441d4506a2c0a88128a01450f220722e06441a4505228091071160c4404450422801107e17e0f8407850dc282e100e143b0b06c202c2866141308030b87a103a140d0a1a840a850142c3908190a048504420042f0f82078281c143608160a03058741034140a0a09040105c3c081c0a06050d020502c0408380a0c0502020402f800107fe41ff207f81bf905fcc07f03bf20df902fc0cfce09f801f90f7c83be01be61af80af9017c873e033e7813e023e401f21f780f7903bcc36f016f203790ebc06bce0578197904bc805e079e60e7806790d3c829e009e7fc38f018f20479043c003c87ee60fb807b90ddc82ee00ee70edc06dc816e43370137201b987ae03ae40d721ab80ab9e02b81cb9065c812e022e401730f9c079c81ce43670167380ce074e41a7205380939804e078e41c7206381a39f051c011c870e4187008720839800e07f641fb207d81bd9c17b007b21dd906ec02ec8676609d801d90f6c83b601b6786b602b6405b21cd80cd9026cc11b001b21f5907ac03ace1b580b5901ac8756035660558195904ac805607967e0e5806590d2c82960096438b3062c022c8216400b03f3383e601e6437320b9803990eccc1b300b32199904cc00ccf0f4c074c81a64353015320299872603264093208980099c3e301e3207190d8c058cc06303a320d19028c048cf8046078641c3206181a19050cc043038320c19020c040ce00181fe907f481fa06fa417d301f40ef4837a40bd033d3c13d003d21ee90774037486ba60ae802e90e74833a013a70474007487da41ed00ed30db405b480da43ad01ad3f815a065a412d201681e690734c0cd034d20a6901340e34e0c6804690434801a07ea41f5303d40dd482ea407503b53c1b500b5219a904d400d487aa60ea806a90d5482aa00aa70e540654812a4115001530f94079481ca436501653e03281d290694814a024a402530f140714818a434501453808a070a41852042808290014c3f901f9207c90de405e4f01e40ee4837240b90339209c9807207b241d9206c81ac9c159005921cc906640264c119001921f4907a403a4fc3690169203490ea406a4815261948094900a487920392703240d2482924049038920c4981120212400921f880f89e07881b8905c480e2076241b1302c40cc48262403103d1383a201a2435120a880289872203224091208880089f0f84078481c243610161203098742034240a1209080109c3c101c1206090d040504c041038120c0902040404f00040ff883fc40fe037e20bf180fc077c41be205f019f1c13e003e21ef107780378c35e015e202f10e780678ff02780478803c43ee01ee2077186dc02dc406e21d700d71c0ae032e2097100b80f38839c606701a710538809c071c7831c011c410e200701fb107d8c0f6037620bb101d80ed8e0db005b10cd8826c006c61eb00eb1035886ac02ac7c056039620cb102580458802c61f300f31039886cc02cc701980e98834c40a6012620131878c038c40c621a300a31e02301c310618810c020c400630fe807e881f4437a017a380f4077441ba205d019d18274007443da20ed006d1f86b402b4405a21cd00cd10268c11a001a21f5107a803a8e1b500b5101a88754035440aa30ca804a8805443ca01ca3c0ca034a20a5101280e288314604500851002887e403e4703c80dc882e4407203b2306c802c88664413200323e1e900e91034886a402a4405230e480648812441120012387c403c440e221b100b110188c3a201a22051104880088f0f08070881844342014220211870403044082208100011c3fc01fc207e10df005f0c07c03bc20de102f00cf0fe09e001e10f7083b801b8435c3057001708738419c009c38238003843ec20f6007610db0c16c006c21d6106b002b0f0cb004b0805843cc01cc2066186980298404c21c600c61c08c010c200610fd007d0c0f4037420ba101d00ed0f836801684334209a001a10f50c1d400d421aa105500150e1ca00ca102508228002843e430790039086c8416400643c3a401a42052104900090878860e2006210d108288008870e10061081084104000430fe007e081f0437801783f01e00ee0837040b80338209c1807007b041d8206c01ac1c158005821cc1066002608230600c01f4107a081d006d0782d000d043a820d40054104a0c02803c820e4103200d20e0a4002410e20831001106084000410fc083e001e07c3700170203810ec006c0816061980098100c087a003a0703400d4082a0405003903064002408220401003e03c1e000e021b0105800180874060d00050104808040078070700030086804140004030e0006008100410000003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xaa90b788326c3d361f6b04f585bec2cb63ee10f4c492a67e520c009c54c7f6c2af6177b1054ce52413c93f298bb5821443f013729853485ec410413b2984008582c161617330ad982ccc119631c904404e4a6170a39b09494c200415da0b190f0c832843d421e2904408dec4136615d50ad9876545f6134299408830743a9628298b9987caa60530ab31014c5bcc12113fc98b99833ca5f930b0b0ad98232a4f93091514d04ef262dda09e30b6182b0c3b06178315704d72661921e0a92e4c7a842c520c310f204c72619421f950bea4fb2613ba1d9c9764c5bb413c63ee10b6182b0c3b061d9d0f01823743b261e990fc387dac10b530c9845982a2a419308b30f054fd262f0e2f49967085b0c4dc20ac29da4c7e245c912b498b0a8cd2615ea15950aea4f5262dda09e30b618cbc41585394984f185cd411da25310fb64f9263aa617ac9724c2ffc2ffe2a491c9887dfa549309e30b9a8e2241a6624311a68857343ed6176b17188592418020b910f4887e045d1216f10fa085d4412360b1b0b8d833ac13d61deb0ebd833ec110e3c889744c2a6c2d360ceb0b75875ec11f617071e44cc2843ed92c898b9a8246c64620b1a9c44c30042ffe17350bbf8c8243ed60a1b0f0d87c6c19361fdb0ba885bc42be21e91052487d043f020d11057585bac188e390104f282714179a08b09904c30042dda09e30bb582e6c11b609db0b7d87e1c720238f1048d8346c1636171b067585bac13d61deb0bed85a6c147608870b788b3842d860ac30f48829243f0209e504988cbc62aa61d9305e28560c69e309030ece493c62aa61d929c78c30042ea21e910524876443f021f410460858442de20a9b0b4d833ac2dd61edb0bed8281c1876170704f28b3846ce12e718b0a82afa6ce316ed04f185cd42d860ac30aa98764c3e060bc50ac18574c2eba1f790ef48281417712fb18b55830726f6308010ea58232c2e6615b3059982c2c11020ca112d8c21a4163139b185ff85ffc6a62177f0fbf8f4c42ea21f890f488d2c43ed6176b0b7d8fb84612134b186008326c772216f11f7087d047e631dfb0fc0877ac2bd527318fc38311c3ed616eb19688ee427a631e1b16688fb426a631f891c98494c63aa639a09c98c90c43ed61f871c80820b469a12e318f898a484160e1f070b248c8c619d609eb0ebd833ec686317ad0fb6490c618021735050d8786c3e360c9b0fed85d442de215f10f48829243e8215cd068887e0411620aeb04e285bac5a2121d18ae6822c27da31e1b068d8db463ed616eb0b7d8296c52a132d184fd8fb8245a3082d0ef84f3463aa61f6c9668cd284720134d18af88c7842d3538d18f4887e0251a30bf10599832cc2e660ab3051585bcc191a16ad04844cd46180217350b4c87a642d861f0304548f44252a33ee10b4c8a1043d313e519270823ea5ca31f890af84d9463c360d1b0fb585bac2ed616fb052d8b146180216ed0b4c87a642dd20ae90ece87aa43f012f9184e882bc26f2308a113c8c56c419e13b91860085cd414361e1b042d87f6c2ea216990f4c82924428208c10575834442dd61f5916884ea462d3221410f4c4ca4615660caa9148c5bb43e320d3d0b60875743b3938918fb58326a51230b2504f24c246180217510f4887e043e8208c10b7887a643d3609eb0b2d4f44612421f809688c311c720209e49288c2ffc42220ab90f5c8253a42230bff0fff8285c2d721d669308c2bb43dc61f3304d9822cc2b66092b0b55879343b860c1c9408c200415da15d50eea856f43d420ca113504ef863e66088095f0c5a2c67c317330b0548f863f6a15d504e5822cc169525e18fe68e786146a29e18b5d8c7862dd608fb15604fb862dda0a7d0ebe876724dc316ed18708278a55c31d931970c780c3b3922e18ec985f4c13c92ce19ab085bb269c317330f15493862dd6169a9c70c294c2eba1f029870ced843b3a0b3d0ac187d8c14a61d929db0c5bb413c6175d0f0187d8c5ac315d30ec94d58612fa39c092b0c2cf43b3939618b9e8348416a93161860085bb4158616350b9e834843f020b5510d0823aa44c31e1b0f1d8b18648c217509a30c34843c692461860085bb42e6a0cc104ca8fe863eba1d5d0b614de86126a1e350fae85cf43b3933a18b7582baa47431d870b75823ea5b43095305298c684109939a18ae685eb253430ca104404c68619d60c7a90d0c33ac16753ea1866182b0c2aba1f029350c2204183a2aa184d9856cc2d5522a18acc85962794309e31e608d88269431f6b0fc34928613c61735058985eb2614316ed04f185cd42f5a0b1304a985b0c1986163d1e9048c863cd208809e90c581c3b220a429a90c2fc42c3e1fbf04844a4862dda09e305fe85ff419852e218416823b26c4317350abd85eb274430bf105ff8347c14fe09089e10c56b47d812c2184168ab0268430c010ad0831843f012821867685b0c15863fc184a982f4c3b2537c1858885dd24f830a290f2c4ef062dd60a5a95e0c2fc419de1f9f04844f7062b9617330ea54d7062b2a157492e0c254c3b2539c1843e87672538309b304404c70613c61f871f60c55b43b252ec185f887ffc19ce0be704844ab062c9208ec9960c78543b2a34c09e60c7dac3f0e1d929a60c2fc415da3f41048485efc3cfe0c1c9fa0c2bb4143e171f060e49d0617e21f1f04bf8242266830bf10f6f87bbc12112d4185f8857bc147e09089ca0c5bb42afa0c7d0ece48506180217510490823043f012641860085bb43c36159b068385d442d8608c1046e833643b512841860085bb42ed616fb12c087e0411821ea90ba8876742e361f3d0ef58221c1585258184908300273030c010b7682ba42dd21f810ece8da062bd61deb0efd4ea0618021fdb051d87dac13d6176b058d85d44132228818b0887e026103080105f882ffc1a3e1d5f053f8ec06110209091980c32cc46030ab30b794f40617e217ff040f876fc1211390184f182ffc2ffe22010bbf87dfc19fe0c1f05df820cc14661d929100c278c17fe0c330b19834cc3bfe0b1f0b3f85bfc3b25) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1ffd04818340c3b3a1d9304ee85d4c183a0d130f14878542c46095c991ac2bb4166609b30b99856cc3a9616ab141ac20d43faa1e150eca830725fab160b058585ccc2b660b3304658945247ab2855040085ffc6caa3e951a1082d842ed60aeb0af58577c3ed616eb0ef58756c17b60d070aad8311c3bf6390116aa85b3c7fca160b058582e442e6615b30f1f82ccc11960af51b0a4f556122a083496aac764417322ce10b768278c7a9216c31a6c8340c57d136559f4a8d0842ed60aeb0af587dac2dd61deb06838311c3bf63194942ac200414023e950bff8d08416c2176b0aef87dac3c360a51045285ffc4d2a1d910b17834e46f6131959c808df12432b0a2506894fa563f0a2eb8974ac22941a7225b0934ac5ffc2ea20b6105c88b452452b16110ba84f256114a27e50462857443a920af105b985dcc11e61733045987acc1666098b0f9585e2c1a162614968ac78fc718a15de928ac20042ffe0cf50afa85fd43c7e38390aef4d85660720834930ac200415da2c1513d282204654a0c1c960ac2bb4734a0c1d0f14834643f720a690adc4ff96114a0b39041485c624fcb0801057688714664a3da518328280473ca39a5060e4e796100208a5057687b8c17fe17ff0fff878a42e320d19063285a943b4a0a690ae082f043f820cf105b985dcc3ee608f30b99822cc15661eb3067982fcc13160a6b053985e2c13960b2b0be587d2c7a0217890adc8284410f20923052e879742c4617d50689826b42cda16f50fda4c19610020aed13d283074654a21a493d2c22942ffe1e290b8c834e463493da585f8822941956382514924e6962ffe29a590128c6963b22162e90d2c220419660ab30b7987a247a013aa58aa487ac419e132a58452858a417a21719068c831943b4a1669057882dcc2ee62f258b99822cc1316178b1592c56e43f71332584528582c1a1629c50b9987acc17a23e449492c2004114a1f2b065585aac2e660ab30ad982dcc2de609b31e80822042a920bd105784e0964f8a0ab30aa4880a2404b08a5069c831a4163137c5967082b0a4f8b1f2b065585ccc15660b730b79833c415623d0092e2c58a43c5226a094e2c20045b0a08a490e2c229416720829146285c642c160d0b0b9987acc19e608f315424d3163e8a082905ac4e31615ea2c189462c22943e8a0b3904148e9125e8b0801045085a8411013b4584f18e2643f061d9291a2cde842dd93d45845282f44122a08350ea587d2c2e661eb31f22c33cc11e63d011322c552415e13a458400822942e32160b0f058342c2e6608b30f5982ccc19e6098b0bc5823cc11023d0105e8855243f720b710b58856e25b0b160b068585ccc3d660b330679823cc75093e85860687e325d0b0c0105d0859843f013a8584408aa167a023285855888a162a920cf09e42c5dcc1166178a9a42c30043b420a610fc04a2162ed60aeb0af587dac2dd61deb04c38311c3bf62f489982c278c720a172d05ab833b43f0a22049c82ca81418020ad10b6885b5c4c0a1f8504f849816757209e29d02c754c3b252a058fc28dfe2640b0b310ef8488161802177b047d833ec3ed616eb04f585dac2d360b1b1a108a6e26ff32d390476833b447f23421175c48fe613c6176b057587dac2dd61fdb06838311c5242156d0f248764c4df31d5304f24ebe618023379056885b443e1208890b6b87e1413e20c9b0b4d8266c3ed616eb0ef585bec3f0e17071fa44cde613c628791a1085dac15d615eb0fb585bac3bd61fdb0bbd8341c130e0c470efd823b452421f2d0fc28bd2468f309e30f228251413c9287985848300413c61f85175c85cb419da177b047d833ec3ed616eb04f585dac2d360b1b14dcc77c42be217510fa08dae25d7339291da44dae63c421f80935cc758452d13ab9864d85a6c3ed616eb0fc3823ec2e0e282104764e2e62dda17351fd087a52417316ed0b9a833b43ef60ceb049d831ec2f1a0b8d066e87a525a73177b0fb585dac68421f89178c4c4e618021fa104b087e025c731f45059c820a42e32160b0f0585ccc1166170b0545890e62b321e589c1cc20d458323039848a8220240731e15060e4ff66180209e30bff87ffc16c21fa104b082b9c3fce0c170f0b87e042ed60aeb0af587dac2dd61deb0bbd8341c188e1dfb0476833b47282156d122c4d3662dda09030b6182d743db130d984108ae642c153f59857682ccc136617330ad98582c2d561e191eacc78a418392d598b34828f26ab323010655495662dda08710624823b42ef608fb067d87dac2dd609eb069d85bec3f0e16bb0f838e16268b30d210fc0491664b8216c29c2cc78d415863bc916f44816614d20ca105ca8b06410421d4b15ccc5ccc2f653399842a83072473308010576829a42cd226a092ccc5ccc166539998b058782c2e6608b30b8582a2c454136998ff0879024d333dc10bba4ea6617e216291d8c87a843fc20d191a4cc242449333fc90b054e2662dda0ac30b6182e0c65c13f198ad68764a5e3316490f488c7a24e3339410f1a4ec662c5209150f508346453d21e40968cc22cc17653519859987ccc19661733045982acc2c161e8b0f85878642fb2082904cc4c86611022219848a87a8410692c1986508d066172a1fd4920cc200415ea159519a489f243fa93fe98b75827ea5fd30ac30b6189fa61a06090315f4c764c67d315830ece48fa63f521fc5061c4b7a62e7a0b549af4ccf843f1525e98f2085c6453d320c905d94c7a6180208ed0bbd823ec19f61f6b0b75827ac2ed6169b058d87e043de21f410ba84e3a62b5a31c09474c33cc121130e98fbd823ec19f60ceb0b75827ac127616bb058d87c1c58c2093496b4c2d542e7a0ac292b4c7dac2ed5396984188323252d309e30fff87914128a0c9f05738263c170a2a6984f28c9a63fb636d1061d4f1a612d20bf89634c5c1c778216989234c9ea43ed61fdb0abd85dec5f513fa99f708ef225f530a4904b6882a24f5316fb0fc38fb8467530a4904b68ef24160e1f070675827ac3af60a3b067d882a27d533ee116284baa61262) (ReplayFast.packedGroup 6 0x16cf0f448280c7a020c110fda4a98e3dc639c314fe8bf54646a17b9128a8752c16961733045987cac14d615730b1587aac1a2629a304a18b3843df60ceb0f238e68e2c921fd294d1c2bb42ffe2923145183074694616cf04e282794187616eb0f3d8761c535934a3845282ce4145217189451c5bb42ffe173504ee880943b3a162f0b7d87e0c3ed61fdb06038341c13ca08c304e287c0a52470aed0b7685ffc2e6a0a7105e685654157e1615055689f0c183a09dd1012876742c5e16fb0fc187dac71da0c0706838990a4f87080105f88200c144623e104ae8323418820c8905184e70e15da17ff0f5e856f4137a0c1d0f9585ccc16e634c304d78c6f4136e2cc385e68b50a698716ed11a187d8c130e1d870fb585bac2df60c3b0ece827942b0609c51ca148d0e2ffe1ea316a1c2afc6a8716150aca89bf2728717350ac38761c19d616eb050385c1c4c871f0304614e90e114a0aed0b7685ffc143a0b9d04be8900c136e088504d088e0c135e34ed04de830743e5631bd0b9982dca470708a5057685ffc2d461f6304c38761c3ed616eb05cd8276c187609e50ba2827142d9e1e89059c8a20c183a09bd17ea8a69251070801045287b8c3e560cab0b5585ccc156615b305b98322c2de61f0b0b35826cc7a020d130ea48304414060cf1057885564196209d10acc8281411020bd90f60877a2480717ff05e685654157e1615137e826f47fda1d4b0b9982ccc5dfa29fd0b518ebf43ec6342112b48261a53fb08a50bff826bc2e0a34ec977ec20043d4229a0937ecd0a415d93afd8b5187d8c130e1d870bc387dac2dd61deb04ed830ec133609e50638830143cf216f093bec229415da17ff06828d7743d7a15bd04de830743e5608ab065582aac2d561733045982acc3d6615b305b98752c125616f30615826cc5f7a09b71b5e82f342b2a3d3c97dec2fc4114a09a111de824242d62228491dec2004114a1d49067882bc4136209d104404c6f6114a3da50ea48574415e136bd8fc28b8f45a7a1f6b0bb585bec68423f3d1a5ec5bb41336274d0ef585d74417b17870b714fcf6180217ff0ef8857c410e21f810aca834c47a7b2e7114084b4f62dda09e306838261c15c616e30ae985d7411852e3d9f6687c94647a34211e8e8a0f2647b16ed0bb5857ac3ed61deb04c3877ec4599283d8af88847419621f6b06438261c15c616e30ad18268c141a159516eec20343a9935dd8400822942ffe316d04db89fb42e421ea106508220416661f33065985acc13661733045982acc3d6615b30b058752c3d16084b0f858762c2d561f851ff68d674135e3c5d152e85f142e4a162f069c87ea43c323f59041482a0c13321fd8952ec84743ed6225d864d8b94278bb0c01057685ffc173a097d060e876542baa1615055f82a8c2dc609870bc387dac3bd6176b04cd8e7d26b3b0aed0bff85ee41372249d05ce85a8c12fa0c1d0b71876542f0e15d50ef58585413363205055f492762ffe3d1d0be285c942c5e1fa90f7c832c42be20c9b1f668cc763ed616fb16704f4762e6a3cad108e87dac180e361d0f8188f32423b16ed0b7d8cfa44439361d86008326c3be215f104988dae2443b16ed0b7d8591c59c21d9d1f6687e8c2be20c490fe94ffb62ffe0bcd17388cd224fdb17ff17ea8dab4435a16cf0b1785c943f061f851a768271413ca1fdb051d87dac13d616fb0f838b38411860903121682f3471d934ed8bff8fad4135d38ed860085cd4138a09e50fed820ec3ed60ceb0bb585fac127634210b4a826443f02161104d4824c42d81316d8b7685ffc14e209a117ea8dab42d9e3ead0ec282714435a162f0b9287e0c13ca1fdb061d828ec3ed616eb04f585bec3cf61d870f838b384118609031216876743f4629ad8fb187a8c145921ad96ba822927d5b17ff1e4a826ba6d5b08a5059c85c6416320a29061488e62795b09c512164b2b613ca2b351a66492b63fb60c3b051d8c2b63ed616eb04f585bec3f0e272d8ec387c1c5e912b2d84c887e02665b098d0bb148cb62dd609fb16704b4b6646a08809a96cc4b43ed6177b0ab6823b2625b16ed0b7d8591c63821d9d0ac18e8b63f461fd29516c7f6c2c761f6b0ef58c70415f608ec9216c5bb43b0a09e50fed830ec3ed616eb0b7d8d3343f461d9c95e6c2acc196533cd855187672479b176b0af587dac3bd60d0704c3877ec689931cd846187e0c17313ecd8b768326c13361f6b0ef585bec2f0e22cd8ece87e8c15c52ccd8fb585bea699b09fb0ec38b38415c528cd8ef8857c410e21f810466834c4157d274d8b4d8266c2dd61deb0b8385e1c68992d4d8b838d5362dd61d8692a6c5bb419360d0704c38b94468420aeb0af585bac3bd60c470efd8d13412063ec918264d13613c62ce105718a1362ba608c29826c2004114a0aed0bff8b6d43b22162f069c8ba544b8a17189ec6c5ffc159a09b714c6895d45769298d84f18bfd43b261dc506818c23459c216fb0efd87dac3bd60c9b0fed857ac13ca34210424857c2611b0c010b76898343ed6176b0b7d8ebd468421d9d0b0887e0410e215f10b4d8266c2dd61deb0b8385e1c11860b3d0571498363e360c9b0acd8756c1a0e09871f7a85b0c2dc61dd90451858443aa208b10ef84bfd6180217ff0fc38311c3ed616eb064d82bac119a3421055f8e7d63be215f10698821c43f013ef5860082ea416820ac10ef84ebd613c617ff04ad85bec3f0e2ce10ec98340c41ea16e304518aed241eb15870ec3833ac2dd60b5b0b838576411860a3905cc4f5d6130e16e296bac34e43f520b1892bac5bb413c60a1d0481825f4154616e304c38761c3ed616eb0b0387e1c2e0e1d930b618230c60ea15f505214c1d63b8a1f230b718761c2dd60c3b14484eed61a621f8095dac2334157d33b58b14824546d313db5971c822925b6b160b0f0585ccc11661f2b053587aac66693eb58bff8f254136e1f4911ea833d42bea17f50f1f8577c5faa3235128a8c694114a0d390b8c858a46f6137358b78827942d362b358b75830ea666b0aed0b7687b8c13c6))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbff0bff87dfc720e16ed04f185cd43cfa1d9d0b7d87dac3fb60c0705818554c427539078b9a8e4042c661f87058187dac180d36079afd87dac2ed616fb0fc38e404500e2c0785ff85ffc2efe3ee10fbf4a01e2dda32db1003c30042dda09e305ff85ff42dfe1ff506618221c3bd6171b129d4d7ee17fe17ff050d8786c17b61fdb0bbd8341c45f616ff0bbf834cc3fea2920917dc2ffc2ffe0b090b8487a2441f62a7b187dc23f43efd20fb8b768278c155227b3047582bac2bd60a490b24833ac2dd61deb0f238311c3bf639010ece827942c7a1e3d0ae287f4c3b252a7b845285bb417fe313b0fa689cec12ca25db0ba887e2417220cf50ffa82fd4167e1da70f6b8243c3abe0baf0bef879f4105a09cd04b187674176e1ebf0f7d87c142b2a16150675857542bb61d4b0fa5828142e661eb305b782ccc19e608f317a288ef47441273b86008a4ec188e16eb05758292413ca0b6d129dc5d44118238d0949dce4044275313b9b1d8f8ea42770a4904f24f8ee1492093304f24d8ee180216ed04f185d9412ca1e910b2485db43aa60bc5045487e0411d60aeb0af5833ac2dd61deb0f238311c3bf61d930ece858f43c7a1fd292edc30042e6a08c10fac8344243b71f2b0b5585ccc2b661d4b04d988b6a55b70c0d0ec64cb6e3cfa1d9c916dc200411022f451eaa4d36e3d660c4a926dc5ffc65561785198d826bc11fa35730b678b56c690a176b118587dac2d523bb296adc2bb45be60b9d0b548cecc3d3209e5042d8316c14b6165b0ba287dac19d616eb04f585dac2c8e17eb05fd85c1c170e1e8913d98210458160c1d0eca85bb413c617ff0b28859243b22162f05418ea6c2ba61e431b4d833743ec5369b8b60875e43db93a9b840085bb42ffe08c30fe987d742b4616c10b9882afc2c2a15d50ea585ccc166609ab0440875a41479331b8bdc823f442353d1b8600859443d221d910fc082e64115209d8908dc22942ffe341b0f82826dc3ac22c1b18b58a8ac68d609e4960dcb12c7915341b8b7685ffc69d62a2b162585c843ac2348504db823ac3dd615eb0675827ac3bd615db0f2382b6c3bf61db90ece8560c3f461fd306248301412de15951ed587f5479d708f30f5987d2a69d73c8b18b58279412a216ed04f18f5ac3ed6085b06838261c3d3208dd056e8b1aa7ad7176b1715830043d32169914b5c7aa47a21316b8b768278c18760a3b19d985bac13d608dd056e8761c3e0e2c6b942687d8a68d72e2b0f4c85a643d522fab0fb58feae17b60bc497d5c30042ed63d1093d5c76642c713bab9d45823643ed60d0704614f6ae10020bf104528c8d4477a3d45044082e5413621fd506788752c2a922aab8b998a3a265571ebd0bc285ffc5a1609af1f658a8ac12a220aa9855c7acc11e520ab979587dac76152f2b860085dac62561ea90fc08b4ac13ca252b061d4b4ae5c56292b0600494ae2dd60a5b1495c24842d31312b99d987a6413ca2e2b862d833ac2fb60bc49d15c76c417f12a2b86548240c67961e99042d8316c14b61f6b067585bac12b60b5b0b838230c3f060b990b288276267971d511a4285dac15d61f6b0b758756c1a0e155b18e6827627d9708a50b7685ffc79162c4b0b9087584690a0a6104db85dac2bd61f050fb5877ac10b61fdb0683877ec13ca1d9d04ee8560c11861e89046c832647302096f0aca8b0cc3c2a1dd50ea587d2c2e661eb30599833cc11e623bd1e804b12e180216ed18c587dac10b61fdb068387a642d3209e504548e60411b208c30fc18560c12421d9d0bf487bec53170ceb0bcd4c62e2dda16fb0b23876742b0616491d164ea2e11b208a904618b3cc58d13c8b8b76883cc461634850b4c8ec2c3ed616fb0b23876742b060cbd1cd14ec2e17b61fdb1985c2f1413c9230b8b7685cd463652d0b8b7685cd46ae6220b1a428f2cc2ed615eb0fb5877ac180e0d070efd8a5cc5565220b96f98a5cc79652c0b845287b8c3e560cab0b9982acc3fe60c8b0b7987c2c2cd60b291e808344c18220a0319194b7ce180216ed0b9a883cc3d32169905548b3cc3ed60c07068387c0c118615830ece824847e612cf3860085bb42ed616fb0fc087ba43b3920f38b7685cd410b60c5b052d87dac19d616eb0b7d8281c2e0e2ab29ab9c27143e5233b304f24a5ce2d5216a31dd987dac2ed608db1a4287a6418b6165b0675827ac3db6097b05c387d8c10c60bb90fbc89ecc2e620931051649ece71a20c009dd9c216c12a21e9899d9c7f6c18761f6b0b7585dac14b634850f4c4a6ce19620a0498d9c5dac2bd61f6b0ef58301c1a0e1dfb1559c7c0c3b3a158304614f2ce4e6616a3169e85aa42dc61f6b05c385dac13d634850b2d87a624e6716ed12168c8f4795a34851f1985b8c15c615790fd187a643b3a2ccd042d4f8ce2dda09871ca187dac2b0616fb0ece4c8ce16b21d59049c8566258670aed05ff83074177a1f2b0b99876aa406708a5057685bb43dc617ff0ff489df412de0d251e098914c3d7a15bd04de830743d0a0863165687cac195616ab057185d142e660ab30ad98261c2f0e0b7306458752c2de6166b04d987dac3bd60d13177e85dac13363a531a6182714143a16cf0f4482ce414063d01060882d641432238316294e94e114a17ff04d785c14637a2c5384db8d0847e7924538bff8de4c3c0a0c850b428d3b4134209b69bc9c5ffc4326172104d08bbf4136e0b3304d985ccc2b661d4b0b558f17454b9219384008229415da1ee30bff8c8d453fa25150ea582d2c2e6608b3067985c2c2d161f2b053582a2c1a260863165685d14138a16cf059c8280c3d123d01060882d642ab20a29061485664183a08811bd8831a415061f110552830e2782717ff0f428218c74862de304d08bbf4136e0b3305e685ccc2b2a0abf0ea5858547fda09bd14084b78e114a0aed0b7687b8c2ffe2a63044285c14136e09af05e685654157e16150eea8752c169617330459833cc3e560a6b0ab98272c2c561eab068982ab46ac61d9d04ee830742b7a27c29ab1c5ffc2df61f6b0fed82794138a) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8a50b7687ffc3b3a305f0f3382684110a323514f38752c16961f4b046585ccc11661eb30ad9833cc3e56080b04e5823cc161609091d878d4dc3a9208e70592833c413d20c6314d94c17e13c63a9f108e8764c5b3e1d870b758ae7e187608fb04f28754c2ed92d9f8b768278c15c616e3059e8794c14a609e50461828ec13d61f069d4fc278c10921f250af88764c2d36099b0b75877ac11f617870bb68fc7e2ca616e2978fc2fc4114a1fff04e6820b43bce1e670aca85854134208850aea8752c3e9617330f59833cc11e6261f848487524543f1dd105784c87e10020bf1045287ffc11fa39cf0f3388bbc139a1de70aca858542baa1d4b05a587d2c2e6608b30f5982ccc19e61df304798bd14121216ad0ea487744661e0af104408569465df1fe10b4448bbe2dda09e317d78261c3b0e0b870fb585bac13d6176b0b7d8581c187608fb0b838596c3d321699133785db46cde1d9d167987cf4115208c304a98e50a6cdf296b0600499be180216ed04f1855b43c9231c104f28554c11861f3d0ece8290c3d5208e90fc04bebe13c60ae30b718b2bc2ada1e491f578bf3c10b60a5b0fb585bac63820c3b0f29827927d5f09e30b7d827ec3ed616eb0fed8311c13ca1e530ec94b2be2dda09e31f1787dac10b61fdb0bbd8301c1a0e1e9917e785db415ba09fb0b2985bac188e1d930f928574c13ca3bab12638230a7c5f09e30b9a85bec3f0e2fcf062d8296c19d616eb0ebd823ec2eda16530ec985eb43e4a0aa318964bf3e2dda1e99186785a62779f16ed064d87a6c13361f6b04f5877ac2df63cce9ce7c5bb4105a368f1d2787dac2ed616fb1fa787a6c133609eb0ef58f33e2cb617870f4c85a6415c616e31867c32f415ba1d9c9fa7c300413c617350af8877c4109208710fc0834c415821e99062d8296c19d616eb0ebd830ec11f609e51f2485db2749f16ed04f18326c10b6177b06438261c3be21e990bb685b8c2b1a0add0b2982de41345278f8b768326c13361f6b0ef585bec2f0e1d9d055185b8a731f1f330b59822cc3d66092b06158b7726d1f09e30624879242be20c9b0b4d8266c3ed616eb0ef58c7041876178704f28794c2dc52f0f8bbd823ec615a0cfa9d87c2294160a23bc9987c7ffc139a1de70ad8877442ee1250f8400822943fea2eb9132b8764472ee0c3714eb8323c10ca15a50aca8903c64ce0a0110ed4903e10020bf1057687b8c4dae33490ea582d2c3e961733045987acc166617b306798572c3f961e2b0535877cc139608f317a28242476ee08810f88856c42ee208210544832243ba21d690fda82034183a08030ea68253415a60d129dbbc7b8c3fc209d10b4487ab41a26168304368df0272ef080105f88229415da1ee3101b8752c16961f4b046585ccc11661eb30ad982ccc19e6170b0b4587cac14d60bb304058272c11e60b0b177e824246a6e1fa50552822142c6e2f370440824543fc238b7060e824a43c820a890fda8200c18060d1304cc85a0c162208389c5bc2a0c18d21fd9048c830a413312f378576821a43e2209190bec830e413320a830514830726a6f080105f882294786e1637109bc752419e20af104e88574415120c89044082f0440ad3c3784008229415da2e951012834e467ce0880901bc200415da16ed110c8b06464ce0881191a8268466921e150b0a8307459ae0ab694ebc30dc6eae3de7193389b5c669136d78b758d3324daf0aed0b76878542c2a0c1d0fc78b35e13ba09cd17238b3843b3a0aa30b718fd5e63c21d8697abc23ec11d93757840082fc4114a1d4b0fa585ccc3d660b330679823cc5e8a09090ea4833c415e209d11b2bc56c411012657847e89cc477221f6b0b7d8a54414b6165b0b75827ac2e0e0b8717a44815e114a0aed058c83464167217290f0a859743f69239785f887b8c3ffe1e2d049682cb410120be70ffa8bae42d6e26170ea582d2c2e6608b306798572c3e5609cb188b8e25e3c360d1b0b8d87dac2dd61deb0b7d87e1c3b0e088717a44cc5e100208a505ca855d42b8209c1058c8319419e131178ba882c442fc215751960856d24c2f3de71af382ccc3e6632350b99822cc13421ecb0ee58213c7da21751058885f842aea08d50ada4ef9e2be23e5104764cf9e2e320929060e4f79e122a16a1041a4d79e10022f451a0c8220253cf2c19116d4c79e3ed609eb0bb585bec2cb63ea89373cc8d4106a09151ab34cb9e119637b10ad987a8416160b189273c32a459e538e78fc887e0251cf16ed04f18574c167a0a4297b3c30043f0217e914c5823aa56cf08010500830a445b62fc90b8c4d59e100237b1160c8220252cf0c0106838221c3ed61deb0bb585c6c2ea21e9114404c99e10021f2b0b5585ccc2b661d4b04d98220458320b951623830da5f4f3cd104f24de9e3cfa2b470b7d87bec13f615fb0fb5833ac2dd609eb042d87f6c2ef6179b0aed8781c3c8e0c47056d8b09c113132a790ed83072454f0bff0bff823f4163e167f0b7f87dfc4b8e09f51d938ad1a5e4f09e30ec98c7043fa53b278b7685bec3df609fb0afd87dac19d616eb04f58216c3fb6177b0bcd8576c3c0e1e47062382b6c11323901069e8b09e3b220c431c134909e2ada35c69c13c278c3f121e910524859242fd209e51ae38764c3aa615c50bb6876e412c60c049ae3c218c3fa525c78b768278c2e6a34470ece85bec13f62e470fb585bac3fb6157b0bbd8311c72022d469a63c314c1a2524c784f185cd42aa61f029863c2e441a7d20c78b9a8f46c3b8a0b029ba3c5eb42ed9274785ff85ffc61f52b4785ff8f51c11fa16fe9ea3ccb6c2dd92d4785248592413ca39478fb68a51e3aa6314784e685eb2428f2f451a0c88b6a5c8f16fb04fd87dac2dd6177b06238e40455813c47991982292588f2f450fea4d11e2dda09e30b1e878f41a7a0899042d8296c3ed616eb0fc38591c187608fb1c80829242c9209e50fb687f4c7409318784f185cb43e5a1f6c9743c2ffc3fea0bf50bef4ea1e2dda09e30f8c8d81c17fa08fd14434d21e3b2a0a83134c85752510f) (ReplayFast.packedGroup 6 0xac30661829f43afa0ad9046c85b041132398117b355d4613c617350ff4826849aa21f6b0fed855ec2ef609e50fb68754c98a217acb6a8c31442ecd4d51860087ffc18a2176737488239c49520c810fc493642e2a36a912a48834cc3fea1eb9175c8592417220cb7232893242cca37d910fb65194613424c512a28569463b22082eb528c7e545d2a08690ad88c362c4a30a630ac18bc9af8a3080105768eca4a7214c5184e69d1465e1e08ecaa28c2004180208a50576830fc2c2a1d911787820bc3eda0d39052487a44932217513ec887dac2ed61f810420858446f623b29046794e46639220251a5189a82fb2309e30fed89be46c414d918b7682e6c11b609db0edc87fe4180a0cbd0ef45264613c60b1b1644827ac14760cfb17d357a4613426e9190d693a462c160d0b0b9987acc16660cf304798bef2d52354910452834cc3fea1eb9175c9d244110a0b912648c995c2f1d749185c8832daa9230bff3248c2e44167d449185ff87ffc10ea0af524c0829fc142e09332048c229417fe63e133f09d84410ca15a525f089444129e0bf1045282ffc139a082d0f5f82edc2b2a1615058287c142baa0b6f05d78752c169609250b99822cc6ae60cf30ef98273c12120c113708c5ab43ba21688bb08c2fc4114a0bff04e6820b43d7e0bb70aca858542baa1d4b0fa585ccc3d660b330679823cc5e8a261eb208c7a642d3216a905548e602d0231fdb19d987dac1552176b13d9500463f0e0c470fb585bac10b60aeb04fd8b142cfc30bff25f08944481c2094eb5f0c21b413a54be185ff88f7ca7c3082d05db58f869942164904528278c17fe58612fb082594164a08490f9282494125e0b6f20708253c47be0d05069c87ea4176e32e70af889b9c19360a9b0b4d8bbf43ed60ceb0b7582ccc11b61f870f6d823ec2e660bb90ec985db42c1615ad0b29878643d7e1fc90b0a85de452520baea070c5df4750e22a6afb0c2ffcb6c20bb711ef8253c2efa3a870bbe8de9ab6c32eb90fc492d86180216ed0b9a857c419360a9b0b4d87a6c3ed60ceb0b75827ac2ed60bbb0b7d8581c3f0e16470bf585f6c18f61d7b061d823ecd942165b0403827942eda17ad0f48876442ca21f81069891184a8c22f270f1e82bf43cc60a951f42551862dda163d062151186d2422291044c56186114a0bff0f1c894442e7223df049782edcaf420d0505b7831c4b54157a1857682ffcdb421f6b064d857c419620c7105b7856543f5232e72f5089062db430c01057682ffc2ed615952d50832c418e2087105b787e043f52084119738d59cbd43334904d9878542c2a15b31cc785aac2f460c1cad50c57c42d3615510b758bd5aa5431f6b04f585dac2df6165b16285b286573e09e2a650c2ffc9f820bb711ef89444129e164905249dc8291431f87062387dac2dd6085b04c3827ec15c62fcf0b715dc86180209e338908261c2b0e1d8705c387dac19d616eb04f585dac2fb60c3b047d8596c13ca176d0f4c8754c3d221f813490c2aa411520bc4b890c5bb413c61735057185b8cbe825c210fb585bec3f0e2fcf0ec98316c14b61fa3067585bac3b3a1d7b047d82a8c6e8d5c218b768216c3ab60bdb0fed8301c77221e9917e78279415ba157904fd8fabc178a16eb191e8556c418d4fc1845285bb417fe5ec106248da3c2be21e39128885ce41936099b049787dac3bd616fb18e085e1c15c616e30f918328c11461d9d05d787afc18c617050b0a8fbfc16dd5ec185f885bb413c60bff29a09ed0415c616e306118e1fc677e1f6b0b7d87e1cbe821d930fd187674154616a30f5f82ebc2c2a33490ea582d2c2e6608b30679858ac121216ad1cb457d0613c616530f2985db413ca0afb0ef5858eaf68309870fb585dac3f0e3a9f131f54d06180208a505ff878e42aca25110b9c824bccc8209870bc387dac3bd6176b04cd857c43be20871063887e0416de08410698834146f627580b320c229413c60bff057185b8c18467f810b298328c1146176d05d787afc3ef608fb0b828585419d616eb044d85a6c3be21ed104588a34410823566bfc0c22942dda09e305ff956043ed616fb0b0387e1c2c8e28e70ec98d71c3f460b6f0ece834143f520aa319739d60656921ebeaac0c5cd41936157b0bbd877c46d7e176ca4c0c278c3ffe173506998d3fc3c721565128887ae43e720be70bb38bc7c47be1e671b7f9e004c9021f6b064d855ec2ef609870ef885db42dc616531b5f59206180209e30b9a85dac2df61f8736808764c423a73010ac38761c2f0e0ceb0b75877ac3af608fb04cd85db42be22bdf0ef85cc06114a1fff057185b8c10c60aa336005b4062dda45010b719c8043e461d9ca280c3004114a1fff0ec385e1c2dd61deb047d8266c2eda15f10ad6821c418e21de70fc08239c2c2a084106828dec466917201845287ffc15c616e306318228cd80308e70ef3834143f52161519738cd22f00308a50b7687ffc189215f1064d8266c3ed61deb0b7d8c7042f0e0ae30b7187c8c194608a30ece87d9c3bce0c630b828585411ce3eff99a487ea465cd36ff8ba18b3842df61f6b197fc326c2ef63cff8af88312411d934ff86008278c3ffe173511cb8943c643e1d67178f88f7c3cce347f167085bec3bf61f6b0ef58326c3fb6157b0bbd857ac2be21df106248212410e2176d04f287e043aa60d310bd64d1fe6d1e3fbf1c3fc2124753e15f11c4887e1a7f7f26bf19df87dac13b616fb0fc38e37a677f09e30b9a8326c3fb6157b0bbd8261c3be209e50bb685b8c3ca636bf8ac685eb24d7f09e30b9a8fcfc3ed61fdb0abd85dec130e09e50bb685b8c3ca60aa30bd64fcfe2dda09e30b9a85dac2df61f87131f85b8c3e460aa30bae8764c727f344d058387c1c19d609eb0ebd833ec6e8d263f86008278c2e6a15870ec385e1c19d616eb0ef5875ec187608fb04cd827942eda15f10ef88754c57bf08711dda85eb247bf080105f88229413420885191a8a79c3a960b4b0fa58232c2e6608b30f59856cc19e6080b04e5823cc1616213704844e37e17e2)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2d4d0b715706610020c0104f187ffc2e6a1feb064d87f6c2af609f104f287b441a821d53047085eb43d820b3104408ced43ecd57e99a1085dac3ed616491c5456fa617e20bff0fff82edc3cce0cb7057a8c8d4e9923485061b9a024483155e98fff87814d7e20af50fc28799c92121e850fc2824dcc8127ee98452834e43f5232e713735dba63ffe0a713914963a4e1d21e052e748579c3b22082f224497a443d0a166eae74c7ffc17220c513f7885d9cbd221e8504735e3a63ed61feaac74c2ffc3ffe0d3335145c3a6f4521649045287ffcecd2156505b2894443d721f390b5c822142bce17672f488239c180209e30b9a830843f120ae10ff58206c18361f6b067585bac49524d910f6d875ec11f60d4105a0823e411da1f6d0b2985a342f5976698fff82924f4d230c7060b5e9a6180208a504f187ffc18421f893e5482e4418a2176735d48759c15c208852f4887fac10360c1b047387dac19d616eb0fc393644140e0c3b047d85c1c13ca1f6d0ea9827143b2617832d985aea6b5e208ed0fb690ea43ed66aa8a1d4c30042dda09e30b9a834ec2b761dbb0b7d87e1c49520b351f7082d04779217070f8385bac13d60a5b051d8326413ca1d530ec985e0c11ea0abd0eaa5aaa613c617350fed855ec528e09e4a154c76e43ff17ca984f187ffc2e6a15e70ec8820bca1521f6b0fed855ec2ef609e51ca3823b2a1530c0104528278c2ed60b9b04ed87e1c2c8e34850fc085e3c1a820b41044297a442cde4d9134948764c2b8a09e5041d858ec19d61deb0f6d82bec11f216530fb65a4a613c60b133128877a410c60a04a094c77ec77917e2984f185cd43fb6157b0683827942f5a15530b615e8a617fe1fff3514d9244142d4a298ec385b8ae4530bf104528278c17fe1fff057a8c8d487e2251110a38752c16961f4b0b99822cc3d660cf30fe5878ac3be608f304848ec3c3a9269490f02856943e0a09333f6485bfc142e094f05d782dbc690a09250bb582bac3ed616eb0fed855ec2ef60c4704f2859242b8a08ed0fb68764c139a24a0bf64de3242b2a5b4904068278ce99234850f2787e3c5e1e09cd2628833b43f5a156d0ad6879343b2615a31b6b8311ae993176b0fb58341c52422884bc64c20043ffe0c17178785654fa921fad2da4820343bce094d04e6825c42b620ced0440832b465dd5b49840085ab43ba217710b44856c43fc20880bea4c20043ffe08ed0fb693144661e0cad0ef3822042fa232eeb4a4c200415e209d128a4cde441101614984f182ffc3ffe1735262485bfc3e260c17069987fd43d722921058387c1c2c920ceb04f5875ec19f608ed18a387db298934af10f0295e22a8930bff0fff9a124142e1ef50af35a12617fe1ff504fa82cfaa0930bff0fff8759c3fea094eafc4c2ffc3ffe0a7f0ffa82f9aaf130bf10f71997c4b112092d069682cb43fc60a3f057a94624170a0a850b5b879bc2b2a1db104a6878ac1256173304598752c3e662146a8c4c213cfd121f850b5b5fa2617fe1fff04d08c8d453ce1d4b0fa58232c2e661eb30ad9859cc2b961f2b0fd5823cc16163c37198b832442aea0b750eca8260a891317850bc75e226452a1f80ac44c2fc4fbe25109248487a142f0a1d850b4785e3c151e1db1057a85654fa122f450fea8752c3e9617330f59833cc11e63b0f04845f42617e208a50599832cc2e660ab305b985bcc12121d490ae887dc2921317850fc2830daa2131fe925f89afc415ea1595057687a143f0a093722048bbf43d420b330f998c99c2e6608b30ea5856ac66921e15060e85e8c5ab20a833204c76442c6d440985f88c8d43faa68098ea582d2c3e9608cb0b99822cc3d6615b3067987cac101609cb047982c2c12121d911a9b5afc63f0a0cb6a5f8d0fc43d0a166f2f489694287e30af511ef5f7c63ffe15e7057a85e143ace23df30f8597c63ffe0b9105f39fbc4c3e21e85047397a44daa161f18fff87e143ccd7ef18fff85e143acd6ef18f208b4642ee576f18fca825a410420bf91a6d821cab5e3177b2118833ea95e30bff0fff91244e2a20be7050b8579c1a66096d0f7a95dc4dee225110eb3923c448d21e66a478c22943ffe0b050f828239c3ece092525185bdc6114a1fff0442909c2aee31fff2dd8878e44a221f39065c85d9c16ce6c710fb59e5c286e30aed0599826cc2e6615b30b0585aac404a45719a5183072f2e30801057687ffca4e27c710f33892a4108237b13e288785416226a51044082ccc136617330ad98582c2d562025060e549c63ffe09a12138c799cf8e3082d0fc48ef9ad8e31fff0bbd823b488e209a12c38511c63ffe68712c38c20b43ccd68718fff93ec4139a1de6a838c200415da0b330f958ce6411016fb18ef4828129f6316153dd895ec62fa208110614897a2f76337b13e2856ec63ffe5eb10f33829242dda17351c5487dac1a7615bb0edd85bec3f0e0b3538d8823d410a21d55049e8cea2e36316ed0ec187674105a2ce11f9f57ac614920c010b768278c3ffe17353de8928c43ace09a1299887dac17d60a1b0fed855ec2ef60c0706838279411da1f6d0ae2827142f5a0911054687a34b6621d830bc18764c188e16eb0575827ec3b3a08510fc0856a42d815b318b7682b0c1986155d126354cc6180209e30fff85cd41a7615bb0edd85bec3f0e1647059a831442ece6e910473892a419027e310ae2958c2fc6309e5061d828ec2dd609eb1396558c63b26178331288755411e95a3184788c2ac1a154a31ba18827943fb60a3b2118c7dac13d616fb0fc387c1c7f5174318ae28271480621f6b06038341cf1a2178305618330c3afa24c6a018c5bec3f0e3ee11de485c1c2dd624a9052d82aa43d317bd184f187ffcaea21d67276887dac2df61f871f708ef24160e17070f83833ac2dd609eb0bed8296c14760cfb0b4c87a6413ca1f6d0ea982f14d24224e6a768c278c2e6a0beb042d82f6c3fb6157b0bbd8341c13ca08ed0fb68754c2f5a0bc5054687a3418a278d10bc182144e1a178d184f18764c5d9248d19ff48311ae1a3) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17273d9287f543a9608cb0b99856cc3f961e2b05858203416323fe5041e85f1c3c9a1d850fd693142f64b0af5065a8349c864a3fe50be398c963b0a4944a192c22943c160d0b045987acc2ae60a8b047985564174a1f453492c78c415e149258601828a4694635c904ac50496abb21746bf12d7de4920a6bc52262824543d420811061485f542e32160b0f0585ccc11660ccb05d98272c16561eab0f2082fc415da1ee32812878b4165a17b5060185e5418395025869a82fc415da1ee30bff85e54cbf20c1d0601825742f6a0a890fc9826b2d78b080105f8822943dc61f2b0455832ac95f21733045982acc19420b730b058322c2fe616f30f85859ac16322e950fe082f042b8215990bea87f542c2a0cb5055a85564174a0ca5066282b1419e24b052662824241a260a6d0bc45331617fe1fff0bfb87e7ca2f144c585f887b8c17fe1fff3722858b4125a0d2d0bfb87fbc3f3e1fbf053f82f9c147e55d90b5b82684fa895b458bbd833ec3ed609eb0b7d87e1c3e0e4d04bea2d1c142c2a08bf38a285ccc2c163fe51b5687abc3cde0c8524a2c25b498a17145840082ccc3c56414584409f9162b621f9504a65b916e88a54f9252285c84f48a5a44a322c20b486097a458416925e2b48b1eb7059b92112948b0aed041a87f543c2a0c1d2838830f42e66160b058c5d116808a172104d0915e4105a1fff3a488799a908b08370f9b876dc1a2e5478a022c200417e20aed250291c143c2a1615045a832d4156a1f55060e9d2142c161e0b0b99822cc166617b3067985c2c3f961e2b04d5829ac2ae61df30545831ac2ad608810406879a4ad0a090905d8820841712094cab42c22943dc60cc505ac85564105215990b1885c8c2d12166506298344c3b460c83051e5d21610020bf1057682c646d5a1e69041e82204731e1f330b59822cc3d661d730495830ac3f62080d0ec4879328e0b0aed0bea8eca42f2a4570a582c20b4139a0ab6a982ddba4c2916305994282292860b0bff0fff859fc75f217e6a682cb3847791750585ff87ffc2eee16ef058f82b9c75f20b36a482c200415da1d4b046585ccc2b660b330f9582c2c5dfa7fd8ab02c2c6417827a04a302d2b6412117a058678968162a925804b502c78c44c894a05840082fc4114a68050b058342c2e661eb30599833cc11e60881256c8de44b00b1d4904845a01610020bf1045282bb469460b19060e879a42f2a083d1012822042faa0b33065985854196a0ab50b9982acc731e0c8b0b7987c2c3d6215990484957e6198a1558b2fcc2bb43d420811061485f542e3217950b058782c183a173304598300c19960bb304e587aac12ba0d350f2085c342f694af9840087cac2d5617330ad98582c13662efd0440830a42e3154f9840082bb4134208350fea87854a0e217330b0582c64187a1fc1195357de617fe0af52a1c85c8413421ea1177e82ccc1966173305598582c19161d4b0f85915e4105a1db705db820dc3e6e6479101b515e6d2f27e7924bc820dad2f31f3724bcc7e14e2f31f891a68545e614fe0be71d7c85adafcf31fff333c8599c15ce17e7060b951e2ccf30bff363c929e42cfe3af90f5b529e617fe4279058f8fa54176d42799d7c82cdc3b6e5478b63cc2ffc13ae3af9068b551e63d124c48b23cc22943d0a1d85049b878dc10521f450f0c87ea447321599060187962df73080105f88229415da0bff0bff87ffcc67254b90ba7829dc3b8e16cf05b38273c2b9e08cf066487ae41a660af5191a95f643a961f4b046585ccc3d6615b306798302c2b961f2b047982c2c786e75d917de90fc42a920cf1057882ac43b1209890440829041a321769061e87f742ee954b9845282ffc2ffe1fff059c950e4164e1e570f7b8267c3e7e163f0ef7878fc1a7e15e7059f833243d720d33389c87594d2714b398408830a473321718b19cc22942ffe7539059c950e4a8921e3eba9cc2ffc2ffe1fff0b6782d9c3fea09ceb49cc7a24c9b27150b89cc3004114a0bff0bff87ffc17c247d9059c950e43dee099f0f9f858fc3bde1e3f069f8579c167e7439261c859bc3d0a24ad109d530e69d2236acba1cd5764196d5439840082bb415ea32352bec8752c119617330ad987cac16167fd99a5182c642e320c1d061488c82afb308011c628c8628fb30bff0bff87ffc2e9e0a770b6782d9c139e15cf046782bd4646a65d93aecc28dcabb3082d1d7c5976687e229e70fa587acc11e64ad8a4ecc7dac13b571d98f4498522a3b31d4917c858766524241d98b7685cd47d415ed9867582d6addb31f6b18e053b662de62bcd2b6cc33cc2de6173305598582c19563c36a56ccea94114972d985b9823cc2e661eb3059987cac1a163c36a66cc33ac160e158717a459366edd24498a26cc2ffc3ffe76990f1c89444b8b21e51060b8285c3e720cb90bb382d9c86e26d5904b68579c15ea24191ab38232c185215b3058585c6286b30c010bb5830843f016d598b768278c105a08ed0bbd87dec11f60cfb0fb5833ac2dd609eb0b7d8581c3f0e0a070ec38d3343e0e2ce10b71989643e8628e7059e85e0c3b3a1f230ec9589662dda09e30b9a8e382b8b308a50552856941a0a1e51060082ffc3ffe0a17047387ce41972082d063885d9c16ce5b990af3825b411da6a990bbd835043ed624a8adccc200417e20af5191a8565448321d4b05a58232c2e6608b30ad9833cc2e16168b0f9582a2c16160909179b83044110209151c5b830a44dfa0c031e235da6617fe1fff294c8305c142e1649268c5aa6611da3e5104f85ca66fa320c00a94cc2924afd1629985ff87ffc72020d3306238285c176e16eb05758d08289335be9278c87924813234210bb587dac2ef62e20a04cc2ffc3ffe0c17268c8285a9e330c0105ff87ffcafd20c17050b8579c15ea3235268c9d324da321d673e8cc5e843cc21f80b68cc7fa4ea314d1984169d142ea330bf104f187ffc189224190ea582d2c1196082d178785ccc116615b30676833cc3e560bb3058582424786e17672e0c87dac2df631c116708594c7132) (ReplayFast.packedGroup 6 0x15950eea59d3613a26ef12aa65ed36114a0b392dba5ad362f12173305f95cd3615e2534d8be882202c69b0c011f708b14416820c98b6a6c5bb41a7a1f3d056155536a3b208a4b2a6c2fc4ec9a46052ca6c200415da0cf30b7985ccc1566160b0659832ac163234a32f7a5d93610020bf1045283044198a1d49067882bc42ba20a890ee895634c89a160b0b9982ccc6cad744d85cd8276cdf61644d840082bb43dc60b191b5682f0411020b330f99832cc2d6643710b99822cc15661eb306458282c12561f0b0b35830ac2ed21599040683154107a15590f268280c10da0d12aac6c30fc1a7e16af28c68dab42cde0c8538c6c592498a1518d85ff85ffc3ffe160b0f058242c2e6608b305598332c129609cb0be5834d42dea0bb5060198fd2c51b080105f88229417fe17ff0fff821d4c61a420d0b058782c12161733045982acc16660cf3066582a2c129609cb0be5822041a6a16f531828242418220cc531fa8300c14520b58b186c229417fe17ff0fff82044185217190b058782c12161733045982acc19e60ccb04e582cac2f960d350b7a9476410020bf1045285ffc121215490578859042fa21db50ada8280c1359420d840082fc4114a0aed058c8d28cc01a08810f3482f04c60a0c1d0678832ac3a923028b006c2fc417fe17ff0fff82ccc1966173305598792c3d960bcb0b7982b2c2dea0d35230298fd617e208a506088752415e20a890ee887c542b6965f58ec287a142e5d79f5840082bb416e608f30b9987acc16661f2b06859ff62bdeb2321060e5bbd6180216ed04f187ffc2e6a0b57063f8224c2fce09df18c385dec3ef608fb067d87dac19d616eb04f585dac1a7616fb0b0d8281c2d760b1b0f838ba14728261d90ba885b0c1a221f03064083304143a47758b1a87dd416a95b758baa9b5d4f2ea155705fb85fbc2f3e087f0abf9f892daeb084504cb875dc15de1e1f044f9f892f2eb080105f882bb49e2a08752c3a85c043e0208d106688235c19ae15d7047882dcc11e617330f5987cac1a161f4b058c8ff9469461697060e859a4187a1e970bea832142c2a494504ab561d610020bf1045282bb4ca6a1de505f285f94103a08ef05cf8597c3cbe175f0f0082fb42faa1d4b05a585d2c3e9608cb0b99822cc15661eb30ad9833cc1816168b0fd5829ac151609cb0b25823cc16160b190b8c8ff94115e5ab50fcc821642f6a4ad9048487524f5c95ab585f88229417fe78b5219a8304418b209090aa49dcd419e21e8304c485ac42b126334bc5ac2fc4114a1ee30501829641a26773504848752415e21dd131928567aee6b0bf1045287b8c2a9216250678879942d620989046998cd610721768a19ac2fc4114a155905d28331419e21eb10484594d610020bf1057696154a46a16c904e4855dc3bee17190b058782c1a161733045987acc19e60a8b047991814114a0c11066285962a46b0bf1057687b8ca2aa50353fea82044185217190f05822cc151609590b2c87bf4188a7e24a81ac7b8c122617bf3f125ff5610020bf10f7193b54188a0a1f0ff883024920a54f92cea85f543c2a1615065a82ad4eaaa43250b9982c6416660cf30f95822043cd234c0aceadc754163234a3372a5c7562c161e0b0b99822cca0e20a8b060189f029dab0801057687b8cfc4a16fd0f7e827b4d9aa6e55058c8582c2e660b3306799aa5411016cd584009d5542e660b33067982204ceaa08f30f598342c3e960b191ff285f5414d215af0b0a855bc190a49450b5f59d5610020bf1045298c1412120c110662875242ab20cf1054582f0411661e0b058c5d55612e60b7306458752c3faa17d5055a85854ffca1558a8aac2fc415da1ee30b22877f4fc496e55840082fc4114a0aed0f71830f43f824af90440830747e820b33065987bf43bfa1733055982dcc191616f3256c82424182255f8ac2ac200417e20aed0f7187ffc3fda09c30ee18304c142609ff0b0b9d254cb2a173305b98582c3a960a2b1ff285ebc3b0a494504df858543e1a16ad18e49565695b23b00b2cac200416660cf304409aa54c32a2e950bc8834bac32b0d0b058587acc2b6608f304658bef42faa176f0b0a87a14b52b494504df5aa5610020bf1045285f043f820b19068587acc11e663052f0a5d256122a0c292bd885c64137e160b068585ccc3d660b330679823cc5f7a176f0f42925129e2b0aed0f71938542fda1fed06098284c2bae173f057a9745444322b6712cc8752aba2b080105f8822942b2a1fd50ea587d2c119617330f59856cc16660cf3047982c2cac0a0880af0ac24243a920cf0a70ac200415da626529f295f942c161e0b068582c2c2e6608b30f59856cc166615730545823cc119677e5057a95f64106a22190b64827242c2a7fe50f2c87ad42cb17fe5845282e943e8a0cc534925df962dee7164abf2c200415da0b190b8c8ff9469461ec9061490b92a7cb080105f88229415da1de505f285f9411de0b9f0f4f85f5415ea1d4b05a587d2c2e6608b30f59833cc2b9609cb047996b9412120c110ea4856d4f5cb0a89057856b9617e208a50aa4833c413121d890aba50b96100208a5057687b8ce2ca0af52a1c8c99c3dfa09fd0afe877f42c2615e33ab287f0411020b33065985ccc1566097305b98322c3a960d2b0b79820d42c2a436506089a81465814365845285ffc82ca15590662826b2eacb08010fea8752c2e660b330ae5822042b821d74b8b2c57bc127e0a3f2a5c5059610020aed0f71830f43f820881257c82ccc183a17330f7e857f4127e1ecb057a82ed2c4cb080105f882bb42e021f0104688334411ae1657047882bd416e608f30b9987acc3e560d0b0fa582c6469461fd5061e83072ef4b080105f882bb417fe1fff3f1287b842bc21e090aa38331c3f8e0a270f9387a9c3b4e16010bf890494134249253952830743e5617330b058752c7fca17c70ec296a942c2a172724a29ec941a4e7aa58aca87f52b54b33493552c2e441a4d4aa584b6823b2e54b17953a5285f54119615b30585880943b220bc6ba52c2bb42c2a))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7e0386818764abc071fcb3a01820aa9c070a2b0b1585ccc11660cf30bb99e00ab4070aed0eee82f743a997203867685dec3ed6176b0b7d8ba14ca396c038f95832ace8071733055982dcc2de67803ac96833c2b00708a5057687b8cb9ba7cbd0f76821742f3a0c5d0fce96bf419e208f10b3282e94b25a1fd10f06833cc15e616f30f79827cc2e6608b3055987acc2b661ecb05e5828ac12d6092b065985b2c3cd671bd38be8314c1a26086d05a682e8ccbe976fd84f287f6c750246fd8fb585dac5d095afd840082fc4114a1ee305b985dcc3ee608f30b99822cc15661eb30599859cc19e60bf306058262c3f16154b06658572c3c560a6b0eb582ecc14e6178b05258272c2c56156b0b2585f2c1a160bab2c9682424cd7a57bd0b26905f4191a17d104409c5f42e2217890652826942c4a34c6b8bec2ffc2ffe1fff3b5e505f6100208a50f7182ffc2ffe1fff0556878341a2616250fa982e8c19a617890bde856e414f2587d0500857042e2216190b7a834d416720a110eda561f6100208a50fff822043c8208110b5a87cd43d8a09750f32834e4152157bd8400822943dc60bff05a69c6f4155a1e0d0689858942f121dc10f2a822442cea09d30bd2829942cf217bd04dc858642bf21768b8dec200417fe17ff0fff832342fa20881052a9daf62dea0d3504da59af63dc60bff0bff87ffc18da0a6d0b7a834d41a260aad04da5f2f617e20aed0f7182ffc2ffe1fff269e85834161a090d047882dcc2ee61f730b99822cc15660cf30665878ac3e560a6b04e585f2c12120c1d0eee82f74169a0c6d053685bd41a6a0d130bc9826d29a7b0801045282bb43dc60bff0bff87ffc9bba0cf1047892b642cca1ea505d283194b25a1fd10be8878341a1a0cf3057985bcc3de609f30b99822cc15661eb30ad987fcc2c161ecb05e5876ac12d61fb30f3987a2c12560cb3065585b2c3cd60881060e859543bba15dd0bee82d3410421fbd0b0c85ca4dbba0d13043685bd41a6a169104da821643fb16ddd85018314a9bbb080105f882bb43dc60b730bb985ccc11660b330bd9833cc3c561f2b0535858ac12120c1d0eee85f7417ba0b4d05c4829b410420d13044082ab42fa20b1506465f37616221788ae6ec200417e20aed0f71991743bba5d5d05b985dcc2e6608b30599833cc17e61e2b0f95829ac2c56592d04848307410ba1f9d0f86984b4155a0881068985b4c15a617890ee082532babb0801045282bb43dc60bff0678823c418ca592d0be8833cc15e616f304f985ccc11660ab30ad98582c14561dab0495832cc19561e6b04408307410ba0c5d0fce87c34155a0d130569825342f7a1fc10b0c59176100208a5057682ffcdb3a0cf1047883194b25a17d1067982bcc2de61733045982acc2c161dab0495832cc19561d4d044082f743f820c1d062e858642f796d9d85f882bb43dc60b730bb985ccc11660cf30f1587cac14d6162b0484875342a9a0bdd0536830741a26085d0fce82ab43e197a9d857687b8c17fe17ff0fff87fb43d8609c30ae18770c17860c13050985e9c10ce0bd70b878227c11be157f04ff857b43bda17e30aff823fc2c2e0d33066487ae43fea581d0fef91074c83a761ca58ec200417e215b10f588242419e616f30b9982acc16e60cb339a659476180216ed0bbd823ec19f60b910fb585bac13d60d3b0b5d87c1c4e32396105615d87610020bff0be6928b43b7a154f0ed582eac2e661eb30599833cc11e6541d21b69307615421f210440550765e1e2ac0b20edffb41149441d8bdb87f346609581db00e85edc3f0a501cb80ec75847251501d84168dfe2c03b08a537f69ffb6110a4a2d0aa75bfb69ada0af504ea833542daa173f337682dcc2ee608f30b99822cc3d660b330679878ac2c560bab24f682ffc3b0a1e8505de85ebcd8da176ea4f6c200417e2494504df924b4111a08810ee88242415621d4cab76c311c825166edb87696bb4c25a5a94ad76c20042ffe64ed057985bcc11660ab3049585cac196608813182879b4fc8964ed85f8964b415e2494504df877448c0970ed840082ffc86da0cf3057985bcc2e6608b30559876ac10960cb305de87a143b0a176f0bd7981b4e4da0880a1b6c7a143b0a176f333685eba9adb080125168553c13427fad0f42876142ede17af36369c9b4ccda0af30b79822cc1566084b0659981b41101666d85f8964b415e20cf10ae885ac41211726d8b1482f4414f20af105c5971b67f92592cb636c200416e617730b99822cc16661f8b0bc5981b41102162905e8829e2c0db09b10534877e2ff5b492d2ad685cfca95a44ad040082294e65a088105ca8de44174a592d067982bcc2e6608b305c5824ac18f216710ea6556b6100208a50bff821d4928a09bf0b0a9cab4f55a15492c9682bcc2de608b30559824ac2e560cb30f3690512f55b080105f882bc43ba2622cb956c200416e608f30b9987acc16661f4b044087e543ba954ad8b9f9c2b4895b0b730b9982ccc19e6592d21165c2b6100208a5399682204172a37910ea4964b419e6173304b98752c3baa16150f18856c411e1732d85f8832cc156616f32c9682bc495b209090ee8826fc98a21fad0aca89842b25b0bf12d0282292925b091530969c634137d612d8be8822342c5608b30bb99553417e208a50be882bc4111a15491555828aa945b17853a648d2144cad622d9bc895652845b0801044082e546f2215b105b98d3843a99642d8f5887dc2885b15953c16c76c4129a0c6d3e84520b610020bf104528304410220881059987ccc19661733045982acc16e61dcb0b79824242a920cf10ec48262416e943cd844082454ae995dcd8b618341c2e0e08870fb585bac3bd6176b052d85c6c690a3a90b8e6c7dac2dd6176b0b7d8296c690a2950b766c2ffc3ffe1d470ffa82e9acd9b0c010b76857243b920c98b566c5bac15d63484b966c2004114a0aed0f7183314a19a0b590eac824e43bfa15990b8587c2c2e660ab305b9832ccee9950cd84008322c15161733045982ccc2ee6774daaa682202ae9b) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xac30f48908cad46734c50452528ce10020aed0514830a44d414233860085cd43f02176b0575857ac3ed616eb0ef58286c3c360c470efd9694c2ea15033860085bb43d221f810bb5823acb3c61f6b06758341cb0260b3b16b456f4e180216ed0bff85cd42dae161d058e85dfc52420cc9068382c1c2e0e1f07044382e443ed60ceb0b75827ac3bd6176b069d824ec2d760cfb0b8d85d4455821ecd256987e04132a0d210b1a52b4e18020c8106609714ac5a70c010b768278c2ffe1fff067e92d4c2d3a0bfd0b6b82c742efe0c171490833242ec20d070b83977343ed616eb054285dac17360a5b100382a6412421d910bf452d4e13c617ff0fff9654cbca61e4504a28765c2eee0c1f0573833242ec2178515345654e2ffe1fff0ffb82efc2fce0cc90bb09584c630d5e538bff87ffcd8a61f57060787f9c16924a2cbd29d6a0c45295a53a70983442d4a7176b0af587dac3bd60cbb0683877ecb6255c5385aa858d2d8a70c010b7687ffcbb2615c90ee487a04113a1567066485d841532085b062d8296c3cb61f6b067585bac3bd60d3b0fc3824ec1a3608fb0b83826ecbe2617510561891848ee95d9386849364adb27080d0aa65364e2e92419330c993f8acb2709530bd65164e13c617350f818931c9327095304f2879243ed961938bc29d322832709e32b0985f342f0a48a10676823b4952646938b7182b8c2ca61dd30ec952a4e130e1d8705c387dac2dd609eb0b7d85c1c2cb67c130b615524e3d9a67e30fb5832ec1a0e16c3056188d1491a25f12b049c59c43ce21dd1258e57c4e13c61ecd2789c33b4784208ecab89c200417e215d105e88ec02b62716c311a282b0a96270801059987e2c78d20880a189c2bcc12117d13857687e2c3e560c1d0bd19f84aaa2716f31948830728a270bf12b41823c482c6090905b9964b418da089135a65f84e2ad20bf8af09c7f443b621f70a709c5bb44fd209e2ab09c5dec11f60cfb0fb585bac13d616fb052d87c1c2d8617853e09c5bb42d321e9936a6823743b3954138fe6898144ab215f0bc09c7b34954958138b7685cd43c760cbb0683858d43c6a16c30fae87b3413294fe386008558410c21f80b3f1c7b3419da38e9047656f8e19e27bc31b2b52f8e10021f2b065585aacd80617330559856cc2b620b730b79826ccf7860880bcf1c2ac4121159e38bb582bac2bd61f6b0b75877ac1a0e56ecbf71c5dec19f61f6b04f587c1cce8556e38f0d85c6c3ed61deb044399d0ad5c70c012da282f841a1242e2b171c318c3b3942e3845287ffc17220a6704b38339c2dce0be7040b8585ca8c60b672db18759c16726f630f5e87df4a46a69a2b7b1c7ffceb4609e72bb1d748ccec71fff04f39568cfc495b638fff85e1411fa24ad24a28779ca2c64d6304b69298c3ed94d6384f285f143ffe1e890592824945d8217670473876c482c55163845283314ad0541638400833cc2de61733055982dcc196608f10fe885f44c486096904405298e13c6173504b28754cfc5217ad0fb5875ecce860ceb05835518e3ffe75a304f39e28c3d7a7b43068382c1c3ed60ceb04ad8586c16b61d7b2e919568c3ace178524a28278c2e6a096d062887db4173217ad0ee28254c3db215d9045487842eb4717cd25525568e970652c2b2d1ca0a4a58545a38f429600c3b620a6eb4d1de7d4c51949a38f74825542d7951a38408879043b660bb30b99822cc19e617733de155a8e17e20b33065985ccc15660b730b7992b64b25a09090578833c42ba21db132fa5328e16667d092a51c5ccc16e64ad8a251c7dac1a0d78a38f4494c12b1470b393bd25a28e17fe17ff0fff87dfc3d721fe6a051c2ffc3ffe0d0f0f5c8559a9e470bff0fff8751c3d720ba6a391d64b46ab26422ad91c2004114a17c10fe0833c418ca592d124c82c62ba471f2b065585aac2e660ab30ad982dcc2de609b33491d64b4924708013de194522a247348519345848e17e20aed0fff9030cc846379105b9823cce5b217330f5985ecc2ce61e2b0fa585f543c2a1615060e820343cd27e45041082e242d216423845282bb418ca592d067985ccc2c161d4b058c85f543cd22038afe1c2ccc19661733055982dcc2de6592d1bc85ef0e83860bf0ade1c2fc4ab86554d256c8242419e60af32b6c85ccc1166160b05059c70aab870b7304799cb642e661eb306058342ce3871769068c5470e2b66091514e05070eaa9a4604bf61c78542c2a2c3320c1820342e665a0305b9824ac6f2208b30579964b2e5870be1060054b0e15da09bd0ade83072f98708010f95832ac2d5617330559856cc16e616f304d9964b4e69948c384de856f44df950c38bbd9c73411f540c3857a8c8d415ea29e721f887d2c61566304b3a1c5bec3f0e3bc8bda1c5bb413c616c305618340c120617830ec19f50e3b2648d10ece5b50e90865843251685ffc149e0a8f3ca1cbc3c495a5e42b4a1c27343d464c51067685b8c2b5a6ed904c35790e2e6a0a490b248279498a21f6d0ae29f8a42f5a1f6b0ebd85bec3f0e4cd8b121c2bcc2de608b305598212c2b1609b90f7c5510ebdb20b06b221c7e0419c278e90bb55610e945a1d8505475210e2dda09e305fe8793c3b5e09852ee657e0e114a1ee305018865415da179d060e857742fba0b11061c52e0e15da1ee30bf68204cf539438385f882424f9065982b6c1c22945e8a0b333e8485ccc2a920b730fb85660e2d5a1688b4c1c20042e6a0b330440821041a214183857687f2c3c561f2b060e82034b4055683860899a0e114a1d490ee89d20ab50716ed04f18786c2e361f6b0ef59620a8507246118b05f20e10020bf1040883044760174838b5682bc42d1217730459877cab10716fb0fc38221c5fd17083856c884eaa107168b0f4585ccc11660b730579964b415e177038614820442cb167039d408789413c97b038fe8823c4790a0c78a581c278c3d9a72030ad69e40c5d0a176b057587dac2dd6177b06238fb0411d9790397239947455816903860e87cac2e661dab0ede5840e16220820a081c7894edf9) (ReplayFast.packedGroup 6 0x4b9b85f8822943d127c83048492a6c198a1e7105448774416b2080d051487c542f6a1fb5063a829d41299519b845287d343ae24a9b2a0e87a143b0a0a6f0557820a43e8a1e590acc82244a8954a9b85f8822943dc67c830484833142ab20b590b448566494660cad0f5682f6413ba0ced068985dec2ea61f6b0b038290afe37521b0fa69dc6c159a1f4ebb8dc229416720acd0f4482fc4114a541d0f428761414de0aaf041487d14bfd660eb0b99833ccb25a09090ae8876c416e1591b85f8964b4121216b105b85446e17e208a5041487d147fca3db50b058782c86e256d90b99822cc1212170b054583044788d521bb735822943e9e0b3921f55706e114a1e850ec2829bc155e08290fa297facccda0cf30f7985ccc3d66160b06458222cd7d55feb85b985dcc11e61733045987acc2e160a8b06859afae3cb216190fd485662a7d779f5256c93daa87d70bf104f187a249ed652eb04e685b7ca2c645a30484876445e1e1649057987f3c3eda08b30588829243f121e9104a98d88479421e8b2a2587dac2b0615d33a26829baa5d70bf10452950743d0a1d85053782abc10521f45307585ccc19e609093336830442ee630c93519583ae2c160c8b0b0c82d6414d27c82a7b5c2fc4f3ea654d06149553469321718adb5c2fc4a2c679e33e615cdae18025033064096bca86d70bff0bff87ffc16fe177f0fbf823fc194e0aa70bab87d5c101e081f062f876fc3fce0b4923355f9ae983a0800af35de94cbc656e6bb7dc939ae97c652c2bb35c5bec3f0e626ab335d910c1801466b8bff9c9ac945a0a4eb535c5ffcc5a615deb935c7fa43d226c6ab135c5b0c9c260ac2be35c76143d4616e2b635c22942ffe586b0f0282214b4962eb904db561ae2ffe606b04db9c1ae3f0a624b175c581ae10020c0105f8822942ffe602b0f4482e443c7e52ab04d087c84154215df0440959cc16660cb33d2985ccc156616cf064585bcc16727c830484998ac198a482b209587dac2df61f8723b985bb42ffe16c3056187ff416b26a332519826bc13ba1d9d0ec28ed82a5570c01045285ffce29615df2b399e94c2d9e0b393315920ac3ed60bbb0b7d83034c6561f4d066689c64157e0abb0b5d8325419d616eb063d8281c1a3617070ba885b0c3e8262590fc658cae180208a50bff9c52c2bbe567304209e94c2d9e0b393315920ac3ed6412b23b982b0c1106462aa095c30043b0e0b870b75827ac1a361ebb29b9598aef816484aa315c2004114a17ff0b7d87e1c768a162f17a487a14ad461d8504b782204135e1fa90fe287c441052161915f0830e290570c010f0d832eca6e5602b8bff85c8417221e3f0f44822942ffe5b4b38a58577c5d0a176b047582bac2bd61f6b067585bac3bd60c0706838261c2bb60c470efd85b0c15863b450ffe9384cc4b208830b1785b3c1a720b11052487e24cd961f4d0bb159b2e10020bf10bff85d8ce1960a010408830a4e59a0909067982bcc2e6608b30b058322c3d16161935199512c2f527a4b04d75c32e2ffe2f490ee687a14157e096f21259512a9e97080121b896534f3ea08812c9689e42b69717ff0f1f9c52c2bbe2e850bb5823ac15d615eb0fb5833ac2dd61deb06838781c188e1dfb05618ed1451cd714b85669748ca58643f0a0a5c29ac2cd6173305598582c19660cab29618f0da8c9708a30bb15e92ee896096ead25c22942ffe1e050442826dcc49774c91a105092e17e21e8b3225822cc3ba24312ba25c32141409544b91f482292c89708010f459420c11661f211df05212e180216ed0b2496a2c3ed60a1b0f0d85b6c17b61fdb065d8301c1a0e2641113085d44126a16c3056185f843e821f4d0ffe85cf43eea4ad30524876443f120b3b0b9d87cec11760ceb0b75827ac3bd60cdb04238241c3bb61f9b1473877a4d216367104f256a2e180216ed04f185cd411b609db069d87e1c2c8e720b0ba882e442fc20cc1052487e2416aa0a1d0b9e82af4117a0ac30fe982c1c2e0e1f070ec9833ac2dd609eb0b0d875ec140e0a470b5d8761c14761dad049a87d348a16550b04f28794c3ec5550b8eb29942e3ac60b52a285c7ff4498e09e53485c78143b0a17ff0edc826bc2c0a6a3304b78322c15160c2d0b99822cc136e0cf334c185dcc3e42666cb905c5bb42e3656e30ef59602af81716ed064a9a02c3c36171b2b7187dac3bd60d3b2c05c221c5ad1680b860085d443e8216493bf985b0c2e0e16eb0b5d87734126977f38b7685cd4b3e61f6b043d855ec180e0d07312c82b0c2e7a1f7505aa82cec19d617bb0f7d830343b3a084d0f0182eb2b3e716ed04f1834ec17761f870b2382e4416aa0c0d052485cf4117a0ac30fe982c1c5b421d92ad79c5bb4eee668f30b6182b0c2e7a0b0925818278c2e6a1f750b2482d541a761f6b0abd85decdce568f3860085c1c110e16eb0ef585aec2e361751066085f3412697773860090dcc2d8647738b838221c2dd61deb0b5d85c6ca6e7163531b9c33042ea14373a739955cc1a3616eb0b5d85f343c69557386008278c2e6a17510660858d4157616bb067585bac3af608fb2f39c5924dce765930fb6539ce3d9a29e10f1a559ce180209e30bff9b8cc3c8a094506a282d143f8e09970ebb82bbc183e1e1f044f82a4c131e70b33bd987b34d4a61f8127d9878d42d7616eb0b8382b0c162208832ed953ece1a420c00bbd9d12cc15860883060082c44bb661f810bb587dac197622612c0987dd462c15db3840083004114a0aed0f60834842b2209910f1082484b0260bcf0fb5834e413b6160705218a39c13ba16050437834143f521fc5061c85a2c3d16173304598582c3e6608ab04408307412521619055085f34ea0944b386008341c8a661f6b0bb58d162e1670c010b7685cd42d860d07058385c1c110e1f6b067585bac3bd6176b0b0d82d6c127616bb0b8d87e042ea20d210688878d42c6a1ed90f6685b74132945338b7685cd4160e1707067585bac127616bb0b1a87d7413295e3394b3918cadc670c0123198341c3ed6176b1c68518ce2d86))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xcad0484827c4198a0c110f6885a22df4f1fff25f18799aef4f1f85262899e9e189215f0a3d3c7ffc2e4243a70ba49a69c13ce09d5259d58e9e7fb21e66a1d3c7ffc2e4265a70f668573413ce09a10f335969e3ffe174934d39de9413cd69a7aa499269e2ef608fb067d87dac2dd609eb0b7d85aec3e0e5b12bb53c3324e5860d09331351a9e18221ead0b4456a9e114a08250afc52a9e114a0cc50b4454a9e2c160d0b0b9987acc16660cf304799d29e15e21dd121ed5929e195a0ceca253c582c2e3178a7840082bb416661f2b2f7a5c29e14060d12a853c22947fca08290fa28582c5e4a1e0aa793c2bb417fe6902ab93c2294b25a591b04629660ab64f09e30b9a85b0c15860953271385eb4bfb61f86ae93c2684da4f0af530935349e2c2a692704de856f4a58626fd05ca9f30ad24f323511ef820d479d673dab093d2f8cea8e15952f13d4b0c3fa96e27aaec8345a9c4f09e306768ff0411d9662784529c41cd84e1f4d291382214159a6586a913d089c75f20916a113ccc14c84e1e052a0e5b09e804e60272c1395764c84f0d370adb85adcbff558278452878142e0a501d3ca1878dac04f55d9048b5009e10020bf1045282bb414e2088532c382684d5c665c704688334411ae1657047882bd416e608f30b9987acc3e561f4b29618a0d2cb8f0aed0f719c51c3dfa09fd0afe8584c3c26093f057a82294968e1ecf246385dec19f62f0f0fb5827ac3b0a1e850b7d87e1c3e0e15af0ab785b0c15866e3b0fa28ed14139a1e2f0b5f87f143b621fd122895231e9a8e16bf0b0a9458cee8e1db5241682e54ea8e1dd4bba3c7b2c13961733045982ccc19e6177321ed52d1ea50e6346b9a3c5654ea8e1fd4b1a3c5654ea8e1dd50b0a85afc9a8f09cd15605d51e3a961f4b32a3c5ccc3d660b330679823cc928f592d356d5c51e17e21ee324c383114148a164505f1857bc15ea684729438ab04848e52c30f95827342e660bef0ea59001a848f32352bec8752c119617330ad987cac16163c370ec88773ab08f42bb04005a11e100208a505a79ed34167252c304de856f43e5616ab0b99856cc19160b8b0435826ccee06088105ca89bf42c2a0bef06919561c3e5e1d8517879a50aab0f0829043c5961e3dde0c570f6f8777cbff5698784168cc12930f0bf10f7197fec3c5a092d069682cb410120a090ef187f8cf50e55d90b5b5ea1ed90e0acd0f6f92c0c199a08bea943c5dec19f61f6b04f587c1cecd56c8785ff87ffcf20e17992f3585c84ca0e2e850f6f9ab8c147e0af53f4494b0c2b7a1f2b0b99831cc3d9617ab0b01826d4176a091505085ac1e15ea7e89296187cac115616ab0b99822cc2b661d4b0495826cca00d65078bb59128c9175790784528333c167256073883dcdac96062e850bb587dac2af6177b0683924ec2d8556078f6f940d4134252c30f95822ac195616ab0b99822cc156615b335718752c125616f304d98b50415ea5006bc03c33ec13d61f070b619b8ec1585500784009f914879940078aca858543ba95ffba4dd8341c160e1f07044387dac19d609eb0ef585dac17360d3b0b7d85fec16b61d7b05fd8291c14760cfb0b8d9deec14e20b9128fd8ab02d3f716f32db5527ee159a0ccd0b6f547ee3e9a497b0b908ba149df654fab77dd33ec18014efb84e692bec3ada31c10f248340c3b8a650b04f252bee180209e30b9a87db42f5a1d5304a990d6499f7094105a087762a9f76e6b05f88229415da0adf0fa792f8c167242db3f2d8300c14060c1d04e6857743bba16df28b19cdec12124ad90f589f2f4db39737b845287b8c19e60af304f985ccc116615b305b982dac3cd6655b0689859943d4a6be0a4bdc3004114a5e6b39b585d4416221e890f488592414921d9113d987db4108208c1066093eec3e9e1fcf059c85bb413c6173504e6855542dbe17ad21258754c12a6165304f287b742ac61e850ece829bc2bd216bd04419512a9f7709a137355deeee7765e6b39b582e4455821f4d1f4a9e6ec196d73bb8b908d0845d0a08b705c8832dc15ea65bb15605d6ee2f6637290440596ee3e9a1e892c5d5e6ee114a0a37059c9ecea937716c3056187ff4110655d904529b4ec3d120b91065b94aecbcd6736b051b82ce4e5761f4d3d9d5caeeac762ac0a95dc5c8499767e3aa15dd4b0c2b7a16ab28e189bf299771f4d2f9d922ec5d0a08b7057a962ee867668bbaaf496fa291770aeb0af585bac3bd60c470efd989aabe7708a5051b82ce4f6762e850f669e4ec2ed57b3b845b82bd486767e24a59dc26f42b7a0ad50f6a89bf2867709bd0ade8d50c96096d3baf2d85c84a2762e850bb592c0cf2771f6b0abd85dec927709e30b9a979caa2774c3b0fa6978ecfc776e3b1560578eefdc64aa4b71dc5decac761f6b3b35558ee2ef61f7b047d87dac19d616eb0b7d8581c3f0e0a070ec38ed14c4b228e70bb1530eea876743ba7359e28aa8777edb22ed8ab042ef64bdb17875a0ee13c617350676823b412a617ad18e097f6e3ed6157ab7edc2fc416660cb30b9982acc16e616f32c969af6e543e0908a5edd706cabb573db8400822942a924ddaa1edc200417e2592d04849376e15e2630529a65576e3ed6766b0fa75176e114a16ed04f182ce41a721f4f0fe78340c12067adabf6dd0b6c3e9e766b068187dac2af6177b256d93e6af5b71f8305c19f50ad5b75be3040052b6e2e6a0a0d0bd6859243ed942db84008300417e208a5059c9f96c139a16df28b19ab8c15be455b0484833cc15e616f30f7985ccc11660ab30f5982dcc19161fb306598222ccab60ba5058883084ccd608410440856c414aa0821060c821a44871555b8f6082202cab74b1d06785156e15da1eb1256c97374f97a1eed051487e7410ba5afcbf2dda68ca7d55e5b8452979ac1722736b3f8d826843e420aa13f3582b7c3e9e0b330f99832cc2d660b390b99822cc15661eb30af98322c3c961ecb0f45824ac2de61f0b0b35830acb25a519b25cd87a24ef354f9b84e685b7aef370bf104529f20c12120cc504e69b8442dbd) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb730b0585c641a72092f256c9c52c2f220b3eaba7d513c159a464f0b9982dcc3fe6160b0f65939ac10020bf1045282bb416320b39063282bc4148237910440832cc156616f3056592b64e29609092b89834d4dc9f0a89064485ca43c2a165d0bda5193e16660cf30f95964b4a5860bff3aa39248c483272d9059f9b13e2f22092ea627c582cb8da52a6aa27c2b3497c652c3068c8582c1a1617330f5982ccc19e608f334915fe3e3ffe5a8f36078231c158e0b170f8b855dc3bee096706649c41c19ee5d8f3ac787d34159a468eaec7c2294110a69870feb5d63e17e27a8f041687f5c13426ae30b7b8273413ee1615337b8752c3e9617330f59833cc11e6592d256c9af6a8d1f33050feb5ea3e8dce2ac0ad47c200415da1fff0ef282f942fca0c270b1382e5c3f2e08ef05cf85b9c19927107384782a7ab11f0909064482a242b69708f85f89883cea1e6d0f0416827342e6e159f04d09ab8c3d3e0af5337b8752c3e9617330f59833cc2b9608f32c9696b94d7b56d0fa3739929cf21d750f845287814110a501d0b9b5e43e17e25c0f04d09ab8c3d3e0af50eea8752c16961f4b0b99822cc3d660cf30ae58272c11e6592d2d72856d415e20c8904845883e3e9a0acd198285cdab81f3af90b9b5b03e10020bf10fff943dc120216e10f70827843bc216090aa382d1c2d4e17a706649c41c124e79f725fb82b3497ee09a12373823b43f5a73f6a5fbcebe42e8d73f785c88349c15ea159522fb8572c3b96173304598752c11565e26a2fbc2bd46b8179f78fa69a3dc105a174704d0827342e4e1615237b94b0c3e5617330ea59aa94cdef0af52ba651bdef1ee528705c88349c15ea159519a48752c1696173304598572c139615752a7bc56d43f5a44f7865687db2f1ef08a52c518571ad1ef08a50442820b42e8d50f78f7187ffcbcee0c1305098219c2bae0bd70b0b83324e20e1fdf22bb87d3497066377320e90ddac6ef7d7721bbc20b42f6d7d7784d09ab8c139a173f04df85854caef754719a4515de114a7e77044282684159a4b8328bbdab8c2e7e0af539a35f9de660a17b6af3bc22943ffe76a705338599c19ce0be7040b8751cc8ee1e0504428799c1192082d12568bc3c9a322605067698f5cd4ad64778fff9575c16ce6507294385d249f6e1f4d0be687ffc13ce587104d09d0ea9f6f1fff1302833b411da7bd70f3390edce76e0acd04f35cede3ffe0ccd249b8779a876f52370eb29c8dc114a1fff0ec287a14eb461f670473924dc3bce1fd1279b876c4ad6e7e6b05999f4242e66154905b990c5aad6f080105f8822942dda09e32b51823c416e61733067987a2412125b27046299a0c1a0e17070ff087dac2dd60881069d8c7042d761d870f608594c3c6a1763045e82d529e6f17212b51876c411e20b730b99833cc10020c0105f8822943d1209092d939a0ec118a0b073341833ac3fc20b5b04409bbec3d821f80a49bc5bb4f5ce67e32f8985b0c15861f6b06238240c197609870b75827ec3b3a173d059e8ccb4186972378fff9f0daa46f1fff261b9b0dcf86f09e704d09df5ad86f69a72d2b530de2e4277d712569a95c2dda7ae733f197c4c2d860ac30fb58311c120609870b7582b8c13f62560bbebc7ffc13ce6ae336938579af7af1f852debc3124ed3215f0a5ebc7ffc3f0a74d731ebc56b463820c490fb5827c4130e75d78ac685b8aabaf08a50bcc82ce4ff2e094905d29135c3e9a66d6a8ebc7ffc16621f670f449446abdaf0c010b7685cd43eba17410f4a59b5e3ffe46e70676823b4f9ae1e6706668779c159a485704f35f35e3ffe1f8512569935ce9af1de726cb9645ac9af15ad380b5135e3ffe4057130291b9c19da08ed2cab8279caa2e67630f95832ac2d5617330559856cc3b6616f304d9964b43cce1f851e7f892b4f2ae1de70ad68c7043d120c490f2487dacb8322ec0bcabc2834d4ad59578fff9815c3cce592d067985bcc2e660ab305b98582c17160cb33f359215c3bce5c572d2bc92b4d4af09e32d938341c3c921f6b04f28754c63815c578fff876143d0a1f670473820a43fa216190fdc82be411e148578b768278c2e6a7966b02bcff64822d40578fff99e5aff2f1fff3f0b8779c972e1f4d0ba499e5e105a17cd0f338279caa2e5762a5cbc5d244c0a58972acb9645c3ffe4d9706668799a9b2f1fff1fec9245aab2f1fff214b8799c932e1f8523738f3fa932f3fd933b187cac19561733055991b9c3f0a15f30b79833b411da0cad0f44831245d8209f1060887b44954d62978fb58f5d2852f516305f89956c16e61733224b5d25e19566c0305599a7ea892f0cf30f4482422b12f08a50b909645caa2e75173f3587c8416660cb30b9982acc2be616f30f449f20c5d825b178ee883314b3054b17845287d143fa2642d21c150c5e3ffe1d850f4287d9cbc2608e6ba8bc7ffcc22d55178fff8279ccec62aa1177e5645e3ffe7117248bc233413cd71178fff83334c22f1e67208bc7e14a8257e178fff91d9c3e9a174913029a85c2e4269a704f382684842d6a178fff9f05cd34e09e705669085eef4e1e66be0bc7ffcbfce09e7056687ffc3cce1f852373833b411da15ad15169c05e63821f6b34a182f6c3c92330aaff3c7ffcf5ce16c30ffe98e9ca1ce08a50b7687ffc2e6a1d850f4287d9c11ce08290fa297fac8dce67e306769e04cbe261f6b0ad68211c19760c070ed887c0c3d120ceb05b882874112a5713059d830d43d820b54a373dfb8cf00d7ae7868387c1c3ed609eb067d99f8aa5cf08010f95832ac2d5617330559856cc2c160c8b0f85826cc2c321fa9053485664ee060880a873cbc3c495a4c5133f1833b43c921f6b0ad682794d2863faaa3b3c27348f4e17490b768278c3ffe173513029499ccec669a725338799cd5c678070676823b4f2cf67e30ad687dac180e0d0704c385b0c158662590f819389c17a617630b7182874108e1e85067587a1c2cc54a678fc29d3246271526785f8822943e560cab0b9982acc2be616f337d387e145e1e4c51067687a241892) (ReplayFast.packedGroup 6 0x17cd1fab85d8b68031f7d0be685d8c130e1d870fb585bac2e0e0ac305c88f48330031ec13affac00520021f1f0f7f9bbfb60031eef0eef9bbfb200357ff05c882c442bde0a550ad8876443b9e2e9504348c362afff6eff0b7e9fe3c728216fb04fd87dac2dd6177b062397c4c2d7e4c4f174a876443c5d75ff85f887b8c125a0d2d05c8828fc14aa15b104a6876443c560c2f0b998582c5d296eff8b768278c89fe17a90434829a4a9fe17c30fe18208c107e1f6f0597878943efa1e850fb18201493b20986aa7fd69fc3b221fcea27fd9dfc107e0bdf357182b7c14aa15b10588820842f661fb30b99822cc16e60af33c0159dfeb6fe160b32a38342ab6ff08a5058c8346416720c650b52915fc13626c03067882dcc2e66098b0fc59347a8aff0c010b768278cb4fe17c30fe18573c3ede17cd0f4287df419c609870ec387dac2dd6176b068d9f1fab4ff427f0eb787a14e9921f7d174296f4a84ff1f7d3fc75f1fe5d0a7888ae3fc2ffc2bfe1dff0f6b8347c3abe0a7f057f85bfca0fe17dea43fc2714190a571ea83fc5bb42f9a4fbf0b3e82df45c8e1d9ca7dfc2004114a0bff25f19c37ce67e1eb10ed882dbc3d0a44bf0f5f9313cb65e60933f9f8f0dcf23e0881049782104162a1e253def833b4195a54bf05d79dafc15e20ba5063292ce4d87d76bf857687b8c16e617730b99822cc19e60c0b0b15831ac74421769064687f843dda0b23042999a0aa97f32a50b1496f0a897f16ed04f19be7c2dc60ae3045182a8c10c60c633ea15fcfe100208a5262796cbc16320d190440831943b4a0c41334192c72967f6f9f3e355ccfe100208a505ff9780c83be0b730bb9823cce5b21733045987acc125e0b3306798302c13161f8b0f15829ac2f161eab068585ce4110208413def823b43f5a4c3f326f92b7c16320baf05b7997d416721e25361fddc7c139d4c3f845282bb4afbe0c1d0bb4824a42e321da52fef82f443f7216790b7c8248cdb255fdf85ff82ebc13721d8539ef55f7e15da083d061e82d32f7bf0c010bbd87dac2ed62b2cb9efc2fc415da1ee305ff859a4183a171504949f33c12125aa70ad182e8c15c60d1337cf8200c3d7e0a2304ae5077e100208a50678823c495b20c650ea4964b461020cf3052085ccc894d4adf845282dcc11e617330f598262c3f160d0b04dc82c642d4a1ef8b26fc2004994608810b1482f44b4620d18b86fc200417fe0a010ad89780c8f3e1ebf04069be7cf8d60baf265198d7c125e1739252f9717cfabe0b6eb1afdcb64adb27802beafc2bb4e2be17a3060e878a41a32160b068585ccc3d660cf30479999b2e2bf08a5332f82dcc11e617330f5987e2c1a160bf90b5282c62ccbf5b2333368753415e608b304955297e2dda1e850f1285b8c15c60aa3202f5717e15da16ed05ff821a414d21e69049782dbc183a1e850f1282e742dc60ae3202fc218c18c63eaf0ece5be7e130e1d870fb585bac11f667e2a3cfc229417fe4c4f174a824bc2e72499f0678823c418ca592d0fe882c64b29a0baf05348273c3b0a09c5208182dba933f0bff05b985dcc2e6608b304c587e2c3c5609ab053585e2ca93e0a693c5382dbc2b7234a30f4287894139e571f0ba282714175e1fd10f1487ee2a93f08a505ff82c641a320b390b5287694139e4d1f05b7856e43d0a1e253d8f82ebcee3f09c52b8fc2794ce0646fd0fed5ec7e15da1ee33d81878a43c460c1d0689859543b460b4d0f69828f29a3f0aed0f7c82fe4137217a31eac5e47e17fe1e39045c85ce42e320b1904e7824bc18d24a32af0fc2ffc2eaa09a1320f822e42e721eb90aff87b5c121e0d1f0eaf829fc15fe09cf049782b349cd672d921b895b64928d641f840082bb417fe7bef0b6487b24141e090f05879fe3c3d7a0d190585856cc11960acd3eb79ab8c2ded7bef840082bb4b45e5aef0ef282f942fca0b97047782e7c3cbe1f5f2d4787af4159a17d50ea582d2c3e961733045987acc19e615cb04e5823ccb25a0af133779ab8c3d3d66ef85f882bd4b5ca588ead77c7b8c99de1ec306098284c2bae09ff3fc787af4159a5176a677c7b8cfede16fd0b098784c11ae1eff3fc787af4159a75473eb79ab8c127d7f6f840082fc4bade08d106688335c3bae7f8f0f5e82b3411e208f30f5987d2cd5c616573eb7c2bd4f5495d6fbd3787af4a5861f2b065585aac2e660ab30ad982dcc2de609b30566905bac2df31a10ac3505be17e208a5256c999bc3fe208090ea49248accdf352113a09da9af4df0c0121578587c3e3e7f8f05669eebcef5e0841048a8b384d5c61dfb0af7877ac15ea33493e17857ac43b608cb0fc0856cc16163c3704c88773adf5f08a5059c92412ef5f080104409f0bcd5c615eebdd7c2004114a0a010ad887e5459c26ae30b7d857bc3ed60af51c6287f6c3a961f4b046585ccc3d6615b30bd9823cc16160b111bc88ba5440b2082106328773c3f5e78a70b8c950e43d0a1e250f1482d3c13ca09c50f9750abe17e21ee33857824b41a5a0b2d0fdf825fc14121fe305669ac1cd5c60a3eb857d2cbc3e9a78a32e919d51c139a15bf0b0a9313c66921f3f2d978f0dcc25d5b2f85999528cdfb54b2fb49782454ca5e0b91369787cfc159a6576b697c278cff1e78a32097927eaca5f29210f83827ac19f62ac0b497c2b34cc5e78a305c887cfac25f17910597504be59c216fb04fd87dac2dd6762f8bbd8311c9e25662f840082bd481862d2cad17c2ffc2bfe1ed7068f8757c14fe0aff2e175f0be15ea3234ae17d5d3c159a4e6b04009073c1032464f0b9982dcc3fe61d4b0f659973ca9f20af527e787f048e463790a7e7c200417e20aed0440832cc13660ab30ad985bcc159616ab2c96834d419e20af10f5895c4c940a6e4f18405973e10020aed048a82904125217d50578830f4aa26592ca0e7c200415da0bff2e6782804122a754719a485f54167e0c3d31679570cb78633013de158b3e17fe1fa936275f33e3fc2674cae67c2004899e0bc10fe09b00cbc066122a267c2004114a0bff044082ccc2e66))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16c3056187ff5a2c2b161fc4087e1ba2c309e3573087a14ad4609770ed898d7c2cee3db50fc19f80c14edae6184f185b8c15c608a316b06d987de42d661857b9f5bc17221ef6d330c8e842dc5c66185ff87ffd98c21f510f8b8565c3f2e1d57056b85b5c13ae0bd70beb8599c1a661ff50f5c9fe3c3efa0a5704d082b34ba4e6ae30f2b73186114a0bff0fffae48414ce0967067385b9c17ce0817060b8285c2c2e1e170699b068413421f213f358279c16661f33065985acc3bea1733045982acc3d660b730af985fcc109616f30ec5964b43efa17cd360787d943e720cb90bb382d9d46421fff066692c5c3ece09b976d08d3342dd608fb2552833b411da15e7065687eb5ee82cf4117607b68613c61fff0ad1bba8411ce0c630431b46842dc609870ec387dac2dd616070fc3823ec2e0e1d932552833b412a628e70fa1746862dda09e3065185a8cfa85c1a1ea5087af559428ea0df50c34e43f8a1fa90fec7ba86114a1fc50fd4827e31d431fff40509b03c3c721f650f9c832e42ece0b676d50aea86159a4e6aed50c22943ffe09e776508779dde4244bf37cf87d9c11ce0ae3041487f143f521db10ad1858646bd20bf8f650c3335e481aca18fff87d3497c652c30be68279ba9431fff5790b12843ecda4a18ad682d4b894380a1685085f343ffe1f7d77909b03c3bce1e390f9c832e4199ae0a0e850c7ffdf24209e6f050c5d9c16cede0127a5602863ffe0cf50efa951254c4209e6f790c7df4967daf21845287ffd6a4209e70efa85f343efa6c0f0fb287ce41972176705b39cb647fca43710b058782cadb21733045987e2c3be6ad215190c779cdf3e44bf05718239c2b461fc50fd48e8ab5a431fd128539646c18225726da90c5d550a420af553107948613c61f8718968764b0a4354497c90c2b34f145b92185ffb188419ea2e872fc4951243fea09a10aff87b5c121e0d1f0eaf82bfd4c4181218ec287a8c11c5be2185cc82763bc431ee305ff822e42e72092f04e79052ce14e511aeb10c228c15467d42f310c5b349a4da62185669849b8c4309330b768278c17fe5e1f77e0b5f043e9a82210be187f0c2d26171d0649877fc107e1eb95a006088617fecc210bef82f7d8a8249fb20978278b98430bff6a1085bfc3efac540ea10c2ffd7e82c541066687afd30422e850bb5bff0415d59821d41087d952041a821f620823b419da67e3726087dad698190218600ae2043ed6176b43c099f8bff831f6b0b7585dec188e5f12f7e0c278c17fe0a0f048782c3d27820cf6ebe0c5bb413c60bff42a085c843e42abc10be187f0c3bfecc01041f6af0613c60bff66e08315c19ae1ed749e0c7ae58a82a3c1863eb08042df61efb172382e443ed60ceb0f66bb5039b830bff6da0a6305d6820bff5860b15043abe0a7f0bef9f9ac16661f33065985ccc11660ab305b9857cc2fe616f32c968300417fef2c15c4087dac2ed61f875760bdb054f01aec1f620823b54d820cecfb60c2ffc3b0a1e8505d79784c16dda6c184f1beb04162631c0fd60c278c3b2616530ea9879242dc609e5159a8761be5830bf105ff87d941172173976208273c125e08ed067687eb4195ae4c15a6087daccfc64aa56fa06d3062dda0cbb04c3b1103c98309e30b7d827ec3ed616eb04c38311c8d2598c185ff8587c1a3e1eef0f5c8b91d8401b0c185ffb03042fbe0bdf5060cb91c59c1c0c185ffa1d042dfebf419723b9d03be830b3f0f5fbdd041212cf41be4187744954df7418452830943d6208910bc479d062dda167d05be876730e831eb91723b28058401db4185ffa2d05d68316ff05ef87ae594018b4185ff85f342fbe1eb962a08273416c62ce1178785bec3ed616494ea0c2924cca1ed418bbd8341c3c0e16490ec887db46c420b1304a98290c1985c5418f5ca02030a830bff478087af5d0821e390fb2822e42e721eb904e7824bc2bfe1dff0f6b8347c3abe0a7f057f85bfc2fbe17cd04f182ffdd88208ed0676bc9043d7e6f9f33f1856b42dc60ae30fb5826343ba60cbb0ec9824d4188e33a117427c90610024c4f28b196cbd788208810be882c54185251a2de20c2bb42b6208697a407b1062dda177b047d87dac2dd6176b0b7d85aec3b0e2e856220c78d4126a16e3057183374117a1d9cf420c2ffd3e024b836440877fc1a3e1d5f053f82bfc2dfe17df0be6a520418020bff25f1a5a045d0ab8810fb58256c2eb60d3b0fc3aee054f031ebf2f89a1e07b102f9810fc06ee0610020c010b7682ffc989e5b2f044087b042b621f812701be604954ac5810478b72043fa217a90534821a4b8be0baf05b7824bc82561e2505aa85cf490fe27aae2c0c2dcc69c2f180fcc0c300411f60cfb0b75827ac2d760b1b31b9824d3e3030aed05ff823b419da4aa50fd6832b4167e0a5505a6825343bba4f270bce831743f3a0d152d7e8774419199681840082ffc2ed60aeb0fb585bac2ef60987062392a94be260b3f0f5f9313cb65e08810ad882954b8bedc8105b985ccc2f666102ee40c229415da08f106788774418caf481ae6e8586418ba7cbcca40c210418021e910fc085dadf1031f6b5c40c5dec5581d8818600823ec2dd616bb1a30722062dda09e3404085f0c3f8616930b8e8324d8103b401041f60206ff1e0bdf2de9a28045d099f0185ff8335c3dae1dd73fc763c06b8fe1eb953808315c19ae1dd7213f69c07b6021e5f0faf82a7c3efa5a8eed80f2c043d8609ff213f87f7b960308010600a6005f4021eef0f6f8777c107e0bdf32c3bb8041902fe01044082ccc1966173305598b38416e616f30b7d857ec95b2592d19a087dac13d65b2f0578878ec10f60d070fdd85b7c3da215d11c5c83034139a1f8d0f5182abbfc03de0104c887f3bbc0372d9276c9ef0bdc030c014b00821043f0215eb0ef5877ec59c19601840082204b65e56a338c685b7bf403820145008ba159402c2010be68b91b94031f7d2de9628062ed615eb0fb5877ac1a0e1dfb1490b080672827f8ec100c5bb413c617c30fe185a4c2e3a0c935a00730063efa) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1fe704db87d243c6608a50bff9c1ac19ea17f50afa8577c3c7eb1310f5e94b0c137a1f2b0b5587e142e6615b30ea5826cc5dfaf9514798826bc2e0afb30c798e54c46842e731616887c95ba61e73184f1b37442b8a3cc11b0e7ecc613c6c5514a988d085c662c2d11f9ea2cc619361f6b0b7d8581c3f0e8e30f198fd4c59a6209656e98b88c47122fe30ee98c8975c4621f6b0b7db48c39a63cdd10f9282793ea630c3b0b7585a6dc461953184f185dac11d60aeb0af587dac19d616eb0ef58341c130e1e070623877ed46a1b131f76887e15886209656118ba8c43f12f630ff18c278c2ed616fb0b0387e1dc4622ce14718fc7443b25f63184f1857c41936099b0fb5877ac2df61f870bc38764c3ca62ce10b717a8c785a2225d0fb585dac2df6e2316918c847524632ce11a5e788c6180217ff1466708c613c634210bb5823ac15d615eb0fb5833ac2dd61deb06838261c3c0e0c470efd8b38546a1c4318b768278d3fa2cdd10f9282794595a1fdb061d828ec2ba61f6b0b75827ac2df6221d0ec387c1c59c2344d0bae85b8b3fa308a50bff85c8468421d510bb5823ac15d615eb7ba8af3443ed60ceb0b75877ac12de0c9b0ead87f6c180e0d0704c38781c2ab61dfb0682827956aa20b991670b4544109216d90b7182de413e1cdd184f1a07443ed616fb0b0385a1c3f0e2ce10ec9bc7442be20849063882794595a1663061d8d5345b3df1d18b4d8266c2dd61deb0b8385e1d3da20ae2c0e8c326c3fb68f510af877b463b269ed1eea885b8bdda317ff0fa687e147fda0bcd0aca8752c169608cb055f85ccc116615b30b0a82ccc19e6170b0b4587cac3be60a8b05858bbf453faacd11e1b8c69385a309e30ba982c4c4065bcd18bb587dac3fb62890f668c7e242de1acd1845285ffc3f4a08650552856941a0a096f7868827142d9e31a55c68d6e6418daeb50cc68c278c13b61f870602a234610c61d92f868c200418020bf17ba88d0843d12090957a887b44126259830fc087f84aab5af518492831c46e698f51842482793eea3176b0fb587f6d2ea3092504f279d463dc608911a4385dd44dfa16835ca876d462e220bb10bc47ad46100208911a438bcdc4dfa4a3304408300c10220b58d1a8c2b8c2dc6dd510ec98b4f46479dd518b768278c14a61f23046187674170628e6daa8cb38415c616e31473989641185c5518fa6a654469d9f9518fa6a654372a30d13055689f0b32a317ff0ade826f45985c951845282ce43e8a52e6d8a8c20444b91d1518bff826bc69da254d1ec670546114a17ff0fff829c4110ace517728c5d255ca30b490ff373946e586080105f88278c17fe17ff0fffabe441a020b010f70827843bc21547066387f1c144e1f27065387a9c3b4e1fa70f5c834cc3fea6c0f0f5ebb1441342a3c104937b147e0a21f4d0be682d8c139a0927178785c9c1722161506939f5bc15ea1d4b05a585ccc116615cb04e5953dc8bedf0518fbe8b384124e16fb056687dac2ef608ed255287eb41a4e45f71ee09f5bb5f230bff0bff87ffd0b220b7f0fbf823fc19fe175704078303c103e0c1f062f8297c3b7e0bbf0ff39a28d07220cf50bfa857d42bbe1e3f04d0a9883072317ff4ac885ffdcb22ad910566a36435b231ebd0f1990dab1b2317ff3aa39f5bc17221e3ecac8c2685cb2315df0f1987df486d5859186008278c17fe1fff5d88858b42e5a08ad0aab82d5c17ee1ff70bf785e7c10be087f063f859fc2afe1d7f0bf3834cc3fea1eb918c385dec3ef608fb067d87dac19d616eb04f585dac2df6089b049d831ec2d761d87058d87c1d5922172104d085d4413be6ef50b088e5055e221f810f66856448505ac91845285bb51e22af1104ef8b384158616c34848832fc2d9af3e10b1f85e443b060a2f0ece834e412060acf2dba9d25ca585909186009f1ad7e221f310fa0835042ea1bf11860082e3441725ed731b96bc465d0a394124d363c463e9a17cd04e68277c197ef3e12627858fd5222179105176ec46180216ed05ff87ffdcc2215e50ff2820542f2e1f77067785bbc3f3e095f0aaf82d7c11be0cdf0f73834cc3fea1eb97b08b14443e9a17cd04e685a7df2221d9ee288e8445e222169efc88fcf84989e099f0bc885f3d5223baa12e9196cbc786df1118566aea84ea8e7d6f7088c2e44133da1118fbeb0446186a0cbb0b5d87dac2dd61f87047d85c1c19da5f132d937d8462e4209a10b4f85f3473c1e6118584830042dda0bff0fffb1984159215c905e485c5c16ee08f70bfb8583c3c1e0d0f0b8787c3c15021e81068e822742ace40a3069987fd5afc2172104d09f9ac15ee1f330659822cc15661e8b0f8585f3413c617350fbeadf84df3e7ae7056185b0c1106b1612713ab9842ef61f7b0f4287dac19d609770b438281d87c2e561058987c0b6fc330e9156075f879bc21f4d25f185f34139a0af70afbbcf8575424c4f2d9787bdc786e17910b3b7cf8615eae620d9f0c5cd42af6177b0bd6833b347c31dc50ec970f86114a09e30bcc8340c13321d930fc1afa842cedcde184f185cd58bc20acd066682bdc2bee1f7d5db071786ea8e4be34bb0857dc989e5b2f48f0b7b843f0e1f6b0bbd8341cb64e0cecc8f0c7af43efa3c37057b859dcfade17910f7b77b870dc20cfb04f587c1c1586c6e1057baea84786e7d6f0b3b8210c3dedc6e18baaa13830dc30ced047687eb515c21f6b0683aab862d864e27056162b8617e208a55360875943b0a1e850f3b825dc3fa21db1047882dcc2e660cf305f9964b5a9c2090904129f373a9c35163341d96c9c14ee54430f6c61386114a09e30b9a85dec3ef608fb067d87dac19d616eb04f5834ec127616bb0f83826542d860ac3061a82d542f0608430ec9859dc1a060d391e1bbb28414ed976184f185cd50ac21ebd296182bdd76c37ae737cf85b0c1586b1612713ab9842ef61f7b047d875943d0a1f6b067585bac1a76168705ad8281c2d76e561058985e0c3e060b550b6c829443c69e56184f18764c2cc6464ac2b0ed9843ceed6610fbe9eb9cdf3e) (ReplayFast.packedGroup 6 0xa0705438296c3b0e0a3b067d8221c2d321e990b6182b0c3ed24593147387ca41a0609a30fb174f2617e208a50ba885f858b92b5c90f4c87f243e520caf0fe89b60c3f721eb10462824236b930a5b0b75830ec2e0e70830b617172617e208a50ba787a24b62e0908cce4c22943b621f710fe88774413722bc12d53831b4104a17a360e4fdd0416d21ef8ff64c5bb413c64a2d05fe97733dd930bff0fff857fc3b4e0ba70f6b8275c121e0d0f068f82c7c3abe0a7f0b3f8285d6112701d05dba71243e9a1785040082fc4114a0bff04e685f343d7e17df0b0ab83242e420b91059f99bdc3a960b4b0fa59d51c2e6608b30f5982194154a15a55c64c2ccc19e60bf30ef9823ccb69209090f58831b42ee2db5129a678326180208a50b7682ffc2e6aac494f248786c1a3636510fb585bac16de176b0add876ec2df61687052d8761c160a1db1059a87a642d32b54961a482cfc4b021f810f54876743e7a0abd047a70d26180208a505ffba52459e61f810b54832a411d20baf60a48273b6a9316ed04f182ffc12da0b3f74a48b3cc143a0add0fb18774c2cc5e949845285bb417fe08a90f5482aa4139e1d9d05d7833a582931fd10fa2824bcdb061fc52289679262c92aa490fb585dad98921f6d060085d443d220a490fc0823043d3233b3062d8279419d61d7b4e446a9262ef69d40e524c5aa415522cf2f924c7cac195616ab0b9982acc2b660b730b79826ccb25a2f453a53671262f0aec498f44b112358931ebd20707312611f60cfb0b75827ac14b60b1b1d48791262f0aa6c0d224dfb0c1101c4498b768278c17fe1fff6dc487a74133a17c30fe1878742e261dff0f0ba0125c0931d4f5024f0545bce2a070c024c23f411c6bf8984c38561c3b0e0b870fb5833ac2dd609eb0bb58281c2e0e165b1a428cd438f131fff0eb3b0545c111bb89d038830dbb7130c010fffa822551129e890b4087b9c2c9209e3047685dec3ef608fb067d82bec3ed60ceb0b75827ac3bd616070fc38226c140e169b0ec387c1c2c760b91052482795131208fd056182b8c2d8615d31278626263b1ec1510f9b876443f1209f10458827143af215c520ec8a39c11c59e89860085bb43ffe1649047685dec11f62f0f0fb585bac15921dc90be48331c2e2e08f70b0785c3c2ace15f704ed8296d25120a49714464a2611fa66ccf144c2e443b221f890f7b859dc3ff2ac8904bb6722613c617351f246b226114a0c7760a883414106e717905b085c8415ee0af50b0a823342b2a1dd53f74ba226cb461d4ad444c2ffc3ffe0d0f05afa7c2361130bff04a7bac25c113e67150386822617fe1fff0506a9fc596120d0f4f84c285c2c9208ed0bbd823ec440a1f6b0b7582edc2ed616fb0ec3bac24690a0a493890a6c262efa3d46f584c2ffd82a2094ee584c5bb413c61fff62848559c5e1e24ad2628833b42ada15ad70b88764c3ed60c47068385bac13f634cd16709935c158616c3059e8d3c38a130c010b768278defe21fe960a88592411da4c510bbd87dec19f60afb66f882b242b921dc905e485f24198e171705bb823dc2fee160f0540820dc3ed60ceb04f5877ac3d7a1f7d38bc8276c17761f870b2382d6c2fb6093b063d87c1c2c760af71c5c85c85601215ad0ec987c943f12080104529aa643ff21ed10598825dc16220b910ec8879dc1a0a1ef70b3b834e4435a1fc50fd48d4642c163a990aca85ccceb75b00984f1a3fc43b261f2504f28303441721d8d05988798c178a1fd305288590c13b18ff184518ab6befe316495bf8c23b498a2cdf1047e831db4fe30c010b7682ffc3ffe15e50ff282054182a159d051385e5c3eee1f9f04af82d7c11be168104c0824743e3a1ee77cf88763c11fa2ac166f8c5dec11f60cfb0fb585bac13d61f870ec387c1dc9e185f18eb09c5e3f3e309e30ff4b054540e2be710b4f8ab042ef61f7b047d833ec15f61f6b067585bac13d61deb05cd8256c2eb61f870b238766c16b617db063d8281c2d361d870f83858ec1722099f057a9c5e42e42e4f10f5eab3c4171a1d8d05988798c11460ba90ec987c9413ca2f2705e28590c3f060a515f106b3c613c6e1710ad68764c3e4acf71527882793c9e3ae610561693c62b2a08010576ad5c42c160b0b73b885ccc2b660b330bd987cac135608cb05ea9f5bc3c2a0915052683134183a78a70440820843cea0a3ce7b8c22942e0a0d050657831bc10c68120f3b8c200415da160b058585ccc2b660b330bd987f2c3c561f2b04658203417aa1e15048a830741102ad71354c82cc416221d9126c88dca418ddad718658831c42e9a17a306376d5c7b2e208e30fe9856343f0609f10be7831c4435a0c6eecb8c278c2ba60863066196cc418de0be90bac886b42c7217cef0b8c278c63821e49137c605c62c2a08cd337b6f9c616c225e0ef38c2ffc3ffee671063385f5c3bfe1e170699820b45a722ac0f338dcb0c17fe1fff4538833941a6609d7058f859fc142e6299175c629c617fe1fff2322a89c4163e55d90573689c617fe1fff6c388599c142e94713fc7671c62d36ec718b75823ec9549cc71860087fac193608e10510827c328e3082d0fc28b3849a3216fb0fb58326cb7add871c8388fa546842176b0fb585dec105a1f857958823b320e30bff37138275b40e30bff0fff87f5c176e1eb7059b87cdc3f6e17370bdb834dc122e15b70b5b87d1c1a2e1e670ba3834cde3621ff50baa9fe3c3d7ac9b10b90a96c4114a1735167085bec3ed61fdb0abd85dec3d12e5b10f0285c141a0a1e37049b8249413ca15c50b24931446861e5b185c89a2eb4b6309e30fa68b3842df609fb046687dac2dd6762f055b726c741821f4d38ec7c6c613c60bff0fffa7ac4176e1fb7045b8799c1a661df551e09c41b3d630bff0fffa5ac4142e1e1704f3834cc3bea427ecb58c2ffc5d0ebab10eff85f7c16c23e94dd58c34cc105a1f8538bc8d08416c2083f3a647cac63c9257e8d958c2ffc2ffe1fff05bf87dfc11fe0cff065382a9c2eae1f5704078207c183e0c5f052f876fc177e)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x75470f0a82454fade0c1d572c8777411020b330f99832cc2d66398f0b99822cc15661eb30f5882dcc125616f30b35830acb25a0909040682bc42ba21e4d04d7821b43d460d130fb182e4d11a19e5986239ab348021ae598ad8adaa39cb317ff055f85854145acc290b3d825ec2e4252a0e32cc2fc4114a0aed05ff87ffdc5321dff04eb8343c163e0b5f0b3f82bfc142eeb09066482ae43fd2b5e9067a951242f0a09336cccae6642e422f450b508228416661f33065985acc2e6608b3055987acc16e615f30ff982e2c3a960a2b043585fcc1416084b049585bcc3b160c2b2c96bce64139a1ebf0aca858557b3215d505b7856e50fd20baf0f44824243ba216ad0646824943f3a0b231ab985b148d4e09cef9ccd2285bb320bff0acaaf6643d7e080d51f49e0b4175dbd998b0ab5063bb3309e305ff82dbc2b72ae99057185b8c18c6086368d08764c175e08a30f5f858550fd1b999d4ccbc663b333ac494d848da046909a99985ff8273566d21ebef8ccc5bb413c60bff534c82dbd5d320ae30b718318c10c6cc290b0ab58843d7dae9984c382e1c3ed609eb0bb585bec2cb63485162869a6610020aed0aca9d51c3b62cc293eb79780c3c2a09150b0a9fb0c586608810eee8e63bc5331fff0699b98642cce1567057387b9c2fce08170f0bbd26399331fff60a88759be933f119067a951243dea89190ff485e142d7208fd528cba2642e92c618f44ce4264195616ab0559856cc2de609b324a364267d6320cb3055985bccb25a0af10f6897f0c3ffecc29256c96cbc142a57130ef387d9c139a1ea33e358261c2b0e1f6b067582eec18f63e84f58cecc64428e1d4b0b99833cc928db319840082bb4928e0cf3057985bcc2e6608b305598752c1256082b728c82204172a1dd50f0a858553c320c1cf28cc24559851a51985b9823cc2e661eb3059987f2c3c561f2b0fa58bd1562318919e0a894123e23317495af46c46610020aed057a8851d98521e15048a85854183a08814f0cc20342b625a02d70cc2ffc2ffe1fff0b7f85dfdcc320c16cb0cc5ffd25d1e619866487fd56bd1c6198fff85c845e8a16a1045082ccc3e660cb30b5985ccc11660ab30f5982dcc2be61ff305c58752c2fe60a0b042585bcc3b16592d69f485855e03208e76a0cc2fc4114a0aed19a4876c43ee21fd10ee8826e412125aa70636820943bbac1c8f80cc278c3ffe0cf92008856e50fd21f6732088216c14b6165b0fb585bac13d60c3b05c3a5d4412ca15c572908764c2d4608630fb161fa617e208a5258b87f443ee21eb104848a344118a0923069487ee3a7d31fff0ef38273445dda3e9be358261c170e1f6b04f58596c3d32ca490b4c6b7a62ffe1fff05bf87fd4102db5e985ff85ffc3ffee1e90b7e8269c15ae160f0f0f8257c10fe0aff0f7f82dfc102e1eb90699928b582a2164ef0f4c2ffc2ffebce9067285b9472021f87062387dac2dd61e1b042d82bac13f6c6e96d748297c1a660b5ee374c2ffc2ffe1dff0699833fbb5d317ff0fffb0ba41a660aa70fab8303c3fcee2e94974f0544149de2e99a428b01c7521c2e985ff85ffdf9d309330fbf6f3a617fe17ff0fffb93a43bfe0b5f0b7f87dfc142eeb09055cbbb23c9d317ff0fffb45a582a20c4f04c782a5c138e1d670f278763c4a220a4f0ea7831dc2a9e0acd6db487a143b0a168f0547b3da45e8a1db10f449f4239ed3080135719122415ea15953aa3b30a43b6256a30fea82454bc06a448edb4cbc3c712ed369357185e3ce31a1f8f59b4c58559851d369845285c845e8a718d0ba882e4416661f33065987e3c2fc21d910bc785ccc11660ab30b0abc924191e0af50ea587b2c3d16166b19a487af4bcd6088f049c97e0c3f6a1649227b745a63fd216b90b768278c3ffec3a9633487a74133a17c30fe185a4c3d260c670beb878742e261e170bc2b21a50091c6698fffb49a4104e1d970bbb85bbc123e0ae70bc2a29a668f21fdb12b49448ba4d316ed0fffbf1a4153a169d0ad3a7aa3f8d31fff763487b9c159a8868f634dcb0c1a1217ff0fffbc1a4181e15670bc2823f52512085b052d87dac2dd61f87047d85c1d55c2c8698fa6a21a61722d5a8f834c2fc4114a1fff0566b56a4b5e21785047e928b4c32624ad21b58585c928a6ae30ef385c845e8a0b330f99832cc2d661733045982acc3d660b73042585bcc3b16592d63948278c2d860ac30bc19e3442aa64992e1d4c5ffc3ffe08a705ab87fdc10be0bbf063f875fc2fce31870bc29430bab5372c30b768278c2ffe1fff7a54b06a43d3a099d0be187f0c2d2617d70f0e85c4c19fe1e170adf85e14139a8048e0d4c5bb43ffe8ea9054e85a753d5316d7060b85e1411fafec8c754c23f42f0ad6a8db54d780cfd85d6a98bffbeaa410ae0a5f0ecf827354fe1faa9868485ffc3ffe8aa9047f8303c8cd61fe6c554ef2a4cd9a15f7042d827343ed6b7f166f8ac585c8920cecde54c7ffc945a9ca98ef3827343d12cb08e654c5bec3f0e26e0fa54c2fc4114a17ff0fff828342c2ad9290b338559c3dce1fe7060b8585c3c2e15e730c985e1411fa2f0f1256b30a42e422f45254982ccc3e660cb30b5985ccc11660ab30f5982dcc109616f30ec5964b50652c729868385c1c3ed616eb0b7d8296c58a21699047385ea43b621f710fe88774413720909041287be3065316c30561ab4a43ed616fb0fc38bd235a5316ed04f18216c180e1e993e098237413f616eb06239164c1a0608d91170764a61a1216ed04f185e1411fafe290f4e826742f861fc30b49878742e268129dfc487d8bfc5316ed04f185ffd24520c0f0f0783474cd9a085b062d8296c3ed60ceb0b7587e1c3af60a07061d823ec2e0e16c305619164c1a061d9305e9892843ed992298b7685ffdfd920a5f0aaf8237c123a099f561485c859851ac29c614b30a6ea8e66f6c614cbd1411420b330f99832cc2d661733045982acc3d660b730af982e2c2fe60a0b042585bcc3b16592d4ce4831bc2b72d3c90f0d8246c1a360b1b0b8d87dac19d616eb04f5877ac2c0e) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xab050af28289c3c4e1797042b87ddc19de16ef0fcf8217c14be0b5f046f8337c2d021ee70699b6c153b7208a50f9bbf4e410ca0aa50ad287c14195e08fd4b82bc21418b60a5b067585bac2c360d1b061d85c1d0b721750f842c7a643e52174f762485f34139a169f0ecfb1c145e8a08a10ab882ccc196617330559857cc2de6d7058f4490e0b2e0b17210bb085a7d8e0bec4904e68767d6172e110ed82c7814170aef390f9b6ac16e5860bff0fffb0be5e5f2d6f905338599c12ce1567067382b9c2dce0be70bf38205c142e16170f0b8551cc5a609e7677cb4015840a7299047e830049526ee0560828341c2e0e1f6b0b7585a6c14b616990f4c8b3cc158222d0e082c5b0c1586cca90fb587f6c2ef6ad28f702ec8143ed616fb0fc38bd2418020b070b83833ac2dd6089b0b4d8296c2d321e990f5485aa43f020b210af8887442de1b2058b768216c1a0e1e99046e85b0b840b16ed04f185dac11d60aeb0af587dac19d616eb0ef587f6c2ef60c0706838781c188e1dfb1f709678cca0e16c305618ed148b260a1d052182f4c2fa638a8e802c22943ffe1e677e9c82194154a15a50f8282c1411fa2f0f3a6487d9c11cea1f90b90a9fe42bceb0b94e5469fe618028df90b5185aa5c7f21f6b33a182c1c2e0e0ceb0b7587b6c18360a5b0ec3af7e3c7f30c010ff58216c2db609875efcc32643ec616210bfc87d841a821f78c6fce17e43ed60c07068385b0cf686edb904b687db30bf316ed0b7d85fecce861d9d0b8385ba43b060c630b759268c18360a5b31a687d8343f34a9332089004410b60a5b0fb585bac2df6170717a473be63ffe1e0505c2b93a43ccdd6f98b768278c17fe8af904ce85f0c3f8617d70f0e85c4c3bfe1785047ea04a315f3b17977647cbe62ffe0cff06078307c177e274721b570be62ffe1fff06728e4058dd21f87062387dac2dd61e1b042d82bac13f609330fab8303dc5d21fe6c27cc300417fe1fff0fa6b39e5a2f2e0f90bc085b1c1a1e1f0f0ab3834cd62f1e0f985ffafde43bfe0b5f0499bbb237ef30c010b76834cd76f21fe5040a8789c10ae16ef042f8337d8ef2dfd90b4f71de7f6f20acd0f9b7ede6170aec48ddbcdcb0c3ffedd790b3382b9c2fce1e1731698279c159a1e6705c2823f45e1e4d19130292f5c19d9dd798b768278d62f217c30fe187e9c3bae17d7058787c7c3ebe097f0f7f878742e3a17130649b25e43f6e89796040725e6170a85f0c4bcf93a43c0a8048d8bcf41e550f1d1798bff87ffc19fe0aa70fab8303c14be1fe7380e826dd77b20acd75ec739e62ffedc794b3ca5865acf3b2b10527659e63ffef2790699ba9e43c4e08570b778217d24f21ee6f53cc7ffd40921d6704e3a09e3e4f30bff0eff82d7d61119279c13c8763d82a2c4790f9b609e740921d4f683ca11e3b8f30bff0bff85b1c112e17770ffb8303c1a1e0c770699b0544106ec4798fc2bb12308f3a04906278263c171e0a97743cc7df4e20da879b169adf659fb20a57057ba1f63a0f317556fdc821142b2e0b770bf7928b540921e8eefdcedee43f2e08f7057785e7c945aa0490ac76dee7f7721f510b8b8265c2aae4a2d50248325bf7730c010b76abae4159215c90ee482f24198e08970bbb85fdc3fee160f068ebd6e418eec151041bb76e63f0a9db98416bb123db7309e30b9a8254c3e058db98fb5acf83eb73f9b905c28758411320a5b0b75823ec584185b9ffec85b0bf37308a5041bb93a43c0a1f050f3b823f525120c5b052d833ac2dd60b5b0503830ec11f617070b619164c138ab5c90b6c6bae72d720b470fe387c9c945aa0490f6365ae72972a0490aa78593c10ee084f06278263c152e8ab9795c82b3577118ab9c95cbcae614e24909280e74ae668423e94c95cc22957712e4e90f0282194154a15a50f829c6343f1e6d430f5e82e442f1e71d96a5cc5c85617194b98ff4be2e43e2e1d7705fb928b3f173c3a9785c8765c3fde26b9059bad7a43c0a9f38f85cc34249459b0b9840082fc42c2a66f70ea582d2c3e961733045987acd71919f39c534928b3de7316ed05ff85ffc3ffedb39054e8569c2dfe177f060b834cc3fea62d3570c82f7bb6730c0105ff85ffc3ffe72c37e9c82e043eae09d70b33834cc3fea62d3632c8295bfa7309e305ff85ffc3ffee6390baab196416fe1f7f06078307c14be0bbf0ff389d1dac720cf50afa878fd27b217855deca2b6412de9e59574c82b8c2dc60c6304318308da3421d9304d78228c157e16150fe8b30a4db062f450f588a343ac73e1e90f7290dabcc730bff0bff87ffd38721f7f06078297c3fce15df75ec85fd42ec20ce50f728e4047a621f87062387dac2dd6085b0575827edc5d19c39849982ffc3ffef43905afa7f63e8731fff4c1cadf659fb284391743877d413cd84398fff98b4c15ee87d904f3660e6180216ed0fff87f94102a16ef042f87b9c2d3e1ff50664833f42f9ac110ffecc5cd4e1060d10efecc33f582219fd9850b833245d0eeec8e7ecc7ffc2fcec7d904ef6df6617fe1fff058f82b9c13dec7d9974398b4b0fb30cc91743928b377b30bff0bff878cdf9d1ebd985ff85ffc3ffe1f7f0ff38577c2fea6a6ac9ecc200415da15950ed8a576598525d233aa39f5bc3c2a09150b0aab964183a08810bd18e63b2bb30bf1057687b8c5e8a16a1045082ccc3e660cb30b59826cc2e6608b3055987acc2b66097305b98752c3d9617f305058212c125616f30b358762c185616ab2c96af6643ee2398f040685e8c1746442d060e8344c3c621e150f568200c19121fb4c56cc2fc415da17ff04b7aba659cb20a0d0acaa7965e6b22f450b5082ccc3e660cb30b5985ccc11660ab30f59857cc3fe60b8b0ea5821ac125616f30ec5830acb25a15b90406a7d641212af590f0a82494169233495dac831743f3a09af0ae8829e33eb30c6d0f58825335eb308a50bff824941692bb5904d785744118a1fb9063c834a48d4e0d22ddacc278c3d4668110fb18279410c68b598ae28764be6b3080105f882bb43dc609e30bffb30a4ba46) (ReplayFast.packedGroup 6 0xf4e549f28799b602b09e305898228c2dc609870fb5859258d49ffe58bff87ffc11fe0ca7055385d5c101e081f062f876fc3fce68a321b5857d42fea91854a988577c3fd2348551f48ef3c135e08a50bffa8f94136e93e58f82b8f96159aef38d1f2ce7d41801c3e5847e8b38412fa16fb04fd87dac2dd6177b0623ad794d1469184daf2c278df3ca8b850676855942b5a352d0ec97e7971f4a89190ba187fd43deaa9e5c0d2aee2393cb1fff7032829c569cac445067aab7a51f4a86e5047e87df5230a50490ffa97e24a8921ef578d88299c12ce0ce70b738585c2a8ec1a50ef361b962ffe1fff657287f9d230a1d611de78b94395cb1fff0ffa97e24a8921df50f7a8299c12ce0ce70b738585c2a8e1de704f3a54c4119af4e57c9294123e9cb729911776d3963ffe1e39128893c8cd1461eb90f9c832e414ce0967067385b9c17ce08170b0b8551c3bce176705b3ac99596ca1ef536ac855b536caaf650b71bb1c43b0daf658b768278c14a61f230b29833b42ef60cfb0fb5827ac2df61f070ece8760c3e859b6584f18764d1b721f86e5b2c7ffc2bced165067a877d413ce161556b268d963be209f1663885c841962084165228cf849625ad65845285654119a48c319a48752c169608cb37d785ccc116615b30552856941666170b0b4587cac15160b0b177eae343a2cb09e336acba9943ed631c10624bd9942be2169b04cd85bac3bd608fb0bc3bc993eccb17210fffba9943ed6176b189c8279c3d121615046699bddd11244d8f532c278c2ef6098759f0bc9967e3e0cecd932c22943ffe1ebd0ba18b3843efa6d590b7d8279c3f5a1f6b0b0a85dec119a71d9255285c842bce54b9057a9f5bc2b2a0aa50ad285c143a960b4b2dcc85ccc116615cb0535855cc2c561eab73a8781963ffebfa50f5c85ae599321e66dfd2f11151f4ab7a5047ea46151232bb88c7d2c5ffcdd9a0aa6dbd2c22943ffe9da52fc4951243fea1df50f7a8299c12ce0ce70b738585c2a8e09e70ef38799d993216cd0ff4bf4e410ca0aa50ad2b52e445dddda5e8a2a9b133b4b08a50bff87ffc11fe0ca70bab8203c103e0c5f0edf87f9d230aebd9055f826dc3fd216cd7e9c87c14160a09af04b7aba6415c616e304318318da341c1a58466be493034b09e3595287925954a1f25635287dac2ef609870bb6856b42b1a1d930b7188cb4188dc6a584f185bec3f0e2ce10ec9856b41146a6610bb672a963e4a08496292827c3654b90a55c52b0a943ed60c9b75a270a9618020bbb0b7d8303459c2e4a55a92ab495ca421df10ba082a8c3f1a616f0b71792962b5a08a3365085e342dd60a7adc52ec2943ed616fb0b038c70459c20c4978e8827c3614b0c9b0624827c3214b0d310598859256e4a176d0bbd823ec3ed616eb0b7dab4943b0e2ce12fa085b8b6e4b0c010b9a856b42b1aad250fb58286c2b361d5b05ed87f6c130e1e1104f285b8c178a2ce106a1825f413f61dfb05d485bac3bd609d90aad857ac71ce0b98d692c5bedca422ce121ac8fcfb6a4b0c9b629287dac2df692317290714961936331d75227e496105ae64504528278c3ffe1f85661287af459c209430b7d87bec13f61f6b067585bac3fb6177b0f238311dc44a09650f449c7645d821721191a95f64169608b305d9aa8941a0a1705047387d9c484e8b58d512c278cdf721dc50ec9855b42eda1f892e0c78896114a1fff04f2b34c4124a0b250b908239c2ece0d053f74730972a6284c57522830042dda1fff4962b871412ca9fc50473831c42be209f14a62835043f0216215fe287dac3e360987045882b8c2dc60c631f578cf337f8b08db04ed90aa33f8b08a504f187ffc19f2b3c504c38761c3ed616eb0fc38764c2b8a6ca10ee287d9c6d1e75390b9082ce41052543964a894b0b678b08a50b768278c3ffe0ae30b718568c3ca61d930fc38211c3ed60ceb06038341c3eb61e870b318565413ba0cbd059e8230cc4b217590b1c85d9c3f8af1c50b908da3c677df1c5bf749611c2f621f113b787871618021fff66e885c854d8a092505928212411ce176704f89fba41a8209bd0fc087b042b2a5846d362c278c13ca2cad0fed830ec14761f6b0b75827ac2df616070fc38761c3e0eded0c962c22943ffe0d050b828239c3ece0c710492827c5298a09e51656830ec18c616eb68d0928a3298b15c50f3c875e4c52e98d0c262c278c162609e30f92b4515ba8a1fa30ae98774dbe8a16eb05bd823ec2eda9c8913c7b5d144c7e75d70ef877d162dda173504fd8761c3b3a16e30bae82a8c727dd74585bd823ec2e0e176d0461a72244f1eab450b7185635d68b1f8904f86ad162dda09870ac387dac19d60bbb729090d6418f60c0d0bae87d741a621f8ceea2c3004699a0ae30b758261c2b0e0b7b047d8311c128e1f6b067582fec5e4ee52118e09ed043c86176d21aca722416821741055187b73a28b09e50fed820ec18760a3b0fb5833ac2dd609eb0b7d8581c3f0e0a070ec387c1d648a16e3312c8d133cc8b0cf30b7985ccc15661d4b0659832aca58657d8f522e2cc413c5aa458ef5882f3948b08a5069c87ea42c31b2458b768278c13ca2cad061d828ec2dd609eb0ec387c1c2dc6dd510ec987e8c69e2344cfa22c2ffc2ffe1fff0b7f85dfc3fea0c16e222c5bb413c60bff0bff87ffd170a0c9d054e85a74132615930f538569c19ae16d705078587c3cbe1fbf0b7f858742efe0c1706998332452420d070fb585dac2df6fb850f27b0545a5721db6fdc2dc074c5a61db705efb98643c0a2b477f6462e162ffe1fff7728a13e52d0a91857b42b7a15830a0d335cc2b36142eee16ef50248263b9b0b1fff4ac2b161410aee9850f73656163ffe089774c28559b8b0ba04963c482a5dd309b9858ffb8217d40920c4ef4c2f76e5c30abb8960a88763da0f2e8796742646172c329e84f0c2c31dd82a20836e0c2c30042b021d8150248271bbd0b0bff574267a162ffe0c0f6b3c6ba161a1ef278e742c2bdd40920b8efb42c5bb43d3a099d702465a1618020bff0bff87ffc3fd2))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3080dbbac2ffc2ffec7750fbf820b53f69c7758bffbbed5f32a15f5060f82efc4e8ebbd974ca82f351aea176b0fb587c6c1936085b0fed87a655aea1f890b78822c412f2213ad6bac30041582ecd0c6bac3005df6a88750fc0bbed51cea85750fc48baa30aeb1f890b788326c1536169b0f4d8266c3ed60ceb0b75827ac3bd616fb0fc385f6c140e0c3b0b838596c2f0e1e990f5482925a8ea09e4c73ac30042dda09e377da82b0412621e9919d98216c18b60a5b0b2d829243b221f6b067585bac13d609e50b7d8581c3f0e17db050385c1c170ed475050eb31d43b262a2b05e2731d613c60b130f018290c1185d4758b768278ddf6a1d9d743a82f14498e1e53046182cf43ec5e87584f1bbed45896a3e0c43ac30041902efb513d9741d7df6a167b18f3825eb40ebeb09603ac20b57711807585ff87ffc1a1ef9950ab367ed61266b7b4f7dac5ffda36a0a5ee7dac5d242ffe1fff57286ded617fe17ff45da85dfc3efe0cff0fab8303c183e0a5f05df9a28d230a178574ca62ed617fed99572caafcd5a36ac1b50f0287d95888af4452fc4ab6d5f32a167f5ada6b6d63ffea3950f3385e151231b5b585ffbe6545d0e15ff0ed387b5c121e0d0f068f82c7c3abe0aff58da82edc170aedd504a76c6d62f0aeb08e8dac2ffc3ffe0b5f7cca87b9b836b0bff0fffabad42ace0ae70bf38305dee69aeb585ffbe6542bfe1da70f6b8243c1a1e0d1f058f8757c14fe167f057f85bfdfe6afcb505dbbac243fd20ab91a4285d842bd617df0ef5877ed3612a534fe5ac229417fe1d6105b08d084129e17df0bb582bad0faa0d050b8287dac2dd61fa505b782ebc2af6177b0623a635539aa1ebf057a85855216af5957ba8642d617fe08b90b9c8273d5aca092eff9aec4d55e69bf3585ff87ffc3bfef9950f0b6bcd617fe1fff5b9abdcd7d32a0a16db9ac2ffdf32a15ff0ed387b5c121e0d1f0eaf829fc176eeb090ff482ae5888a2e876ccc83004114a0bff729a87dac10b609870b4c87a642dc60ae317e7877ec3bd615eb12c087e04155293e505d7794d62df6a535f1f2822942dda0bff0f8282c14175e0b6f574c85b8c15c616a331716c4d617fea3957cca857fc3bfe1da70f6b8243c1a1e0d1f0eaf82d7c14fe0aff045282ffd746a8b851288a1f541a0a0b6f063885924b541ba35867a9512417ea09f51743ae0d43ed60c9b0ef8857c5006a1ebd06008229417fe1e890638821c481220b6f046687afc16620d3105d787e04120a15eb43ea877ac129e1dfb4d846e0d6114a0bff0b7d87a25006a1ebd4d8490244a092edd50b8282ebd31aa08cd0f5f600d6114a0bff0acab9f543fd2edd50b8282ebd31aa1ebf0b0a82334918671d8f3eac2ffc4a2239cf04a761f5613c60bff0ff4bb7542fbe96b1174382d842dca1f65197f87dac2df6e7417620833b411da67a718e08266c2ca6aa44f6eac5d5599aa1ebd2961824cc3e5616ab0fc285ccc2b66160b0ea5826cc5dfab2d51a1082ffd9daac4452a24a05c43d7e09e31b479ed0470fe16e319df82a8c11461f6b0fc3a8f947d9a1d92e76ac2ffc16ca08b90b9c8273c125eaad540b887afd31aaee5505d7831c41052ca4505b76ab5617fe5449059f825b4f8e1b2d585ff85dac3ed6177b04c385b8d39aa81710f5f8228d25299cd585ff95124954a0b3ee66ac2ffd36aa0baf0ac2824cc17fe98d50f5fb91542e4208cd0f448254489b198d58b7682cc43d46af551a10877c419360a9b0f4d8266c3ed60ceb04f5877ac17760c7b040385e1d8ea9af558b7685dac3dd61f6b04f5821ec3ff609870fddb1d56f8d681210f1e82bf43aba3e84cdaac24cc3f0acc55652ab9555888a09f50b768278c3f1215f1064d85a6c3ed616eb0fc3823ec2c92176d0ad68764c3e4a4b611f66828744f1de55585ff878e416ca08b90b9c8273c125e0829045282ffc3d12ee550658831c416de1fa90fe2878642c16173305999f44c5dfa0c03288d7b9562dda17350af88326c1536099b0fb5833ac3bd60a07052385e1cb54231c10451a92842dc6155d0b817295613c617211a1085dac15d61f6b0b7585dec188e1e89562a82d45bc420ced0ba98fc6358ab095162227315617fe1ebf0b0aa9155888a0951722ac2334e3b1a455845282ffc3c7208b90b9c8273c125e08290fa29bebd172a080159caa5e54119acb9519a492be4cbf24705044085c84166616b30ef885ccc3d661ed105c58762c56499795840087ea43c32160b0f0585ccc11660b3305d9ac5441102cb9584668c723172b0cf556b295123672b0bff4e3882cfc15eaad64d1cac2ffc3ffe1567057387b9c2fce0c17050b8785c1a661f8574ca7d65613c69c890ae28fb042ed9e59585ff87ffc13ae16677ccac7ae43feac444eccad3c8cdd9ac444f4caf279587caffe5396187ffd722a1e390ab282d944a221eb90f9c832e42d720a6704b38339c2dce0be7040b8585c2a8e176705b3b32643cced2950451856b42dc615870ec3833ac2dd60a47047da928416860cece94aeb255252b09e30bb582bac3ed616eb04c38311c2dc61d9305518c8f3592b09e3438a8764d292a1df50ab69b563292b0c010b76855b5812a1f6b05ddb9484181a0a1d055189e3c2dc6a3e50ac390d6419d60d41054a831ec3f19c095845287ffc1936177b04c385db4f8d60ae30b71856343ece15a3043185c14105208e70fe2a8d930e2b08a5057685bb43ffe1f87062387dac2dd60c9b04c3827ec699a7c6b0b718568d47ca1f67055185c8462721705041487d143b3a09e704ee8318c11ce1fc52973a8d94a5860c1d06019475b722b08a50fffb11143fea5f890f7a877d414ce0967067385b9c2c2e154704f3a54c5602aea156ed287c94124a1e490473b1a943ed6177b04c385db4f8d616e30fb385634120acaa50f3382b35c531ea158fff82595302af4e50f338229413c61fff740a82b343ecee2990f519f1ad47d20b0504c38561c11ce1f6b067587e1c2c8ee52105fd8764c484e43590b548790c152a1edccc0ae246553c9e815845287ffc3fd2) (ReplayFast.packedGroup 4 0xbd0d845282ffc2ffe1fff77dab9035a81af40d51068299c12ce0ce70b7382f9c3fce0a170b0b8551d9f6a54494fda877d416da1f4d04f3a48343fd2082d0f33bbce410ca0aa50ad287c14160a08fd04e687d9c11ce1de7585c85c845e8a08a10ab89904416660cb3052d85ccc156616eb0af985bcc1876975104e2b5c14ea71920dea06b88371232c074d106f5035381a918567dabe65540ea9fb4ce06f9035a81af40d0ff4b3ed58819f40d8bffb96543eadd40d8bffa01d4181de40d8bffafcd419fdc40d845285ffddf6abbd95bda87d350bea17210bb087584690a176b057587dac2dd61fdb06238d1e527eaade97cca857d411fe0ca70bab8203c103e0c5f0edf82efc2bbe09b70f1fbbce43e0a0b0504d7825bc13c6efb50492bdd442b8a1d930ba98936b27eb08a505ff85ffc2bfe1da70f6b8243c1a3e1d5f053f87dfc176e17df779c95124139a086505528569561721ebec2fac229417fe17ff77daaddd416121709597a857fc3b4e1ed704878347c3abe0a7f0fbf82edd71eaef392a248ba1c139ad9990ea482a942b4a1f05058287afc175e0b6f0b56877456172092517a28d5cc166675390b99830442be64aa6d97ac22942ffeefb57cca85fd411fe0ca70bab8203c103e0c5f0edf89d1c136eef390f8282c14135e096f2008aba64124ad0755dac828b371eb08a505ff85ffc2bfe1da70f6b8243c1a3e1d5f053f87dfc176eef392a248ba1c139a08650552856943d7eb0b9045085a843d12)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x68a35bda87fa582a2587105ffac23415ca16e512889a28d6f6a1fe960a8be654a7c1b08dea06b111419eaf44547d2af4343c0a08e50672aded43e9acf0d7106a46139e1b17ff720687fa4170a9b0d047f8329c2eae080f040f8317c3b7eef3904db66c3617fe5f897986be655636a0bb6f986c7ffdc81a0a6704b38339c2dce16170aa3bbce43ccd) (ReplayFast.packedGroup 0 0x3ffeb08d057285b944a22))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 38 ||| neg 43 ||| pos 60 ||| neg 71 ||| neg 77 ||| pos 78 ||| neg 79 ||| neg 96 ||| pos 107 ||| neg 124 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 38 ||| neg 43 ||| pos 60 ||| neg 71 ||| neg 77 ||| pos 78 ||| neg 79 ||| neg 96 ||| pos 107 ||| neg 124) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {f : Nat → Bool} (m : CertH5.Model f) (extraU0 : Valid f (neg 56)) (extraU1 : Valid f (neg 48)) (extraU2 : Valid f (pos 38)) (extraU3 : Valid f (neg 8)) :
    Replay.Claims f s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed313Bank.Shared0.bankLink m extraU0 extraU1 extraU2 extraU3)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 38 ||| neg 43 ||| pos 60 ||| neg 71 ||| neg 77 ||| pos 78 ||| neg 79 ||| neg 96 ||| pos 107 ||| neg 124)) (b38 : f 38 = true) (b43 : f 43 = true) (b60 : f 60 = false) (b71 : f 71 = true) (b77 : f 77 = true) (b78 : f 78 = false) (b79 : f 79 = true) (b96 : f 96 = true) (b107 : f 107 = false) (b124 : f 124 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [77, 87, 120, 143, 155, 156, 159, 193, 214, 249] := by
    by_contra hno
    have : (neg 38 ||| neg 43 ||| pos 60 ||| neg 71 ||| neg 77 ||| pos 78 ||| neg 79 ||| neg 96 ||| pos 107 ||| neg 124).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 77 : Nat) ||| 2 ^ 87 ||| 2 ^ 120 ||| 2 ^ 143 ||| 2 ^ 155 ||| 2 ^ 156 ||| 2 ^ 159 ||| 2 ^ 193 ||| 2 ^ 214 ||| 2 ^ 249).testBit k = false
      have h77 : (2 ^ 77 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h87 : (2 ^ 87 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h120 : (2 ^ 120 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h143 : (2 ^ 143 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h155 : (2 ^ 155 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h156 : (2 ^ 156 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h159 : (2 ^ 159 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h214 : (2 ^ 214 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h249 : (2 ^ 249 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h77, h87, h120, h143, h155, h156, h159, h193, h214, h249]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 77/2=38 by decide, show 77%2=1 by decide] at ek; simp [b38] at ek
  · rw [show 87/2=43 by decide, show 87%2=1 by decide] at ek; simp [b43] at ek
  · rw [show 120/2=60 by decide, show 120%2=0 by decide] at ek; simp [b60] at ek
  · rw [show 143/2=71 by decide, show 143%2=1 by decide] at ek; simp [b71] at ek
  · rw [show 155/2=77 by decide, show 155%2=1 by decide] at ek; simp [b77] at ek
  · rw [show 156/2=78 by decide, show 156%2=0 by decide] at ek; simp [b78] at ek
  · rw [show 159/2=79 by decide, show 159%2=1 by decide] at ek; simp [b79] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 214/2=107 by decide, show 214%2=0 by decide] at ek; simp [b107] at ek
  · rw [show 249/2=124 by decide, show 249%2=1 by decide] at ek; simp [b124] at ek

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
  have b38 : assign p 38 = true := by
    rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (37, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b43 : assign p 43 = true := by
    rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b60 : assign p 60 = false := by
    rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (59, true, false) (by decide)).mp ⟨i, (coord (q i) 59 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b71 : assign p 71 = true := by
    rw [show (71 : Nat) = CertH5.slot 6 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (6, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 6 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b77 : assign p 77 = true := by
    rw [show (77 : Nat) = CertH5.slot 12 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (12, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 12 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b78 : assign p 78 = false := by
    rw [show (78 : Nat) = CertH5.slot 13 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (13, false, false) (by decide)).mp ⟨i, (coord (q i) 13 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b79 : assign p 79 = true := by
    rw [show (79 : Nat) = CertH5.slot 14 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (14, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 14 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b96 : assign p 96 = true := by
    rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b107 : assign p 107 = false := by
    rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (42, false, false) (by decide)).mp ⟨i, (coord (q i) 42 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b124 : assign p 124 = true := by
    rw [show (124 : Nat) = CertH5.slot 59 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact Packed313Bank.L0Data.block (assign p) result b38 b43 b60 b71 b77 b78 b79 b96 b107 b124


namespace Packed313Bank.L1Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed313Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0xe3c063d0d1e828f008f4387b061e021e820f400783fbb83f701f7437ba0bdc03dd8777037740bba19dc09dde01dc1edd076e81b706b760adc02dd0e6e833701377046e006e87d741eb80ebb0dae05ae80d743ab81abbe055c195d04ae8057079760e5c065d0d2e8297009770e2e062e8117410b83f3b07ce03ce86e7417383b3bc1b380b3a199d04ce00cec3d381d3a069d0d4e054ee029c1c9d064e812702276009c1f1d078e81c706c77e0b1c031d0e8e8347014743ffb048e008e878741c380c3b868702874043a1c1c0c1d8107020743fda0fec0ffde07ec1bed05f680fb077b60dec07fd02f6867b007b70f76077681bb435d815db01760dfe873b419d809dbe08ec00ed0fb683db01db60b6c036d0eb6835b015b70cb604b6805b43cd81cdb03360d36829b404d817fbc38d807fa1dfd06360236c10d800da1fad07d603d6e1bac0bad01d6876b036b605ac19ad04d6806b07ab7f0756035686ab41558055a1cad832b012b4115a00ac1f2dc1e580e5a1b2d05960196c3a581a5a052d04960096f0f160716818b43458145b01160e16830b40858105b800b037f43f9a0fcc07cd86f302f34079a1dcc0dcdf02e60ce68273403983d9b0766036686b341598059b873301334119a00cc1f4d83d301d34369a0b4c034de1d4c0d4d02a6865302536014c1e4d072681930693702fe0126871341898089b0426002687e341f180f1bf0dc605c6867f4071813fb0ec600fe87bf41b180b1b866302634031a1e8c0e8d81a306a34151a028c1c8de0c8c048d0446802307c360f0c070d0d8682c300c370e860686814341218021b0f060706818343418141be020c1c0d0606810302036000c1ff507fa81fd06fd705fa01fa877d41be80beb0cfa04fa807d43de81debc0de835ea0af5017a0e7ac19e811ea00f50fba07bae07741b7505ba80dd075d60d7405750cba825d019d7f83bf069d414ea02741c75063ac08e810ea00750fda07dae07b41bb505da80ed076d60db405b504da806d07ad783ad00ad4396a0cb404b5822d002d43e6a0f340735c3668166a06fd0d7e057ec3a681a6a0535049a009af838d018d4346a02fc0235870d030d4006a1fd40fd5c17a807aa1dd506ea02eac33a813aa01d50f6a076af0e7e067e81b5435a805ab0e6a066a8135409f81eab81d506d5416aa08fc035587550155432aa09540155f83950695414aa00fc1f7d83df01df436fa02541c55c18a808aa085505be002ac3f281f2a07950dca05caf01ca01be875f43b281b2b04ca00ca83a540d28352b80a507254192a04940895802503c540e2a1b140b15f018a06be874541a280a2b048a008a878541c28342b8285015f4042a1c140c158105020543fca0fe407e5e1be40be501f287790379605e419e504f2807907b970772037286b9415c805cb0e7206728239401c83ecbf83d901d9436ca0b641d6506b2c0ac832ca096500b20f32e0e6406650d328299009961c640c65023282190019787e903e940f4a1ba40ba580e9076941b4a05a419a5c1348034a1ea507520352c3548154a02a50e520652f812902294014a1f240f2581c902c94064a1d240d25c0a48124a01250f120712c0c48344a0a2501120e12f061202128209400483f8b07e203e2865f41788078b825f077141b8a05c419c58271007143d8a06c41ac5f82b100b14398a0cc404c58231003143e8a0f440745c3688168a03450ea206a2c0a8802fa094500a20f3ef07220d22829140488388b062202228211400881f0b86e102e14070a1d840d85816106614030a1e840e85f03420142839f41908110b00420f8283c140e08360b82c100c143a0a0d0405058241004143c0a0e040605e1a040a050102870103016040400050ffc83fe06fe705fc01fc877e41bf00bf30cfc04fc807e43df015f3fe02f80cf9027c823e003e43ef307bc03bc82de406f03af3835e015e402f21e780e79819e069e414f202781c79e0c780479043c801e07ee60fb807b905dc80ee076e706dc02dc866e4137003730f5c075c81ae435701573e02b81cb9065c812e022e600b81f39039c86ce02ce7019c0e9c834e40a701c73031c0d1c828e40cf80473c387018720439041c001cc3fb01fb207d90dec05ece03d81dd906ec81760676609d801d9076c81b606b67e0ad802d90e6c81360236401b30fac07ac81d643ab01ab381560656412b201580e5981960296404b21c580c59e04580859002c87e603e6607981a7d053e82e6009f70e3e0ccc8266403303d33074c054c80a6439301933e04980899004c87c603c6607181b19058c80c607467068c048c804643c301c330d0c050c8086438301833c0830103200190ff407f4c0fd037d20be901f40ef4e09e801e90f7483ba01ba60c7c1ae90674813a023a7f00740fb483da40ed036d20b6980da075a41ad205681969c12d002d21e6907340334c34d014d202690e34023ef0634043e811a410d000d30fd407d486ea400f83b53836a016a4335209a801a987aa03aa40d521aa80aa9f01540e5487ef41f78195302540454802a43e501e5381ca06ca4165203281d29834a014a4125201281e29e062802290e14830a010a61fc80fc903e486f202f2701e40ee4837240b90339303de04e48072437783d93f0364056480b24399009930464006487d241e900e9386d202d2406921d480d49815206524129201481e49e0e4806490d248292009261c480c4902248212001270fc407c481e243710171301c40ec4836240b103313e098801890f4482ef01a260a881c89064481220222701de004487c241e100e130d84058480c243a100a13c12103b7a01090f040704c0c1034120a0901040e04e0c0804090404800207fc60ff007f10df880fc077c7f817c067c413e201f01ef10778c35e015e20dbd0e780678e04f005bd0cde826f003c61f700f7103b886dc02dc780dc075c40ae201bc197187af005c434e20a700271c38e018e20ebd02380438c3f601f6207b10dd805d8f80ec076c41b6205b019b1826c006c43d620eb006bdc35780d621ab1055e0158c3960196204b104580058f0f98079881cc4366016630e980698814c412600263878c038c414621c300c31810c020c400621fd00fd1f81f406f4417a202bc1dd183740174433a209d001d1c1da00da21ad105680e68c11a001a21f5107a80da8f05a80e5e80d440aa032a304a800a8879441ca00ca38694032f414a20c5004518214001443f220f900791f0dc805c880e4409783b2306c802c8866441320032387a403a440d221a900a9180a407244192204900891e00901f110d8882c400c460e1006110d0880840304702080408822f400203fc305f001f0877841bc00bc3f86780278403c200bc1ee10770c0dc035c202e10e700670e04e008e1007087d807cf60b6003610eb083cf01cf786580258402c21e600e6181980698414c202601c61c18c0367a046100300fd0c1f400f421ba105d001d0f836801684334209a001a187a803a84167a033c06a1c3540154202a10e500650c3a7811421f2103900d90f069e0690804843c400c430d10051080884384018438108020841f8207c01bc182f000f043b820dc005c1f86700270403821ec006c186b000b0439820cc004c1c118001821f4107a003a0c3680168203410ea006a0f02a004a0805043c801c8303200d20829040480388383100110410821f800f8181e006e04170203801d81f06c002c086604130003030f40074081a043500150380a00320409020880008187c003c040e021b00053de0b0003010e808340024f605000901009e8040078070700030086804140004030f1e06008100410000003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x173b0b3d87d54175a1e0d16b04e8a63f5a0d7d058185c743f313c298bd68214c2ea60c530fa985ecc16960ce91fe4c7b241ad92fc9860082bac5692092b046d8e5826793230104a548f2616120aeb049585cec2cf632c906d64a7263e42164098e4c348c3dd60deb0f9582aac13761ffb13208ed2265930d23058485bac3dd60deb059587cac15560d3b04dd87fec4c820d031b3889602769335c105814ad2618020aeb0f75824ac3e561fab046d85cac12a20ad50f60859027c931ec9048e4b9262d521ea1058a8e2243c420c0b062982b4a7893089506b64b126100217ad0b5487aa46e41284986298214a609317b30fd98314c2ca6167305b98cc827713238904404ae262c22174099c4c8f04176923898af885b244d120ba10b0885ba453131e0918c4cc5c42f6521898fd68340c160615fd14f049a262d9209e505d085ba4421217409e44c594c19a52c8984408d22613ca0ba105aa4e2263d422889858a83552611308010b3a8245469622e7106aa49c263e5609ba9d84c340c1606330985be835f47a130b630f7e82fb26a1308a905a282d627213391104f94a4262e8209e91084ce6c419a53e098499878225c131f3b045d832ec16561f2b04558356c15b60a6b06bd8958415a938098495878aa50130d230fff83214150a171f04538583c3c0a2bf18f328cfc610b635d1052d4f7c61b52097896f8c7cac12f535f1857587bac12561f2b040d85cac137623e111284dbc611920ce89378c21d41a053af18b5485ec43c4132f1840085ecc14e60c530fa98214c3c16387104404c3c63c0a32309078c7cc415e13f71860083644754137719d88835b418160c530b254cdc612a623718599878227ae31fad069182754115a0ba304498828262e30c530499485c614e61f530f054b9c613ca28a09b38c7eb41a460b030681827f43bfa39e09e38c96c43f652c7185d085b24106217409c38c7a843e2a09549838c7eb41a4623e105818340c13fa0bed04be8327416c60c190efd824ac103525b18b2982dca736316530fd94a6c62bf631b19f7082c0c6bc20d029758c300415d6092b0fd582dac12a21ef10590880c2596316e51a58c59d4122a0a549c58c7eb41a460b03068182f8c16c609450f7e8ecc61afa0bec9598c5b94117d333184008302c3c160c530fa98214c14e608810f50884c619521ee89f18c2eec2c820aab0655498c63f5627511ee84a8c6718221209918c8f4417fe17ff0bbf87dfc63a20b089c18c7fec50630aab06f582c2240630c01057587bac12561f2b05b585cac732209f091e8cdb447ea13dd18fd5831ac6ba3092b0f9585aec14363a5098e8c7bac6f221f2b04dd88f826da30c01058482bac3dd6092b0f9587eac16d6172b04a882c842c820ac10ba6827c27ea3174d17a8c7bc46ea328c105b549d46464239009da8c57c410a61e5306298254c17160b330506820b43c11295186008275410320c19058185df4185229909d28c8f8410322441060c4894618021fad040c830642cd20a6905f6824a42c8120518f68833c27f2316a117c8c26c411e13791857587bac12561f2b0fd58206c2e562d91840c889041831259184a98252a73230ac10b204a6462e42164098c8c59a417d9219185ff89a4410720a390f4749a4617fe1fff0633830e43c4d22918600825ec3e561f6b057887d44182238c09848c2c0c1a06087d0fbe834d4176a16d49d88c20042f5a0a550b2a8277417421ea11b904944667c209509c88c314c2f6529118f9a829543e16165305054b846169a36118faa89846518208da9d08c348c13aa33e104a882c2415d616eb049582cac1356085b069d822b411260a930b888240c17321e6499f0ca3043f5523e18fd6828f4167a0bec9af0c7eb44dc20d229cf0c2d8c53c3097d05f64c78616c60c930f324fb8641c21fac9770c5b8c3e3a177c9370cb38417da0b5d0f7e8308c79c316e305b14b3863f5a0d230f8e825f4184630e1858982d8a41c3093d12e04fd8618021fad0681823542eba1f210b208365461420d2a96b0c7eac12b6256193308254272c31f21066a4a58618020b210638859041ad60b2b06954998618021fad04ea87b042c2a089d058e82c0a68c30ad5066a822742eba0bec9830c30043f5a17ff04728217c4742089f0b728f2843d3d23a185a687d541b5a24a1056d4968651820c010fd582dac12a209f10f7882b044d430b211d50c2c242c821eeb1150c7cac2e553ca18f268b2861b5a34a1946085cea49431f2b045d4e28618a60d729450c7a84110130a1859585d6a414309030681834742ef937218440835b4764317530fa982d2a664316190b8c48c8612561dfa9e90c348c13aa352185d1878b24a4309a904404e4862be2081f0bdf8782242431fad069185ef43f7a09029310c58ec3c593a218af882ffc2c3e0c7f0f044f0862cf6092b05754d08618021fa104b08590250430bad05818340c7f830de317e0c224c16c537c18549879924f830ac90f8c4ef062be20b6f05cf878224783088b1ee0c314c18152dc1848a87ad26b830de305b149706107a0bec9ce0c348c12a21f11050882c243d6a0deb044582aac18a61ffb0b8582d8c166a0893043e8240a7183167b1460c24ac61830aeb05844830613763f418f958bd063dd60b089ba0c7b941a2a3b418af885eb46a821e0905df859fc1ad935418bd687fbc123e0d6c94a0c57c41a3e1e7f0f044f9062be20aef041f878224c831fad069e830f417d932418b3a8795244830c0104a885c842d8216409220c30043f5a1e2b0b5d8b6042c8216c104948254417da166b0fae82aac16f60d0296c0c5c8418013581843a89606112608ac9cc0c30043f5a0a690b348590417da0cab055582eea75030c01042d8596c125608ab0f15829ac12a20d91058885902610308010af882ffc2c3e1e5f063f8ec0611021e091980c794c4603095305994f4062be217ff05f7826fc3c113901869182ffc2ffe22010bbf87dfc19fe17ef06df85a4c13260b629100c348c17fe1e9306c987e4c3bfe1e1f053f85bfc16c5) (ReplayFast.packedGroup 6 0xd230b3d82c241bd60aab0ffd82d8c17fa2a3492dac2c24736b1eeb06f587cac155609bb0ffd8acd26d6b0bc50f6c827a42d923330995acf2d4456b28c1058d4f2d6178a17ff052c831643e9209e90f6c8373c5182167b0bac8830454693b358f958296a566b17ad0fd68248c1a46087d06be82df417da0b6306ce8204c1ada0da30f6487b941b06091c951acfb843c0532358bd68214c2ea60c530fa98302c1696283585aa835543dca0d1506b64bf562f660a73062987d4c10a61e0b1bb248f5668aa2665184a897526bab09e505aa49756180209d51860824ac13561fab058d8366c2cf6095117a087cac2e5609bb112a82c2413d60deb045582aac1a361ffb14aa832041b221711048c8fb843f5a0d231c5882c0c74520b7d1e844a55610020c010bff85904622a1e4106a7822045aca3911042948956706239009e2ac7fec15560dea9a2ac2f04612a0bc50bd68248c2ffe30c1049587eac12a20a1117a087cac2e56311506a78361413b208c916b285ecc3f66304906298594c195217730b2582f2c16e620950b4c859f414fa0da3047e835b2612b29291a1048256178a09231860824ac3f5609510f88828446092169905ac859f4198a0da29c8ac2f143db22130988ac30042c823421170ac2c4412a13615840082f142f5a17ff1cb282e1413a20b890678830cc14661e3306298594c16a608530b258334c3de60c730b058b5941a9e376513328939411020bc110608c3141ada0d9d1dc2826a41b9e16e90bfe87d24534a0a3f1e0285b7a49cb17ad0b64898942c220ab906b6878742e813765840085ffc14ea0b75047a828fc7a5216de96b2c2f1413b208c904f44e5962ffe290511c289f141a9e246511328999641820b931f708c99671820d029132c5eb440ca0d6d10608c31248cb15f105e28252c598a35c49032c5ffc1b3a3b8506e785ff4147e272505e0826a42dd21f491cd28a3142dbd39a590608a69618021fad05f6899041afa38a50588859043c56172b049587cac2cf617fb1c8082c0a714b38c1058182e9472020a590efd824ac163527258bff88d142dbe0b09057587bac1bd6092b0f9582aac2cf609bb0ffd8990471892e2586c485ac411e1262585e285b2417a209e90b7487c943c4a1ea90678830cc1466302586298594c11e61ef31be2c78e42e7127c585e285ecc18e62505062982d4c17a239f89ae2c2004178a164b04a582d2c18a609530fa9830cc166617531e80822041b120bd106784b316590a095306c488dc2718b39011ffc4a3162cea2a849862c2f143f5a17ff0bf687b2417da09e90afe87b641b9d2345840082f142ffe244506298214c126608811e8082f4477f20d890b3a833c4147e1e330bfe82d4c1b9e0c731dc2491162ffe17b306058ee141b9e17fd051f859d41a2a0d549dc2c2f143db20aa90f7448e16100217ff053a82dd411ea0a3f0b6f8aa1477f22f0504408345410a63dc106aa4aa16178a388906058e8142c152c858b258252c18a60953061982ccc11e20cb11e804bc16100217ad1dfc8220410a61753062987d4c18160b4b12944941610022b7905e24a416178a09d904648b01413d217b306398e81618a60b530499878cc5cf13c058b3a8e222580b0bc506c28276411923ef89402c20042d420da104404ffe61a46218905fe82d8a4ff334610fd64efe6178a0bd104f282d541816160b062982d4c73f309330f198f40443f30d8906784fbe610020bc504f485ecc3f660c7306298594c16a608530499823cc3de61e3304408f40417a20d890b9c835c415621e3895bcc5ecc18e60c5305a98214c12661e331f3c4e5e62dea1f0c94bcc300418c20b610b204f9e611022e799e808d9e61962267986c4823c274f30ab9153cc28cc64f316530f79489e61802086106b08590268f31e2b0b95832ac12561f2b055582bec2ff60bbb18d849ee63ffe1ed30b85834443e6923b986918a6e4139a0a9705d68341449b129b9966c830043ea208d10bcb8eae41a0a16f09d5cce1a41a452ab986008f36448721f5104688334412120d090bcb8260417ce08050b7882dac3ed6092b0f9582eac3d361dfb052d822ec12f60dad05d68e8e41a460cf90f3285c4c2fc60b629d1cc348c152616c505b187e441bc63439843a8240a48730c01069189b6459b20c850542826bc100a1e65042d8296c2cb6092b0f95822ac3c561f6b05358d08412a209f10f7882b0410e21640936cc348c139a086f05d68201449b13cd98bdc8a66259b30d0519ac4d3661a6209f0926cc30042e7608bb065d824ac3e5608ab0f1587dac14d6342111744cd665252342112d04f56616c617e30f324d56618020d230fa88234419a20909068485e5c13ce0a050b7882dac2ed61f6b049582cac3e56093b0efd85a6c10f60a5b045d825ec1b5a0bad1acc82d8c15261f2d0f32829147ae13599869185f8c3dc60db894ccc300441321f510468824241a121797068285bc416d61f6b0675824ac3e560aab0b5d877ec12f629b0904cc348c643234210f1585cac1956092b0f9582aac10b6173b0b3d82bec2ff60bbb06d6884841b9a0d0518d8898661a460c8505428799264330c01069188fa4190a0a8506828799414b6165b0f95822ac3ed60a6b04f887bc412a20ac114b048fa618020d2306828bac4161209cd05d685cec11760cbb049587cac11561e2b0fb5829ac45d309f10f7882544158224e985908590271d30ce114044a3a618021f510468824242f2e098106738781419c2229104f882dac2ed61f6b0475824ac16561f2b045582eac2d761dfb05cd8296c2c3623e11c588d9c43cca08190fac87e4270d30b6b0fb5824ac3e561dfb045d825ec50420dac9dd4c7eb413aa0bad0f9d82cac1ab61fdb0b8682c34153a0a1498d4c30042cc21f610b204baa611260d029b54c57cc2ca617ca9d54c2f143f5a0d030581857f410fa0bed1d148213c51530d8504ec8232413d217b30fd98314c2ca6167305b988ca62c321f189e94c2d54711209e50440494a616aa39298f72835b252533f410b954c4a611b6)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd7b1971ce834184522e386298f82279c70b530f194b38e2c821f91069582cac2f5528e3860d82cac173609449fb1c36c412f12f638514835f46cc60c19040d8306c1436092b059587cac3c36171b04bd8780c17fa09190628821626cc71651113c878ac2e56092b0f9582c6c2cf6091b13868216270c730631431ca4a444f13063860087eb46182092b040d8216c2cf60c19040c879941852398104cc8780c17fa1efd0b9082fb41ad21ebb059587faa4d470c010fd68d70c76462279040c8bc8c12560bab0b5d8ef0c17da0c81063487e425e470d9b042d825143cc93b238fd6827544e8533238fd68275455862623113c878ac1956092b055587eec2cf60bbb1e618d50a4c473cc3060087eb413aa35c3060c820642c523bc3049587eec2cf6177d0f0187bf417da17211f184ef0e18021fad0f1585aec2c821e6905f64d70e3f5a09d5040d8306c1436092b059587cac2d76087b04bd8d50a55870a4504148e30c3cc93cc38f148a30410360a51060c4e30e10b60a5b049587cac3c560a1b113c830624e871e2b0655824ac15561fbb0b3d82eec6a87177d05f687bf43c0529438fd682bec767a092b0f7e85aec17d926438b4c82a642db216189921c5eb417fe0d6d05ee8592c18a60cca9c21c5ffc4dba0c6f0f6289e0c180a1ec314c649e0e2ffe0c050f618e4f4750617a118ee820dc10a6094d062982454117e0c0b0b728e6b43dba3b109d41c2f142f5a1fad049185ffc6c0617f90efc820dc129a0915045f85b942caa0c0b05058314c2ca6164b05e587f4c2f161f4b06d187f3441820bed06ce835b413ba347c9b01c248c4f7a35dd17ea8c8d41a72376506058282c18a616530b2582f2c3fa6178b0fa58368c5fea17ad0bff8edf475fa0d6d177e8353c148a1e65052d87cac18761efb16664bbf6178a09d90564827a275fb1fad0bff827541b3a3b8505f68373c2d760bfd04958216c3f76167b0f328780c148a177c9dbec5eb43f5a17ff04ea829c4129a0915045f85b943f9a347d06b683674770a0bed06e785aec17fa092b1e9687eec2cf6253c9a3ec20042be20c7d04c18a444123a0a0d04a085c24186127bd8bd685ffc2dba09dd0f6e835b42c960c5306198daf43e5e305d041b8faf6129a2f3c975ec5b947db936bd8fd6882f418460afb0f7d824ac3e5616bb052d82fb43cca1efd05228ecf2417b17ff05a18bcf6117e16e5048a8fb72767b09d50b7d87bec16561f2b043d825ec4a7b177d0f014e4f6178a17ad0bff85fb4127a283d041b85fe42f422edd0f978ccb43dba0d6d0b258c17418a60c32941ec5ffc129a0915045f85b947dba1edd1cd68302c18a6085318ee8bb746bbb0bc50bff87cbc3bf2332c98eec2004174228a09f6ecddc42f592edd86a18db7667ea0c22936ec2f142f5a17ff04fc8b4742dba09dd0f6e835b42c961e4b04a58352c16960c530b298254c16a61f5306198302c10960b3306c585d4c5cba08371bce82534122a2b9c972ec57c4178a17a1112e8782415622678912ec2004178a0b890478833c43d621ed104404c176178a246505c48274419e1379d86828c674773b28c119ce4ae7656623b1099cec7eb41a46167b057d8588c3c460b130f8e8780a633b2b0d118e89a7468423fad1a4e49a763f5a1e2b0655824ac15560afb05dd8e432693b1ef11860822c41256177b057d8588c3c461f430ba187bd4122a331d857a87a32463b0d230f898a6325a3b080105e285ffc685a083710d68328417421ea104408214c14a61e5306a985d4c18a6165304a982d4c3ea617b3060585d2c3ee615f30f3987f2c15e60b4b06828e6b46eda1f2f157683514138a0dcf0f6c822a419d23c290464833f4143209589576cc30412560d9b042d859ec15f61e6504a282c243dd639b50f95826ec5c19376d8bd685ffc1a721639133685fb41a86093d06b68788c1a2a15fb052a82aac2dca0ceb1a6c822fa4cdb17ff1fd683514138a0dcf0454831e411621ef105b58ac34125616bb1f704feb613aa3b4d1860824ac3f7623ad0bbe8e232475b0c0105b5827c43de21e3112744e6b62ffe094d15988d2c2435b17ff17ea8c334499a0d4f06e78271417fa0d051996829143cca085b0b2d824ac115616bb06bd8fb843c060d7d1746825347a59332d8bff8edd43e5d3d2d860082754148a1e65042d8316c12560b2b0f1585aac1ab63421040a836442c820b110694878c41b81342d8fd685ffc14e217a117ea8c3341a9e38cd0b0282914499a0dcf04e282ff43cca085b052d8596c12561f2b045585aec18761efb06bd8fb843c060d7d174682fb42d862ccd861182d0c3e9924cd93fa82f12719b17ff1b0a87cba619b0bc504ec827a43dd20ac906648b122769b0a4517464ad363cca3b35188648d3612a208c10bcc4b53610b60a5b0b2d8e53612561f2b045585aec3bf61efb06bd8c6c24c9b0d910b204e936178a0923061985ecc18561ee90b7487c94114a08250f12835c415c60b3906d18daa418f13b8d8f95826ec7dc1338d991a82202471b0d231860824ac2e760dad1cc6c5c4c531b3f4118864c6361a460a9316504fa365182085a9746c7eb42c0a1e65042d8296c12561f2b0b5d8b236621a16c305f64923612a61e529c46c78ac1956092b0555859ec15f60bbb170649c363c060bfd048c4ac363f5a0b6b0675824ac155616bb0afd8e43617da16c30b114c43613761efb1f708588a5c1b0d231f708588c741b0b130f014a8363f5a0d23058487bac3e5609bb1f708588c162616c31d988780a7feb0b290fcc4bfd641823ee09bfac7cc413e127f58f6c822a43dd12bf58f118cfd651820afa91fac2f142f5a0d8504ec823245aca2cf51824829cc3c2216350fa98d3d43c160d6d068a8c90245eb16c904f285d0259eb28a905e24d3d61002164b05a58314c3ea60c0b0ba98c904162a088093bac271416c53b758bff8d854106e178911ea829d416ea08f5051f85b7c5faa2d6506a78c8d46eca0c0b05058314c2ca6164b05e587d2c6d6a0dcf0628896d4172620c1195a879145182) (ReplayFast.packedGroup 6 0x257b94608e9ea72f70c010fd687d943c2e1f6f05cf85e7c78f61ed69d3dc275413561fab113dc5c4412a13c7b848a8d2c42dca0d05057a8bd4411620a8d04968c1825f770c7f06d38aae42fad3bbb85ff87ffc53760827045382e9c10ce0c671cddcb22c5f3529bb85ff8d2ec6d760a7f155c87f5a6d770bff115d8787c2c6e32bb86828968245772ab9056b828dc5a7534bb85ff8215c55720966945dc2f14180a1605046b87d5c11920d850674822a458921619053e87c625a77293b0ba68593459620bd6949dc5eb4557234b10f72835b45f360c050b028235c3eae1ea91b784f0ee100215f105e285eb417fe17ff0fff8866c4ab60c4f0f9b85a1c1a9e09270ba787d3c2c9e0849051c87e4c2cea32351e758302c2c161e0b062982d4c3ea6093306d98222c2c961e3305398d8cc46d62e5d1e458362411e20cf1065882a241912088106a085ba43f521e5d1aadc29741769255b85e282ffc2ffe1fff04ec8f7ac2c8e1717053b82a7c167e0c3f0b77828fc3c7e1ea7049f8212414721f931c4d826945f370b091bcdc2bac3dd60deb049587cac1556167b057d826ec3ff631b09ccdc78441992304904f44866e178a17ff154d827647bd6274b051f4aa6e17fe17ff0fff8353c124e0cf50ba74926e78aa0b629c4dc3004178a0bff0bff87ffc182234eb04ec8f7ac2e2e0a77054f82cfc187e16ef051f878fc3d4e093f11f58cfac2f5e0c051e598b5343cca16c50f6287b3c7036164d170587f7a70370d2306d682eb45e821f2b04dd87bec7dc21e230f71889aa67d723f3186648fae7ad60dd69ef5c20042f5a1675191a8f3ac18161e0b062987d4c2c960a731375cbbf43dd209e906b6833244a413ceb84008f014591134eb85ff85ffc3ffe0c4f0f9b8353c124e174f0fa78593c2cea323516b588dae2eae3d6b8ba68aae25ad73c8b19698582c16a61e3311d54c5ae59ea0a7d11fa4f9ae171220509735c216c3cc9366b9090899ae3f5a09d510504a9ae165616eb0584489ae1a4608ad05b18ac4c1a75246b8af88f6ac47561e091035c2ccc491a2fab849982ccc18a609530bd98252c6c6523ab971282f127b570c330f198314c16a608530b25831cc6c6521ab8fd68348c2e9a0dad0b9d87cec11760cbb049582cac3e5608ab0b5d831ec3bf6087b0f7d8c4341af63ee10f11894ac2c063cd305ae877f417da0a4305b1494ae3f5a0d2304ea8bb82625708010af8859d4646a091518448302c14161e0b06298594c3ea609330b3985dcc2c960b730539878247e66091104408279449660cc91f6e829f467252dcb8600829842ec216409ce5c2e2419e129cb849587aaa63970bbb1b384872e1a4609d5042d858ec2cf61e650f1682f8c160522cb8f15824ac2cf621211a3c4932e1002082d06e882dc4111209b10b08822026e973f91044049d2e17fe1fff1ea58319c12ea1ea69ea5c2ffc19ea0d75049f4952e17fe1fff0f13833d43d1d214b85ff87ffc18fe0cf506d34992e17fe1fff0bd08c8d465a60c0b0b058782c18a60b530fa98374c1116164b0f65878cc14e636331ce985a443d6a0db5068a85bf26b17090505874962e2be20bc504298794c18a60953061982ccc3c120b8904e885dc265170905068282d5a7917167514b94b22e3ffe0d0506134922e13ca1e1105e8837243ee23f0b8ba08f2241465370b8bd68214c2ea60c530fa985ecc16963b851a85cbbf41ad9250b8ba68309a721708010bd68214c2c963c4904404b82e2dca320b0be887844199229089905cccc45015220b8fb88f38c18e52c0b869182d8c60e2380b938485fea501708010bd68cbc46fe53ff38b268f2cc1b5937f39c388ee145dfa372095f9c5e8467e724cd11f9c5ecc18e60c5305a98214c12661e33172e4c7ce183208190f14858a4730136f38efd85fec12561f2b040d85cac137622509679c799469e7092b042d493ce2e9a16369c79c7cf452a528f385a187c3261e7092b0455878ac2d76161b112849dce14520bec9db9c77ec2ff6092b0f958206c15f609bb0b118a6cc3c4529738400857c4178a17a10bfc8c8d465a60c0b05058582c3c160c530b2982d4c3ea6093304d987c2c3c660a731699878226f671ee30f1149ece1ba20cf09dd9c348c2d7609bb049587cac10b617fb0f328278c16c529b38fd68306410320cdd0b4e82fb26d670a5306a98594c16a6084b06c58cc727967173b045d8e534197524b3867e82aa412b20ae90664828627e6717ad06548324415d21e5905ac8286419fa0ac906b64b4ce171208f1067887b4413a21f090b8482204184234329b19c2004178a17ad1c8a8ee143db23ad304404b0ce136208809a19c2f142f5a1ee90b74827643f921ee50b0e87cd26fa71fab0635859ac12561f2b055585aec3bf61efb05bd8c6c273a7080105e282c543d6a1fc10be087ba43e4a08f09d69c27a413920d6c9969ce2247a2522d3993c8282a79a71fad069182c4c16ba1ffc9c69c200414020cc91e89885c413d12f5384008592c16960c530fa98302c2ea608811c4482c5447260b569ca9c824c1ad9295385ff832f414fe285311294b94e15c60da29b29c348c13aa0be30bbe4a94e17fe17ff16494894e17fe3453065e85bfa68a723130fd64914e500a28891e894a14e2d7609bb049587cac10b61eeb0bfd8e4044c320b0899c9c990c178923939402835527b270d2304e6837341359259385ff833d43eea0dde98c9c2ecc3ee617a905ac4ba4e1a2a0cfd19c482952752720c105f64aa4e17fe17ff0bbf88f843efd2c93865e87dfa69270d230f62835e451270b630f21836e24127164b05a58314c3ea60c0b0ba98f44a56270b2b05fd4cc4e59c60c009189c78f417d93d13840082204500a35d49289c5ffc120a2e130f97832f466453e1394608206a5c270d39065e8884c5ec638629509c78cc16a6160a9109c9a8c4bc61e65052887eb41a462be304958206c2cf60afb060c832742d3a32e295f1c78ac51c60c01060c820641252299092f1c7eb41a460a5b0b2d8e30c3e5608ab064e85a743df6))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17b306298214c12663a6f04404d27e1002221f06298214c12660881168f878cc16a60c730f748b5942d5208af18cb829ba5a3f08010af882f14584e1e09048887e1417120c99047882dcc184216530fd987ba2443f17d30619835cc18160d5504aa830d42dca23cf064c4ffbe2be217ad049182214177a22b695f7c20042be20bc50bd68248c3cba16211d83822041ada354104298794c3d7a0bbd06298254c18660d73059988eac3c1209111bc34e3be2f5a09230fff825b419460aa30b2b827fc14ce306f12b78314c2f662d6515db82aba4adf08010429824cc1102366f1c8a85e443f9d366f863982d4c675d3a6f8400857c4178a0a210b1087ba418e60b530f198b09c7a5d306f8664827a42f660c73062982d4c10a6093319d7c78cc5cba1e6f06028be6a6b5f17ad04918d4bc3cda096d065182a8c18ae0d3f0b3a8f2bc691238d314248302a795f08010af882f14122a0d5506058582c3c160c5305a987d4c10a609330f19829cc6d8e08809e97c7824171208f09a97c20042f5a2a0f1d678e73c2f661fb30639829cc18a6165305a987d4c10a61fd305b9878cc3c1625cf0b3a8f3ac16aa34890524879242dca23cf0f8c858d42e3123cf85e2824941b0a1f85175b4973e18ee270e9ce7c20042f5a1ee904f48b5945dfa164906648c93a759f08010af882f142f5a0d6505b285d941ade099f064f825542cea0c0b05058582c18a6165305a9824cc11161f0b0f198f93c3c12091105c4824d43e120cf09f27c57c4178a0d8904788322415121eb49927c2004178a17ad049189c3c2cea3deb17a987af4137a0dbd05de85a8c1646248f0b108220410a61e5306298254c2fa60c3306b98302c18960b3305aa85b94651e091111638dd02651f0bc50bff8cc3c19321f8505164923e10020d5506058314c10a6088b044087f041369270f8577858fc107e255a9987c20042f5a09230f2e8588411023b070429835b418a61ebd06de858fc2e161675059a4a83e100215f10bd685c043e020b510ba88265c162e1f710b3a830cc3c660c5305a98592c18e6160b0f748bbf41aaa1e5d06b6497de100215f10bd682ffc3ffe22b705f087f842c120c070b0382c1c130e178704a38231c2d8e160105f88cadc2f4236b711bb835b42c960c530bd989eda66ef091506aa48dde2e2a297704aa8782c3ea60a7313db4a5de2f5a16e50f238bedc1aaa0c0b0f058314c3ea61e8b0fc5829cc15ea1ee916b2859743d0e0c8d0b02824b47fe52fb7841a8cedc4f6f2d650f438aede2c0a2f9a99dbc2f143f660c730b2982d4c3fa60b730f1983264124a0d85175bc58c419e136b7853e82b245dfa3c71044c4cade7ad61e06915bcafec7b8e2fd718ab8279417421e1106648255413d217b30fd98314c2ca6090b066987c2c14961f4b0ba0857c42f5a09231d1b833343d9a1735053e85c541ad93a378b6a857c42f5a09230bff85c54430e0d6d053e824742e6a1f090471828b25faf08010af882f141246164b0f258252c760e0c530b298254c3d420c330bd9835cc2d660b330f3987f2c3dd239150b10830843f82161904aa835542dca0835061a83264124a17c50fc28211411e222271aab878241b46172d0f444d55e17fe1fff05bb82e7c5f7531578af88248c17fe1fff154b82334159a16cd064b82ddc3bde0b9f0bdf831fc1b4e3d6b0beb85e84472d3f978b9d832ec125608ab0b5d877ec1af6302691cbc865c18a617b316b28c3342e5e1faf18cbc7fe45f35219784008214c3f160881134bc26c43e2a0a8c954bc30043ffe28171b038c45c1942331719bd8fc5c2f3e20978ba68d09a7e2f0c010fff85d345f8e3ee70f0b8cd9a662f0bff0feb82b5c1aae1ed7051b858dc12ce2216988bc5eb416aa0d550f72835b472161e5d062985ecc3dd1221798838214c3ca60c5304a985ecc6ff5281785ff8959c194217a118ee8214c3ca60c5304a985ecc1ae61e731e738bf1c61ce0c010fff8f59c76ce3ee785ff87ffc404e3427195d8219c65cf0c671173c34145f353ce78ba687f5c15ae0d570f6b8259c4f0d30e78feb8355c3dae0a370b1b8259c77f53b678f0b85e7c66cf1e8112bd82a9a7acf0c010fff87d9c7af525678400857c42f5a3cc7131387b942dca1fd5041a830d42f2a0d6d1f9385ecc3f660c530b298214c15a609330b3987a2c3f1608cb05e587f4c19660b7306e5828ac11020af504d48ba9c3c120bb10f1085a2415192ea785e28248c3f0a1699064c823242c320a31062182224194a0ae306d18230c11fa095c9f93c20042be217ad0f748c3341352165d04408dacc14a60d530b2982d4c1066084b06c587ec415ea0a8906464989e2f5a0955197885c546a1522278ba68593417ad2c279b3c82f12684f0bff0fff829fc55720ba69813cfb846ce120278fff8d2ec104d2fc785ff87ffc1b6e1f6f0f0f8229c55720ad69ee3c20042f5a0c0b0f058314c3ea608530b25829cc63ba26ea9b63c7ba418422ac69d63c8eac3c112ac784788cb1e1b1233469163c58c443f13cc78400857c4178a23470bd9831cc18a60b530429824cc3c66088111d58fe44668f0b890f0448d1e100215f105e285eb45dfa1ee906b6826a42e2a165d1dc28220412aa08530f2985b94106a0c3506298254c6d660d730599879cc2d6216190f048de1e3f0a0c9893c3c200417fe0a370b1b8593417ae16e51c388ec1c430e088119788c01a430f17ad05d0878441992095504f485c542f661fb306b68314c2ca60a7d04858334c3e161f4b048e85b542e821ff50b9a4ec1e1002164b05a58314c3ea617b30ba98c77411020cc904f44c41e100231dd044087c541aa93607840085eb42f420b5506aa87b9472160c530bd987ba43cba16211ca94c01e10a61e5306298254c6ff70d730f398efee51762f9a95fdc2ffc3ffe3deb065085e8463ba085305298354c2ea60c530b2982d4c3ea617b306058212c1b160b4b1bbd85d343fae0ad7051b858dc184e096706ab87b5c5a75377b860087ffc72f63bbb19bdc7d9c1b6e3d7b8bbb85a042c4e) (ReplayFast.packedGroup 6 0x1fa8ae28c200417fe17ff0fff828342fa20881054a961463cea16d50f1a5214612460bff0bff87ffc165a172d0f3a85b541b461fcd0f1a55e462be217ad049182ffc2ffe1fff3d48827d42fea1df50fb8830cc1466163306298594c12a60933048587e2c2c960bcb0f8585a2c3c120d6d0bce87e74131a0b2d0b96879d42daa0da30fb1878d2f523080105e285eb412460bff0bff87ffcf42208f10fb888eac194a0c25049287c94c8421fd10be8857d417ea0933069982ccc2e661f3306298594c12a60b530fa987acc2f66170b05458332c185616d305e987dcc10961e5304a582c2c1056088106b685a542f3a0b9d042e826343c421fdd047487f248c220da30696879d42daa09910f1a82c6412b146118b3e82b8af42308010af885eb412460c3305198314c2ca608530569824cc3f16164b05e585e2c3c120d6d0bce821743f3a098d0b4485cb43c420da3044087f342fa20de5050655f86100215f10bd68248cd6c2179d2b70830cc14660c530b298214c12660ab30fc58592c1796178b3210878241ada0c1d040e82034f0421fcd04408368c3c2616130f4482084151956e1840082f142f5a092305ff823c43ee21f25321085f4412660d33059987ccc18a6165304a987d4c2f660b8b06658212c3ca6094b0415822041ada0c1d050e82074101a1fcd06d18584c151a17dd0b10823a2d6c3080105e285eb417fe6661047887dc43e4a64210be8824cc1a660b3306298594c12a617b306658212c3ca6094b0f46822043f3a162106b68287411d217dcb330c57c42f5a09230619828cc18a61653049987e2c2c960bcb0bc5878243d1a168d0fce85cb41ada0da3060e820743f9a080cb830c5eb412460bff0bff87ffc12da17030f818220c19060ca305518271c178e16570efb82c7c16be097f04ff829b42cda15ff047f8299c3f260849051c833d491420bdf2c509e284f54151a18400857c4136216b10f04824cc16660c5304a9830cc3ca65340bd50c200417fe57c106ee8263c19960acb062982d4c10a609330f198be6cae4264a184d082a84110178a1b79082f12b1431e3705a688ee291437f210f1b942861a0a40a0b050c338461e140a18ba68cd62fe430bc52d909bc862ff257c104c75dc862ff631caab90c30142c0a1e6f389082abab64308012be08263c2f422f9b0602858143cde0aaf3d109b884e2420d3305998594c12a615f30f299d084110171218af89908419e208f104e882ac43c116e218b6482f4419720cf10b799188662e26420bd10c200418660a3306298594c10a609f30f799d084110216c905e8832e2e8431eb10b54879e2c84315f1196382f12f04317d1060685e2c2ca60a333aa0857c4178a17d10678830341b1222e305c555f06120a2f9ab3e0c200410a6093304409af062be22c270678827443c1163c184298794c18a609530f59835cc3ce617c919c9597062d621770a2e0c2454f3830db1054682cb44b1549c1844082794918151c18581859ec12f60b7b049587cac15561e2b050d859ac44f22d90bd60c24ac3e561e2b0b5d8286c44f23a50b160c2ffc3ffe0a07067a87b1ad9830c010fd6825241a9217e8b260c2f1415321e25044c563063e56172b113c52306122a1654b860c20042be20bc506058582c18a60b530429824cc3c6608810f048350443f15b418f688fc2cea814b4185e282764477d5341867898d062fa20880a1a0c7eb41aba1f5d06815b50615d6092b26205d5067cd60bc4aaa0c57c49c823ac73ca0c20042f5a093305998314c12a617b30f298252c3dd22efd107f53906100215f105e2824443f0a0b890478833c413a21f0906e895604c88217b306298214c58654c418b9d859ec63920bacb220c20042f5a09230f748c3341842088104298294c3ca60d531b858314c2ca6095305a9835cc1766084b0f3987f2c1b161fa90b0c82bd4192a165d064c832342cfa0d2d06d1556062e2e1e3f059792604619a31970bd75260617fe17ff0fff85ecc3f66087306298594c12a6090b0ff987c2c2d1616d50f3a82cd414fa39feb940c20042be20bc505ff85ffc3ffe08b53980948042f661fb304398314c2ca609530429824cc12160b730ff987c2c2d1608810b6a879d4584e1e09048887e1473fe0a7d056485a62e6030bc505ff85ffc3ffe1e110664827a42f661fb304398314c2ca6095304998242c3e160a4b0b4585b543cea3e6b0400857c4178a17ff0f048362419e20b410be8834d4126a167d051654806100215f105e285eb43dd22efd38008220413520c211613835b411e2094b05c48cdc2e00315f105ff85ffc3ffe08530f298314c12a617f30b8582a2c16660d0b0f3a85b54758e39ff8af882f1412220b89067887c241ba217e5049a4ebfe2c0a0c0506174cbfe100217ad0619878cc18a60b5304298592c18e626ea907fc94841ad93f7f860087eb41a461fff04ea82a5c10fe1fa305d382b7c7b26173b0f9d822ec1976092b059587cac11561e2b05ad85aec1b56087b056d829ac1af6297913208d9ac12a20b030b8885df419021ec105b6823543f6a0d9491dfc86fc557e089706bb857bc1b3e1fbf04bf88ada437f0b050bf387adc2ede0c1f058f88ada557f08010af885eb46b5e3e3f0b8087c041aa20b510ba88265c1b2e0c570fb8830cc3c660c5305a98592c18e61ee916b28bbf43dce0d6d0f548c65c1bcd3e3f840085eb4507e0d6505b28585c18be09550f0587d4c14e62d6515db878ba507f08010af885eb471de3adf0524879242d6e097704f485ecc3f660c7306298594c16a6093305b9878cc758e0bc5048887e142e313adf8af885eb412463fef1daf88d7c3c220cc904f487ecc2ca60b73044c85c643d7a1705115b4ed7e124609a305df88ada46bf08010af88248c6b3e17050ff785fc410123dc71b038fe7c12aa1ee50b72820d4186a221f19db8314c3dd2085304998592c110209a91da04fe7e4f3e1ee9177e8afba4f3f17b30fd98314c2ca6390b05b9829f44f81359f840085eb4124622b70b5e87af4172e0c6d1a4f8afbc3dd2)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1e7b04bd824ac16561f2b0f4d85e6c2d7608fb0efd836ac2fd60d5b0bdd8201c14361efb05b185c44182a09510bc8909a42d4a0be304f18591418464a6905b6826741b860de90fbc529a63f5a172905f6833742fd142698fd6879941b8a646905e18290c63220af8b234c7eb43fc60c2304be9a1a613860beca434c2f142f5a1fad069182754dee26e290b3d879ec12f61e65049582cac3e560d450bcd82d6c2db61edb0b5d85a6c3c761efb0f6a878b417461ee31acc87c442f221e2306118279c2dce0dc5065687f442db209c3355882fb4132a17ed063a835b43efa085d05ac5aaa613aa0d4d0b70836b412a208750b888340c94520daaa654c2f141a460ce704ec954a41a2e6dc906a6836b4175a1f2d3394902a62c5a7f2985b1877ec12561fbb0b3d821d46cd56729869187c5cfc526d2937b8859ec12f6092b0f95877ec3df637b305b15b4a6180a633106d882f9aaa534c89211492d028a5316dd045e832f41a2e4b4106735c4a6991251298fff85a9c845222b6bf14c2f143f0a6070b714c348c13aa16a50bf18872c3c5a092b0f1d9edc494530b2b0f3d5c8a618a616f2a914d4fc4eae27df0a114d29c4a7e17c2985e285eb412460bbd05a7832fc179e08af04ec85b943fa26bc93558832a41ab16029840082f142f5a0a490b24879241a6e173732608276416e639b104745af2610020bc50fe883614119261c92dd89ce2411016dc9997f9ca029b930aeb0f75837ac12561f2b0555859ec13761ffb18135c72671822ff535b8587263c22174104698334c18a616530499828ccd41166c98f9682d8a8d9315f104298794c18a60953061982ccc475664210f04833c411e209d106d88ebfaa99357c12d2482c3c5f3608010af882f142f5a09230fff85814180a0b2f0bd7836c467e6473120589ce24f492088105e885b243ee20c330519878cc18a6165305a98374c12660ab305e58334c3de60c730f489908445ea09e9131285844104a1e2506b6878243d120ab90b968360c1b457a498f8a9fc22b4933f973dc4836b42c9a2f9b0b02830143f8638c1040082f14bb120d0335b88203c181e170f0fbe85ff42fee0db10fe887fdc2db2248b39c49aac4168a08810f88836a416b17b8997fa96e266182092b0b3d89bc2e713085312c598e2618a60c3311d55f6261256167aaec4dadc41a064b410bfe85e3c67e60b8ea2c4c27644bed798985ff85ffc3ffe1f7f051c85e9aa3130bff0fff8787c147208a6af44c2ffc3ffe09f7051c8589aad130bff0fff8281c14721ec6ad44d908467927908a544c2004178a0a210b10823c43e4a642118c487ba29913164b04a582d2c18a609530fa9830cc166617533844d9084a113080135048dd2a8113227919f85fc262be217ad0fff923c4f2123f910619878cc7b560c5305a982b4c1ba61f8b0b05825543dca16e506b682bd4135226970f1085a241321790985e285eb43e4a642104998314c2f660c0b0f748255413523928a704c214c3ca60c5304a9830cc166664211fc85a826801215f0a504c57c48812754111d58782412660d3317d58314c2ca617b305d99802288130c330f198f6ac18a60b5306d9831ccc0131fa90b7450026ea823ac6bff8c7b942dca32433c3882bd418a6773106198212c7f221653069999082e7e30c11060054fc62f5a1edd04ee835b2fbe308010b258252c16960c5304a987d4c18660b330ba999084a68149f186d6824b461820bb504959b9c2fde31edd04ee8fb72dde3173b3d60822eaede3209306058582c3c161df106c48314c16a61f533860824cc1b66088b0f19829cc2dd22e5d04788d8cc3f520a890644834546ab548f18b3a8c8d42cea32d31e458582c79c62c26b7b8c348c13aa0b033db88378c12562620bdb8c5aec3bf63670b5b8c7eb41a460b03068182df41afa1dfd04fe9b5c616c6380b05f65d5c62c96094b06298254c18660b3332109af0292e3164d05a18afd2a2e3164104f08a72c3c557e7185d68e8e41b596e718b3d9a9c29ce308010bd68220414a663c10b29821b463256a718fbe8340a94e317ad0f369c182a4e315f10f0498ec488e17c7185e28a01410a6258b06298362418661770a238c20b4111178718bd687a2c3f16164b06b682bd4ee6160718488901c6178a0b8906e8956c2df631fad069187eac2cd6092b055591ac2f76326611fb056ec6136216b131d89a6c41ba26db0b1d8c20042be21e1104888ec02db630bc534d882e24ab63082d0678822241466165306595a6c62be20bc528d0878243e4a09331c5083262bd6308f306798314c12a60c3305999f2c28d6316bb0efd82dec76116ab18bb987dcc18a616530619834ccf96364210678572c619921e110b8c532c6750216c50f32552c63fa21f71153c822e2f1630a4d2f98562c61ada164b06298332c1bb950b18b62960c2c1630b7d05b1502c63d165b3104c557cc652520b0914bc8bf22ee6317ad0bce87e743d1947318b258252cb6630c5304a9830cc16665331b210823c2c6630bc50bd68248cafc257910436830743fda0a1d040e980c411e21f71065282494c8421fd10afa824cc1a660b330b9987ccc18a6165304a982d4c3ea6170b054582e2c1856084b0f2982c2c10565c512e6882b8c1b460d2d04c68330c75fd58318f328216c750270318495878ac52f160318400857c4178a09230619828cc2c661e3306298594c12a60b5304298374c12660ab306d9823cc13e6080b04858222c3f160bcb0b158334c13a61ef30ef987c2c2f160a2b05f985a2c18e60acb32108782490a2695104469d344141a17d104409734411221e890be282894158a2e52ae68c2ffc2ffe1fff2c285d34610020bc5049182ffc2ffe1fff0fe6857d41b460ac506098330c14261e890bee878e419726351050087f04112208e90f3a85b5413b20d11069a58d4610020bc50fff822042e821e11051a85f54188a16b5055287b643d216951840082f1412460bff04c6971443f9a15f506d182b143d1208210f4a82a44156a0d13069282294157217dd0b1c823a42cf2) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x45c585e2830142c0a0baf0697823241b0a46c53890824cc2e660c5305a985ecc1ae609733e6251b1618660a330f198314c2ca60b530b3982dcc18e67cc58f8c823a411521618a662ccbfc475678c4aa62c3004f48a0c8136dc5e3162be232ff2aa083324ea82298904f4583162be27e2939ac9f7c2be8b0c0136dc93d1619025b84bba2c2ffc2ffe1fff0bbf87dfc2e8e1e970bd391514a68b1fa517cd58d16c9420800a1a2dcee4db717d459e1d9751681b253f0b6a2c5aec3bf67644baa2d45c4180155458bff9b9e42dbd454586009e9141902092136dc5251615d61eeb06f5824ac3e560aab0b3d826ec3ff6764585819cf641a0566458b0282d0c3c457a45993282c2415d6092b0b3d96114a089624594948a5e2848b08011b859e50465fe088132108be42a88b084d264494fc4791578458b218208ab08b20c105848f1546ce17045a6e482c22a08b0b090b7587bac1bd60b2b0f9582aac2f5609bb0ffd8ffe43f217b859a8482f12b70b1fad3e42986141a06175d3bdc95614149a1fe5056a8236c3f6a67b8aac2c7ed41b2a0b5b0fad824ac3e56163b0b9d82cecf50961858600825ec16f61f2b055582b6c2cd609510f608353415a97a8586918275410c60c630f16826b42f6a08aca142c7b0412a17c85a1829921418d61f2b056d8353419a964858600825443d820b11046a8236c19b60adb049582cac3e560aeb049d878ec10f608bb04bd8340c16120d2304ea8218c3c5a09ad043a8f5c2860b0d2305268335411b60adb049587cac127608bb04bd836b46b020d02a482c30041a4617ff36dc83214150a16850f428261c2fce1eb70bb785fbc183e0b1f06318583cd9f26805052693ae42c825805066a82b6c3e56097b068187c443efa47f8ac02c7c8418016805a97c8340c3efa0c010f8891fe42c821e2b04958236c5ac27cd90fda8fd828ff30801060082f142f5a0bc10f9082e441b220b210b909f364199e092b0f6c87a6c18f61ffd1e69836742df209af04fc822a4168a0b590bb987dcc18a616530bd98294c3c96088106b68272411d209a106a68bf1aa5f30c010b3d94de412561e2b14e45b3e618021fad04ea82c0c2cf61e7b04bd82dec12560b2b0f9582aac3c560dab0b8d8356c15b6166b0b20825443e421711066a823543f320a4d0f4e85852a6f31fad04ea879ec12f60b2b0f958356c15b608d5044e858528af30bc504648361415716979840085eb415920cc91b90585e61a46096306b185e5c54616e798fd68348c157a6a790fde8258c1ac6179719325a9e61a4617ff0fff9e1e4ff720c8505428205c1b6e17ef0453821242dc2090515f85e1e62ffe1fff0bbb836fc174e08490b7098f647b257fb98bff9aae43d2e08f72be05dee63f5a175d3ddc59ee612560b5b06ca5eee63f6a0b0906ca8c2842dd573b9b7d88b852a7731f2b05558cc4c2ff60bbb1ffc5b6e613aa0b09057587bac1bd6092b0f9582aac13561fab0b3d826ec3ff6095105818340ce7b21710a75cc78ac1956092b05558236c2cf60bbb37ec5aae618021fad0fff9d2e412920d490fb38589c2dc23e130ff45d2e63ffe4b390413821242dc263d904829c8e41a460d4d0f118588c175a0dad0f7185c4cee730d23113582d8cb2b21dfb3ec49adc2d6730af50b4652ce6f2721fa5058482bac3dd6092b0f958206c2cf6172b04dd82c0cd1b259d8bc9cdf8e4827268d8b49cc348c13aa177d06f18f5c413594139848288b2afc730d2331ec83534120a3b7305d6836b4e4727a398f118588c3dc6171305b15c8e615f61efb04fd824ac3e5608ab0b5d825ec2c365439acec82c0ac87316710f3883744a34158398400857c413a20bd11d80540e612561f2b046d859ec13766fd9858189fe41a0577d984008214c13e63df104405ef661666259106b65af663fa20db10bb85cf663f5a3309069158f662e7608bb065d824ac3e5608ab0b5d8286c1af60b030482967663f5a0819060c90d04193a0becb0ecc206c3f76167b057d8306416061e230414894aacdb30b4d11e451b66149a30c106d6824ac2cf632c8b96cc314c2ca60c3306999c482f9b31fad04ea8256c11b6167b046a833541606089d052685852d1b30c010470879842c8150d984789a824586540d984008592c12960b4b23988314c12a61f5304d8830cc16661753350482202e6b30cb10f0454d663c56172b0655824ac3e560aab0b3d9dc82eab3173b065d824ac11560d7b3db8565661a461f2d3f9452566f6e20d03049585cec82b3087504d65f96618023f9726e48304418021fff0584835443ea208d1066885d9c3fce1617064b82e5c2cae0a8104c08209cdfd25d990b6e822f4197a3ee1041e8345c19ce16bb0f5d826ec12560b2b0f95859ec2f561feb04cd85fec2f2216e704b48afcc17ce0c05057c87de42f867e70aeccc348cd6e2167b0f3d825ec1af6092b059587cac11561e1b0f4d85e6c2d761dfb0bf585c6c2d361e3b04038286c3df6165b330c8339ca93209ad0f9682d8c3c8a0b7d0bc887f8c12321e4305218ffd2a9330d2304ea934642c0a0c0504f382f9c1b625d19278c82d8c3c5a1f2d0b26836b29e330bc5049185d8c2c5a1f170fe887dc418660c5304f982f2c1b460cc30fa2825e2ba3308a90bc885b9a9a330bc506918275480321f170f1687b8c6b321e2304f3835343fa20d170bc893224845216e71ed58e72c48d566198482908641a460bad04d687cb416c61e450bc8909a284330d2304ea90064dc521e2d0f3282e8c16fa1ee3061185e441b8a09190bbc8316410a20818a00cc348c7fe65fe98b1699b22dfd30d230573914a4995209051be98b534d5520d172644977a42c9a3ff305d687cb481515de985e285eb41a4609d50f8b85b94ded26f713714921a42cf61e7b04bd8799412560b2b0f9585e6c2d7617eb0b4d8356c3c7617bb050d87bec182a1e2d05d18378c3dc635990bc88308c13ce0dc5253487f441b0a17b90bf682674bd621e3906b687d242e2a1739116982552ded30bad04d687cb44de21fad0691827542cf6) (ReplayFast.packedGroup 6 0xc73062982d4c10a609330f19833c41ba26b24a206c5f341759780d8bd9827a2b01b08010bd68214c2c9620fea806c2f145aca08c906c285ecc604a1fb2a7fac2f142f5a1fad04918348cd86a5a352c9a85c5cf1ca0bad06d685f342c5a092d0426889ac1a2e081305498224c2e260d030b3d879ec12f6092b059587cac17561e1b0f8d85aec2fd6171b056d87bec621a6645041182694180a09e70f418583412860be7056a85d5416520bed06d8832843c2a0d9d056e988d4f86a087d068c9d1d4d8ea1ec9060e98dd418a6093305e5990841b46178529ba82f4413a26b34a9bace9e41ae1637585e287b4c186617b30b7985c2c1856797506b8824941571797585e28248c3ffe097105e8827441a2227b90b9a832d4e4ea16a91d78823a42da608a50f128594c15c617cb06d15c9d610020bc50440960e414a617453bda5b1d62f5a0bff2c585d1d610020bc536da99ed412e20bd104e89acd418a63a4d0b5482204b0720a530ba287c44ef6b16530b5987a22cf6b0bc50bd69fe941ada1ec905f29b4d41ae20b8904929acd4e4520ab8b6dac5eb4a36a7fa506b687b24123a174b0629824cc17966421309a546d617a209d10fd68348c109a226b068b8204c152608930b898340c2cf61e7b04bd824ac16561f2b05d58786c3e3616bb0bf585c6c15b61efb18868208c134a1e830b068250c15aa1755059482fb43c2a0add311a821f4d66a0c530ba58e9347c922c48b59ac20042be208530569824cc11021e0904488ebc2da6b080106198314c10a60ad3044087c4475e15935baac82eb41b5a162d0f969dce2c26b092306d89dce41ae2081305198368c2ca60c7d06c187d2c12395a358fc687c5ad46b0bc5321093714170a4470b11adf0d410a20a58be1ac786419b21f90b61ad80d4eab27e5906d6832842f420d170bda821d419aa0d0316f882b6ac06b0d230b8b9d3541a2e78e505d6836b4125a6ed50f7a858b4ee7208930b898340c12f61f2b056d87bec621a664504118301413ce160d05f382b542eaa0db106508785481620af5054687e2ce5b2084ab76ac348c13aa72d50b3d879ec12560b2b049d878ec6a4208acb96ac348c13aa0b0306818378cdaaa1e2d3852877eae9ab17a10b3a97d52c9ab16e5286a87b7413ba53f11f6e82c54fbe150d5991a8a5cc16aa2a13239257d5681b25a95048a9dd56a7e20d54abaac2e341a9a164d068b87c5c2f4216e5206c96a54fcb253f11a5885c5abaab3d6b04b35b5561a460bad1fe0836b2aaab0bc528f29f954171a71550bfc82134ca297155b0aa8aae43ccd615591dc91954eca97e55ad2a9e9548caa3d6b3b2ac335c186e17d73fb2519563df22f9abd2acf5ac3ccd5a558400857c4178a17ad053885fe4ca2a17a13f2c9fe5416a2175104cb82c5c3ee216750619878cc18a60b530b258582ca7e22834bfcac5eb412465c950f5e826f42d461ea30b1f859d49d2a43453aca9f65471820b0321d28340afb2b164d065f82454b52a40e4bacac5cec19763cb30495822ac2c0a16bb0efd835ec16060d0332d287c447ff2164d3e1453a566182092b0b3d99a56baca0d02a34ac24541aaa5a9586058582c18a60b530429824cc3c667c95b2109f892b92b15f10491924542e0a1f05044287c8c15de1675289282004178a1f8f25a082764a7e21edd04ee8592c16960c530fa9835cc2de609cb0ba9972c411020b151f6e85b943dde1f832a8a828bc2c0a4970aa8ac23243e71651584778245c19be1edf3fb25a4562e9a23b8a48ac57c412467f65066682b342d9a1ecd0ff8830242e4608a33d0a8f5ac2fad7a15853893054109a0cdf3c5887e342e7d62158b9d832ec125608ab06bd9b512982b0bff0fff967941a32434506509179452f20cdf3f2c820fc2cea264b29f8827742c960c530f6985c2c2d961e7d0f1a82cd413ca0d10a5f2c59d44c9653f10b258792c16960c530b2987d4c1816084b0ba9943928bcb1e2b3ec491d92b3cb0bc50f2782764edca51e5afa28a5e43c5653590495859ec84ca0d02bb72c337c76be17a129f88592c3c96094b05a58314c2ca609530fa99f9641816084b059985d4c7c8216752872513961b5a78e5865d822ac1af60b0332d28340aa1cb0801134b9270281cb16e50b2a5fd9671826f64afb2c2cccc1896f6585818340c10fa3d6b3a3294d928ecb172b065587cac155617fb05dd9d912a6cb584506eb9b5948f4a54c4aeb2db99418016d6585e282e34bcca0ca121a297d142eae09d704ec859d4456e51658f6e827743f2a08551f6e57996ccca4e64b732c2484a0894e65a1a297d14b4ca09d6b332d099413ae51252d32c24542cea3c3b0f6e827745d7a2226a132ca5e416c20c610b9594ee419557465aa6283284a0ca297905b0831842e560cab29ac94ee2a0cb7aa505c69f6948f497fa58b258252c18a60953061982cccc8420d70a3d2c3004874a173b049582eac2d761dfb1ffc96692874b7ca506915f6961a4675590efe82eb41b5a0de33b9c596962e7669a504959b512b34b09210fc85a6962e761f3b045d824ac16561f2b0b5d831ec3bf6087b0f7d8ffe44a563cd304115ea96954a7e5928929f512954b0d2324929b494fcb274a53e52c2eb41b5a0de30449889aae94b173b33928f2cac94b0d2304ea82eb41bc61e2d18609c2961256163aa852c57c410a61e5306298254c18660b33321095c964f661e08b392d1714fa494725840082f141b126324b592c20042be264210f0498c9619e22c2731a05f49612566d4505275b496178a1fad0691827643db20a4f0b6782df41afa6124a492d7894149e5125a4a282c22c24b0bfd0afe9b5c2fc4b50d904005789610020c010af882f1413b26dc50b268237cfc527e590faf96f143c120933069982ccc2e660c530b298254c16a60c3306b985b4c3ca609733de2824943e2209213aa287904110209b1054a878843ed20ca9119451f1617820880bde2d468411e15bc58bd685ac4475657e12bc8821b41592081d060e980c2db8b6dc92662537162be264210f0482ac41ae1))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa730f888fe44722a2e490f1087c94119e1eaf2c06827a47bd60c050b6287b243f1e1e650522828ba967b15f104919e4f4159a16cd0f6685efc3cfe0c0904518213497ca7e59041f5e4f6e87a0b8d231e93224b52a164d0f5f85b94ce3a34b1059f958f46c667edcab1ec214cc71250a4a31eca8c4f47b08010af882f142f5a5edd2a648280413ca16751e4582d54646a76f0ba1ec2004dbba0a0104f28a8c4907a683d97fa94072907b1fad069182a0c2d06084d2d4a958b4a9ba09c927ce8b284125a61dd06028581412de16af06d88afccb0ba0bd106299d0749a396ddd84269bb7454621fad069197b7415061683059f9077412de0c0530eeccfd4144541dd95f99fb762f22082eaf6ed5324ddbb08010b3a923c4671956dd85ff857fc3f2e161f0f2f831fc15fe68dcb96ec59d4646952dd8575837ac12560aab0b9d87fec175a5fe906d6553762f5a4c892d4a835b42e2a0954b46ede674109a5d4504009e9742ed2689d0629830cc3d660c0b0b85905746c0e167539ae85884b5123f90b9aec20042be217ad04408794c2ea609530fa982ccc1a160b4b321085b5411e20cf10b58960e4798e549d184050576100217ad04f28350413920955067887974f7b26420bd2ec20042f5a0bff3bce8280413ca5a951a5882554127e1e5d222e910249412330135045117617fe08a92b8e561762be20bc50fff8374c12660ab30f48990843c1217450f4453e762c225b40bbcec2004d73a0c210b1091cc481627f08b5cec2004178a0bff04408214c18a60c330bd9827a43db217cf11d5951142f22093ebccedec74109a689d0629830cc3d6617b30b8597514100215f105e285eb43dd209d90f92833c41a823f9104408794c12a60b33068588eaca88a1e092c1c85b54a93b1f090b8487f243dca161d0b9a5a27610a609330b2599084a7e20bff2d4a9422461123dab049f95c762f2217ceb38ec5ecc8c42620cbd8ec213481b253f10b7485ecc18e60c5305a98214c12661e33384453476100215f12b0e94fc42c96094b05a59fe9418a609530fa987ac4156208d3059985d4c11022b890f0455876100215f10b7485ecc18e60c5305a98214c12661e333210937141ae21df10f588ee22e83b0bc5061985ecc2de609e90f92878941ae21fb90b9c54076100217ad0fff999b4f95a0a490b248341c2e0e0d670bb385adc12ee1e01051382124a3ca1fb726f6997b4171a084d3576537b6178a17f9348a8255acbdb15f12d7685d3412ae17a13f2c831dc2c9a16770b72958b41816160b062982d4c12661e33321088eacae495aeda5769abb647720956a576c29c42f427e59063b859d4971a0bad06d685f34125a0bc50fff82454e6da5b6d2b168302c2c161e0b062982d4c3ea60dd30445878cc14e623ab047487b642d2249f0adb6c375417aa512530145cdb6cada562d0b72859dc2c5a30c1049587eac2cf666951ce0595b6178a1fff06058582c3c160c5305a987d4c1ba6088b0f19829cc7c9e552d047487b642d21666d840085eb43ffe0d6505b285d94170e1f87060b8585c1ade099f065382124a3ca586d0f8f591b63c1217090f84824d2b0db15f13956976b4875a174d0b2685b5c2d3e17a13f2c8327c2cea562d06058582c18a60b5304998222c3c6664211f2795c92875b4b8d2206956b2bb5b0bc50f7c85fe4814216d6aad6c57c4855a0a710bd09f964193e16750b2a8302c1416160b06298594c16a60933044587c2c3c6664211f27824d419e217090f045cab6171a084d11dc85b5a855b2ab90b6b5f2b6100215f10fff9c0b412020de105f085f8410220a0906038581c3e8e09c7042494794188e652d2d9682134b65a17a125c6836b4125a6b2cad96caae43c0d6b2dadc48291c2cea09152a968222c19160c530b298302c3c967754aa96c59d45b81652d85c6960b42e9a1e070bd0859343c8e16e5331694fc42c960c530605958b4e08a0a46ab16c59d49181662da21698854e3920a470b3a8245469620c0b05058314c2ca6088b0f8587ad4126a092d0be6826b2885b0bc522c482a1ab05b0bc50bfc85d343c0d702d849187ffcdd9a0ca3055182f1c18ae1657053382124a3ca0bdf22e682e3494e253cd3c5098f32a79b43cd31e6c5d343c6d43cd853885e84fcb2164d069f85afc2dca5a951a5851736178a5ecd053885fe42f42084d253898736fcb20d3f0b3a91a52bd9b23b90f1b5bb363ffe510d0fe38209c3e4e0da70fd38281c8caa1fff316694494124d62cd85e28346413b2734d04c49bd34171a68ccaa66c30043f5a09d5044e83304142968cd8fff92e34175a0dad11738309c3f1a7b4d04d35bd36969a4b8d05d6836b4f69a38c1396a5ed363f5a0d2304ea9fa32969b1fff21a65cd363ffe7f8d3aa68269a869b174d06a68309c2d4e644d38945d536a68a764d342687ffc8f1a7e292f26944a4172a2f9b3de294684c66232feaf26c252c8e6209532fb25d936d09a644d2a2698d1410a60c5306199f1345f35724d85e2836143fa265c129385f1363ffe1605060282c9cd7b21726aa26c7ffc8099644d8fff85a9ca2523b2118ee5a1363ffe504d0bc685a9aa09b1fff0fc690136cdb20c26bfc6df634171a53450fff9ee34af1b16a704268e6ea8f1b22e706135ee3671820d0339c682c22971b75593c725ce361a466d4126e48224c89c97d8d8b269e234a68a1fad069187ffc13aa548d28949ac34991a0c273f2c9e394175a0dad3f46cc3042c5a092b0fdd859ec15f60b030681894ac2efa6d5504498208c3c460b6d05fd8301416560cfb06e1532361a0a22cb18d45523645ce1fff206c8309af11b1fff065090234ea1a6b0d0b5383154a2c9408d8fff83284ce1a0a4d0f2685a9c2f420c26b386c7ffcea1a6b0d12fb85a9ad61b46d92586c5cec11760cbb049587cac115616bb056d835ecdfb1750d8fff87e24184e0b090bd082bac3dd650390b535c436140a09f0a886c3004178a084939f8955541aa21fe7064b82e5c150209812eaa829c42ff2575527fa5c836178a17450b3c588362f66) (ReplayFast.packedGroup 6 0xd2704939f68c84895f938fff829d42eea274b3a8985a9acf2708bd3c1151e4e178a1fff254985a9c2eea0d4d045e9f2b42f4a0bd90fec8349c124e3dab16b28dc2c2f661fb317d58314c2ca609f3065991a4c832709a719fa9d88c2c4617270fa182d1411523f62a349c7f44a01a4dc504889a8d295277c933149859d4ea25629393a582134f4797c938fff82f643fb20d2704938f6ac5aca370b0bd98beac18a664213f899403417a2084d33e05fc4e109a2bf2af89c2ffc8a260a7512c98852c4e960cf50bd0857fc3f2e1ef70b0f8797c15fe7512a189c581416860a22ae89c590c12866d70a689c3134c9a97513842697d52aa271f2b0f7d999128a2717930fd68348c17fe400331099304c171a4e13054185a0c80c61dfea709c2ffcf4260ddf04ef8bfd4a5c57a1385ff9c84c2dfe08bd29715c84ed3c662452ff15884e17fe0cf70f7b857dcdbc61fb6a609c2ffcc5c60ca13409877fc2fbe0a393cd15a04e17fe4ee32b7182ffc9bc652e306ef97f8ed34617a52731836b4175a4be314609ef8e3f5a08db057d9498a97c70d230b5d826ec12561f2b057d85fecf4716de3851c9868a9bc70bff22f18377c13be2ff4a2f1c2ffcddc616ff34f1c830483c549e385e2823142d620a910f445078e3f5a163d0b9e82fb2ddc70a3926d153b8e17fe46e32b71c5bfc14726178a371c2ffc1a9a0ddf051c94b8c3f862f9aa971c28e4ff4562e385ff97e8c2dba4c63056c85e942fb20dd9051c85d3c2f9e15ff0eff87e5c2c3e1e5f063f82bfc2dfe0ddf06a68348c17fe4e6306d682eb48ac60abf19fa8c3042c5a1e230b11824ac2c1a1713046d82d8c15aa17fb11508a5e28ac70801338e9f8a4ac7a7e63044085f441bca0cc930e45f98e2f5a09b106549118a9cc71fad0b9d822ec12561f2b0f1585aec15b61efb14bc9498e19aa0ad50f118588c153a08dd05f65318e17fe686306ef83534be614463abf0823a4143a5790b431c7eb41a467fa3054185a0c80c749a30bef5fe8ec2f2501cafd1d7a8c14727ba3062f8357c3e3e08bd33365ee8ee746170304ff9fa8c17bd73a3b6d185f7c13be2ff5328a5f68e7b56206b35045b68eeb464da3b0bc9868aeb471fad069182a0c2d0649a2bcd1c22f41a9a69a397e482c22934708bd06a68cfd4104561a3a80e9068e41822640bf51c22f4a0395ea385ff857fc3bfe1f970b0f8797c18fe0aff0b7f8377c3f5a0d4d3e51858f42e7a3a92be51c2004178a0bff206c9050cb04616b106d8859bc180a7623055f99c74ac7a643929118d8ccc80608810be7879041bca16c5266182eb42f9a6e2306579748c19e209250f928e66ca3855d238bd68248c18660a3306298594c12660db30bc58372c74421fa905068584410da08430671901c2dc4726250b6492822ec471fad06918cfd43c4616230b218250c3d8609c336b85488e10020bc5338e958f43dd216e9044087c943c4a0941203894682f04733f533225608e10020bc505ff902c4de860c330519878cc7b560c530b2982d4c2f9e08530499836cc11e609f30fc587bcc18e60dd904408790499860dad04969870cb28663430f74832bc2cde3aff04ec85b14a3876e030ba75870e178a17ad3e61835b43f5209c904f487894e5860bd10b9c82ae410f21783359c5cb0e17fe0caf0b1c8581489857cc38bd6859743cba098ca661c30042e76092b0f1589932898715f10bd687aa41ada0be504e493e743c12720d0fa18cfd42c456f43840082f1411e21f7111d587c94171264211840824cc1a820c533c0658d0e178a0c330f198314c16a608f304f9831cc2c721ee90412831e2b287080139c4822042d920bd1110585ba28287080105ff82804136240b12b4182afc15ea33f53322832bce7125c430be783764c70675832621859bab8873dab17d594cc2988717ad202182b0c1ada1ec90b7485ecc18e60c5305a9824cc3c667120a021c2f14b7060c330f198314c16a609f30639825e4104a1ee8adc1d2a24e2421e8d06998594c109563838fd6830142d8a1e230b118250cdd0575838bd687eb417fe0ca90b54826a42f9e166f06b6830142d8a17ed0f118588cdd071ec304e18eecc17d9568385e282ffcce3a39150be783764b10608f10fb887c94c8421fd10f749e504195e16a90ba785814148a50b10b375620e17fe0c3305198314c2ca608f304f987e2c11960bcb0f799340c2d52580d0b37878e45dfa0c050b6285d3c9c0609850522832bc3fa21ec90b9c5340e178a0bff0f7485ba413b208250f1285d3cb806166f0f1c830142d8a660306579b80e148a4e038f32932c4e062085ab301c5eb4124654b10f6482e0c1ada0da30b4a8230c131a091304ae5700e2f5a0c7904bc858e415863fc8b201c2ffc15b217d906ec827a43dd2174f0be782aa4d2f1400385ff85e849bfa17d906ec828e42bfe1f970f7b8587c3cbe0c7f057f85d3c2f9e084d2ea28f6ac6e162fab3e4a537f6100217ad05ff95bf414921649067b87bdc2bee501d0b6e85ba414e61f530f0582134a4fa7e59063b55bf6100217ad2b6e99df41aca0b650bb28305c1ade099f062f8357cccda16dd04268255418160a0b0b058314c2ca60b5304998222c3e161e333210833c49efa7e59064f53df62be216751f27991b2cefb09233ebe85c0c19460aa3062b827fca03a16dd042698732fafb092328be85af42d461ea304cb87bfca03a16dd042696a54a4fa7e590b1f545f6100215f1313e82d442ea20d97052b940742dba084d0fb8878cc16a6160b3f2c82c5ca4fb167519bb589f6ef7a16dd29f88592c12960b4b06298254c3ea60c33059985d4c109a15f105e288eacdf7a17f10ff882e24a1116fbd9c908a504a21977bd860092cf4103e0d1f280e82134ed7a7ebd0f20827947dc27e5905dd82bbc155616751a589cb74195620930f05859043ea60a731b1983644119d61bd85e2827647b8d7ebd840082204e5ba7e5905775daf610020bc50500826c43e2a3ee13f2c85aec15de092b0b3a8f01410b60c0b0b058782c18a60b530fa982b4c3c66)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1746b375dcfc410020bff0bff87ffce1d60d0105808301c2c0e0b0704c385e1c128e0b47046385b1c1b8e0a390fc9833d45fea7cacb875c2ffc2ffe1fff293582dfc2efe1f7f047f833fc2d2e1e970fbb823dc17de17ef0fcf8217c137e0dbf0bd39e62482d66d6b853a823d416ea16df051f85e84ea25796b854d85a6c12560b2b0b5d85bec7dc26644a0b5c5ffcb4d617ff3535959ac109a466aab35c5b7417267744a335cd77417262bb6ad35c5e84d4d716df05c9822f4ee89526b86008348c17fe1fff219582334139a0bcd044b82a5c1aee17770af78367c2f3e1fbf043f829fc12fe0d7f05d387e4c19ea0a391ec985cec3e7608bb065d824ac16561f2b0455878ac2d76096b06ad87f6c15b61efb0535835ec9d560ca10bd08254415be3f7f0588899049e561641052682e44f7614eab85e287eb4ae564f2b056f8fb841a060b032c5587cfc189a62f3061f85e4413fa09cf05f687b641afa094f11df97934a7e158ab86009991481560b31056087d0412a140ab860082c34775254cd214253cae52f22641258655cae171a0d4d0b2682b7c3e7e62f3338e830fcc856179104e750cae18021fad05ff87ffcef9609650fb282394142e1e1705db82dbc3ede0b9f052f8597c12be0b5f0baf82a9c3f260cf53fe59c8ac171a0d4d0b268227cb8561e9eb915d80ac113e582b0f4f83134b85762f3338e82a7c2f220acf3215d4d4c9912563d1b19560ae109a53532d4a949f4fa660a9eb015c22f4805726110baa5ff2e194217a1044f835346c2177cb869182ffc3ffe690b0582832143d0a17e7040b87adc1b6e176f0ef78307c143e1e1f058f85c7c10c60c630453946243f260cf5396582e34bd9617a106a6833babd970d4d0b26833bc13de53532644958f4c5e6671d1b199822c2ddd72cbada590bcc13de092b0f1585aecaa160cef0bd083134c5e6671d0b779bd2c4c3216050602858bc135e17910667948a449996f4b84ea8316c3cb60b2b0555878ec15766cf2ada5d2a2c3efa7d4b065085e8419de08bd3c855f52e849616dd04019652c2c5e3ee10b0285aec69e62618aca5c34e4117a3ee1049e833bc2d76092b0fd582fac1636085b130c83014135e7f13066785ff42dde316b042787e64cb160b28a125dc12cd896535306775b12ef21629790f15834ac12560b2b0b9d834ec1b5a087504565c12e178a558b3c858a5e43c560cab049582aac1636085b0b3d82eec4c320c050b02826bc2c5e758b0f6c893342f660c530bb987c44f709758b9d548333aab17798b06775962e18020b1111a65e62e2be2084d2d4a949f42dde17fd06678f6ac40d623ab32109f8943c120cf12364827444c32162f2a898296a9517430b20458340c2cf60d7b0495822ac3c56093b0b5d8596c1976550b130c836b419de08ad042694d4c9615608b8bc88333a811716dd045e833bc109a5a95293e8fb842dde16bb04958216c4c324b0b860285e44135e2bf3066750c2e2f420cef045e8340cf21670310b3d5542e52f226413c855142e3f767af2bc85c30049e8a4904b485c30043f5a0bff0fff958cc1892094905a485d2416ce1f6704db85edc16ee0af70b7b827dc3bee0bf70b408360419da0aed0b1397a243f260cf534f9832842f426345043b8294c3ca6165304a987dcc3ce60d4d069182754117a79f319fa8e3041a060b030fbe8e0c4daaa5b330b9d87cec180a092b059582adc11f6087b3079972cc1746177cbcf9cb82471826972b4f9d9dcc171a40d906a68593410ee1e77317994d4cce3a563d053b8d8cc2f2208b6bd79c348c2e76167b05d68240c1bc6266ab179c59d49a2542f384ea858ec2e766cf38f1682eb299e7173b32525d3ce1a4668f3040182ff43f321e4505b15a3ce1a460903066c82df44ee960f385e28348c1a320b7d050c82d8c17fa50d3045b59dce1a4609d531b9821343f1a08770f3b822f4cb656373ad4a90364fb661e77338e958f492e66e730efd824ac2e76167b34b9dcb54175949738b6e822f46c660877045b949f42f220a76b739d09cc197608ab06bd8340cc4e6087729a98d8cca4fa08b70bfe829dac4e70b953a39509ce6182092b0b3d9b1ce16066d5506815d1ce178a0d2304ea85cec3e7608bb065d824ac16561f2b045582d6c1ab60adb06bd8585416060d030baa836543bfa17fd05b1822dc16fa1ed91b199f94c3e6d7db3869182754e96616dd29f8821dccb6738c119fa82c0c1a06383136aa96ccc2e761f3b045d82694180a092b059587cac16b608fb0b8d821ec15b65cb305d1877f42efa0d950bcc8214419a95cb3869182d8c1b867844ba59de4cc196e5333045e8e30467ea0b030681821f470620d232d99830148d920ab706d89710c116e2cf505fe982c43e6d5b3386918788c2c461643187054cce10ee527d053b9f4ce51820d230b9d82eb41b5a0b090b1687cb449357933b3c982d0c2c0a28c104ea87aac13561fab054d8278412a209b9052285c42ac670bff0fff940cc1aa217670ff38585c192e0b970bcb8215c2cae1e57041387e4c19ea0a39280e822f41a2e17a104269d354fcb21716a819c2f1417fe1fff2f8987f1c144e1f2706538369c3f4e086706338299c2cce1f93346985e84154263450b538214c14a61e5306a985dd418a6165304a982d4c186608b30af982ccc15e66421045e83534f95a17a505ec87f641a4e092720c987ffc3f1a724d0593858e4531a1fff0fa19fd4c2e4e09c30f618afd4c9a71fad06918790c1a866d70b469d994c2dba5e5327a95434e3db20b45045482562fea70bc505a2822a414f14f538fff97e4cf95a0ad90bd282f643fb20d27049398d4ca6a7084d2ea258d4e178a1fff0b539f94c134e67933b118cfd4164e17270b1182324168a08a906d887d0c11d2390904bc5f94e3f1a4562af29c7ffc171a40d929f8835342d4d66538fff91e4cd4a60b26ad29c58b43fc56a53afc99114c1a9a6252a929c5b1459e562538fff822f4cf267cad04d382b6417b21fd90fc69814a88a71fff0b5382134f47a0ad905ec87f64c0a7) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x167b04bd824ac3e5616bb050d88944103217270f94836c42ee21fd106e8858e43c121745063c5609e16060d032013824ac2d761dfb18d85009e3f5a0d23040d87eec183259d9064e87aec13760b2b0f95834ec2ff6693905be8266463c143c786009a31c10820c410bcb8795c150209810b8b82414197a37d339239c71e13aa0951391c9eb1c2e2209ab06d5824ac165616bb0efd879ec63617ac78fd69531c2cf6097b049587cac175616bb050d87e4418320819063489dcaa98f0b0336a2836641256081b060c5a31e3f5a0d230482832f48e8e15ed0ef682a0c2d060a630fb685e8cce8f6e07061151d1e3f5a0d230bff9b91c11ee16f706769b30410360c1b050d824ac16561f2b049d877ec3c76087b045d825ec16060d03349c82df416c608931e90826b2dc8f1fad0bff9c21c10be165f05af823b4153e167529239c91e19426246a923d091cc48f5a952b165091e500a16a104298294c3ca60d5306298594c12a60b53061985c2c2d660bb30af98322c16660d0b057999084122a428706d793a1c3f56086b0635829ac2cd6092b059587cac11560aab049d831ec10f61f7b050d87bec19760b7b040c8306416060d0304349a4e479a6082905be85d0c18454e8784a887c44142252871a50826b42f9a38c10f9a821f41605528784968e3046121428785e2836c42ee21fd106e8858e47782720d059685d1415866887a4f182ea418f170878fd68348caf8217bd28e05fc1e17fe1fff0f638215c13ee1e1f053f8319cca0e7406ad83c214c12660ab30659878cc49961e090b5882cb416e26b1b31a05d41e3c5216291de15941e120a28631c798de441611690786828355a920f41a328f25c41effe20880a883c363cc20f6a1b21dd912eafc0f0cbd05119b81e15f616fb0f7d827ec12560b2b0f95822ac3c56087b04bd8586c44f22950a103c7ffc3c4e6a1b22035b01e89760b56a603c32f4d981740785ff87a3cb00e4407a2dd912eaf00f1f3d1a295601e17fe6a1b0f475201e1b5a3ff32003832f4166d40078b9d822ec1976092b0f95822ac3bf61efb06bd92feaf7f767bb044f8d284e7f54bfbad998340ae7f70bad06d685f34125a0d052b7d85b74d3f60a9f058482bacd576092b0b3d9cb52d3f708b528fd527ee2dca178d2b16547ee1a460b09376a82bac2c5a092b1135859ec5d5156fbbfdd82a7c2cea6c7b058482bac2dd6092b059582dac10b6163b0fdd859ec15f617ab044d834ec10020bc504918348c122a08ad1eb88e8441026318d044985c4c7a420ca10f328240c86260a230f7a8261410fa1e99049787a0c121a16f10f8887e4411621659066c87ca4f4f60c530bd9830ac3dd216e9045285b2415c60da30be587f2c2ca609530b698794c3c420880bd3dc5eb417fe088b0f4587e2c3d960bb5057a85bf418ba0d8cb63dc2f143bf2092f2a3dc2c2415d616eb049582cac2fb6163b069d901ec1a6228f2a03dcf48411597fbb858482bacd576092b3252859ec687167bb85708b8428f7716dd068182c0c2c461e2305898f382a7770875046c87ff287770d230fff916ec2cc61e630be38795ca1421666a2dddcfc417fe7ebb1c8087e4c3ff608570f0f829fc50617ebb85ff87ffc412e66bb0f0f8f5ac114d66bb85ff87ffcf976082719735aaeea5ba0d22a55dc30043d560b6b0f70834842de17cbbaa5d94282b9770d2304ea878b4ce7574bb8ba68caeaa9770bff2eaa8215a89770bff0fff858dc3fae0ad70f6b824dc120e0967061387e4c19ea683ca79dc7ffc3f120849061359cee16c61f2d04d65ecee17fe17ff0fff82dfc3efe08ff067f82d1c2e8e16970f4b87ddc17de17ef0fcf8217c137e0dbf0bd3820dc2f120b9305e285ffc45ce0a75047a82dd42dbe0a3f2b6d85b74a7e20b4b068287d4c2ea631dd270d9b0ec3e5e1df92c1d5b0ee1a4645db1a109556c1746231d1dce8feb2b0775e1b1f469576ca7b6503b8584980ee1a460aeb0b7587bac1bd6092b059587cac1556167b057d829ec1376310d0ffd9596aa7b70d2305d182c2415d6092b06cd859ec15f65f5aaaedd556c463a1e64a2edc348c3c560d2b0b95832ac12560b2b0f9582aac2cf60afb053d85fec1776551aab6dd196c1a0a0d2336ad9bd6c16120aeb0b7587bac1bd6092b059587cac15560b6b06cd859ec15f60a7b04dd87fec13e23ee118868788cd23616b905b197d6e541a0944b7adc348c68421e2b069585cac1956092b059587cac1556167b057d829ec2ff60bbb1f709546adab7555b118e8fa343cc9555b94608348c2cf60afb058485bac3dd60deb059587cac15560a7b04dd8c4343ff63ee12b2dc2d8cd2361e22a32dc5ffc171a0d051cd682534122a0c0b05058782c117e0c530b2987d4c2dca085304998222c2c960bcb0fe9832cc2f161f4b05398c7746bba0d3934cd8d8cc43360dcf05228a4a46842669b06919126c7d1a1e6504e282c2415d61eeb06f5824ac3e560aab054d8326c3ff6093914495a66e178a0d230bff85c942c4a09f906379aa6c2c8a569b3b4dce0c416c5569b84098e10acd371e311fb851a6e62560b2d398d56a6e3d860b62b54dc2004180215f114948d084c1361e09224d85b443c6244710b20858448f89449b946082dac1536085b05788799470623492b04dc5ffc165a0b093b8d82baca4a60dcebb8dc248c15222e9305da8fb7415fa761ab58dc224417621e88b98dc200415222e931f998fb74d2f20881053e878442d31551b8b118788cd2360b6319ce89a72d2371fad069185b8c14861e0305f6857f479a55e1b85c69986c66594e1b85c69986aec370da30fe68d1f2cc3717ff04ee87b747d795a1b8f088b1c2d4370bc505ff85ffc3ffe0a710bfc99bac2cca1fa506329bbacd7d60b7f0bbf87dfc11fe0cff05a385a5c3d2e1f77047b82fbc2fde1f9f042f826fc1b7e17a705848de6c2ffe6d6ab5f5c2ffc3ffe08490fe38209c144e16270f938229c194e0aa706d382e9c3f4e086706338299c2cce0c0705848de6c2eea16a70bd097e4addd717ff0fff8281c1092) (ReplayFast.packedGroup 6 0x16e50fe89891cf8e228050b588ed42db1f66970b329dd12eb1f0bff0bff87ffc951e1f7f047b8217c2f4e16df3c87823d42dc208650b328e4044c621dfb0bfd824ac3e56081b0b95826ecce2d4a8f8bc982ffc3ffe7c8f04af9ec3af91f1fff244798c3c961e448f12c985dd42d4d448f8fff9b9e410ee750f0b535223e18021fad0fff87d9411ca1f6f0bcf82a9c113e0cf5055e835348055470f855e900aaf61f0c6704248964cfe0d4b0f8fff82e9c9a1e0adeb187c2ffc3ffe1e1f0453833bc9a1f2593373c5d43e4b2657c0aa87c2ffc2ffe0b93358b5e43e17fe17ff0fff87dfc2f4e16df047a95512821f08010bd6824541b62420f312393224b52a527d0f72827942dca5d7706b682204158636b2a107c57c42f5a09231402836842d42085305298794c1aa6175306298594c12a60b530fa985f4c18660c0b0b8585acc176615f3042582ccc3f960af306c582d2cc84269b70bb88dacc15ea0ac30661917041ada0da30b1887b94185a0c7d0b8487cd293ef17ff0637922dcdaee1ef5048a90ddcedee0ca13dcb5dbde100215f10bd68248c1a4617ff312393224b52a1ee504f2949f41ada5d770bce8220410a60a530f298354c6d660c530b298254c16a616b106198212c16661fcb06c5990843c120af5067882744191a1f2f069682d0c1b460c230bb196a6a86ef17fb2c608dbcabaef09b12b535b5de2ffe08bf0b7287d34c48e083b051d8328461e5697785ff87ffcda6e1dff042b827dc3c3e095f053f82bfc18ce58070424820e416d24d9713a5824142f2638f3355b83284500a0da10b508214c14a61e5306a98314c2ca6095305a9830cc11661eb30b798302c2d660bb30af98212c16660af306c599084bb6e164d055f85b94d36e166f0f1c9915ca8ae0caeaedbcedcc936e0bff048a9a6dc157e0af525cb9e704195d69b78b729b95a936f0d2305ff859bc3c7248b70b118788c13861ec3326982d8c195e1643055f85b94c8ad6ab7b15b82ffc2c9a6817055f58ade3f5a0d2305ff93cdc2cde48b70b118788c13861ec3312385b94ba260abea45bc2bec13f6092b0455878ac2d76161b113c889429e6f08010bd682454b52a0db13123949f481621ee504f285b94ffe23243044085e746d656d378fff87e4cdeae08270b138229c154e0ba70fd38599cc26d71378fff9a86c3c4d6137b96b829d44e964ad705b48241418720cbd2f6b9dd5c846e094b05a58254c3ea60b330ba99f252846f7bd70f298254c16666421067885b449c121fff312388eacac7a0ae52c1c8269c164e164d05a19991415f616fb049582cac13b61fdb1cbc5ef5ea7ae245306058314c12667c94a9ebc20042f5a7c950499834cc16660c530b298254c1816084b04c59fb5c11020b150b2a87b942dca58d706b65fb5e13ca6246af6bc30cc3c660c5305a98214c3d161f8b0b258582c500a42d6a56bda86c4a9572d7a6cb87e9418ca2f9aa16bc20042f5a167512299891c3dca09e50b72835b4110258d7857a826c4ee6148d785ff85ffc3ffe16ff0bbf9bd5c10cd5f578bff95c5adeaf0849067a9365aeeaf1fff06508a0141b4216a104298294c3ca60d5306298594c12a60b530619822cc3d6616f3060585acc176615f3042582ccc15e60d8b321097e5c2dca7c570b939b95e2be20bc50bd68d2c41b6217710fe8837442c721e09390682cb42e8a179d34435f15e3ffe17b90f1c9915c164e54579f098c7cac8af15f105e29c9343fa217710b588782476a20b850bc182f242e715f978fff8269c15ea164d25cb82c9cb72e7b979af882c22b72f1fff22e085c9a972f6645057d827ec125608ab0b0d83064ea0e0818a6cbc2ffc2ffe1fff334b85af4198e0b97057b8307c14be1fbf057f87bfc16fe1fa7051c87e4caf826a1b054759a5e17fe17ff258b8219414ca39010efd85fec12561f2b0fd58206c2e5609bb3c4b9c25c10be1f9304af5e25e17fe17ff0eff87e4c19fd70978bff87ffcf62e1f930ba387a5c11ee17a7338b95c5ed4360c8eb38bc89e455262d90bd8bc2ffc2ffe6b178bc987dfa962f0bff0bff87ffcca2e1dff04af85bfc3efe0c672c03820e4fe0d65178bff87ffc902e6a1b04478583c19ce0c870f1385a3c121e219106478363c166e098f04268be6c180a0c0f310b8328441823ee12a625885e10027e591ac5859d4122a5a953123836c48d920d5504f2902c4e20d68178b729891a902f0b69061c87eb41a4668673df382a0c2d061e630be38795c120a0cbd1b6e5ef9e3ffe75e706c38205c1b6e1f6f050f8229c120a5de7930c8216c70124088baf3c7eb43ffe69e70f76827b4158e41a6b4f3c5ffcf1ce08470f0b8217c197a084d33d38d28471820b030681877f4b9cd46e784ea82c2415d6092b04d587eac10360951060c836642e215ce7869182c241bd60aab0ffd82d8c1bc64158bc73dcfc4180217ff0fff9b99c108208d1066887a5c150208270482832f4796637d316a69ad9c109a67a6b5b3c2754109a7e5906509c8e412a256670b3d879ec12f6092b059587cac3c361e9b0bcd85aec3bf60dab0b8d878ec100e0a1b330c85c42dccf57c104829d99e7c264c06ab33c348cf6e20b0306819adc4125617fd0efe8206c3f7630711605820644a561ebb05f18308c16561e650fcd85de41b8968678bff87ffc1a8e0a970bbb85e7c1b7e087f06bf82e9c7b260905377859e9ee7e21fad069185ffc3ffe6f2734d3857b43bda0a830b418298c3cae1f6d0bd1833fc2cce1ebf048285934fc0d69a78fd687ffc9d4e1eed04f69069e2f2e08670482832f4e10d4ea7865e82414cd4d56a7a0589ffc2cd4f17ff21538785c10be1e9f0b269001c1b5a51fb05d650a9e18020d230bff9fc9c10821e970f8b8f2cc7fe6164d05d6858b444d608930b898340c5be2310cbf93cbe6c7c266cc0b793c57c4178a17ff0fff87bd42dca43c704138589c154e17a704338299c2cce1ea7209c82414197a3cb316a69891c19422805391c8214c14a61e5306a98314c2ca6095305a9830cc2be60b33057999084b04e)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9f72ecf513fe16be1e8105c08243c5c2270ff844f82c2415d6092b0b9d85d34e7f56f7f843b9841c1a1d777f8fd6857b43bda5106a3bfc30043f5a094905a485d2410ee0b4d28b758dfe18021fad05ff85ffc3ffe0b69249f825942f0e0847050b8785c176e0b6f0fb782e7c2f3e085f052f8257c16be175f0f40823b4154e1f933c9f909fc19c20cbd237382c2478420b02a13fc2f143dae7a4f059285c943f8a162505fc857e4125e0daf065e972fc7c2609d5040c8306410d21f49041482b3c189e7cbf06a68227ced7e08ab0b2d827eceb7e0b030f3d82dec16560aab06d5859ac44f575bf843e946fc3cf60b2b043d8d94c4a561e650bbc8308aa37f54bf14028214c18a60d730b4c828444a2176bf8535835ec12a20b030681952fc14221f11043e87df41b4216a127385f2fe518261d8ae5fc32842dc2089f1c60952fe16060d03205f82c2415d60deb049582aac2e761ffb3639502fe2c9a1e9f2fa782a7c3bfa30c10495879ac1536085b0fdd82bec2e62633f05228d94ac67f0d230f3282c241bd60aab0ffd82d8c2dc60c2305bc836e2f27f1ef90f029cd3c3dad493fb9f882ffc3ffe5bdf27ef950fc3f8e082705138589c3e4e08a706538369c174e1fa706338599c180e6e790b538be6c3ffe1ef90f029945c184d543f8fd68348c17fe6fdf0ef682a0c2d061e570fb685e8c3bfe0905065e99d1adfbf7c5f3f8353f7e2ffe0cff047b85fbc1b7e2a533ba256f7e2ffe1fff04328e404f12e1dfb0bfd824ac3e561fab040d85cac137617930f4b823dcce2e17a6b4efc300417fe1fff05c69017cb8be46df052087c1c13ee0bf70b1387e4cf8bd46df85ff92b7c3bfe095f3f8352b7e18021fad0fff87e4c86be1f6504728211c3c2e1f6f0bcf85d7c3d020aa7246f91c3c113d48dfa86f821343dad50df8f028338416120aeb06f5824ac15561fab042d85cec2cf63a7b0ffd825441b5a7aef0481821d47421435fb9f887ffc8abe0827045382e9c2cce6e792bc65157e3f5a0d233e2f82a0c2d0616630f318371c14ae1e570afb8347c1abe1e7f0f7f87db42f464a5f049b9497c80c54a5f8f02833844b41525f85389945c3df27e06be2fda47caa3d5c5f8bff87ffc19fe17470f4b823dc2fde085f06df85e9cc14208372a8782134f21d405f8bff92a7cef3e5f5727cfdecec191d779f8fff9767c3f26539f04238785c3ede179f3acf82a9aa73f1fff30838789c190e7a9eaecfc2ffc3bfe095f3a035d67e18021fad3d4f825943eca08e5067285e1c142e0bb705b782e7c14be0b5f0baf87a041702090f350d9efec3dad7a9fb0838363cd23e7d1ea54fc30043f5a0bff0bff87ffc1482094906a482d243e0e1f6706db85ddc11ee09f705fb85a041b021627059b87e4cd23e6a1b043b8355c15c20d05058482bac12560b6b0b9d8e9ec13e20dad2cf785ed462517d1fb0838223c2c1e0d0f06739241aaa3f6e79318792c3c1a2e08773a875a47e172a6e1f058287f9c136e15ef2be09841c141d6e1fad0f8585c2f6e176f06cf95f04c20e1e0ead0fdf07c1aa20b670bf38225caf82610704735f07e18021fad069193cbc1892094906a482d242e920b070fb3836dc16ee1777057b877dc2d020d81067682bb4f9de0b8d2977967bce5de0b09057585bac1bd6092b059582aac10b6173b2285829ec3ff60bad06d68224ca7763d58acf7c2c2415d616eb06f5824ac16560aab058d85cec2cf617ab044d87fecd8e674f30fc85ebbe1a460b7d05cc8df0416c572ef84269a41aa5df0b09355d85e343ced7cefb85782cdcd4360d573357832841a0a174d2db78d2841b5a7f6f058482bac1256087522855fdbe16120aeb06f59aaec12560aab3252859ec3ff6466eadb7c2f1414ee16753537827e43bf20ab7065b8d28413aa0bad06d6979bc1256095b050a8bd043e560ddb0b7a951eaa2df0a450fcc87ae41a624cf2af37c7a6c127608ad069182a4c2e2608f8a337c348c12067faf17e05a9be8f5e0dad1c608348ccf5e16dd1e1d9cb7479d60c0b0f058314c3ea6164b05398d8cc116e6faf04818224cff5e769aa037c24ac85e57faf8f2288ad43f316faf84018e0c4d1e62a6b044d59ebe70626c72a3d7c348c2e761f3b045d832ec12560b2b0f95822ac3e361dfb0b8d87bec1af647bb06918f0ece5ba3ceb06058782c18a61f530b25829cc6c6608b734799d3cc17fa60b1058159abe7182174d058482bac2dd60deb049582cac15560b1b0b9d8e9ec2f56089b0ffd836b4d8e674f30fc8821d4d57664a504815c2befe5e1e0506708f84c17d17f2f86ab9945c3df27666a797d6cbc2c0e098704a395f04c20e0886ad97d14bcc20e0a8f069b87c3c111e160f0673954bcda5f0a71194590282ea5f34213a5d554bed80e4655328b514be16d2712f0bb387adc1aee57c0b897d48bc171a762f06849b8bc109a0966b717cd5641a7228e8bb17c2134945e1e0506708e3a4dde23d931918528be15ae1fd72be0548bed0ce542f040b877bc71d20ad726cb87be4969d542fa2178325caf81442fabe0830043ea208d1066882b44172e0a8104c094f3c12ce1e05067088a4415e20b6b0475824ac115616bb0b0d88f84a87153cf85e2829c4cd2e1ef90b9287f142c4a0bf90afc8279c17ce0cbd1be98f2ccf99e42cf20e79bdc492b141cf8b3d879ec12f6092b059587cac2d761dfb0b4d878ec100e1efb2e5d8790c6b321645323450b3e2c9a5934be67c5c5ce38e0ca12fa787c5c2c9a480705a19e5ac7752664506dc82ee46b320a450f148a50c44d55f4f8400857c42dca562d06058282c2c160c530b2982d4cb60d4b4faef395f02e69f1fad05ff85ffc3ffe694f0f7682b1c2dfe177f043387e4c19ea6e79246b8277ad29f0c0105ff85ffc3ffe73f13d27831043d2e0857041387e4c19ea6e7934bb8345af49f0d2305ff85ffc3ffe758f05ca9a5dc16fe1f7f047b85fbc10be0dbf0bd38a94cdb1e0a7505ba828fc821e09052a87927dc18de4377245b8588c3c4609c30f6187a0cc9a60b630f978590c117e) (ReplayFast.packedGroup 6 0x1e8322bc832bccc8a0abf5060927ec4e95c46185ffbc184195e0a05184a830046ea2710d0f78878c44d41f061869c85e4c1a0ac7a1184abfe8340c30d2305b1822b58e41ffa1858482bac12560b6b0f788300416120aeb0f75824ac3e560b6b0b95a9c8413e1c7a185ff82afc2dcafaa1464089d2d7d42166f0bc68245469620c0b05058782c18a616530fa98214c15a608f30b2587bcc14e631dd0f1c8d8cc2f9e16c5052882004180229291ba887bc413e208b1043885b442c821e41044082c2415d6092b042d879943e2209850f1085ce43d92580cdf50c5ee414a20c01058482bac2dd6092b0595879ac16d60d6b04f887bc43e620c8106387ea86178a0bff056c85f641bb2174f0be7823241b0a61bd04008dd454942178d78508d2c4760e21871313822041942085306a9827c418a60b530b6885bcc15e637c4d250c200411520ce90bd987ecc18a6165304298334cb43608817850c5e3470e1b0a185ff87ffc2c4e08a7055382e9c10ce0c670b3387e4c1a0a9b20f790c300410320c190450827042c81b72185ff87ffc10ae8721041369c86126224e8e390c58b43d598721851c833d51901bb21ab4498b0519019b21cde0a4085284273f10fffb68841b4a2191051c82f643fb20c390fe38289c194e0c0706938249ce26e0c274c908590c2c5a1e230b7d87bec16561f2b0403822ecb4a60c0305d6664861a46383105b1ac4842eeadf4110d56c48616120d23057587bac12561f2b5f1085c4c6219be2185e287ffc16d6173b057d87ab4cc8a16230f1182434164e1f430f61877e41192172705a2a0b03b4431fff4640833d4429609750bba87f1c144e1f2706538299c180e16a722eda570558421fff66109e08c164dac21a56bb6f0398430bc50fff82da51b82b0210613650861a4617ff0fff85d1c2f4e79893ba282dd5000245db113c8edcdcb82d5c106916c08617f2d02184269cd3b20430cbd1f70822f42d7609bb049587cac2e7617fb67e09e6250001cfc18691a9f05f6020bad2b44858b4471a0b62d3e0f1d0495ae0a03067a825d5b783da41360366f073c829f4152e0a32058e8293c1065eb3705000193c1869185ffc3ffecdc10bd3a000416ea0ce11db9a57044a260b62e6e0c25d577018dc186918b72c76e6d5c1cec082d8b2b830d2372e0c2e8ca075a5c18fff82b64432256893cc4828e417b21fd90fe38289c3e4e0ca706d387e9c14ce0c0704d38349c124e2ff57960825d44356df4155608afd43f5a0d230b718290c3dc60bad0b9d832ec125608ab0b5d835ec17da09fd0b016ab061a460b632037877ebe5831fff0f53b830414ea17750b5385b95198182c184f885bc495760ca10458879050d0239113bec63306178a09150bc69fbc469620c0b05058782cc37a0c530b2987d4c3f8a16250429859cc2ee6164b05b9829cc63ba469af060ca30541830d230b9d82bec85e637b305d677d06731a0d22cfa0c7ffdee820a39061c9c4dc184df741c640b1d05f6820cbd400092b5cd80dc7418bff98b042e8dfb4185e287ffdea82214b067a85dd412ea1fc7051387c9c194e0a67060385a9c134e0c27389b8313416d27a4f05fc82c9dbd02ed8155c07d506178a17ff0fff823fc168e16970fbb82fbc3f3e09bf0bd3a0004f21e08bf041b82da4189a7a4f05fc857e43e5e0c6f245b8588c3c461ec304e19934b3c8317ff0fff85a943d4a8c81632085d1c2f4e8001152982dd54301c641b160825d41612231d43c076907f0829c411860824ac2e760afb0f56858b441821fad06918fb843c46162304a182fb42d86769ace20c2ab451820c0105b585f6c13e24abb0584833043dd60b0d0f958376c2de9f8418691824c5ef020aad1860824ac12b617db057da01042c8620c11f708588c2e26226ac020c27543c463ee1049e836ec142a08ab068682f6c2de9f781ebc08d2843d59d78184868c30412560afb17fa8788b0f031eeb1dc6980eb7703174d06828bfd53b02555ad5c0c348c3cca2b4d042d8296c2cb6092b0f95822ac2d760c7b0efd87bec1af6565acec0f26041611ed818f328216c18b60a5b0b2d824ac16561f2b045585aec18f61dfb043d87bec1af6da810f11894ac5c19c9818fd682bac3dd6092b0f958ce7413762c8cd0c0c2c2415d6603b049588c745cd5de81852282c2415d61eeb301d824ac3e56339d0fdd859ec15f609bb1b298b8330d030bc50f6c822a411d1da818fd68348c3cca2b4d052d8596c3e5608ab0f7d835ec3c46691b05b185b0c76622e0cde40c2ffc2ffe1fff0b7f85dfc19ea0866c640c7eb41a460bff0bff87ffdf60216ed0f76827b412c60d63046382b1c1b2e1797067b8207c18be17bf0b7f85db42efe08670fc9821244242167b0495878ac2d76b7010b479a86cea5e0a36db80d8284dcf20a3704ef9bd5c3df2225338437ec062ffeb5010b3287e94ddd68301067f87a5c11ee17ef042f836fd0002774510608aa4b06030bff0fff82124104e1627045382a9c174e0c670b338be6b6a0369df31bfa0004eefe53ff37ff87e4dfc02a90106db87dbcc20e160ed480c7ffda202a1010f0ba7804154dd1018fff87d9d3c021626d080d841c840e0ce74f007f8062eee179f30838223b3c030c010fd6ac00598020a4104a4835241692168106c09a47cdefe0b4d057093ffc134a0b0912bd82bac2dd60deb049582cac15560b1b0b9d859ec2f56089b0ffd87e64d8e664a53a799aaec3f21cc01860087eb5e00209650fb28239419ca1787050b82edc16de0b9f052f82d7c3d020b81048799eece1fdf001b0839b4bb60037fff36039a86c121e691f24839bdfb00035f573a7f5fffe166e6a1b06ab5bffed7fe0c00a7ffc300414e274ff3bbf94ffc3f2663ff35ffc5e043f026107064354ffe17fe64feb1ffc30043f5a0bff28ff825943eca08e5067285e1c142e0bb705b782e7c14be44ff04af547fe18021fad3f839a47cdefe0b4d12d082c2412920d4905a485a041b020aeb12bd967bc12563751355d879ac16360a9b23bf8dfd2e9ff17ff047b93e7ac9ff)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x17ff54f0833fb932317ff40889543d84220b8d4948832842dc20ce1113c878ac1256085b130ca3a450e420dbf149463a46178a0bff0bff857fc2d8e1f970f7b8587c3cbe0c7f0fbf858dc1bbe734f13a5859342e4a1fc50b1297d3c157d9291f78882f1417fe8111610882e35292215ff0b6387e5c3dee161f0f0f8797c18fe0a7f504865246178a17ff4088a1c8411fe0b470b4b87ddc17de17ef0fcf826fc1b7e083739a782c242bf235f10637682462c6e734f1c7982fe42bf20caf2a2b859bbde230bff0bffadc443efe174d54886dc462ffe8111439085fbc1b7e2a532a87a6c84129a29290600a044416120aeb0b758d7c412560b2b0f3582dac10360d6b060c82065aa22ad1106408228441e1ad118600a04442c820c7104e082bc3aa230c014088830641032162914c861446b00ef9118ba69b01b72230bff0fff827dd0e421626d488c5e4d8421c9118fffa04442cca1fa5063282125190208670b56af843022317ff43f08217b7c230bff0fffbe84553c2274b042493cec116a1627045382e9c18ce4ad70584832f54421fa1185ff85ffc3ffe1f7f067f823dc2fde0dbf0bd3a000416ea0b091529a88479302603ae108c2ffc2ffee4110bbf87dfc19fe1e97047b85fbc10be0dbf3cc4a0004120a9b20f208c2ffd7642b72154f0a1f8537c21ef90bd2a32057902214b6808a1c8414fec010e808c7ffd61420c27048292b5b80230bff43908964c2bfe16c70fcb87bdc13ee161f0f0f8797c15fec7e10b1b87815d2c21e8ee3f0c2414b00d87e185ff87ffc12be8721055366f8617fe1fff69f08589c114e0ba70433b8783a7c30bff4390857fc2d8e1f970f7b827dc2c3e1e1f0f2f831fc14fe16ff74f08c2542c6e580705b4820e444f216e106558377c15560bbb3c03af383d3c3a4e158f06a78617fe1fff0effa1c842ccdb1e185ff87ffd43c2e1e1cd908319b43c30bff4390857fc2d8e1f970f7b8587c3cbe0c7f0b1b9601c16d2083946408964c71e60c0105e282ffdf9c2092b040d82bec10320c190f118588c53660bbb0555832ac5b0216410b14ac084195dfce18b5daf387a0420bc50fd682ffc17f215f90657859bc916e1e230b118350cd0d1a4e185ffac2850e4215ff0eff85b1c3f2e1ef704fb8587c3cbe095f063f82bfc17fed7617d808864416120aeb0f75b158412561f2b06ef82dac2e5609f169b087bc3aec30bff12c98c30412560b6b040d827c43de2a361058487bac3e56172b69b088645de421e8ee9b0c3004178a0bff46b068d8618020bc505ff82c243dd61f2b0b95826ecf00e254b46b0fa58413f21df90b37832bc10e21e310b207158615d61eeb049587cac137641e33df17a58788c216dd29f885e4c2c960b4b06828314c3ea616f3060585d4c63ba29291a108348c17fea261464089d2c1aea49fb055f82c2415d616eb06f5824ac16560aab05b585cec15f60d3b0ffd827c42c461e235030824342e261eacd130c2ffc2fb2174f146082ffc16d60afb04f88788c2da2) (ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xc741522887be43f4a0865610882e35b4a2b3914000769462ffee99105b48781504a208ff05a385a5c3eee0bef0fcf826fce69e0836c128c2ffc4296ec514390b1f842c6dec518fffba6443f8e0a270f938329c14ce0c0739a78309b48a30bc505ff85ffc3ffe811174c8b6645f322d3910fe38289c3e4e08a706538369c174e17a706338299c180ec91113a5aa4442eea0b8d0b53bce4416d2174d06139cd3c2e4a1fc50b1282fe42bf20cbd0b2682c9c2e4e09a72fa783284a8adf391ecc8ace4695aef910e9c8f6645f322bd914000b24450e42851154886f64617fe17ff4088ba645b322f99105b4b26442cca08490bc4879457c221f7f05c6a5243f32317ff5b9087a5bb32317ff5c88823dbd323) (ReplayFast.packedGroup 1 0x3ffece5106328299443227989610882da4d436250b05ffb394418ca0a6510c89e62584220b69350da1c8449e5ce51ecc8a32057902))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 38 ||| neg 43 ||| pos 60 ||| neg 71 ||| neg 77 ||| pos 78 ||| pos 79 ||| neg 96 ||| pos 107 ||| neg 124 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 38 ||| neg 43 ||| pos 60 ||| neg 71 ||| neg 77 ||| pos 78 ||| pos 79 ||| neg 96 ||| pos 107 ||| neg 124) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {f : Nat → Bool} (m : CertH5.Model f) (extraU0 : Valid f (neg 56)) (extraU1 : Valid f (neg 48)) (extraU2 : Valid f (pos 38)) (extraU3 : Valid f (neg 8)) :
    Replay.Claims f s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed313Bank.Shared0.bankLink m extraU0 extraU1 extraU2 extraU3)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 38 ||| neg 43 ||| pos 60 ||| neg 71 ||| neg 77 ||| pos 78 ||| pos 79 ||| neg 96 ||| pos 107 ||| neg 124)) (b38 : f 38 = true) (b43 : f 43 = true) (b60 : f 60 = false) (b71 : f 71 = true) (b77 : f 77 = true) (b78 : f 78 = false) (b79 : f 79 = false) (b96 : f 96 = true) (b107 : f 107 = false) (b124 : f 124 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [77, 87, 120, 143, 155, 156, 158, 193, 214, 249] := by
    by_contra hno
    have : (neg 38 ||| neg 43 ||| pos 60 ||| neg 71 ||| neg 77 ||| pos 78 ||| pos 79 ||| neg 96 ||| pos 107 ||| neg 124).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 77 : Nat) ||| 2 ^ 87 ||| 2 ^ 120 ||| 2 ^ 143 ||| 2 ^ 155 ||| 2 ^ 156 ||| 2 ^ 158 ||| 2 ^ 193 ||| 2 ^ 214 ||| 2 ^ 249).testBit k = false
      have h77 : (2 ^ 77 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h87 : (2 ^ 87 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h120 : (2 ^ 120 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h143 : (2 ^ 143 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h155 : (2 ^ 155 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h156 : (2 ^ 156 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h158 : (2 ^ 158 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h214 : (2 ^ 214 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h249 : (2 ^ 249 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h77, h87, h120, h143, h155, h156, h158, h193, h214, h249]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 77/2=38 by decide, show 77%2=1 by decide] at ek; simp [b38] at ek
  · rw [show 87/2=43 by decide, show 87%2=1 by decide] at ek; simp [b43] at ek
  · rw [show 120/2=60 by decide, show 120%2=0 by decide] at ek; simp [b60] at ek
  · rw [show 143/2=71 by decide, show 143%2=1 by decide] at ek; simp [b71] at ek
  · rw [show 155/2=77 by decide, show 155%2=1 by decide] at ek; simp [b77] at ek
  · rw [show 156/2=78 by decide, show 156%2=0 by decide] at ek; simp [b78] at ek
  · rw [show 158/2=79 by decide, show 158%2=0 by decide] at ek; simp [b79] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 214/2=107 by decide, show 214%2=0 by decide] at ek; simp [b107] at ek
  · rw [show 249/2=124 by decide, show 249%2=1 by decide] at ek; simp [b124] at ek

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
  have b38 : assign p 38 = true := by
    rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (37, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b43 : assign p 43 = true := by
    rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b60 : assign p 60 = false := by
    rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (59, true, false) (by decide)).mp ⟨i, (coord (q i) 59 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b71 : assign p 71 = true := by
    rw [show (71 : Nat) = CertH5.slot 6 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (6, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 6 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b77 : assign p 77 = true := by
    rw [show (77 : Nat) = CertH5.slot 12 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (12, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 12 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b78 : assign p 78 = false := by
    rw [show (78 : Nat) = CertH5.slot 13 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (13, false, false) (by decide)).mp ⟨i, (coord (q i) 13 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b79 : assign p 79 = false := by
    rw [show (79 : Nat) = CertH5.slot 14 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (14, false, false) (by decide)).mp ⟨i, (coord (q i) 14 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b96 : assign p 96 = true := by
    rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b107 : assign p 107 = false := by
    rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (42, false, false) (by decide)).mp ⟨i, (coord (q i) 42 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b124 : assign p 124 = true := by
    rw [show (124 : Nat) = CertH5.slot 59 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact Packed313Bank.L1Data.block (assign p) result b38 b43 b60 b71 b77 b78 b79 b96 b107 b124


theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 :=
  (Packed313Bank.R0.main Packed313Bank.L0Proof Packed313Bank.L1Proof)
