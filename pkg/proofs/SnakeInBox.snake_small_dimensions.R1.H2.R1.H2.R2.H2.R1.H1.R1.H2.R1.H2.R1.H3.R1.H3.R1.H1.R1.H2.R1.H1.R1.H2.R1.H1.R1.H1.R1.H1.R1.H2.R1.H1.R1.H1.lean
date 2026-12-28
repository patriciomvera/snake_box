import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
  (∀ z ∈ ([(0,false,true),(53,true,true),(60,true,true),(45,false,false),(31,false,true),(31,true,true),(55,true,true),(19,true,false),(42,true,true),(19,false,false),(38,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
  (∀ z ∈ ([(0,false,false),(53,true,true),(60,true,true),(45,false,false),(31,false,true),(31,true,true),(55,true,true),(19,true,false),(42,true,true),(19,false,false),(38,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro A B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
  by_cases en : ∃ i, q i = (fun h : Fin 6 => (0 : Nat).testBit h.val) ∧ (s i == s 0) = false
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
  (∀ z ∈ ([(35,true,true),(0,false,true),(53,true,true),(60,true,true),(45,false,false),(31,false,true),(31,true,true),(55,true,true),(19,true,false),(42,true,true),(19,false,false),(38,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
  (∀ z ∈ ([(35,true,false),(0,false,true),(53,true,true),(60,true,true),(45,false,false),(31,false,true),(31,true,true),(55,true,true),(19,true,false),(42,true,true),(19,false,false),(38,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → Packed33Bank.R0.H1 := by
  intro A B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
  by_cases en : ∃ i, q i = (fun h : Fin 6 => (35 : Nat).testBit h.val) ∧ (s i == s 0) = true
  · exact A s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun _ => rfl, fun _ => en⟩
      · exact jall z hmem)
  · exact B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun h => False.elim (en h), fun h => by cases h⟩
      · exact jall z hmem)

end Packed33Bank.R1

namespace Packed33Bank.Shared0
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def bank : Replay.Store :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 469803011)) (.fork (leaf 738238467) (.fork (leaf 1275109379) (leaf 2348851203)))) (.fork (.fork (leaf 4496334851) (.fork (leaf 738254851) (leaf 2348867587))) (.fork (leaf 4496351235) (.fork (leaf 1275158531) (leaf 4496384003))))) (.fork (.fork (.fork (leaf 2348965891) (.fork (leaf 4496449539) (leaf 638797008801739530532833755139))) (.fork (leaf 9060786307) (.fork (leaf 9329221763) (leaf 10939834499)))) (.fork (.fork (leaf 13087318147) (.fork (leaf 9329238147) (leaf 10939850883))) (.fork (leaf 13087334531) (.fork (leaf 10939883651) (leaf 13087367299)))))) (.fork (.fork (.fork (.fork (leaf 955748349207967563039883952259) (.fork (leaf 1089541) (leaf 7147429601283))) (.fork (leaf 11545476112387) (.fork (leaf 20341569134595) (leaf 37933755179011)))) (.fork (.fork (leaf 11545744547843) (.fork (leaf 37934023614467) (leaf 37934560485379))) (.fork (leaf 37935634227203) (.fork (leaf 78582687194285503361908741) (leaf 77524764762243))))) (.fork (.fork (.fork (leaf 81922811273347) (.fork (leaf 90718904295555) (leaf 108311090339971))) (.fork (leaf 81923079708803) (.fork (leaf 90719172731011) (leaf 108311358775427)))) (.fork (.fork (leaf 90719709601923) (.fork (leaf 108311895646339) (leaf 108312969388163))) (.fork (leaf 117273036364967636236304517) (.fork (leaf 1105927) (leaf 8246941245443))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12644987756547) (.fork (leaf 21441080778755) (leaf 39033266823171))) (.fork (leaf 12645390409731) (.fork (leaf 21441483431939) (leaf 39033669476355)))) (.fork (.fork (leaf 21442020302851) (.fork (leaf 39034206347267) (leaf 39035280089091))) (.fork (leaf 79187223900077411688054791) (.fork (leaf 78624276406403) (leaf 83022322917507))))) (.fork (.fork (.fork (leaf 91818415939715) (.fork (leaf 109410601984131) (leaf 83022725570691))) (.fork (leaf 91818818592899) (.fork (leaf 91819355463811) (leaf 109411541508227)))) (.fork (.fork (leaf 109412615250051) (.fork (leaf 117877573070759544562450567) (leaf 1122313))) (.fork (leaf 13745036271623) (.fork (leaf 40133315338247) (leaf 40133852209159)))))) (.fork (.fork (.fork (.fork (leaf 13745036271621) (.fork (leaf 40133315338245) (leaf 40133852209157))) (.fork (leaf 40133852274697) (.fork (leaf 79790579942186610048679940) (leaf 84122371432583)))) (.fork (.fork (leaf 110510650499207) (.fork (leaf 110511187370119) (leaf 84122371432581))) (.fork (leaf 110510650499205) (.fork (leaf 110511187370117) (leaf 118482109776547054372307076))))) (.fork (.fork (.fork (leaf 118482109776551452418818180) (.fork (leaf 14844279480323) (leaf 14844413698051))) (.fork (leaf 23641312026627) (.fork (leaf 85221614641283) (leaf 85221748859011)))) (.fork (.fork (leaf 94018647187587) (.fork (leaf 111610833232003) (leaf 1155085))) (.fork (leaf 15944059559941) (.fork (leaf 24740152582149) (leaf 42332338626565)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 24740957921293) (.fork (leaf 42333143965709) (leaf 24740957888517))) (.fork (leaf 81000833945388945089052676) (.fork (leaf 81000834017446539126980612) (leaf 81000834017453136398098442)))) (.fork (.fork (leaf 81000834017453136196747268) (.fork (leaf 86321394720901) (leaf 95117487743109))) (.fork (leaf 112709673787525) (.fork (leaf 95118293082253) (leaf 112710479126669))))) (.fork (.fork (.fork (leaf 112711552868493) (.fork (leaf 95118293049477) (leaf 112710479093893))) (.fork (leaf 112711552966797) (.fork (leaf 119690002524450360552145028) (leaf 119691183188135269071143044)))) (.fork (.fork (leaf 1171471) (.fork (leaf 17043571204103) (leaf 25839664226311))) (.fork (leaf 43431850270727) (.fork (leaf 25840603766799) (leaf 43432789811215)))))) (.fork (.fork (.fork (.fork (leaf 43433863553039) (.fork (leaf 25840603750407) (leaf 81605370651179753903570950))) (.fork (leaf 81605370723237347941498886) (.fork (leaf 81605370723245044522893318) (leaf 87420906365063)))) (.fork (.fork (leaf 96216999387271) (.fork (leaf 113809185431687) (leaf 96217938927759))) (.fork (leaf 113810124972175) (.fork (leaf 113811198713999) (leaf 113810124955783))))) (.fork (.fork (.fork (leaf 113811198697607) (.fork (leaf 113811198828687) (leaf 1187857))) (.fork (leaf 82208726765350394861289480) (.fork (leaf 82209907429028706310520840) (leaf 82209907429036952849072140)))) (.fork (.fork (leaf 82209907429036952849072136) (.fork (leaf 82209907429036952849055752) (leaf 79724190736521))) (.fork (leaf 97316511015053) (.fork (leaf 97316511015049) (leaf 97316510998665))))))) (.fork (.fork (.fork (.fork (.fork (leaf 114908697043081) (.fork (leaf 120899075936032527735685256) (leaf 120900256527653245146988680))) (.fork (leaf 120900256599719085723467916) (.fork (leaf 120900256599719085723467912) (leaf 120900256599719085723451528)))) (.fork (.fork (leaf 1204243) (.fork (leaf 14844816416771) (leaf 14844950634499))) (.fork (leaf 28039358603267) (.fork (leaf 45631544647683) (leaf 85222151577731))))) (.fork (.fork (.fork (leaf 85222285795459) (.fork (leaf 1220629) (leaf 15944596496389))) (.fork (leaf 29139004497941) (.fork (leaf 46731190542357) (leaf 29138736029701)))) (.fork (.fork (leaf 46730922074117) (.fork (leaf 46732801155093) (leaf 46732801187861))) (.fork (leaf 46732801122309) (.fork (leaf 83417800140907063963435012) (leaf 83418980840616371454885892)))))) (.fork (.fork (.fork (.fork (leaf 86321931657349) (.fork (leaf 99516339658901) (leaf 117108525703317))) (.fork (leaf 99516071190661) (.fork (leaf 117108257235077) (leaf 117110136316053)))) (.fork (.fork (leaf 99516339626117) (.fork (leaf 117108525670533) (leaf 117110136283269))) (.fork (leaf 122109329903209914249134212) (.fork (leaf 122109330011296305306026116) (leaf 122109330011298504329281668))))) (.fork (.fork (.fork (leaf 1237015) (.fork (leaf 17044108140551) (leaf 30238650343447))) (.fork (leaf 47830836387863) (.fork (leaf 30238247673863) (leaf 47830433718279)))) (.fork (.fork (leaf 47832447000599) (.fork (leaf 47832447049751) (leaf 47832446984199))) (.fork (leaf 84022336846697872777953286) (.fork (leaf 87421443301511) (leaf 100615985504407))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 118208171548823) (leaf 100615582834823)) (.fork (leaf 118207768879239) (.fork (leaf 100615985488007) (leaf 122713866609000723063652486)))) (.fork (.fork (leaf 122713866717090412722577554) (.fork (leaf 122713866717087114120544390) (leaf 122713866717090412655427718))) (.fork (leaf 1253401) (.fork (leaf 18143619768341) (leaf 31337759301653))))) (.fork (.fork (.fork (leaf 84626873552489231146975240) (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107210772))) (.fork (leaf 84628054252196339615170568) (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376)))) (.fork (.fork (leaf 84122774184073) (.fork (leaf 119307280507029) (leaf 119307280507017))) (.fork (leaf 119309428007063) (.fork (leaf 119307280490633) (leaf 119309428007061)))))) (.fork (.fork (.fork (.fork (leaf 123317222723171364021371016) (.fork (leaf 123318403314792081432674440) (leaf 123318403422882320981606548))) (.fork (leaf 123318403422882320981606536) (.fork (leaf 123318403422882320981590152) (leaf 26)))) (.fork (.fork (leaf 154) (.fork (leaf 2080612379) (leaf 1946378259))) (.fork (leaf 1946378251) (.fork (leaf 3959660571) (leaf 6107144219))))) (.fork (.fork (.fork (leaf 2080595987) (.fork (leaf 3959676955) (leaf 6107160603))) (.fork (leaf 3959644179) (.fork (leaf 6107127827) (leaf 3959644171)))) (.fork (.fork (leaf 6107127819) (.fork (leaf 698225385127853240133640929290) (leaf 10671595675))) (.fork (leaf 14698127515) (.fork (leaf 12550627475) (leaf 14698111123))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12550627467) (.fork (leaf 14698111115) (leaf 1015176725534081272640691126410))) (.fork (leaf 1286173) (.fork (leaf 51129505521691) (leaf 15944730714125)))) (.fork (.fork (leaf 33537051025429) (.fork (leaf 33537051025421) (leaf 51129237069837))) (.fork (leaf 51131384569883) (.fork (leaf 85837127663781805736230924) (leaf 86322065875085))))) (.fork (.fork (.fork (leaf 103914386186389) (.fork (leaf 124527476834463938610626700) (leaf 1302559))) (.fork (leaf 18144022454295) (.fork (leaf 18144022454287) (leaf 52229017165851)))) (.fork (.fork (leaf 17044242358287) (.fork (leaf 34636696870935) (leaf 52228882915351))) (.fork (leaf 34636696870927) (.fork (leaf 52228882915343) (leaf 86441664369572614550765582)))))) (.fork (.fork (.fork (.fork (leaf 87421577519247) (.fork (leaf 105014032031895) (leaf 122606218076311))) (.fork (leaf 105014032031887) (.fork (leaf 122606218076303) (leaf 122608365592731)))) (.fork (.fork (leaf 125132013540254747425161358) (.fork (leaf 1318945) (leaf 35736342749209))) (.fork (leaf 35736342749201) (.fork (leaf 35736342732825) (leaf 35736342732817))))) (.fork (.fork (.fork (leaf 35736342700049) (.fork (leaf 87046200935750735069642768) (leaf 123708011454623))) (.fork (leaf 123708011454621) (.fork (leaf 123708011454617) (leaf 123708011454609)))) (.fork (.fork (leaf 54428308889603) (.fork (leaf 54429248413699) (leaf 124805644050563))) (.fork (leaf 124805778268291) (.fork (leaf 124806046703747) (leaf 124806583574659)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1351717) (.fork (leaf 55528894275589) (leaf 88255274414894044227608610))) (.fork (leaf 88255274378863047984037892) (.fork (leaf 99517413499013) (leaf 125906229436549)))) (.fork (.fork (leaf 126945623549545180858433668) (.fork (leaf 126945623585573977877397636) (leaf 30239724199943))) (.fork (leaf 56628540203047) (.fork (leaf 56628003266567) (leaf 56628540137479))))) (.fork (.fork (.fork (leaf 88858040197222780681601030) (.fork (leaf 88859811120685952419553314) (leaf 88859811084653856798556166))) (.fork (leaf 88859811120682653817520134) (.fork (leaf 100617059360903) (leaf 127005875364007)))) (.fork (.fork (leaf 127005338427527) (.fork (leaf 127005875298439) (leaf 127548389367904913555996806))) (.fork (leaf 127550160255335989672951942) (.fork (leaf 127550160291364786691915910) (leaf 90068884532266470469812234)))))) (.fork (.fork (.fork (.fork (leaf 90068884532267569981440010) (.fork (leaf 128759233702948603344208010) (leaf 128759233702949702855835786))) (.fork (leaf 59926403964965) (.fork (leaf 59927477723179) (leaf 59927477723149)))) (.fork (.fork (leaf 90671650296583557193433100) (.fork (leaf 129361999467265690067828876) (leaf 129363770354696766184784012))) (.fork (leaf 129363770408741611182047372) (.fork (leaf 129363770408741611181998220) (leaf 1433647))))) (.fork (.fork (.fork (leaf 61026049810447) (.fork (leaf 61027123585039) (leaf 91276186993368266130636814))) (.fork (leaf 91277957943850287122169894) (.fork (leaf 91277957880799342247591950) (leaf 91277957943850287122169870)))) (.fork (.fork (leaf 91277957943850287122137102) (.fork (leaf 131404458746027) (leaf 131404458746023))) (.fork (leaf 129966536164050399005032590) (.fork (leaf 129968307114532419996565670) (leaf 129968307051481475121987726))))))) (.fork (.fork (.fork (.fork (.fork (leaf 129968307114532419996565646) (.fork (leaf 129968307114532419996532878) (leaf 129968307114531869905174670))) (.fork (leaf 1450033) (.fork (leaf 62126769446959) (leaf 62126769446957)))) (.fork (.fork (leaf 62126769446929) (.fork (leaf 106114751783085) (leaf 106114751783057))) (.fork (leaf 106114751766673) (.fork (leaf 92487031319405306755432466) (leaf 92487031319406406267060242))))) (.fork (.fork (.fork (leaf 131177380490087439629828242) (.fork (leaf 131177380490088539141456018) (leaf 33538661834773))) (.fork (leaf 64325524299797) (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380)))) (.fork (.fork (leaf 93091568025198314593337364) (.fork (leaf 93091568007182266614972436) (leaf 93091568025198314593222676))) (.fork (leaf 134702859460757) (.fork (leaf 131779851142528144019587220) (leaf 131781917195880447467733156)))))) (.fork (.fork (.fork (.fork (leaf 131781917195880447467733140) (.fork (leaf 131781917177864399489368212) (leaf 131781917195880447467618452))) (.fork (leaf 1499191) (.fork (leaf 65425170161715) (leaf 34638307581975)))) (.fork (.fork (leaf 65425170161687) (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654))) (.fork (leaf 93696104730989123407855638) (.fork (leaf 93696104703966975552176150) (leaf 93696104730989123407757334))))) (.fork (.fork (.fork (leaf 105015642841239) (.fork (leaf 135802505322647) (leaf 135801968320663))) (.fork (leaf 132384387839312852956790934) (.fork (leaf 132386453901671256282251430) (leaf 132386453901671256282251414)))) (.fork (.fork (leaf 132386453874649108426571926) (.fork (leaf 132386453901671256282153110) (leaf 1515577))) (.fork (leaf 35737953558581) (.fork (leaf 35737953558553) (leaf 66524816023607)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 35737953542169) (leaf 66524816023605)) (.fork (leaf 66524816023577) (.fork (leaf 106115288719541) (leaf 106115288719513)))) (.fork (.fork (leaf 136902151184567) (.fork (leaf 106115288703129) (leaf 136902151184565))) (.fork (leaf 136902151184537) (.fork (leaf 67624059232283) (leaf 67624193450011))))) (.fork (.fork (.fork (leaf 67623924949019) (.fork (leaf 1548349) (leaf 35738221977645))) (.fork (leaf 35738221977629) (.fork (leaf 68723839311925) (leaf 35738221912093)))) (.fork (.fork (leaf 68723839311917) (.fork (leaf 68723839311901) (leaf 95509714816837451367415836))) (.fork (leaf 106115557138605) (.fork (leaf 106115557138589) (leaf 139101174472885)))))) (.fork (.fork (.fork (.fork (leaf 106115557073053) (.fork (leaf 139101174472877) (leaf 139101174472861))) (.fork (leaf 134200063987519584241811612) (.fork (leaf 1564735) (leaf 35738356211759)))) (.fork (.fork (leaf 35738356211743) (.fork (leaf 69823350956087) (leaf 35738356146207))) (.fork (leaf 69823350956079) (.fork (leaf 69823350956063) (leaf 96114251522628260181950494))))) (.fork (.fork (.fork (leaf 106115691372719) (.fork (leaf 106115691372703) (leaf 140200686117047))) (.fork (leaf 106115691307167) (.fork (leaf 140200686117039) (leaf 140200686117023)))) (.fork (.fork (leaf 134804600693310393056346270) (.fork (leaf 4362592317) (leaf 4362592313))) (.fork (leaf 4362592305) (.fork (leaf 8657575999) (leaf 4362575929))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4362575921) (.fork (leaf 4362575905) (leaf 8657575997))) (.fork (leaf 4362543153) (.fork (leaf 4362543137) (leaf 8657575993)))) (.fork (.fork (leaf 4362477601) (.fork (leaf 8657575985) (leaf 8657575969))) (.fork (leaf 792320313167227029817276104736) (.fork (leaf 12953575613) (leaf 12953575609))))) (.fork (.fork (.fork (leaf 12953575601) (.fork (leaf 17248559295) (leaf 12953559225))) (.fork (leaf 12953559217) (.fork (leaf 17248559293) (leaf 12953526449)))) (.fork (.fork (leaf 12953526433) (.fork (leaf 17248559289) (leaf 17248559281))) (.fork (leaf 17248559265) (.fork (leaf 1109271653573455062324326301856) (leaf 54430456635395)))))) (.fork (.fork (.fork (.fork (leaf 54430590853123) (.fork (leaf 54431396159491) (leaf 124807791796355))) (.fork (leaf 124807926014083) (.fork (leaf 124808194449539) (leaf 124808731320451)))) (.fork (.fork (leaf 1613893) (.fork (leaf 46734412161093) (leaf 55530505183301))) (.fork (leaf 42336097181701) (.fork (leaf 55531042054213) (leaf 46734143692805))))) (.fork (.fork (.fork (leaf 55530236715013) (.fork (leaf 97926681115943859833552900) (leaf 112713432342661))) (.fork (leaf 125908377247941) (.fork (leaf 117111747289221) (leaf 125907840311429)))) (.fork (.fork (leaf 136617030250594996665729156) (.fork (leaf 136617030286623793684693124) (leaf 136617030286625992707948676))) (.fork (leaf 1630279) (.fork (leaf 47834058006599) (leaf 56630151028807)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 43435608825863) (.fork (leaf 56630687899719) (leaf 47833655336967))) (.fork (leaf 56629748359175) (.fork (leaf 127007486189767) (leaf 127007486173319)))) (.fork (.fork (leaf 137221566992414602499211398) (.fork (leaf 1646665) (leaf 57729259987013))) (.fork (leaf 40136939708425) (.fork (leaf 44535120453641) (leaf 44535120437257))))) (.fork (.fork (.fork (leaf 57730333810761) (.fork (leaf 48933703852041) (leaf 57729796874249))) (.fork (leaf 99135754527527676485877828) (.fork (leaf 99135164195684672269221896) (leaf 99135754491495030974873608)))) (.fork (.fork (leaf 99135754527523827993837576) (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384))) (.fork (leaf 137825513366366805143617672) (.fork (leaf 137826103698209809360273544) (leaf 137826103698209809360257160)))))) (.fork (.fork (.fork (.fork (leaf 99740291233316286277107722) (.fork (leaf 138430640403998419151503498) (leaf 1679437))) (.fork (leaf 59928820162629) (.fork (leaf 59929625468997) (leaf 59928551661581)))) (.fork (.fork (leaf 100344237589254090412032012) (.fork (leaf 114912724033677) (leaf 130306155323533))) (.fork (leaf 139035177109791426989342916) (.fork (leaf 139034586759936223286427788) (leaf 139035177055746581992079500))))) (.fork (.fork (.fork (leaf 139035177109791426989342860) (.fork (leaf 139035177109791426989293708) (leaf 1695823))) (.fork (leaf 61028197523471) (.fork (leaf 100948774286038799349235726) (leaf 131406606508239)))) (.fork (.fork (leaf 122609573945487) (.fork (leaf 131405666967695) (leaf 122609439695047))) (.fork (leaf 131405532717255) (.fork (leaf 131406606491851) (leaf 122609439694991))))))) (.fork (.fork (.fork (.fork (.fork (leaf 131405532717199) (.fork (leaf 139639713815582235803861190) (leaf 139639123456720932223631502))) (.fork (leaf 139639713752531290929283214) (.fork (leaf 139639713815582235803861134) (leaf 139639713815582235803828366)))) (.fork (.fork (leaf 139639713815581685712470158) (.fork (leaf 1712209) (leaf 62127843434569))) (.fork (leaf 62127843434513) (.fork (leaf 62127843418185) (leaf 62127843418129))))) (.fork (.fork (.fork (leaf 62127843385361) (.fork (leaf 123709085573325) (leaf 123709085573321))) (.fork (leaf 123709085573265) (.fork (leaf 123709085556937) (leaf 123709085556881)))) (.fork (.fork (leaf 123709085524113) (.fork (leaf 102158438020455122562727954) (leaf 140848787191137255437123730))) (.fork (leaf 140848787191138354948751506) (.fork (leaf 1744981) (leaf 64327135158341)))))) (.fork (.fork (.fork (.fork (leaf 46734814781461) (.fork (leaf 51132995510293) (leaf 102762974726248130400632900))) (.fork (leaf 102762089264516544363790356) (.fork (leaf 102762974726248130400632852) (leaf 102762974708232082422267924)))) (.fork (.fork (leaf 102762974726248130400518164) (.fork (leaf 134704470319253) (leaf 119311307415701))) (.fork (leaf 134704738771093) (.fork (leaf 134704470204565) (leaf 141453323896930263275028676))))) (.fork (.fork (.fork (leaf 141452438435198677238186132) (.fork (leaf 141453323896930263275028628) (leaf 141453323878914215296663700))) (.fork (leaf 141453323896930263274913940) (.fork (leaf 1761367) (leaf 65427317923927)))) (.fork (.fork (leaf 65426781003847) (.fork (leaf 47834326425623) (leaf 65427317907527))) (.fork (leaf 65426780905495) (.fork (leaf 103367511432038939215151174) (leaf 103366625961301253300994070))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 103367511432038939215151126) (.fork (leaf 103367511405016791359471638) (leaf 103367511432038939215052822))) (.fork (leaf 135804116066455) (.fork (leaf 142057860602721072089546950) (leaf 142056975131983386175389846)))) (.fork (.fork (leaf 142057860602721072089546902) (.fork (leaf 142057860575698924233867414) (leaf 142057860602721072089448598))) (.fork (leaf 1777753) (.fork (leaf 48934106603593) (leaf 66526426882133))))) (.fork (.fork (.fork (leaf 48934106603545) (.fork (leaf 66526426882121) (leaf 48934106505241))) (.fork (leaf 66526426865737) (.fork (leaf 48933972287513) (leaf 66526426767385)))) (.fork (.fork (leaf 136904298930391) (.fork (leaf 123709622509721) (leaf 136904298930389))) (.fork (leaf 123709622493337) (.fork (leaf 136904298930377) (leaf 136904298930329)))))) (.fork (.fork (.fork (.fork (leaf 142662397276985583665217688) (.fork (leaf 1794139) (leaf 67626206978075))) (.fork (leaf 67626341195803) (.fork (leaf 67626072694811) (leaf 67626072629275)))) (.fork (.fork (leaf 138003676356763) (.fork (leaf 138003407855771) (leaf 138003407790235))) (.fork (leaf 51132995575837) (.fork (leaf 68725718556701) (leaf 105181121531399715726917660))))) (.fork (.fork (.fork (leaf 1826911) (.fork (leaf 69825364418591) (leaf 105785658228184424664121374))) (.fork (leaf 123710025162959) (.fork (leaf 140202833862871) (leaf 123710025162911)))) (.fork (.fork (leaf 140202833862863) (.fork (leaf 123710025097375) (leaf 140202833862815))) (.fork (leaf 140202699514015) (.fork (leaf 141302345490649) (leaf 123710025179297))))))) (.fork (.fork (.fork (.fork (.fork (leaf 141302345441489) (.fork (leaf 145080544100153216969933008) (leaf 145079400388508748315492512))) (.fork (leaf 145080544100153216969932960) (.fork (leaf 145080544100153216969867424) (leaf 145080544100153216701431968)))) (.fork (.fork (leaf 145080544100152117189804192) (.fork (leaf 98) (leaf 226))) (.fork (leaf 6913040483) (.fork (leaf 7181475939) (leaf 7718346851))))) (.fork (.fork (.fork (leaf 6778806339) (.fork (leaf 6778806307) (leaf 7718363235))) (.fork (leaf 6913024067) (.fork (leaf 6913024035) (leaf 7718330435)))) (.fork (.fork (leaf 7718330403) (.fork (leaf 876496006111077417330701516834) (leaf 15504023779))) (.fork (leaf 15772459235) (.fork (leaf 16309330147) (leaf 15369789635)))))) (.fork (.fork (.fork (.fork (leaf 15369789603) (.fork (leaf 15772475619) (leaf 16309346531))) (.fork (leaf 15504007331) (.fork (leaf 16309379299) (leaf 15772442819)))) (.fork (.fork (leaf 15772442787) (.fork (leaf 16309313699) (leaf 15235309731))) (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 1876069) (leaf 64328745918563))))) (.fork (.fork (.fork (leaf 59930162520133) (.fork (leaf 59930162520101) (leaf 64328209031205))) (.fork (leaf 55531981545509) (.fork (leaf 130307766132963) (leaf 134705812644067)))) (.fork (.fork (leaf 128108474425541) (.fork (leaf 128108474425509) (leaf 134706081079523))) (.fork (leaf 130307497681093) (.fork (leaf 130307497681061) (leaf 134705544192197)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 125909316706469) (.fork (leaf 1892455) (leaf 65427989127267))) (.fork (leaf 57731273482279) (.fork (leaf 65428391780451) (leaf 61029808365639)))) (.fork (.fork (leaf 61029808365607) (.fork (leaf 65427854876743) (leaf 65427854876711))) (.fork (leaf 56631493189671) (.fork (leaf 108203214782563847118569510) (leaf 131407277777123))))) (.fork (.fork (.fork (leaf 135805324288227) (.fork (leaf 128108608643271) (leaf 128108608643239))) (.fork (leaf 135805726941411) (.fork (leaf 131407143526599) (leaf 131407143526567)))) (.fork (.fork (leaf 135805190037703) (.fork (leaf 135805190037671) (leaf 127008828350631))) (.fork (leaf 146893563953245979992965286) (.fork (leaf 1908841) (leaf 66528037642343)))))) (.fork (.fork (.fork (.fork (leaf 62129454243913) (.fork (leaf 66528037642341) (leaf 62129454227529))) (.fork (leaf 66528037642313) (.fork (leaf 136904835915977) (leaf 136904835899593)))) (.fork (.fork (leaf 147497805479605312215908520) (.fork (leaf 147498100659037338227769512) (leaf 1925227))) (.fork (leaf 67627280851043) (.fork (leaf 67627415068771) (leaf 138004616012003))))) (.fork (.fork (.fork (leaf 138004750229731) (.fork (leaf 138004481728715) (leaf 138004481728683))) (.fork (leaf 1941613) (.fork (leaf 68727060930661) (leaf 62129722662989)))) (.fork (.fork (leaf 62129722662957) (.fork (leaf 68727060930637) (leaf 68727060930605))) (.fork (leaf 62129722466349) (.fork (leaf 110016824868412175078228012) (leaf 139104127590605))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104127590573) (.fork (leaf 130307497500845) (leaf 139104127393965))) (.fork (leaf 148707174052606756505026732) (.fork (leaf 148706731317236538923385004) (leaf 1957999)))) (.fork (.fork (leaf 69826572574823) (.fork (leaf 62129856897103) (leaf 62129856897071))) (.fork (leaf 69826572574799) (.fork (leaf 69826572574767) (leaf 62129856700463))))) (.fork (.fork (.fork (leaf 110621361574202983892762670) (.fork (leaf 140203773452495) (leaf 131407143362735))) (.fork (leaf 140203773255855) (.fork (leaf 149311710749391465442230446) (leaf 1974385)))) (.fork (.fork (leaf 70926084202605) (.fork (leaf 62129856946257) (leaf 62129856913489))) (.fork (leaf 62129722695761) (.fork (leaf 70926084153425) (leaf 111225898279995991730552880)))))) (.fork (.fork (.fork (.fork (leaf 1990771) (.fork (leaf 67627817787491) (leaf 67627952005219))) (.fork (leaf 67627683438675) (.fork (leaf 67627683438643) (leaf 138005152948451)))) (.fork (.fork (leaf 138005287166179) (.fork (leaf 138005018599635) (leaf 2007157))) (.fork (leaf 68727597867109) (.fork (leaf 68727597867093) (leaf 68727597867061))))) (.fork (.fork (.fork (leaf 66528306045013) (.fork (leaf 66528306044981) (leaf 66528305913909))) (.fork (leaf 68727329300565) (.fork (leaf 68727329169461) (leaf 64328208916533)))) (.fork (.fork (leaf 112434676557187077582389300) (.fork (leaf 112434676543674628493180980) (leaf 139104933028069))) (.fork (leaf 139104933028053) (.fork (leaf 139104933028021) (leaf 136905641205973))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136905641205941) (leaf 136905641074869)) (.fork (leaf 139104664461525) (.fork (leaf 139104664461493) (leaf 151125025727869210456785076)))) (.fork (.fork (leaf 151124878140404171691163828) (.fork (leaf 151125025714356761367576756) (leaf 2023543))) (.fork (leaf 69827109511271) (.fork (leaf 69827109511255) (leaf 69827109511223))))) (.fork (.fork (.fork (leaf 66528440279127) (.fork (leaf 66528440279095) (leaf 66528440148023))) (.fork (leaf 69826975162455) (.fork (leaf 69826975162423) (leaf 69826975031351)))) (.fork (.fork (leaf 65427854778423) (.fork (leaf 113039213253971786519593014) (leaf 140204444672231))) (.fork (leaf 140204444672215) (.fork (leaf 140204444672183) (leaf 136905775440087)))))) (.fork (.fork (.fork (.fork (leaf 136905775440055) (.fork (leaf 136905775308983) (leaf 151729562424653919393988822))) (.fork (leaf 151729562424653919393857718) (.fork (leaf 151729341059218685667492022) (leaf 151729562420147570182111414)))) (.fork (.fork (leaf 2039929) (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288))) (.fork (leaf 113643749955258445145505848) (.fork (leaf 113643749955257345633878072) (leaf 136905775554777))))) (.fork (.fork (.fork (leaf 136905775325369) (.fork (leaf 136905641107641) (leaf 136904835801273))) (.fork (leaf 152334099125940578825339096) (.fork (leaf 152334099125940578825339064) (leaf 152334099125940578825207992)))) (.fork (.fork (leaf 152334099125940578019901624) (.fork (leaf 152334099125939478508273848) (leaf 250))) (.fork (leaf 8523849851) (.fork (leaf 8389615731) (leaf 8389615707))))))) (.fork (.fork (.fork (.fork (.fork (leaf 8389615675) (.fork (leaf 8523833459) (leaf 8523833435))) (.fork (leaf 8523833403) (.fork (leaf 8255332459) (leaf 8255332443)))) (.fork (.fork (leaf 8255332411) (.fork (leaf 8255266907) (leaf 8255266875))) (.fork (leaf 935920755438411884356153589818) (.fork (leaf 17114833147) (leaf 16980599003))))) (.fork (.fork (.fork (leaf 17114816731) (.fork (leaf 16846250203) (leaf 1252872095844639916863203786938))) (.fork (leaf 2072701) (.fork (leaf 68727732084845) (leaf 68727732084829)))) (.fork (.fork (leaf 68727732084797) (.fork (leaf 68727732019293) (leaf 68727732019261))) (.fork (leaf 68727731888189) (.fork (leaf 139105067245805) (leaf 139105067245757)))))) (.fork (.fork (.fork (.fork (leaf 139105067180221) (.fork (leaf 153543024963568506460930236) (leaf 69827243729007))) (.fork (leaf 69827243728991) (.fork (leaf 69827243728959) (leaf 69827243663455)))) (.fork (.fork (leaf 69827243663423) (.fork (leaf 115457138711701987074490430) (leaf 140204578889967))) (.fork (leaf 140204578889951) (.fork (leaf 140204578889919) (leaf 140204578693311))))) (.fork (.fork (.fork (leaf 154147487882384119948886206) (.fork (leaf 2105473) (leaf 70927023743041))) (.fork (leaf 70926889525313) (.fork (leaf 70926621089857) (leaf 141304358969537)))) (.fork (.fork (leaf 141304358772929) (.fork (leaf 141304224751809) (leaf 141304224555201))) (.fork (leaf 141303956119745) (.fork (leaf 4210947) (leaf 4235779)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243715) (.fork (leaf 4268551) (leaf 4276483))) (.fork (leaf 4301323) (.fork (leaf 4309251) (leaf 4334095)))) (.fork (.fork (leaf 4342019) (.fork (leaf 4366867) (leaf 4227333))) (.fork (leaf 4243717) (.fork (leaf 4210951) (leaf 4260103))))) (.fork (.fork (.fork (leaf 4276487) (.fork (leaf 4227337) (leaf 4309257))) (.fork (leaf 4227341) (.fork (leaf 4243725) (leaf 4210959)))) (.fork (.fork (leaf 4260111) (.fork (leaf 4227345) (leaf 4260113))) (.fork (leaf 4292881) (.fork (leaf 4309265) (leaf 4342033)))))) (.fork (.fork (.fork (.fork (leaf 4227349) (.fork (leaf 4243733) (leaf 4210967))) (.fork (leaf 4227353) (.fork (leaf 4260121) (leaf 4276505)))) (.fork (.fork (leaf 4325657) (.fork (leaf 4342041) (leaf 4210971))) (.fork (leaf 4243739) (.fork (leaf 4292891) (leaf 4342043))))) (.fork (.fork (.fork (leaf 4227357) (.fork (leaf 4243741) (leaf 4210975))) (.fork (leaf 4260127) (.fork (leaf 4227361) (leaf 4292897)))) (.fork (.fork (leaf 4227365) (.fork (leaf 4243749) (leaf 4210983))) (.fork (leaf 4260135) (.fork (leaf 4210987) (leaf 4292907))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4309291) (.fork (leaf 4227373) (leaf 4210991))) (.fork (leaf 4260143) (.fork (leaf 4210995) (leaf 4276531)))) (.fork (.fork (leaf 4325683) (.fork (leaf 4227381) (leaf 4243765))) (.fork (leaf 4276533) (.fork (leaf 4358453) (leaf 4210999))))) (.fork (.fork (.fork (leaf 4260151) (.fork (leaf 4227389) (leaf 4243773))) (.fork (leaf 4211007) (.fork (leaf 4227393) (leaf 4292929)))) (.fork (.fork (leaf 4325697) (.fork (leaf 4227397) (leaf 4243781))) (.fork (leaf 4227401) (.fork (leaf 4260169) (leaf 4276553)))))) (.fork (.fork (.fork (.fork (leaf 4309321) (.fork (leaf 4292939) (leaf 4227405))) (.fork (leaf 4260175) (.fork (leaf 4211027) (leaf 4276563)))) (.fork (.fork (leaf 4325715) (.fork (leaf 4227413) (leaf 4243797))) (.fork (leaf 4342101) (.fork (leaf 4211031) (leaf 4260183))))) (.fork (.fork (.fork (leaf 4276567) (.fork (leaf 4227421) (leaf 4243805))) (.fork (leaf 4292957) (.fork (leaf 4211039) (leaf 4260191)))) (.fork (.fork (leaf 4211043) (.fork (leaf 4243811) (leaf 4276579))) (.fork (leaf 4309347) (.fork (leaf 4358499) (leaf 4211047))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4227437) (.fork (leaf 4243821) (leaf 4292973))) (.fork (leaf 4211055) (.fork (leaf 4260207) (leaf 4227441)))) (.fork (.fork (leaf 4260209) (.fork (leaf 4292977) (leaf 4358513))) (.fork (leaf 4227445) (.fork (leaf 4243829) (leaf 4211063))))) (.fork (.fork (.fork (leaf 4260215) (.fork (leaf 4227449) (leaf 4260217))) (.fork (leaf 4276601) (.fork (leaf 4325753) (leaf 4358521)))) (.fork (.fork (leaf 4211067) (.fork (leaf 4243835) (leaf 4292987))) (.fork (leaf 4325755) (.fork (leaf 4358523) (leaf 4211071)))))) (.fork (.fork (.fork (.fork (leaf 4260223) (.fork (leaf 4407683) (leaf 4432411))) (.fork (leaf 4440451) (.fork (leaf 4465183) (leaf 4473219)))) (.fork (.fork (leaf 4497955) (.fork (leaf 4505987) (leaf 4530727))) (.fork (leaf 4538755) (.fork (leaf 4563499) (leaf 4424069))))) (.fork (.fork (.fork (leaf 4473221) (.fork (leaf 4407687) (leaf 4473223))) (.fork (leaf 4424073) (.fork (leaf 4473225) (leaf 4424077)))) (.fork (.fork (leaf 4440461) (.fork (leaf 4424081) (leaf 4456849))) (.fork (leaf 4489617) (.fork (leaf 4506001) (leaf 4424085))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4440469) (.fork (leaf 4473237) (leaf 4407703))) (.fork (leaf 4456855) (.fork (leaf 4473239) (leaf 4424089)))) (.fork (.fork (leaf 4456857) (.fork (leaf 4473241) (leaf 4538777))) (.fork (leaf 4407707) (.fork (leaf 4440475) (leaf 4489627))))) (.fork (.fork (.fork (leaf 4522395) (.fork (leaf 4538779) (leaf 4424093))) (.fork (leaf 4440477) (.fork (leaf 4489629) (leaf 4522397)))) (.fork (.fork (leaf 4538781) (.fork (leaf 4407711) (leaf 4456863))) (.fork (leaf 4489631) (.fork (leaf 4424101) (leaf 4440485)))))) (.fork (.fork (.fork (.fork (leaf 4473253) (.fork (leaf 4407719) (leaf 4473255))) (.fork (leaf 4407723) (.fork (leaf 4489643) (leaf 4506027)))) (.fork (.fork (leaf 4424109) (.fork (leaf 4440493) (leaf 4407727))) (.fork (leaf 4456879) (.fork (leaf 4489647) (leaf 4407731))))) (.fork (.fork (.fork (leaf 4473267) (.fork (leaf 4522419) (leaf 4424117))) (.fork (leaf 4440501) (.fork (leaf 4473269) (leaf 4407735)))) (.fork (.fork (leaf 4456887) (.fork (leaf 4473271) (leaf 4440509))) (.fork (leaf 4407743) (.fork (leaf 4456895) (leaf 4489663)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4424129) (.fork (leaf 4456897) (leaf 4489665))) (.fork (leaf 4522433) (.fork (leaf 4555201) (leaf 4424133)))) (.fork (.fork (leaf 4440517) (.fork (leaf 4473285) (leaf 4407751))) (.fork (leaf 4456903) (.fork (leaf 4473287) (leaf 4473289))))) (.fork (.fork (.fork (leaf 4407755) (.fork (leaf 4440523) (leaf 4489675))) (.fork (leaf 4506059) (.fork (leaf 4424141) (leaf 4440525)))) (.fork (.fork (leaf 4489677) (.fork (leaf 4506061) (leaf 4407759))) (.fork (leaf 4456911) (.fork (leaf 4489679) (leaf 4506063)))))) (.fork (.fork (.fork (.fork (leaf 4407763) (.fork (leaf 4440531) (leaf 4473299))) (.fork (leaf 4522451) (.fork (leaf 4424149) (leaf 4440533)))) (.fork (.fork (leaf 4473301) (.fork (leaf 4407767) (leaf 4473303))) (.fork (leaf 4424153) (.fork (leaf 4473305) (leaf 4424161))))) (.fork (.fork (.fork (leaf 4456929) (.fork (leaf 4489697) (leaf 4522465))) (.fork (leaf 4538849) (.fork (leaf 4407779) (leaf 4440547)))) (.fork (.fork (leaf 4473315) (.fork (leaf 4555235) (leaf 4407783))) (.fork (leaf 4456935) (.fork (leaf 4473319) (leaf 4424169))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4473321) (.fork (leaf 4424173) (leaf 4440557))) (.fork (leaf 4489709) (.fork (leaf 4506093) (leaf 4407791)))) (.fork (.fork (leaf 4456943) (.fork (leaf 4424181) (leaf 4440565))) (.fork (leaf 4473333) (.fork (leaf 4407799) (leaf 4456951))))) (.fork (.fork (.fork (leaf 4473335) (.fork (leaf 4424185) (leaf 4456953))) (.fork (leaf 4473337) (.fork (leaf 4555257) (leaf 4407803)))) (.fork (.fork (leaf 4440571) (.fork (leaf 4489723) (leaf 4522491))) (.fork (leaf 4555259) (.fork (leaf 4424189) (leaf 4440573)))))) (.fork (.fork (.fork (.fork (leaf 4489725) (.fork (leaf 4522493) (leaf 4555261))) (.fork (leaf 4407807) (.fork (leaf 4456959) (leaf 4522495)))) (.fork (.fork (leaf 9663807499) (.fork (leaf 9664815120) (leaf 1204235))) (.fork (leaf 1138707) (.fork (leaf 10200743947) (leaf 10201686040))))) (.fork (.fork (.fork (leaf 1138723) (.fork (leaf 11274616843) (leaf 11275427880))) (.fork (leaf 11677319179) (.fork (leaf 11678081070) (leaf 12080021515)))) (.fork (.fork (leaf 12214255627) (.fork (leaf 483339) (leaf 1138747))) (.fork (leaf 548875) (.fork (leaf 1138755) (leaf 13690830859)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13691347020) (leaf 14227767307)) (.fork (leaf 14228217940) (.fork (leaf 745483) (leaf 1138779)))) (.fork (.fork (leaf 1794187) (.fork (leaf 15033171979) (leaf 876555))) (.fork (leaf 1138795) (.fork (leaf 1925259) (leaf 942091))))) (.fork (.fork (.fork (leaf 1990667) (.fork (leaf 1138803) (leaf 1990795))) (.fork (leaf 16643981323) (.fork (leaf 16644137080) (leaf 9663832080)))) (.fork (.fork (leaf 9866182672) (.fork (leaf 83572547584016) (leaf 9663963152))) (.fork (leaf 10939924496) (.fork (leaf 92368640737296) (leaf 98965710602256)))))) (.fork (.fork (.fork (.fork (leaf 100065222246416) (.fork (leaf 9664159760) (leaf 12550537232))) (.fork (leaf 9664225296) (.fork (leaf 13087408144) (leaf 112159850332176)))) (.fork (.fork (leaf 116557896908816) (.fork (leaf 9664421904) (leaf 14698020880))) (.fork (leaf 9664552976) (.fork (leaf 15771762704) (leaf 9664618512))))) (.fork (.fork (.fork (leaf 16308633616) (.fork (leaf 136349106503696) (leaf 10200743955))) (.fork (leaf 10201751576) (.fork (leaf 1335315) (leaf 1204259)))) (.fork (.fork (leaf 11274616851) (.fork (leaf 11275493416) (leaf 12080021523))) (.fork (leaf 12214255635) (.fork (leaf 483347) (leaf 1531923))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1204283) (.fork (leaf 548883) (leaf 1597459))) (.fork (leaf 13691412556) (.fork (leaf 14227767315) (leaf 14228283476)))) (.fork (.fork (leaf 745491) (.fork (leaf 1794067) (leaf 1794195))) (.fork (leaf 15033171987) (.fork (leaf 15033589856) (leaf 876563))))) (.fork (.fork (.fork (leaf 1925139) (.fork (leaf 1204331) (leaf 1925267))) (.fork (leaf 942099) (.fork (leaf 1990675) (leaf 1204339)))) (.fork (.fork (leaf 1990803) (.fork (leaf 16643981331) (leaf 16644202616))) (.fork (leaf 10939990040) (.fork (leaf 92369177608216) (leaf 94568200896536)))))) (.fork (.fork (.fork (.fork (leaf 95667712540696) (.fork (leaf 10201030680) (leaf 12550602776))) (.fork (leaf 10201096216) (.fork (leaf 13087473688) (leaf 112160387203096)))) (.fork (.fork (leaf 116558433779736) (.fork (leaf 10201292824) (leaf 10201423896))) (.fork (leaf 15771828248) (.fork (leaf 10201489432) (leaf 16308699160))))) (.fork (.fork (.fork (leaf 136349643374616) (.fork (leaf 11274616867) (leaf 11275624488))) (.fork (leaf 11543085091) (.fork (leaf 11544059948) (leaf 11678277678)))) (.fork (.fork (leaf 12080021539) (.fork (leaf 12080930868) (leaf 12215148598))) (.fork (leaf 483363) (.fork (leaf 1335355) (leaf 13690830883)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 14227767331) (.fork (leaf 14228414548) (leaf 745507))) (.fork (leaf 1794083) (.fork (leaf 1335387) (leaf 1794211)))) (.fork (.fork (leaf 15033720928) (.fork (leaf 1925155) (leaf 1335403))) (.fork (leaf 1335411) (.fork (leaf 1990819) (leaf 16643981347))))) (.fork (.fork (.fork (leaf 16644333688) (.fork (leaf 94569274638376) (leaf 95668786282536))) (.fork (leaf 98967321215016) (.fork (leaf 100066832859176) (leaf 11274772520)))) (.fork (.fork (leaf 12550733864) (.fork (leaf 11274838056) (leaf 13087604776))) (.fork (leaf 112161460944936) (.fork (leaf 116559507521576) (leaf 11275034664)))))) (.fork (.fork (.fork (.fork (leaf 14698217512) (.fork (leaf 123156577386536) (leaf 11275165736))) (.fork (leaf 15771959336) (.fork (leaf 11275231272) (leaf 16308830248)))) (.fork (.fork (leaf 136350717116456) (.fork (leaf 95669054717996) (leaf 100067101294636))) (.fork (leaf 11543207980) (.fork (leaf 13087637548) (leaf 112161729380396))))) (.fork (.fork (.fork (leaf 11543470124) (.fork (leaf 14698250284) (leaf 11543601196))) (.fork (leaf 15771992108) (.fork (leaf 11543666732) (leaf 16308863020)))) (.fork (.fork (leaf 136350985551916) (.fork (leaf 98967723868206) (leaf 100067235512366))) (.fork (leaf 13087653934) (.fork (leaf 112161863598126) (leaf 116559910174766))))))) (.fork (.fork (.fork (.fork (.fork (leaf 11677687854) (.fork (leaf 14698266670) (leaf 11677818926))) (.fork (leaf 15772008494) (.fork (leaf 16308879406) (leaf 136351119769646)))) (.fork (.fork (leaf 100067638165556) (.fork (leaf 12080078900) (leaf 12080144436))) (.fork (leaf 112162266251316) (.fork (leaf 116560312827956) (leaf 12080341044))))) (.fork (.fork (.fork (leaf 12080472116) (.fork (leaf 12080537652) (leaf 16308928564))) (.fork (leaf 136351522422836) (.fork (leaf 12214296630) (leaf 12214362166)))) (.fork (.fork (leaf 112162400469046) (.fork (leaf 116560447045686) (leaf 12214558774))) (.fork (leaf 123157516910646) (.fork (leaf 16308944950) (leaf 136351656640566)))))) (.fork (.fork (.fork (.fork (leaf 548923) (.fork (leaf 1597499) (leaf 1597627))) (.fork (leaf 13690830907) (.fork (leaf 13691740236) (leaf 14227767355)))) (.fork (.fork (leaf 14228611156) (.fork (leaf 1794107) (leaf 1531995))) (.fork (leaf 15033172027) (.fork (leaf 876603) (leaf 1925179))))) (.fork (.fork (.fork (leaf 16643981371) (.fork (leaf 16644530296) (leaf 13691805772))) (.fork (leaf 14227767363) (.fork (leaf 14228676692) (leaf 745539)))) (.fork (.fork (leaf 1794115) (.fork (leaf 1597531) (leaf 1794243))) (.fork (leaf 876611) (.fork (leaf 1925187) (leaf 1597547))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1925315) (.fork (leaf 1597555) (leaf 1990851))) (.fork (leaf 16643981379) (.fork (leaf 16644595832) (leaf 116561923440716)))) (.fork (.fork (leaf 13690953804) (.fork (leaf 14698512460) (leaf 15772254284))) (.fork (leaf 13691150412) (.fork (leaf 16309125196) (leaf 136353133035596))))) (.fork (.fork (.fork (leaf 14227824724) (.fork (leaf 14698578004) (leaf 14227955796))) (.fork (leaf 15772319828) (.fork (leaf 14228021332) (leaf 16309190740)))) (.fork (.fork (leaf 136353669906516) (.fork (leaf 15033172059) (leaf 15034179680))) (.fork (leaf 876635) (.fork (leaf 1925211) (leaf 1794155)))))) (.fork (.fork (.fork (.fork (leaf 1925339) (.fork (leaf 942171) (leaf 1990747))) (.fork (leaf 1794163) (.fork (leaf 1990875) (leaf 16643981403)))) (.fork (.fork (leaf 16644792440) (.fork (leaf 15033327712) (leaf 136354475212896))) (.fork (leaf 1925235) (.fork (leaf 16643981419) (leaf 16644923512))))) (.fork (.fork (.fork (leaf 16643981427) (.fork (leaf 16644989048) (leaf 97))) (.fork (leaf 1275125763) (.fork (leaf 20341837570051) (leaf 20342374440963)))) (.fork (.fork (leaf 109411004637315) (.fork (leaf 79791760605864921497911300) (leaf 79791760605869319544422404))) (.fork (leaf 110511187435657) (.fork (leaf 118480929112868742923075716) (leaf 118482109776551452888604806))))))) (.fork (.fork (.fork (.fork (.fork (leaf 118482109776551452888604804) (.fork (leaf 112711552835717) (leaf 43433863667727))) (.fork (leaf 9346855575561) (.fork (leaf 117110136348821) (leaf 122108149311589196837830788)))) (.fork (.fork (leaf 30238650327047) (.fork (leaf 122712686017380005652349062) (leaf 101715094462613))) (.fork (leaf 18143888236565) (.fork (leaf 52231030431771) (leaf 88253503491431971867082756))))) (.fork (.fork (.fork (leaf 125905692565637) (.fork (leaf 1417261) (leaf 33538124898317))) (.fork (leaf 59926403964941) (.fork (leaf 129363770408741611182047396) (leaf 25841409253391)))) (.fork (.fork (leaf 34637770743823) (.fork (leaf 64325524299827) (leaf 64324987412501))) (.fork (leaf 30239992635415) (.fork (leaf 65424633258007) (leaf 65424633159703)))))) (.fork (.fork (.fork (.fork (leaf 93696104730988573316399126) (.fork (leaf 4362592289) (leaf 12953575585))) (.fork (leaf 12953559201) (.fork (leaf 12953460897) (leaf 1597507)))) (.fork (.fork (leaf 97926681079912863791333380) (.fork (leaf 117111747322053) (leaf 125907840344261))) (.fork (leaf 125908377215173) (.fork (leaf 117111478853765) (leaf 125907571875973))))) (.fork (.fork (.fork (leaf 98531217785703672605851654) (.fork (leaf 118211393167559) (leaf 113812943986823))) (.fork (leaf 127007083520135) (.fork (leaf 137826103698209809360273604) (leaf 99740291233317385788735498)))) (.fork (.fork (leaf 112713566560397) (.fork (leaf 52232238784527) (leaf 100949364581849158054887438))) (.fork (leaf 113813078204559) (.fork (leaf 62127843434573) (leaf 101553310987325458780586000)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 114912858317001) (.fork (leaf 114912724066449) (leaf 65426781003799))) (.fork (leaf 118211661586583) (.fork (leaf 135804116164759) (leaf 135804653068487)))) (.fork (.fork (leaf 66526426882073) (.fork (leaf 66526426865689) (leaf 123709622509769))) (.fork (leaf 123709622493385) (.fork (leaf 123709622395033) (leaf 105181121531399715726983244))))) (.fork (.fork (.fork (leaf 69825364418639) (.fork (leaf 69825364353055) (leaf 15504007363))) (.fork (leaf 16309313731) (.fork (leaf 59930430972003) (leaf 64328477483107)))) (.fork (.fork (leaf 57731139264549) (.fork (leaf 57731273482311) (leaf 108807751456828358694338600))) (.fork (leaf 147498100659037338362216616) (.fork (leaf 67627146567723) (leaf 62129856946281)))))) (.fork (.fork (.fork (.fork (leaf 139104664330421) (.fork (leaf 66528440295481) (leaf 113643749955258445950812216))) (.fork (leaf 16846315755) (.fork (leaf 2089087) (leaf 4342047)))) (.fork (.fork (leaf 4243757) (.fork (leaf 4243763) (leaf 4276535))) (.fork (leaf 4211015) (.fork (leaf 4211019) (leaf 4211023))))) (.fork (.fork (.fork (leaf 4227409) (.fork (leaf 4292945) (leaf 4227433))) (.fork (leaf 4276585) (.fork (leaf 4309361) (leaf 4292991)))) (.fork (.fork (leaf 4358527) (.fork (leaf 4522393) (leaf 4489645))) (.fork (leaf 4424137) (.fork (leaf 4506057) (leaf 4456919))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4489727) (.fork (leaf 1335307) (leaf 1531915))) (.fork (leaf 1532043) (.fork (leaf 1597451) (leaf 13422911560)))) (.fork (.fork (leaf 94567664025616) (.fork (leaf 95667175669776) (leaf 109960827043856))) (.fork (leaf 123154966773776) (.fork (leaf 1335443) (leaf 11543928876))))) (.fork (.fork (.fork (leaf 11677319187) (.fork (leaf 11678146606) (leaf 1532051))) (.fork (leaf 13422362643) (.fork (leaf 13422977096) (leaf 109961363914776)))) (.fork (.fork (leaf 14698086424) (.fork (leaf 1531939) (leaf 13423108168))) (.fork (leaf 13691543628) (.fork (leaf 109962437656616) (leaf 109962706092076)))))) (.fork (.fork (.fork (.fork (leaf 109962840309806) (.fork (leaf 13087703092) (leaf 109963242962996))) (.fork (leaf 123157382692916) (.fork (leaf 15772057652) (leaf 13087719478)))) (.fork (.fork (leaf 109963377180726) (.fork (leaf 15772074038) (leaf 1531971))) (.fork (leaf 13422362683) (.fork (leaf 13423304776) (leaf 15033917536))))) (.fork (.fork (.fork (leaf 942139) (.fork (leaf 13423370312) (leaf 112163608428616))) (.fork (leaf 116561655005256) (.fork (leaf 13422518344) (leaf 14698479688)))) (.fork (.fork (leaf 123158724870216) (.fork (leaf 15772221512) (leaf 16309092424))) (.fork (leaf 136352864600136) (.fork (leaf 123158993305676) (leaf 130))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem bankLink {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) bank :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.sepC 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.sepC 5 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [1, 13, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 6 (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 22] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide))), (sz.lift (by decide) (m.sepC 7 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 5, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [6, 3, 23] (by decide))), (sz.lift (by decide) (m.upC 7 1 [5, 3, 23] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 7 1 [5, 3, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 8 (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.sepC 9 (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 10 (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [2, 26, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 26] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 11 (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 15] (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 3, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 11 1 [10, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [9, 3, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [9, 27, 43] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.pinC 12 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 15, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.sepC 14 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 6] (by decide))), (sz.lift (by decide) (m.upC 14 0 [15, 12, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.sepC 15 (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 11, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [14, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 7, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 0 [11, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [7, 31, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 17 (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [26, 2, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 53] (by decide))), (sz.lift (by decide) (m.upC 21 0 [29, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.sepC 22 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 22 0 [20, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [18, 30, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 26 (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 0 [30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [30, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.sepC 27 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 33 (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 34 (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.sepC 35 (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 33, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [34, 39, 3] (by decide))), (sz.lift (by decide) (m.upC 35 0 [33, 39, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 35 0 [39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [39, 43, 3] (by decide))), (sz.lift (by decide) (m.upC 35 0 [39, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.sepC 37 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [39, 33, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [33, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [33, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.sepC 38 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [39, 46, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 1 [39, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [39, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 34, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [36, 34, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [36, 46, 54] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 46, 6] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 38 1 [36, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.sepC 39 (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 35, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [38, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [37, 35, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [37, 55, 7] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 39 0 [35, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 47] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 35, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [38, 47, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 47, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 1 [35, 47, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.sepC 41 (by decide))), (sz.lift (by decide) (m.upC 41 0 [40, 33, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 41 0 [40, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [40, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [43, 33, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [43, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.sepC 42 (by decide))), (sz.lift (by decide) (m.upC 42 0 [43, 46, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 0 [40, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [40, 34, 10] (by decide))), (sz.lift (by decide) (m.upC 42 0 [46, 34, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 35] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 35, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.sepC 44 (by decide))), (sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [41, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [41, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 46 (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [42, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 38, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [46, 43, 63] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 43, 15] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 47 1 [43, 39, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), (sz.lift (by decide) (m.pinC 48 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))), (sz.lift (by decide) (m.sepC 52 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))), (sz.lift (by decide) (m.sepC 54 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))), (sz.lift (by decide) (m.sepC 55 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 39] (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 51, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [53, 51, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [51, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 56 (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.sepC 57 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.sepC 58 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 59 (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.upC 59 1 [58, 57, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 59 1 [58, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [57, 43, 27] (by decide))), (sz.lift (by decide) (m.upC 59 1 [51, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 44] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [52, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [62, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.sepC 63 (by decide))), (sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [59, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), (sz.lift (by decide) (m.conC 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 1 (by decide))), (sz.lift (by decide) (m.bitC 0 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 3 (by decide))), (sz.lift (by decide) (m.conC 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 1 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 1 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 0 0 (by decide))), (sz.lift (by decide) (m.bitC 2 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 2 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), (sz.lift (by decide) (m.bitC 3 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), (sz.lift (by decide) (m.bitC 6 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), (sz.lift (by decide) (m.bitC 7 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), (sz.lift (by decide) (m.bitC 7 0 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), (sz.lift (by decide) (m.bitC 10 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), (sz.lift (by decide) (m.bitC 12 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), (sz.lift (by decide) (m.bitC 14 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 15 0 0 (by decide))), (sz.lift (by decide) (m.bitC 15 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), (sz.lift (by decide) (m.bitC 18 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), (sz.lift (by decide) (m.bitC 20 0 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), (sz.lift (by decide) (m.bitC 22 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), (sz.lift (by decide) (m.bitC 24 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), (sz.lift (by decide) (m.bitC 25 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 4 (by decide))), (sz.lift (by decide) (m.bitC 26 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 0 0 (by decide))), (sz.lift (by decide) (m.bitC 29 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), (sz.lift (by decide) (m.bitC 33 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), (sz.lift (by decide) (m.bitC 37 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), (sz.lift (by decide) (m.bitC 40 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 40 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), (sz.lift (by decide) (m.bitC 41 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), (sz.lift (by decide) (m.bitC 42 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 42 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), (sz.lift (by decide) (m.bitC 45 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 45 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), (sz.lift (by decide) (m.bitC 46 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), (sz.lift (by decide) (m.bitC 50 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), (sz.lift (by decide) (m.bitC 53 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 1 (by decide))), (sz.lift (by decide) (m.bitC 55 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), (sz.lift (by decide) (m.bitC 55 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), (sz.lift (by decide) (m.bitC 58 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), (sz.lift (by decide) (m.bitC 59 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), (sz.lift (by decide) (m.bitC 62 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), (sz.lift (by decide) (m.conC 6 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 7 (by decide))), (sz.lift (by decide) (m.bitC 0 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 8 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), (sz.lift (by decide) (m.conC 9 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.bitC 1 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 1 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), (sz.lift (by decide) (m.bitC 2 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 3 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 1 2 (by decide))), (sz.lift (by decide) (m.bitC 5 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), (sz.lift (by decide) (m.bitC 7 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 3 (by decide))), (sz.lift (by decide) (m.bitC 9 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 2 (by decide))), (sz.lift (by decide) (m.bitC 10 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), (sz.lift (by decide) (m.bitC 12 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), (sz.lift (by decide) (m.bitC 13 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 2 (by decide))), (sz.lift (by decide) (m.bitC 13 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 14 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), (sz.lift (by decide) (m.bitC 17 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 17 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), (sz.lift (by decide) (m.bitC 18 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), (sz.lift (by decide) (m.bitC 20 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), (sz.lift (by decide) (m.bitC 22 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), (sz.lift (by decide) (m.bitC 25 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), (sz.lift (by decide) (m.bitC 26 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), (sz.lift (by decide) (m.bitC 29 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 1 1 (by decide))), (sz.lift (by decide) (m.bitC 30 1 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 4 (by decide))), (sz.lift (by decide) (m.bitC 33 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 2 (by decide))), (sz.lift (by decide) (m.bitC 34 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 34 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 1 (by decide))), (sz.lift (by decide) (m.bitC 36 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 3 (by decide))), (sz.lift (by decide) (m.bitC 38 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 38 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 2 (by decide))), (sz.lift (by decide) (m.bitC 38 1 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 1 (by decide))), (sz.lift (by decide) (m.bitC 40 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), (sz.lift (by decide) (m.bitC 41 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), (sz.lift (by decide) (m.bitC 42 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 43 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 1 2 (by decide))), (sz.lift (by decide) (m.bitC 47 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 47 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 2 (by decide))), (sz.lift (by decide) (m.bitC 47 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), (sz.lift (by decide) (m.bitC 50 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 50 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 1 2 (by decide))), (sz.lift (by decide) (m.bitC 51 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 51 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), (sz.lift (by decide) (m.bitC 53 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 3 (by decide))), (sz.lift (by decide) (m.bitC 54 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), (sz.lift (by decide) (m.bitC 57 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 57 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), (sz.lift (by decide) (m.bitC 58 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 58 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), (sz.lift (by decide) (m.bitC 60 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), (sz.lift (by decide) (m.bitC 61 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 61 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 3 (by decide))), (sz.lift (by decide) (m.bitC 61 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), (sz.lift (by decide) (m.bitC 62 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 7 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 7 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 8 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 11 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 19 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 37 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 8 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 8 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 16 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 25 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 11 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 21 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 19 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 37 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 44 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 41 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 59 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 41 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 41 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), extraU1⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))), (sz.lift (by decide) (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 7 0 [6, 5, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 9, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 15, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.sepC 21 (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 29, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [20, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 18, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 57] (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [24, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), (sz.lift (by decide) (m.sepC 32 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 1 [36, 33, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [39, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [36, 34, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [38, 37, 55] (by decide))), (sz.lift (by decide) (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide))), (sz.lift (by decide) (m.upC 42 0 [40, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [40, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [40, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 34, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 46 0 [42, 38, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [38, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [58, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide))), ⟨(sz.lift (by decide) (m.sepC 62 (by decide))), (sz.lift (by decide) (m.bitC 14 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 1 (by decide))), (sz.lift (by decide) (m.bitC 26 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), (sz.lift (by decide) (m.bitC 38 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 39 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 39 0 2 (by decide))), (sz.lift (by decide) (m.bitC 51 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 51 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 3 (by decide))), (sz.lift (by decide) (m.bitC 62 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), (sz.lift (by decide) (m.bitC 21 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), (sz.lift (by decide) (m.bitC 42 1 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 62 1 2 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 21 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 35 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 47 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end Packed33Bank.Shared0


namespace Packed33Bank.L0Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed33Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x199c099d00ce87a703a740d3b0d4e054e80a743938193b812706274113a009c1f1d078ec0e38363a0b1d018e0e8ef068e028e864741238023a1e1d838701874343a0a1c021dc3838183a041d0c0e040e800761fec0fed03f686fb02fb7c07d83bda0ded02f60cf6827b601ec1eed077681bb06bb705760176873b419d809da18ed823b003b43eda0f6c076de1b6c0b6d01b6875b035b40adb0cb604b6805b43cd81cdb819b069b414da026c1c6d831b011b430da086c006df87eb03eb40f5a1bac0bad01d6c3b581b5a05ad0cd604d6e01ac1ead075681ab06ab4155b01560e56832b40958315bc1158015a1f2d0796039686cb60b2c032d0e96834b014b70c960496804b43c581c5b03160d16828b40458385be0c2c042d0c16820b000b43f9b07e603e686f341798079b8773037340b9a19cc09cd00e6c3d981d9a06cd0d660566f01660e66833340998319a08cd803307d341e9a074c1b4dc1698069a1d4d06a602a6c3298129a014d0f260726fe064c1a4d0526809307134189b02260c268213400983f1b83e301e34371a0b8c038d0ec6c1b180b1a198d04c600c6f0f46074681a343518151a028d872303234091a188c088dc01183e1a0f0d03860d86c1618061a1d0d06860286f864302434021a1e0c0e0d0306c3418141a020d0e060606e040c080d000687fd03fd40feb0dfa05fa80fd43be81bebc0be833ea09f500fa0f7a83bd606f41af5057a80bd073d7067a027a863d411e801eb0fba07ba81dd436e816ebf01ba0eba835d40ae832ea0975805d079d41cea06741a75c14e804ea1c75063a023a861d6087400750fda83ed01ed786ed02ed4076a1db40db502dac3368136a01b50f5a075ae06b41ab5055a80ad072d60cb404b50c5a822d002d7c3e681e6a07350d9a059a80cd61d340d35029a864d024d7009a0f1a838d40c68346a0a35808d070d4186a04341835e083400350fea83f501f5437ab05ea01ea877541ba80bab86750275403aa1ed40ed581b506b5415aa02d41cd5fe0cd404d50c6a8235003543eab07aa03aa86d5416a806ab8755035540aaa1954095500aac3ca81caa06550d2a052af012a0e2a8315408a830aa0855801507e541f2a07941b95c1728072a1d9506ca02cac3328132a01950f4a074af81a506a54152a02941c95064ac0928312a0895004a0f8ae0f1407150d8a82c500c543a2b068a028a864541228022bc3c281c2a06150d0a050a808561c140c15020a860502057000a0ff283f940fc837cb05f201f2877941bc80bcbf0cf204f2807943dc81dca06e586b902b9405ca1ce40ce5c09c831ca08e500720fb283d9607641b6505b280d90759783590159432ca096401650f32c1cc80cca1a6505320132e1c640c65023286190219600641fa507d281e906e97c1748074a1da506d202d28669609a401a50f5283a901a970d52055280a943948194a04a5862902294014a1f240f25e07241b25059280c9074941a4b02920c928249402483c4b838901894344a0a240225870903094084a18240825fc00483f8a0fc503e20de282f1603c41dc506e281710671704e200e287b141d880d8a1ac582b100b14398a0cc404c5e18c408c5006287d103d140e8b0da205a280d143a881a8b815106514128a01441e45839101914348a0a440245f0e220622811143088108a004587e103e140f0a1b840b85c07083b0a0d8502c20cc28261601841e85074281a106a1782a100a14390a0c8404850c42c1108010a1f0507820382e1b040b050182874103416050419050482804107817e0e0406050d02828100814380b060202028201400083ff383fe01fe437f20bf803f90efcc1bf00bf219f904fc00fcf0f7c077c81be435f015f202f9873e033e409f218f808f9c01f03ef20f7903bc0dbcc16f006f21d7906bc02bcf865e025e402f21e780e79033cc34f014f202790e3c063ce04781879043c801e07ee41f7303dc0ddc82ee407703b73c1b700b7219b904dc00dc87ae60eb806b90d5c82ae00ae70e5c065c812e431701173005c0f9c83ce40e703673fe0b3803390e9c834e014e43273049c009c878e41c700c73868e028e404721c380c39021cc3070107200390fec07ecf03ec0dec82f6407b03bb20dd981760676413b201d81ed9c1db00db21ad9056c016c873660cd804d90c6c823600367c3eb01eb207590dac05ac80d661d580d5902ac86560256700ac0f2c839640cb034b20a5980960716418b204581859e085800590fcc83e601e64373305cc01cc876641b300b3386660266403321e980e9981a606a64153202981c99f8326012643132089800990f8cc1e300e321b19058c018ce1d180d19028c86460246402330f0c070c8186434301433c043038320c19020c0c0c8206600181fe907f481fa06fa705f401f4877a41bd00bd30cf404f4807a43dd01dd3e06e81ae9057480ba073a419d302740c74823a401d03ed383da01da436d20b6803690eb4c1ad00ad2196904b400b4f0f340734819a434d014d20269871a031a408d218680869c00d03f520fa903d40dd4c175007521da906d402d4fe19a809a900d487aa03aa40d530d54055480aa439501953812a062a4115200a81f290794c0e5036520b2901940e94f06940294864a4125002521e29838a018a434520a280229c3850185204290c140414c00503f920fc903e40de4f82f200f243b920dc805c90ce4c139003921ec907640364e1ac80ac9016487320332409930c640464803243e901e93c0e9036920b4901a40ea4835260548194904a48052079270724032486924149004930e2406248112430901093f00240fc483e240f1037120b8980e2076241b1205881989c131003121e890744034486a260a8802890e4483220122786220222401121f080f090384c3610161203090e840684e0508190904848042078260e0806090d04828200827c3810181204090404000487fc60ff007f10df882fc00fc70ef806f8817c433e013e201f187bc03bc40de21af00af1e02f01cf10678813c063c411e300780fb883dc40ee036e382dc00dc43ae20d700571865c025c402e21e700e71fe06701a710538809c071c418e302380c38821c400e03f6383ec01ec437620bb003b10ed8c1b600b6219b104d800d8f0f58075881ac43560156202b1872c032c4096218b008b1c01603e620f3103980d98c166006621d3106980298f864c024c402621e300e310318c3460146202310e180618e043018310418800c07f441fa303e80de882f4407a03ba3c1ba00ba219d104e800e887b460ed006d10d6882b400b470e6806688134431a011a300680fa883d440ea036a3f05a801a8875441aa00aa219518254005443ca20e500651c34a014a202510e2806288114618500851002887e403e4781e406e44172203901d9106c8c0b203322099100c80f48e0e9006910d4882a400a461c900c910248862402247c01203e220f1103880d8882c4603101d11068881440644704880088878441c200c221a1182840084438220c100411e081000110ff083f801f8437c305f001f0877841bc00bc386780278403c21ee00ee181b806b8415c202e01ce1fc19c009c218e10470007087d860f6007610db082d800d870eb006b08158432c012c201618798039840cc21a600a61e02601c61063081180618410c300300fd083e840f40374382e800e843b420da005a186680268403421ea00ea1f03500d5082a84054039420ca1812806284114200a01f21c1e400e421b2105900190874860d2005210c908248004878788038840c421a200a210110c3840184204210c100410e00201fc107e081f006f060bc003c10ee0837001707e19c009c100e087b003b040d830d60056080b0439801983813006304118200c01f4107a0c0e8036820b4101a00ea0f06a002a086504128002821e4183900190434820a400241c3880188204410c200420c00803f020f8103c00dc0f82e000e043b020d8005810cc0c130003021e8107400340e1a800a81014087200320409030c400440802043e001e03c0e0036020b0101800e80834060500190104808040078070700030086804140004030e0006008100410000003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x95c9414c257412f20d2b059585fcc10160c5b0f0d8c1225793170d0afa4cf2610a21f3b0bd84f7263f221e6896e4c770c3b1a172292e4c5fcc14160c5b048d8c122439316b90b9c4fb2610021d710bb885a043daa0ca1063a4cb26599239489164c7f8c2c653cc986098314a5993094b0ba585fcc1a16155b04ad8f52241931e290f4c82a64175137498fa582b2c2fe60d0b062d87d6c7a930c53052985f8c4a9308b30b194e52612ba094b12b8825742e960d0b045e8256c14a53a498400855842ec216809124c257417e6090b0bf98342c18b60b1b1824c294c409308bd0aee4fe261746163297c4c78a43e96155b05d4858cc3d320ca50ab282b242e2a1d4b0505821aa5313155d1a0885f0c64e13e898bf98282c2c36155b0acd897825513155d0fde88822451308010f30875842d0134898acc821343ec20ac90b3a8822616961e0b0eb54bc26167e0cff041b82ffc1a5e1edf0aff87c3c18ee38f1048f494262aba0cd31c0487a5417f208b91e0485cf453e217330aa185fd444130c7d0bd94f0262aba1fc30f468200c2df138098aae821546fe21fc30f468200c15f137f18aae8334c2e7a29f10b998a3c42f4a0bd5045c829043f42177894f8c208c3d1a17730430876b4116936f18bf982fcc2d013af18581879ba55e3091d06744cbc6109a1f6111388e1c42ce934f1851c8331249e31df9059b4e3c6109a2f709478c334c176617f49078c586c2bb93f718ba6830b25ee3226116b08fd8476e30b8b062585fcc1a16161b0aad8766c4bc125718aee8e5c62fe6161a94b8c55942c6531719f688596a42e30c130aee4f9c62f460a529738c200418161d4b0b4082a24199132718bfe85dca44e315990fb0821342e6134718be185dca48e328710ea54e1c62ad62871850587e2a60e33fb1052d481c62fe60c5a9fd8c202c3dd52fb186698288c582127b18ba185eca776309d50b9a879d267630abb0bed87a9c3cb92db192588a2043cba1ddb055387a9c2bb6087b04ed85f6c16f60abb0f74857c414820ce10ad88d2c617420a289258c82c419c21ee1191882902416309291c988cc842cba0a29065387a9c2db617db053d82aec6a631e690f0c856c27263092910988c4c677a21e689098c24a42e320d190ad8828a419762a318eed821ea646315db1118c776c51013c318aae85bf415fa17729218c5974194e1ea70b6d85f6c19f60abb044c8268417613bd1853d8af462db60ca70f2e48f4612521f19042a8d746148e1e5d041d8269a53a3159b0505855aa43a31e9d044c4fb461416159a9768c329c6da33b810f3449b462d3a17329d68c577c10a20b6e9968c26fc10a209ee9e68c2bbc10a20abe9a68c5e443f22176e9c68c211c10a928d184948334c3e760abb0b6d85f6c14f617e70f53879a42e66099d0b2e4b5462e7209789aa8c2b942e6525518aae879542aaa15df0f2e8e4442be92e5184ed87b1a6ca30b730b994994664a209289d28c776c2d4d2a5184ce85cca64a30ca70f538269c2db617db041d829ec15760a470f34876c4163208549bc8c5574174e1de70b9e8ce462ea616fd04694f6462db6160696c8c77cc632135918494832ec3cf62e010ed84c6462aba1e5d065382a9c2d4e16db04ed8776c2b4e09270ef38234c2ea616fd0b9e879543aaa0c2c9048c20043c52168105d487c842d3217309588c2cdc2b5e08591d604f44610021e290bf087f841a613911977087b1a5223089105d44c4462e7a0cb91f08c2ee410fa15b89b08c246c14160b5a9d08c7e545802085d1108c5f9c782316db06534b0462b661f429a08c5a742f861e8c9c08c334c198615c30f46858cc5fc3169d0f9985cca4fc3095d0b418b58257c3095d0b418898247c3155d04de85ef411a535e18ab2859e24bc3262115704e786100234010f144c78614160c0a90f0c200412c231409770c276c154d36e184ed8221a4dc316db1d70c2b6c14812ae184ae8d3843d0630e11670c7e0c2c6534e184ae85c8c2d0628e18679858ca61c3095d0f418ce827ec308010f14899842d020b5104b085cc46e42099905d44b58612ba0bf306058242c2fe60a0b068587a6c16b60b1b17d0499863c520b611d908dc841751226184ae87d2c19960acb0bf98282c1a161e9b048d87d6c5f4326210b19833cc3f06172319d0c7b0c2bb923a18b36856fa7b43156d067f4b6863d3a1e689ad0c78a4175e0aaf05d44a686113a165c98d0c24a4173217990f344ba863c52095d115082ea43cfe1ed31a5048a8612ba0adf04e98d2862bba1ec30b9182c543e620b110b888250a5e4331210f144dc862d321f510b984ec8613320d110f984cc862f76087b0b6d8776c2fce16a71c90cb0042cb92921847185cf262431fd3041982ea27c431e290f54826a42c65262184798570c2e452a2184008786c1636080b0685877ac12163f810b404a08612ba0b6105888c704558215dd0b0d85fcc1716092b0f4d834c43e620b15040a85c8c10f23a0098e0c25743cd63ec18bf98586c6d830c430aee49b063fe20a409d60c31343cb92ac185b085b542ce922c184008335446821681069a8fe04155a16ad0f35825ac131217f3040587e6c3dd63b010b8948d0612ba0b610b3a825ac10161eeb045e85b3262830b610b40485062c361e1b058d85fcc10160d0b0f3585bac3bd6090b1a204b1062fe615ea9a20c20047f021681056a87b34128216749fc0c20041a6a16ad0f10829d2770316db053d4ae062bba33818b4088e0616363d8186858242a5b03094d0421822fa4b0316410b268a2043bb615db043d8290414520ba105d88aa063e760abb0b6d85f6c2fce1ea7160087972710308430aee4a206102e2c011380482062bb6087b052087e24145127018b5387972760308630b664ac063eca1e689980c5b6c15b52301845285b142e292d018aed821ec145216290fc48c4062fe20a409080c79ec17622e018fe8879a26c031e690ae882902740315f904dc4a8063bda08df04bf85dfc5803300106694d0062d020ba906058282c199530018f79857cc2e65) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x951152a8776c3c760ba71f2a85cf452aa1fe7050b8276c10760afb0abd8f15252ab0cd3052e8d9544da13e558f1c87cd414c136558f718550c2f653a558f4e8297254ab09290f3d85bec78ab21d10f344b1564d2a08ae9a2ac24a42f621f3b045d82aec2db609db0bed82b6c14f60cfb0bf382dec3d4e0a4116008c6543cd21f6505c4883a2632b15f110cac334c3dd20a5d0fd289b424d2b0c6f15328dd942f2a1e950ffc85cbc442a0a7b0f3d85b6c3bb60c3b0f9d87c1c2d8e0ca70f338576c2b620a410bf88790c2b5e2515988a8336417aa0c20988ac29742e1a15f5177282fd26c2b08630aee4985619a61f33150ac5ccc642b169d052e48856125226e50fe8879a43be220150eed85dec3dd120158aed8321c14821e430ad787ba416f61f7b04ed85f6c154e15c70eb3829742e1a15f505fa82f545dcb082117d8856124dcb09290ad887cec11760cbb0b6d8276c3bb60adb05bd821ec148217f10fe482e2473d13765849485ec43e7608bb065d85b6c13b61ddb056d829ec16f6087b052085fc43f920b890f34856943dd13a6585c4879a254cb092919d28ee9414821edb0aed8ba9413b61ddb064a832c415f61e7b0f3482e2443a13ba585c8876447b4933a58fc885e447b4b15af0f2185cba6b4b1e2904cc85a64175129a58aaf87adc109a3f609f52c7a742cb92ea5849482b6c2bb616db0eed87cec420122a59990828a2794b0801118c825e2694b168304ae4929610c615cc9c52c7c742b5928a585d789892614b095b068585d2a7e4b094b0b644bc9618260c5305568b10418b52b2584e08cc9614820adb0b6d824ec17c13525847e8bda24a4b17e7040b85b6c3bb61f3b0aed85ec46c4b0b91052049896738a0b9711124a8963cba22110b994889641921f4b056585fcc1a160c5b0fad8314c14a6095d0b418df16116622c893e2c24a419a61f650472879a42e66157b041d8285a4b8b16db0bf34e7161002095d136287804160208dd0b6e8e7e24d8b22c504ae85a0c172e28c49162c200412ba09010b8087d7415ba38f89462c200465920ac90b648f1143ae229b9150287b0c42d21681045083284164234590bf18b9142fe60d2b1d22879e25c8b0c5b0529822cc70f13a4585158556c2e7222458b21858ca788b2c85189c8ee143d6616b910e4828ac2fe61dab062d87a94120a0a529dc2c78a412ba2af9104285fcc3e960a2b06958586c11b60ba90b9c8577461c209650bf4820642c8615790b1987df43ce52c859d828abe4410a17f3100287e0c640920858fd58316c2e2a0a530ab289522760b080104ae87acc640a17f305cd8316c14a60905045e8758c787208f11502885a456d23a05859085a02540b33f9153c4c8163c52095d0fa58556c400a0ba90b19875742fd222289002c78a43e960d2b0b0d82ea461c2096510d44cfe61002095d058085c042d0632c9184c4e7e62a9e38f894fcc7c1c110e16db04ed829ec2fce1f8718d0893a255f31e290aad87d6c2fe60d0b0fd582b2c58f138f98400878a412ba3a79044087f8410221ed70b9485774659222290b0d8246c2d9217f305058292c18b60b5b0529858cc2f461fa304f84e9e63d5e2a798400825742d02168311244b1e6175209650b8a491e63fc60c529c3cc252c173616c90bb882dc43ac52fb98f148566c3b360a0b06858752c18963db98b64875a43e6135b9840089f842d0139b98b268325a5373095d0eae82d742eba1f5d046e8af6472922249056482a2410020b970b404d2e6140a1f44925cc2b6c2bb616db0eed8329c102e3920979cccea42c653739853d879ec2db61ddb0f138289c7ee13d398ba6828b25a73092d14cc8789c770231a0949cc342c3b35313984ae822f418862a18971cc76345b9229d10b3a4e8e614f216790ee185b4244731f2d0ae64f0e62b8630e11a1ccd8442c65243986958586c61c20978981cc5fcc3d352039862d8256c2fe60d0b0fa585d2c7db12bd98400878a419020871063887aa413520c0f04878e1a263b3374916648fb66419216c8976cc20043e8217410b64891c43e6132d9865e8257245b308010f148d22465e216750bf487f843cd6096b0ab5875ac2fe6080b05058782c2f56098b0fc5821ac2b360b4b0f2d87cc42e4616c90629875a43f660b4104c887ae42e2a09250fc2831e416c934598629833f418b617f30b8d4c16610c60a53183885b325f3328810eed8576c14820b91154085ec247331edb04ed876ea5b330c490f344d666176217b10fe88f7225333288104968776c1a4d3e99849487e44172229e90fb2879a414f61e7b0b6d8776c3e7615db05d88a26617a20a40984cc2a2415912099840082574166a0ca10aee82b242c3633198bf98252a463317210b3c4f46612ba158b06958586c2bba30e104bc859e42bb21f7d0b688314c62e22dc8950cc294c2e720c5b0bf9828aa58331fa30b194d0662db61f3a920cc334c14f6157b0b6d820ec2c2e0a17160089fa62f6617329df4c5ec4117609db0f6385fd27bd32e51045d4b7a62c8616b30b48833a273d31ee90f344a7a6125234e90b6d87cec2f620bb105c887f4417a21e691174c29043cf62ce98eed8576a69d338e90494493a6580208549c74c29ec19f61e691074c7a743fa2089897b4c78a43cf21679060c85b4256d3095d06298294c3efa17e30f3c82cac10161d5b12a44c5a63ce6163290b4c2fcc181617f305058316c16b63d489534c25741146090f05298e92418b617f305f94e1a665920cc89434cdd2459922069906482b227f5316330bf1879ca6f531fe90b8a49ea62d02170905d44aea62afa0c5299d4c5fcc2ab523a98f4d8566c2fe60a0b0aad8596c2c6617e30629486a62fd209789f54c5a0411121d7105d449aa618a63aa98fd9858ca555308010f14825742bba161b048d82c6c2fe60a0b06858252c3f560a6b0f3582e6c18b60ccb04858294c41923a49056485b247d920ba90ff485c242e2a168105598241411e21d629514c2994180a17049114c55942b8628289614cb7242da20c4316a84e0a6117a) (ReplayFast.packedGroup 6 0x1fff0b8885d0416820d1d0ee64e70e18660a3312c14c70e694a1e291e6182fb42fda1fed0f698774c109e3bbd0adf4f30e10021e2904ae87ffc4b060aa904e982f4c131e0b5f1cc1856643cd6096b0ab5875ac2fe6080b05058782c17e615eb060d87e6c3dd61feb0bcd87e2c2b360b4b0f98889c47f0616810b8885d0416820d1d0ee6822f42ac53f8384ae87ffc15120d350ba882b243e3a1e150ad685c8c2afa171292c1cd2f4450539839f0182d7a53071ed70bab8f44417161f8b0bf98282c2c36156b1f2e89572450708010f148e5f4694a3203064787e3c3d1e3e030f35855ac2fe60a0b05f987d2c3f1635a505d485cc43e621d510b4082c442d1e0bf913de4f80e10021675053a8957415aa2a03869a8ce02640708010f148566453fa17f305c58292c12961e6b113887cc42cea0a750f9085d042d0239e1048585fa41a161f49058d8957413e129fd8f148257417e61f4b0b0d8556c17522b7517be87e2c18960a0b0685855ac3b361675053a85c8c41fb0cbd0ebe857725efb08010f14889c43e621d510bf485a042e820b410b3a882243e91397d98be821bc7cb9317d8400878a42c36091b058d85fcc14160d0b05c58252c1996090b1ad282ea42e621f310bf4875442d020b410fa482a3a4f7b216d042a4eef61002095d10a0895743cd6096b0bf98202c17e615eb0f7585e6c797a15dd0ab1824d42d9a16ad056a82a242d013cbd84ae87574458134bd8400878a43f7239dd05f685fb43fda08d70efb879fc2d521ed30427856fc2b32383d10a0895743cd6096b0ab585fcc10160a0b05f987d2c11361f8b0acd85cc416a21681056a88d045d41383d84008340c7cba161b058d85fcc1a160b8b0b7582e6c121617310ab182d442d9a25dd856a85a0273bb086f14eec8d742b322b5d14ce8d3745ee23d1105c587e2c2fe60a0b0b0d855ac4ab934dd8400878a410e20c710fa48252c169617f30f058586c3ad6255c95aec340c3c06245c91aec265c14ee2d5d97b88bfb47cb9255d84ae859d414ea0cd510aec24d42bb93e5d84ae8340c3c0615dc932ec34d415a216190fda85c74199a171304d64d1763aa20ba8922ec20043c52095d0aee8586c12360b1b0bf98282c1a160b8b04a58332c12163d111fb0821c418e21f4894cec27dc2eae1fef17b8826da5d3b1e290b0d8246c163617f305058342c12960ccb048582ea441923a49044487d22413b1f630bd94fc762aba085514fc85e1c3f0e16db04ed82b6c2b4e0b7b148e879642ab231cc948ec557414820c090f74877042b0a0ce30fb18594c5dea173c910ec7be42bf208550b978753c42d9381d9466826bc73d9301d99d4879aa403b0c4d0aef4ffb611a2173097f6c586c12360b1b0bf98282c1a160b8b06658242c7ec135ed844e829224bdb28710f984e7b6665a155d06698c3b42cb21e590aac8ea342a923ccd0eed85a9c102e0c5d18e685b6c3e0e32cd0b424c3b619a62e6d04f38579c3bce16db04ed8776c15b617e705bd8221c2d4e0a41062e83024759a1ee890b6c5e1c6b9a1f869736c334c149a3c6d0ba987d4c3ec60ae31bd64f1b62aba0a230b498c2b42e7a1f630ad38234c2db60a6704414deb66b5a1ddb0b538205c675b26d1062e48eb663c20b5a9ed6c5fcc5b5b0b8b0f984d6b62aba0cd305dd87a1c144e172705d38b404169a173d04fe87bf4198a0a4905d6832742e6617e70b6d8329c459930ad8aae8334c192616931b96c5ccc2e7a08170eed82e9a665b155d041e8338c725a175306498e8b2725b09e70af385b6c13b60adb0443829041812234c9d16c557419a608d311f082ef44f9a0a410604856143e0e0c870b6d8776c2fce091713f449f3619a60adb0aed85b6c3bb61617040b89fa26b9b16db04ed82b6c16f62ecc98e6c2a1c41ea1e930ba24bb3614820c09062887ba2759b1dc10ac28cb363ec626d09166c227418b93ccd85dd87a1c168a17450f4982922519b155d1da6879642ab23a8d06968552461e93b4d84d78a13419262d4c91a6c33642b093d4d8b8482b225a9b155d1440879743bb60ca705dd87a1c174e1de7168085b6c2ea61f530b8b8338c2e7a09fd1e1883314193a0a489426c334c51021e5d12c68776c194e0aa706718779c2db609db11f085f9c3c2e27e892c6c334c51021e5d0eed8329c6f2216db0fb185f9c2e653a8d8647877c42c5237751b7087eea591b0cd305118f0343bb615db064382904181215910f74875ec16f61f7b047d85b6c13b617db041d85f9c11760aa70ae38759c162e17330ad885ec43ec617b30ffc8c45411853c0d86698288c2ef6084704e38559c102e09171440821542e661eed057687fe43ec617b3046187e44476a1ee90604829043faa0adb0b6d8591a5deb155d0669856ec150e17e70b8b82924198a173305fe85dca49eb0c930b994e3d63bb608170b994c3d657a220f58add82a1c14920b449bbac55742cb2155905424add611e628e099bac5b6c3b8e0c8c9ebac5c242d012d758b3a882242d9125758544823c473c12975854c822242c3209cb0ae585fcc1016094b0ff98e924159122758f1a85a0278eb1e690be882ec268eb0a230f638259c6e6928758f148556c3eb617f3068585b2c15960ba910648ced62ee20ce891dac7e442be93db5931282fba5b6b0c9d0b994d6d6125209ed1de88fcd42c520a290ef88e9925d6b1da513684dad6456a085513e2855143ec61752915ac334c3b4a0c850b998324c2ea538b58ab985cca516b0a0b185ac596c18a520b58b148fcd654622880979ac5ebc4e6937358fa1827d24e6b0caf0fe2859bc52693335857e82a32466b2ea505204f4d612520adb053d894d6148215910f344a4d62d5e2634989ac7b6c110e0a410ee08570415092635962a87a043f1227d5049482f44115e15b10f9d832ec2db61ddb053d821ec3f921df11d6a49f5618de25d50bca8b0042fce16db0f9d82f44176125d5849482f44115e33a5156a82ec43e7616db053d8eb56560234e8956ac24a42aba0c950f4a87fe469d216db059d8329c2c2e))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xac90ba485db43ad209f09f5dc200412ba20bb055085c843bb2173105c587e2c2fe60a0b0b0d855ac2bba0cbd043a482ee1002095d0b4082fcc3fe60c0b0bf98202c14161e9b061582d6c3fb22b7505be85c8a62770bf9042a8a7e42f0e16db056d829ec1a0e0a410f348581411b20c090542490ee12520bf9042a8a7e43f0e37750b428276c15c61ebb05038782415d215b89eedc25a43cd12ddb9901829b4510125db84008257475b61f310b8885a045db7090b068582c6c71013adb84ae82e2c2fe6084310784f36e12523d5b042a8a7e42f0e0c470b6d85f6c14f60abb0f348f8cc12520d371bba82ba42f613d5b8f7c8ee6c67d5355b84948557419a616590aac8323c13da3a8d0f34829ec2cf6157b0b6d8276c107617bb0f838329c3b760a17051485a142cba09490fb18b6d24f3709691cf04ee6e172e154f0abb829bc195e3b2b05d787abc155e1d4f053289a6c7d370a8f1ab5827b47f95269b8aa487b1456361641059b821bc3ff2289b0b974926e17e617f305454a26e12ba15611d248ccac121609d9068582c6c6d812b1b84948290415b615db05ed85b6c3bb617db0f7d87c1c3cf617070f348581412d217610ab08e924406639e105f9876d415321f090bf98252c11921571054287a1419c60b370ffc82b6267d709291f3582e5c2a9e15770537832bc76560baf0f5782abc14ca356b0f628753c148215db0eed879ec3cd209691c75493ae663224b29c75c2cdc10de1ff90b978a20414da0aed17d5876bc11e236330b44892cc66320cc89ab5c2a3c13da32310ea78290262d71f4b05d4485ae2d1208449f35c56042c820aaf05cb8553c2aee0a6f06578ecac175e1eaf05328c1ac3d8a3faa9835cff2c40d709ed05474feae7f962fab853682bb467561dae9dd5c78dc2ff21e8e99d5c20046b562eab12558acaa6b570801064487c242d0239e105f987a645b152eab979585fcc1296382b1555c232c1996080b0505856ac3e56272a9255c2fcc181617f305058252c199620689795c5cac1356272b840282112765736d3059b4acae3db216809995c20042d020bf30ff98302c2c1617f304058282c3c161fab0ad58332c16b608ab10648add4100a171504228329448571f091cf04e0ae19920ac90bb882a646b413fcb84948a2043cba1ddb065382a9c160e16db04ed8581414f60b7b189a879a418121ee890e5c2574195e15770aa7829bc10de0baf0f57876bc3d8a3b8b0aee4d32e12521d8516f9879a414f6167b0f3d855ec2db609db0eed820ec3e7617bb0f8385e1c2d8e0ca70f338585c3b7616870aed82e9c142e08550f7c8bfcc1482200b0f2e829b415da08ed05248ce2c166e1ff915058f6925f171e430ad74de2e2d9217711e594ee2e6c662b8b8f4c88e2a67171e3112c548e2e2c36363316c5c5fcc2ee23f2492c5c5574109a0b970547855dc2a9e0a6f043782ebc155e1eaf0ed7856643ec22e0b05fc8e42c2e5e173d0671833642b0a15711e858f9742c362e9d0bf987c445b593d0b99018f80c3e2225ed0ab54e42e2d2634f09485c5574116a16930f7e82d4a5c1729dd0f974d82e3dda1e5c9305c5c0c3e06173c9505c2e442b620cd3052e85a742e1a17330afa8d9543f8231149005c27b42fe2162897f9c557419a616590f2c855642d0a17450fb1893d25be709691c0e8887414da09ed05768b8cc109a178d11b94dbce496633191e594ebce1002095d06058322c17d61681069a831d419aa0acd066685774135a15d90b218784c2d42163305688a1d246e70b370ea7856bc52261f910ffc8c1cc14820c090f7482dec2ef61f7b04ed8776c2fb608bb0553828ec190e15c70eb3894542b613073866982b6c2bb616db0eed87cec194e1617040b856c414ba170d0b4e8b2346caa173294d9c20043ffe0a890ea485a0415aa0c750f968aace3d9a15cd06598347279670ac90b64822244ae924b38f14825743e96155b046d82ea441922b7504448259415921d4b0505821ac2e2a0aa50b1985c742b861e730f098db027c672913059b4b8ce642634329b19c78a42c36091b0bf98282c12960ccb1d094b0ce163615dc9a19c9b4c155e1eaf0aa7829bc4067157705cb825745ba60d030f0182a3c10de23d38aee88e0474912dd3854785d842ac20b97059b8753c175e29131adc8db4e2ff21f2e9369c553c2aee0b9714694cb4e2c36091b0bf98282c3d360b5b13108891251a70a8f055782ebc1002095d1f29883243e960ccb0bf98282c3cd6091b05378d29460a60c55052a87ed242a70ad50b3a4f94e14de26529729c23c415aa2d749329c7abc3c52279305d487d2c199617f30505879ac1236086f1829c25747cba1675053a832f442b927938444821bc7e2617f304a5879ac15921f490af2820043a9e1daf059b8a44c7c0608f10bfc8f9743c061f2f0f0d82c6c10160d0b0ae5877ac10b6090b132e85a027e27161b0aad8f9743a9e1daf059b8f80c2ad60a0b0acd8a44c2ff225e10f974a44e10aa1787062385b6c2fb63d35055d85ec274270ba910648b04a64271e311a098553c4dc52c13844482b22682708010f148257418aa0a550b2a8255c15ee165f0bef8763c2b321f610fda879ac2ad617f3050587d2c2bd61f8b05d485cc4111236e3850c85ab24dc72ae30fb082a3a55c708010f14825745d4608a3065182a8c3fa608330eeb8243c2da6164f0fdf856644cc60b8b0fc585fcc14160bf30fa5857ac3a960ba9044487d24135a08f11b31c34d42d0126638400878a444e21f3112d185fcc2dd617eb19e18ee8c2d0239e10ff985fa41432080b0ef587ab277470a89069a87544135a2f210ef58202c119525a38f1487d2c2bd60ba90bf4828643d592ea38400878a4530620a30438831c4181e0a7704fb856643e9234dd1451c252c72e23e5c9051cc70c1a061e031ce18f9742c361e1b058d85fcc10160d0b05c585bac2fd60b9b0ef58286c10b6090b05d7820043c521fff12c182aa413a60bd304c782d7c2ac617130acc889c43e6233c30b4082a241a6a17511c524cf0e1002) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa5106288273c3c860b4e9ad7c55c43be208cf0ee28ccba635f0ced19188fabe7e6e0a409757c7cd42c7226af851882982755f0929065d879ec78e922af8be8879a2795f15db043d829042fe21fc89c57c28d42f6a1e6b0ab585fcc1416155b0acd858cc138617229997c298c465f0a530f828b4be14b6080b0555494be3f420ba1057c4a4be645e1ee90fe4829442ca20a41045c87e84174217789917c24a42aba0ae90af885fd414821fd5053e828c42f723fcf845c833e25f9f0a0b0f59821ac2e293bcf849482ec42f621dd10be8894d25b9f0bb10bd882e842b820a4094e7c5fcc195531cf8ee287e8c114a0b049767c58cc6d9f15c31af049b3e2c9a0bb10bd882f442b220a409e67c28a42c521d8918804933e1252091905148c33e10f620cf8eed8fd3e2d4e0c5c97a7c25743fc60ac3102487e4a569f159b15c78282c3fc630b496a7c2574411e398f0b1985e8c3f061f931f27c55f42bb92e4f84008316c2cb61e5b0bf98282c3c163bf69e27c20043d36159b0ecd85fcc14160d0b05f987d2c2ad60c4b1efb49e3e2c6636110aee4ae3e3d36159b0bf98282c2ab6165b1f38858ca731f155b05ad85fcc14161e6b06058ac3a6d1f1e9b0acd85fcc14160bf30ab58ac3a791f095d1b7b8314c14a60c13043185774411f161b058d85fcc1a161e6b04858ac3e43c23e029987c87841a6a0a749e87c2cdc109a260f044f8347c6dee3ef69887c557417121f4505a287ff41325260f8ee289fdc481e3ef7062985e7c17c60b890fa24903e18b61e5b0bf98782c17e6161b0eb58dfde43c2305293fbc298c43ed3bf785f987d2c3f161d6b1efbc5a0443c235a5053a87c842e6129f7862d8fa242cb521f79b7b8294a7def09c50b098314a6def0c5b0f2d85fcc3c160bf30b0d875ac43c2255c9a7bcf6443e7524f785c882fd47bd217b0987bc2ce42ef120f791f08fdde3bc6379097bbc24a451021ddb043d828a41a3209191ebbc597410aa09a7041d8291a72ef0c470bed82aea62ef1e2905318294c18b60a5b0b2d85fcc10160a0b0fa585cac1556086b05d48d6943e4a0af1151485c527f6f1e6f0ee2822ba6f6f155d0aba8f6dc137a173c99dbc32e4616d23b7868c859727b6f155d0f3a87bf42ae925b794db8b002736f216911244a6de125217e7050b85b6c10761d7b0abd879a418a215f10f7448ade2c6615c304bc4b2de57a20ada9a5bc334c16e60a5c9c5bce3c4166d28b78ec885ec2616f15c10be0856e27e6f15f1105a4bcde3ff2172e9b9bc24a415b615db0b6d8776c3e761e7b0bd885e443cd1253786298316c2fe6172b04d58201418892e379d788bdc26c6f1ff9059b498de3c521e250f6f82bcc2e2922378b448584c159230a50629490de2f2634cb1e6d877e45fae355b1f4d4bf5e2a92159905378b75a77af08010f1482fcc3e963dd79a2e85a025baf0caf0f6282abc2aee0b971b6b4c75e3cca163290ebc5d1c3bb616a71b054db5e2a9e206705f2829943cca16651eab87d84175e084d04378fd5c61af17f30aad889127eaf1e2905c587cc43e220ba905658342c3eb622449eabc919c74ce1f610f57821343c52092905d78a79c60ae164105208576c3bb61e7b0f34825a417520ccb05058246c7cba2dda982bc200412ba32970b4082fcc3fe60c0b048585fcc10160a0b068582e2c3d361d8b05ad82c6c2e62163304e88f9742e461f830b6185772652f1e290494825742aba0c891bf3859f4542e17f30fa585cac13560ba90402825a42c8a1e6905f1855f43cfa0a7b0f3d85c8c2db61ddb17dc8279c174e0a6d0b9e8338c2ea52a178f1487a2c1716094b0f9885d243ad20ba904c882b2c402f0d0b0fad8bf9e148616329bf3c78a473ce17f305c58292c12961f31056485d243ad22e869cf3c8b9c12b929e78400825742f0a34e712b385c843bb2173105c585fcc45cf161b0aad8b39e59c215dc9a73c20043c5209290b20829042bb61ddb0f3d879a412d20ba90fa585fcc1716094b0f9882d042e91256784ae8da1c12fa20ba98b3c24a415b60a7b0520879a42c82279a9d33cdd1c2ab92a678400878a476421d690b40832242e9124678494858bc143e313b06774819e774e0baf043787abc109a2d5c9dd3c2ebc3a9e086f042687abc664e1d6111448798417e61ff306058582c2fe6080b05058782c3f561e9b0615856ac16b608ab15ba820142e2a2727105d85c8c188a1eb31d5449c9e42d6095d04be87f62664f3f471563829042c8223fb11138c09c3e220ca50f988f89e1716084b0bf98782c2ab60c6b15ba85c52444f080104ae882ec3bb217210b988fb04171530278400878a412ba23fb04be8da1c191217210b9882e2c3f1617f3050587d2c1396172b04d58752c17520805056485864165a0a449563c24a42bb61ddb0f3d879a412d2084d1abd8f97464620a6d18be4fd1e2aba3d471ba3c596412b215590ac087d3c4876174e9ea3c24a4520e32470b20829042bb632310eed8f974109a0a6d0f3d879a412d2317c9923c20043c52095d1143825f46d0e0c890b908348c2e620b8b0bc587e2c109617f304058282c3c16155b0b258752c18d62b75056485d242e2a0b691743c25b413e13687840085a043fb21ff30405830aa450f080111fd87e34171a0b231b8385a0417e617f305c587eac5c0d37078f14832245e5617f30f4582e2c12961fab0ba485c5416d231069483c21346af5310784c8824c43aa226fa9703c20043c5216810ff98302c2c16080b05058782c3b1615ab066582d6c11562b75040285c54108a1f0904e882ea42ed2093091fdc78a475f60c89179585fcc1716094b0f9885cc42e921d510eb489bee55560ba89d7dc20043c52168105f987fcc1816160b0bf98202c14161e0b05c587eac2b560b5b045587cc456ea08050b8a821142ed2242a9abdc24a44cf6164105208576c3bb61e7b0f34825a45bb5267b8400878a47d762bbb0f84832242d0239e105f98302c2fe60a0b05c587eac16b61f3115ba85da42e292bbb8f148bcac2fe60b8b05258252c3e62) (ReplayFast.packedGroup 6 0x1df304f689c043bb615db043d828a42c522dcf389087cec157616db0bed829ec3d4e23b70f345b186125246a122d092184171e173f05ef877ccab4251a0a430dae843be62c0104a7831fc2fce08170b7685b6c3bb620b50f9d85eec2bb62dcf05145ae868742094f063f85bb4dc4163a1843d9f402874355a114408776c2bb6087b3e8082a3aab430aed04f687e3a8b43092905978773c191e1df30b7694686510220b50eed82fc410f633b11de8828a417621e190f3451a863e9a4e813c50856042f020b2f0647877cc13da2881105a8776ce24209bb06848bddc6b6a355abc50d8c84151d58a18f9a87f0c151948a18aae8334c19721ee50adc82ee4616e1743043e856cc14820b750b9e85a4c3e6a333505a952c8617a2083119db82902c6430929309085cfc3be609ed14408d744416a1ddb042a821ec1452091918989c48612520ae919af584868c4209ef0ef9827b4dc432881105a8776c2bb6087b2e805188612524421160085f9c102e0a170b6d8776c10761f3b0aed855ec176217b1145b85e446c01442184948334cc68217a904b485e446e6e17b10f9d822ec157616db04ed85f6c2c7617fb0ac387d1c3b8e15a70bf382dec140e1ec7062387a9c10aa73410f1987ccc14ba1ee90f2e82c7413921df10af8827b414821f0f0f6f82ffc19fe15ff041b8ebc417a257410fdc85d9414be52c104df85e34998152c18aae85dd42e8617f511df829f42f714cc184df82dd42eaa68c1061a8298416f20a8cb460c78a42f6a1e6b0bf987d2c2bd6155b05d4858cc3d120d130ad655d062aba0cb90f72856e41772295f043e85cf2e6830cd31a5b85ccac6830929066990e0413da4441292082ec4516e5e410b999250410aa5c010bc35250612520cd3058c82dcc3cd23a5f053d57906125217e7050b85b6c107617870abd8215416321e68b520c334c55fe355117ff5490612520cd30f9d82aec2db617db053d85f9c188e3def0f34511061252155d06698288c3c66638117529ce043e7616db053d87d1c3b8e0b670f3482dd45cde1e9d0fe885a344ade0c8cb9c0c2ec4516e2898b1c0c5dd49301438184948a204416a2f770eed879a46e6e087b053d828a4b30316db0f9d8b73a93030929196885ec44ca21f3b0b6d829ecdd033a550f3453a06132a7a810597827bc2e7e7200bd40d340411da288118ff8c8c43bb609bb043d8289c2e4e5081324082e3c169a4f00b240c24a4416a7d010b748760416de09a50684542062b02174f064782e94134a0d09105a53c0619a67d010b4785e94174a173314688224c193a0bb1145b87eb417420a40be80c82d4ba030a2919d88b73a9a0309292d00827b4510235d118ff882d43bb616e904dd82eec10f61de705148cec4176217b10f0c82e842b8209491b5a83422b403168f05c78323ce40317a53100548061686173cb100c334c7f3e37df150a570062db66c01856d829ec6c0174018f9f85e3c3e3e4401840485bb4416958018aad82d6c2fe60a0b0f358302c74920a749fffcecfc2e452fff97378215452260c470ee885f6c67bd23ff8aae827f416712dff86538cc045cfd25ff84ed87b6a73ff2e7f0f2e4a7fe5dc21e1698ffcaf442fcd21ff84ae8f1fc12ba09030b018577275ff349f053b4abfe2fce0817050b85b6c3bb6083b0f9d8576c2af63bce987fc20c417621f3b055d85b6c2fb617e70f538b00448fd237f86698fefc7f3e37df16008a85272ff0801101c82b2476de1f711eba4b9fe194e1ea70b6d85f6c14f60abb1de7489fe6792096e9e3fc294c18a60c6310b8491fe542a0cd29c3fc5a741046168c983fc7e942f65207f858e829727f7f155d0f2c825643e9e083105d88d3dc11f123bf86698fe7c6fbe2c010b998dafc176217b1041882f4464be17ee9b5fc24a43e7608bb0b6d8276c14f60b7b04738785c3cd234d10f2e85ecc432a1fcd0af14bcfe19763aaf0fc885ec2767f095d189f858cc2ab60b5b0bf98282c18b6091b1f278314a627f095d056187ecc2bba3c5f0629498fe1a56155b0b198570c2aca09789e1fc20e410261e729a1fc586c2ab6211e9c1fc20043c520871053885c127fbf0a53169785c126fbf1ea711ef85f6c17a233df855d82ec247bf0ca70f5385b6c2fb60abb05d885ec43fa23d3490efc200414c60a53062d8296c2fe6080b05f9828ac1a56172b0aad82aac180a0b0518e787c1413ca17250b1985bc42e7215c3162f4cd7e676217b091afc596c14160bcb04358e67a4abf0c4304218cb4252bf17b11a2a87cec3f120bd10b6d858ec7ca93a5f8b6d8329c14b9325f85c887e4446693c5f90388586a58bf3ca50b404d17e416a28810eed882043d0215c11a2a4fe7e125217e7040b8285c2db61ddb041d87cec2bb6157b05d889b3c5c01399f8f1487ffc124a1f290554876644c6d369f8f148349418093a9f994f85622553f1fa304424ca7e3c5215e91bd44f27e676220ee964fc24842d01349f8400878a410e20c7104644c27e2d1208c8904fc25742c36155b160f4dc7e10021e290438829c41a09331f84ae8556c16b617f305058316c12360a53100f8314a423f341f0b194f87e2cba3c11053d4d87e195e17c504574e87e19a617e70b8b8c1ba443f270116748c5ba583f3f890aee4d07e12ba0a5306298318c2fc615dc900fc318c142615dc97f7c334c108e081710378215257df16db0bc38215247df1f2505d44f7be2e6616e5042a4d7be6da2178692f7c7d2c159617f3068587a6c18b61f5b135485c8a4ddf0c730b398314c62e217229177cb6842cb93cef84948ef443cd20ce511e88f5da51df0d2b0aad8bb3a41df0bb10bd8877446c49376f981c85c8a4edf29cf0aad4edbe3c520c5b101c85fcc16e2316a96b7c5fcc1716173092b7c77f41845396f85e88d89252df08230b994c5be176228b70ee8829025cdf0ce50be88215472ee0bb09537c7d2c159617f306858316c3eb6246f85298314c2f4622c89837c5dcc2e65206f8bd285cca7f5f1631152a4bebe18b608b3052949ebe3f6625489dd7c57c43dd2)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1d62bc64c25743f0608bd0b1987f8c3f2550c98597877fc2ffe0c7704a785bb4ee914f4984a6826faee93164d1a2f9100414be16c504cf56d26da920b2f063b8253c2dda7d48b1a4c790c2c9a6360bea4c5934ba9337df0f2e5b5261002095d0ee2949242fe60bf30475857ac2c36171b0b40875341a421e21049085ed48c920cbd04ae85774cc930c13067e5192612ba4a490abe826b2d493164d187f5292612ba0cbd0aee549261002095d0545829ac3d360b9b062d823842e460d210bda832f43daa0a430eb187e4c3f66157d2958858caff131e311c789d5c4d71260892bc4c2a3ccf130bc50f3751e2612ba1675107e829d2d7131e29057987854162a2b7504a78556c16b61f5b2c0087d842fe60a0b0685943c41716094b060582b2c7b722090b0c4c20042cea4c890ba08f6b42c354e898aee9da2615861632ab44c25742cea0a750f6a875f44ae20a6aa544c2c443e620b8b0fc585fcc1416161b0ab5932261002095d0b3a829d4558217410aee87cc43afa0c4b149c85c8ac113460904a79fc26aee20b61338485fcc3e9635a5358459c263cd61e9b17d78ab047ffd6b0984ae8586cb21216750ab5875ac14161e0b0acd8796c2e460c53052987ecc2afa209eac84c200412ba32d90ba0857743e621f8b06258282c1a16156b0ecd829d43afa1722a304c20043c52095d0acc87d84a1e23c4f0b919b7c4afe217f305f985eac2c36155b14fe85a041a526ff1065e882642bba0a750561855ac2c660b6517e75bfc6100232f105908d222afe308010f1482e2c12961e6b3d7885cc43e6216c9053a830643e421d691cf05b7c612ba51f10b3a829d4197a1d7d104c953c44bb617f3053587b52a3e31e6b0ab5875ac2fe60a0b0f0582fcc53fa1f8b05a58a99c3e617af18f1487a2c1716094b0fd5879ac3e6216c90b8a859d43d721d69067a82642a9e3080104ae82fcc2c3616810aee83224197a3488a878cbb642cea1e6b0ab585fcc141629fd0fc58ec82aee3095d17278f13c14a617230459822f4767d7371862d8596c2fe60a0b0b0d8556c2b364d71b0a885c8aeae309290aae85bb487a24a710e9e85ffc3c3e0af33738879a419ca7fd105c49a9c2dce30a7b0f3d85b6c3bb617bb0b1487fc441026a71a0188317a94e36c710ea7971c4da221ddb0b538fa92b8e3313104945b1c612524fd1040487fc499621f1539e8879a414f6167b0f3d855ec2db609db0eed820ec2f760ca705338585c3c0e08670b738576c174e0a170514964c415ca17650ea78290410921fa105d0821842b260c5d0aae8334c14460a0d047c82e0c2e665cb10b9e97ac619060c02b758c2574a562163306898210c2bba1e1b0405830ac2b561fd90f2254ac612ba0b5b05058246c71015cb18b718aa246e714cb1849485574a2621e69053d859ec3cf6097b0abd85b6c13b61ddb0bed820ec2f7617870f038576c100e0a17051482154b26243310f2c825643ef21e0d0bbc50cc62aba0cd30520894bc3f420ba10ac185de4117217a514b7564c65e121f4f057988204b8615131b2188bc243e9e0af336888776c2df67c31051485eec2db60d07054382b9c140a6c3104ce82a74621e5c30be18c2e24b86340310ef75b0c6145208990bdd830c44dc16431b418910c6da221ddb0b5398f42d0630b2f05799ff4417120acf2018c903c7ded7fd18514821ec3bb63faea7e8c24a42c5217bb043d85b6c3bb60a7b35e8c5a9c97a363d10f345cf4612521f19126758f463d3a0c5ca1e8c2fc42c5217bb0fdd821ec2db609db0eed8209c16f61e4704938239c2d4e1e5d27688557419a61ea30ad1858b29da356d1116685d32ada3155d0b16828b418fa52d10f7482f042dea17d4a968c334c3b6615a504f15f3463ee60a9512db8b0042fce1fe7040b8305c2db609db0eed85f6c2f761d7b06038591c2d8e1dbb0f0382f1c2bb6080705638290496a216ed05f8858a296a30c7f31a887674baa1635185148820410927190aea8cda3c2e46178306618a4bc16ea0a310b465e546e2a21df30f375a5462bba0ac30b915c546dca2515184f6879bac2a3095d04e185b0c59cd5e518fc185772dca309290aae8334cf7221eef05b785d3c13de16252c488a2043bb615db043d87b9c145257910b2e8329c154e16db04ed829ec130e1e6917bb82e242f123ccf0432878cc3b661753046985bf41725579184948346462614791a148824a2f72309290aae9a64412aa15550e9f85cfc2c4a28810eed821ec14523bd10f34834643c32165d19ba8329ad3234e9124c8c58943cdd719184a48e63c6d1e252f15ba8330c2e456e918eea828b29d2358910ea7879bc1252449114408776c2bb609bb043d858a4f9224291b6888c4c2f92309291de8879a4799e2f77068485704e12144918aae9244419a5589184948279ca22236d0b848c24a43e2a17a504d29ec4462615f118aae8334c11a617530b7e8268c2ae60b92bd88c557419a6511122889b4443bb628810f518268c2ea617feb688c576c10f60a290b14876244d8145118f378557419a666112488c7a8c13461752a888c24a43bce0be70eed820ec2d4e0c7b0b2e834641451661184948557419a628810eed826ec10f60bfb06738779c41ee0a290b14876241a320b890f0c834242cba17c1065382a9c2db609db0bfd8581c2fce0a070b99876e419725be10ba987d4c2b7a1de2adf0c334c3e260973059c82be2a7c30b930ba958f8612520ae90b1487974dbc33a51043d53786c6c20b95044a85a5481c20b2f04a7827bc2e7e0c25347096b842f2217b1045d82aec13b617db05bd87a9c3cba17c90f7456b86c5c21dc917529ce04683234e8b170c24a44e021ddb0aed826ec10f67b6105d88a2dc14820d0905d0820a2d1c316ed13808776c2bb633b139c0503862c4a0a8ebfb0c557419a617330b4e8e87c2f860823188851d863f8215f4bdb0c7cec157616db0bed829ec3d4e22eeb1b0c557419a64961363087a8c13461e4f0bff877cc13da27012cb0c5d4c3bb61de6a4b0c24a42aba093d0a9e877fc149e) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1d6304a18a3bc11fa6b38b282c25743f260a530fbe857942cf14905bb0282b0c2c661f330b2185934a0f20c6f187f87cbaec0b6b993d9c85c8c3d3617f30b8d824d4100217b50ea085a0412426648be02c200412ba5bf935cc9ece42e461e9b04cd8566c2fe6080b05058586c3dd6165b2002c5774197a08bd0bda87e4c1a42172d0b40825042b9a1daeadfcc20043c52095d0fff8330c3b5e54f9066a87e0c108608bd0b199b8a43f6616730ae185ed43f260d21062d8296c2cb617f304058282c17e61eeb0ff5821ac749221e10b40825043b9a0d1d0ab4823a42e2a09c50ee282a3c2b5e0c4d2cbc82cdaa9f3080104ae857742c361e1b048d82c6c2fe6080b05058342c3cd616eb062d82cac3ed61deb0b4d858ac16d6090b1d2488784e2f216b5069085a04128269791d9f8f0e4138a1dc5054782cdc2c9a59799fdf89cd2d2f308b30b5987732e2f308010bda875042eaa16810eba828842c421e21049093ce415a61f3304598590c5f5e1f930b9c8fbdc2bca1dc505f1829e4178615af060682c74166e094d06378753c4a4a4fb9283cc787c18be1eef0f4f85d94134a2ffea7dcc334c2e667bb90572823943bdd7bb99d0f85dcc2db61f170f9d8276c2f621edb1b125f6e6f87251b92b5c876ba9b73095d0ebe855f415860a750b19875ac11661e0b0f2d87e4aa373155b05ad906e62fe60a0b0f3587a6c123676b9a3c485c8aad73095d3e5c829d43cd61d6b35cc85fcc3c16161b0f2d942e42bb97cb9840082574f1720b350ebe9ae64f67225dd0b3a5e2e612ba15dd0b0d85fcc3cd63e02a85cc2b0c2afa16330bd187e4abe7317330af189ec29e731633053987ecc2b5967398b268df7c2cb97b3985f99fd6418156b39852185d542f6a67a935cc58ce616260a5ea19cc7d34ff125d9904ae85e0c84b254d905799f0e42bba64390b0d8246c10ee17b70bf98282c3d360b9b062d82d6c2e467cd905218bebc3d6e0bc50ee2878dc2e6e16ed04048313441697c3984ae87e0c197a08bd0b3a9b8a4d73164398400878a41252095d0aee8586c3c36091b0bf98202c141616cb0f3587a6c17360c5b0ae58332c16b61675053a85c8c16aa7cd904598590c148616b30f598bebc3f2656890b0a85794178a1dc50ba087d0419d20ba90456832b413d2164d0b0c8554417621f3b045d85b6c13b60a7b0f63879a469a217f50f5f82afce8017cd98b198ecfc3f661dc50eb187e4aa9b3095d0597877fc2ffe0c77352c9dd642bba47590b0d8246cfeb317f3050587a6c16b67d98bbacc210c4abe625904df51d661002095d0aee8f0e42c361e1b048d8346c2fe6080b05058782c12561e6b0f8d85a6c2c560b5b0575859d42c661d4d04e1829ccfa9216ed15108253c2e821f410460823545d3a5ec906528250ad4b316430521826fc65a2625984a69cc6284b3095d3dcc8588c1586157d0ebe829d43cd61d6b0bf98782c2ab61e5b0b19822cc2c860a430fc9827bc137e1dff0bff831dc129a0851398c5ee66d7320935053a5ae663cd6156b0bf98282c2ab6159b3ecccadd42e455d99aab496064165e1dff0bff831dce3322b7505ad8282c18164218b8ccd58642f067c99354c85c8c3d3617f305f98e924129e16ed371082534c69209beb54cc25743afa0ac30b199f524b0024b18be4cc2574d13209bf04218790c2bba0b1b06858242c74924c18b44cc2574129a41190bf987a6c2e46731912af8577478720b1b048f8342c5bfe090b0f2e8e924963316ed04a75cc66125217b10f9d822ec157616db04ed85f6c14f617e705bd87b1c3d4e17f5052e879743d3a17cd308cc86543cd1411984ae82fcc2c363a490aee8310c9bc1561984ae87cccd4321f8311e99d062d43344190b9187a6c2fe60bf3210cce924129e16ed360cc5934dc414c198b2693782e8331643052193d249bc144198f619a924123d581984008257415e65de90eae9f7a4e7d21d7d0abe8314c14b61e5b04058782c2cd61d6b0bda8290c3a821ed4b9f4c5c8c2b360a0b0b2d8f322fbd323a91fff577a612ba6d6929b482b4c4dde25ef24f49e7a62bba3b3f1bb78586a93d3080104ae8cb64117a0c43055e8294c18b60a5b0b2d8796c2fe6080b05058782c17e61e4b041585cac11d615eb055582eac10d6159b0eb58e9243a9a1723131085ed414e61fb3069085a043fb209410f569dda4753e0885129b5dda63c527b69129b87a2447dd7b698f14830142b121f05069487a92a6d3095d0b198bebc2fe6161b2f285b5a612ba155b12e482d6aaad31e150af285f94cf1250c90ee28271482d20b36a8b4c9c0454620a28a0b4c200412ba17833a3487504197a6d490f35825ac2ad617f304058282c2c36155b0b358566c2bba1ed50b918290ced117469b2d48210c14864ba933d485c8c3d36099b0acd85fcc10160a0b0aad85e6c2cb616330eb185f8c3f2567a984ae875f415865ba98bda8c0742c654ba984ae94ac42bba16330b0d85fcc3d360b9b062d85c8c3ac65a28b2d4c2574ad927ea90b618e2bc146a1f830bda8577472e21e6abf54c20041252095d0b269a8a43aba1f83045e8310cdc525b490600934a42c661d5b0bad8202c3c161d8b061582cac2d361e2b041c82f0c2e721fb9053c8e8e42aa209e905d887cec11760abb0b6d8276c2fb60a7b0bfd8281c3d4e1e690ea78d3443cba16ed052785a3c19720ba505dc534a63f660a730fc982a3c18b616ed0bf989c0411d615eb0eed8753410f61ead0584828a2dc531e6b0eb585fcc3c16155b0f2d858ccb4531fb30fc95a8a612ba78290bda879ac3ad617f30f058586c2ab61e5b0aee855f41586442992a487e4af053080104ae830d41a421d7d0aee8586c3c36091b0bf98202c1416092b0f3587c6ca4920c2b059585a6c2c560b5b0f208550410725ec9196985ce414f2155105d887cec157616db0bed8771c2fce1ea70f2e85bb43c9e0a4f1c0857b263e720bc304dc82b4c128556c984ae85c8c3d36099b0acd85fcc10160a0b0b0d8556c2f36156b0b2d85ed4f19215dd0bbe87e4c1166) (ReplayFast.packedGroup 6 0x46d505f685fb43fda081d046b8a8842c8220810eed85a9c75822581045f856dc11aa7ca4b95ac33fc8da952b58fcf90712c56b6cb505149f2d610f65cb58eed95592d96b09290584908d4fa6a1613067f820dc2c665d650f99826fc3c9a3bd12b9a879a412320d191d0f8f0442cb957358f14825a4e2421df105f882ea418ee099f063f85a642d8a66a4be9ad7d94175e1633241287ccc148616430ee29a8d4c26a1e7b0eed9c4d6195e2d011fdb584d612526e3505c487e24eac96e3584948347c173e156f0ef887934134a2f770f345a8d62bb61ddb28ea82e7c3c9a3230a11ac58a42f761fbb043d85b6c13b61ddb056d829ec2fce0b7b0b539069493aa4035046b9ef52806b09290b198290c195e15af05c487e243c9a3eaf0f345ef5610021e29049485fb43fda1f9f0adb85ab417121f890f34829042c8216813152834841a62091105268c65293ab16130f375c75618261e6ea8eac334c3cf60847040b85ccc12520b890472879a42dd20854a36ac32d483897ad58f14825743ffe17932aaa82fb42fda1fed040e8235c14fe1ed3206a859f42afa177d267285c8c14521e9b058485fcc2bd616aca06ac25742bba161b048d885042fe60a0b0adf824ac3cd6176b0f8d858acb44a2a21064f972943e72173912c082ae4504215b6aaaad2d94cfca1d850689858cc3e667c55212a975942c860b370ad7825349bc16e5586698211c2d4e0817042a8d94418b97a558400825742afa177d35cc85ed43a820a74a12ac7ffc3f5d7c55840082574db2a0a7b0b3d879ec2af616db04ed8776c107617bb0f8b8576c824a0a170b14859f42bba161b048d85fcc14161e6b066582e5c6b4a7c150b408288490ca0a410b6285fc4115d6d9585cb956529b2b162936b2828a2ab2b095d3d4a8e3c4e32a157d0bbe9ae64bdc9719584ae857742c361e1b0bf98202c3cd61e9b0b4d97b942e460a3505e15ea561002095d288a952542c524ce5270a859f42d0215dd0b0d85fcc3cd6330eaa4ac55748e2a0a290bdd87eec18f64ce50b6d8276c10761ddd056d8239c17ce0a410ba995c563fe217f10ef151c561626092904ae857742c360d2d0bf987a6c2e460cc3228a824641a323a1f2a8ac5b6cca2b0ca7062e5145612521e6904a4857c43b7625ff05205445610020a210b40938542c525c1505145385612ba17bb267285b6c2cfa17e70b8b85774e2ca161b0b0a85fcc3cd67c1590f098622b82b1e290494825743b121e6904b4877c417e20b130aee8586c123617f3050587eac199635a505d4859944602208f044f59f9612ba5f650b3e855f42efa41250b919ae643bb60cbb0f3d85a9cd1ca4ce50b14828a4edca49e5052087e2414ae4ee4a4f2c24a42c8215f10f3482e2414ae3c4eaf72c7ffc2dae4ee590f0829d2edcb09290fff9cb94148215f132b2879a41712085eb972c24a417421d890fc4879a43e6e0ae904d8533962aba17bb063d85b6c107615a705f39b892d1cb155d056d87f6c2db6083b04f385e9cdc495f6584ae857742c361e1b0bf98202c3d36085b0b9187ecc2e254b6584ae8242cf6720d0b0abe8b0cafacb0b892b52575961a262fe6b6b2c24a410924ea4bab2d5a941481556585268a202cacb09290b14828a42be21e69068c83172e2cb161b048d85fcc14161fab0f4d8332c2e460cc329325599612ba155b05ad85fcc14161e9b048d8f93c2e4552658f14824a419a616331ad287ccc3d6617330b8a831942cca177305d4826747bb5486584008257419a615dd0b0d8786c123617f304058282c17161fab0f4d87dac2d360ccb05b582d6c2e4635a50b1987acc14860cc3315285c543e661d750b988319414ca1733069085dcc17860b1d0606506962a9a2880bf52c779c824a17030fa953a96148217892b52c57c43cd166a58f148229446021e6305c2859942e0a0af105d458a962ea20b5105e15f2962e220af4ae52c2004894a16750f208550415ea48a4a252c20042e8208c1046a922961286172504dc5429610020b61053a859d4101a1741069853c96158a16250fe283094964a1e6f24128584c3f3d4b2584ae855f42e461e9b0acd85fcc1416155b0b2d98ce4142617e3052987e7c58320d1eb492c27143b8a1777168082ddac24b08490520504962aba0ba70ef39b8962e7a1f530ade85d4aac4b0ca73312c5cf42db615a6bd12c2274f8495a258571820242ea6162905f3820ec18f542258b6d85eeaf84b3e1f049482274454a08490bc48c6bc3cd144258589826b2f04b1f610acc87d22d04b093504d652096f18a0ad33f6254096126a17b4b012daf14f18a2479062d8596c2fe60a0b0af58566c2e460a730fd987ab2d78b095d0eae9f7a4148608b30b598294c14b6165b0f2d8202c14161e0b0b3587bac2b361d6b04e685c8c3daa1d7d0bda507162d5e5ec4bf62de7a412b95ec585cb9bb16135e68c4a762c257417e60c0b048585fcc14160d0b062d82d6c163678c90aee58b1612ba0bf306059ece42fe60a0b0abe82b0c18b60b5b22145e316dad25368ac62c2d6c2c6568c59a528200412ba43390f3782bccfb727e450aad8756c16b617f304058282c3cd616eb0f4d82e6c18b61deb06058246c2e4640050400825743aba6c450ebe855f42f6a1f930ea0822cc3ac608cd0b408788413597e4584ae9f0143aba7c4504ae989142afa0ac30b19822cc3f260c5b0bf982fcc84896245bd9c9091643c20b36be22db1143a9e6984b622c20043c52095d0ee29f7a45f5e21692c0c87acc15a608b30b2185fcc571e0a530fa585cac13561723052d8796c3afa0b7d0abe8202c3c161fcb0555875ac2f6a1d410b4087d643c4231cf154f8301415e21e450b3282ea2d30b080104ae95214920a0a1304e29f7a45f5e216906299606415a617f30f2d8ae3c2e5609ab0f0585c8c100a1d6b0ebe82df42c8a17b50f10875042d015485840089f843d866b990b9187a6c1336159b0bf98202c14160a2b069585c6c1136179b0b2d98c142c8616330bf1824d42f6a0cfd0ea08b27ac60b095d0b9c994141166))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6e55312e822fc8cba0c5304219b6328cbb0c5b0b2d85fcc1416161b0acd9ea742e45625d84a687bd4a8ba15b6ae2ec595c3eee0adf37ce9b952a8bb17b30ed18294c18b6165b0f2d85fcc14161e0b05f98586c2b361d6b244e5be76c53a729d05295de763c861d6eabcec55dc8da9679d8fff87c3c3dbe0bff0f7f82cfc7e6a158d395a857e43bf209ef284e831da9b3b6e550bc185ecc3b460a530f2d8782c3ad617b4a4cec20043dd20911062885e4414821fb705108d6942d021f3104a085504465d7a9d84ae8210c2bba1d7d17925ca763b46529d8bc185ecac53b0c5b0b2d8796c2fe60a0b0f0582fcc2c360bcb04358566c3ad6399f244ec5c8c43c24788a84ec5e443dd1609d84ae8586c2ab608db1fd4857729e3b0c5b0b2d85fcc14161f4b04358d6942e296b1d8b2887ba2963b09290ab8857c43be20bf10574909541002095d311693074f83a1dc530f68d294dc3a781d062a859543bbe0a633f0ec294c60e215ccb70ec25743ffe08a3055185b4c3f7e0a53052d8202c3dd61feb0ae68273411ea0d1cbe0ec5a7c153e171f3c0e530761002095d062c829646b5e15cebc0ed09b4905a78ed062682934efda0a150ee282c7c16ee0c9f062b9bb12efdb095d3376987b4f3da45ed0efc85cdc136e1eb7053185d5414a60c5b0f2d85fcc3c16161b0eb5940942bb945ed8abb90712f3db1e290f128349416be0b1f05318ff7ac3db1e2905f687fb42b7e0c9f05318294c60e209ccb376c78a4e5da0bed0ff6856fc95db0cd5182c5cbb610021e2932769d3b418e216710f5485804c04974edaf628595cacd964ed8efc8210c3d6d78ed9ae88b2dc3cba28813d128215414820ca705538776c7e6a16db04ed8251c2e8e0ba7067387b9c41020a290bfd8581c2b0e1f470ee385f9c140e1ec70f0b82e8410c2562d30b69b9b4d2db08d70efb856fc791e15b6b0b6c2854138a69250acf94ad2dcdb466d0b2b87ddcacdb08b71e4782d7a8cdb155d1278984b42aee1ddd26968764c1172702ca136c20043c52095d0ac68d744596e1e5d14409c48410aa0a41065382a9c3d4e1ddb06328fcd42db609db0bed8251c2e8e0ba706338599c19ce1ee71040828a414f617fb0b038561c3b8e17e70f0b82aec161208490fd082e8410c272ad3696827142c263ef7062d85fcc135615eb0b0d829143c8a15dd0692829c411fa44250ff6893c4a95972ad8aae87cf42e7a562d05118d0443dca15930fe197ac2a95b44ad04268325a895b1e2904ae9b4b4138a16131f7b8316c2cb617f3050587d2c2e5609ab0af58586c2ab6086b05d4829143c8a15dd0402823f42b5a0be90b8e88c042c656d2d84269cb929a5b155d1f088334c19721d79057282a342e660b7515448750c2fe9612d8aae8334c2e7a15e31a0885ccc2f06307eab16c557419a61e7504ba98f343b7a0835045c910b41971622d8f8787b7c17fe0d2f059f9e0b42b1a542db8908213418ed442d857297ce2f05b72b50efc831dc905b164d38905c0b6af9a1d4f37e697f345eee5c70afe6d43343cdd6fcd8bc991b529f9b3ccf0b028f43aaf9b09290bd491d346ba22cb7042a8fcd43a9e4ecd236a58f362aba1e7504ba876f42e7a3411057e92732ab9b0cd30b538205c54a20c5cace6df7a4904969cd844187d4a939b1f890fd0823e43dc961cd856d856ec14821f89322687b929d9b155d0669858a4145215f10ef882fc414821e5d144087e24194e1ddb0b6d82eec19ce1de72092829ec2c0e15870fa99293415fa644d0f1987b92a19b474d14408776c1376087b21a6858a4b71a1e8123c8834228e9b09290b74882d2b69b7c4d043d8339c3bce1629254685d4a869b155d06698576c10f60ce70ef390494148216290ba9877743b665714a4a6c24a4dc9a1ddb043d828a412320d1923265b936125208470b53821543e320c5ca326c2154148e083b04d383172949b155d212685d4c3bba1de2a126d0494f89b1ddb372a571362e466b993d9c8f13ca89b21e110a9591362c520a2936b291454e09a0ba1047c5c1363f420948a826c24a43d3a0a4d0b2e8329c2d4e16db0eed8771c10f6168d0f0c828a2b71b09290b14832142ea609e70b6d90e3615b60a7b1e67879a2db1b0be327929599418de5c8cb2c6c329c7581458d849485e1c3f0e08470b6d8276c3bb60adb053d8239c10f61de70b14828a42ea657150520876243cd21df12546c2fc43bc5728d851485eec2db60d0705438d2e2b91b1e2904ae87ffc8cea0a9504ca859bcda1a1ded05f685fb43fda08d70fe7829fc54021df30bf38205c142e0cff0b6d8776c107616130bdd855ec3f3e7d0d0b76911d42b7d7d0d8b149a7d414516d0da5b285ebc2aba1fff3706879642ab20c2f0ef98b004165e1fe70b098276c159e16870ba25b8361252095d28fa909543be62c010bf38205c142e16db0eed820ec2f760c070aed855ec2c520a290ab89a7d4f3ea0a5f041b8344cbaca0b130b19826fc2bba161b048d85fcc14160cab0fd58332c2f0608b30f598590c13de43f504cf8f33c3be21e68a1fac5b14110a17050eac82e142f72171504288d69418ed79f58b098304c93e969f5b8fa824a293eb713524125c7d6faca2080a8fac7ffce1ea1faf04ae877cc580216ed0bce820dc18fe62f50aee97d94411e0d13063b9d0642c6562f58400825742afa177d3d2a85c8cd73217b50b408f13c2eaa0a21063b89494137d70f58bc98584c1826095d0fff85774904a161b0bf987a6c2e461fb30b198590c3f5e2c010bce85f9c3fce08170b6d8276c3bb61f3b0b438576c195e3fb705cb905d4198a3caf273a830e45c6e1f2ea0bac7e2417120a4114db85cba9ceb0cc51e5785e8417620b36a33ac59bc90ea17af3c3a878a412ba1fff05f685fb43fda08d7053f85bb413da15bf395a911d642822170bc3ac7ffc3f5e09ed236a521d62f5e1d4f3d6a909543c52095d38ea857742c361e1b048d82c6c2fe6080b05058342c17160cab0fd5879ac2ed61e9b0ef585a6c1996090b0b918330c3f6662b5395a8584ca56a) (ReplayFast.packedGroup 6 0x1fbf2ac185c142d561eab05058342c103609eb04e6857342eaa0d1ca071c87847fd97f6384948334c2b4e1da705d385e9c9f8616db04ed8776c107617bb0f7d8301c2f0e0ca704f38781c3b0e16e70ffd87f6c2c520a290af8877c42dd20ae905209a1f418ba6e55042a87e2417420b732f88856cc141a49cd045c85b642f716a6384008257418aa0a550b2f85f7cf9066b7d0ecf5b18e4ede1632a631c78a419560aab0f5585fcc10160d0b05f98556c12d609eb3bd18add417da1fed0adf88e84139977a385af822dc8d062b0ea3d1c334c3f4a38b5062e5ae8e8e9a4482a5d1c5634c7464254a9d1c7d8c2e6563a3a3a69120c7e6a542d0b145b68e12520cd3315185ba43f4a16290bdd821ec2db61ddb0bf385a9c2e666ea3212a5fa8e18fa5ea38ede8234add47169d062e53a8e10021e2906388303c3e1e08010f14821c42ce20b770ee298092c5476c833811834b484aa4f232f9182fc42c5220b50bdd87eec2db609db041382dec3c8e0927047385d34ada15f238ab6859b418fd4f2385268d7443cba0855065385b6c2fce7cb50b14828a42be21df105f89308ceefa086105d09e48aea470cff0f36856faca4708370f3685d5af247155d37118293451021ddb04a385d1c824709750f3a876f410696e238f268a2043cba1ddb065382a9c128e174705d38339c2db609db0bfd8581c2b0e1dc70f0b958b298475cb510405d08e117208f8aa11c257411460ca304295e08e17fe0b6d0fdf5a08e3dbe0b6d05af5c08edb864254a811c2b6c104e0b27052082d341092086ca7e1c569c174e17a70b6d8776c107617bb0f3d87f6c9b2973c385ba82632a7870cd3043d933943bb61d731c685b70e2aba0cd3224185634f6861e810af8858a42f761fbb043d831ec2db609db0eed820ec3bf617fb0b038561c2b4e17e705bd8785c108e16a705f382154e8061733250187ba418ba173d05288564418a261fd1278822e42ec659031dd79720cf906160d05069480c2eca086f05cb82abc14de38b70f975ed0e19a6687d3aa1878ccd57a1f1322c696d3410aa1df105b98c33c2c517543ad419110cddfa164d065a9c50c85061df928a15c50e189a5b82a8a1d720cf9065583234188e84f50642833bc19190c2cda15cea321c5574144648431c78859f4d306173d32c18569c3b4e1f890b6d8276c14ce09e70b73961f28887155d051490df4cc4a17baa421c7fd4189a0a4d2dc19560c8d0615af3d4195e0cef07166d0bab55e0e71e25d8334c182884cb055b8385f885d8c2c521fbb04ed8791c124e17d504965760e9b0621e124c15360e5db6095cbac1c59b4113d55838b3687efacb070a413bbe82b6c2eca2beeb4c1c59b43fdd498384009860c2d0151838b3687cfac3073adb0b888976c1a6216991ad2827441196668384058762a8d07166d05af5ea0e2cda0bbead41c334c2e665cfd040b913f43bb62080a141c59b4136d7c838b368777ab907166d04fb5b20edbba42552c41877e4c90778832241cfcdc857978838b2682cdab10764030f40857c42c5217bb0fdd821ec18f616db04ed8776c10761dfb0bfd8581c2b0e15a70bf382dec3c2e08470b5382f9c10aa3f351dd79d00c3dd20a5106289640c14de4902ac81c22fc3c861f6ea481c557419a61733062e87ba47a6a0c51045c9280c2e7a160d05068d294a406176505cb9b7f294070b6311f085ecaa407155d0f72823e43ffa23ff0fa95b00e13fa08c4a601c7d8c2b0974038669878ccdca96403866990af42b1a687d37fe878ccd57a1f132da6877c42c527c4d043d5bff6dcfa167d21be82c242a9e0baf05cb829bccbfa20810eed8211c10aa17650b268d294dbfb15770f9787abc155e38b6b2fed13f4b9fa1f330437855dc155e41fd33be8767ac3fb33910aae507f6189a164d237e9bbf61092089d052095bf618ba3c11056d51bf6eefa0a21217e832bc2b5e38b729588c75cdd6142fd865785b14115d5cfd8669960f42e660bf10bf3908942c5144fd8669877c42c5217bb0fdd85b6c13b60d070bf38221c2c0a17330fb187a12eefb0a4111cc82522cefb080104ae8315414aa6b7d8bda9a3043cd66b9905398bce286fb0a290bdd821ec2db61ddb056d858ec2b0e08470b538290410aa0c5d0f9a8583414c23e550b1c87b92bcfb1f3513575b9f62aba0a230b9e8569c3b4e0ba70bd385b6c13b61ddb041d85eec14ce09e70b73879ec3fb61629051495594daca0a410fc4961f6172669ccb43ec55743bba6abd27ee82d8c9d7a08553ade85d4c99ca412504f3828a43bb616db0f3d87fec120e0b870b538245c18ba307f05068750c117261ccbaded88f447c217b313e68585c3c2e09170b6d8276c3bb60a7b057387eecfa1a723d0b1453af63f0e084704ed8776c3c2e1de711f08c1fad57b0cd30f19909343ae61573232650af62aba0cd331f08d744596e085505208fcd42c520a290ef882fc417421f8904248a2043cba1ddb065382a9c2bf60ba7067387b9c2db609db0bfd8581c2b0e0a072e9e87774824a1d7305c9574f62aba0cd30b9e8de442db23f770ad985ee43c6608b924e6857f49d99513d84f38779c17ce16db0eed820ec15b60cbb063d82904696209b0bd1ec302cf6720a0b04e196312e47b0a2936b282e4ac47b09e705f385b6c10760adb0573831ec14820a29042487e241725583d8aae8334c2e664fdd0bf38205c3bba16db0eed87d9c7eed4fdd866985ccc2fce1fe7040b85b6c13b61ddb0bdd85b9c2bb620812092828a4c24a0b92b6eec7ffc963a16290bdd87eec10f616db04ed8776c15b60b7b0f0b8211c10aa0c65256e828543f5e3f350ac682abc14de154f2d6ec2ebc3d5e579ca56ec553ccf3a42551f9a85634c9ba15f90efc87ba42e5e1791059b593761002095d246e8315414aa4d9ca46ec2574f2ba08a30b5187f4c10661dd7048785b4c14a60c5b052d8596c2fe6080b050582fcc3e960bab0fc587ba49aba1e43062685afa9abb16ef0bc8926743f6e1ea5278e5e5763c525c5d2bce85fb43fda08d70efb879fc3dd2)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc76ae15c79bcd8570af32b258553c2ada674b3ba58200412ba53cb062a829542cbe17df051f85ed43cd61d6b0bf98782c2ab61e5b05298314c979627af35cc52f2e3bf26c19055b54f2e959616570fbb82b7ceb961df9360c822daeb977acb22e59a32cd59545cb84948557cad961e69053d879ec2db61ddb0bdd858a43fe220810acf98a747ded56cba4a687c54c53a75d2bd65d374c88626acbb965824a295970baf21655cb2e3cd20a7b0b6d99632859709292c65820242c5217bb043d85b6c3bb60a7b37a5879a2b1975f4b30655a32eda22494d0eed85e94ab9960cb840091b542c024ea2afa5db06449e16f4baae6876949299774b850a82abcb5b9674b84ae87b7411460ca30be987f4c10661dd70487833742ba61f93062d8596c3cb617f305058782c17e61f4b054d87e2c2b361d6b3f259b0643f6d7e4b8efc8fd845c9e1723285282f0aac97080104ae855dcb7161edd04ee8228c19460aa30fe9820cc3bae1fbf3c1187e4c18b60a5b0f2d85fcc10161e0b05f987bac3ad6478b0fdb9e02c2d7e17550ae685ed42cea0d2104a085a028f171df92a268b93ab71769f30aa79782c13f215f90efc87f943d5e5f2338c5826dc3fde164d17528e7fa8b170a530629887fc3f46498b8ff18d0e2e317788324455462e14c60a53062d8296c3cb617f304058782c17e6172b04d58586c1556168b0eb5822142e0a0c052245820044aba16130aa085a043c4209210f225122e10020a010680823844ab9488b94408776c2bb609bb043d858a414521571238596c2c192e39ff0fcb51c2e90665981059b56c2e1002095d06848590482160a6305298316c14b61e5b0bf98202c3c160bf30fe582aac3ad61681044287d643d7a0d350bda5042e166e39ff0af75782e1002095d3df997c8c98160c55052a85f7c147e17b50f35875ac2fe61e0b0aad8796c14a637c506295302eb016780b1a529a5b48da9440bbe8693f32f017094d37105602e3c52095d2f6282fb42fda1fed046b879fc2b7e08bf10a085d5460b267f38aee824d45e497bf38b2b8597c15be682305af8f23c116e164d1440945a4416a1ddb0ab88576c10f679ed16e78d064906569f38494828543b8a09c50aa79bbcc163e66f30acf5bbce125272f3064f87e7ccde72d010eed879ec108e1e690fb294bcae5e71eaf217954bce10aa1da52ae650bcebe465ec4be79c55dc12ba4d7304518328c15460bff05799c3cc149a28810eed91e42e1e71fbf05268a2043bb61e6d0aed821ec128e174705d387b9c3f2616290514924cc18b60b093a1985fcc3f8215eb0f3a830d413594d7385268a2043bb615db043d8251c2e8e0ba70f73858a41452157123c8924cc2aba74330f40859042b8217f10fe08fedc7b6e1e753d1285cf4186a43d30f9e9e1cc49e2747334199d2cae8e764730579921cac8e709bf0fc6831daf0e767391a2a87a74afa5487384948334ce06677d31a528553cd16657d304f4834645eee67390592994542db61f470bf382dd4a09a6cb324d9966cc3aae1f1f0f5b946cc3cda31770f998a5bc2fdd59b38fc68325cad6549b38f9f87e34136d51b3ab5987c7c88661eb70f368294c9e3a331f18eb55ace3c521f8d0b9b879b454de0a631f7b82ea414b61e1d040587dd43dd61dccb659c7cdc3f1a0b9eba59c79bce06677d31a528553c916668b39de89a7d291670801049482574afa60d190f0c994542db61f470ee382dd42d1a0cc30b919ece43d36159b0bf98282c2c36171b0b2d857748a660a132c998314cca461680a299c5e7c3cda2b4eac99c284c3bb20cfca499c24a4f44a3bd10f349f4341a3209190ec48bddc2cba0a41065382a9c2b821fc11dd885b6c13b637b70f3a8764c3d8e1df5147883434743d74338aae8290410c24122a219c7cfc14c61f1eac19c2714195d68338579879ba9067438d04945c0ce1002095d062a859543bbe171f0531879b4fc3977d3ba91987b2afa709290f34829ec2cf616db04ed85aec3b760d090f408252287a71edf05af82bcc3cda79eca6e9dde742abd75d386298fbdc17c6159f0f2182e243ade09a539465c74e125217a904b49b68c11e60cf30579830543c2a0d15058a92e8c84aa1e6f35d19fd8c694a5b5328699734c3bae4a52ae69c20043c524a530bf087f842b521da90b198556c2fe60b8b05988e6e2a1a70801064082a04121e3e2105bb8556c16b617f30505832ac12365d52ada9c77c42c5217bb043d9054c2db61ddb0bf391c4abaa7092904ae855746e3e383f0ed185af42bba167d0b9e9054c2c5215f10b749a1f282a717bb0fdd821ec18f616db04ed8776c107617e70f0b85a9c17ce4b12a529dd44c2c5217bb0fdd821ec18f616db04ed8776c107617e70f0b85a9c17ce4b130ed191c4c14de0cd33fc985d8c67597f93bb4982ebca32608af33c982abc56e967938400825742ab60b5b0bf98282c3cd60c0b36c98315414aa7c830bda5b64e10021daf0b3685bc4731e1681059b834d4129a17b50baa856baa327080104ae8316414b216cf04679b18c16097693840082574e5264893062c85b3c119e6c6304425ca4e3c520bed0bf687fb42b7e23a12609827342cfa09350b75933942fe60be30af582ab29127080104ae9bc4c18aa0a550b2f9f20cb7516f138557858cc3b5e166d1cc79e20a8e270cd30ad287d8ce8061732a589c557419a661fd0ba985cf48f4623e129e18c1fc2e6575138f14824a412ba155d0ab8857c43be20bf10b7482ba4d0fa173d0b3e9304ca5c647e3069285b3c2cbe0b1f05af91a0cb8261da304b1987f42bba513d1047822dab82717050b269318a98271e2904ae82fb42fda1fed05e785f7c16fe15bf11d0885042bba0cd50f6685bac2fe60bf30af588b045b0215b6a3f1d4b8c2c66155b05ad85fcc14160cab060587cac123679e330f18768c6f221ddb048b94a74dca979e3846785c7c113e75831cc7859342e6d61e3840082574110a1705062c8da7c3b0a6a630aee82d643d7a16810ed7859b41a6a6b7ca971c25743ffe08a3055185a8c2d3e) (ReplayFast.packedGroup 6 0x43db040085bb43b5e175537cd517ee12ba0cd32ced8e9243cde1ff306058242cf106082504058282c1a163f9f0418832bc19b60b5b058d82ec43e7608bb0b6d8276c2a8e1f470ee38569c3c2e0b751c3f85ccc3e6616331c40855742cfa0913056185cf43ce61d4305b182c7460fe673906468d3a411da0861045a56deed2f659db1d24879bc17e6090b3c41877cc2fe60d0b25ed879ac163639ff0576876bc2eaa4ddab4bdc2574151e0843393d879bcb8b67bdb0ed785d542f6a09350aee8586c123617f305058316c16b6246eb93dc5e4ccd75527bbddd87cf43eaa16750f35875acbbb617f30f05879bc17e61f4b05a5877cccb760ac90b649fd6c96b61daf045782bb4144a0ae31bc88776cf1062880bdddda6ec3cd61d6b2eed85fcc3c161e6f05f987d2c16961df332dd9d6ee15925d5b0b64596ee151e1625335d92f6cbc3569bb8400825742cea0a75046a824d4540615dcaf5dc55dc98761661235d8210cf57566bbbc41937828d770aaf274d5eaee155e595b38cd8e924166e1d770bcb85abc2f5e166f06378753c135e0a8f042c97cec92760ac52f1d8790cf1064de11fcf85e4c58026ec4af9dc200412ba1f7305798add43cde1d5b05ad827b42c4a080b0505877ac19d6091b0aee859f4126a17b50baa823543b5e1d4d32ed9e1ac3c42586aa49dc2004b4761681046a85ed4dc765e3b8f218bcdadc7709352412879bc2c4a7c3b0f219e20c8d415a3b8400834842f6a17552c0c879bc2c4a7c3b8f219e20c5e6e4860a61dc2004155e719b274d859d414ea08d51b315a0ee12ba1e6b0ab5875ac2fe60a0b0f058586c2b361e5b0aee8aea42e4567db8ee587eac733d7bdb8b769426c2be651daa5edc593410625cdaa9edc77e43ec25a6aa1edc59346762221eaeedd3a6c142a5c5aa6edc5ed412ba09351c405976e100208e1124d85a02b3b73a4904219de6a93b716ed308d5c76e4b8a1f3aa8edc5574580217e7040b8285c2db61ddb041d85eec3c4e1f670abd858a43a9e7d6b0404879543aaa1fdd04f1830b2b9b70929056d87b6c2bb616db04ed8776c3e760bc70f3d8331c3b620b750bc88e1fca9d57f5b8baa859d43cd61d6b0bf98782c17e61f4b05a59f56ab6b70ac90b6492d6e10021e2905b887dc44f51435b8bb1824b2fab7755b05645756e10021e2905448faa2eab708010f1485b242ee22e5313d45656e10021df938cd88784ecb64e9b262d859d414ea08d5272dc7c842d01765b858a8add42ab61f5b0bf98342c17161e6b056587cc414ea08910b8888242b8b74a9b04ae5b16e189a1ef6a62dd7e6c6b4a1f4b20dc8332a88b70c4d0bc75e16e162a2b750aad82d6c2fe60a0b05c58302c43c21730afcddfc6c2e616f9baa4d834842f69779b84ae82fcc1816090b0bf98282c1a160c5b05ad82c6c18a6749b0aee5f66edb365d9b8fc19e8f2db373a493ccd5366e3cd66b990bf99966e2c36155b30a85e66e10021675053a85b5444e9719b85218302c9b067b39050582b0cb1896e9baff587d4a9d37095d0f359ae642fe6161b0aad8210c14864e88a54dc79ac3ad617f30f058586c2ab61e5b06298c124e93717e317f35526e1002458b28c58316c2de236f0b44ddc74ca655489b8b1a8ae02e1370851258d5426ee3a66c2ab04dc290c9ad61632bf8dc2e2c3f160c4b0bf98282c1a16161b0ab58766ced715b1b84289ac6e3e764b1b8418876c2e637095d26dc9ae642e460a750acd85df451694d1b84ae82f14b23615dd0abe82b0c8235591b84ae87574117a0bc30fd98214ac2377d6b0b145046e2c6608b304295786e19c2761ab70dcb6442baa2d38bb0dc7b841481561b8626916ace835461b8626916acd4355a1b8b268a202d437089d0b2e8329c2d4e16db0eed85f9c3bce6c1b8fa99406c11a5741b9d608a204194e1ddb0b6d8779c2fce1f532ff58234aa037155d06698224c15267aaaaff5c557419a608e30bb185cf43e261732a3f5c5574174e1de70fa98234c15262920a9f5c5d8c2e6563eb854492aaa87d70cd30fd28a892bbd70b1b1b19937ae1a1675eb84858e922abd732032135833c42d9179eb866987974194e0aa70b6d8276c2fce1e170b9987e942ec64a031bc85dbae109a0b36ab75c7814100966eb84948334c3cd20d090abd820ec142e17330bb1830b285d709290f3d8241c3cd20ce50be8833e2a9d72fef0672879a289d7084338b55e3ae19a61e7b0abd8776c10763791050b94e8a81d70c4d0ad75fdae3d3a1fd111528cc843b1216290b268597449721ea7052085f6c2b820abb0ad858dae189a1eb6a1b5c59347f3d7d6b84949b44417e21e68a6b5c312c75b60d0b05618766c2e45796b8bfc82cdab2d728810eed925ae10f657aab8b5c25743e960ccb0bf98282c3d36091b34a8539ae2b321748bb35c5a9c4599566b85138349c2e9a1e2cbd35c7a8411315a6b853b949ac84d61e1521d5549ae3e9216150664509ae12961d4b05a585fcc14161e0b0b0d8566c3ad676b8bc35da394d0d5586b85f1826b2d0d709292092933943bb60a290b14879ec17e21ff127d5c79a43b120a40abd5c58a417e24790a3d5d36aca7557bab8fff826b42d5a08730f8e5ceae18266824a9d5c875c446255aaa1d5c2c5456ea155b198c8ebfa9b5716e10af082902ab570ba70ef3926aa8b57223105d35e6aeb3020a7aacd5c2b8413c20a40a4d5c55749d567ea50469825d42aea17fd063e85cf29d57260b0aae5daae12ba0c5305298304c6c297aab8b9e82d8c2e656aab86788c27a955708f10b405caae2b322289056458aae1252589114408776c2bb609bb043d87b9c2c520a2923c89c4ac12520cd32866971c42f123ccf05c4834641a12165d0ae082a9c13b609873995878cc3b6661fd05c95ccaecc220864a995c24a4f9e65c2b0ac68a2043bb615db043d82c1c3d0e0a29291582bccd456429130955c4ae10aa2f771af7584aefa025f23049482134176e1fb7055b8325c146e09371de89102c3cd16a2b8494824646261722b8bc687adaa457178d0426826fcf016))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9df04df82cbcd06e7ca72f93530de19a61df30f79857cc165e17ff1fcf85ccad06f70370f37520ded3ae7196b81bc77ccfaad50378fc8876c43e7608bb055d85b6c13b617db0b0387b1c3d4e08f911da82c3414b94bd7849482b6c2bb616db0eed87cec2d8e0ca70f3d9d75e96ae1e68aaebc78a488ae6856a2ebc23c415aa56d734ebc7a6441921f4b066585fcc1416094b0f3585bac2fd60c0b3d2b55b5e2d92719704a582d2c2fe61e0b0b0d875ac18ea095d0aae824d42bba1f3d062190d5c14820adb0aed87f6c2db61ddb041d87cec2c8e16c7065387fec2f4e1fd525ab9ad5c3dde096f045c85cf43f8642eab5abc21446b214b578fc888ed43b62170d052e50d5ea24e155cbeabc753c10026a57054c87a6441921f4b04658332c2fe6080b05058252c3cd616eb0bf5877ac14360c0b3d2b85a04f14e2e710ea49e49af4af08f114d983322d4af08010f14859bc862e7197342b8de2c129617f305f98586c2d020a89222bcdbcc1a52164317c45a15e10021e2904ae88e2c914e16810544834d41592094b0aa582d2c2fe6080b0f0587d2c14560d2b04c587b2c3ad617390b48831d419aa15dd187085764794a28ef0f5985acc12ca33b505d45c65e10021e2904ae8300411e20ad50b648b8e41296154b0ea582d2c2fe6080b05058782c2b161f4b0515834ac2c36170b04c582eac3dd6086b0eb5831d4c62e1739398b85774ce2e0ba90f4882594198217150b5e82d643d4a09b30ee659c5e3c520d290b68898fc123a16630ee65cc5e12ba1d7d1a9258c5ec22e095ca18bc25743e5e49e70b979045c11e20ad50b648252c169617f30f058586c3ad60c75308bc24d46d814117b4f387a0417221ec10b60827046f16080104ae8557412961d4b05a585fcc14161e0b05f98586c10d61d6b0b40820c43b621f3b045d82aec2db609db0bed877ec2ff616070ad385f9c110e1ec70623822e41a6a0c75066a857742cfa173d31f382254104a30f6b1f3c334ccbce17150632833e410aa0823147885ccacbcf0b250b92822bc19c61584b4f3dcd9c100149e7842896b9cdace378b04008252c2fe60bf30b40820c414421db105208cc043e755ae784ae8557419a61641047882b542d92094b05a585fcc3c1608310b0d875ac3b620c750f9d822ec186a16db04ed8771c2b4e17e70f2387b1c126a15dd0f9e85cf43faa34112ec385ccad6cf080136b39cd9e6f16094b0bf982fcc2d020a2119925b59e1382378b0400825742aba094b05a585fcc3c160bf30b0d875ac2d0208310ed887cec117616db04ed8569c3d8e0d3539d3831d2b4cf080104ae855743a9e166f0b9787cbc10a22f3f0bd88776c3e7608bb0aed878ec17760ba70b6d8276c793e16070f63823b4471648a72ed385a0415120d35056482d2c3c161d6b063a82d54e74f0cd50aee859f42e7a0b430bfa5769e12ba155d0b20823c415aa0a410b648774416961e0b0eb5831d4126a15dd0f9e85cf42c725e7d0fe182be419ca17650b2451a9e10621db1065d82aec3bb617db045387a9ce18e1e5cbe53c32ec3bb608a72ea4834b42bd954a78bf38abfc2db6227ebc53c76343c6a0a74b453c5a04914f0bf3060585fcc1416094b06659051abe4f17b105d893c9e17a2325ebb93c56bc2f1a34a5310351c9e11da29a0bd93c20043c520b1515ba8556c16b61f5b0bf98282c1a16094b060582b2c2d926bc705645149e11da1e5cbc93c34d4f7560ccd063a5249e14823301049d5449e2cb21e5904ac87d3c2e9e08512b139cb1c14f5562784949c26c3e7608bb0b6d8276c2c0e0a070adc87c54174a22af0bbc5709e10021e2937e38294c18b6095b101c85fcc1a1608f10bb882fcc3e96174b0b4082ea441923d4cb7e3c20043c5208631554885a463b2374914349af1e11e2177113d45cf1e3b1a51c7332358f1ebab60ac8a1e3c2b6c2bb632310b6d8776c3e761d7b0b6387c9c194e1e7b040b8b004c18e70c6a8e3c7634e6e161c7bd639071e18b6095b101c85fcc1a160bf30fa585d2cbab62068bd63c294c18a60c131c148aaa2e58f16db358d54b1e8e8e6d8705298d07c3f4616331a1f9d31e16b61f5b0bf98282c1a16094b060582b2cb6b570c78af68227414b960c7852e824a43d3a1e690fc8876c4432a170d0be688ed28e8f0c5b04ad8edbc2fe60d0b054c82fcc2e96397ea1a3c78a412ba173904a1898fc51de3ca50eae8b0a414323c3eaca3c556c52e2609ca4a3c55ec77a2083b050b8b002828f20c91bc55f91e12520cd30f3d85a9c63420c1d0fce5991e14a617a3043196732b48f2bd10ee35a91ed88e4246a523db11c44897247847c832542df16247b0a89ece2848f30d705c55f11e3f320a8eae23caf442c0d6c4784ae85c8c158636c0aa23c2d6c3eb60a0b06858302c15964f86a423c7cc49f0e1730a823c246c16360a0b06858332c12164f878400878a43e220b111eeb51e1e10021e29048d82c6c14160d0b06658242c870f0ba91d9085a02bb0f17430bfa5b61e2c36091b058d85fcc14160d0b04a58332c12165b5aa4c3c7cc42e621f1105888ef5a830f155d06698238c2ec6372ca743c334c11a61f530bb18e2d28d0f155d04f38579c2db609db04138569c124e174d0b9e8238cd90f15d506165321e19a609f30b7985ccac90f17f5344385b1c4b8a2c00b443c7974722217f4b843c20042d920ac925ad82c845ade1f4ab783ce8142e914f0785e287db445b157078f1487da43ad21eccbd83c78a43e9608cb0bf98202c1716094b0ec585cc4dc0e0ac8b683cc8c48f554d078400878a42e621f310b88822447bad59078f148dc8452221f30b883c7ffc2d9e165f3b038337afc0f1eaf0aa79381adc0f17e904e85381e84aa760785d79881aac0f5e1b3303c576c3bb65a1abd03c5eec2af649dab503c25742dda15bf10a099fcac40f5ebb0f7c827e42bf21df9048a834543bca1fe5050a893c42aee1d77055785e5c2d5e17af0b37831bc3a9e09af0b9787cbc10b2527b0b3096dec172a089522fd82a3c2c4a0c250f37822bcb8b6) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1e8b04a5879aca4d60ac920a385dc4102a0ccb05489c47aae3f1d77288f59c7e3cd61d6b0bf98782c3e960b4b20a35cc7e57165deaa98fc276c2bcd631f8bfd8581ce8457d1f95448550c2fe96d1f8ec69366cf14d751f8b998200c6821651f8f858222c2fe6080b04a58232c828d711f85058ebcaa23f1d4f3b9385dd41252155d0669876bcf64e68372f938df7c86d61f3b045d832ec157616db04ed8776c2fb60adb0add829ec3bf617fb0b038341c150e15870aa38771c2b4e1fa70b8b87aec16f61e470f638785c3bce0c4737b7907bc1482325f2f77820c4e3de1f150bb283394d4821e6910ca87f0477d215b30aa185d0c2e7a08b9281b88ffc88dd71efbfb7829243d3a3808a0f7c2004144268a6af77c7a04172258ef23779fdbc74aa0a48a377c24a42aba0cd30fb2823943cd20a490b998865418121fc105028efa42b6615430b9e85a4cd8060b52ac77c24a43c927f6f3740943be125217a9190a87b92fedf085521378d3a2dedf08010aae8334c112a169504128254c3ca6155320b79229c2d020a2105208c97c3c9209391a7487ba414ba1fc10b4e88ed477d217330586824342a860c030b9e505be10626e6f380782902dcdf0cd30f4082e443c9234e90f74829743f82169d11da85ccc161a27b11fe7509be125216e910ca571be2c827faeb637c5e54580271db0ed8551be3faa1fbd05fa511be3ffa0b52bc37c24643cd1586f8fc889542d0df161b048d85fcc1416094b06658fb62ff5f0cb531d782c5456ea155b05ad87d6c2fe60a0b06858252c18160acb3add54ebe1062688eb1d7de0bc2f2a0c950aca85fe43ff2478f0bba910bc9a5e1daf057687974194e0aa70b5387a9c2db609db0eed85f6c15b61dc705b38249c1a760abb3a579cabc2d5e58aeb957c55743caa15550eaa824fc3fba0c2d0bb18d1d2e95f092906088284417020be10ad8562be2aba0cd33b97854f42b061d8305998783c14820bd1311782a32ee5f092906698288cda5e0c1d0b0e85fdc105e0d33052082f442d1a0c8d0f9a8308ada5f1d773a97534be906e3b2aba97c2bb475820ca70b5387a9c2db61ddb0bed82b6c14f61dc705b38779c157644910ea79d8be1252561b052082f44d85e622f0f4687a742d3a79eb0f34588be10c21da11a74970be3f2215b0b617c557419a60a23057e9343c8249442fb0e3879baf05f72cf054a877cc3de615f3356785dd4bf9e61c704ef57f3e12520cd339e794f3c18220a110b348575c3fae1db138ed85ccae79f61c70b9f54f3ea59e7dcf30e382bfafb9f6dcf30e38223adb9f61c704948334c165e17ff261b85ccc2fce1fe7040b8285c2db609db0eed820ec3e760afb0aed855ec14820bd104d0876c43f223c54b567dee3cc38e09beb967c31bcc59d52cfb0e3877fac59f092926a78310418220a110f08829a42cd21fd70ed887cec11760abb0b6d8276c2fb61dc70bf38791c3d8e1ea723a785dd4f69e61c7061b51d3ef71e0b56bda7c5dd419a61e5d057687d5c906e08571c3f85ccc17ea40f70afa5353eb89e20c90fa585fcc18b6478f0bba9a75c2d5e1d7704d79f93cf58e1e6ebf27c557419a617af2d2787a8c134617dd051e9943c10fd5a4f8ea79293ad49f0ae304c25293e3b5e724f85769f52475827f77247b9dedab89f1d7704948334caf1e0c1d0b0e820bc187e0a5d065387a9c2db617db056d8771c15760a4105e882ec43b420c8cabc7c5abcb71e478f8ad79ee3e2f1a7e06adc7c55742eea6f0f0f2a855543aaa1d3f0fee9363c866e173ea6c7c288ced1e0bdf05768eb0451020aa70eed8276c1a4e1ec704b3830b42bea09f50bb193a3e10a21f42bb47c257411e20ad538cb85b2417de094b05a5820c42fe61e0b0b0d875ac18ea09350aee8310c75a2648f8ed8822ec13b61ec70afa5a23e3cba28812d239dcdc3bb60c8d05dd87a746bd96f0faa87824bc2f02470f22eb8773a8e1f09293a8782bb43cba28811de887a9c3bb617db069d82aec17c23598a687c25cc1845750fa19b82cbaaa1f166f30875943e14460aed0f2e85a9c3bb616670ef38220c3aa5610fa1fb87ee41062660f353b9583cb46e5fb6ab07dc0dc3b5d660faf938df7c86d62f3f0f9d822ec3cba1ddb0b6d8276c2bb609bb04a38229c174e0a7b0bfd82dec3c2e0a4131fb9c31ce01f09290aae8334c14ba1e9d0b4e879a42e661f9110ca87e9412121f631b2a89ec42e7a1fd5045c9e8dac7ef1f4d2d3b50fde12520cd32e7b97c9c6fbe436b0f9d822ec3cba16db04ed829ec16f642f70fa682bb4bf6e0a5d1ce287a742d3a1e690b99825a43f2221952ef59cc642ae217430b64893ac13dd42f78f97920dc3b5d5cf7a27b953dc3fde70372d1b553de3e9a7f772fdb513deb1ee39c50f37563de906e7f770ed7523de17a21fd105208ac9497ad40f78aa187f52feef09290aae8288c15da323122d58797477a25a4705208329c3d4e0bd104d0876842db617db05b382aec3b621f910f348d3a43d3a08950b7287a34e8360afd0611545de12521e5d17cc8329c3d4e16db0bed829ec15760bb10bd8857447b915a77857697edad4ef09290fa697edc15da32312e238797414820ca70f53856843d4216db0bed829ec2ff60abb0ed8821443f226077845c879a419ca1778afdbde4dcc76e1e6ea7dbc7e44f76d77b786539dcdc2db609a11d705eede12521e9d0b4e91adc3cd215a1117458ede878e0a410ad0826843d421daf0f97824a4ee6e0a5d0f4e85a748d6e1db10f9d822ec2db609db053d85f9c16f61e6910ca855c440727ac6a35bc24a42aba0cd3042887e443cd20a7b0b3d879ec12f6157b0b6d8276c3bb617db041d85b1c3c0e0ba704038285c11721733047c82c343f86173d0aea93cde2a8609f4bb9bc24a4194e1ea70b6d85f6c14f60abb0ed887e443cd20ce51a7450cdef58e0c5b04ad880e42fe60d0b05f987d2c2e9663c6bc9bcdf7cbe4e1e5d0f9d832ec2db61ddb053d8229ce18e0929052e87a743cd21f910bc19cc62f46f1639281b568de3e9a2e530bc69709c2e7e) (ReplayFast.packedGroup 6 0x1ee4e660c24a419a60a5d0b4e87a742e661e690fc8909bc3dd216c10bc188274121198c184949786c17920adb0aed85b6c3bb61f3b0ebd8329c3cf608176fa087f4411626118efa0c24a43b621f9137406bd062f0617f4e7a0c7c3c13da0a76fba0c5984172e206b4b809a0cd0e820c6f5aa061d0610021e2904ae821c418e2167104d4832a43e1e0a770b76827dce78ec541062d8296c2fe6080b0af58306c2c361eeb39d59eeac2bba16b512526d5063a9e166f04d785abc3aeed940e2a0c294c18a676ab0bd19262bb283e1410f376650612520cd3052e85a743d3a17330f3487e4484de7d1ef0a0e4904151e16ed0ed7b39042f5e984106218bcdbdc830bb11cb785ec39c8317af04aea610476562f370547a7c0545020c5b14fb85fcc3d6a161b0b8d8577461c20c13067e82ae413b221df139a6490610021e2904ae82fb42fda1fed04548213c2dda15bf25769a81c3d6a09b51792857742c3617f3052585bac3d9a16cd04a08298c3de198419bef90dac151e16ed4cc087cf4be7e155d0bba97c9c3e7608bb0b6d8276c14f615a705bd85cf5c7021daf04318294c18b60a5b0b2d85fcc10160a0b0ac5820ac14560d2b0aad8236c1136159b130a858cc2aca15c3062190d1bc70309290fff876bc19aa086305298296c10161eeb0ff587cbc3f860a5d11bf87a743e661e6904b487e441a3a21950ab887733b3036cff3863666062ddada8140c085fcc17360c5b0529a7c0419a6458b052e8bf843ac581818400825741056161b0b8d8556c2bba26152ce68ecfc2c66fa810f5a85f8c3cca0cfd049082f63f5033b3f103f98273b5031daf4f80a8a0418b617f305158586c2e7230e10b21881fcb28da2818f14825753e020c5b052d8596c53ee17f304058282c136a1f4b0415828ac1a56161b0aad8236c3dd6086b0aee8c385210209650ab28299417521633139a82bc4d2f190818f148f464487216791e52877a413b274bf0b8a67c0612ba0c5305298298c2f462f3505098204c4f1d970184c799f6c3dbe16ed0bf982bcc16be161b11af9daabd603154905578553c10de0b9734ff6cc062e66209d0ad98550c15b21584e180c2ac43fa20bd1121b6f4063b4a4c02ee80c24a41062fc01628085b6c15b60a7b397f8297524021e9d1ee491a9b8a0309290f9d85b1c2c2e1db105c887e4410a233250ad0b78043fce0c17050b8276c2fb6083b0f038201c2af66076ef00c24a42aba0cd3052e85a743d3a17330f34859ec3cf6097b04ed8776c2fb61e0705d38201c117208f90bbc82c343f861f150b9e8aa249e6d9201853d85fec2c0e15a70bf3ab003f8031ea73bdb85f6c17220abb0ed86b00612520a5d0f4e879a43f221db1045d832ec13b61ddb05bd8791c3d8e1e170ef3a0003d00309290fe882f449e4e1e690520909bc3dd21fc115e482973800308314000c24a42aba0cd3052e85a743d3a17330f3487e943f221ee93e8f85cf43f867dff0bfa87f043fa97dff8aae8334c2b661743045c98c7c19f209fd0ffe8225416a569ff8537987fa93ff0af32a118a9a4838d61ffa93f9abfa83ff1f27045385b6c3bb60cbb3b7fc2ec42f620b910fc89ebfed8020928ad7fc7e943dd16aff85d7935fa95ff28a5040f5cbfe10626cff0ed882e449f6e77b7052e5b3fe1252155d066987cec11760abb0b6d8276c2fb60a7b0ad385f9c16f61ec70f0b87a9c14ba1e9d0b4e879a42e661fa50fc888654fa3e0a090fe685cf4148227b10fe1858e4c63d6d7fb93f9871a9aff467f0ab085d842aee1eaf040085a0417e60c0b048585fcc14160d0b062d82d6c16362b750f378257442d23048a33fdc9fc2aee1eaf0f3782bccc38d727f8bba9ee3aa4ff17930576823b42aee0baf0f579957c2cc25abf323fc78a4749215610bb097cfc17e61ff306058582c12163b2b179b876bc2eea17f304058282c3c160d0b1adc87a2c129616cb0fd58762c18560b2b0ad58336c1996162b05ad822ac16361d8d10648add4837e0ba90b6885dc4e57d41bf84ae8222412ca08c90b8a95bace97e0c430422827642bb95abf8b57875dc135e40beb95fdf2fc13ca156516f4858caf97f1715065285a942e7222b6ba5fc78a412ba1e230f598872412f216331b67828643ce61f7d041c502fe2f5e4f3f2f9fc56bcde7f178d310353cfe749215610bb082fcc3fe60c0b048585fcc10160a0b06858252c3f561d8b066582d6c163620c915ba9f77cb27e41df0ed7564fe3a9e155d06699c8fc13061d8305ee97c9c3e7608bb0b6d8276c15b61e470f63928fc3d021fd504fa528fe49ee0a40b91fcdf7c86d65f270f9d822ec19760abb0b6d8276c3bb617db056d856ec14f617fb0b038341c150e15870aa38771c2b4e17170f5d82dec3c8e1ec70f0b8779c188e53df192f859bcbbbd53df85e8876bcdebe71debeefc7634c48d5ddf85209d77c10625eeebaefd7bbc3f7271ef0f688319419ca3167103f8a5d2e3bf1e810b3793b7c83bf0a250412822bcd5560caea76fc24a4e01e1f2f2a6f92b7c10aa7f6f21378b66295bf1e29049487c543eca1e6904b482ea43dd208890ab882322a9bf1e290494832bc2d120a65046485c542ee20b2505d48215413d250ef0f345bd7e12521f91042893c9c17621f3b0b6d829ec3cd209e91cf085dc411920b090b448a7a47d320c650ab7832942e29655f84948334c2d5e645f060e858742fee082f061f876fc14ba7b2724539cc7cce3e0ca70553895742db609db0bc682b6c3d8e0cbf2dcf9467c14420d350520831d417220b550afa5917e2aba0cd32d4f824f42a7a15830ec182e0c3c1e17bf24539947ce63e671f3d93895742f1a0abf35cf96e7e9a5e529eb5cfc200412ba519f060082a241a6a0c7505aa833542bba599f0aa8820c42d4215d90b0f5667efd3e648f0b0f9127c79a1519f840085a042c8272cebf4fc28841a6a0c7505aa9923c17221f9105208b3a485d55a9fae3794a7c2cde09af2b8f54a7e3b5e7b2704009229c2d020a891d958bcdc3c86731f224fd227c2fe61f4b10649575a913f))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd1d0f9687b334723155d4d1097c9d2bc21f3b045d832ec157616db04ed8776c2fb60adb0b1d856ec14f617fb0b038341c150e15870fa38771c2b4e0b7b04fd8281c110e1e470f638785c3bce0c477400b0004bdde0a4157488f955dd2399410b9e6ba4612520cd30624879a43f2221950ad282975328208550b4e825142e6648a10fb1bf703d52381c11918a4f0395230b97594862a462f2a95e116006ca462f2e1d77514864a462c4a0c28f148cfcd41851a2918aaea40443df209f90afc824541a2ad4910f2a8555417de3ad104189923ba9231d4f5608831bd9222ad110b5782ebc2aee1f2f0557859bc2e5e08515e70b7c443cded3110b2087b84151e6b670ed782bb544421e5cef88f4c443dc21ec1054794b1c115e09a5258d8334c3e7608bb055d85b6c13b617db0bf38281c188e17b90ba185ccc15ca0855111b8d87ba6235b1b0b6d82b6cbc360a410ee8876c4157617db0f53b74043cb9ad118b57859bca94e9a211600aa8442f264de105d7855dc155e172f0aa48214466be0aed2d33876bb922316616d08877cc2cde16af2a53a68843e5e172f179f821443bb617b119af8251c174e1de70f9d822ec15da16db04ed829ec2ff6160705bd87b1c3c2ec000ed08eb7842cde16af5508d07fca94e5f271600879743e7608bb40e085b6c13b60adb053d82dec3d8ee8016cc087cbb582309290669830742c3a1d7f047f8307c11de08510aae820c43b621f3b045d85b6c13b61dc70ad387b1c2d1a0bf50fe194803202317af0557b3f83402383a17750b4e8300230b9119927ff862aba0c9d044982eb43ea61efd209273f8789c21f73054a85e543be61ef30af9b6f842cc216af4af0831bd3dc1dbe18669bbb8553c21e77047b85bdc141e0d0f0f8785ccc2fce08170b6d8776c3e7615db2f939786c57b20a76d6f0c329c3d4e16db0bed82b6c1576ee40caf0c5f9c142e16db041d87cec2af6b7c0dcf0c288c2bea4e8f04fa7a78617e21ee8d4f0c5abc135e1d4f5f70b87843cde61c705477878619a65e1b0aed859bc18de38f4df70c31bc86d69ee18b378b003ddc31df70fe78237c107e097f0bbf8a80419fe17e70ff38205c142e16db04ed8776c10761f3b057d8576c2af6092921b5b7384bc361e9d0427879a495fe1f915e70c20c4d8dddce1849490dacbc36084f257f820c43b620b910fc8829043cd209a1044c71386175ea3610b30b8d842d5e155d56b0831bde1c1c8e1868585b0c5865f0e18abb8753c2cde323114408776c3bce1e5d24a39691cfa920ca7055387a9c192a1e950aca85fe43ff216db04ed85f6d32c20b6705bd8259c15760a8f1d248302c14160b5b15ba8e6dc3cdef1a1323f78d87d602f740d1b0f44842aeed1610b57945442aba2cb75ab0ab58612aa1555049f874fd8a41b5618ea7a4f043d2a15955cb0be58418de9960fcb0d12442ffdb9618ef38776c4e01996184948c8c4928e2db12f0d87e44fed61e68e8b0c5abd1a42d6216dd082c5456ea155b05ad87d6c2fe60a0b06858292c12960c0b0565831bd7f42c6617d30879bb8cc30a8f3d93876bbf4c31f4d1d608329c154e16a70f5385b6c13b61ddb0bed82b6c14f61dc70ad382d9c2fce0b7b0f638249c12ce1de7055da61843c9ef8610fdca1184192a1e950aca87fe507418461fd909f523f0c31e8f1dd5a8884793d98618400824a4b8de0ac90b6492d6c2d020b0904f88322412d21e691a7487d94195dbfa18aae859642ab2092f064782cbc51027b27056485b2496b61ddb0ee7855c4199e0c8705129a93bb743fca1064a87a542b2a17f90ffc8753dbb420a8ee9d0c5ac4d10ee3a18aae82704fd461fd4c1d0dd8bde3420b91595077686b8de0c6f675094a7c75820ca7055385a9c3d4e16db04ed8776c2fb60adb053d8771c16ce0b7b04b38779c15761e6f78d0d1245dd42762f05c8824a42b621fd105e8879a414821ee90fe09921bdd4323e117d88de439d4316b1294f8eb04194e0aa70b5387a9c2db609db0eed85f6c15b60a7b0ee382d9c12ce1de7055d879bd654344913b17827042d826887169c88f845f61fca18637b1284125e15810bc08a204928e1e5d0eed87a9c1a7617db055d82f856f81c4a18aae8334cfa92d0a10f518268c2fba0a3d0f2785ffcca1e6837043f74286510245ab24a3879743bb60ca7055387a9d44420d270b6d8276c2fb617e705bd87b1c12ce0abb0547879bdf64268370ed77ec861252155d05119fddc17221dd50b609a21c3b6215f5169c90d6c2f7a1fd10b8687c34bfd63a1f0fa1879a43e2a6b1cd690c20050a42095cc690c557412aa1555049f874fc171eeb016290d61bdd24185218ec69366cda3e7d9b244d829d3d243092924a39691c3cd21fd10f4e83233a243155d05798e6ddf842c2216b10a588412aa15550b7b824fc3a7e1f8105c78f6d42ff253aeeb10fac04151d9621e310879dcc38e0c8ee310f68842aee3b2b131282a3bb443f2213ea466886194e1ea70b6d85f6c157676fef910c79742aee0a8f131287cbd444308317e007088611ee61c70ac77f0862a9216af0637ac08338431e5d065382a9c2d4e1ea70b6d8276c3bb617db056d829ec3d8e087b055d9786c13ea0bf524ed877543f2215953d7f82ec36043f3c10b7687974194e0aa70b5385b6c13b61ddb056d829ec3d8e092704b3821ed0f82d7c0dbe0cd6641251d7c18ea79786c93b615950b37945db0f83155d0f2a855543aaa1fdd04fa857d4185a085117d87cf077b8289c104d7b8f0327835e1b3ea478f063a9e5d4961e0d786c2cde3230fee0c2b642d09bdc18abb8200412ba3b2b179b876bd8a820c5b0f2d85fcc3c16161b0b8d875ac188615dd18708304c126a0cfd063a857644bb989c1d8e0bc706172e478ed8e0c753dc381d1c18aae951bc2be9e1c18b3782a3c135e81c184948557419a698c12f938df7c86d61f3b045d82aec2db609db0bed82b6c2c760a7b0ac38569c16f61ec70f0b8311c14ba99410b4e87a742e7a17330f3487e943f22219504e485f242be2295f042a829045d5e) (ReplayFast.packedGroup 6 0x2be11db889f84b20e29a4ea04c566c3b360a0b06858752c1896b808fc04d966c2e45b8098564b00242d919809b8838557bd013bef10bf982fcc3e96155b15bab07c3a0130a4d0626a55c3c0130aaf05d7b7fc3801308010f9885cc416823a04eff8c55dddfe19ff1842694f6bdfe3cdf1050a858543c2a0a8f0ae2b67c414de0b370437b1fc610021e2904269316c71e27f1b21358c80c3e620d291d90875a55a427825059085a0413a266830ff97f7c63bb61de7046987d4c19c61f631856737c614de086f5cf882a3b6be3080104269e16c3e621675053aa17c62e824e5afcf8cd6949a0db9f1ccf8b67c63ec20b36ccf8c93c5a3e1e9f18f1482ea41a223b21049882e3413a1d1f1859b8566519e238f15378707c68c12426b3ead7fbc6c1364d06df78c20043c520b8b04a587cc42e6216c90564875a416820b210bf48e7834de31f2f0426a4bc456ea155b547885fcc115e0b8b517887cc42e6209a52a2385cbb25e3460921358de2b45e33cef04b48c80b05e31e9b0ecd85fcc1a160c4b24c37b3c6171a0cd11db885cc319e3d8f11c7887cbc17f2084d190185cbc3e221f312123823ccfe35d8f1d4788add471e2c8f0d478dd31c2ab5c8f18426909ac8c1255eb057885b2321e31e316078783c693220a8ed078ef2c43cb9c0f1865a829bd5ee1ff7184a68a2037ee309290f2e9e7ac5da1ef718ed0829035ee3086f71b8909531ee3731b3e1c920936ee366472c0c75dc612520a2938e99e1bb4ee3092906699321c10aa0ba50bd2879a42e66159d0411822642ee60af9129787514b7c1e371842c859358ae2f1c0c1b8c24a42a9209ed38e9945a4416a288131558776c123215db3cd5879a32ae308d7045f85e34ec0dc5718bbab2a44158a16150f0a85794172e1d770b57831bc2cdee6710ef987bcc2be609af04948334c2f5e1733040b8776c2bb6f671060882844d8ddf671c548a59c4af11d67185e282a3b2ce31d4f2f0d799c62f5ee8710bcbbb1c43b8a09c504d7b49c43a9ee27114408776c115eb2719680960cba4e31d4f61e0b89c64e6a5e1b0ae482f2415b615db0b6d8776dc8e1ec718ea7879bc13da32316a689786cf0161e954cb0791c63af60ca7040ba6304192a0ab10b588865454a9e871d83882a3b50e337df3ea491c9c15daa390d838c2f143d8a15c548e8832543d2a17f90ffc8bcdc765608af05d7855dc3a9e0aaf04d7832bc3cde17976180be7459162a1b10aae8324c2d26e5b166d887a746996bcb10f40b6ac43f2215b10f9d822ec2db609db053d8569c2fce0b7b0f638785ddd21cdb18aae8334d516217334e989589414b9e5b185768ac4415c6468714408c8c4928e5a47065387a9cdc361ddb0b6d85f6c2c120b67055d9d8bb4363deb10ed782bb415c65961144077ac619a61f4d415887a742d3a34cb0f40b6ac43f2215b10f9d822ec2db609db0bf38785d3e61dab184948334c3cd20a7b0abd85b6c107616bb0f7d87c1c2c2e0a170f04acc030563b4b1052eaf2c612520ca70f5385b6c2fb60a7b055d970bc3cd1b4b1849485ea414ba0ca70f5385b6c2fb60adb1a7482aec189236250ad86a2c674be17e6e458c59842d62c3d10576876bd5e621ddb0b538205c122e0cd3052e85a753e6317330bc1882735e63155d06698288c1a760bbb05fd8321c3d0e0b4705d38779d7462c9310f4eab4c42ca60c930b4985cf53a6217330ff38276c15f60bc70bb382264184609a1148587a333a630a5d14ff8d9535a63155d0669b8f44664a16c10f60856157a020ce30b9e82974194e16db0ee385f9c2e2e29890b99724c61252155d0669879a42cf6157b04ed820ec178e0a175b18b8f44664a0a490b6087b04198abd013a8f834e36c63155d06698594c19261693120c85ccc2a86173cdd18c24a412ba155d0bd4825a5f06216db0ebd85b1c194e1ee9052e855c42d820b1d174e82f85c7a20be30b4985cf43e7a15dd1870824d5c8620b5557a0790c618ea1e6b0bf98590d0fa1f8318aae8334c2fcebbd105f18324c2d2617330b9e87ccc3e7a36550aa18f0e43c2e0d17058b8276c2fb6083b05538571c11f60a5d0bfa87ba4163a0b550ab8bae442fe687d18aad8236c62d1bbd18669b8f44664a0a490b6087b04198abd01069c85ccc2d3a2ef4f1e8c26842b420cc4e1e8ca204646249472d23879743bb60ca7055387a9c128e1de70b6d8276c2fb60b6705bd8259c1576a010fce8c557411da27010f49822748c365a470eed9049415fa1efd0f466474749a2179714408c8c48b561ddb04a38349c3bce49470f2e8329c154e1ea70b6d8276c2fb617fb0bf382dec140e1ec704b382aed6f82d4d10f378753c1252a2210657822bd08c2e3a15668879a43f2215a50ed885fd43dd24b2177506b3463eca1fd10f4e890c500221db0ea68c557412aa1555629069346135ef8d10ea7b8343f1a309290608828443c220981061b876c415da08bb04ed8791c3d8ed1c0f068c32bc115e1e6f0576823b54722dd015ea882684664a0b910b6087b050ea21fe740a88276c3fa21dbb052461d4612520cd34228a51457a0217330b4ebcd442f528250f9a8cd6443bb60bbb052487f443b620abb0bed87a9c14b9bd518494b394417221f910428822c502a2f1510f8a823943eca27c50f3487d8c14f624190b6d8550c2d761efb0f8382b643c129450f8a8c334c69d216db0bc38329c10aa2eb5052e605462fce0a170b6d820ec3e760ca70abdb7d039ca3092977c8b21443b621ea10fe88cc9413821ec1452885f9c142e16db041d85b1c194e157b3aeb6294619a684514a28af4042e66169d0649bf14504a315a51f8e7f146125235910f348776c2cf60bfb0f438276c198a1f171a38834e328a30cd30f8a82394a7461584c228c221c190e09db0eed82a9c2ef621951ac87214612521f3b045d82aec2db609db0bed829ec2fce0b7b062387a9cfede219515807be462d82332505e8876c43e7608bb055d85b6c13b617db053d85f9c3d760b7b0f0b87a9d9981eb918fff8252c3cd616eb0bf587d2418ea)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x96743e072ea61252155d06698288da9521781041e858f41a6e094d7fb8879743bb60ca705dd821ec168e16670ef38220c77a216db045a8234c3ea61dc70bf385d8c9d0e173304b98324c3d1a1fd145547c6a7b652094d7fb8879743bb60aa706938276c3d8e096743e0a6ca33d5316256d94aeaa53651cea9ed54adaa42c4acb28db54f1aa5a9521e770fe7baaa57a51c6a98b7b820fdd552baa98ab685cfbb5531ecf0f2fa52a3d5532f7169548753da9518aa98f348252417e20c28e954c557419a609550aaa82cf43fba0bef06269691c63fe31910bb1bca23995394c910f0a1323e95344917e148779ba9538fc94a54f2ca5c9530c4d2d238c7fc596e288122d58776c10f60a27069385d35ee52d0a905206c2a62ada0bfee854c557419a616253a0da3ca4af5615bd0bb187a843b42173d1a0885ccb9e53156d0aff63ca6d90e3790fb94c7fc4dd21b72984a68b2dcbc3597298aae8334c127a09830ec185edc129a9c20ed94c55b418ed9b298f18b03c5c652fd28e594c55b43cdd8b2984948fd3c153a1e690fd2ba783c6539d290ab682cbcac0e094efe94f74a57a53156d0597774a618de9228ce94c55b43bfded298fb6abdc35a5316a72293734a62aba0cd305118289c2e4e16670ef387d4c2b7a0883061e87bf410da0c6d05a6832742ec62a24c494c325c85068fc8d894c24a42be215c11a98784a612520adb053d93eab0253c34938cd887837c531e370fb6831db3c53158d731485e5458021df30426aaf243eda0b6d6c14798a6109a178d751485655b452ba298eb6ae0a3b45315af754882cdbd4531d6d691485e4d28521e957a1482a3ba4530b374914f70a4151de2298ab687c3b4453156d0f6f708a6199635a566447f0a63bb616a71d60770a6fa9215950b269686c3bb6496b2f917d0a6b2d651834cb090a0b2853b8296214858959051c429b44da0dc5f053596b21416e0a6fa921e36ec14c213486d6a028f414c24a43cf66bd0e414df52418ed88298f4d8246c3eb64a46e814ec525299222896c64680a6136e1e374014c2e54580217e7040b8285c2db61ddb041d9e81b1f93ecc90fb982654172a17951600877cc102e1ddb0aedb2f24109aebc8cde4f03c449e1ebc9e07882cdb57934c37063b72f2614de157705d7a772367930bc50acc93c1ddb92a649196c85c8c2fe6683b0b0d91e233b93086f66e47b726178a22896a0473727ab921df9065aabdc449e1d5c9cce4a9725cb93c0f10b5b697263a9ed9c95ce4966ac166db9c9d7b882cdbb393436b059b66726155efec93f8dac425289235a55324a1e242fe66b990b0d8556d8a921e6eff64c5984b2b6dcc9556488a2417e61ff306058242cf67227e14a6485fcc10160a0b06858316c2d360b5b058d9346c3cddaac98494832d471e221e14aa4a36243a9e094f048f827bd4a9279510bd49f343b993173f4e64e552443c1ecc9c878a92242a920a6f3b75826bc3a9ee4c8ca64e582412b9e4c9c2a48d295aa91c4c98b6d82ceb0993974958a4a6825b193080104aebb3c42e621751046891e1d1e9217f30f4d85c8cc2a216c30ead87d6c2bba080b06859766c3b160acb51a463d2610020bf30ac587d2d469197498400833cc162a2b753d1ebb3c42ab61d5b0fad85fcc10160d0b05c58762c159617310ba8823454693e9f10b4070d26e336f549058a8add42ab61f5b0bf98342c17160acb26837d5277c12ce091ad275526196ae548caa4d8b149d89e549b93f903ab4a930c4d04df715272c92095cc2a4c93c5a71216611a5282cddd29386490562858543c2a157760a46c52617160c4b0bf98342c3b36f808e0a4c25756212a6490bf98586c2ab60aaf05d79fc6d9492878935cc879bd2c934db93e1c857734c930b8b0f35a1e230c93157705d782abd7712aa490b12ada235493b6896524db41cb2b64c5b1c789fc6d621215510f97856bcb88e28810eed82fec128e0ce70ef3a51246b4a1f315c2493e1d051194498fa58332c2fe60a0b0f358246c60a5b849866987cc4122287890f3585fcc930e1e5d24a385cbc194e0aa704d385e0c2db609db041d833ec2fce171704b38785c148ea7710f8a8339415ca17335fb888275751187898b3aa722414e9bb89858a8add42ab60b5b0bf98282c17161e6b0605ad7c3a7139d8905628589410de0b3705d7855dc3cde0aaf6b4467626175e0aaf7cc46b626c5561f151e776362617e60c0b048585fcc14160d0b0f4d82d6c16364a46fcc4cd2955312157744c4888c57911a9898abba3a251313596b059b8bdc451021ddb043d876bc928e208f1b478e63c56ea4a4741449c74daee262aac744da26d2d12b6898f37b5a2615e67f08cb44cecac18ee29f70579addc4a3728f70dd44f8e84d10eeea10ba1883db551316a5157872a263aca171d0b0c7ca262e66169d04118223325130b890fb282d134513165105d287ba30513172f05fc87cbb79131e6f59388fedb391308010f98a17c42e61cc898fc58332c19361f310b989341c9f0e0942d244fdc24158a0a6f12789dbac694a98898557855dc166e0a8f0acca7c243ec20baf5f7885fcc17e61f4b0b0d8556da81225e160f867c279e12228911d6a3c239e130baf628463c26175e2b74fb84f80242b1ae3090abb8d295f61208b70fb08263bf6139b090fdb87d842c9d9b09ed04b2c243ec215b6e584fcc243ec2a208f984c78dc49e23a4938cd98dabc613fd090efc87edc176ec608fe84c20043c52b5090438831c43d5209a906078243cb4d5b5099a52829bdf21195098ae29c21cf60e5b5ae284cadd46752bef0fc84f58242c2a1e156d0485715a012fe090526831353011b10985f98242c2fe60d0b0f3587a6c163676b8ff04f1fc58c11be09b8cdbd8242fe60b8b2683b3826159644eb100b7d8263e96155b7f78758277412c608cb04c242cf6725d9b647071826149a0c4d393f87adb7413fc096d04c213d44119a099ad287d2c19960acb0bf98282c1a161e9b048d87d6c9ae1a209a22d83134149a6f3efe04c5665a0120c4d0526a6025d012) (ReplayFast.packedGroup 6 0x16db04ed8776c107616c704f38585c3e2e0ba7050bbe0e416a61f630b998208c2ee5fc398bc387e1c108e16db04ed8776c2ff615a70bf38281c3d8e1e170ef3be0e416a61f633fb07e0e62aba0cd30b498324c2e7a7d1f0b99720e73fb20ac577ec82894115ec0391f2e875b53111c0398eb69b61b00730ba904c885fa416824e6acfece3f65dfb33af10f3787db50bb18fd98ef9831bc2d5e17af6cec8776c3bcefbd943ecc75b50bb1fbd985018f97411a61f530b0d82c6c2fe60d0b04a58242c3adabef14a8487b14115e0caf06718f1b37bb37e47144077767fdb2d028ceecc2f94182a1e1515ba8f89c16b61f5b05058342c18160acb11449211b0bb3426b5884a54258fe1d9d98b539f91c3cb9e9d985f2830543c2a2b751f1382d6c3eb60a0b06858302c1596228926837fb667cba0b1b1ec0b83633db309290669bafa545b20c1d0b0e832fc189a085d065382a9c2d4e16db04ed8776c15b61dc70f63821ec14521629496c829042b824760c96cc2e8410c20c8cd16ce1d6561b217930ef9bb365b9b38fc94e6cc59b43b5decd984948f9742c36091b058d85fcc14160d0b05c58332c121635a510f087cc42e625047414485cbc81d67b910bd49ae8b61b33af12f91a3f2321b39cc93edc783662c36091b0bf98282c17160ccb1ad2b3ba33eb308010f1487ffc10e20c710b3882ca4195209f72e419eeac156a2ab2c3acc2e5c2d5e0c6f4eaca00a42a9ea3590b12965ac2c9a0a6f49ac74d6617e6c228c9acc21bc155e8358d1accebc586b3cb2947e460d662aee0baf059bb7567d7d240eaceacc34b5d0b1ed598ef9858941252155d0669a69651cb2766b0eed8576c1a4e1de723f5822757a3217330bb1831746f220ca70553876f42db609db21ad829ec19f61e1705f887fc4daca4a030f34b08643e2a7a6ac72cc334cbc360adb0aed8c8c42db61ddb0f58875ec3cf60817459485ccb34b30cd30f198224c193ab2592b7e9786b64b320cf0494855742e4e1de723f5bff84824a1753057e87bf4179a0c6d062e85e2413420ca70553b08642db609db0560829ec743e0b7b0f3487c543dd1e8598aa7bfe64172a162560f4b9e65af32cf991d78a3f253652a2296a0c7fe66155ef79967cc877cd83d2f01949cc73e6619fe3da1720c7de6610de0a6f63cc75e6617feb0a9720c79e662bfecf29720c71e67e7321df30f79857cc580208170eed8576cbc36dde96a0c7ce6783d2f0196a0ca4e673a32cd99450c8fd3c3d9209a10eedb0864144e0d2704e08f4e39b3309290aae8334dae321ec904d0824643c32c21904e0b3a647e9e1ddb06938779cacd6435b20c385ccc3fce0c1704ed85f6c178e0ac705babba643ea60afd0f7e82633dd33155d0afea20639d330cd3444c85b6c3c4e0a6704f3a5265c53208e363f4959ac2ea6174d0eed825cc184e0cc70be38276c16ea1d47045a82633c533155d06698288c2e7a08830ed382e9c3ea609db0eed825cc3a8e0bc70663822d4e78594998aae87c4c2f861f530bb987bf43e2e089704ed85f6c118e1fc739e1622662a8e1f470ee38209c2b4e171705ba85d342aba0cd3740c85cf4116a08e304c6878b412e60927298f85d4bae33e7191867a4a43ce331ff10404b08642b421ea1558c85b9411325515067d6ac6619a63f4f0eed82c1c3d0e1ee70ef3828152512dd190bb185ccd7a332211062e77466c3fa53e0ce8cc7a742d3a0cd35f0cb2465252209a1610c82705043217630b9985f9c102e16db0eed8789c144e174d41f47246619a617bb0fdd85b6c13b608270bf38249c2e9a17330bb1858b37c3309290aae82fc43fe208090f34829ec3cf6157b0b6d8776c107616bb0b238789c13ce0a27050b93a1c2e9a66eb0ede85f5314330929490c879a4aa2a0a7ac90cc2fc418ba6de1061470866924e1de0c10cc24a419a60ac104e0959ac3bb61e7b0bbd8205c3cd25aff0b99750674832e1e904df7906616068fc8d20cf6064160662077114bafa5b651d8198f87bafa418ede8198aae85f0c2ee688198bfe82633e0335e1b0f7082b6c2bb60bdb0b6d8776c2fb617bb0b238789c194e09e70f3d8589c2e9ad7e91d78a6ca3afd3bbe90f64b1fa42faa0a2ce3f4c557411c65ea30f166efa61252929105f892f43d7d381291f2e8586c12360b1b0bf98282c1a160b8b06658242dfbd183e98f64828b3fbd321e17cf86f7a7c6e217b6eef4fb7a42d5e8028f6f4c5abd9bd1ade9f1b8832db9bd30929066985ccc2fce0817050b85b6c3bb6083b0bdd8789c2bb60a270abd85d35ee520a4104d0830a4189a0bf116d08e843c3d30b0350f4c55b51f91c1e9e1748280dddd20b030bffb83c5e951eee98637826bd1dd1cee9f17485cc31dd30b0370788753c2f5e0c4d0f2e8329c154e16a70b6d8276c3bb608270ad385f9c124e1de70ba685abc3cde6e9b479478ba681c6175123c370ba612520cd305cba4da43bda0c1d050e8587415ae0bf70be7820bc3ebe1fdf061f855fc3afe1f7f047f87ea412660c5d065382a9c2d4e16db04ed8776c15b61dc70ad385cec3d8e092704b3821edee520a4106268557576d21e3117b88307c146258a10b9e857542bea09f505a18794376d31db76078adca42ada0aff0b12a3ca42c5208e30416ae78326d3092979348210418820c110508858443c220a690f4b8765c3cae1557066b8275c2bae17d70febb79a4152e094d6078879745102156d055387a9c3bb60c3704ed85f6c3bce16250f638259c15760bf50ed887fe5dd41de698aae8bdc410ae0c4d1d609691c51020ca705538776c2db609db05d38581c3d8e0bf50afa87ef42e7a1fc305468200ce48df2698b578557419a60cb56034878f4127a153d05418560c3b060b830507828bc2dbe163f04bf827fd2e522f710b0f8313475822cb7065382a9c2db609db0b038771c104e09270ba6bdca414820a313923831841519c0698aa787abc2cde8fc967d4bdea43c5e153f6a5473ea62c5e1e3f6a547dea79d529ea978d4b2ea42d6e094d7fb8879743bb60aa706938276c3d8e)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1d6d4802878db948bc2f91f2e62917e7725c82f922c5fe43ff2c3d0e922c2ebd917192458aa787abd2f0a09f90afc877e4122a0a1504d782abd588b086f127882e5c3a9e1577522282a3cac0ee1f8d222c93c4175e164d14408776c3bce1d4f0f9785cbc3ada8fc9637c8280c7cba08af0fa98234c2c360ce304d282b8c3ec617f318569a9043b5e094b065785985f9f1d7858eb6ad4132f0b0aaf04d7a9e163a9ef384e3c2c2ebd20f235a50fa58332c159617f305058342d10518b8584b6a92e3e70b0cb56c82bbc1410de0b970abbb36142cc2dcd91f2e82c6c1a16090b10f0a00139b0b92850aa4a16143c62788314408c8c43bb65e1b31d061616175eb2851f2eb8fe4166e9cd90b0d82c6c51023231537c8b57535f217f306858776c2b5e1f2f7ffc8d6941716090b04a382d1c174e0ce70ef39711c3cba1f310b9882a9c1222155127c38276de572172f05bd8259d45121df15d446ca171f92a5b9449464a17050a0baf0547b8fe52e098285840082ebd480a8fc905018340c7cba1daf05478586c12360b1b0bf98282c1a16094b0f3585bac17360ccb048588325b9f2fcf90457832bd3e0a15af0baa87ed41a6a16810521823c42ac622390fa467c16129a88b8f782e401410de0b970547a0c142aeec705680265c16166e1599537cb22e38e0b0baf05018f9742c36091b058d85fcc14160d0b04a58332c121620c94a828776c5102c305cadcb4ee3060b08010ab085d842aee168104858342c16363e5d68027d41725f20a36da82c2ebcc78e686eca82c2ebc3bce08d30eb682b8db9f208aedc82e8885f641d9058ac6821342f1a1d8d14408776c2bb60a27069382e9c3bce880505cb821bc175eec0547e48280c3c060d031f2e8234c3ea6161b0f0d8246c163617f304058282c1a16094b0b7585fac3bd60a1b06658242dc00a9f5971029f524edd5e20585d782cdcbc360a8f10648872db9f288b904577b0162b6ae4050aa4b10a4bc361eb772dcb92a51251e405c202a90162cda1d6d0fc76101774521d6d0f1b85e3ce49e0d2d04e085b047a71880585da876d4172e8fc8e802c75b51f9190058aa4b4be3c00b31ff2ff5680163d5ef6f8e002e78a51f918005bea482cdbfff3c3f90b378753c135ecdf90aa7bcfe56ff20d2d6bfc6dfe62b1aad88ebfcf9fe5c7f2596af3fcfa0a43bb6087b0f738779dc7f21629051498aac3e2a17650672bd7e3e7f309290bd49ae8c2b1ae3f985cb855dd6771c3f98b378753c135e89f974148776c2bb6087b46fc737e675e2689ac6fcc5934fa01f5f984948334c3cd257d3053d855ec2db6083b0bc38285c10aa0ae50b99b746416c678eac4fcc24a42f5271d31d7885934d745e1f984d785cbdedf21e6f777c87c54174af5b931557bbe79df2788321c073be6125217a932417dbe6196a9cf8db7cc77e599523e5d51dc82c6b4df31df975f471be781e23e5d058d937acdb0ddaf9c63c8274335f31f4b066585fcc14161e6b06058246c6fedd2f98b76a1d6325f315493c128a28df0f1c2f9c6dc85dc4bbd5fcf98f62b8de4d0dddcf98ae296d6b39f31793057982c0c2a9e095d0fff82ebddef21f2304518328c2fa608330eeb85f5c121e0b0f0f17854fc3efe175d0b6985bfdbef2164f0fccbfde43f6eb0a960787fde63bf2084d7a3c77de6178a1f6d24ff7bde6694ab7790fff87ebc2f5ec378dbbcc5524178a1f6d59bcaade43bf2084d0acc87d84172e426b1d7fb62e356f30a37064b822dda6f297b8d9bcc78c57171d3798efcae2e4166de3798564823c46b55c379be2385abd6af21df90637859bd84f21d777d3c8325c2f2ec358dabcf25e4132e0a770f278565c131e0a4f0b3ba87a414dacc790f1bb59c5b771c979849485e5d74f21fb10f38825c42d2e0cf70f0785c3d3cf2084d7d3c858db3cf3d6790ab6b31e42c6edbb956dc82b15c521d679853685bb598f215f70b1b8dbddb8f1fa798ab6b8dc374f3166f05cb82abc2aeee2790ab6b31e418de8fc90b76a4364166de2798426bf1e584f30a6d663c82cdbf8f3a1e90ab6af7a3b8f3208f2e268bd3c5a9dac79f5f48807398f31e3171b8631e616421748fa3cea1e43f260c5b0b2d8b93c2fe60a0b05b0b4d63f0f308010f14821c418e29ff1051b6a1e614da1f6d3c11a1d642c9db079c264a532445119079c6c4887852672161b048d85fcc14160b8b06659211bdf730943045e8cf0b9f730cd343dca3ca42d3a53eaebdcc22743f3997b9d3dcaf8a5d771a7b98ab6b6ee38f730b234eec61ee610ba1f950fce6eee610b20b36eddcc2135ad119bb9e078828dbd7731e3705e28e6dc74926d7ef9dce1d6414edb3b99278b4ee6166e086f0f57b756347730d0b048588785c1b1fdb98ed785db4151dddb98efc889c33b731e3775f49116b5b731df975f49b16b1b73b5b9058d7d6e62c9a24f0dadcc342cebd6686ecadcc78c4f105e5b9f6aca16e34b73084d43aca73630b73155d06698288d5a5232310eed821ec144e172705d38599c3bce0b4d7ff0a6ae4b8e243eb0f2e8329c154e16db04ed85f9c16f61e17360d85ccc940608831bc882a4c3dfacd29281187b2415821ee8cd5cc2a742f1292910bd685b05dee1f2b9849487974928e5a47065382a9c134e1e690b6d8276c10761e9d0672833ec2ff617e70b8b87b1c3c2e0a47128482263497308010acc9caacc7d616c8dc5cc2c0dda51d8b9857982c0d6212727f59e4722e614def0b8c45cff7c57bb1f0b98400878a45abad33905f2830543c2a2b754eec9e16c7c4e155b0ead82d6c3eb61f310bf98202c14160d0b0f458252c3b16091b05658f9750992f3390694875a413a20b2127357cce6100280390f1474ce7bbb2bd38c99ce0bc4948e6a470b989511c3e61fd3984859211b7a7315af04d78753d90720a6d42ec8280c16063e5d0b0d8246c163617f305058342c1716094b5f788332c121617310f98a5424158a1ec5048893e1c18de0cd30b5787cbc2f5e1e6f0457832bd0512172f0bb2877cc134afc39042a82e7463420a7b0b3d879ec2af6) (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0xcb55952875dd5d499ea58fcc827b5c521aea58400878a43ffe0baf4552821c418e208f705fb87fdc141e0d0f4ddcb31e53c4a92f947e487e6414ed8aa5a12a859bd0549b2a5840087ffc3e0216970b6b82f5d054bf6f9663cb5295cb92ade9069b8325d7bd21db76304893c54149d4a585d7877e4109a0b97537c8753d614a095f061f824fd58f2bf256052a3f243f320b8ed852c31bc2d5e17af2075a82977e4a80a4e052c55254c4980a5c7e4876550849bf258400878a4175e0a6d64928595c3eee0adf0f9482aa417a6cc797b7c822dc3dbe1df9042682bb413da980905af8263c2eea208f1b47856643ec2255d0f35825ac2ad61d6b0bf98202c14161e0b05f9857ac18361f9b0f7587fac11361f8b05a5b76e5170a1e150f628fe0c2d0208f12544bc493924bc1250efca6f23e24b080104ae82ebc3e62174134bcbbee3824bf6f91a52b31e53c4a0b975b126789610021e2905d7821c418e2f50567a06d8963cde09ed103582cdd4c4b1599716271897544a0cb7042c875b42b1e87597512c59b42ebdaa258f37877cc3ada0a8f0b12a4f13a44bf6f90f37648962f26f824f112c2ebc17ca0c150f0a8add47c4e155b0ead82d6c3eb617f304058282c1a161e8b04a58762c18160acb4012610963cdef8258ef9a1713704b1f953f2376096175e1f7305f2830543c2a0b1515ba8f89c16b60a0b06058246dff8a1e6ec012fb7157f89ffc58637b7f137f8b228967e277f162cde3e5d45e285525b789cfc58400878a4175eb07974eca77643e621731799ca85141a521d696d7c76f17978a1e310426a0d65c589cbc5dddcb4013178b7c477078a4915478a93c584d79e20db989a3c585d78213443c238f13c2d87cc4a88e8288f6e2c20043c520baf63dcba76445121f310b98bcce43ad23b21378361717798a1e310bcba6b15248a0b9705578553d8d8a1577065a8213410de1eaf05d78b57505120a8f4802a7b642cc29cd974a4a6be47cba35a50b0d82c6c2fe60d0b05c5bf4e38d8b15490acc855dc10de1eaf716266b1619321f9905578553c172e1eaf0abb821bc151ee2c585d7832d4109aa6f90fb0b4913798b17976e62c2abc172ef3450aa4aeee5c28a0c950f4a8d8dcf2d60b37179b8553c3d5e157704378be2c175e33b15eec8c8c43bb61de763a2876bdfb72ecc905018f9742c36091b058d85fcc14160d0b04a58332c121620c91d24b73e5f9f208af445c832bb8e8b1e5d065382a9c2db609db053d8771c16ce0b7b04b3a0e83e68bfa4570a287a546c6e0b370bcb82a3d728a28810eed8576c10f65e1b0b14828a54a8a33b10ad882e8414823bd1589469516c7c215c17094b132412a1b94596d8b0f05fee23231065882e443bb60a41043d828a43b12a0f0f0a2c5e5d2489a1458400878a4175e372105a890e1bbc8b0baf0b07ab6e3dc8b0baf5322a5915ac8a09d74094a1913ac8b9005594265916175e0c4f4edc699163d2e8a4547e461916189a0b56fd22c7e6410b21e36ed22e3f251252) (ReplayFast.packedGroup 4 0x3b2b0f97b740550e198e5c47282a24111216d178d26239610021e2905d7949ac11e217710b4082ea415a20d3553b26fd9610020baf05a482a245d3a1681056a832443f6aaa890f968558c2b99a765e54485c4c135a0ccd069187ed3b6cb09290fff82ebc2f2eefa542b287ec43ce209710434831a42d2e097704078783c2e1e163740d2bdbe4109ab6f96f228223d8aca16770acc87d85c44a87d8e2b2c58953d4985658aa7831bc84aa17af0abbb7e94172e0cb57b7c879bc3be6166f4152b05942d5ed824e0b2c2ebdacca095f065b8213502521d5f0626b02942b1e1f99697cba893accbf2650b5b875b43c6efa450b12a69942b1ad2f9449466997f052e5b94494b6915c952722af932c2ebc109a2d5d63c2a04a5f8cab4657078b5193f8cb0baf05b7ab1e417de0bf9605282e3c2c4a1f9949226d19726b2c0a4ea32e919488b61f9977226919780ca1f995c128c6842f1e1ddb053d855ec144e0d270b6d820ec194e0a176bdca90142e9acfb8e032e5e154b721e8f05fc85a3bbf4b0a6d5002bfa93df4b1e310ebb85ebd400a0c6f44d2855dc3a9e16af212a82164135e166f05cb87abc196a154f4152afc943cde1df36312b00142f1ae9a57fb88c8c4676245ab0eed9786c1a4e1e5d1de88329c154e16db04ed85f9c16f61ec704b3ae6942b2ab90552026e6974f0a0c950f4abc913d34b66072f0d875b42f1d89a58b2690953e34b095d0aee8786c10160c2b0595820e42af181a585d78e3c3fd4b))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x17f70b3f823fd3fcb17af77f2c553c14de0b9747f2c21bc2d5e0cb50abbbcf943d5ef6f97078826bc3cdeebe50ac6881ad2449ebe585d782a3c13dac30549127cf962a921eaf69f2c2ebdb6caf6f91f2e8340c3c06161b0f0d8246c163617f304058282c1a160b0b04a585b2c2f961e6b0b7582e6c11161d8b0ae5830ac3bd6085b06658242c41923a4904d7879bc3be6d78505d782b142bca15c50f62832bc115e1d6d6b72876bc15da92250ac6b0c13adcbc6e5042682cdc10b2b4e4e372c20043c520baf5172949ad11ca08f10bb885f642d020ba9069a87ed42d420ccd1b7168b9610020baf05a482a257eca2e9d0b4085d6415aa0cc10fda87cb4ae0db4e58ac68248c2f1a1d8d4912856bd31ca) (ReplayFast.packedGroup 2 0x1d770fff87ebd342a17970b37893c53fc99a158f18821642f2e16af0f57859bd3fca1ef904fc857e4122a0a1504d7829bdedf2ec15460ab83c3d82bf6f90f37877cd58898c158bcbbe05418de4255620ab00543bf21db6e20ac59bc49e28fe4fc0ac78c42f5e42550637bdbe410de1e6f0512859bc175eefe5048a822bc3adac6f8e00ac7ffc15ae)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x17af0637829bc3ffe1faf0f5782e5c2d5e8e15065ab489415da0a8f0437a78542cde0a1569f267856175e166f0ed7b291505498e1584f6b4893ec2b0b97063785ebc3a9e) (ReplayFast.packedGroup 0 0x154f0abb82abdec2a0a6d0ea785e5c3aee))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = pos 20 ||| neg 32 ||| neg 36 ||| neg 43 ||| neg 54 ||| neg 56 ||| neg 61 ||| neg 65 ||| pos 84 ||| neg 96 ||| neg 103 ||| pos 110 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 20 ||| neg 32 ||| neg 36 ||| neg 43 ||| neg 54 ||| neg 56 ||| neg 61 ||| neg 65 ||| pos 84 ||| neg 96 ||| neg 103 ||| pos 110) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed33Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 20 ||| neg 32 ||| neg 36 ||| neg 43 ||| neg 54 ||| neg 56 ||| neg 61 ||| neg 65 ||| pos 84 ||| neg 96 ||| neg 103 ||| pos 110)) (b20 : f 20 = false) (b32 : f 32 = true) (b36 : f 36 = true) (b43 : f 43 = true) (b54 : f 54 = true) (b56 : f 56 = true) (b61 : f 61 = true) (b65 : f 65 = true) (b84 : f 84 = false) (b96 : f 96 = true) (b103 : f 103 = true) (b110 : f 110 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [40, 65, 73, 87, 109, 113, 123, 131, 168, 193, 207, 220] := by
    by_contra hno
    have : (pos 20 ||| neg 32 ||| neg 36 ||| neg 43 ||| neg 54 ||| neg 56 ||| neg 61 ||| neg 65 ||| pos 84 ||| neg 96 ||| neg 103 ||| pos 110).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 40 : Nat) ||| 2 ^ 65 ||| 2 ^ 73 ||| 2 ^ 87 ||| 2 ^ 109 ||| 2 ^ 113 ||| 2 ^ 123 ||| 2 ^ 131 ||| 2 ^ 168 ||| 2 ^ 193 ||| 2 ^ 207 ||| 2 ^ 220).testBit k = false
      have h40 : (2 ^ 40 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h73 : (2 ^ 73 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h87 : (2 ^ 87 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h109 : (2 ^ 109 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h123 : (2 ^ 123 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h131 : (2 ^ 131 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h168 : (2 ^ 168 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h207 : (2 ^ 207 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h220 : (2 ^ 220 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h40, h65, h73, h87, h109, h113, h123, h131, h168, h193, h207, h220]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 40/2=20 by decide, show 40%2=0 by decide] at ek; simp [b20] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 73/2=36 by decide, show 73%2=1 by decide] at ek; simp [b36] at ek
  · rw [show 87/2=43 by decide, show 87%2=1 by decide] at ek; simp [b43] at ek
  · rw [show 109/2=54 by decide, show 109%2=1 by decide] at ek; simp [b54] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 123/2=61 by decide, show 123%2=1 by decide] at ek; simp [b61] at ek
  · rw [show 131/2=65 by decide, show 131%2=1 by decide] at ek; simp [b65] at ek
  · rw [show 168/2=84 by decide, show 168%2=0 by decide] at ek; simp [b84] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 207/2=103 by decide, show 207%2=1 by decide] at ek; simp [b103] at ek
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
theorem Packed33Bank.L0Proof : Packed33Bank.R1.H1 := by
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
  have b36 : CertH5.Sinz.extAssign p w 36 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (36 : Nat) = CertH5.slot 35 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (35, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 35 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b43 : CertH5.Sinz.extAssign p w 43 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b54 : CertH5.Sinz.extAssign p w 54 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (54 : Nat) = CertH5.slot 53 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (53, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 53 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b61 : CertH5.Sinz.extAssign p w 61 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (61 : Nat) = CertH5.slot 60 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (60, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 60 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b65 : CertH5.Sinz.extAssign p w 65 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (65 : Nat) = CertH5.slot 0 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (0, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 0 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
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
  have b103 : CertH5.Sinz.extAssign p w 103 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b110 : CertH5.Sinz.extAssign p w 110 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (110 : Nat) = CertH5.slot 45 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (45, false, false) (by decide)).mp ⟨i, (coord (q i) 45 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact Packed33Bank.L0Data.block (CertH5.Sinz.extAssign p w) result b20 b32 b36 b43 b54 b56 b61 b65 b84 b96 b103 b110


namespace Packed33Bank.L1Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed33Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x66702674033a0e9c1c9d862703c741638063b8347004743c38343b07fe050e80870707781ff06ff417fa03fc1dfd837f017f433f8183b8107060741038003b0ff60df682fb017b7c33d813fa01ed00fe0776c3df835da1cec0efdc0df831da1afc08ed803b07db415f80edbc36d816da036d017e0e7ec3ad80ada0cfc04fdc3cd80cda18fc08fd869b029b404d838dbf0236043687eb41f5801fb03d601d6816b026b70f560fbe83ab06ab60aac02ad0e560656f02560c56822b401583e5b0796039683df06cb705960196874b034b6052c192d04960096f868b008b4185a082c077d86df02df43798179b8773037343398139b0f66036680df00b378733075f41998319b00660fa683d301d3705a601a6815306536014c1e4d05260626fe0d7c057d0c26865f07e36078c1b8d04be00bee1e7c0b8d01c6073ec1b180b1a198c098de018c0e8d033e86a302a36028c1c8d0d3e0646e048c188d00460f86c14f804fa0f0c070df058601868143432183c1b07060d068283030370406000687fd071f60c7c047d0c3e01faf0efa02fa867d027d6087c1ef5077a017ae007c04f50fba03bac36e816ea03741d75f835d015d432ea09740175879d019d434e838eb801d07ed41768076b0eda06da816d066d7826d006d43d6a1fbc0ab580ad072d41968316b802d03cd43668066b0e9a069a804d03ef7c3c680f7a0a35011a0e1ac1868086a18340835c00680faa03d40dd58175067541da80dabc35a8377a0ad402d587350135431a801ab82d50155432a812ab0f2a072a819506957f82ef0295404aa1c540c558115021543f281f2b81e506e541728072b06ca02ca86650065783a501a54352a02941c958325012543128112b80ef076f401283e2b078a038a86c502c57c06283a2a0d15028a0c8ac1228022a0e140615c34281b7a0a1402158705030540828102bc00280b7a19bd0ff207f2c0fc837ca0be403e5c1bc833ca09e41ee583b906b9415c819cbf04de00de87af431c811cb075e035e86d900d970eb206b281590659609641abd00b20f32f0d3205328099438c8157b06320232861900af70432003287e903e9607a41ba505d201d2f872f01694334a09a401a587a903a940d48354b82a9072941948094b00520f9283c901c9786c902c9406483a4b069202928649024970f1207128289008961c2404250c120412fe00241fc507e281f106f160bc403c50ee206e2e05c419c504e200e2c3d881d8a06c41ac5e0ac402c50e6283310131618c40cbd04620062e1f440f450da205a2c06883a8a0d440545f0ca2025e839140c880f0b0dc205c280e10761707420342862f06a160a8408bd01420e42f0642004287c103c1607041b0505820182e1d04190504820082c3c081c0a06041a05f828100814380a00bc0c058201000143ff01ff381fe06fe417f03bf306fc0cfc827e007e787be03be40df21af804f9863e023e43ef01ef381de06de416f03e7b0ebc06bc815e065e7c12f002f21e79073c033cc34f014f202781c79c30f03f720fb807b986ee02ee407703b73c1b700b7219b809b9806e07ae41e781d7381ae01cf4397019730d9e045c87ce03ce7fc06700a721939049c009cc3c701c7206381a39c047038720c38043982cf020e43fb037b3c17b007b21dd906ec04ecc03b03db2033c1d3dc1a781db206d8053d80b601364327801b3e1f581b5905ac835601566095801590f2c072ce06581a59052c012cc38b018b204581859e0858079905cc80e6016661998093d04cc009ee01981e990f1e074cc0d3005320c980499f8626022641c7a0f180719818f02c643478147b808f004643c300c330d0c0e1e830f010f786060206400321fe8183d817a067a403d03dd381ba00ba439d019d307b403b482da00da7c10781ad205690cb404b4c00783fba1e680669c1fb814d21c680c69811a061a40fb80f53c37b817ba19a809a9806a07aa40d5007bb80aa012a4315011530eee005487ca03ca7f039406ee870a40bb833bb061404ee807701f270de406e4817207b760edc06dd0ce40d6ef056e016e833240990319304640fa4873703d2703a40da4833702d2603481d4906a4026ef815206524129218dc01498792039240c903493829200924389008930c240424801203e27823701e243710171301c40ec48362016270cc404c4806207a260e8806890d440544fc051039120c890c440444c01103e1207081b09c161006121d080d0981420642412100213c3c101c1206090d040504c041038120c080409c101000121ff00ff181fc06fc41be033e3e00dc1ef1077881bc06bc60af01f5d07ae03aee0cf004f10c780fb8c1ee036e20b700371e1d700d7102b80daec16b832e21e700e71c0ce034e20a700271871c031c408e010e3fc00e03f6203b10ed806d8c0b60336201b0035dc3ab83d620eb006b1835702ac405600abbc196032ba04b104ae0c58c11603e620f300531c3260126201301e31838c018c434601463e015c04310f2e800c07f460fd007d10de80ee8e0dd005d10ce800e8c3da01da206d01ad1e0ad002d1066886340234600d01f51072e07a8e07501b5105a801a8c3aa00aa219500951f8054079441ca206501a518094071440cb808a386140214400a03f2307c80dc882e403647816401a44152202901c91832401244112034bb80c4074441a200a230c880088818406847c14b80822081100080ff0c1fc017c2025c03e1c3bc01bc205e019e18278007843dc01dc3c0dc038ba0c5c1ce183380138431c011c3803807d8436c016c301b00eb0835801587f0cb004b0805843cc01cc303300d308298009870e300630861802e8603a01da106d002d0f022e0cd08268403401d4303500d5082a800a870e50065086280617608a000a10f900790f81c806c84164203200d2182170248402403c438388018843440144301100410800807f0783f001f04378017830ee006e081700670704e0002e87e703e76079c0ec103600d60fc158005821cc10dce05cec01800e821b400b41c06803a820d40039d86500250402803c83c1c800c821a4105200120c1880088218400841c00803f020f80078186e002e0407003b03e0580198100c087a001a061d9c0a8106ce0140e1c800c8102400c40c110001020f000701e1b0003010e800280c320002021e000601c34000b3a0a00020187000100410000003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3429849587f6c1572282987218374a605320c916d88d7241a661fb910c8824ac2fe60e6b076d823941b0a0f529ae4c26a41aba288915a485fcc1196092b06558226c12760c69055c82f747e820c15048c82c641c860bf906e9823f43f6520c99aa48a224569217f315c483e0c70912b4985b583b6c19aa0f53050a8ec426a93080106ae834cc709217f3046d83b6c1ea60d85055e8358c4d620e0912248d3445da23449855083a024893398914044e12613520d5d046587f6c57120c6906e983d741232345095c4c26a411960cab044d831a47e820c151b284e62610020d5d0780822041e063e911a184da26129e3b089344c3bb43f6a33709544c291c1c8e0cbb075d8301c102e08c710208d742511309a90fed838ec2fe60d0b05b583b2c5fe13b098400826a41aba380906408224419220ad70bd482f747d223451044d82a6c165217f305058392c1db60c3b07a98374c2f461fa305844e0261e5e28098400835741d020f0314884bfc618d20c15066a49fc614260b529df8c250c15992bf184a58236c16520c0904048358a6be31fb51338497c610022dc107404a7c61aba0f5d046e8337415ba0edd1f988ac4452220d2907a482004132e0e809a78c22ec13760cbb06dd82e9c142e39809fb8c301c1c0e0cbb06dd8329c114e28e099b8ce5c44082308106dd8229c1d4e36709cb8c301c1c0e0cbb06dd8329c114e36718516832b24ce30ead19188329c4d0220409138c2d743f6a2fc10fce82e9c3f4e0cbb06dd8269c14ce1fc70736834f413fa17f495d8c232c708133b1872682dc477a20d2696d8c3574157a0c4310184e6c613523d9106344c6c61c960edb1c2883d4a5d6326b117688c1424d630dc31fa08aac640420dd29958c32ac11363f4106fc4b2c62fe60e5a9a58c3b6c2fb617f306858232c1e9625309f98c200413520a81067882bc43f52086905078343c7ea12d3192488da444a633c9105944e4c616a60afd076d85fcc1b353e319840836ec13760a4105a88ca041ee13231984083ab478630dbb07534b0c613760a409a18c3d241a5124318bf98252a70630e0905048358a60630ea1077c480c61ea60ab9076d85fcc125527d18fd18374a77a30cbb06bd4af461ee20b7b075d8389c13192dd184a4831a26ba32c01045a49746173a0eb10bcc4a746135209f9077c83c641a612ed186ae82d4c1ea608fd0609827e41556080b041d8ec4269a30bf3060585fcc14160edb061d8bc427ea33e9104944bd4679220d289ba8c374c18261fb29da8c346419a92b5187408392418d1235186e983b6c5aa317f30fed4d5461cb60d5b0bf98282c3fb60ddb06e98304c16a53651848c837e24ca30e8106a487fc418d1325185a983acc1ba53c518bf28321410893451850a8370c60a1385184318318c1611305186ae837e419560aab0bf98202c1db60c9b1d084ce4611a20f6891c8c284c3f653d9186ae8232c159625918bf98282c1db60a9b1d08486463f720ab89f48cda4456212e9185098374a6d23094b07a585fcc1a161fdb0bed8bc42792309a9052c8216418d12491846583b2c2fe60d0b076d838ec5e230b5307a98304c76230c3306e94ac461aba094b15b0835741e960d0b055e85f6c1ea5291186ae82fcc121617f3068583b6c13363a1187a982af417b9321185138389c19760ebb06038205c2f4e204116008297240230ba306e94ff8614160a9a97f0c335416960a0b07b54ef862fe60a0b044d87f6c1ab62ec096f0c200415c20ee107404e78616ba0c75043a829041a7a0df5047082ff410193ae185ee8218c1ea532e187c883a0245c30a15066a4f386123a0be89670c2414186d34e18769822cc131938e1844d82f7251c30a2d04564c38617160a4b0bf98342c11361fdb07ad8bb0256c30bdd19b0c5fcc11352361848982f727ac317a307a94b5861ce20b4b05058212a72c33e6104ed4a5862fe60eda98b0c3b6c42c317f304354f98610160a1a9730c3d0c19653661863a83bd43fe93a61847d82eec10ce095c9130cb6846102095d06dd85e9c10ce09bb0bfd83aec17760b07047d820641e120a4105f0835c41cc20aa896d0ca6846b430be104088ec84148129a186d48d28467020e5d055482e9c10ce0cbb05dd8301c11f60f69074c835c269430da914508e28666420f689450c36a417320d9906b882aa41ef6272186dd85fea764309bb1590c36ec61013321860388c8619760ba704ae4b4861d8e095d0fdd8319a72430d9d0fe94a4861ea208d107b74848617820a409f10c39cc3fa52e2186dd87e9a6c430b5d04b385f9c1a7a08d304fe82b4a7843080104d483c4411220c709c10cc6041ba5282199608389a60430a5106344808615360a0b061d4bf061e6a2c01042e8ef06102e2bc1865d82e9a67830d9d0fe1835327b8308330fe94b7061aba0f031ba0497061aba0f031ca04a70616ba0dbd043e82b4a7d830a15077c4bb06630222c09b60c2004680209a89d60c282c18152ac1875d8361a65830ebb0bd348b061aba38c104418fd0449830f8306e94e3061aba0ca30781883061ee60dd29fa0c3574110624409ba0c357417e60c0b048585fcc14160d0b072d830ec133632409ca0c357411960acb076585fcc14160d0b072d82a6c1c76324198c08374c1ee60f830651891061d860bdc9c20c26a4135e0d2f0634481061b520d5905ac83da26f030c590418839c277030e5905c8825c267030dfb0bfd832ec1b7608170fd38e60658020e5c94c0c338c1a79318185b98370c19453e81862182f725d030e8905204da0615720ef89340c32ec180d3a8185898371255030b711940c35ec11f60cbb05dd8205c10ce2c0104ae4a20610860bdc9840c285c58023b009f80c26ec2ff60a4105e482aa276031fa704ae4ac0612ca0e25066a48c06137617fb055483aa41792390185448290252030a05057c4c406142a0dc305fc4f8061c0e0b711b00c3ac41ed12601864282e1274030e05063c4a8062fda0adf057f83bfc5803300107694d0061d020c6906058282c159530018579827cc3fa5) (ReplayFast.packedGroup 6 0xc6304048282417ba0c6907408330c1c920afd0650834a2762b080104d4835741b6609b306098335417ba0e650631831a4774a0a090740839241a520b21054c4a8561aba0f5305a98318c18260bdc9a0ac318c1a260bdc9c0ac384c16a5281584d48232c10d6377906344bf96170a0809063449f9611960ecb0bf98342c1cb60edb071d8c944194525e5865587f6c654929e585b883dc4116238689f72cb2c419452ee584d483b6c696217f304048aee265cb17f305c5839c279cb0c230fe94b39616e2200504588290271cb08950558822d46a8a0b709fb2c232c1d9617f3068583b6c1c760f5305a985e8c5d212d65866a82d4c1b6609149cb2c25cc3fa52965876d830cc1ea52165860a8b2927ccb086b0fed827144ccb0e1306e94e996162635c5076d85fcc10d61fdb187c8271248cb0aed1d908a1966ff20a409832c36a41ef60e07194c4be963f4626a519d283d4a774b0f5306228ce9613b6080b0fd54f6961ac20e6104024d6961b520b7107b8822c41562211890d2c2dc41ee20e610fe0829024d4b0f250fd1825941f0932a586e988a961b863ec09e52c33441ee12ca584188316415f20cab055585fcc10160a8b05c58396c10760a7118c08374c1c860a4307284b496179a0b7107b8832c412a20a409892c374414e12125855483aa41d9239009b12c26a41cb6095b0bf98202c119608ab0634831447401242586ad8ff1414160a131e8c480961afa0bdc9fe2c396c1ab617f3050587f6c1bb63d6106e948f162fb20a449ee2c3b6c77c20dda9ae2c349416260b529ce2c3aec16f529c590028354416f62ac104bc4bb163fc636209b62c86146e0a09b91ffc8ca14510a0cbb05338da141cf20a7904108fe12618b0da91840836ec2ff60aa906cc826641cba08b5063387eec1d8d2d45861a8ee126a8b0ac705dd823ea728b09a9053183d4c1db609db06ed85fcc10160a0b046583aac3f560f6b063489ba41cca0d091e2883352608b0a6f0792838ba7f0b0b5d06068a8141b7a0d3c9dc2c24d458020817070b832ec17760dfb04c383a1c1d5209b91ffc486161b0e0ebb0bd38cba26d0b0b5d0fec83884540a0d3c9942c36a43f8e082706dd82eec3f4e1ffb1f824a2161b520dfb05d38fc1619520d99072e4dc1646420a869382c31bc1b5238a105ae82b441e122c051e02832ec150e0a6704dc829e43fb20e21069e8de64195e2a0585ae87fd41bfa0c0c9e02c341c10312c0586c383aec2f4e095c9c02c35b4157d28059a688a442600b2321045d480161aa20f709ffcc7f0418420a789bfcc3c245a3127f98782830ba77f30da9045d826ec19760dbb06bd8381c1ee20f5107b44a7e616a60edb0bf983aac10d6088504e249be61e0a0c369d7cc26a42f4a0bdf04798335279f30d0b0bed4b3e6100209a905f98232c51f33c5907404c3e6102a0dd2907cc7f1c1b761fa71d1c4dde612921fe507624ede63fb6282895bcc342c1c76237985218374a7af324c105ee4b5e612e20c51186c495e61aba097d079c4a5e617160c4b0bf98382c3fb608eb1b4c8335274f3080b07154a9e612160d0b04cd8a20278f30ec70fdd8319c7471247986ae82e2c2fe608431c70481e61e420e809fdcc20041d0209e113dcc2fcc2fe6088a95dcc232c18d133b996dc828dc1a0a0e3696dcc2c141e0a0e6e92dcc2fcc181617f305058252c15962f50975ccaf64186d36b984008326c1d36099b04058382c1a160c6b05d58242c517138b99e1c8200251730e81044282d241d893f3986ae824bc1aee094f043785ebc135e0f2f07578249462720bdc929cc250c155d393985948302468713139941c829647c73089b141c85fcc18122d689d1cc37b412b92a3984818340c1a7922398571834f278730bf3107483a0268730d290594835247531283984d48226c153617f305058252c15963ad89decc266c17b92bd98582828ba67b3089b054d85fcc14160e5b061d8c604505129d9845a83d1c158e0cbb05dd8e46411f60f709d6cc31a479220d49069448b6610021fff042882b0411820b1d05964a366139a0cbe986cc39c412e237810be883e446d81275984d48970418d2378105c58292c2fe60d0b072187f6c1eb6382098acc20041136099b0bf98342c1716090b0738825c42fa232e09e2cc2f4418d12c599d60830ea68b30b5d07698264c17261fd3069e8285c5f330dbb04b34de666932308093ccc3b4c6102095d06dd82e9c6c420cbb04718205c3fa53999865587f6c62020dd290ccc2d7419b209d907224da6616e620c0934cc39241d013a9987a4838246d81329987b482ac416e13c99984087fd469330dbb0fe349266158e08b49c4cc36a417da1ff50be38209c19760bbb060387fec1d520aa90444887a27a330ddb05a94b4661d52351993908c2024a3322e905204e4661b5208bb0603884661482095107b44b86613c60b430659498661b520f7106bd82dec11f60cbb075d82eec11760c0707838205c160e086705208b00447d20f69058a827244ba123e987848f7a61da60819052e83794724139e9843182f7253d31fd306ce8297243d309c907b44fba612860c2e9774c3844195d36e98666830da4dd309a9072c8316418d132e985ce8397245d30da9045d826ec19760dbb06bd8f80251d3338105544c3a666d208009074c20041aba0cab044d82f747e820c8319b4cc0c41bf123698781835727ad309af14344b5a612960b289ab4c3bb41cea1ff49cb4c33b415ea0e6d04d38369c19760ebb05d38305c73012a69840b8285c19760dbb06bd826ec1ee2386985a88290250d336a904cb8eea240d332b10bf983b6c1ea60c3317584eea6792208cb076585fcc1a160edb071d82d4c1ea60d5d0781830cc5d213ea98fdd8245a5d530cbb040b4daa610020d5d1654838041e020edd06ee8da22595328a906ae83c0c132e27289454c20041aba0901044082b7413ba3b089394c20047d220d2905948c0a43fe229f1122483b0c69a20e8104d083684154239310609888a42fe60cab1a14827e244530edb07a9830cc57e1)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd429a61c20041aba3d6918a18374c10760c3b051d8202c14160e0b06c582aac15360b2b05ee82ae411fa2ed105908a74262870a15150a8304c1c260c9b054d8f64410160a0b1e4882aac1a56389d1b404910e11361fdb19064a10e13520d5d0fff83b6c1bb617f305058262c12560cab044d87f6c12761feb06ad82f741ba60ca3050a8304c159a09430fd982ae4656230e9044c834c27907080104d4833c41de208449c41c3d4c674a08449841c7ffc18c60f53076d8376c2fe60a0b0fed87fac1ab60dd318c08210c1599250384338f80c17760cb11081c23ec16e13e0385d38219c19760bbb047d82dc41ee20eb11c8c4f00e74c20f709601c2d4411a225189201ca5841135380386d48205c142e0917065d836ec3f760d7b04dd8241c16e22d251b004f7f61352086506424d7f613521fff074e8386419320cd490fec7e8c14893efd84d48286476a136fd946683cbc55f93afd9d308a79255fb2c3d07a983b6c13b60ddb0bed85fcc10160a0b068582fcc131608cb049583aac10d6089b0fed824ec3f560f6b06ad83d2c46d223bd103e891f4190a267d04cb8e9f24cfb0a0519e64e9f61002333519e68ee9414122729045083a0248fb080104d4833c415e20e28903ec2954777a3fed077b8329415ed3bbd86428f2441f0a3fdc91decd8f4457a09391cde8265c792139bd84cb820041d023abd04d48d2c41a521ff116e84eaf610020d41195ec23241c5122bd86ae82f74717a0a0505aa883b2717b080104cb8f24441da0c39140485f944e520ee1066a835041c520f8310c882b1412920dd31a288370c63020d3105c687eca6c7b080104d4833c415e20ef1071483e5475012c3d96768af72687b094b07a585fcc1a1637dd0bed8e0527fbb0857065283e5a6fbb0d5d044d87f6c47292bdd9cae8265c666a0d770bd7835744dba3c91046585fcc1db60b53047e8db761c263f94936ec20041aba3f5d047e82b1461ba3e91061c8b2a450120d4107144c3761aba0abd19d64fd7616a60edb06ed85fcc14161fdb07b58b574102a3b1096aec33541c66272d06e94e576100209a906ae8298c3f460c630bd78cb346fda3b1d1c4e83df411fa355112488da4419460b53076d8276c1bb60bdb19e685fcc10160a0b0705838e43fb6093b042d83dac19160dd3050a833543f660e650532836141a860b2907148333415e20b1904f08280418d1389d84008357417ba0c9b0405838ac117208a11cc44ec7610020d5d07ca829547fda221d0bf983b6c16a608fd05ee8326c1536080b0505838ac159608b906808f242443b080104d48232c14563c910448832441a0232b1069c4ffb610023aed04d44dfb6100209a906ae883341ba60815070982d4c1db617f304358206c1c36089b05ee833f479da32ed1d76c33c41de20b849976c30b4119217ac9e76c3a1455992ced850282d54172a0c5506bb85ebc46d920ed840083b6c2fb617f30685828ac1e9631cd079c48db6100209a906ae8bab43f460ba305198265c666a33ad05a983b6c13b617db0bf98202c1a160bf3046583aac10d6089b06e583d2c110a0bdd06e2824e412920e811d5a831a2675b080106ae823f4158a0bdd044d8326c2fe6080b04a5838ac5e592ead9a968ccd410020d5d13968374c3fb6083b0bf98202c12960edb071582d4c11fa0ac51796c3ce411420d289396c384c16a60edb0bf983aac10d6088515664d4b6645a0dd315168384c16a617db068583d2c605a08c504c2838a2545b3fcd06ae4c8b61aba083b10668202c679a0e2b05a9823f41671302d86ae8fb347f9b33cd05a98a85411fa0c9b1d3c82ce2679b0801076d85f6c2fe60d0b051583d2c1a7231cd8450826841a513ecd870982d4c1db617f304358ab3611920dc49966c5eac3f5617f304058226c3fb609db19064a3361aee09971ea6483361aba1fdb061d85fcc14160edb054d83d4c682a0b529ea6c5ebc59ea32f507978b134792208cb056583b2c42aa17f305058342c5f4a0edb054d838ec64192c4d8400826a41aba1fff168683d4c1db609db06ed85f6c2fe6080b05058342c17e608cb05e583aac11361fdb0fd583dac3fd60d5b07a5832145f4a0f851dd28374c18aa0995073282824762a0c690740839241a522de1065082c8415320bb3054e8e4c41946288105664b4363f460c63110683214521b0eab06d582eac2fe60a0b070583b6c18760e9b1906ca8541ba5220d84d48357463ea0b53076d85f6c2fe60d0b04658226c3fb6093b07a582f741ba60cc31eca826541cca0d850fd9831a416320e2898fac284c1aba0dd3061d8282c153623609d7ac397457820c06997ac2d144a6a2fa51d324b3d6556a333507978e1d41ea60edb04ed85f6c2fe6080b068582fcc1196086b044d87f6c502a0dcb07a58f2447cea099507b28f9927ceb0d5d1d3a8344c1c263d789d3ac200453f20bc5040a82d241ba60e8104998ead270eb0801058982d4c53f20edb04ed85f6c132a0f95040a85fcc10160d0b05f9821ac3fb6281506e583d2c178a0dd305a4828cc1d023ab59c2a82002556b08850755836ac175617f305058382c1db60c3b074d83d4c16a63b3506e98384c66693b3585d18f4d4666b092f0652838ba7a6b0d5d068983cbc17b9253584d48855479223835074282a141cca0f53063483b6c2fb617f3068583aac1e960c8504a4838a2706b39d51dea8384c5aaa08150bf9821ac4fab08c90be24ef561d3e0c85075582eac2fe60e0b076d83a6c542939d5956a832141d560dab0bf98282c1db60c3b13e883d4a55ab09a916aa85fcc10d61fdb06e987e8c1ea609db040587eac148a0809063487f9412920b130be24cd561da60817058b8e5925aab094b076d83d4c16a609850662838a242ab08cb056583b2c2fe60a0b068583b6c1b560e3b07a982d4c190a1fa313324e1563fe20be904a082ca240ab08fb16724fe561aba0acb07658282c1a160a9b071d88e5640220bdc9ecac200413520d5d05a983b6c13b617db0bf98202c1a160bf304658226c1b361fab07a583e14170a) (ReplayFast.packedGroup 6 0xbc91b2d8217a4bb70d5d076983c4c1ba608330fe989b6c11260bdc936dc200413520da9076987ffc11360a9b04cd85fcc14160d0b05b582b2c121626e907408390414820ec907b4823a411121fe90634822d43fca0e73158083174113d3e5b8fff833fc6cb70dcd18404996e1b521fff0690829041e120f6904e4826641b32305b1f4d833fa60b70d5d19cd8328c1cb617f3044d82f741126092e99cdc3b4c11860eb304b98f7041ba5259b84038ca6c3f7609030ff38334a7d370da9075482aa41e120f6906cc8317265370b5d06fd8201c19761fbb053387f9c1a7a0d0306694826e1aba1fdb061d85fcc14160e5b054d880941945231b85ae822ec2f760cbb0fdd8379c1ace2a3906694846e105a30809f0dc7f3479492e1b8bf38fdac12060cd29d0dc29041b92321b878483da2443709a904b28ac041cc60f450ff2821141a120c68900dc7f442fa217c297f5c21441e1937eb87c8831e24fd70a2505d282a94134a25eb0537881ac16261f9e92f5c35741afa0ca3072d8356c2fe60a0b0fed8376c43560d13060983d4c3f3e27d1060f4d3ae1a4a0f25077b88c0415ed30eb84898284c6f553f6b85ae8259c2fce0d3d066982ef411a5336b85ae82bd4133a1ff50406839742f7a0ba7069e832ec14cd3e6b84fa829025cd7099d1e354d9ae3f6a0e890ffa8a9ae16c20a409935c7f141b2a0bc49e35cebd41b52099d147485f241b92246507b4481ae6f5609d31155835726f5720ab1a5549eae18760dd29dd5c30cc12660b2c99d5c7f4c2fc62e609ed5c26a413d20ae90596496ae179a2503072e4a6ae17e63eab0605486ae11260a5e9f55c5fcc14160e5b061d8da6419452aab84a083a0265573551106548aae17ba3d131f728226a69570d5d06e98a5942fe6089b1215482ae1aba1fdb12c8830ea6e570bcd1395c940c12b93b2b85ee8330c1ba5332b876d8376c2fe60a0b044d87f6c1ab6292b9e158328a62570b5d076983a0c1b0617f89b15c7e9c1ed20b9d062e4a8ae1be60a6e9915c2f7419860ca29e15c357413860ac31ebc490ae1f060bdc9c15c80ac1b51282b85d2829ba60570b750656480ae5f9638a09fe5c31cc10a52fcb84dd85fec15520ea907648ba0267970ed30549821cc197208049ae5c36a42fd20ea904ae8b8842ff521cb8486829327d970bf50411839326d970da90bf48f00a75972d1906dd826ec2ff634ca9e65c32ec1af621a49a65c2aa474c221a49c65c3b4c7006250314f44832e7a260ca29fa5ce394116a29d90563822c41776210299a5c3aec1575234b99608345a7a972321040b4b52e100209650fd183d4c1aa60a030589832144d4a0845076085f6274970d5d1dd98c92e60960d5c9125c384c12920d530714826141b89384b86ae8a85460970a03060182f727f17247d063b4be2e102e0a17048b832ec1b761fbb06bd826ec120e35a49ac5c26a419aa2e8b06e9820541c2a0c8517f24ba2e3f4626a506a983d1419092a8b910988fcc106609650fd183d4c1db609db0bed85fcc10160d0b05f98232c3f560ceb050d83d2c79060a43160583a3c172e0eef07a78f2445be625031c018b00413de095d07c183bb4126637f305f74b02e13620b7106bd823ec19760bbb040b8219c58023e329bf9c200412120a45059682d042f6923f394868cb3443e52df384008d2c41a522ee5050489a6263e71fb50646487ce13520d8d11d983a3c172e08f7077783d3c7006250316008a1cc1ba627f1076d8376c2fb617f305058342c1196081b070d83dac1e963c9116398a9cc19aa0e650634829741e3a0a1306a482eb41c52090906164a9ce13520995040a8385476c52c73853182fbc12ba0eed04f74a1ce1aba1fdb061d85fcc14160edb054d8eece1ea60b53063188d82476709b105b8835ec16f608fb065d83aec17760c07040b8345c158e086716008f8cc10020da906ae8b8cc14ba0d01064b83c74173a0f6906f2822d417ca0d15042b823246b8a0b13076d85fcc10d60aeb070d85f143f5a0cfd067a4f8ce53d20ed29719c200413520da9052e83c74173a0f69047483794116a0be5068a8af4c15e20ef1077b8d71416260edb10b08371257a70c8f1f698318c1ea60edb0bf987f6c12760dd305098ad4c3f653ed39e898f34c2fe60edb07a982e0c1b460de506594f34e13520d5d04658226c3fb6093b063482f741ba60e15060987ecc1e3a0a5c95a9c26a416ba08c31e8982cf418c60f53076d8376c2fe60a0b046587f6c1ed63c9106e982acc2f660cd50632829941cca0c69060c8de4c1b6a0bb50777826c46761379385ae82e0c10863193066c83b641e9e0b4f073c826c41b0e39c505b84c64e1da6380312818b0043fa62c9305b883dc413620cb11601837ba59270da906bd82dec19760ebb060382c1c19ce0d1707b48a48412ba0cb31ef483cb42fc53d1386ae8d84c1ba61fdb061d85fcc14160edb054d8809416a5361386ae8330c1d660bdd120182d4a44273e911af18e04c191e0d7716d14e04e100209a906ae82244192234e30bf983b6c1ea60c6313588bb4417ba345115584d78e12ca1fa307a983b6c13b60ddb0bf98202c141608cb075587eac1ed63c8304cb8838c191d34e3865587f6c1ba60dc3050a837e241c709a91e48833542fca0c151db1c321418d20809042248d8e13520d5d076d8276c1bb617f304058282c11960cab044d87f6c1276085b07b58356c17ba0dd306518285418260f4d0fd98350c171a0a9d05328cac417f20c69066a82ee414720ce913004b68e1aba3d691f9183d7418c630831ec883d4c17863c91076d8376c2fe60a0b0fed83dac1ba60a1516d88335460a20e6504988e6c27e471fff135888f0c1ea60b5312218298c2fe6088b04e582dac2fd60d1b0fcd8396c194636231df88d30a6c4708010fff83d341a860d1d053289f0c1ba60e3b068583b2c792228891d5a8278410120f21071449f0e142a0c13066a8f644792123c3876d8276c1bb628430bf98202c141608cb0fed8216c1ed60d5b1e488374c19460a1507a68335414ca))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x981072087f0415120a2118228a8143fea2e6b069e823d46eee0b3d11e78b3844f9e29f713c749f3e579e08f31ae74af3e1afe0ccd043b48f3e4b56261905ce8f3da6b9f0da90769887dc45ee236904a78b63c79ee0c1906cc8c3144b560c651add832ec184e081704868d99c5f1e354f1ea78355c163e0ab71ca7835b4728a08331e72837ba7a9f0ccd044b8e93a6a9f087f066683ada729f3a4f058f8d7dc156e0d6d07a98915c419a30f89d27c26a4199a093706b68fd9414c635c506348276c1c3a080b05868286c16592f8f869b83334173d278f8537887dc45ee236904a78e63c5b1f332115a34d63e19462cb1132b4e63e10020da906ae8f3dc1b320e991add832ec184e0d2704868253411860ca314d58396c1ab617f305058226c1b360ddb05ee8f43c1a26350f05a98fedc1d013d0f8bcf8b43e1ada24249a87c344c12720afc9c87c36a45cd6332107b48e29c1b32099907648c3141cba0a4105d385e9c3f820a211b30832ec1d763f850ffa83e4c1c4e0a8d1a708213466a92bf785ae8290416c237b69efbc374c1c2609529afbc21fc14c60b1e9cfbc3494125d29f78479829ba63ef306706d4487de10020d5d055a83ad4107e0e1f0531835b4672d22f7983b8865a79ef0da907b48301c140e0cbb075d833ec1df60c4904c0820a26eef0bdf066f823cc1ada2d9699bbc36a414d235769ebbc39c455560a709abbc36a41da635370ff4837941d520dfb0bfd832ec1b7608170fd38f1dc3fa522778fe683dc278ef2dbb06ce8317268ef0f251e2b491de700a1fbe9c3bc32244b0e0ea8983bc27fc1ada0b7e9fdbc2f5c1ada0f569bdbc20343fea17bd07ba4aede1e1e0d6d040748ede14ea0d3c9edbc9adc12a60edb06ed85fcc14161fdb155b8356c1ba60bb3065149ade1c26209b06e94aade1aba089b0fed824ec17ba0dd3066187ecc4cae0f13052f482de1aba086b0fed824ec2f8a0dd307be87eca666f2a7906ae48cde3fca0dc49e9bc332c10160d8a9a9bc855c5b76213707848d95c1d51213793f38a0da7c6f09a9046582bac1c361fdb049d831a41ba61fe5064e87ecc3f5a09c3067a4a0de16ba0ed31ae58b484600a08b505208d4641d520aa90444832241cc20bc90be48c20412ba0dbb05d385e9c110e096705738279c19760ebb054383e1c168e0d87106b85f747ed60a7304294835e16ba0ed3069e8d88410722ec50599835e417a60eb91ef385ff44bcd255786058a6ac141609c313d54855e6f2e0ea916dd8d95e4fce3518932bc357411361fdb049d8dd4417b93c5787a982d4c18c62fa6922bc3b6c1bb617f305058232c1ed626e9066a4de5e1e12088906448f65c5b75339787a98e5841a593d9793f388a5a5b2f09a90bd28219419be0a1f05318e20a432f09a90ff68307416fe0f1f053183d4c72c2092c914bcb484600a095d1840822d414820ba70bd3836ec6a320cbb075d82f1c3f8e0967057382aa4150e0f8705a38349c102e0d17073082d846c2e0cae970bcac041ba5361785ae83b4c3fea080d1c0b85ef41eea0eb904dc832546755381785ae87fd4101a17bd069e8cf041dfa3de693f3c3734195d3be785218af9e6556206a99f3c28dc12860ab69ef3c2f241ac217f9074a4979e16ba0ed3075482aa41e12088906448290412ba308105e482e9c1b760cbb04fd82b9c2fce3f6b060383e1c168e0cd315b383bf44ace0bd3074a4ad9e16ba2d67046985f743fc52d679fb5836ec4f752567875482aa4447625bb1733839842ff12e6786b0820a26ccf0da905ce837341cba0ba70fd3832ec1b760d270bfd825341d320aa89833c22ec180e212507b44be9e102627eb104d87ebc3ffe3d4705ea830d418de30a70bf682f3c19fe2a0106f98205c142e091704ff832ec1b761fbb0589837ec120e1f9f1aa38e29e1d522b4705544c29e1b5e0b5d0fff8a49c15b209d90be7837cc5802082f060b82c4c1d760ccf06a383092524f0da906ae8951c5b760df316008205c142e0917065d836ec3f760dfb04c3826ec120e0ea9055485fc4568e2747052f82f5c1e26323b04498374c1afe0bdd044d82a6c2fe60a0b0bd582dac15960b830619834cc1c860aef1a6382a7c798f2125044483da2698f0e250522821141bb20f4506bc8335419a226e9043b49d1e1626091319a34ad1e468e0da899a3c881c40d52347951d8fc027a8f0c6f12a38c51a6a8f0bed075f4951e3ffe0baf14a3c2fb4195d314786d78353c6f762dbb06ae889ec17ba089b064d82a6c133617f304058282c1a160b8b0bd582dac1cb6091b052d82b2c12160ca3046183acc195e298705548961e2ff60dbb1b2d4a61e1b520a491afd8941c162609ff05eb8374c6476083306bf85f3466423f0707b4826641b32335515e0839727e0f09a904748db2c11120c890634821dc153e08ff062c8389444352507975d826bc1ba6206b04198290c1c860f2515fd8b01c1c0e0dbb1103c24bc460230449603c36a4500e09c905e48b0ea500f0da9060f82e7c12de08890be683394618a0f6895fdc26ec1b763c7b05cf8b7ee2f9a3b209afdc3aa41bf60bfb0bfd832ec1d760dbb045d8301c102e0b070fd38846c64f634fb046b89dea69f70da906e98290c125e0aaf04e482f242f9a286507b449dee100209a906d482074183a1f9f04db836b413920bc907b4829041c820e81100d8328418e20d9106e688fa264f70b130537489ee12260a6e9e3dc3b4c1c0e0cc7050b87f4c1b5209c9078a83da43fd208b49bddc92ec195d27bb87698331c3f4e0a17045a8f88418b92dbb8fff82eba6b770ba7062e496ee1b520f69041483c241df6334b05204baee1aba0bdd044d8326c2fe6080b072d82b6c19460eb30649492ee1b521fff170d88c6c1b760f7b07038331c3f4e0a17078b8966c1d520aa91b2d8335c19fe343b05db886943f9a0e7f191d8f76c10be0a41151dc27246435323b878988de244770da90be48e86a5877321b05204d0ee10020da9132d8f96c4bb63ddb0520839041e120e8107b48a6ac13320d9919cd4f76e3ffe) (ReplayFast.packedGroup 6 0xd4cb690c8da4ea414d219ff08c92aea43792116bc8c564c58230e0bc90c39644dd2275905658282c153662c0b090c200413520a7107c8831441d020c6907908bbbacc430d5d05c58212c61c217f3050583bac17d6179b0506934041cfa0c4307015308610020e8113dc83782c8432321069351086df822828bc10c2d7412ce17e7170d8e7bc172622390569500861eb20c8ebfe0cbbfc443d5fc1919083e1adf830d5d06518330c7d0157c1861d838ec14160d0b060583b2ca7814bc184b8839c4a783080104d4831441f2228f8aee0c200413520a9b04cd8282c1a160acb04859670618d23b81074052706131e0a4f04479cb041f1d41c1844d82a6c133617f305058342c12960acb0485895faf58309710738831441f222cf8b960dd304bd020c8eb160c3cbcd98142c197488354af98308012f2083a02d983324b0537533063f8e341eba60c5f34703e30811d90836ec3f8e7580b460c2d741da66b4105698334c19c60f63069e8d16414ce0e67065d83aec174e0ee71fe583172d6830b5d06f382f9c19760ebb07938299c154e0a2d069e8338c1aea08acb2a0c2db41d5d45418fda822b2f2830ed30779833cc3fa5494184c690504144e2ea916005050612ba282104c65790610020b2906948a5fc154232e504655190614ca0cd4bd20c36ec3f8e6a41ba2083aba9483344905145c90618c20804a920c396c1ab617f3050587f6c1bb63df6a620c2a94714d74418fda85fd415ea09f5109089a22b08348413ac05a106134a215ea420c2d743f6a1ff5150282bd41a7a0a2d05de822b29f030a41063a8da141da20920a3c0c396c12b60d5b05ad85fcc10160a0b07058232c3f560ddb04758886c12a5758185ae83034101a0875063a8a47c1a7969819d908887a93030c2938c0c2c4413020d10b0c0c232c4fca17f314b257a065bf6221eb740cef046ddd4e8185e68257461022e6b05d38219c1b760cbb05dd827ec2ff60c07047d82aa4714e0d710658820a2e903082d14ff552062fe60b9ab240c2bd4133a0e5d05d3832ec184e0d2710e5542061ae608f3072a835541eaa08d51b4c87f6c18760e3b0bf98282c1a160b8b04a58272c18160ecb065783cbcaa015d0187ac9b4067642361ea680c28c417860f8caa80c2cbc18de1faf0457829bc1aee0b7706cb836bc1a9e0ded30008bd7c186e08d9135f836941d4a0ba50717824bc191e257f0400826a419c23b0106dd826ec3f8e0967158f83abc12120e290790825241d020c6904a08387417d1600193ff8b784191e0f5905d28b7fa4fff080104d4839c412e2085105288a3e25bff0ce11d8f4d7fe135237811810825c253ff20f917f78a3fc683d3eff841689afa5dff08bb065d82e9c1b9a3a38957fc8584129532ff84d48276c6962080b0774825ac11c938ff84dd8a3fe1b762f3e987fc37ec120e337e9fbfc34a46cfe0b289bbfc250c4ff1277f86a082d0414892b7f84218ef9a66ff09ed10df48dfe170e2b5f077283d4412f1257f869482ca452ff080104d48202414122b50973fc7eec120d367f8400826a41e922650953fc3e0c4aad327f844d87f6c78553c7f85218302c666e29ab05058330c4f55307f84218290c76553fbf99bb8d9ba5f7f0a431ecf8374a4f7f0d5d04528b6fc17ba0d7d0661892fa5b7f0d5d07ae82af42f860eb304a94c6fe5d7e0c9690dfcae7c1d513ebf85d28987a5d7f337712374dafe773e2c00935fcbfbc41f22c1f1d804cafe142e2f8b06dd830442fc22c30925fc374c18660952945fc328c18863f40905fc2734703e373e979fc2f346101373f84ce83974174e1fa7065d836ec102e17e71a9fc334c15a60b5d076983a4c1b2632ee9f1fc2d741da60ce307b18e8fe1a7a0a930fe94c8fe16ba09670bf38334c15a60d9314c04e0fe1e9230ee941fc26a411360a9b0bf98282c16d60acb1e488bfc257bf08b7041685f7a47bf1fb31aef890c4127535df8400826a43f660d3b059d83cec10160a0b068587fcc199609ab053587f2c18d20949054c85f141452249f07508221414120e8097afc30dc105a0cae93afc7f1c683e0cae95afc36a41c0e0c4707b48225415621ff892afc210c533d395f98af8349414dd315f9cfb8297a42bf279f07544f97e139a0aae972fc200413520cc9048c8f5da54bf0b9d07588a3a467020ec9075482f341cba34f104338290417761fc1047d835c24f3f3cc706d44ee7e179a380295cfc36a45f960c8907b44f67e1496247906858330c1eb60ca294cfc357411960acb0bf98282c1cb60a9b19154ea7e10020971053882c8416613c9f86e68cdaa593f0a6504224d27e12b20a28924fc20541b89389f910f8a27e1b9a3b20984fc298c12a5209f86e68fc7e61023b2106dd85fec623d3b1f86e68987a563f0b5d1cf78b47c476e0c0c968fca81473de0e7504068a47e1bea0a40988fc887c1d520c891c154b87e73de0ad29b0fc887c4c3f20f915908d07a543f0d3d04ba82902443f1fe1050882902583f0dbb1a0fc259c2fce3bee9c0fcac8412cd281f97cc834f2603f39ef04064807e1a7a09751f354bfbe764237ef8bf08304414813bef85ae8e7bc5c360ad30406830343ffa0c7d069e4e7be54720b5c94f7c357416a60f5304898e7a25ddf0c15054c4dbbe16ba0ed305c98264c65df0d3d05b187f4a79df0909195e4b3be191e09250497493be62c2326a9c77c35b41eda084e9877c38241d0120ef84ac8b7841a512f6f853785ebc1aee09af04cb8253c1a5e0eaf06478c92c11da08a504ac8266c7c720d0b04858b7826cdf246f0657499be1c360bac9d37c3d4c16a63a4b0fd18f1be14262ab09637c3c84114217c49237c35dc7f5d386f84168eb2c4235306f95db881be61d60b529fd7c35746e5e0aa307518268c17fe08f312d78373461020dbb1c15496be1efe0dcd1840836ec1ada09bb0bfd82f1c3f8e096704f38394c1d520aa91c8783b6c14922bf70bf9828841c361ff5047a85eb26e5f0dcd1840836ec137617fb05e387f1c12ce09e7075482aa42fe2382b1c8782d7457ee)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4a490427595261d522261046882d441892232118fb5c52614de08f315ec98924ec9230453724ce7dc46020c8ebb24dbfc4b49226e92c049e926db120c8ead24c3adc67724a4986b68390c18862be6b124c2294dfe23c91061b9b126e8920eaea624c23b4c8917449847696124c8930f532224c5e8c10c62be6ac24c3b6c1bb663890bf98282c1c120c0905f98212c59f22de107385de2661d60b53076d85f6cc71217f3068582fcc1e96367f107758e261db634b13ec4c5fcc17e62de0b6c4d822418de0daf0fd78ec8461020dbb0bfd87f1c114e0ea704b382aa4154a09a50497838bcaa1209a90531943c4c1e20d6d1ae283b6c13b60ddb199585fcc10160a0b04c583a2c19d60a1b058d8212c1ed6480904b882ea43fca0e51158088b62c1130c6f0517836bc3f5e3b211840944241b760a35049a83b54154a09a50454821ec3f8e08a707538259cbf82092f071799424aa13584107575942614c650f10651983c411860c2f1ed293e02a2134609059a83414185e1faf1840836ec2ff6311f2bb883aba8c131faf3a608bafc61022c0106dd85fec3f8e096707548d9ac1d5e2d0f3db88328c185e08c32a385e026165e580986479a02618de75f0a404c26a41aba0c691d4f82e447b560ebd0bda5bfc61aba08cb066582b2c1d9617f304058282c1a161f9b072d83b6c14b60a9b071d8328c88423c2b3c785d7c64dd21faf32f8c2abc1b1a0d5d0517836bc610274c11d90836ec18f617fb0fe38229c1d4e09672c2083abcaee20c2f32b882e2c1f16084b052585fcc10160a0b06858226c18b6085b06ed83d6c194678f196df8350c17ba0c3306be8254aa1e347812920583c619460e4306218f6dc4d6e17b311a88c27aaee37b7116008cc8496e17b71848b87eec120e4b7186b69a104988224250717824bc19460e430621883346c260dd2b2b8c341492e2547104618b43c19454971840082d74126a0ed52fe0949c414e20dd10590930841c820a4104fa87fd410ea39e1069e8208c7b49527184008364412824c2106908290418ea3f8520a0551c65d7e0aa905ea830d458020817060b832ec1d76098704238f69414820c75076882d74540a3f85069e87ef41af15bb185bc9a0c42f5e0a6f04799e944eca226e93758833841b9a0d9705ae83b4cd362093d0be99aac2d3630b5d2f58826d41b6a0b5f051f824fc79315eb18fd79aac2dd6309a907388de042fa20c692ee08ee04649625f0b558c338416ee0c6f06d78353c155e08013c188dd04165e3b213a608c2041b760afb0bfd87f1c114e0ea704b383d9c185e0c8f3898828d4126a17d504d294cc414e20941074083484148236c5138254cc6100209a906d4820c42fa20c69074092104664208e90720831241ed20a410764832a2e2630e23055483aa46cd60eaf2918829047e020b611cfb87fd41ada0875121282c0c63020a7d1bd5548c61b520f090544838bc608a4431199083da41ada0c191ca2510c6166a2d44bc18c200c165e74c0b418c36e416ba6d21067085ebcd7a209b506da82d7c147e093f059f87f7c1b1e17cd2de8c3d6479316bd18537823ccf4a276511374900841b520b7730a88310415220e9104c8835a416d20b57076b8375c2f9a7ad119ec8357416ba0b83062182f7492823081053e821d4503d7ad18400826a46496089b064d82a6c133617f304058282c1a160f2b05b585f2c15560d3b061d8242c86a208310be8831a498420d6505a08dfac1c8608f9067c82e0c1ba60cd507468294c1c4e1fb3075d83c742f4e085ca1a8c200413520a71309083e4418a20f1d0740831a411420c1505fc8230c129a2fc132105854611e654e1049a82bccf4a26a513b28c2e2c61c217f3044d8c92af4a30acb269089702d4a30dcd0400826a41aba0e232e888353c99220a7106e8820c42fa20c692610835941c820b413ac88cf64517e0e5b1b1285fcc1ef208f9067c8366c1c860c431a1482f746b1e0a7d060982bf41e3a08f5042e82e9c19760d27047397482eb23080305018c92c11360c9b054d85fcc10160a0b079582dac1a760c3b0721831e44d620dd3047c8335414a61fb3078e82174174e1fa7065d836ec11761fc70520827d410194c918400826a43f620f9106289308418d20d2104509824481220c8eb048c21e442c9409184018c92c1936099b04058342c2f96090b309083c7410ba0ba70fd3832ec1b7608bb0bfd87f1c80c15d118400826a416ba0ed3071e82a0c1d06098304bf8293c80220d910fd883e4418a24c21063482284182a7c1106018280c649638b9064d85fcc10160b6b055582be42f724410be08ccf6442ca28bf0bdc82d6c1c1608eb2208c33541e4a0d25064f8317c46020dbb049383a328023080104d4829c41ba208310be8831a498420d65072082d0493c233d9145f8396c16b636250bf98382c11f20cf90475833541c860d2506218317cb9c22656a4f0c280c6496089b064d82a6c2fe6080b050583cac16d60d3b061d8390c6fd626b106e9823e419aa0d2505298317c3f665ce19f8083c741b760b2704a655386df42080319258226c19360a9b04cd85fcc10160a0b068582e2c1e560b6b0be582aac1596090b06d78373418de1faf24e08353c100209a92330829c4106217d10634930841aca0e4105a08dfac11f20cd504ae828941a4a0ba70fd3832ec1b7608bb053387f1c7e02758105cf51986100209a929e083e4418a261210740831a41e3a0d210450830541cba0af905d387e9c2f720cbb06dd83354117617fb0fe38289480c30a4107548288418196fa199ec8dd044b8230e1145f8396c2fe6080106cd87f6c5d82095b04058372c163645a129e083e441d0208a107218e6628b43080104d48357416ba0ed30fff8388c14e20dd1041885f441b9a0c692610823a41aca0e4105a0835046c4a0e4305f483de419f208f906e982e0c18860d1d1ac782acc13660bdd04ae838b41e3a0a7d057e82e9c2f4e1fa7047a832ec1d760dbb06938239c12f60dc7071387f1c13a2080d0ffa85ef41eea0e8d04c1974861446) (ReplayFast.packedGroup 6 0xef91874822e2d1f30b6b07b585fcc14160bf3046582d2c4afd5f7986d483b4cf28208b50772827941ed21fd30bce8308c2f32097304028f694104a33cabebcc36a413763bf906dd829a460c9557984528323acaf323011cfb515e615662828bcbcc36a4174e0867065d82eec180e08fb3b5c83da2fcf30a5d11a58b862dcf30b3516009d9e61b520817048b8a9a419761fbb06bd8241c85717279868582b0c77b1627987a982d4c53de17a31e375b1e61e963cf914f75d1e62fb63ae0aa3cc36941d4a0e2f1e77824bab0f30b0b078585fcc1016094b06659326280f30ded180f5fee612ba0ba70bd387e9c19760ebb06dd822ec1e4e0a67055387f1c6fde5840a9dcc2c0c2fe963b987048d2c4d37255b8aedcc3bb43f6a0cad1e188c202ab730d5d07a98218c5a620bdcacdcca1a414dd69b9844d82a6c2fe60a0b04a582b2c4a617eb9b35c8ec849c716eb985ee8cd842fd576b98468835c2ad73099d17e059ae61b52095d1f1882e9c10ce0cbb05dd8301c11f642b985b883dc41e623390b65cc2fcc181617f305058252c15964c98bc5cc2004135208d51b4c87f6c18760e3b0bf98282c1a16094b060583b2c16520d2907049ece618122b50ad9cde4e483820f53150a87e8c1ba624433e9cc30ec1c7617f305058342c12960c0b0765895faf2730edb0bed8bb942fe60d0b042c82fcc1e962df2bf1cc3abc195e0eed1840538e66fde0caebb1ccbba4191d563984008f244121236fd16f9838a416822078b91cddd6474de0edb04ed8376c2fe6080b050583aac10d60aeb070d87f6c1b960c2b0fd583dac3fd64bd937ec91f642f627358b7ecdcd6461020dbb04dd85feca6b147d9937c9af6496b20ab6b5ecc94e44ff14bd98fff8343461023b2106bb836ec15f617fb3f6c830dc159a79d9051a91962f3b36be927648ebf4185e0a2f05e18390c18862362bf6cc2004135208cd1374949649882092f058997d64a9b20dd3040a8915c1cca0c690564832743f5a17c5105b82e8419e954d98400826a412ca2b010ff2831a41a12091d05f4887f419820f830bec57d6614ca245727acc20545051775998408ec841c5e0dbb31ac85fec166a4828a5acc333467cd73599b7482abaa6b36be91b9558d66134a2ebf16008205c122e0cbb0fdd837ec120e6840a2acc26941d520aa905448222463ee0cbb06bd833ec138e17c72d2c836ec137621a515fb91966166a1fd532a4569661c0e0a1734208b0046009525984838cc843f760917160057166132e705906b69d166c8925fa92c2c83734139a6ba8ac2cc7ffc1cfe0ecd06df5c1663ffe0baf302cc200413520d5d350c83384e23275990578827c416022bb7183783b6c66562d0f187585fcc19460aeb070d85eb416fa0cf4baccd02641ada644930c085f6c7b8a5fa9068583d2ce9327a99070887fdc12ae17df07678237c137e0bbf0bdf8d682f5337299264c82a5c14ee5298b94cd3264171d529986c78223c131e0a4f07278313c5fdd4c999e488e4e2e9330d970beb87edc116e0837059b836dc2f6e0cb71d908887cf431409986b6826a4c892444930c083b6c13b60ddb19958f714bf5226e90bf98202c1416098b06758286c1636084b07b5839c412e2480905d483c6459f26919866a834cc45b171198fcc823641eb238ef322485f6c7b8a5fa9068583d2c7f165a193d0cd89243fad5a19ac248323ad4330da906cb96fa411e20df105f8839a412d2090f0587929241ada0f773224986047b8a0cf7068297fa411b20f590beb9de2414ed5fe99840836ec2ff60ca9053b9de242fae09b1154056fa6979243e8b5f4c24d458022d1905548f32c102d43e985ae9eba4136a0db505fb82d7c147e093f059f83bbc94920d6d06b79860417062b7f068287f7cadd208b7046c8334457a156e9bbc485f7cb7a20d8ebd74c353c92d20d3506bb90da41ada09a9322491124c3020edb04ed8376c66565fa90bf98202c1416098b044d87f6c19d60a1b058d8212c1ab6442119dc89ba49012744905d49e0241ce20971167c83c6445b20d33122b50da648ee09ef3224834141db60ddb0bf98282c11361fdb06ad9108416dd4969a93487e6411b20f591c77991242fb65fa9068583d2c7f167268b334c36a41da60e070fd388104143a1f9cb934d8924191d52698597831bcd8d1426986068203418ea3e6ab634deca4c0d20c0f06db835b4c3022b7f04df89ba4ef1258093d24829fac0d350a939d4835b4f8515fa986ae83b6c1bb617f305058226c3fb60d5b183f8328ad753247715bf832fae7530d0d18408ec841b7617fb0fe38259c195e5c293a6082f54126a2c01060b83aec108e0d6d32248ccac145e0d5d05ae835b45a1e30eb32248328c1db60ddb046185fcc14166429070d83c6c1ed60d3d059e835dc57ce206b1b09989241a660b7d1afe87eb414920aa90647542a61c1e17b706b6986044dd2778905df8293c56fe097f34049e922f6530b5d07699b8a4c4520a8307418260c1b061fef2524833bc46fe0dbb04dd826c459ca0d7b065d83e1c1a4e312b0ffc8393415aa0f6114e282902dc530da90769828742fde085d252482e9c10ce08ef065d82eec11762054b114cee7c5802272abe14cadfc155d5c298686835dcfb927028ba14c7f54146a6cc8b214c2d7417fa36610402836c41481482999909a102e0530daf069793f24165e3b213ae496f241d5d4fc9861b96ec4dfe226e93c0482cbcf4915bc98bd89cf2497933dc52ea45cf265d720b2f1d908ebf4145d7dc986d793724165e3b20a6e4c2cbce39175c984ae82e9c2f4e0cbb075d83c9c14ce0aa72c205c7266102381f06dd8229c1d4e5841336483aba9d930cd107828e98444ed66c9847694b241a5e0c3726249860479225848a964c5ec41a5e4c491ee28bae44e556cc9879787ebc10de099706bb85ebc1b5e3b2118409d304703e0dbb1cf782bec2ff61fc7045383a9cb08271491ee2829bc11e6734935a4cc114114a6e48b9a4d8d2498920eaeb1a4db524b7620eb72ea4c35b4c8916d49878299524151e)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x55d584d78da62cbab27e728aa517565bc23c7f2e6a5675658de0800b4eac200413526ad50594834a416920949074087fc418d208cb0bf983b6c16a60f5306898db72d5ab0f4b068585f6c16a6599507a950b566d322d5128b2573561b9a28d8b66acf1fcb1aa17f305c589ffc89ab0ecb12af8ade2b1ab08cb0fed9c59291ab090b14d58a9fce4f160d593748232c15960ecb0bf98282c1a160e5b054d838ec52557b558bcc83da2b6ab0d5b07ad8282c1a160b4b05259655286ab327f06515f55616d60f6b047585fcc14160e0b05f982d2c1896595586949b9541651495584d487e9475f1515586a7834bc135e6654bf2ac259c2fce2e1eb72ac200412e20e7104608d122ccab0d772d2a51956114a3e91071456956e8aa0c8f045282494164a08af0537838bc195e092f15909e082e8ab086f0bd79ce54191d445586d482d741da60a4104fa87e842fea0875069e85ff415260d4d072687f4c173a088d07998238c1ed20849040c52e564dd227feb9cade65419c20c3716f08302c14160c3b1b4c8a0148b2a3799292251656c88a0a6ebccacb384d329599586898d0f2d32b080106ae9d394f82a0c012f8a821dc11e6280531dc8fa44c92a3c91046582b2c1d9617f305058342c11b60edb054d838ec1ea60c3306e98e12c157a0d62b24ac357416520d291b3f8232c2fe608db076d83d4c18660abd1c1857c5612b25b15053753c5613520c6905c88ee0410e208cd059856c56100209a904798a1a47d225b390594834a411821ff13d0a85fcc11960c69048c821c41f16084b06258202c14160e0b04b58336c1bb608eb07a98fbf4186608e506218e0c2f42b09a905c59459410e208cd048c82cc47a6e0c68be0ac30dc12b2541514fb966e49fc9541584008226c1536099b34dc85fcc14160d0b05c58252c1596090b06949ef941d014fe5840093b941d024be51f48829baf7cb09a907249939418d14be58594834a41c920b49053796ce4edca45e50bf982e2c1c9664e5058451796135208cb06b5831a41dd264e504258312c14160e0b06ed823ac5ac94ee59402829baedcb0d5d2d7283d2c6d220d0b3a3c56b9613520d5d0594834a418120e4906348232c2fe631b12672c924417b974e5861b82564dec964e58400826a415d21ff11a24821c291cb0b8104208c2041b760e7b0fe382444a4896f65abe2822bcb4ca47650666921128ecb0aaf06578e07c76423081107c8e7bc84d20dbb0bf394d12bacb080106ae8348ca04a0995040a829141ba609bd1dd5827042fb1716597df89ffaa2cb080104d482e2c12960971073882ca41a520ae9046082a84123236c0ad32c28bc76426b253c328da643fb674450bf9838bc171640a504b8839c419ca57c106175e196e94a68f920e09d114195e20f935d282abc78fe77a5059482824f98177a584a582d2c2fe60a0b04658212c4ffd6ba585ae83434703e30811cf7836ec2fce2e1b285282b4c1b4649a507578c8fc3f6a68c10ffe85fd2934b09a9048482ca412960d4b05a585fcc10160a0b04c58232c1d160ceb050d82c6c10960d5b04b8839c419463c2b240482ea41e32691907285d2961c5e40a50672830bc61020dbb04b385f9c195e50a59cf79731415a540a59c0f8c2041b7617e706578e7bc78f20ad3045a82b8c192a2798b592c2d741da6735906578e07cbf8230811cf78f1e441f2426904ae8cc841b766a4105d38321c2fce2e1b3c5c832ec15a6081307838205c162e36ef0497823241a52094b05a585fcc141608cb0fed83dac984a0e2f2e12c2b8c11c63a3ea612c36a4ef8a0c2f06919409417ca08b52fbc83b9417620f68a812c26a419aa2b0107328374c18d20c9d11ef5df169eb27784abe2d51149e8a5c451c0f8ec8461020dbb073d87f1c2fce08af05179c6041a0a39ef170d830bc15a6081306d19a904f172095d05d3832ec102e36ef0497823241a52094b06a585fcc101608cb0755821ac3fb61fab21629de1454e62828a162c2214493e2828ae62c2d74c18a48c507179e08415c60ee3069e829f418863f38a462d0704e88a36992210583161cb60f5b0bf98342c14967ac0a7a2c22bcb08a381f1d908c2041b761fc70bf3832bc73de5345970d82b4c10264d44bea2c2334146230e1073853516d48278b904ae82e9c197608171b77824bc2fca08c93a7c834a412960b4b0bf98282c1d56086b07b5822142f8a0cd51580828e418720e651f1b5491616ba09b506da87fd42fbd5c45851782abc1a0a3ee8ba22df4e43fb5544584579911661020dbb13af5e116dd02095cac22dcd64155e484592e08c3846bfd5045860690e141019404584a2886641b4617f131c483d4aef0b68f9232055e162f620d4f06bb9ee1610de08af2cc2828d4e309738594158323aa70b35c50589893ba870b6d8505ae5f61610020b411fdc5b6161dea201ea6c2c2d7480f239ef077a827d4543e0c0cacc2d6be4830a0c0538c2c32bca30b082d17f78dcaa830b4cf92f425fa167dfe0caeaf42c32bc105a09af33428e3fc6fdd668586979a2128d0b2ebf314296a16ff72308106dd82bec2ff64658b142ce3fc5e7e2a5f06dd85fec178e1fc7055483aa4623e2bf70fe093a02d10b0a6f0bd7823cce20a0f53076d8376c2fe60a0b046587f6c1ed61feb3d7c87ffc155e7fb9184093b241b760c2f057d85fecfd722eb9232c8f714191e0acd1e488390c18860dd33f7c88b82e20b0d5d0fff8368cf5f20aaf1c0f8ec84e9827fb9184093b241d5e0dbb06179112410c60a63057d85fec128e1fc7071791564191e7eb90fea8bae4e00a28691f4882b3497f26eb8b802c35743faa2eb914348fa44fdf24bf91ec882f747922089b054d85fcc14160c3b15a452fe610020da905ae829f449220d3d1e48821d43f7a1ff506a285fc41c520f211fdc8390414820f8904b0829a4f2f2095cbf7cc26a4132a0d650fdc881a412620c6912488e6c2f5f3377f1b9556be699f20caf0416829bc608a39f704528323cec722b211180533e6e9020caeba7cc34a455fe0dc4b27cc36541a4a) (ReplayFast.packedGroup 6 0xea704b3961041ada0eaeb40ec3434e6b20f6d0647931b4166a6fd8bff6d1db41a1a09af0697821bc1aee17af1e3f91354e7da4f6d07b68323ae7db0f6d06479b7b498da0c3713749d7b2dbdb546d302c83abaebdb289f36768c384ceda080105ae8c2041b76095d0fe38229c1d4e096705d3945b419760a75073a90e14184e0d27069e82904101a090d069083bf41d020e4d04288c492d9db0a2f144f9bdb461020dbb04ae87f1c114e0ea704b382e9ca2da0cbb06138349c121a5a6cb7b6d81a41d5d4f6d859a828d47e3e676dae2c83aba8edb09af0697821bc1aee17af07b682abc191e556d22b696ec4dfe275f113749b622aadb0aaf061b915b661023b2106dd87f1cdcf275c92136545b616ba0c0d0ffa8a814acda09f5069e828b4ccd9566da83682d72ccdb0a4105de83a2415595a6d85ae829d41cea0d3d0520836c47d95426db35c828d4b50a38eeb636c2cd46d7d4c6da342828d46e55546d849a8b004102e0a17048b832ec1b761fbb187f541b6133a0af51e4f992046ad209fd05208398472d157adab26835cc126a0b351600837cc102e0a17048b832ec1b761fbb053d835ec1bf617c7065382d9c137608a704b38241c9c5a0b4d371685ec4120a58ad2922835dc14de17af06a79ad2410de5cad0697826bc500a2de106579cd64191e584130ba572b6135e0d2f1f488a014f15a337f30ba832baf15b652d0657562b619c24b7506a7902b2e15b0959202296ce4119d40ad8400826a4965a0cf1057887ea410d20a0f068783c3ca01a562d063b52cb614de17af0437826bcba5a49813be6574b6443e557906978a0147d22652d864782564165273590bf8984b41d5e512dab5c89a22c25b080131dc83a04a82a76e4b716d2dd498594e2d8437835dccc59562d84ac91952cc5b09af0bd79f0b4140a09050457832bc1a9e782d1bf78b382f85b482d26168af7c96e94c2d86a7910b4195e37ef061b510b6773e0c36bc16cbd7c186e35a50517520b62f620d2f256690634839a61cd33e68353caf9a77cdbcba82e3aaf9b221f064759f3612b20a6f04528a1a4500a3e91329a9459441de5b392daa9a754165217f322f290d541946089b062d87f6c7dfa442113df834cc65fd61cda12692dd2839b0b5d2aa69fd3412b20d4f06579093414de0aaf04529b124908274c0a566c3384b29a754d3fa68b78417e61ff306058242c53562dc1392685fcc10160a0b068583b6c14b60c3b04cd89efc14dd7f4db5a696ec41a9e0c8f1c538cdfcb9aa0a6f07578e7dc87d16b4d876782e3c3f7e38a734208cdfc1b3e0d1f055f83894b8b1754d85ae95536136a0db522a6c7f7ca49a17deaca6cf1fcbf522de106a79f9342fbe0dcd29225f936191e0ea913cf829bc68ee0e2eab26d5e14ecea0c29043791834115e0d4f31265c93691aa0d5ca926c5f347931624d93f390a32849b418d2e6a5f136e71a5c8d306a820041aba7d45073887f4418625dc13dc685fcc1cb60ca31e1582b0c10760e3b05ee8202c1a162a7f06c583b2cc3197b8d840082fcc131608cb30c65ce3610020f73046a8da644aae7d450fed820ec1c7617f304058342c17160d8b0765839c43fa20c3130c6d3c541d01418d9e3f96a3411aa36990fed838ec2fe60d0b05c583b2c4ffd5a8db66a913544dd14a8d845093082e51b082b0bd588f12c51b0bc304fc50a3659c2648d22465723617160a4b0bf98342c1eb64354b246cec84f2e9448da98682894146a0ba504d285ebc186e7f0d04799ce12fe1b09af06bb829bc1c5e0d2f30c08f15c4dd20caf1ee297ea4cbe26d89055754c36600a09af069799432fa1b0b6b047585fcc1c16089b05ad8a2faca1b17af2b0697834a1025fa93d7a9f8347e3e0a6f322483abafc1b206f0fdf57836155e0caf3a148fafc5d7d560dbd7a8ac84dce9460d85a68c2041b7609bb0bfd87f1c114e0ea704b383d9c59c20c370666834bcf01a0e7705e796bd2f01b400d280696bd4187e221f075f5403617ee221f0bfb50036a48a4bf5051291fd4b5ea17f71a758fafc14dd47f5875f949647d7e4c411caf52fd6135276f5040e830741d7e0c7f292c8fafcb0824c413420827fc16fe1f9f078f823cc14c6219707a985fc416260edb065485fcc1492266ebb7ac35dcb5e956f587b28f382cdeb0e15064e82a62f5eb361f065756bd6daea0a2505d282a94134a4b7506a788da4e70a0e2f0497832bce6b208f310668887cb0820eaf053183d4c1db609db06ed85fcc10160a0b0465821ac15d60e1b06e5830ac3f560f6b3f6c52dd616ba0e2304da836d43fba0c3d29dc85f7adaeb08af06a788da48aea6d010657515d6b2ea7975910f832bab2eb6e7514fb829bc195e3f1f30bac3abc7eca7238bf3ac30bc1a0a0a2eb73ac29bccaf23044bb3ad9754144a0a35076a821bc59c2753505a68c2041b7609bb073d8321c3f8e09672a3a8323ae8eb221b3c5a551d62f5e0d77061b82564b76a0ce116f09491418160a0b061d834bcabaa09af1402829bce6b20caf06a78e7bce9815bb584d7834bcbb6a08f31b4c829bce88a0da50717576d69a6a0a6f07528369491ca73590497832bc1a9e0e2f2fe08e7bce88a41c1347c9d304d482090905948252c1a9608c9365c961e42fe6080b0465830ac3f560a1b2c5a992d4102a0dd31dbc830cc44365d64b25acac04a04a78b587898374ab16b08c3305a828bc1b8617e5170b582d61002773507408390412220db139205dcd61aba0b5d06908290418ea17f5047a83bd41a7a0cb9059e8201417ba0dd107be85e829a6b2805251a5d4d646d2553586979e4d2ca6b0b6b3ec49f552f26b0d77061b8323c12b25dd53bea9f554135e5165366a85fcc17e608cb044d87f6cb6aa44211760948d4946b5b3934ea8ccd2a46b0d4f0457829bc7cbe0caf055783694513e381f1840838bc73de0dbb12bf9d3043f8e0d4b35208202c934a0e6304b18216c1a8577d586708b784135e45d51e3f8a0141a9e08af0537832bc155e43d5ba608e07c73dd5dd5baea8b78458b255d4baeac26bc85a9)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xea92d4e822241c5d47c38537835dc155e08f319258226c19360a9b074d85fcc10160a0b0705820ac2f560edb0715831ac18760bab04a18827cda3a0eaf06dd826ec2ff66e75075482aa414925a9d071782214151223010520824bc1a420b13366150b0e195e7cc386e697402b98750c305985b30e4af2326aa661c2004b3aa277f07405930e19360a9b04058282c1a760c3b11c88374aa1870aa105145830e3ffe5f4306f982ebabe871fff05d7838bc125e0caf06f68353cf0420dbb070382ddc1b9a485ca9a1c2dac1ed617f3050582fcc16964d4396f098572ea8708c90bf28bf841c514543be269c9345bc15943a52182abad2872f991cf75250e199a095929ce5450e79220f6d046585fcc1db60f5305a98284c12263f94b321c3db45bc220ef34dc9939450714a4385979890ae48708a32fce5490e11e67982b121d910c1ae60f3506f98a8acf3060daf04019d302c8877843071a9810af0877b8306d79d30418a608f304019e60ac087666935c1836ec18a608f33cc1826ec3f8e096704019d602f7070daf21ea829bad707666906dd9330414dd538384768c92c1136099b0bf98342c1296090b16f082ca41c125414bcc1c36bc1e5e094f04d7834bca30708af30c1d3a0c144a08a505978353cc6b94e83843782cbc8d055683840083db4a9b94683a14183014120a0b7735be8353c59c27b7d380150a0e16ba0e2327018336413b20e97073b825dc3f9e0d8107c0820f4147a710306e787ed4f6064f03079a95c0cccd14f0387118c204ae070dbb0fe383d9cba397b03867098c0c11b20e112bd683db4111d6303841b9140c1baa0835071a834d4f77a2a8907b69c2b28a07308106dd839ecfb7a0c2904885c40ec2060d6d2bd65840e3f3208d907ac820dc9f7a088ea701d800c16ee4c02ab01c2004135263b905949ece41a516a0386ae8232c159617f3050583b6c15360f530431933929807099732ae87e6411b217af061b835dcf77a4fbd343e5c00eecf22c01335c5800e19c209970bd782ddcb7fa5b7d0fda9eff41e6a0f5932be5eff6713e667cadfed5bf4fbfa3b212a9e8323c12b24fbd36be5f7f63f320f3507ac82d64408266692ebe8301c120e0dbb065d87eec13760afb0fe38229c1d4e096705d38245c877a0eaeab7ec200413520cf105789fdf41e6a0f5905ac88104ccd20c7706038241c1b76562d065d87eec13760afb0fe38229c1d4e0967047682e9c122e43bd04075fdf6af5a3b212a9e831dc11da080f0fda999f28efb0f5934c05edf611b22feeadbed2df4d6fb08d9061b52df6af5a3b212a9e8dfbc3fae08ed075b575f6cf7a7bbcb6bec3abc3f6a667d079a995f616b2204133348301c120e0dbb065d87eec13760afb0fe38229c1d4e096705d38245c8779667d984094964af5a3b2106dd82bec13f61fc7045383a9c12ce0ae73a20994f44d12099d3aee8218414820dc127ee5a1f6caba0f353334836ec13761fc7045383a9c12ce5508a7dec23b4cf7a280516f059ef611da280530965eef61b2e5bbd845783734977b0c8f07ac8ec841a9e553ca1ded27741da57dbdabd68323c8b7a308106dd87f1c1ece4b74a2deda6f4139e698132ae5a6f61b520b5d07698ec8461020dbb0fe38229c1d4e0f670573954f419b20ed906c0820f4147a52592d9e9d4f43f6a7b3d057a828b44d1208ad06448262417c60f6904f983ccc16660b9d04ae925042f4e0ebb04bd8361c1c4e09d118f9839e4189a09d52b6e5ecf61c4653b8ad9ed8cf41e52753d071187ed4ba39633d87119d4f43f6a5db91344821b4a771753d86b68373aaa7b221f32ae594f61b520b5d076982f04148209f5043087e8471de1fb53a209f0f4145a454105de834f41dfa623d05ce83da42fd20d8924a082ccc17c5623d97e0990841a997c3d86d482d741da6099d1cb49cc7444e2321132108f52c1b7a098d06a685fa410e60b892b6e87f4c15aa7e78a7eec2d741da6302b28968d7c47a960c6d04ae92504177a0ba70599834f419761fd3077e92b7466a975dd85ae8e3bc4d1274411af882bd4177a2270a4eec7ed4b0821f9d04ce836744d123f710fe982f041bc60b88ab6ec36a418ba0ba7065d8301c1e0e7b54a56ec3b4c1e2a0a9505399b97472d17cdd85a69d162b9bb09a905d482f448ab974dd85f68323aa9bb3e911402883bc5bc20f492d8a83a0291bb0bc30721903741ba560dd8450822e281bb0a13050a93c72bebb08010500834041bc23c20abaec357417ba0e032a408226ab6bb0cb722ea85fdc1d7e0f5f212658d76191e0f5926ae8365c16ee6980a6aec365c16ee555d95909ad22cabb7e1d2bd6515761ca20870bcaec226c133617f306858252c1216615d84008256441de383f05945b97610c21fc8a72ecc2041b7609bb0fe38259c6fde2b1ead2ec338c17820aaca52edd474af59725d85f98242c2fe60d0b076d8266c53dd6c5d840083a844af1745d8400826a418d20e51048c82304693d685db3348c20290bb0b2f0fd7836bc40823080a02ed0e746496539cafcec21541caa0d551b4c8a5e418760e3b05058342c18160ecb16f092f02a73b3c7f16f09b352873b089b054d8266c2fe60a0b068582e2c1596090b274e5e67610aa0e5506aa8da6452f20c3b071d8282c1a160c0b076593a765bc227febb4ec2d74136a0db5051f824fc8a995a9d86b69bc72d53b0c6907098b97cb3aa25790be250a76b93a0a1511bc57276100209a9066a9427410620a310be8831a41c1a0e8106f483d045fd5509d8400829c452020851254657c76142a2828b78ec298cee394f1d844e87ecaee3b2d4b216055c761aba0cbd045e82912f63b0c0d04068288454d54b1dbe8683352e63b099d04e68bf02c63b17cd1bcc85fd2fa3b081511bc5747616060c0cb68ec36a41c0e362aba8edf874aa3b0a6f328ec37346102289f06dd87f1c12ce4d84b88ecc2041b764cc11b95821dafc3b0c53290e83014140a0e0506e68b384145e0c2f195f9f5e458023a611672548761b9a7fed340e82abc61023b2106dd87f1c114e) (ReplayFast.packedGroup 6 0x799d16f0825c41ce2745d05748ee0494816d0b8400826bc119246550704824241d020885045094e1292175c0b0bd88365cc966410b87ac88104ccd2090706dd87eec122e0d2f04a78265c1aee17af0647832bcc666275f39d98b3bc80155c0bb5be8365cc9654c0b8400826a4135e37810be896702f0170d0d300595f4c1d5e0a2f34d999472c0170ccd3b695002e135e095906e683cbce5e67359342e836ec13761fc704b38b86cfcaa39ef040995ecc1b466a41049782db4119278b912dc883bca686094b06a585fcc101608cb0fed830ac3f560a1b277983c8ccca94ef384d788104120e1fbb048b91c4c1c5e09093be297592e5e709a904d7919cc1baa0d351020999a4140e090706dd83aec3f7609bb073d8321c3f8e0967170d9f954108e09171cf794ecc10260da323899cecc1d5e0e2f049782db4eda609093a2282324f17225b93cae883bcb0f2534328b282abcb7665c3306a582d2c2fe6080b05058262c119658b506758286c109650250bf283c6490114673ae598ec8441f252732be99c9ce12867e74a939c26bc155e685d1c0f836ec73de2e1b3f2a8204cada678450757824bc16da08c912dc883bca2ca0b4b0bf98282c10967ac126a29f9d2af6736ef3c228245c5cfe2040add9c2334b92665b2a5d9c2524466d73b384b39d2caa7670e3510209f9545c3609071f548f8fa9b670da53f2a91c4c5c3565b384d794594165217f320495a6ce16ba289f1840836ec12ba1fc7045383a9c12ce0ba7065d8309c1a4e090d2d3685fd414c20af5077a82904145a6b12a159c26ec3f8e4912ae59d944c18a6086f32595d2cefcaa36ef170d592ce129e0f2f3c59dc2cc115e2ce106a79fa12e1670d2f04578353ca4660b4d1840836ec13760afb0fe38259c2fce4b3306578fbfc186d4b338bd88333486660caeb199c33844ebd433385ae8d87c683e7e55170d8e7bc132e5a3307c795b4c12ba6421292c82e9c2f4e0cbb075d8205c160e445506e085f042fea0ef5069e8a70482815a33b9ac9a90416da0f232bd6548cefd0a0caf04cb835dcd8655c3396b08d27ad867743323499bb4ae86709af27699bb4c185217af3be9830dc12b25fd322a18b704b9aa2de12c6957f4e10064cd32e499294aefa70c372be9c3574135e09593cce9250c128679d335498b7843fe60c0b04058282c15560d2b061d8210c15725a932bae5e74e1aba09af05c585fcc12560ab9042195d7412fa0a4312f25bb4ef9860c8ea769c5ebcd5a576d384d799d4aada70b5d067187ed41a7a1ffd318e5ab4ea5a662d304ac830daa5a77cd33169d9474ff820c8ebe69c30a4186e74d32669c3384ca3974d384d79234c8a86424d20c69634e6102694325295234e135e080323a98373461020dbb04b39f9545c364b13075799d4e16da5712a3a9d294c135e6d5305c58212c2fe60a0b05f98232c169669531fbf5b54e135e0e71061887f44f71a17f304a594594d2a70aaf0be68e07c610220f906dd85f9cfcaa2e1b39899e114125e0b6d046483abc693e17f113445294e10021fff04d79735461023b21107c836ec155e0afb04b38279c683e7e55170d9d104f08a095d321094964417e6a410409824bc174e17a70464832ec1d760b6d040b82c1c85aa5165365c834a48e2644550bf98352c16960e2f0720831d41c360f1b0fed8202c14160e810bfa83a2c109608f5077a9df143f5a08532e6e82acc1d394693849282c94c1855a9384be96c4ad52709af04b8839c46f020851052885f446d815c9386ae826bcfa8a0a31073882e2ccc4217f30495832ac1572628d04be83cf4aeb9409385a58282c10960e71061887f44f7195713b65c9de949a85471385ae970941da55b13915288de2d6275a5d069e52c4e7a963e3eb989c2d746a7e0d93040b834f419760c7d05d385fd414da0e5cb289d2f8c19c20d4f06979444c14dd491384019d1045edd511384798253c10de17af2709832badc27090538095384ecc2608af35f18b382cc2708af35f18265c1aee4813061b9e04c1e5e581304ac82abc135e17cd30c18ec846102080329c19e902f02708a52c09c323cbd020aaea409c30dce02709af066683cbc831a324b044d82a6c133617f305058342c17160acb048592e52d7c7082d17f752f8e1a9e094f065782d74135e6aa33e3190b8c196a09b506da8395c17ee095f071f834fc1dde769d045f8363c9b460a050666823cceca27a5113748250cdd6269632dde83c941a4a091f04cf83734713142e3b6718323c70de0c36b671c5ec4120a0a6f0479834bc2f5e080133b18320413ae31bf19258200c113674c10bf98355c11160b8b066697d72cec70f2f0437826bc1aee0a2f06478fefc1006324b3a608266c155e735906859d944f4a2090b137489ffc1286696384d78300c6496089b064d82a6c133617f304058282c1a160b6b06f5838ac15560d2b04f5830ec12160ab9214e8248cc9f17c63a7d183cfc17ae0f0f045f837fc17fe0bdf040f82814bf4617b104ac9948c169a2bcf06669890abf47087704169c4729f4708f304528265ccb464da335d18dcac1e6d6ba3a52e92e8e10060c3717af8846c1b7609bb0fe38259ca0894da385ae826d41b6a7f22b2d1c2414c3460cb505fb8257c1c7e0d3f2f919da72c34746a3079792974100674c10bd7821bc1aee5f23055751a8e1cbe09df06ef9ca8ad5470b7906979b28ae54708a504ac9297492aa7ca399258cd8416d56ca386bb82d748e460cb504da836d41cae0e3f069f9da74117e08f32b9197c8cfe472bdf1e4c57c8e135e090506668256480b9572384d79788c1b1d47238bd79048c10de0997064798c8c6e560c36b191c5ec4120a09592a9182d34199a4a4339ac5548e1e5e652384d79c48c873a799d05378c92c92857123855785f349485612384049ca32824709af04379b88abc4717af3711c31bc1a9e08af21618fefc1006094f0797832bce9820d7723e1829bc155e08f319258226c15360e9b0bf98282c1c16082b0bd583b6c18760bab04a18e1dc1d5e365b06dd85fecdcea))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xed304d782cbc195e08af061b8bd7cf536096d07769cf6cac760eaf06018280cb856089b064d82a6c1d367eab049785fcc10160a0b070583384129617ab05b58306c1db60e2b055582b2c1a560c3b05d5954ec7922653b199a838bca1760a2f175c83454657e2c011fa58339415ca0c2f22bc87f4aa17709af369d82ae4454a0dd30bd18354cd676283f0604824741c5209ad04965acee132a0f65057c8e1041c620d491fdc838241c516d3bba9d826548c75753bb31d83352aa7760dd0400594eed4763dfd0400826a4135e48cb04ca820543fca358b06e9831a416821fa307219848aac77324b39ed598ee135e5f1ca31dc26bc16ca26b127ed5a8ee12120a63164f9f0eaa4770b8b04a58242ccc857c3b84d78226c15360e9b0bf98282c1c16082b0bd583b6c18760bab2d4e5c0ee1b2e0b77063787ebc1e5e2dbb045792f6a9fb709a904d7833541aca0b6506348374c193a64c2a5eddd3748d3573db845298f6aa7b708af234d58f6e18a608f316dd832bc18de08af04d79ea6c1dda0b2f07579450cad067cdd061b8236483b561db84d78e4e283b71fff04d7823cc114a3e91140283abcd4063c912b0183384c9b62eb913fc92924c4f20edb06ed85fcc14161fdb049d87facccb564db84d7989e41db60ddb0bf98282c1d561fdb049d87facda16092f1dcf8b004ecb66e5b25ad828bc1a2a3f4b05728b02a96b70ed30fff826bc7b8a615b068682b34178648dd206e830bc1ba60ce51f0d820cc11f61fd305dd83c544931615b855783d34d4b608331c655b96e135e2a8b07175d96e135e5639199a5996e91ba282905668274cd4b709af06e98370c10862842b12dc242414c60f53076d8276c2fb617f304058342c1d561fab07a582114148a0e291efe82d24fb09405b86f691a6aff370c6f334d834bc10de17af0fff9d66c1eaa539b062b8295c1bee7e9b076f54e6e5b760b7704a78265c1e5e0d7706cb9f6aaeb371fff24cd82814175e0d97059782ddcdb55499b86cb8265c5b760b77274d9fa6e13ee0acf06af91a6a9d37094f0797835dc9535669b86e68b6ea8d370daf3d4dc2cbcfb5627e7254dd0a6c18520caf25f59e9aa853740213a4d832bcb286477d06475d26e1a1a6beb0629832bc191e411b051282a94134a092f07179bc6c186e763935d15bc6e135209af06669bfac713e4a5d19258226c19360a9b04cd85fcc10160a0b068582e2c16d60e2b063582b2c1876090b13749f4744ffe2b01066a8374c1cca6a9ca08dd806c199a4e1b06709b84a9c3709af1d9097fac1006324b044d82a6c133617f305058342c17160acb048589ba44ffe094334b19c9ccd9462c01040b832ec1bf617c707549ec741551601b861b9d8e4d8da6284aff5d5574aa796feb84d79e944eca217e513749aa4cacd6696325de5afaee70a5e6aa5f5c26bc165e17af0437836bcfb567d6b061b82564ddd679eb066690174f8d579eb84d782abc2f9a4a432f358314c114a51832315908acf8556eeb84d7828941c6a536b055785f3494863b2118408e07c19c20dbb231587f1c14de0ea506d28e7bc125e0e2f3a2085f941d5e09093bb582db4a8f253432bd69d11412960b230bf98232cc969776b84d78232416da5c3328b29d50c106217f307328aec2a6d709af066690174afa57d6b8bd882364105a656b051a824d4a309656baf35822949cd60ce11bf7826ec1b760f6d2bd68c92cfd567e38af35c29bc1be6490aa735c22949746655cab35c299419aa7ca3258e5e9aed8d60a2504aa82294115e086f06d782cbcf8d70a6f06f99822ad8d708af043782cbcd35617af06d79b6acfb567bab0fcc83cd41c6a08d9061b93eac14de0dcd208553eae18a65f23329182abc169a6042bdd5d76ac12b2551d062997c8cca460aaf05a69290afb5708f32ca5576ae5d7255aab6d5c3014120a6b7d2ad5c30dc145e2f5f17c58b0046e5569ab867097aac11b2082d1bf7836bc76417eab84d78c4e2bd576aab0602834d4166a0a35175c836bc2f5e462b27955aaae135e17af1670830dc1b5e09593b9583cd41c6a204106038381c19760dbb0be3826ec9e560c53047997c8c155e17cd29218200ca7066a40a795d002c14dd772ba315829bcb2960df33c5983b541d4a0da50497838bc1b9a09af3a9583334831a08033c055d4ae135e0aaf18408e07c76420dbb1cf7839ec190e1fc73a2083abcec5608c905b69972cbb69762b846482db4cb965534a315c26bc18a608f32f9182abc2f9a30812341908ae1b7642b2be15c3cd4ccd15c2ba61583db414dd4c2b84d7829bc6496089b064d82a6c1d36099b0bf98202c14160e0b06858252c18d60acb05d58242c792208c90400826a4135e0d290714835041d0208a12ae587f9418d20809044282c4c64d555cba4658dae2cb97080104d4826bc12120e2904a58352c169617f304058282c11960bcb0515821ac3fb60dcb0fd5833ac14360f6b3a3a9632c132a08150ff290d2c1ba60c690521824741cc656f5059682b042f6958cb84d4826bcfa9548cb84d4826bc6496089b064d82a6c2fe6080b05058252c16d60edb063582b2c18760cd51580839941ba6224b063450d2e1212571cbea5c3354560227d507328374cd8ba66f506345152eb3aa257913ea5652e135e0d73042a839541aaa08d51b4c8a5e43fb6083b061d838ec2fe6080b05058342c1516094b0bd58362c18d60c0b0765829bc3f5e0c6f2c459122ca09617b1046c9ee145ebe0caf045793974ca81504ba8c595eb493160c3716f090e2c61020ccd06dd826ec3f8e09670657822bce6b24a431cf782db4d481438b8400826a4135e45433cce97e7412e20e713a2e9302c17520ae92e615262e169a0dcd32455462e1c6a204107038241c1b761fbb04b38245c115e09af248582d34c91673b33f2a8b86c2f9a4db304978368c10260e2f061b82abc9986418cb245c26bcb6b9448ba0109ce14c965588b8451822bc195e408b39c29822e1b9a490aa045d1c2c5ebe0c372e05823649cba0eaf05b6951e28e17080104d4826bce486) (ReplayFast.packedGroup 3 0x62791fb29c9746dfa09db0bed8202c1a160c2b07a59876cac720b4105ec54bee135e324b064d8f8e4f876080b199a838ac18d670fab27dc3384fd5661db19259b1e2d1f70c69058992ecae1f70b1322a5543ee132e1faf06d78353c16ee1fff05d79edec1b2e0c6f1670985eaf6f708af06579fe6c94f6763907979e5ec140a0d4f0fd787ffc175e0b7706cb832bc18de7a6abcbdc353c3f5e0c6f05bb8b6ec1b2e617b84a7821bc132e17af06bb822bc195e0f2f202d9c0ec53ee527b05375a9ee11e6527aa53dc2fb41c227f9aa93dc30a4114a0daf0bd78253c3ffe0baf04cb831bc135e53db04b6958ec15360a0b05658f244ff766b7d23dd5feee135e096d2b1d8226c133617f30685948ea8f77)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xc6f0537830bc145e2f5f064783abc11b232bf1600947ecc9f609af3ebc8b3941af608fb065d82eec180e0ac733fd8c92c19363e393e1d8202c1c5e0e2b063583394116a0d15387d824bacff709a906d4826bcc4f23f65076d85f6c2fe60d0b0755821ac1e9661db312d838bc110a0ce5045a8e3941a2a0f690497823a4d1f551fb8400826bca5f6) (ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xdaf045787ebc10de1fff05d783cbc132e0b2f14a39941cc2f617bf0727837b4d4f617feb283c3014140a0e05048282d541eaa0b95062a82554195e0ded07768b3842f5e) (ReplayFast.packedGroup 0 0x94f06bb834bca1f6096d06a78365c16ee))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = pos 20 ||| neg 32 ||| pos 36 ||| neg 43 ||| neg 54 ||| neg 56 ||| neg 61 ||| neg 65 ||| pos 84 ||| neg 96 ||| neg 103 ||| pos 110 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 20 ||| neg 32 ||| pos 36 ||| neg 43 ||| neg 54 ||| neg 56 ||| neg 61 ||| neg 65 ||| pos 84 ||| neg 96 ||| neg 103 ||| pos 110) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed33Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 20 ||| neg 32 ||| pos 36 ||| neg 43 ||| neg 54 ||| neg 56 ||| neg 61 ||| neg 65 ||| pos 84 ||| neg 96 ||| neg 103 ||| pos 110)) (b20 : f 20 = false) (b32 : f 32 = true) (b36 : f 36 = false) (b43 : f 43 = true) (b54 : f 54 = true) (b56 : f 56 = true) (b61 : f 61 = true) (b65 : f 65 = true) (b84 : f 84 = false) (b96 : f 96 = true) (b103 : f 103 = true) (b110 : f 110 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [40, 65, 72, 87, 109, 113, 123, 131, 168, 193, 207, 220] := by
    by_contra hno
    have : (pos 20 ||| neg 32 ||| pos 36 ||| neg 43 ||| neg 54 ||| neg 56 ||| neg 61 ||| neg 65 ||| pos 84 ||| neg 96 ||| neg 103 ||| pos 110).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 40 : Nat) ||| 2 ^ 65 ||| 2 ^ 72 ||| 2 ^ 87 ||| 2 ^ 109 ||| 2 ^ 113 ||| 2 ^ 123 ||| 2 ^ 131 ||| 2 ^ 168 ||| 2 ^ 193 ||| 2 ^ 207 ||| 2 ^ 220).testBit k = false
      have h40 : (2 ^ 40 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h72 : (2 ^ 72 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h87 : (2 ^ 87 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h109 : (2 ^ 109 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h123 : (2 ^ 123 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h131 : (2 ^ 131 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h168 : (2 ^ 168 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h207 : (2 ^ 207 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h220 : (2 ^ 220 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h40, h65, h72, h87, h109, h113, h123, h131, h168, h193, h207, h220]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 40/2=20 by decide, show 40%2=0 by decide] at ek; simp [b20] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 72/2=36 by decide, show 72%2=0 by decide] at ek; simp [b36] at ek
  · rw [show 87/2=43 by decide, show 87%2=1 by decide] at ek; simp [b43] at ek
  · rw [show 109/2=54 by decide, show 109%2=1 by decide] at ek; simp [b54] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 123/2=61 by decide, show 123%2=1 by decide] at ek; simp [b61] at ek
  · rw [show 131/2=65 by decide, show 131%2=1 by decide] at ek; simp [b65] at ek
  · rw [show 168/2=84 by decide, show 168%2=0 by decide] at ek; simp [b84] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 207/2=103 by decide, show 207%2=1 by decide] at ek; simp [b103] at ek
  · rw [show 220/2=110 by decide, show 220%2=0 by decide] at ek; simp [b110] at ek

end Packed33Bank.L1Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed33Bank.L1Proof : Packed33Bank.R1.H2 := by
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
  have b36 : CertH5.Sinz.extAssign p w 36 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (36 : Nat) = CertH5.slot 35 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (35, true, false) (by decide)).mp ⟨i, (coord (q i) 35 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b43 : CertH5.Sinz.extAssign p w 43 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b54 : CertH5.Sinz.extAssign p w 54 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (54 : Nat) = CertH5.slot 53 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (53, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 53 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b61 : CertH5.Sinz.extAssign p w 61 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (61 : Nat) = CertH5.slot 60 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (60, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 60 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b65 : CertH5.Sinz.extAssign p w 65 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (65 : Nat) = CertH5.slot 0 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (0, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 0 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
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
  have b103 : CertH5.Sinz.extAssign p w 103 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b110 : CertH5.Sinz.extAssign p w 110 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (110 : Nat) = CertH5.slot 45 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (45, false, false) (by decide)).mp ⟨i, (coord (q i) 45 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact Packed33Bank.L1Data.block (CertH5.Sinz.extAssign p w) result b20 b32 b36 b43 b54 b56 b61 b65 b84 b96 b103 b110


namespace Packed33Bank.L2Data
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
private theorem check : Replay.Compact.run s0 2 code 0 1 == pos 65 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 65) := by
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
private theorem block (f : Nat → Bool) (h : Valid f (pos 65)) (b65 : f 65 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [130] := by
    by_contra hno
    have : (pos 65).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change (2 ^ 130).testBit k = false
      exact Nat.testBit_two_pow_of_ne (by omega)
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl
  · rw [show 130/2=65 by decide, show 130%2=0 by decide] at ek; simp [b65] at ek

end Packed33Bank.L2Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed33Bank.L2Proof : Packed33Bank.R0.H2 := by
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
  have b65 : CertH5.Sinz.extAssign p w 65 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (65 : Nat) = CertH5.slot 0 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (0, false, false) (by decide)).mp ⟨i, (coord (q i) 0 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact Packed33Bank.L2Data.block (CertH5.Sinz.extAssign p w) result b65


theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 :=
  (Packed33Bank.R0.main (Packed33Bank.R1.main Packed33Bank.L0Proof Packed33Bank.L1Proof) Packed33Bank.L2Proof)
