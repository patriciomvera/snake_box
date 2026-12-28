import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
  (∀ z ∈ ([(55,true,true),(7,false,false),(7,true,false),(38,true,true),(44,true,false),(21,true,true),(19,false,true),(38,false,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
  (∀ z ∈ ([(55,true,false),(7,false,false),(7,true,false),(38,true,true),(44,true,false),(21,true,true),(19,false,true),(38,false,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  (∀ z ∈ ([(31,true,true),(55,true,true),(7,false,false),(7,true,false),(38,true,true),(44,true,false),(21,true,true),(19,false,true),(38,false,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
  (∀ z ∈ ([(31,true,false),(55,true,true),(7,false,false),(7,true,false),(38,true,true),(44,true,false),(21,true,true),(19,false,true),(38,false,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
  (∀ z ∈ ([(31,false,true),(31,true,true),(55,true,true),(7,false,false),(7,true,false),(38,true,true),(44,true,false),(21,true,true),(19,false,true),(38,false,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
  (∀ z ∈ ([(31,false,false),(31,true,true),(55,true,true),(7,false,false),(7,true,false),(38,true,true),(44,true,false),(21,true,true),(19,false,true),(38,false,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → Packed33Bank.R1.H1 := by
  intro A B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
  by_cases en : ∃ i, q i = (fun h : Fin 6 => (31 : Nat).testBit h.val) ∧ (s i == s 0) = false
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
  (∀ z ∈ ([(54,true,true),(31,false,true),(31,true,true),(55,true,true),(7,false,false),(7,true,false),(38,true,true),(44,true,false),(21,true,true),(19,false,true),(38,false,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
  (∀ z ∈ ([(54,true,false),(31,false,true),(31,true,true),(55,true,true),(7,false,false),(7,true,false),(38,true,true),(44,true,false),(21,true,true),(19,false,true),(38,false,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → Packed33Bank.R2.H1 := by
  intro A B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
  by_cases en : ∃ i, q i = (fun h : Fin 6 => (54 : Nat).testBit h.val) ∧ (s i == s 0) = true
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 738238467) (.fork (leaf 1275109379) (leaf 738254851)))) (.fork (.fork (leaf 1275125763) (.fork (leaf 2348867587) (leaf 4496351235))) (.fork (leaf 1275158531) (.fork (leaf 2348900355) (leaf 4496384003))))) (.fork (.fork (.fork (leaf 2348965891) (.fork (leaf 4496449539) (leaf 4496580611))) (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9060786307) (leaf 10939850883)))) (.fork (.fork (leaf 13087334531) (.fork (leaf 955748349207967563039883952259) (leaf 1089541))) (.fork (leaf 7147429601283) (.fork (leaf 11545476112387) (leaf 20341569134595)))))) (.fork (.fork (.fork (.fork (leaf 37933755179011) (leaf 11545744547843)) (.fork (leaf 20341837570051) (.fork (leaf 37934023614467) (leaf 20342374440963)))) (.fork (.fork (leaf 37934560485379) (.fork (leaf 37935634227203) (leaf 81922811273347))) (.fork (leaf 90718904295555) (.fork (leaf 81923079708803) (leaf 90719172731011))))) (.fork (.fork (.fork (leaf 108311358775427) (.fork (leaf 90719709601923) (leaf 108311895646339))) (.fork (leaf 108312969388163) (.fork (leaf 117273036364967636236304517) (leaf 1105927)))) (.fork (.fork (leaf 8246941245443) (.fork (leaf 12644987756547) (leaf 21441080778755))) (.fork (leaf 39033266823171) (.fork (leaf 21442020302851) (leaf 39034206347267))))))) (.fork (.fork (.fork (.fork (.fork (leaf 39035280089091) (leaf 78624276406403)) (.fork (leaf 83022322917507) (.fork (leaf 91818415939715) (leaf 83022725570691)))) (.fork (.fork (leaf 91818818592899) (.fork (leaf 109411004637315) (leaf 91819355463811))) (.fork (leaf 109411541508227) (.fork (leaf 109412615250051) (leaf 117877573070759544562450567))))) (.fork (.fork (.fork (leaf 1122313) (.fork (leaf 22541666164743) (leaf 40133852209159))) (.fork (leaf 40134925950983) (.fork (leaf 22541666164741) (leaf 40133852209157)))) (.fork (.fork (leaf 40134925950981) (.fork (leaf 40134926082057) (leaf 79790579942186610048679940))) (.fork (leaf 79791760605864921497911300) (.fork (leaf 92919001325703) (leaf 110511187370119)))))) (.fork (.fork (.fork (.fork (leaf 110512261111943) (leaf 92919001325701)) (.fork (leaf 110511187370117) (.fork (leaf 110512261111941) (leaf 110512261243017)))) (.fork (.fork (leaf 118482109704489460334379140) (.fork (leaf 14844279480323) (leaf 14844413698051))) (.fork (leaf 23641312026627) (.fork (leaf 41233498071043) (leaf 1155085))))) (.fork (.fork (.fork (leaf 24740957888517) (.fork (leaf 42334217674757) (leaf 42334217805837))) (.fork (leaf 81000833945388945089052676) (.fork (leaf 95118293049477) (leaf 112710479093893)))) (.fork (.fork (leaf 112711552966797) (.fork (leaf 119691183116071077963448452) (leaf 119691183188128672001376388))) (.fork (leaf 119691183188135269272494218) (.fork (leaf 25840603750407) (leaf 96217938911367)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 120295719821861886777966726) (leaf 120295719893919480815894662)) (.fork (leaf 120295719893927177464438922) (.fork (leaf 14844816416771) (leaf 14844950634499)))) (.fork (.fork (leaf 28039358603267) (.fork (leaf 85222151577731) (leaf 85222285795459))) (.fork (leaf 1220629) (.fork (leaf 15944596496389) (leaf 29139004497941))))) (.fork (.fork (.fork (leaf 46731190542357) (.fork (leaf 29138736029701) (leaf 46730922074117))) (.fork (leaf 46732801155093) (.fork (leaf 83418980840616371454885892) (leaf 86321931657349)))) (.fork (.fork (leaf 99516339658901) (.fork (leaf 117108525703317) (leaf 99516071190661))) (.fork (leaf 117108257235077) (.fork (leaf 117110136316053) (leaf 117108525670533)))))) (.fork (.fork (.fork (.fork (leaf 117110136348821) (leaf 117110136283269)) (.fork (leaf 122109330011298504329281668) (.fork (leaf 1237015) (leaf 17044108140551)))) (.fork (.fork (leaf 30238650343447) (.fork (leaf 47830836387863) (leaf 30238247673863))) (.fork (leaf 47830433718279) (.fork (leaf 47832447000599) (leaf 30238650327047))))) (.fork (.fork (.fork (leaf 47832447049751) (.fork (leaf 47832446984199) (leaf 87421443301511))) (.fork (leaf 100615985504407) (.fork (leaf 118208171548823) (leaf 100615582834823)))) (.fork (.fork (leaf 118207768879239) (.fork (leaf 118209782161559) (leaf 118208171532423))) (.fork (leaf 122713866609000723063652486) (.fork (leaf 122713866717090412655427718) (leaf 1253401))))))) (.fork (.fork (.fork (.fork (.fork (leaf 18143619768341) (leaf 13745439023113)) (.fork (leaf 31337759301653) (.fork (leaf 18143619768329) (leaf 84626873552489231146975240)))) (.fork (.fork (leaf 84628054144109948558278664) (.fork (leaf 84628054252200188107210772) (leaf 84628054252196339615170568))) (.fork (leaf 84628054252200188107210760) (.fork (leaf 84628054252200188107194376) (leaf 123318403422882320981606548))))) (.fork (.fork (.fork (leaf 123318403422882320981606536) (.fork (leaf 123318403422882320981590152) (leaf 26))) (.fork (leaf 154) (.fork (leaf 1946378251) (leaf 2080595979)))) (.fork (.fork (leaf 3959644179) (.fork (leaf 3959644171) (leaf 698225385127853240133640929290))) (.fork (leaf 10671595675) (.fork (leaf 1015176725534081272640691126410) (leaf 1286173)))))) (.fork (.fork (.fork (.fork (leaf 15944730714125) (leaf 33537051025429)) (.fork (leaf 51129237069845) (.fork (leaf 33537051025421) (leaf 51129237069837)))) (.fork (.fork (leaf 51131384569883) (.fork (leaf 85837127663781805736230924) (leaf 86322065875085))) (.fork (leaf 103914386186389) (.fork (leaf 121506572230805) (leaf 103914386186381))))) (.fork (.fork (.fork (leaf 121506572230797) (.fork (leaf 121508719730843) (leaf 124527476834463938610626700))) (.fork (leaf 1302559) (.fork (leaf 18144022454295) (leaf 34636696870935)))) (.fork (.fork (leaf 86441664369572614550765582) (.fork (leaf 87421577519247) (leaf 105014032031895))) (.fork (leaf 122606218076311) (.fork (leaf 122606218076303) (leaf 122608365592731))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 125132013540254747425161358) (leaf 1318945)) (.fork (leaf 35736342749209) (.fork (leaf 35736342732825) (leaf 106113677910169)))) (.fork (.fork (leaf 123708011454623) (.fork (leaf 106113677893785) (leaf 123708011454621))) (.fork (leaf 123708011454617) (.fork (leaf 54428308889603) (leaf 54429248413699))))) (.fork (.fork (.fork (leaf 124805644050563) (.fork (leaf 124805778268291) (leaf 1351717))) (.fork (leaf 24741763391493) (.fork (leaf 55528357437477) (leaf 29140078338053)))) (.fork (.fork (leaf 55528894341157) (.fork (leaf 55528894275589) (leaf 88255274414891845003001860))) (.fork (leaf 99517413531813) (.fork (leaf 125905692598437) (leaf 99517145063557)))))) (.fork (.fork (.fork (.fork (leaf 125906229469349) (leaf 125905424130181)) (.fork (leaf 125905692565637) (.fork (leaf 125906229436549) (leaf 126945623585576176900653188)))) (.fork (.fork (leaf 30239321546759) (.fork (leaf 56628540153895) (leaf 56627600613383))) (.fork (leaf 30239724199943) (.fork (leaf 56628540203047) (leaf 88858040197222780681601030))))) (.fork (.fork (.fork (leaf 88859811120685952419553314) (.fork (leaf 88859811084653856798556166) (leaf 88859811120682653817520134))) (.fork (leaf 88859811120685952352403462) (.fork (leaf 100617059377319) (leaf 96218610196615)))) (.fork (.fork (leaf 127005338443943) (.fork (leaf 100616656707719) (leaf 127005875314855))) (.fork (leaf 127004935774343) (.fork (leaf 100617059360903) (leaf 127005875298439))))))) (.fork (.fork (.fork (.fork (.fork (leaf 127550160291368085226799238) (leaf 1384489)) (.fork (leaf 89464347826477860678582308) (.fork (leaf 89464347790445215167578120) (leaf 89464347826477860678582280)))) (.fork (.fork (leaf 89464347826477860678565896) (.fork (leaf 128152926073696271925018760) (leaf 128154696997159993552978084))) (.fork (leaf 128154696997156145060937864) (.fork (leaf 128154696997159993552978056) (leaf 128154696997159993552961672))))) (.fork (.fork (.fork (leaf 90068884532267569981440010) (.fork (leaf 128759233702948603344208010) (leaf 128759233702949702855835786))) (.fork (leaf 1417261) (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620)))) (.fork (.fork (leaf 90673421184014633310388236) (.fork (leaf 90673421238059478307651596) (leaf 90673421238059478307602444))) (.fork (leaf 103915460059301) (.fork (leaf 130304812884109) (leaf 129361999467265690067828876)))))) (.fork (.fork (.fork (.fork (leaf 129363770408741611182047396) (leaf 129363770354696766184784012)) (.fork (leaf 129363770408741611181998220) (.fork (leaf 1433647) (leaf 105015105904807)))) (.fork (.fork (leaf 105015105904783) (.fork (leaf 129966536164050399005032590) (leaf 129968307114532419996565670))) (.fork (leaf 129968307051481475121987726) (.fork (leaf 129968307114532419996565646) (leaf 1450033))))) (.fork (.fork (.fork (leaf 62126769446959) (.fork (leaf 62126769446957) (leaf 62126769446953))) (.fork (leaf 106114751783081) (.fork (leaf 106114751766697) (leaf 92487031319405306755432466)))) (.fork (.fork (leaf 92487031319406406267060242) (.fork (leaf 131177380490087439629828242) (leaf 131177380490088539141456018))) (.fork (leaf 1482805) (.fork (leaf 33538661834773) (leaf 64325524299827)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 29140480991253) (leaf 64324987412501)) (.fork (leaf 64325524299797) (.fork (leaf 64324987297813) (leaf 93089501971846011145191444)))) (.fork (.fork (leaf 93091568025198314593337380) (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436))) (.fork (leaf 93091568025198314593222676) (.fork (leaf 134702322573477) (leaf 103915996881045))))) (.fork (.fork (.fork (leaf 134702859460773) (.fork (leaf 134702859460757) (leaf 134702322458773))) (.fork (leaf 131779851142528144019587220) (.fork (leaf 131781917195880447467733156) (leaf 131781917195880447467733140)))) (.fork (.fork (leaf 131781917177864399489368212) (.fork (leaf 131781917195880447467618452) (leaf 1499191))) (.fork (leaf 34638307680279) (.fork (leaf 65424633258007) (leaf 65425170161703)))))) (.fork (.fork (.fork (.fork (leaf 65425170161687) (leaf 65424633159703)) (.fork (leaf 93694038668630720082395158) (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638)))) (.fork (.fork (leaf 93696104703966975552176150) (.fork (leaf 93696104730989123407757334) (leaf 93696104730988573316399126))) (.fork (leaf 105015642841255) (.fork (leaf 135801968320663) (leaf 132384387839312852956790934))))) (.fork (.fork (.fork (leaf 132386453901671256282251430) (.fork (leaf 132386453901671256282251414) (leaf 132386453874649108426571926))) (.fork (leaf 132386453901671256282153110) (.fork (leaf 1515577) (leaf 35737953558581)))) (.fork (.fork (leaf 35737953558569) (.fork (leaf 35737953558553) (leaf 66524816023607))) (.fork (leaf 35737953542169) (.fork (leaf 66524816023605) (leaf 35737953443865))))))) (.fork (.fork (.fork (.fork (.fork (leaf 66524816023593) (leaf 66524816023577)) (.fork (leaf 106115288719541) (.fork (leaf 106115288719529) (leaf 106115288719513)))) (.fork (.fork (leaf 136902151184567) (.fork (leaf 106115288703145) (leaf 106115288703129))) (.fork (leaf 136902151184565) (.fork (leaf 106115288604825) (leaf 136902151184553))))) (.fork (.fork (.fork (leaf 136902151184537) (.fork (leaf 1531963) (leaf 67624059232283))) (.fork (leaf 67623924949019) (.fork (leaf 67623924883483) (leaf 1548349)))) (.fork (.fork (leaf 35738221977645) (.fork (leaf 35738221977629) (leaf 68723839311925))) (.fork (leaf 35738221912093) (.fork (leaf 68723839311917) (leaf 68723839311901)))))) (.fork (.fork (.fork (.fork (leaf 106115557138605) (leaf 106115557138589)) (.fork (leaf 139101174472885) (.fork (leaf 106115557073053) (leaf 139101174472877)))) (.fork (.fork (leaf 139101174472861) (.fork (leaf 134200063987519584241811612) (leaf 1564735))) (.fork (leaf 35738356211759) (.fork (leaf 35738356211743) (leaf 69823350956087))))) (.fork (.fork (.fork (leaf 35738356146207) (.fork (leaf 69823350956079) (leaf 69823350956063))) (.fork (leaf 96114251522628260181950494) (.fork (leaf 106115691372719) (leaf 106115691372703)))) (.fork (.fork (leaf 140200686117047) (.fork (leaf 106115691307167) (leaf 140200686117039))) (.fork (leaf 140200686117023) (.fork (leaf 134804600693310393056346270) (leaf 4362592317)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4362592313) (leaf 4362592305)) (.fork (leaf 4362592289) (.fork (leaf 8657575999) (leaf 4362575929)))) (.fork (.fork (leaf 4362575921) (.fork (leaf 4362575905) (leaf 8657575997))) (.fork (leaf 4362543153) (.fork (leaf 4362543137) (leaf 8657575993))))) (.fork (.fork (.fork (leaf 4362477601) (.fork (leaf 8657575985) (leaf 8657575969))) (.fork (leaf 792320313167227029817276104736) (.fork (leaf 12953575613) (leaf 12953575609)))) (.fork (.fork (leaf 12953575585) (.fork (leaf 12953559217) (leaf 12953559201))) (.fork (leaf 12953526449) (.fork (leaf 12953526433) (leaf 17248559289)))))) (.fork (.fork (.fork (.fork (leaf 12953460897) (leaf 17248559281)) (.fork (leaf 17248559265) (.fork (leaf 1109271653573455062324326301856) (leaf 1597507)))) (.fork (.fork (leaf 54430456635395) (.fork (leaf 54430590853123) (leaf 54430859288579))) (.fork (leaf 54431396159491) (.fork (leaf 124807791796355) (leaf 124807926014083))))) (.fork (.fork (.fork (leaf 46734412161093) (.fork (leaf 55530505183301) (leaf 42336097181701))) (.fork (leaf 55531042054213) (.fork (leaf 46734143692805) (leaf 55530236715013)))) (.fork (.fork (leaf 97926090784102505085681668) (.fork (leaf 97926681115941660810297348) (leaf 97926681115943859833552900))) (.fork (leaf 117111747322053) (.fork (leaf 125907840344261) (leaf 112713432342661))))))) (.fork (.fork (.fork (.fork (.fork (leaf 125908377215173) (leaf 117111478853765)) (.fork (leaf 125907571875973) (.fork (leaf 125908377247941) (leaf 117111747289221)))) (.fork (.fork (leaf 136617030250594996665729156) (.fork (leaf 136617030286623793684693124) (leaf 136617030286625992707948676))) (.fork (leaf 47834058006599) (.fork (leaf 56630151028807) (leaf 43435608825863))))) (.fork (.fork (.fork (leaf 56630687899719) (.fork (leaf 47833655336967) (leaf 56629748359175))) (.fork (leaf 47834057990151) (.fork (leaf 98531217821732469624815622) (leaf 127008023060679)))) (.fork (.fork (leaf 118210990497927) (.fork (leaf 127007083520135) (leaf 127008023044231))) (.fork (leaf 137221566956385805480247430) (.fork (leaf 137221566992417901034094726) (leaf 1646665)))))) (.fork (.fork (.fork (.fork (leaf 40136939708425) (leaf 57729259970569)) (.fork (leaf 57730333810761) (.fork (leaf 57730333745161) (leaf 99135754527527676485877828)))) (.fork (.fork (leaf 99135164195684672269221896) (.fork (leaf 99135754527523827993837576) (leaf 99135754527527676485877768))) (.fork (leaf 99135754527527676485861384) (.fork (leaf 128107132035271) (leaf 128107132035269))))) (.fork (.fork (.fork (leaf 128107132035209) (.fork (leaf 137825513366366805143617672) (leaf 137826103698205960868233352))) (.fork (leaf 137826103698209809360273544) (.fork (leaf 137826103698209809360257160) (leaf 99740291233316286277107722)))) (.fork (.fork (leaf 138430640403999518663131274) (.fork (leaf 1679437) (leaf 51132727140421))) (.fork (leaf 59929625468997) (.fork (leaf 100344827939109294114947140) (leaf 100344827885064449117683724)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 100344827939109294114947084) (leaf 100344827939109294114897932)) (.fork (leaf 130306155323589) (.fork (leaf 114912724033677) (leaf 130306155323533)))) (.fork (.fork (leaf 130305886822541) (.fork (leaf 139035177109791426989342916) (leaf 139034586759936223286427788))) (.fork (leaf 139035177109791426989342860) (.fork (leaf 139035177109789777520525452) (leaf 61028197556295))))) (.fork (.fork (.fork (leaf 61029271330891) (.fork (leaf 61028197523471) (leaf 100948774286038799349235726))) (.fork (leaf 1712209) (.fork (leaf 62127843434573) (leaf 62127843434569)))) (.fork (.fork (leaf 62127843418185) (.fork (leaf 123709085556937) (leaf 140244250453817950360633488))) (.fork (leaf 140244250521373594172883088) (.fork (leaf 102158438020456222074355730) (leaf 140848787191137255437123730)))))) (.fork (.fork (.fork (.fork (leaf 140848787191138354948751506) (leaf 1744981)) (.fork (leaf 64327135158293) (.fork (leaf 64327672045589) (leaf 64327135043605)))) (.fork (.fork (leaf 102762089264516544363790356) (.fork (leaf 102762974726248130400632852) (leaf 102762974708232082422267924))) (.fork (leaf 102762974726248130400518164) (.fork (leaf 121510330785989) (leaf 134705007206611))))) (.fork (.fork (.fork (leaf 121510330785941) (.fork (leaf 134705007206597) (leaf 121510330671253))) (.fork (leaf 134705007206549) (.fork (leaf 141453323896930263275028676) (leaf 141452438435198677238186132)))) (.fork (.fork (leaf 141453323896930263275028628) (.fork (leaf 141453323878914215296663700) (leaf 141453323896930263274913940))) (.fork (leaf 1761367) (.fork (leaf 47834326425623) (leaf 103366625961301253300994070))))))) (.fork (.fork (.fork (.fork (.fork (leaf 103367511432038939215052822) (leaf 122609976631495)) (.fork (leaf 135804653068499) (.fork (leaf 122609976631447) (leaf 135804653068487)))) (.fork (.fork (leaf 122609976533143) (.fork (leaf 135804653068439) (leaf 142057860602721072089546950))) (.fork (leaf 142056975131983386175389846) (.fork (leaf 142057860602721072089546902) (leaf 142057860575698924233867414))))) (.fork (.fork (.fork (leaf 142057860602721072089448598) (.fork (leaf 1777753) (leaf 48934106603593))) (.fork (leaf 66526426882133) (.fork (leaf 66526426882121) (leaf 48934106505241)))) (.fork (.fork (leaf 66526426882073) (.fork (leaf 66526426865737) (leaf 48933972287513))) (.fork (leaf 66526426865689) (.fork (leaf 66526426767385) (leaf 103971162662587912732344344)))))) (.fork (.fork (.fork (.fork (leaf 123709622509781) (leaf 123709622509769)) (.fork (leaf 136904298930391) (.fork (leaf 123709622509721) (leaf 123709622493385)))) (.fork (.fork (leaf 136904298930389) (.fork (leaf 123709622493337) (leaf 136904298930377))) (.fork (leaf 123709622395033) (.fork (leaf 136904298930329) (leaf 138003542139035))))) (.fork (.fork (.fork (leaf 138003676356763) (.fork (leaf 138003407855771) (leaf 1810525))) (.fork (leaf 68725718556749) (.fork (leaf 51132995575837) (leaf 68725718556701)))) (.fork (.fork (leaf 68725718491165) (.fork (leaf 105180088500219139439820828) (leaf 105181121531399715726983196))) (.fork (leaf 105181121531399715726917660) (.fork (leaf 123709890928845) (leaf 139103322218709))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123709890928797) (leaf 139103322218701)) (.fork (leaf 123709890863261) (.fork (leaf 139103322218653) (leaf 121510330736797)))) (.fork (.fork (leaf 139103053717661) (.fork (leaf 143871470688569400049107100) (leaf 1826911))) (.fork (leaf 52232641437727) (.fork (leaf 105785658228184424664186910) (leaf 140202833862871))))) (.fork (.fork (.fork (leaf 123710025162911) (.fork (leaf 140202833862815) (leaf 144476007398866557538517150))) (.fork (leaf 144476007394360208863641758) (.fork (leaf 123710025212113) (leaf 145080544100153216969933008)))) (.fork (.fork (leaf 145079400388508748315492512) (.fork (leaf 145080544100153216969932960) (leaf 145080544100153216701431968))) (.fork (leaf 145080544100152117189804192) (.fork (leaf 98) (leaf 226)))))) (.fork (.fork (.fork (.fork (leaf 6913040483) (leaf 6913024067)) (.fork (leaf 7181459523) (.fork (leaf 6644326435) (leaf 876496006111077417330701516834)))) (.fork (.fork (leaf 15504023779) (.fork (leaf 16309313731) (leaf 16309313699))) (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 1876069) (leaf 64328745918563))))) (.fork (.fork (.fork (leaf 59930162520133) (.fork (leaf 59930162520101) (leaf 64328209031237))) (.fork (leaf 64328209031205) (.fork (leaf 55531981545509) (leaf 107598678076773038304034852)))) (.fork (.fork (leaf 130307766132963) (.fork (leaf 134705812644067) (leaf 128108474425541))) (.fork (leaf 128108474425509) (.fork (leaf 134706081079523) (leaf 130307497681093))))))) (.fork (.fork (.fork (.fork (.fork (leaf 130307497681061) (leaf 134705544192197)) (.fork (leaf 134705544192165) (.fork (leaf 125909316706469) (leaf 146289027247455171178430628)))) (.fork (.fork (leaf 1892455) (.fork (leaf 57731273482279) (leaf 65428391780451))) (.fork (leaf 61029808365639) (.fork (leaf 61029808365607) (leaf 65427854876743))))) (.fork (.fork (.fork (leaf 65427854876711) (.fork (leaf 131407277777123) (leaf 135805324288227))) (.fork (leaf 128108608643271) (.fork (leaf 128108608643239) (leaf 135805726941411)))) (.fork (.fork (leaf 131407143526599) (.fork (leaf 131407143526567) (leaf 135805190037703))) (.fork (leaf 135805190037671) (.fork (leaf 127008828350631) (leaf 146893563953245979992965286)))))) (.fork (.fork (.fork (.fork (leaf 1908841) (leaf 66528037642343)) (.fork (leaf 62129454243913) (.fork (leaf 62129454243881) (leaf 66528037642341)))) (.fork (.fork (leaf 62129454227529) (.fork (leaf 62129454227497) (leaf 66528037642313))) (.fork (leaf 66528037642281) (.fork (leaf 62129453998121) (leaf 136904835915977))))) (.fork (.fork (.fork (leaf 136904835915945) (.fork (leaf 128108608430249) (leaf 136904835899593))) (.fork (leaf 136904835899561) (.fork (leaf 128108474212521) (leaf 136904835670185)))) (.fork (.fork (leaf 147498100659037338362216648) (.fork (leaf 67627415068771) (leaf 138004616012003))) (.fork (leaf 138004481728715) (.fork (leaf 1941613) (leaf 68727060930661)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 62129722662989) (leaf 62129722662957)) (.fork (leaf 68727060930637) (.fork (leaf 68727060930605) (leaf 62129722466349)))) (.fork (.fork (leaf 139104127590605) (.fork (leaf 139104127393965) (leaf 148707174052606756505026764))) (.fork (leaf 148706731317236538923385004) (.fork (leaf 1957999) (leaf 69826572574823))))) (.fork (.fork (.fork (leaf 62129856897103) (.fork (leaf 62129856897071) (leaf 69826572574799))) (.fork (leaf 69826572574767) (.fork (leaf 62129856700463) (leaf 140203773452463)))) (.fork (.fork (leaf 149311710749391465442230478) (.fork (leaf 149311194236051052899713198) (leaf 149311710749391465442033838))) (.fork (leaf 1974385) (.fork (leaf 62129856946281) (leaf 62129856946257)))))) (.fork (.fork (.fork (.fork (leaf 62129856946225) (leaf 70926084202601)) (.fork (leaf 62129856913489) (.fork (leaf 62129722499121) (leaf 111225898279994892218925104)))) (.fork (.fork (leaf 67627817787491) (.fork (leaf 67627952005219) (leaf 67627683438675))) (.fork (leaf 67627683438643) (.fork (leaf 138005152948451) (leaf 138005287166179))))) (.fork (.fork (.fork (leaf 138005018599635) (.fork (leaf 2007157) (leaf 68727597867109))) (.fork (leaf 68727597867093) (.fork (leaf 68727597867061) (leaf 66528306045013)))) (.fork (.fork (leaf 66528306044981) (.fork (leaf 66528305913909) (leaf 68727329300533))) (.fork (leaf 68727329169461) (.fork (leaf 64328208916533) (leaf 112434676557187077582389300))))))) (.fork (.fork (.fork (.fork (.fork (leaf 112434676543674628493180980) (leaf 139104933028069)) (.fork (leaf 139104933028053) (.fork (leaf 139104933028021) (leaf 136905641205973)))) (.fork (.fork (leaf 136905641205941) (.fork (leaf 136905641074869) (leaf 139104664461525))) (.fork (leaf 139104664461493) (.fork (leaf 139104664330421) (leaf 151125025727869210456785108))))) (.fork (.fork (.fork (leaf 151125025727869210456785076) (.fork (leaf 151124878140404171691163828) (leaf 151125025714356761367576756))) (.fork (leaf 2023543) (.fork (leaf 69827109511271) (leaf 69827109511255)))) (.fork (.fork (leaf 69827109511223) (.fork (leaf 66528440279127) (leaf 66528440279095))) (.fork (leaf 66528440148023) (.fork (leaf 69826975031351) (leaf 113039213253971786519593014)))))) (.fork (.fork (.fork (.fork (leaf 113039213249465437307715638) (.fork (leaf 140204444672231) (leaf 140204444672215))) (.fork (leaf 140204444672183) (.fork (leaf 136905775440087) (leaf 136905775440055)))) (.fork (.fork (leaf 136905775308983) (.fork (leaf 140204310323415) (leaf 140204310192311))) (.fork (leaf 135805189939383) (.fork (leaf 151729562424653919393988822) (leaf 151729562424653919393988790))))) (.fork (.fork (.fork (leaf 151729341059218685667492022) (.fork (leaf 151729562420147570182111414) (leaf 2039929))) (.fork (leaf 66528440393833) (.fork (leaf 66528440393817) (leaf 66528440295513)))) (.fork (.fork (leaf 66528306077785) (.fork (leaf 66528305946681) (leaf 113643749955258445950943320))) (.fork (leaf 113643749955258445950943288) (.fork (leaf 113643749955258445950812216) (leaf 113643491687329514818043960))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072)) (.fork (leaf 152334099125940578825207992) (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848)))) (.fork (.fork (leaf 122) (.fork (leaf 250) (leaf 8523849851))) (.fork (leaf 8389615731) (.fork (leaf 8255266875) (leaf 935920755438411884356153589818))))) (.fork (.fork (.fork (leaf 17114833147) (.fork (leaf 17114816755) (leaf 16846315739))) (.fork (leaf 1252872095844639916863203786938) (.fork (leaf 2072701) (leaf 68727732084845)))) (.fork (.fork (leaf 68727732084829) (.fork (leaf 68727732084797) (leaf 68727732019261))) (.fork (leaf 114852675792886373586534460) (.fork (leaf 139105067245805) (leaf 139105067245789)))))) (.fork (.fork (.fork (.fork (leaf 139105067245757) (leaf 139105067180253)) (.fork (leaf 139105067049149) (.fork (leaf 153543024963568506460930236) (leaf 2089087)))) (.fork (.fork (leaf 69827243729007) (.fork (leaf 69827243728959) (leaf 69827243663455))) (.fork (leaf 69827243663423) (.fork (leaf 140204578889951) (leaf 140204578889919))))) (.fork (.fork (.fork (leaf 140204578824415) (.fork (leaf 140204578824383) (leaf 140204578693311))) (.fork (leaf 154147487882384119948886206) (.fork (leaf 2105473) (leaf 70927023743041)))) (.fork (.fork (leaf 70926889525313) (.fork (leaf 70926621089857) (leaf 141304358969537))) (.fork (leaf 141304358772929) (.fork (leaf 141304224751809) (leaf 141304224555201))))))) (.fork (.fork (.fork (.fork (.fork (leaf 141303956119745) (leaf 4210947)) (.fork (leaf 4235779) (.fork (leaf 4243715) (leaf 4268551)))) (.fork (.fork (leaf 4276483) (.fork (leaf 4301323) (leaf 4334095))) (.fork (leaf 4342019) (.fork (leaf 4366867) (leaf 4227337))))) (.fork (.fork (.fork (leaf 4309257) (.fork (leaf 4227341) (leaf 4227349))) (.fork (leaf 4243733) (.fork (leaf 4227353) (leaf 4260121)))) (.fork (.fork (leaf 4276505) (.fork (leaf 4325657) (leaf 4342041))) (.fork (leaf 4210971) (.fork (leaf 4243739) (leaf 4292891)))))) (.fork (.fork (.fork (.fork (leaf 4342043) (leaf 4227357)) (.fork (leaf 4243741) (.fork (leaf 4210975) (leaf 4260127)))) (.fork (.fork (leaf 4243749) (.fork (leaf 4210983) (leaf 4260135))) (.fork (leaf 4227369) (.fork (leaf 4276521) (leaf 4309289))))) (.fork (.fork (.fork (leaf 4358441) (.fork (leaf 4210987) (leaf 4292907))) (.fork (leaf 4309291) (.fork (leaf 4227373) (leaf 4243757)))) (.fork (.fork (leaf 4210995) (.fork (leaf 4276531) (leaf 4325683))) (.fork (leaf 4227381) (.fork (leaf 4243765) (leaf 4276533)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4358453) (leaf 4210999)) (.fork (leaf 4260151) (.fork (leaf 4211007) (leaf 4260159)))) (.fork (.fork (leaf 4227393) (.fork (leaf 4292929) (leaf 4325697))) (.fork (leaf 4227397) (.fork (leaf 4243781) (leaf 4211015))))) (.fork (.fork (.fork (leaf 4227401) (.fork (leaf 4260169) (leaf 4276553))) (.fork (leaf 4309321) (.fork (leaf 4342089) (leaf 4243787)))) (.fork (.fork (leaf 4227405) (.fork (leaf 4243789) (leaf 4211023))) (.fork (leaf 4260175) (.fork (leaf 4211027) (leaf 4325715)))))) (.fork (.fork (.fork (.fork (leaf 4227413) (leaf 4243797)) (.fork (leaf 4342101) (.fork (leaf 4211031) (leaf 4260183)))) (.fork (.fork (leaf 4227417) (.fork (leaf 4276569) (leaf 4243805))) (.fork (leaf 4292957) (.fork (leaf 4211039) (leaf 4211043))))) (.fork (.fork (.fork (leaf 4243811) (.fork (leaf 4276579) (leaf 4309347))) (.fork (leaf 4358499) (.fork (leaf 4243813) (leaf 4227441)))) (.fork (.fork (leaf 4260209) (.fork (leaf 4292977) (leaf 4309361))) (.fork (leaf 4227445) (.fork (leaf 4243829) (leaf 4211063))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4260215) (leaf 4227449)) (.fork (leaf 4260217) (.fork (leaf 4276601) (leaf 4325753)))) (.fork (.fork (leaf 4358521) (.fork (leaf 4211067) (leaf 4243835))) (.fork (leaf 4292987) (.fork (leaf 4325755) (leaf 4358523))))) (.fork (.fork (.fork (leaf 4227453) (.fork (leaf 4243837) (leaf 4407683))) (.fork (leaf 4432411) (.fork (leaf 4440451) (leaf 4465183)))) (.fork (.fork (leaf 4473219) (.fork (leaf 4497955) (leaf 4505987))) (.fork (leaf 4530727) (.fork (leaf 4538755) (leaf 4563499)))))) (.fork (.fork (.fork (.fork (leaf 4440453) (leaf 4407687)) (.fork (leaf 4473225) (.fork (leaf 4505993) (leaf 4440461)))) (.fork (.fork (leaf 4489613) (.fork (leaf 4505997) (leaf 4407695))) (.fork (leaf 4456847) (.fork (leaf 4489615) (leaf 4424085))))) (.fork (.fork (.fork (leaf 4440469) (.fork (leaf 4473237) (leaf 4456855))) (.fork (leaf 4473239) (.fork (leaf 4424089) (leaf 4456857)))) (.fork (.fork (leaf 4473241) (.fork (leaf 4522393) (leaf 4538777))) (.fork (leaf 4407707) (.fork (leaf 4440475) (leaf 4489627))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522395) (leaf 4538779)) (.fork (leaf 4440477) (.fork (leaf 4489629) (leaf 4407711)))) (.fork (.fork (leaf 4456863) (.fork (leaf 4489631) (leaf 4424101))) (.fork (leaf 4440485) (.fork (leaf 4473253) (leaf 4407719))))) (.fork (.fork (.fork (leaf 4456871) (.fork (leaf 4473255) (leaf 4424105))) (.fork (leaf 4456873) (.fork (leaf 4473257) (leaf 4506025)))) (.fork (.fork (leaf 4407723) (.fork (leaf 4489643) (leaf 4506027))) (.fork (leaf 4424109) (.fork (leaf 4440493) (leaf 4489645)))))) (.fork (.fork (.fork (.fork (leaf 4506029) (leaf 4407727)) (.fork (leaf 4456879) (.fork (leaf 4489647) (leaf 4407731)))) (.fork (.fork (leaf 4473267) (.fork (leaf 4522419) (leaf 4424117))) (.fork (leaf 4440501) (.fork (leaf 4407735) (leaf 4456887))))) (.fork (.fork (.fork (leaf 4473271) (.fork (leaf 4424125) (leaf 4440509))) (.fork (leaf 4489661) (.fork (leaf 4555197) (leaf 4407743)))) (.fork (.fork (leaf 4456895) (.fork (leaf 4489663) (leaf 4424129))) (.fork (leaf 4456897) (.fork (leaf 4489665) (leaf 4522433))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4555201) (leaf 4424133)) (.fork (leaf 4440517) (.fork (leaf 4473285) (leaf 4407751)))) (.fork (.fork (leaf 4456903) (.fork (leaf 4473287) (leaf 4424137))) (.fork (leaf 4456905) (.fork (leaf 4473289) (leaf 4506057))))) (.fork (.fork (.fork (leaf 4407755) (.fork (leaf 4489675) (leaf 4506059))) (.fork (leaf 4424141) (.fork (leaf 4440525) (leaf 4424145)))) (.fork (.fork (leaf 4489681) (.fork (leaf 4506065) (leaf 4407763))) (.fork (leaf 4473299) (.fork (leaf 4522451) (leaf 4424149)))))) (.fork (.fork (.fork (.fork (leaf 4440533) (leaf 4473301)) (.fork (leaf 4407767) (.fork (leaf 4456919) (leaf 4424157)))) (.fork (.fork (leaf 4440541) (.fork (leaf 4489693) (leaf 4522461))) (.fork (leaf 4538845) (.fork (leaf 4407775) (leaf 4456927))))) (.fork (.fork (.fork (leaf 4489695) (.fork (leaf 4522463) (leaf 4424161))) (.fork (leaf 4456929) (.fork (leaf 4489697) (leaf 4522465)))) (.fork (.fork (leaf 4538849) (.fork (leaf 4407779) (leaf 4440547))) (.fork (leaf 4473315) (.fork (leaf 4555235) (leaf 4440549)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407783) (leaf 4424169)) (.fork (leaf 4440557) (.fork (leaf 4506093) (leaf 4407791)))) (.fork (.fork (leaf 4456943) (.fork (leaf 4489711) (leaf 4424181))) (.fork (leaf 4440565) (.fork (leaf 4473333) (leaf 4407799))))) (.fork (.fork (.fork (leaf 4456951) (.fork (leaf 4424185) (leaf 4456953))) (.fork (leaf 4473337) (.fork (leaf 4522489) (leaf 4555257)))) (.fork (.fork (leaf 4407803) (.fork (leaf 4440571) (leaf 4489723))) (.fork (leaf 4522491) (.fork (leaf 4555259) (leaf 4424189)))))) (.fork (.fork (.fork (.fork (leaf 4440573) (leaf 4489725)) (.fork (leaf 4407807) (.fork (leaf 4456959) (leaf 4489727)))) (.fork (.fork (leaf 9663807499) (.fork (leaf 9664815120) (leaf 1204235))) (.fork (leaf 286731) (.fork (leaf 1335307) (leaf 12080021515))))) (.fork (.fork (.fork (leaf 12214255627) (.fork (leaf 548875) (leaf 1597451))) (.fork (leaf 13422362635) (.fork (leaf 13690830859) (leaf 14227767307)))) (.fork (.fork (leaf 14362001419) (.fork (leaf 15033171979) (leaf 876555))) (.fork (leaf 1925131) (.fork (leaf 942091) (leaf 1990795))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16643981323) (leaf 9663832080)) (.fork (leaf 9866182672) (.fork (leaf 83572547584016) (leaf 9663963152)))) (.fork (.fork (leaf 10939924496) (.fork (leaf 95667175669776) (leaf 98965710602256))) (.fork (leaf 100065222246416) (.fork (leaf 9664159760) (leaf 12550537232))))) (.fork (.fork (.fork (leaf 9664225296) (.fork (leaf 13087408144) (leaf 109960827043856))) (.fork (leaf 112159850332176) (.fork (leaf 116557896908816) (leaf 117657408552976)))) (.fork (.fork (leaf 14698020880) (.fork (leaf 123154966773776) (leaf 9664552976))) (.fork (leaf 15771762704) (.fork (leaf 9664618512) (leaf 16308633616)))))) (.fork (.fork (.fork (.fork (leaf 136349106503696) (leaf 10200743955)) (.fork (leaf 10201751576) (.fork (leaf 1335315) (leaf 12080021523)))) (.fork (.fork (leaf 12080799796) (.fork (leaf 12214255635) (leaf 12215017526))) (.fork (leaf 1204283) (.fork (leaf 548883) (leaf 1597459))))) (.fork (.fork (.fork (leaf 1204291) (.fork (leaf 13422362643) (leaf 13422977096))) (.fork (leaf 13690830867) (.fork (leaf 14228283476) (leaf 14362001427)))) (.fork (.fork (leaf 15033171987) (.fork (leaf 876563) (leaf 1925139))) (.fork (leaf 1204331) (.fork (leaf 942099) (leaf 1204339)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16643981331) (leaf 10200834072)) (.fork (leaf 98966247473176) (.fork (leaf 10201030680) (leaf 10201096216)))) (.fork (.fork (leaf 109961363914776) (.fork (leaf 112160387203096) (leaf 116558433779736))) (.fork (leaf 117657945423896) (.fork (leaf 123155503644696) (leaf 10201423896))))) (.fork (.fork (.fork (leaf 10201489432) (.fork (leaf 136349643374616) (leaf 12080021539))) (.fork (leaf 483363) (.fork (leaf 1335363) (leaf 13422362659)))) (.fork (.fork (leaf 13423108168) (.fork (leaf 13690830883) (leaf 13691543628))) (.fork (leaf 14227767331) (.fork (leaf 14362001443) (leaf 1794211)))))) (.fork (.fork (.fork (.fork (leaf 15033172003) (leaf 876579)) (.fork (leaf 942115) (.fork (leaf 16643981347) (leaf 11677491246)))) (.fork (.fork (leaf 13087653934) (.fork (leaf 109962840309806) (leaf 112161863598126))) (.fork (leaf 116559910174766) (.fork (leaf 123156980039726) (leaf 11677884462))))) (.fork (.fork (.fork (leaf 136351119769646) (.fork (leaf 100067638165556) (leaf 12080078900))) (.fork (leaf 12080144436) (.fork (leaf 13087703092) (leaf 109963242962996)))) (.fork (.fork (leaf 112162266251316) (.fork (leaf 116560312827956) (leaf 117659824472116))) (.fork (leaf 123157382692916) (.fork (leaf 12080472116) (leaf 12080537652))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12214296630) (leaf 12214362166)) (.fork (leaf 13087719478) (.fork (leaf 109963377180726) (leaf 112162400469046)))) (.fork (.fork (leaf 116560447045686) (.fork (leaf 117659958689846) (leaf 123157516910646))) (.fork (leaf 12214689846) (.fork (leaf 12214755382) (leaf 548923))))) (.fork (.fork (.fork (leaf 1531971) (.fork (leaf 1597627) (leaf 13422362683))) (.fork (leaf 13690830907) (.fork (leaf 14227767355) (leaf 14362001467)))) (.fork (.fork (leaf 15033172027) (.fork (leaf 15033917536) (leaf 876603))) (.fork (leaf 1532011) (.fork (leaf 1532019) (leaf 16643981371)))))) (.fork (.fork (.fork (.fork (leaf 13422362691) (leaf 13423370312)) (.fork (leaf 13690830915) (.fork (leaf 13691805772) (leaf 14227767363)))) (.fork (.fork (leaf 14362001475) (.fork (leaf 1794243) (leaf 15033172035))) (.fork (leaf 876611) (.fork (leaf 1925187) (leaf 942147))))) (.fork (.fork (.fork (leaf 1990723) (.fork (leaf 1597555) (leaf 16643981379))) (.fork (leaf 16644595832) (.fork (leaf 112163608428616) (leaf 116561655005256)))) (.fork (.fork (leaf 117661166649416) (.fork (leaf 14698479688) (leaf 123158724870216))) (.fork (leaf 13422649416) (.fork (leaf 15772221512) (leaf 13422714952)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16309092424) (leaf 136352864600136)) (.fork (leaf 117661435084876) (.fork (leaf 14698512460) (leaf 123158993305676)))) (.fork (.fork (leaf 13691150412) (.fork (leaf 136353133035596) (leaf 117661971955796))) (.fork (leaf 123159530176596) (.fork (leaf 14227955796) (leaf 14228021332))))) (.fork (.fork (.fork (leaf 136353669906516) (.fork (leaf 123159664394326) (leaf 14362173526))) (.fork (leaf 14362239062) (.fork (leaf 136353804124246) (leaf 1925339)))) (.fork (.fork (leaf 1794163) (.fork (leaf 1990875) (leaf 16644792440))) (.fork (leaf 15033262176) (.fork (leaf 15033327712) (leaf 136354475212896)))))) (.fork (.fork (.fork (.fork (leaf 16643981419) (leaf 16643981427)) (.fork (leaf 16644989048) (.fork (leaf 97) (leaf 469803011)))) (.fork (.fork (leaf 2348851203) (.fork (leaf 4496334851) (leaf 10939834499))) (.fork (leaf 78582687194285503361908741) (.fork (leaf 12645390409731) (leaf 21441483431939))))) (.fork (.fork (.fork (leaf 79187223900077411688054791) (.fork (leaf 79791760605869320014209030) (leaf 79791760605869320014209028))) (.fork (leaf 42333143932933) (.fork (leaf 1171471) (leaf 43432789794823)))) (.fork (.fork (leaf 43433863536647) (.fork (leaf 43433863667727) (leaf 81604190059559036492267526))) (.fork (leaf 99516339626117) (.fork (leaf 122109329903209914249134212) (leaf 47830836371463))))))) (.fork (.fork (.fork (.fork (.fork (leaf 84022336846697872777953286) (leaf 84023517546408279781031942)) (.fork (leaf 118209782210711) (.fork (leaf 18143619751945) (leaf 2080612379)))) (.fork (.fork (leaf 3959676955) (.fork (leaf 51129505521691) (leaf 18144022454287))) (.fork (leaf 52229017165851) (.fork (leaf 17044242358287) (leaf 52228882915351))))) (.fork (.fork (.fork (leaf 34636696870927) (.fork (leaf 52228882915343) (leaf 52231030431771))) (.fork (leaf 87046200935750735069642768) (.fork (leaf 54428443107331) (leaf 54428711542787)))) (.fork (.fork (leaf 124806583574659) (.fork (leaf 29139809902597) (leaf 55528894308389))) (.fork (leaf 55528088969221) (.fork (leaf 55528357404677) (leaf 1368103)))))) (.fork (.fork (.fork (.fork (leaf 30239724216359) (leaf 25841275035655)) (.fork (leaf 56628003282983) (.fork (leaf 56628003266567) (leaf 56628540137479)))) (.fork (.fork (leaf 89462576903014139050622984) (.fork (leaf 128104984289447) (leaf 128104984289445))) (.fork (leaf 33538124898341) (.fork (leaf 24741897609229) (leaf 59926403964965))))) (.fork (.fork (.fork (leaf 59927477723179) (.fork (leaf 59927477723173) (leaf 34637770743847))) (.fork (leaf 25841409253391) (.fork (leaf 34637770743823) (leaf 91277957943850287122169894)))) (.fork (.fork (leaf 91277957880799342247591950) (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102))) (.fork (leaf 97318524477583) (.fork (leaf 1466419) (leaf 64324987412517))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 134702322573461) (leaf 34638307680295)) (.fork (leaf 65425170161715) (.fork (leaf 30239992635415) (leaf 34638307581975)))) (.fork (.fork (leaf 135801968418983) (.fork (leaf 35737953542185) (leaf 94300641405253634983526424))) (.fork (leaf 12953575601) (.fork (leaf 17248559295) (leaf 17248559293))))) (.fork (.fork (.fork (leaf 124808731320451) (.fork (leaf 1613893) (leaf 55531042086981))) (.fork (leaf 46734412128261) (.fork (leaf 136617030286625992909299906) (leaf 1630279)))) (.fork (.fork (leaf 56630687948871) (.fork (leaf 56630151012359) (leaf 44535120453641))) (.fork (leaf 57729259986953) (.fork (leaf 48933166948361) (leaf 48933703852041)))))) (.fork (.fork (.fork (.fork (leaf 57729796874249) (leaf 99135754491495030974873608)) (.fork (leaf 114912455614661) (.fork (leaf 137826103698209809360273604) (leaf 51132458688581)))) (.fork (.fork (leaf 59928551710789) (.fork (leaf 42336231399437) (leaf 59929625469003))) (.fork (leaf 51132458639373) (.fork (leaf 52232238784583) (leaf 52232238784527))))) (.fork (.fork (.fork (leaf 52232104534031) (.fork (leaf 100949364644900102929465414) (leaf 100949364581849158054887438))) (.fork (leaf 100949364644900102929465358) (.fork (leaf 100949364644900102929432590) (leaf 100949364644899552838074382)))) (.fork (.fork (leaf 102158438020455122562727954) (.fork (leaf 51132995625029) (leaf 46734814781461))) (.fork (leaf 102762974726246480931749908) (.fork (leaf 65427317923927) (leaf 65426915254343))))))) (.fork (.fork (.fork (.fork (.fork (leaf 48934106488855) (leaf 65427317907479)) (.fork (leaf 65426780905495) (.fork (leaf 103367511405016791359471638) (leaf 103367511432038389123694614)))) (.fork (.fork (leaf 135804116066455) (.fork (leaf 48934106603545) (leaf 103972048137830297584173128))) (.fork (leaf 103972048137830297584074776) (.fork (leaf 103972048137830297449857048) (leaf 119311441764505))))) (.fork (.fork (.fork (leaf 119311441666201) (.fork (leaf 136903762043033) (leaf 136903762026649))) (.fork (leaf 136903761928345) (.fork (leaf 105181121531399715726983244) (leaf 69825364418639)))) (.fork (.fork (leaf 69825364418591) (.fork (leaf 69825364353055) (leaf 145080544100153216969867424))) (.fork (leaf 7181475939) (.fork (leaf 7718346851) (leaf 6778806339)))))) (.fork (.fork (.fork (.fork (leaf 6778806307) (leaf 7181492323)) (.fork (leaf 6913024035) (.fork (leaf 15369789603) (leaf 59930430972003)))) (.fork (.fork (leaf 64328477483107) (.fork (leaf 57731139264581) (leaf 57731139264549))) (.fork (leaf 65427989127267) (.fork (leaf 56631493189671) (leaf 108203214782563847118569510))))) (.fork (.fork (.fork (leaf 108807751456828358694338600) (.fork (leaf 67627280851043) (leaf 67627146567755))) (.fork (leaf 67627146567723) (.fork (leaf 70926084186217) (leaf 62129722695761)))) (.fork (.fork (leaf 70926084153425) (.fork (leaf 111225898279995991999184976) (leaf 111225898279995991999184944))) (.fork (leaf 111225344864161882050265136) (.fork (leaf 111225898279995991998988336) (leaf 111225898279995991730552880)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138005018599603) (leaf 134705544077493)) (.fork (leaf 69826975162455) (.fork (leaf 69826975162423) (leaf 65427854778423)))) (.fork (.fork (leaf 113039213253971786519461942) (.fork (leaf 113038991888536552793096246) (leaf 66528440164409))) (.fork (leaf 152334099125940578825339064) (.fork (leaf 8523833459) (leaf 8523833451))))) (.fork (.fork (.fork (leaf 8523833403) (.fork (leaf 68727732019293) (leaf 69827243728991))) (.fork (leaf 69827243532351) (.fork (leaf 115457138711701987074490430) (leaf 141304358985951)))) (.fork (.fork (leaf 4309251) (.fork (leaf 4227333) (leaf 4210951))) (.fork (leaf 4276489) (.fork (leaf 4210959) (leaf 4260111)))))) (.fork (.fork (.fork (.fork (leaf 4210967) (leaf 4260119)) (.fork (leaf 4276503) (.fork (leaf 4342047) (leaf 4325665)))) (.fork (.fork (leaf 4227365) (.fork (leaf 4276519) (leaf 4210991))) (.fork (leaf 4260143) (.fork (leaf 4292911) (leaf 4358447))))) (.fork (.fork (.fork (leaf 4243763) (.fork (leaf 4276535) (leaf 4276537))) (.fork (leaf 4260161) (.fork (leaf 4260167) (leaf 4211019)))) (.fork (.fork (leaf 4292939) (.fork (leaf 4309323) (leaf 4342095))) (.fork (leaf 4276563) (.fork (leaf 4227421) (leaf 4260191))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4211047) (leaf 4260199)) (.fork (leaf 4227433) (.fork (leaf 4211071) (leaf 4260223)))) (.fork (.fork (leaf 4292991) (.fork (leaf 4358527) (leaf 4424069))) (.fork (leaf 4473221) (.fork (leaf 4407703) (leaf 4424093))))) (.fork (.fork (.fork (leaf 4555175) (.fork (leaf 4473269) (leaf 4538823))) (.fork (leaf 4473303) (.fork (leaf 4489709) (leaf 1531915)))) (.fork (.fork (leaf 1138755) (.fork (leaf 1990667) (leaf 11677319187))) (.fork (leaf 14227767315) (.fork (leaf 10939990040) (leaf 95667712540696)))))) (.fork (.fork (.fork (.fork (leaf 13087473688) (.fork (leaf 11677319203) (leaf 12214255651))) (.fork (leaf 12215148598) (.fork (leaf 1531939) (leaf 14362632278)))) (.fork (.fork (leaf 15033720928) (.fork (leaf 16644333688) (leaf 100067235512366))) (.fork (leaf 16308879406) (.fork (leaf 12550832180) (leaf 14698315828))))) (.fork (.fork (.fork (leaf 14698332214) (.fork (leaf 16308944950) (leaf 136351656640566))) (.fork (leaf 16644530296) (.fork (leaf 1794115) (leaf 14698594390)))) (.fork (.fork (leaf 16309207126) (.fork (leaf 15034179680) (leaf 16309289056))) (.fork (leaf 192) (.fork (leaf 64) (leaf 112))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem bankLink {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) bank :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.sepC 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.sepC 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 3 (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.sepC 5 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [1, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [1, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 9 (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 2, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [2, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.sepC 11 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 15] (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [10, 15, 3] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.pinC 12 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), (sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.sepC 13 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 10] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.sepC 15 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [14, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.sepC 17 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [21, 25, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.sepC 19 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 21 (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.sepC 22 (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 18, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.sepC 23 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 25 (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 29, 57] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 25 0 [24, 17, 9] (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [24, 17, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [29, 17, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 25 1 [29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [29, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [17, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.sepC 26 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [30, 18, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 26 0 [30, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.sepC 27 (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), (sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.sepC 29 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.sepC 30 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.sepC 32 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [38, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.sepC 35 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 3] (by decide))), (sz.lift (by decide) (m.upC 35 0 [33, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [34, 39, 51] (by decide))), (sz.lift (by decide) (m.upC 35 1 [33, 39, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 35 1 [39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.sepC 37 (by decide))), (sz.lift (by decide) (m.upC 37 0 [39, 33, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 1 [33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 34, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 38 0 [36, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 39 (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [38, 37, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 35, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 0 [37, 35, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide))), (sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.sepC 41 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [40, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [45, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 0 [33, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 33] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 45, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [45, 33, 57] (by decide))), (sz.lift (by decide) (m.upC 41 1 [45, 33, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 42 (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [40, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 46, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 34, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 35, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 35, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [41, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 47] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.sepC 45 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [41, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [41, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 0 [41, 61, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 0 [37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 37] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.sepC 46 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [42, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 39] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), (sz.lift (by decide) (m.pinC 48 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 50 (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 51 (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.sepC 54 (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 62, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 55 (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 39] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 23] (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 51, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [54, 51, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [53, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 49, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.sepC 59 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 43] (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 51, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 59 0 [57, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [57, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.sepC 63 (by decide))), (sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [59, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), (sz.lift (by decide) (m.conC 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.conC 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 3 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 3 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), (sz.lift (by decide) (m.bitC 9 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), (sz.lift (by decide) (m.bitC 11 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), (sz.lift (by decide) (m.bitC 12 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), (sz.lift (by decide) (m.bitC 13 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), (sz.lift (by decide) (m.bitC 14 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), (sz.lift (by decide) (m.bitC 18 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 19 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), (sz.lift (by decide) (m.bitC 20 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), (sz.lift (by decide) (m.bitC 21 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), (sz.lift (by decide) (m.bitC 25 0 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 25 0 4 (by decide))), (sz.lift (by decide) (m.bitC 26 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), (sz.lift (by decide) (m.bitC 30 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), (sz.lift (by decide) (m.bitC 31 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), (sz.lift (by decide) (m.bitC 34 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 4 (by decide))), (sz.lift (by decide) (m.bitC 36 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), (sz.lift (by decide) (m.bitC 38 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), (sz.lift (by decide) (m.bitC 40 0 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), (sz.lift (by decide) (m.bitC 41 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), (sz.lift (by decide) (m.bitC 42 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 43 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 0 2 (by decide))), (sz.lift (by decide) (m.bitC 45 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 45 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), (sz.lift (by decide) (m.bitC 55 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), (sz.lift (by decide) (m.bitC 55 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), (sz.lift (by decide) (m.bitC 58 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), (sz.lift (by decide) (m.bitC 59 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), (sz.lift (by decide) (m.bitC 60 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), (sz.lift (by decide) (m.bitC 60 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), (sz.lift (by decide) (m.bitC 0 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 6 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), (sz.lift (by decide) (m.conC 7 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 8 (by decide))), (sz.lift (by decide) (m.bitC 0 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 9 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), (sz.lift (by decide) (m.conC 10 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), (sz.lift (by decide) (m.bitC 2 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 3 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 1 3 (by decide))), (sz.lift (by decide) (m.bitC 5 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 5 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 3 (by decide))), (sz.lift (by decide) (m.bitC 6 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 6 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 1 2 (by decide))), (sz.lift (by decide) (m.bitC 9 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 2 (by decide))), (sz.lift (by decide) (m.bitC 10 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 10 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), (sz.lift (by decide) (m.bitC 11 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), (sz.lift (by decide) (m.bitC 11 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), (sz.lift (by decide) (m.bitC 12 1 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), (sz.lift (by decide) (m.bitC 12 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 2 (by decide))), (sz.lift (by decide) (m.bitC 14 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 2 (by decide))), (sz.lift (by decide) (m.bitC 17 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 2 (by decide))), (sz.lift (by decide) (m.bitC 18 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 2 (by decide))), (sz.lift (by decide) (m.bitC 19 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), (sz.lift (by decide) (m.bitC 19 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), (sz.lift (by decide) (m.bitC 20 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), (sz.lift (by decide) (m.bitC 21 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 21 1 3 (by decide))), (sz.lift (by decide) (m.bitC 22 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), (sz.lift (by decide) (m.bitC 25 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), (sz.lift (by decide) (m.bitC 26 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 1 0 (by decide))), (sz.lift (by decide) (m.bitC 29 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 29 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 1 4 (by decide))), (sz.lift (by decide) (m.bitC 30 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 30 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 1 2 (by decide))), (sz.lift (by decide) (m.bitC 31 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), (sz.lift (by decide) (m.bitC 31 1 3 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 4 (by decide))), (sz.lift (by decide) (m.bitC 33 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 2 (by decide))), (sz.lift (by decide) (m.bitC 34 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 34 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), (sz.lift (by decide) (m.bitC 36 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), (sz.lift (by decide) (m.bitC 39 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 39 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 39 1 3 (by decide))), (sz.lift (by decide) (m.bitC 40 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), (sz.lift (by decide) (m.bitC 41 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), (sz.lift (by decide) (m.bitC 41 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), (sz.lift (by decide) (m.bitC 45 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 2 (by decide))), (sz.lift (by decide) (m.bitC 45 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), (sz.lift (by decide) (m.bitC 46 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 46 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 3 (by decide))), (sz.lift (by decide) (m.bitC 47 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 2 (by decide))), (sz.lift (by decide) (m.bitC 47 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), (sz.lift (by decide) (m.bitC 49 1 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 50 1 0 (by decide))), (sz.lift (by decide) (m.bitC 51 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 3 (by decide))), (sz.lift (by decide) (m.bitC 54 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 2 (by decide))), (sz.lift (by decide) (m.bitC 57 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 2 (by decide))), (sz.lift (by decide) (m.bitC 58 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), (sz.lift (by decide) (m.bitC 59 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), (sz.lift (by decide) (m.bitC 60 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), (sz.lift (by decide) (m.bitC 61 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), (sz.lift (by decide) (m.bitC 61 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), (sz.lift (by decide) (m.bitC 62 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 7 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 7 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 8 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 25 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 8 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 8 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 11 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 59 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 41 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 59 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), ⟨extraU1, (sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), (sz.lift (by decide) (m.upC 6 0 [2, 14, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [2, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 2, 42] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [9, 15, 3] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 15, 45] (by decide))), (sz.lift (by decide) (m.upC 14 0 [15, 12, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [21, 1, 49] (by decide))), (sz.lift (by decide) (m.sepC 18 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [26, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [18, 23, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [17, 23, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 5] (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 17, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [17, 29, 53] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 18, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [23, 18, 6] (by decide))), ⟨(sz.lift (by decide) (m.sepC 24 (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 17, 57] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 25 1 [24, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 18, 10] (by decide))), (sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 1 [24, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), (sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))), (sz.lift (by decide) (m.sepC 34 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [38, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [38, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 39, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [34, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [33, 43, 3] (by decide))), (sz.lift (by decide) (m.upC 35 0 [39, 43, 3] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 35 0 [39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 33, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 5] (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 45, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [39, 34, 46] (by decide))), (sz.lift (by decide) (m.upC 38 0 [39, 46, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 38 0 [36, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [40, 45, 33] (by decide))), (sz.lift (by decide) (m.upC 41 0 [40, 33, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [43, 46, 58] (by decide))), (sz.lift (by decide) (m.upC 42 0 [43, 34, 58] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 42 0 [43, 34, 10] (by decide))), (sz.lift (by decide) (m.upC 42 0 [46, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 59, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 46 0 [42, 38, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 0 [42, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [38, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [53, 51, 63] (by decide))), (sz.lift (by decide) (m.upC 55 0 [53, 51, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 55 0 [51, 63, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [63, 60, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 0 0 (by decide))), (sz.lift (by decide) (m.bitC 2 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 3 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), (sz.lift (by decide) (m.bitC 6 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), (sz.lift (by decide) (m.bitC 10 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 10 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 4 (by decide))), (sz.lift (by decide) (m.bitC 15 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 2 (by decide))), (sz.lift (by decide) (m.bitC 22 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 2 (by decide))), (sz.lift (by decide) (m.bitC 22 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 24 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 2 (by decide))), (sz.lift (by decide) (m.bitC 27 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), (sz.lift (by decide) (m.bitC 36 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 3 (by decide))), (sz.lift (by decide) (m.bitC 38 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 40 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), (sz.lift (by decide) (m.bitC 46 0 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), (sz.lift (by decide) (m.bitC 50 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 51 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), (sz.lift (by decide) (m.bitC 62 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 4 (by decide))), (sz.lift (by decide) (m.bitC 1 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 1 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), (sz.lift (by decide) (m.bitC 13 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 18 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), (sz.lift (by decide) (m.bitC 34 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 2 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 22 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 42 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 31 1 (by decide))), ⟨(sz.lift (by decide) (m.pinC 31 0 (by decide))), extraU0⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end Packed33Bank.Shared0


namespace Packed33Bank.L0Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed33Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x32b012b4115a00ac1f2d83cb01cb4365a0b2c032dc3a581a5a052d0c960496c02583c5a0e2d03160d16f05160116870b41858085b0416001687f341f980f9b86f302f34079a1dcc0dcd8173067341398039be1ecc0ecd036686b302b3602cc1ccd066681330233700660fa683d340e98369b05a601a6875303537815306534129a014c1e4d839301934349a0a4c024dc3898189a044d04260026c3f181f1a078c1b8df82e300e343b1a0d8c058d866302634031a1e8c0e8dc0d18351a0a8d01460e46c1918091a088c008de1f0c0f0d038686c302c36030c1d0d068681430643704860086878341c180c1b0d060506808307037c1818081a080d00060ffac1fe80fea1bf505fa01fae1df40df502fa867d027d601f41ef5077a037af0d7a057a80bd439e819eb027a047a803d43ee81eeb81dd06dd416ea03741d75835d015d432e812ebf805d079d41cea06741a75829d009d438ea0c740475c10e800ea1fb507da03dac3768176a03b50eda06daf02da0cda826d403683d6b075a035a86ad41568056b872d032d4096a08b400b587cd03cd40e68366be0b3403350e9a834d014d619340935009a878d038d7031a0d1a828d40468386b061a021a820d000d787f503f540faa1bd40bd580f5077541baa05d419d5c13a803aa1ed5076a036ac35a815aa02d41cd5f83350135411aa00d41f5583d501d5436aa0b540355c3aa81aaa05550caa04aac02a83caa0e540655e1a540a55012a87150315604540855002a87e503e5703ca0dca82e5407283b2b06ca02ca866502657c03283d2a0e95034a0d4ac1528052a1c95064a024ae089400950f8a83c501c561b140b15018a0e8af068a028a864541228022b0f0a070a818543428142b808507054182a04140815800507f941fc80fcbfc37c817ca03e50ef206f2c0bc833ca09e500f20f72e0ee406e50d7282b900b961ce40ce5027282390039787d903d940eca1b640b6580d9075941aca05641965c12c802ca1e6507320332c34c814ca02641c65f063202328219400c83f4b07d203d286e941748074b8769036940b4a19a409a5806907a941d480d4bc3548154a02a50e520652c0948114a00a50f920792e07241b25059280c9074960d2405250c920492fc02483c4a0e2503120d12c1448044a1c2506120212e082400250fe283f101f161bc40bc501e20ee2f06e202e2867141388038b0f62076281b143588158b80b107314198a04c408c5803107d141e880e8be1b440b4501a28751035160544194504a280510791707220322869141488048b0e220622811102117801107e141f0a07841b8582e100e143b0a0d840585c3308130a01850f420742c0d08350a0a840285fc3908190a048504420042c3e081e0a07050d820582e03041d050682814106416090401050f02838101817868102814040a1c040c05810102014000a1ff80ff9c0ff037f20bf901fc0efcc1bf00bf219f809f9f00fc0f7c83be40df035f3057c017c873e419f009f3863e023e401f21f780f7981de06de416f006f3c3af01af205790cbc04bcc02f03cf20e79033c0d3ce0a7802790e3c831e011e6087800790fdc07dcfc0f7037720bb901dc0edcc1b700b7219b904dc00dce1eb80eb9035c86ae02ae602b81cb9065c025cf045c005c87ce41e700e730d9c059c80ce43a701a73814e064e4127201381e39838e018e434701473e02381c39061c810e020e600381fd907ec81f606f6705ec01ec877641bb00bb30cec04ec807607b6783b601b6435b20ad802d987360336409b208d800d9c3eb01eb207590dac05acc06b03ab20d580559ff0cac04ac805643cb01cb3032c0d2c8296404b038b383160116410b200581f9983e601e6437320b980399e1d980d9902cc86660266601981e99074c81a606a67054c014c8726419300933044c004c87c603c67c0e3036320b19018c0e8cc1a300a321919048c008ce1e180e19030c86860286602181c19060c020cf040c000c87fa41fd00fd30df405f480fa43bd01bd3817a067a413d201e81ee983ba01ba435d015d3f01740e74833a409d011d300740fb483da40ed036d382da00da43ad20d680569865a025a402d03cd3c1cd00cd21a6905340134c38d018d2046904340034e1fa80fa903d486ea02ea603a81da906d402d4f866a026a403521ea80ea981aa06aa4155202a81ca9c1950095208a900540f94c1e500e521b280b29e03281d290694814a064a6092801290f14838a018a70d140514808a43850185302140414800a07f27f07e403e486f24179007930ee406e48172433901393807207b241d9206c81ac982b200b2439920cc804c9e08c800c90fa483d201d261b480b4901a487520352702a40ca48252402903c9307240324869202927c049038920c4902240424c00903f120f8903c40dc4e0b8803890ec48362016261988098900c40f44f0744034486a24151005130e440644812241110011387c203c240e121b080b0980c2074241a100a13f0c840484804243c101c1303040d048282404103813830201024101200081ff183fc01fc437e017e3c07e03be20df102f80cf8c13e003e21ef107780378e1af00af10178873c033c604f008f100780fb8f83dc01dc436e20b700371875c035c40ae219700971c02e03ce20e7103380d38c14e004e21c700c71e04700871003887ec03ec607b01bb105d880ec076c706d802d8866c4136003630f58075881ac06ac7f82ac00ac439620cb004b1822c002c43e620f300731c3660166203310e980698c0a603262093100980f18f07180318868c4146004630e180618810c41060006387f403f440fa21bd00bd180f4077441ba00ba3e19d009d100e887b403b4606d01ad1056880b407347066802688234401a03ea307a803a886d402d4780d4075441aa2055019518254005443ca20e500651c34a014a202510e280628c08a010a200501f91f83e401e4437220b9003918764036440b2219900991c03203d220e9103480d48c152005221c900c91e04900891004887c403c4607101b11058880c4074470688028886444122002230f080708818406847c142004221c1106080208c102000221fe107f003f0e1be00be101f087780378605e019e104f000f0f0f70077081b8435c015c301700e708338409c011c3803807d841ec207601b6182d800d843ac01ac3f81580658412c201601e6183980198434c20a600261c38c018c2046104300030c3f401f4207a10dd005d0f01d00ed0836840b40334304d000d087a841d400d4386a802a8405421ca00ca181280228401403e43e0f2007210d9082c800c861d200d21029086480248700900f10838840c4034430510011087080308781080208400421fc00fc181f006f04178203c01dc1c1b800b8219c104e000e0c3d801d8206c01ac1f82b000b0439820cc004c18230003043e820f400741c3680168203410ea006a0c0a80328209400141e1e400e41032086900290602401c41062081100210700200fc083e040f00370305c001c0876003607c0b003302098100c00f40c1d000d021a8105400140e1c800c8102408220002061f000f0103800d80f05800180874041a000a030c800480804043c001c03818006804140202001c0183000100410000003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd729fe4c290c19792fc9846e82c226f931ff10bd985e943f4a0b0906b98241c3f760a369ae4c2f1c2f8e1fc7065d85aec137609c70feb8d9842ef22c010bce824544dc122c9851d8e3c27993384104354b326157216b29a64c2004107a0bb3058085c043e86083d059e8e54414b60e5b0b788312c1c9608b10f9882f6c1bb61f2317784a52644920a6298a4c2ecc2d660bdb0bed8312c1c960a3b0f9d82bcc14e522499a788236a789309c706e3832ec2d7608070beb87c9c5d822cf09fc4c5fcc1ae52f898400820f4176609810fa188942671317c5040a48e26121216a5040a4b6263e4638f09ac4c2ecc147637909cc4c222410292989866a836746e11218984008d28413012e8984dd8281c5d812689845d87aec197609bb044b820dc5e812c8986f1832a4661124899e38829ca71130bb3053982d4c1c760e4b06ed4bc2614860af49b84c34b463e209e714208bb02661316b30fde85f6c1c96175a9a84c35d453c20a629c84c392c16352909861882c22621316cb05ed8fd442d652e098fff85b442d3a0bc505794a82617661f2313108f0266b420a729604c296c4c413409862587d6a48130bdb061d8312c3e96082b0fe58bfc642a21ef09bf8c2f6c1896082b1fb84afc6107a0dbd0f5e85acc5be3231105314d7c61bd60bdb046a823342d6531f19b30834b413760be69778c2d4c156536f186258272a4de317c504844ebc61612169510b08201a45e31ee305394f3c613ea170c9678cb0042d2934f18725821ac2f3138f185e1829ca51e3084b06258a9c241e30d49040a4fdc6100217f1041e87bf42dfa0ab30bed820ec18760e4b05a587d2c17d60a1b0fe5879d43de208c119a8899c613020d3104844a9c6107a0bdb0b7e82aca78e30c4b051d4b1c617661f5b066d8312c1a960a3b0fed829cc2f260ab29bd8c26042e623bb185a88242257630801041e82ecc15c616bd06de82ef459623a511b988f0c4130217210f3a87fac14360c4b05a5828ec10763f309658c2ecc1096094b06258352c17b6093b1f98c2acc5e63080b05394dcc6176631310625820ac14762151053985bc46a631fcb0fa5830ec5263080b05594c4c6176609cb05ed85bc4156621510405838ac14e61f4b059d4f0c67da23bd114188312c3fd626509418c5fc410562151048483524102a29510f754ef4617660dc905a887bc413960bcb06258352c14761eeb05398382c10293ed1857289b442f1a0a629368c20043eb608db066d8312c1c960d4b06d5821ac179616990f78835043f313f5184f18378c2da137518b5985af416793b5187258366a56a30e3b05394cd4610020b510fa88260411aa17210f3a4e5461646279094a8c352c1836265090a8c5fc41b9209c904844d9462ee60a729328c5e341ae93a518400829841ac209809128c20f41766084b04a585d2c18960d4b0fa582f6c12760b5b1cc84de463e460a7293c8c20f4176609cb0fe58312c3e960a5b051d830ec73230b3d0b5987c8c43230ae305394fa4618960d4b052d828ec19b627209548c30f412fa2c909148c2cf413c616b29648c2df42fe534918b8c82b6471230a590f4c4a24610d21fa90b9248246187a0a99060185c626e230c9d04c449c4617b21ef69d88cee042e312b1186258296a66231ea5053948c465dc21fda9e88c5b8c2d652d1184fa87c326a230b4b0f5549446422217da9c88c312c17b5291185ed8312c3ed52111872585a6a7c230b03044c4b846104617f29b08c26ec140e0b089d08c26ec17f52a11861e87ff42ffa088a9e08c5ecc100e0907065d87eec2e4e0897051b85a543fba17dd0fce88d8277c31ff105648f5842d2a1f9d055387f743f761e969cf0c25d453c30cdb06a58306a43c30b3d0f618298a5dc30d4b066d4db8650820b089370c7fc42f660a07045382a5c106e3661058485f7415920cdd0b4a82fcc1ae53f61845385a525ec333610b4a4dd8612ea0d191db0c386c3e9609aa99b0c31941ae523618f85835ca7ac31ff10bd98337415920d730b4a85f5c42c30cbb0b934f98613760a969730c33741ae53661854b820dc58021fdc9530c30f4172e09d7065e8b1863d661ffd06d949186107a1fff06de829546f42169d0fe282bca6f4317f1054485a2415e52ba1845282a1417f123a185d987c8c6c420a629ad0c256c4b430d4b049d4e6863fe217b3040385c1c2fae3b209750c5f5c6d430cbb044b49a861802089710a0832ec19c21ee11c904b28616e60d729a50c20f417661f4319104a286107a0bb30fa18bf027e430c3d043e879f41b6527218f918a48276430b0906b98cc8617620a650b644f486100234010bf84d4861a96094a9290c5aec192d3921845d87e025243083d05d987d0c4c422d4105394d8862d160a729310c20f417661f4310e04c886107a0bb304258252c2e960c4b06a587d2c3eb6093b05ad8e7025f83083d05d9820ac14560e2b06258352c3e961f5b04ad82cec73831f2305398b50443830b23059e4fb064e821f189760c7fc42f92082905844eb06100e0a07065d826ec2dae0b971a60c9d041b6524c184fd82fec197609bb0beb82a5c5e832c010bee4dd0616260cbc93a0c30f412860c43065e4cd062fe20bb30504829ca5a83168b0b618298a4a830df105f887ec4628317d10fc048506187a0897054b832ec137608bb04cb82fec3f0e0cbd05f88310c77020c989c20c392c11b52841865d8201a60830b3d1020c260416b61f4b0ba54de0618960bdb05594ee0618020c3d0bf48300c3f020bc1054c4d6063d861ff492c0c5e243fb9398185218326253030cbb04dd822ec17f62e818fc087ec41be12681860082fec3f0e2c8105f882f042e312c81860087aec17f61f810bd8837c261030cbb045d48206170a1783058c4bc06178a0885040a49c0618021ebb05fd837c417e217b11680c2f443f0135018ff882e1c108e0cbb05dd8201c2ff60b0906d8837c24c030bc30fe28316254030de90fc04c806114a0d65071c87ae2580330010bd94d0061302090904a58352c1455300186c585e2c1ae5) (ReplayFast.packedGroup 6 0x25158bf8820ac3ed62ab90484484562f6608a7041b8d8566c4a1694930ac5fc412ca0dc51f628242418960b3104e582f6c59920cf0940ac35cc14ca1694900acdb842e4d3fe585d9820ac1c560c4b0fa582f6c16763f3091f2c989417653de584ec82b6412060aa292f2c272c6be21ef094f2c7fc478220b0904328ef847bf136e584cc89b96764a0c3c9d72c7ff419792ae58ff8830f42f660c250f548859410ca0c6505d282c24100e0a070483832ec13761fbb05c38271c2d8e0b97051b882441a720d73065e8324c12f12165861e85a54789217270453832ec13760ac704cb87e1c2e322091054c85ba4197a0d39063e825e27f4b17f105ed89024189617511eec4ae9617660a73051d838ec18960e4b0b7582bac1b4a081498d2c30f4100e0c070503832ec2d7609bb05c38231c2f8e16c705cb85c64127209a9052c82414197a0a030b6c4bc96187a1f8705cb890a2764b1ea91cfc4ac9611160d729992c7e4c14e523258bd9827ec17f60cbb04dd85c1c2fae08a70b6485a5419ba36258692835ca4c4b1f5b05ed8298c2ee616b29112c30043dc20ce10fc04d0963eb60a629212c20dc704b39291b304a0963fe208bb0f5d832ec137617271b308ef161892169495e2c312c1a960b4b051d8336c10760a630b5982acc638b080b1b284871618ca2ca09f62c2ecc3ed60a3b06fc8eb1610a60a729562c7fc42f660c4905928b3164b520bdc9a62c36642e4924c586a882744115e0985192248316180217b305f68c5e43f021ed105f88ede413f624c1062e832ec3eba31689ca2c7b8c488a2c450b594851617660a35053a87fac4c8b0c4b051d8a9162e460a729922c2f8c448b16b305dc8b1162fb60e4b06b549116130a1ee305e2826e2608b0c0106f882fc413622d009bc2c7fc42f661f490532837c413f60bfb065d826ec2fae0a9714c2c35cc630b0b9d05ee48616590a0a630f918c21417b60c4b052d828ec5241228585f1827141b712c85866d8f4141a961f9316544a2162dfa0b3c9842c20f417660ab30b598202c2dfa29290b5e8cc1614e635a1059e4f41617661f5b066d8312c1a960a3b0fed8f44414e53e0584d8836442d913605861e836c41a0a0e05058182f4a440b0bdb1f4887f6a580b1685072982aca480b17b9059482a62500b0d9315304c016181e0d6d04874ffe63eda0e0e97fcc7fc44dc209bb05fd837c411921f491efcc5f742d2a35f98f4b87eec154d39f9904882a644df20d5890fcc7d242d293ef9861e85bd455f226f9843e832f275f33b61058c4abe6187a08f5040185bd279f30d3f04b682cfa69f31ff1045d87aec197609bb04fd8225c140e0bf116ec87f7276f30bf11d088d98266f30c01050e82fc41be217dd0be0859c4135a08f498bcc7fc42f661ebb1344826ec3eba0a07041b8d98472520b089e3cce1a410012c79840082d846fb12479851c837e270f30cb1072985bc464520ab29fdcc27ec17f61ffb065d826ec3f7609970beb82a5c17ae24589adcc5f0c10b125b98fd38319c14ce0cbb04dd82eec132e17d7054b8375c48b12ab985988329413f122b98415828ac18960d4b05558256c6b320b18985cc24ec7cd120b98fdd85e5c4e812f3985c387e1c108e0cbb04dd82eec2fae0a971b308375c6bb12539841e82bf411d1293985258392c1955213984258252c2e960c4b06a587d2c3eb6093b05ad8f9a443c12c399a8882c6268730c3d0bdd897643f760e43042185e5c19792fd9869182cf26fb30e6104c049f661002098104708cf6610960c4b04654f7661056090896ecc5e24161135d994d485f724bb308bb0f5d89a24197609bb0b6b820dc53523660936cc20043e620b3104c08f48410960dc91f2c4d36618d61f6b051c827e251b30b090fae8e4a241b30801072d8356c16b60e4b05a587d2c11d60e6b0ba58260414721f3104fc4e5667332295986e48c56614b639991f2cc312c3ea234289b2cc7c84130126598bd9835cc12ba08d30f8987fb43d652c5985b6823b410fd2459861e830743fba17dd14d48fe6610860e43065e4de662e260cbc93ccc5e34181d3b998b7887bc42e62326891ccc20543f8a379096ccc270c16793599841e85a0c6ad139998bf88296c12b60c4b06a58272c14563898934cc2ecc14b6095b06258352c3eb6093b0f918e3c4474138998484885442e6216f0904cc7aac54d216f0978cc20041aea0975168c83554166a2040918cc7af43dfa0b3c968cc20f41aea097504aa834d416793119841e8260c15060b3c970cc358414c20af70ffb87ddc116e21890f7b4f0662fe20a5b04ad82d6c18960d4b0fa58272c1456174b04848854474a2173104784cfa613ea0c8c91f4c3004187a0929069485c624bd30d731cf4c317445d129e99a90824ea63d334090415487a6187a17b3046982b4c4dd30d73065e820dc13760b969174c5b7417b93ce98bd9822ec3d760cbb04dd838dc106e3f889074c5e743dba2f6984a682eb26ed309a305248224418992b698f7d87f1c1c0a09050b69829c26ad30d83059e495a61a6216f09cb4c2e34141d296984dd820da62d317d706b9485a6129609809f34c2ecc151636209b34c2d741691266986988260274d31f510f784a9a6169617ca9934c22c419a23d209e34c5ba415b12c69849a8260268d30b0b0b6e491a613760c669c34c258418c22f891478826027f5317b304038241c19761fbb0b938225c146e16950bee838944b531f5d06b94e6a62f860a6294d4c5ecc1b6609b30f798baa612160d729b54c2624121126a986258352c14760cdb053982f0c14c52ca98fed82aca69531fbb0bcb492a614760c59062587eaa61531e7906bc82ea42d252f29860082aec1b8e1f8104e087b043cf12329864987f0c2fe52d298b4a87e941ae5252984f182cf272530c5d06b94a4a62dc60e0e9894c27ec19760bc69f14c93041be12e29841e87d0c17652629858c8352c2d552a299048832f264530c3b0fa587f2a7853179d05844b0a673c20a629a14c272c3de12429854c882441a860cbc9814c7f745d42)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f7713214a50e13961fcb062587d2c6f7a0c3b1a8a4990e5a062e2904008920c59063e831fc188544145622b906a58248412c221689fc1c20045706092105908826416312b8384008c60c18960aab10408258478f20981149c82ba2630708ab10c1c228c15d13e838400820f417fa28f104b482acc1302083b04b08b0e259070db70fc2826da49070801041e87b8c1bc637ed10408248413fa083d059e8396c1c960cab150482ba25a070a6907348b8a442061ee3188e8f972420708010bf8897f42eca0ae506e48272460060c4b05558820412c23d210ff08304447f93003863587dac6f7a0a39042982acc17f2083b0bb88b0e247fb1fab05cc4f7f62fba1fdd046e8a3624bfb08010bf8820f41766357d0ff0830441402080917be82acc3df20853057c8def4189609cb0b75833c4102a310904798cc125efb083d05ed85f6c18960e4b052d821ac167a16bd0fcc4d5f61002267d055982f6c10760c4b05a58212c3d5633bc933ec200417661ef9042982be46f7a0c4b04e585bac2de2081504b0823cc13022fbd94f4829ca6f7b083d05d98296c147635b499dec260412c220809edecb0f449da3f1d1cf68c6f41c8a0a1e98dec20f4457a215104158312c17b60ab305fe8caf610a637b4915ec20f4467a0bfd0f7c8214c1146080105d98aa7415c60a731b98838ec12420e4b0655823a2467b083d055982f6c3fb60c4b06a5820ac18d61f6b0f75828e4547a08a504fe8a672547b17f1040a82fe4166226f0961ec20f417661ee306f18b8a4623a3e5d196e8a77417fa0ab305ed87f6c763a0c4b06a5828ec3dd60a730f52888d253bb0801041e82cf41cb60e4b065587da419d209211a644cb761002083d05728c5747aba0c4b05ed82acc17fa0b3d072d8256c1c960d4b0655828ac19d2090110a84f5761002082b04558854412022c090bb44c57610023b9d0bf84f976100217f105d98c0b414e60aa5042982acc17b617db0fed8312c1c960d4b0415821ac3dd609c5040a8ce74773b0851052887ae2673b08010bf8885443fc20c1105cc49676102a0ab906784a67610020bdb061d8312c3e9608ab0fe58e47411d12a9d8400820f417fa1ef9059e8296c1cb60c4b07258272c1956371c9f8ec21141c8a16ee9b8ec23a4124216f09d8ec200417b60c3b062587d2c11561fcb0bb48e47612420b210b784c4761766096b06b58312c1c960a5b051d85f6c7b99321d840085fc453da168105288333c6bda39ed042285e3c786a302d19a04dfb617660aab0f558312c16960a5b051d820ec7b9935ed9ca28e7b24bdb22451cf6c39141b1d29ed840085fc4699a0c810ff08204414221e7705008240410120c0911e68e3b449db0e4504db4e3b6107a0bb30fff897346b9a302d1c1687ecc728a1ee305e285acc17b617db0fed820ec18760c4b07258352c16961f4b0fb585fac2e360c5b052d87b2c1ad60beb058d87e6c3e761eeb066d8332c14361fcb0bdc82b444e5a0b6512d68394c14a6175d1a5682cf24b5b083d0fff87fe419620d710bae8d2b4167a17a3170482e34107a080d0f7e825d43ea934ad841e828f42d86330918a48b82414aa0bf5045a826324e5b2d2d0b618b5046612314905fa8b8225a5b083d059e8294c685a0815047c85bc4745a0a63170487e3411c13a2d841e8370c11aa0ba30f7e829d411c1342d8bb2825c43ff1382d952282eca505b0923059e4c0b6107a0a3b049d8312c1a960bdb04ad85acc652a0ab291e6c21141b6d3dcd9d9a829ca5b9b36a104034d7363fb20e1892e6c2ecc15561eab062582d2c1476083b1b66c5acc44ea0ab29d66c81d410012acd8b5982acc5e623ccd841e82b8c510934cd841e82ecc1432084507228c1d45c52364d0b77827bc14720c6b0535839ac18960d4b05a582f6c12760d5b0b5982acc14a608531ada4d9362fe2357510a889e343e72173906e285acc12120bdb061d8312c3e960c6b0fe5838e416620cf093c6cfa347b1a085305528f1d415653d8d868f838e418d60e6b062582d2c17b60d5b1d9a4fa361766348d071c831ac14d60c4b06a582f6c127622f10b594d236100217f1041e82ecc76ea0c4b042582cac3ed60a5b051d829cc16e61ee30b5985f6c3fb6083b061d8392c1a960b4b0fa587b2c1ad61f9b0f9d87bac19960a1b0fe585ee42ea208d1056882424194a0b31178087fe42de20b9307298294c63ea099506ca85c0411c20a750fc68318c5c1131f58400820f413023a51059e828842d860b4918a4835742e3a0e2317ba832ec112e0bdd048787bb413da0d3e97bac5ecc2fae0b3715924edd613960bdb0b5982acc19720cf906784d5d61766082b0515838ac18960d4b0fa582f6c14d60b3b0b5982acc1c7222758f718eb1278eb1fdb06a587bac2fb208149c3acc5e411ba2688983ac5f644b69207585a88262418821ef09bdac20f417660a2b07158352c3e96095b059d8d6d643220b3c92dac5fc417662e29121a87ecc786a0d1f0b778b4d41896082b052d88544766a17db0fed8392c1a960d6b0f75827143d7208150ba88269412113b35841e85acc15660de30bc982cf25a6b083d05d985bac17b616b305598378c18161793059e8256c1a960a2b10a8888d6138a08149e1ac2a9410a637811f62490d6107a0bb31a6a8312c10960a5b051d829cc728a16ef04f789454104a2fd9040085fc415c616c30b598cc24629217db15f882fd4193a0c8907258902417d63a5104a085d5269ab083d05d98272c12d616eb05ed85acc15660ce3182a82b8c728a08f311f285b8c2dde09ef0ff78363454e22c05059e8207c12b61eed06a5828ac42a208150b7c833c42f1a0b8d06a882fbc531217ee982ac5fc417660a73071d824ec16760e4b06a587d2c11d60a6b04ad838ac42a23b1504848ea542dde371506e285d44640208149d4acce24114a3c94994ac378c14a60b3c9e4ac5fc4762a09091b8a8bc54102a16f9067885d4413ed2f15930a827da6e2b2ba506e285bba762b083d155c8347c2dde0de314424b45618ba17f29a8ac214c1565) (ReplayFast.packedGroup 6 0xa8f0f458f26c40360a3b049d8312c1a960bdb04ad8348c167a292b0f5e85b0c2d7a16850b998202c428a33ca91cdc20f417661efd0b7e8248c12ea0a73050d85dcc1696083b0b994da6e1476093b06258352c3fd6095b18054f26e58360a630fad8236c19b60c4b07258352c14b60a3b0bad8306c3fb633eb0707820f417662e1b053a82554167a09230b7e829cc2dc61732970dc2004107a17b50690826041c822beb04f187ef25837084b04a58312c1a961f5b185c8298a40370bb305e18a9125fd70b4d11358ddac67d60a8e95f5c38d4167933eb8400820f43d160a6316148d4243eb608db066d8312c1c960d4b04258296c10d61fdb167582cf479d70b5516344b3ae1002083d0b9a837f413020ab30ba08330411ca0c589bb5cf9ac7ad5276b841e85b0c3d7a16bd1ae5835d27ad70bc304e1820f417660b3d04ad8c5ae1a96093b15224f9ae107a0bb3049187bf412ea1feb062588b2244d7322b1bd582a3a58d708010f618295414ea0a8d0690820341882098097d5c2c4410b137ab8400820f43d163cab051e8a04c3dfa16fd055985f6c3fb6083b07258352c16960beb066d8286c14c60a7506e18250411a93cab85d98a4ac4e561fb314098270c17660a63066d8352c3fb629309395c20f417660a7311f28312c14b637bd059e85acc46222d409495c20f41476093b06258352c3eb60bdb04ad8dd4414c5322b86f2823944a963aca9615c2cf456221fea9215c20f4176633cb059e8396c12b60e4b06a58376c12760b5313654cf2e107a16c30b5e8e2242e6535cb85d987fac14360c4b05a5828ec10760a73040585cca4d9736510b994eb2e10023d4b0620839041a4608a310658298c11b60e4b0435831624197083d16cc8296c12b60c4b06a587eac1756169905cc4f52e72962d4b8ff58afcc1835254b94a58e94272973c4b05474a52e1096094b0ba58312c1a961f4b0fad824ec16b630729925c348c2e46280a9e25c2004130a0b851a858312c10960dab052d828ec13020d21053a820f46d1626210f918a4846b121ebd0bde8236c1c96086b0fcd87cec48c226009b45c20f42d320d23059e87af42f7a29489e45c3004187a0bf104fd837ec17f60cbb0b5d826ec11760997043d8309c114e1f81065e85a54512208209a85c2004107a0bb30465837ac3eb616db05ed87d8414c60d21053a87af411aa0dc3050985ccc101616fd1405cd7cc14e5300b841e835d44632097497f9c2cf412460a7293f9c2f6c3fb62bf386258352c14b60a3b066d8c1ca6be7083d051d824ec18960d4b0fad8256c43c12ef384d18d3cc17b926f38ff8830f413460cdd0664884543d323de49a79c3674189924f38b4282aca71e709d90b6c87a84172120f38bd98268c6ce60d4d0fae8ab146ed20d730524831341922090d06968224c152623e910b9c30f47ce70cbd1739c31a4412136738600830f41c5a0a2d05be891cc14920dc1048687f5248e717b304f9828943d253073841e82ecc2e460d2305398b50416793bb38ff88cacc161208070483832ec3f760897051b87f742fba23d30bd94face3f6216dc9759c30f4716617b29359c7fc42dae30b31b704cace18021ebb05fd837c417e209b118a04e2ce2ec61f630f594c2ce3fe209d705eb826ec3f760a970ffd85f7411920df09199c30044dc209bb057d82fec3f0e0b9705f8838c417822a329719c7acc13660c7d06c94e8ce45a60a729519c9d0415313233860087b041c620d9d05484d0ce3fe2094706a3832ec2d76080706fd87c9c161221f906f84ef4e4b020bf095e9c5d14168a1f2e91e9c2e74105a0d73048587aca4ba717f105d9829d43fd60c4b04158266c14760909053985ac412a608ac9169c370c14c53cd38400820f43d160a630fad8236c19b60c4b07258352c10960dab052d87cac10d60c1b0fed8ae4c2d660ab305de8f94c62a7099506ca829d27ca70801041e82cf41bfa0c53161487d3c14ee2c7907208b1c43dc616a89c29c20f417660e6304b182ffc19661e8b16f849e4e3d163d0505314ae4e100217f1062c85e643fc216989ac9c7a643e8e09571ef24a64e2d760aba98c9c364c3d6521938bd982e9411a636149b49c20f417b61fdb06258352c14b60cdb053187b0c5fb124939389820f2712708530598822cc19e20cb905fc4bc4e107a3b351389c7a0c19060b3c9589cab0c2d1d331385e1821642f3208a91bd085c424a271699042c4e44e58260bb29489c2004481216f11fd2823444cd136138b5d824da4c270cd506ce85c32542708970fee4c84e3f260853064f4f04e164a2d149609ca04c1bc616b3132282f6a5027083d05d98f78c14e60a3b049d8312c1a960bdb04ad88f8e510a0ab29ef1c20f417660923040582cf472c60ab298f1c7c7415e521e38bf888544102a08a50b52838e41212175106dc48b8e13520cbc9e71c2ecc14b60a3b1ee64938e100217f10428829441b7120e38b598b1141b712f63860082a64193209c115004ad8e187a09a3065e85d0c132e0cbb062b4958e130a0ab29cb1ce44414b52963841e8296c19520b3c9f31c5fc417660ac5071c4998e2fe2094910784a98e107a1fcb0fa585bf418760ab29a31cd4c4176524638400820f417660a15190e8870c176e0c4f05ef85c041c7a3ca310a8820ac18560e2b06258392c3e960bdb065582cec2d660ab310c18214c14e61ee30722827ba794734a304228347a694737c31e9185acc17b61fdb06258352c11561eeb050c823a41c8a08a5111a827ba7a470a190722827bc3dc6242304528988c15661fdb06a587bac4469262385d98214c3df20a73051d8312c139616eb12ce4908e176608e914ce832ac15660e4b04298ad426f870bb305ec87f6411d2299d0655839142d660ab30725827bc10a60e3b11784870e6a8616b305ed8312c105608ab16614ab0e100217f104288314419e12cc3841e8cd0c13fa30c29c61c2cc44de208149861c28646e86215104518a6726e87080104808228c11d12b43851c82fe2668708010bf88214414a225ec9aa1c5f647b7a))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xde31ae34a63e2fe21ff1041e87ffc1aa21ed104e885e241ba20d89100785bfc3dfe16770467821bc14be0ddf04ff8307c18fe098505f185acc17b617db0fed8312c1c960d4b0415831ac3ed60a5b06b587bac1212280f059e85f64138a083d06dc8998c1c720ca50529827f43ff1280f84e2832a42f71200f8400820f4151e2d7719bb826142e1e31f718bb826542f2a16df12fbc2f8c2d6625110b664c7de107a0bb30fff8398c1ac60b630439859fc2d6617db0fed8392c1a960d6b0b4d87e6c19b60db90b6682b3419ca099d05fa85fd414c53377870f8287c13de317696bbc2004107a0a29071489314175d3177939b892dc716e33b711db827dc1c1e1f7706078378c12aa16b305ed85f6c10760c4b072582d2c1136169b050d85b3414ea0a3507264cede5b6e23b78bec8f6de6b8e3e3a96dbc8adc19ca09f706f185acc2fb60e4b06b585ee416522f2504dd8e44c16e63386915bcb2dc1bc620da965bc7fbc13c620da925bc261413ed38b78bf882ecc198a0ac5042f87bbc17c620e2939bc30041b1a3e971a7c87f746cc216950fc08225c192e09bb1ecb832ec2d7609a7063382e5c1be20e670bb382e846bae083d061e8e5a413ea21d704fb82234130a097d065e833f4167a0a5b062582f6c2d660be307074d75e187a0abd065e8bc24106a21d796888e5a27daf0e4b0f9d4bb5e64960bb29b6bc30042f660bf104fd837ec17f60cbb0b5d826ec11760c7b06238345c2fae0d07045382a5c1332169506328336411b20d73062e8e91c14921f110fc082ad43f621fa09f2bc7fc41712092505f887a6413f60cbb06234895e5ff233169e2bc911c1c612c578be18b7c268af0d431fe44915e2d0a0985132389c0417dd20578bd982a5c106e2e6105ee49e5e2f860a0e9dcbc30042f620da10f6c839927b2f17b304fd82fec49820cbb04dd87c2c2fae38249f4bc7fc4114e0aa704dd87eec17f61e971de948a5e18022717137089acc13760afb05fd8b79c17e22fc706c08eecc1c6127178ff882e2418923b78998bc7fc42f660b09137089acc100e3c1104dd87acc19760bfb040b8225c17e21fdd0f79820b412b922178ff88ef9c137633870bc485e7417e20dfb0ffd85aec3f761f5705eb8c64a77cf0bfb046b8275c17e23cc70f594b79e18020c3d0bd987aec17f608d704eb8f0ec3f020bf10f5985cf413e627069973c7fc441ce09bb05fd837c43e9208c90b4a8d7e417b920e78ff88229c152e1695056482f7276cf3c67159385ccc4ac624f306718a59c137636671b934a59e3d760bfb06f88c1141b6216ee9b33c229c1a6e16950bf985e943f3a1f1e9e33c37d47f4e09bb045385a542f4a0a8f1279837da7f4f0c010ff88268c3d760afb05fd8cacc17e20df1182287d241c62169505e08329c17760ce71792831326d4f1ff11eb08dc9c13760bfb1959837c43e9216950f9382a9c2d761fbb060b87a5c12ba0bdc9b93c5ecc114e0837140a4ac9e6c8e084d0fdf48c9e3fe23c3b1503826ec17e2178919c34a49e3fe216d704eb82f5c197609bb0fdd822ec100e0d17054b87fec17e20df10bc48e09e77f622e89413c7f8c63c530278600836842ce13fc7864e82bca5f8f1ff105f8829e43d6616d7065d822ec100e304505844d71e5cf6334692e3c7fc41be209fb065d8201c15ce17e705848253411ba1fac9563c23743f5a0dcd05ee4f31e1ba20d929663c2fc4518e0df09263cc11413a20b089463c7fc44ff62c809063c7e2c151d3f478484832945e01374786f88c4a416093b478b518bdd2568f1fff05874cd1e107a0bb31cc382cf414b60c4b0fad8298c1016224690a3c26ec114e083716944d91e61b61ebe9323cc36c2e3d3a478bd9859cc73d132479b5085f72448f38f105d94f11e184a1ea90f3c4d11e2f521f809223c30043fe20bc10f688d8445e493f8785e08bc925f0f0df704388243a4f0f1f5d055a831b2570f2741064c4ce1e2f6608a7054b820dc2d2a236105ee4e61e2dfa083c94c3c32ec132e274090c3c3004187a36bb04d987acc18fa0c4313a08e01c132e1f81065d85d5c4e0d3887840082d841aea0cc1058c4fc1e17e22f079dfd837c26e0f0c4304d949c1e2fa20bd106c94ac1e18021ff10584859c43da216fb14c987e02720f274104d94a41e18023e07170387e027c0f17b106fb4b81e3fe21ed10584836c41bed2a07861e827ec3ff60cbb0fdd8265c17ae243a9c03c30f4117617bb065d87eec2dae1797121d49fee1b622eba9dfdc30043fe21fb110dd48fee18021ff10bd98a9ec109a38fb0fc0826c43f620b09177dc5e2417120bdd0b4a8abee3e1616dc997dcb28414e522fb8ffd8f5ec3f76084305eb826ca71f71ff10bd982fc41be217d10f6882c243e9208c90b4a82f7446f70bf304ae4f5ee187a09fb0ffd832ec3f76099705eb832f41c8609b2973dc20f412760d4b04ad8a21254f71ff11fdc8a8ea44f70c3d045d85eec19761fbb0b6b85e5c7f3209b2903dc275c7876084304d94deee18021ff10beb820dc146e0cbb04dd87eec13f61ebb048382fc41be221bb8fc082ec45d771ed105844daee180216d706eb82f5c19760bbb0fdd822ec132e08470ffd87e0454660bc105f84fcee15620ca51a6c4dcee3fe2080717e48e68256771ff1045d87aec197609bb04fd8281c17e20df106e882ec416113e3b93f982aca5c7724db05d94d8ee18a61f931bad4e8ee3f621f80951dc2fc46cc2178913704f0ee187a0b9704eb890ee197a09b3063e87aca60770cbd101dc32ec132d3fdb86ce833543fba0897064b832ec2d760e670bb38f3c25bb7172317ad4d76e187a1f8705cb8275c55b62741065e82b4c136536db8402835942ff13adb865d827ea55b70c3d151989d042efa0db2966dc2a1413f134db9f3082f7249b7375b0fd98a04a51b70b9d0bf94c36e116e215a906dc9fcc2d653f5b9b4d88e6a5eb70dc305394dd6e5256272a93adc24ec14e53b5b8b918d56c107a2c2904ba89dac5855355b851a8cfac4856369b0b4289caa42b7170f041e82ecc5fd6) (ReplayFast.packedGroup 6 0xb0d0fea552865522089306965128615260d78bc50c268c19220c4cb450c7ffc176a0ab53e20831b4169a0e5d0b7682e6c18960a3b05d9829ccba420ba52190830f4eb820cbd0fc8820643f4143218fff87c8c11dd5d21a69083992da431ed5065e53486187a0add3ae093f0419794521860087fc4187a17b30fff87ec410e21f811bdd822ec15761ebb159d835cc197616bb04dd827ec190e0b870b5387e9c16ce08970bab838dc1a4e096705f88399413a2178906c492f0413fe0c7f0fb687cfc9f820cbd06a182a641afa177d0bf953f0613d23980bbe0def043e660bdb062594b02f7830bb304298b9ec14e54bc185ee8d984135a6ec1042696702fb83083d05d98398c12c61f32bae0c30f455220cf5063e821f4782559c1b8e08aa4493830d43067a5c706187a0cbd061a8290c19e97ec185d787db42d5d6ec1861e9eb04197a099322c08b8445ce57ac19548973048b016ac186ff822fc3eda0a7ea960c20f417660a5b051d8bfcab9831fc319f45b3062f660d0b22605d3061802172714c08229a898317b33da0837c413f60bfb065d826ec15ce17e7045382a5c2d2a1f0b0fd682534568e179d05ee5ed0618021ff10fff87ec43f0208bb159d832ec8a8209fb044b826b417e2178905ee82c3a8a830c010bd99f104197609fb0b93837c42d2a1fb10f8587e0415760dbb159d85aec17761fe70f738bda2b4830c010b6b82f5c19761fbb045d87fec5d017c418600822ec15ce17e70fc0825343f62086ca220c30f419a638df3bc0832f29083099705cb85e5c197609bb0fdd827ec140e17bb1f835de061c2628bf0f5959e062f660bfb1503826ec1a163f60a5c0c30f41be2377f181d827ea87032139041e5f606103e0e6d0ff75b60618021f811b5d8977aab03167f073682dfa8b030c0104d1831343ece0ce7065d82eec11760d170b4b87e047d660bdca740c5ecc1ae635ff041b8fbfc13762c80ad40c383c1cda090ea540c7d7c2dbe0e6d0f6f58a06513e4281b6408ad1af903393f0ba98dc1ad9035e010f6882fc413f60dfb05fd87fec197616bb04dd87eec1a2e09970beb8341c126e08a7047382a5c17ae16951ecb99404b60317b30b398e4fc2ea63387117d82174fa0309a3062657406100217f10ff0828445f5e0876b280c30f42f660d73062e9c404c2020cbcb880c384c7e4217f2b080ce91c19a622fb1bb4578062f662abf2d00859cc727e1753110b827445b3d5a019bdf8ddfc2f664c011640821c413761717054b820dc4bd14c019f7f8d7fc18ba6800b200cb184187944018fc082f746d4208bab400cdffc3f6226a106218a1fc17ba0bbb0f8b85b726fff0c010fc08effe117617bb065d87eec170e16d71f6f4d7fe2f66215f06b9837442fae3adb05f84fbfe2f6609d105f8827ec1bf60cbb0b5d82b1c2fae0dc7069c835cc1a260d78947fc2ecc14ea25d30ff58282c4911377f860085ecc1be209fb05fd87fec197609bb0fdd822ec15ce17e7068b85f5c152e0bd70fc0835cc18ba0bdd0b6e8334c48fe1eb304898253248ff0cd30f5a821b250ff0c0106dd8211c3f0217e9064c4defe187a0cbd162f8265c1b2e0b970bcb83174197616bb04dd87eec13f60897058b8281c2f760bf11c13837c2557f0c3d0b9e8e4fc58be0e13062e8a2fc524e1eb2945fce37c7e4217f31e74838dc126e0d37065d85aec13760807066b837ec598e34df05f84e4fe3fe217b30b3988c9c1a16090b0b4a8229c154e09bb0fdd82fec3d2e0bf10bc482f72487f1ff11f4b85a547b2e0bf10bc48d984137627df8fc382e5c79bd2bdf8b4a8cf7e2e4e08a71eefc32ec13760997116f4977e117617bb065d87eec170e3edf8bcb89a7a5dbf374707324db7e2ff61ffb05dd87eec5d3d32df966f82eca45bf1f871e6fc275c4d3d2cdf98b58252a69bf0df11dfd820ca71bf0c010b6b82f5c19761fbb045d8335c3ff61f8106f887ec42f6208329eafc2eec108e0c989aafc210c13661f030b6b832ec10ad215f861e85ecc1ae62c5f0beb820dc2e7a0cbb04dd85d5c50092c5f860085ecc1ae617d70feb820dc197616bb04dd827ec15ae1ebb16408f0ec1be23a3b04194b67e17e2359f84fd85fec3ff60cbb05dd87eec132e2e9f842382f5c4d3f0c3d13a08ab6c13660c990581832f2593f0dc1061a4d27e1c260e4306d94e27e1a060cf4944fca63c17e209fb06fd82fec2ff60cbb0b5d826ec177608bb063d82dec188e0ac7057385f9c1a2e09970beb879ec1a0e0a8706a38371c3d4e0de70fab824dc114e08e7054b8211c2d2a282f0f7282394151e2b471ecb83634107a0bb30bd985a14130a39af052482f74670e0e110f85895bc61de0e6304b187a7c1c3e173305d287f6c64de0d4b0bdf8336c735130ef841e82bdc775e093d066785a7c143e30db05d28c9bc6e5e0999137285a424adf17f105d985b14123e1eef05d28c9bc3f3e17c305318f32410b1326f8600830f4112223290fc885b743f020cbd0fd8837a43d6a1fa097d7c5f0c14c6284f06064eebe1002083d1357826541b2a0b9518278d13c19bd39af8bd9831742f3a0d730fd2834e4615216ee9357c5ecc14920bdd19c387c2c4a5e1f77186d8dcbc496e169117978991c174a36e49797cdb5c4dc9372f8600830f41b0209c11e97890a417dd3d2f9794834e4180a17189297c3004187a084d044883434496e16dd107987e0478260c930fd882534197a1eb504368374c2f1e26469417c2bdc151e2b471ecb836342fb20801041e8e73c132a0d9505ca8267c17be1fdf18a74e73e111e0bf710e74c73e60160a6290e7c5c3c107a17b31e67831741ae61ff31bad828f47b6d3ccf85248ce1c1c220b7314098afc44e9e0a0f068685fcc19c620da93a7c7ffc3d860a63046d8392c4fe60b1b0fcd85acc141a09e30f4e4c53e2f66304f066f8f13c18ba179d06b985b7c3fe617c313c94f13e14920e111a27c5f0c489f0a6304068a13e721208da9827c213410ba1f5f05248ce1c14ea0d0d05b98f04c19c635ca9ec7c7b8c1bc628129ac7c5acc1566)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xcbb0b5d826ec17761fbb068b85f5c1a0e1ea7045382a5c14ce0bd72ea485a54cf121ed132a4575263fe217b3062482c945d520bdcb2a4c7fc42f66178905c482f74670e090b22208e91ac2931ff1061e82fc41be21ed10bc48374417122abf065e8210cf8920cbb0b5387e9c2dae0c351c4f826caf8930c010bd9822ec100e0d171dfd87e041b420ba1302482f742dba0b0b04858d57ac0930c97054b85aec13761ea70633830d419e95789938b890facf130c01061e85ecc182a0d0b06b98d27c197a640106818210c12261ef3067a8b27c1491558986c68ad1c4e2e243f0547566263fe217b335d887b14182a0b89062482894164a1f891f2b82fc413f60dfb05fd85fec3ff60cbb0b5d826ec17761fbb045d82dec3e8e0e67057385f9c132e17d7043d8341c3d4e176706f387d5c11ce0a9704238299c17ae0d730ff998dc4176a17d90fff92c241b1a2717058752c262f661fff33049602414be4d0905ee8242c45f54d098fff832bc133e0a5f04af85d7c3dde2717156282134130a0d4d062f87e7cfee23693042f82f8c12da16b2b304c5ecc3ffe1eff070f89c5c558a0bdd04268353416fe090b0bdf88bec2f867f7105ff859fc130a096d1c29560262f665bf1156282f741a9a090b117d87fdcfee20af70b8795ac4afe30a8f04fb82614f7e327f31ac756fc63ffe16ff04378377c183e0c01061e85ecc3ffe09f513f993dc413fe09851ac78228c11de48f10596963c42dda0b4d05f1825343e660b93217882efcfae20ca30585832f4175a0ad5055a832343f020d7d041050bc6176617c3053187d6c11b60c4b0725828ec3e7628270539563c617362bf30bcd523c63ffe0d4d04bf825b418fe7f718516838b43daa1e92a7b8c30f4134622fb0ba9832f47e420e4306d982df4191a0a4d0b7a58dc6bae22ac515a35f5c671e60c00aeb8c3534568e17b3138b82f741b1a090b058596ec4f76263b10bec820042fe266712a3887c0411020e0906bb8c36c3f6d66718400820f4132a0d3d04cf82f7c3fbe0a3f0f6f87d7c13de08a310a28261417863cd2aa38d3ec417ee0c011c7982a3c111e0af70b8787ddc42b60b6f069f82fbc130a2184a7d8c5ebc167e0c5f05bf87d3c61b57bb19719830f2b763269f20f05aec6c50242813768996c4f56163b1b6d885dfc167e1f6d043f5b6c6ab621ebf0736879faab630d6d1e7c596c6e3620bf106e895ac2b3630af5047a829f4186971b184fd82fec197609bb068b82a5c748e33870bce95ac61c1e0a8f04b68243af5630c010bf887fc4187a17b30fff85bfc3dfe16770467821bc14be0ddf04ff825fc1ada096d0f9f831fc1ba20bf104fd837ec17f60cbb0b5d826ec11760ae704cb85f5c10f60de70fab824dc114e0d4d0b4a87c94fda20bbf05c6948c43f02084104ea85f64145a092d04248397419c6082106b985df418ca1fa50f49823bc153e0b391450886242d0a0e530484835a47e7639110f99548c6184217d9061e82ecc2f661fff301887e94174a0d73047782dcc1cba54a1065e833f46be63790b018c5fc417661fff054f85a141ca651d10ff98319411de28a110c4824242d6217c306888298c3eb608db06258392c18d61f6b051d821ac3ff20bf905398980416d22963051c547462f660d7305b98bb5afda30cd5052e828b2dda30b2d242096b8489221fb104389b544a6a2169515a385eccf6a21ed105f8837ec17f616bb04dd8341c1bce0a973ba89434418ba179d06b98342cd2a150d186008292417ba0dc106d685ab4145a6950bba8c5eccbb2254910685835caf6a317b336609e5841ae60c5d3a7054d46114e74c104dd87b4417f60bf0b6a8c7d9c11ce0cbb04dd822ec100e0bfb1dfd82fc2d2a320c504269c1442f6609a306b99e58418ba1ed105f8827ec1bf60bfb0bfd832ec2d7609bb05dd82b1c1a0e0a570fab824dc152e0a67069c8292417ba1f111794826b4eb820a2304c985fcae0a317b30b3983194d9821ed105f8827ec17f617fb065d826ec17761e87057385f9c670e08471074832d416ea0c19064c576462f6641910b399b3043da20bf105fd826ec568e33870bce82a3c7ff20c0eb0c8c7b8c15e541918bd987ffc1ae679610f6882fc41bf60bfb0bfd85aec13760bbb06838379c126e08e704239524413fe1f3f3f7087db418fd54919ecb831746ed144918bd98268c1be209fb06fd82fec2ff60cbb0b5d826ec17760b7b062387d1c158e0927057385f9c19ae0d070f538379c3eae093704538239c152e0847053385a54568e3d972ff09f8441ae67961062e87b4414920891330883132fc2317b30b3987c2c670e1fad0bce82532cc230c01061e85ecc1ae67961062e836043da20b910524837043e2209c10f4c9ff8410da75c1067a82534197a0d2d060185ff415261ed9049c8bb7affc30b75054c57f8618020c3d0bd98268c1a160d73062e82f74155a1ead26f087b441492089106e08313419ea75c11d7253786c5c20c3d20f095584187a173d0be982e9411461f6f05b787db415dd41e186e88d9cafdc30c01061e85ecc1ae67961072e82924a94209c1151456b862fae37bb065d87ec4a5c309fb06f858b8618ba6b613a70837c41bf6361322705d38618021fb106d69100289c30c01061e827ec1bf617fb1ecb832ec2d760bbb0426822ec3d4e0a670fc082ad4eb820cbd061a87ff419e96b61861e8374417e20dfb0bfd85aec17760de7049b8211ca9425561865e87ff416060c98bcb0c30042f66452106f8827ec1bf60bfb0bfd832ec2d7609bb05dd822ec18f60b7b062387d1c158e0927073385f9c1a2e09570beb8341c150e0dc70f5385d9c1bce093704738211c14ce1f8106b982dcc5c520a8f044782fdc187a1fff345098e843e7e1f6d063f837441cba54a1065e87ad415ba0c6cb1d0c30f413460c5d1ecb9a68414920dd13e2087ad4197a2a912e6083132d3430c010ff8830f413460d893c5087a6485427c410f5a826842f420cbd055187b641cca3747049c8324c2fe60d7d0bbc50a86a94221730549834b42fe6) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4a0505848cacc13762056a502c3004187a080705038381c197609bb05dd87e9c13ce17570f5d85b9c172e1f8106a682e84a2320cf50616831f43d257ff9860087fc42f661edd0fe6947e41612080706038281c120e0cbb0b5d826ec3f761fa706ab82b5c2e6e1ebb1640828dc3f020d7305d09b3e419ea088b150887f4aa3f30c01061e836c4136232b30fc0826ec11760abb05ab87cdc422a0cbb0b5d87e9c15ae6cf9044587f4c1a062a11067a5b3e6187a09a30b518a8441c060cf4a27cc30043fe20c3d04d19d5e48b320817060b8285c1c2e0cbb0b5d826ec1776080706238369c10ce0afb06bd85d1c1cae0b0904cc838c4646609b105e085f04a4f17579860087fc4187a09a32e3c823241362205705ee826ec112e0c970f5d85e9c18ce0cbb0b5d87e04188e0d47052b87b04178217c104cc949e616b20c230b9e821f4b5315c798ff882c24100e0cbb047d8f15ac8f31ff10bd99d6e41612080706038281c197616bb04dd8209c102e0897058b90ee4ad62459905ee85b743fe616730b9289c0484b20d231bad50ee62f661fd10b92859cc173a22e8badcc7fc4119209b130dc8cacc3fa209bb051382a5c630a1724b0dcd1ae4608a0e25045d87aec197609bb040b9166440ad46b9860090ae417ba0897054b832ec137608bb2f9c50ae62f660bf322cc85c94122e1fbb0713552e618021ff1379c85a542e4e08a7065d826ec117608070584826c4be733f870fc05bce63fe217b30f9287d241612080706038281c120e0cbb0b5d826ec3f7608fb040b8225c1a4e0b17051b910e417ba171d0b8782fdcf0720b9d0fe8835cc6f921ff3054787a2cafe246390fe296264138a17eea31cc283cb1320dc3053187d6c11b60c4b0725831ac3ed61f3b057982ccc3dc60e3315a185bba88732afb0bd95e0e62f66095d0b39839944e023c56a81cc7fc413f60dfb05fd85fec197616bb04dd82eec11760b7b040385c1c188e1f47056382f1c15ce17e704cb8255c19ae17d7059b879ec1a8e0dc706138379c182e1f97045382a5c108e0a67058493b6415ee6e58a76cc3004187a17b305d88237417ba79592fcc82e746f0a0d731b9d93d647c0a1f810be88275491b20cbd1e458a2443d2250d9063e82a6291b32a11065a833d2a1b30c3d065e8f22c3f520e5906a1823f29eb30c01061e826642f220d8113c382ad415221ed304e985eb4197a0d3906e682f34139a0cf50b3e821f416f20b590b925e5662f66094d12e39166412ba17ad0b4a859cc196a5e598bd285f4adcb30d4d0bec98164b4b15659843289bcc2d2a7a59a2cc82f72b4b31ff72e2c85a542f4a170f2dcc90966151e168506fb57166182a459905ee8815c19ba0e25049c8d8142e1e5b990547826142d0a16eeb02cc7fdcbf320bf727cc57e666d4e0b9d197353e663d8a0c150b8796e641bca7999054756e66dc321ec5060a82fdcbb320a8eb1ccc30043f0217d120cc576663d16799922cc8815c16e60e25280c5166646f617b2bcccc5ecc8132709906b98815c3fe6171d354c5066613aa092d334c87a4c184a0c790f4882082cd330c3d0b9e831f4b5330db5067a5aa66141e0c3d2c4c8370c14c61f5b046d8312c1c961f3b05798338c6f7a092d067e9b482b1330bb305398348c6be570998bd9827cc17e60e2ca04cc30042f661fd10be8824e43f0209b1318c85c9416e60bf305ee89bcc5dae08a30bb758c66180209a3069288454464a2057066e8364413421ea10fe6833d41c0a2a110fe98ed1aa2330c3d04ea85dd43daa5e19943f832f2dc331ff10bd98da9c2d2a32e705b985e941592378506f99d06410be175f062f87e7c123e1e8b04b69c062e8330a8f2b5887a2c107a2813051e8dd6c64266fe8b80ccda4c58095019ab588a04c57e22cb704e18b222dfd3090f07078283c12da36931db351fa63fe20d090b84966241516168b0f4585b941bca558915a39a7a4151d4de98ff882e2418921f893be4517a6187a087d06be82a62d3d3578933649b7242e1e74693d3491ba4add25ae906bb90ea4157d56e98b5b90ea42d5d46e985db90ea43ebd5ae98ff8820f4187a0bb3233482fbc2f3e1fb70539828ec12760c4b06a5825ac12960a6b04ad9dda419c64fa905f887b441ba20b89069f8aafc10265668bbb4c9d04d2d27b6906a8976a2f6d3080106dc85ee41c720b290fbc8a8cc170e0847065d82eec100e17fb05f8837c4560e0c21045482602d2d31ff12d7094d448c521ed10bc482e24b4827c8104d9911049d015669865e833f416794669845b90ea2f4d30801054085a043d9e334106c7828ec12760c4b06a5825ac12b65468ba34c2744bb5154698ff8820f4187a315d12718338c177a0b3d067e832f49f520bf10f6882e24557d4fa984fd837ec17f61ffb065d85aec13761fbb0beb824dc152e0bd736d450ea6dc5249a92ed4cdb7c17e16da9861e85eccc8021eb3065e975247e4267811e09835ca93531ff1061e835443da209d10bc48374417122abf065e833f417ee0bb30bd990ca414e60a3b049d8312c1a96096b04a5829ac12b648a927948338c54c2640104dd8ce1c2ce62926a454c20f4115e09ef040f87fbcfb020b3d04aa885129e530801041e85ee41b720a291f3187de4c3920b3d05548260418426d80a194c20f417661fff07318358c16c60e1f0b3f956041b720b6b0bb58352c3e96085b0f4d82b342d9a0c5504ce5b8a63fe20c3d2d7094d44e79246298bd982fc413f60dfb05fd87fec197616bb04dd87eec11760d07049b8239c152e0bd7156285a54e0520c5d2d80835cae0530c010bd982f74670e1f0b38809524474764b80bbe4c2fc41bf60bfb0b5d826ec1a0e0a97156282922e7931ed105c48aafcb4820cbd06698e41adb931ff10bd98265c1b2e4841065d85aec13f61727044b82c5c5df60bf0b0e4c2004107a099506ca8267c95021edf147f8347acd93084d2c648265c1b2e0b970bcb832ec2d7609bb0fdd827ec2e4e0817044b82c5c140e17bb05f888fec1be158c9b0a4827ec1bf60bfb0bfd87fec45f6) (ReplayFast.packedGroup 6 0xdf11dd99cad4452e61b5182288ccac36b1ff10bd982c24100e0c07065d85aec112e0b170bee836b4121616dcb55ad6e944f327cb4b95ac5a545ff22014b15ac303c3f1a0a0ebe5ade2d4151d5cb58bf887d6c11b60c4b0725820ac1a5636a8bc5ac7a2cf12a0b4d239a9fcd4195e179f339a8317afe6b0af734aa9dcd42fb24d34bb9ac7d7c1ada1edeb39ac35b4d2a947358ff88acecb2aa09fb05fd832ec13760807047382a5c4dc279550584534d63fe2513505848201c140e0cbb04dd827ec3d7659551802544d61c9232b304dd8289c11ce0a97137091354bf321ec5060a9e554caaa75553bea88454184a0d250ff98815c2e3a5435049f9e0d417dd543586b6826fc103e7835a41a960d614c60dc3176b520d617661f5b046d8312c1c960a3b0f9d829cc1b866190bbeac5fc48baa0d6d053b87d3c137e17c3053187d6c11b60c4b0725820ac1b56086b048482c4410b208a30b4c51756100217f1041e8253c3f6e093f0be18298c3eb608db06258392c10560dab043582fac1636090905888216418b21699266a956542e3a0a0d06609b3562f7a1f54a66ac5c9417de0b7306548a82289ab0c01061e85ecc1b3a559530828cb9c40ae0bdd06f88349413e608dd04fd837ec2ff60cbb0b5d82eec15ce099705438379c108e0d4d06169c2642f820bd51f395d556157e0d6d05bf59556117e0d6d06bf5e55611ba2ef2acaac950418016955844791654f4a971558400820f41766099506ca8267c17be1f5f053a87fac18362bc5050d5e9561002083d05d99be5480aa099506ca8267c17be0a750ff58306c14360c4b06a582d2c14760cdb041d85acc156617d918e28298a80ab0bf72fca5fe5688721694afcac5f6489296f958bcf822fc3ebe7b9505f785f64f7e17b958ff887f4417e209fb05fd832ec13760807047389b841612559506ce9f402ab2b205707128cb9a8b2b1ee504c285a1417ee0c0f040087fc4107a0bb3224a826541b2a0bdf04f78347c14ea3501138087fac183609bb06258352c1c460a07051d8336c16120a630bd29ba945b12096ea24ac7ddc61b578958fbb8223c86ca0af70bec9fc52a12b1f931e04582561c4209210ffc5fc561002083d05d982fdca22a63b12c8a826541b2a0bdf0faf85b7c3dbe0a75164287fac14360a63062582d2c1476083b0b5982acc2ee63324ac8ad3ec42e1e363b1f1d5c4561b862812a88ac3004187a17b3242096b84cfca26e11c3a826ec17f61f8705f8837c410e21fb11dfd87e04100e0bd105e0832ec112e1fdd0bee85c743eba0d7305b987e742e1e5d010ffb95f9417de171f069f82f8c762277c1055e832f2afcb3ff910ad59f9610020c010ff8820f496ca0cbb04fd82e1c16ce0817044b82fc41be20d5105d8821c43f620b0906038281c1c0e16bb04dd82eec174e1fe70f5d85b9c1ace1f8104a682f443d8217c105e09f394132a17950faf85b7c13de1f6d12fb5f396f6ca6ac11ffc830f417de171f069f82f8c4fe61f3305c98214c14a677651d88832f4136a45e919f487b741759776585d998894127e0b7314055ed9661b60bef045f9efc296cb1ff1040385c1cd4ca0b08a1b2c7b94130a1685057b82fdc3fe25e6504f78347c4e02350104dd8281c1c460b090bd29ba941146096eaf32c7fc4a0ca09bb05038221c16126a6531d88c36c181d6a658600830f4176208dd06f88971c13f60cbb06d382b9c2fce0cd704a685eb41a06486504d0826d290cb16c9199097962a0cb0c010f5d82fec17e20df13dd298ec43f6208710fc082f442ddd7ba5986d8915ab74b1f773f525ae9613f60dfb0bfd832ec2d760bbb045d82b1c1b4e0ae70bf38265c19ae087b06e38379c3f2e1f5704238299c9db20d4d31cc5fa96111e4aa4af52cb15cfb816ea58b7485c644d0209bb05238331c114e16d91c4885a52954b71251370826ec3d760afb0f7d82fec134e17a7063382fc41be24f253c52c30043fe217d1195987e0416120ba10403823d419761fcd150953c9618021ff129929b4943f020e3104d882c2478220879179254c96da4a0c01061e87e04174259b0b692c30041b0217c1157c823d41b6a0bb104388efec5b9a3378b892c30043fe20d8d0426940e417e20df104989f09417621fb105848281c13761ebb122387e02e44b0a73042987ccac44b17b304ae8b312f84b40852b2293314c78a343325e28ab9418021ff10bd995b143e9209b11b538cb9c2d2a0df30b9387c9c197616bb045d879ec19f61f81191982f042eb14bc58ff8836c4174a3af0b1e2c3054184a0c010ff897b14ad8a08c904d89f314197608bb040387e0417822f2504dd8229c142e0a971c7d57b163fe20db10b748c694161156c5860087fc4161208070603832ec2d7608fb0b7d838c41b021670be62c205c112e7a58b662c370c15e54cc5860085f44f68a09b1308287e043f9a08bb055d85eec197616bb0fdd82e1c3f4e0ba70bcb830f49f820cbd06da92702f68b0c010ff882c24100e0c0705038381c120e0cbb0b5d826ec17761fbb05c385c9c112e16fb046382c5c3d762c810723828dc3f0230270b509d91469221694bb22d91142f6556458ff885eccf08a53052fcc82c24100e0c070483832ec2d761fbb0b938225c162e0a370b4a9911618ca443914c25e1163fe20c3d0bd98268ce30a08c90fa485d249b0a5b0505ee8225c192e0cbb0b5d822ec188e1f4704ab8309c608a1e99056c85c9413b209030b3982a8a9b0b0c3d0bd98268c2d2a36a70b93859cc19760c471ac95c61618021ff104d182c24100e0c070703832ec2d760bbb05c385c9c102e08970bbd85bec118e0d27058b8355c1c8e1e99344285a54174a0c650b3885a84772e4fc105515a2162f660c1522cc9f5c468d20bdca042c9c443fee0af72a5c83054bc0a0bf7054787a2c2e1e6478ad82d0ae48b32304518408205aa60b17b30fe8954146566610504dd82fcc144e1724aa82c7fc4161208070603832ec2d760827044b82c5c877161058ff88232469b632b2af02c7fc4184a0d25227c85f44fff2))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x416d23f48effc17e20df1058483544520e09311dfd839243e9208c904d88243c2d2a0bdd36c0828d43d8a0bf30b8e8367410820a7506918861c1c1e098105c98255412421ff93f3682cf42eca0c4b04ad824ac1a96098929c6528763fe217b3240e8218482da47e91dff82fc41be20b092a8687d241192169505ee82fcc6989481d8400835d412ea1741163450076deda083cbff6c2004107a0c8522f69f9b418960aab04518348c167a0e5b05ad8392c3e960cab0ba58b1e41aea0975049a8260415d20cc1048c517b689da2c7938b6567b62fe2083d05d9993b4fcda0c4b04e585bac1bd61f5b05318348c2e460b3d04ad82d6c1a961f4b0515824ec2e96215105398e9443de216f106798998c66a20908b276d63b489db32df0b618b06ab1db3a5138b65a3b6107a5b6d3f368312c13961feb2bb68e944dedb174b27b6c7d2c16b62fd8abb6c20043de20d75046089792b6db083d05d9828f4cada0c4b0ff582f6c2d660ae306de835d42e462fbd1d28595b610963a5138b68286c1696083b38065c5b610020d751e75825d282db0e1d1acf5f9b6107a0a5b17ec5b9b6c35a4a6ca736c2004107a0d7504ba829541caa5facad36cb06c1b86626ca536c20f4f55a7cad059e589b61766094b21c08352c1246275aa636c7fb44e8260acaa36c20f417661feb060d961b618960d4b052d828ec19b60a630f618370c5fe55fad849a93eb2df5b47e9355a53eb61c6a3040bbd6c815c161157ad93a09c2b2cf5b47e93c5a51eb63eba0c650fa98222ad75b1f6b04758312c1c961f5b072d838ec60e55dad86a58336cb0694dad861e9bfd41a861f7d0b7a516b6137626e10684950b4a51949adb28682fc2e35b1f452fba546b68fd25ba4b0d6c20f4ed5a0a631a848336c2f7a2628bb56c20f43d7a09bd1d7c835d2f55b083d0f7e827f46ec14aadbf7a85f72e55b0a4506a285bbac55b0a6304e189882f95b0801052d82d6c18961f4b055587fac2e960d1904ba8e21c6cb148ada94682c22e15b09b32856d7cb41b6560ad84d991cb41b657f2d86e894bd2be5b0c3d0bd987d4c19a65fb4ab96c7aec444a27dea396c30f42f660b13048992cb6197a175306b954cb617ba08dd0fae82c241ae62ac504898b842ea5b0c3d05cb8275c13660db306698dd02d25b17f1052d8256c18960d4b0b75828ac42a22388b716d3f343fe27fcd19ef85a54124a0c493516568b611462b92b516c5ecc4fbe09bb0fbd8291c198e0a970f4c82f7416167d712fe6550b63fe225b92cba826ec114e1717054b8d9842fba0c490fae9fe52ff9b0c652fe6c228c3ded6fcd849285a529f9b0c3d05d985ecce49a0d8d0b8782fdc111e0af70ffb8303c116e1f7704268283cc59a0ce519ef8effc4fbe464d05a1826ec13660db30b8b820dce41a0ce306b985b7416e60e1306898244c19a60a7304fb8383c197a0a3b05689b634132d62cdae668bb5cc99a17b2ae66c2ecc2f6608832266829ccc99b0b732a2651336100217f10bd9828ec1c76093b059d8312c1c960d4b0fa58272c195608eb04ad838ac6b32215104849713467be3bff13ef919343e4a09bb04d9836cc164e1717041b9c83417260d730b6e8344c122616d304fb8383c1bee0e65056882cc43eb21f710ffc824844a71464d8b6b8375c19760bbb04cb9ee32e49b528d04dd8319c101e59750607571362f6633df0b4a82c94a89b0d730beb94c34106d784da02685a543fe217b30592831246051604d975087f72809b17b30b9382a9c19761fbb0beb87a5c1ae60c5d0fee5ee36108e274132c68a8cce71b5bb5064c54e3614560908b1c6c2d6c73321f4b2ec6c5d2c74a16d8d865d8312c170e096b1202596362dae298734c65e6363f0e750cacc6c2b442d99698d8600830f42f6616d706eb832ec1776092704cb85f5c108e0d73064c82a64164a1695073292a363dd209e929da54a36484a17b2b146c5ce41471428d8ff88268c140e0cc705ab82c24154608650b6c512362dae0bd7065d87eec117608070ffd8fc1ac11b17bb1a54832f2fe1b0bdd044b8f77c152d4f0db906821944229570d846485b72ce1b082b38868312c3d863424b586c26ece4194b0d84038281ca61b0cbb04dd9b432861b084d2fba5f43675820b08ae86d543417e16d0d85c385b5cea1b0b97134f55436498e1ff0b286c7fc465660dd105845643610721ef6b486cd67cb01a0df0b886c20f414560d4b04ad8a0b2fc1b09bb0f5d88892dc1b0ba50702538363fe20b9d05ee8237416120dd126f495282d41b0bfb06339b3d2e41b1ff10bd98281c152e083705848e4a417b94c0d865d85b5ae81b1ff11f148d98411ba0c5d0584560363fe20db11b088d76ae01b0bb3055985acc101637bcbffac28b42d5a09f0b7fac3004187a1ebb0fc38319c172e0cbd157c8290c15ea16b50b8187e043f820898befac5a3cebea65f526fac3794dae975f584788279415e165f584e582f2c2f960c4b06a582d2c14b60cdb050d8c73a83eb17853e7a5fbd63fe246750bd95bbd618021ff1117d881ec44f609bb06f882fc4140e0dd10be894bd6161209b10fc050bd62d6a1f80be7acafc44ed63508b67ad95d417e20df106e89e292c9eb547506d9513d63fe217b3050382a5c106e36610bee82e742f3a5a74bfbad95d4beeb1ff11fdc896e4b2ea0bf106f8826ec140e0a971b3085f742f1208c9058458dd6196a0ab5065e837543f016d758ff28f9a4147636f11589595d618020ae104f087e02b2eb0b9704eb949d292eb0cbd38bac7fc42f66099705cb832ec137608970503820dc6cc217dd233ac21743f3a5a75973082c22d4eb3a691dcc529d613020969059e549d6187a5475103d836cc15ea16f5068182df4197954759fcc830f2c8eb083d055985acc18a62528b43ac200418c2096104c0541d6187a17b305698234cbf6b0cbd0709835ca9f6b29111b6d5ded68f6a0e2f0bb6821fa8f6b096d0676824bab76b0c01061e82fa41bd253b59a23832f2c76b0c3d06d482ea4bc315db58ff889acc4dc209bb0f5d82fec17e2) (ReplayFast.packedGroup 6 0x7d238b7187f1463c56d23ad709788c3f620bb10fc088314161208070603832ec2d7609fb0b7d82e9cda4a0bf0af11c5ecc1be23e2904fd82fec3eba0cbb04dd835cc100e740ca511c3004187a16f531ba82bd284471f0f3a115f08e19da5c238b599b08e2dc609e314095d08e3fe217b33fe1824741a3a50233761837743e2a73c2a811c2a542e2a73c304ee5ff0e9f86171520e18bb029f870c3d2f6190f0c3e2a0a4306a1925d2b7870c2905a2837c2978709bb29e15cf0ee4060a96a9e1c20dcc38563c3b04687e028787458324418b0042fae0837065d826ec3f4e0b9731815e70e11ea1fa70633832ec137617d730e1cb004820541c3840397e0c140d5ec3a4419b30add871ff10bd9824741a3a1faf0fbf833fc1b7e0bdd04268225c152e0cbb04dd822ec132e64c2b661d410c8206717504dd9930e18ce4b02a261c298c17665f431c785a30e187a0b9704eb881eca8ea0ad31bcc836cabe87083d05318248c5b317743ab968cf7c961a416d1dff826ec1be20bf1050b85c5c152e23faa1a1c296c12b60b5b06258352c3e9609cb051585d2cb77979438ff885ecc2ce61f9d2b8682f72a2870c01061e82fec1b0e1f8705cb8275cf31a3c3b06f8832f41b6608390bbe822641b420a05060c5890e3ffe0aaf06cf8377c2fbe083f066f828fc105e0b8305a287d7c109a0be122c19410e192a2c010beb820dcbf070cbb04dd87e9cc4057783861e85ecc1626091313745ee0e18ce5974adc1c367419aa1fdd0b7a891a4152d63838ff8896e4b2ea09bb050382a5c2fba55838fae823749159458384269c5d48206488304dd8319cc60551838bd9836cc13660913175457a0e3fe217b30fae823741ae60b0904898f04af5070bd5061656a0e11761ebb0bdd8e01c197609bb0fdd85b5c106e179728565320e1b3a604d26365520e1b3a0cd506165120e2f660b8b04c5835cad10755032441c7aec4d1209bb0503820dcfdea3660af81c2ecc3eb60cdb06258352c14761fdb39125ec0e19aa3ef91fed5ac0e128a5d0ca581c30f4aa0634573181c3004187a16f5057a82b542daa7503a17a832f2aa07420306005940e10563fe5062588f92b2076575042687aec13764102a881c7fc4140e77aca081c281c152e083725568d9829c07171310f45d80e147e0b8328d699eb28c07178505c19c552b40717b3054b820dc5309720384dd9480e18ce6203a6d68bc92840716e106f087e02b8076cbd11125b00e3d520c252b7e5d00e3ea60d72aa01d4a344dc1640386148d0e4fee97803844b82a5c197609bb04039400e17f67bbcb001da1d41a3243fd058c57ff611761ebb0bdd832ec13761fbb0b6b820dc2f2e5475113d836cc8e5a5f2d38de50ff6100216f10f7882c843e820980bafec2004107a76fd04ca83654133e0d750ff58312c14763e690bec82ecc5bb62c28b77ec30a4d61a572cbb7ec2bdc89f956fd8b7482e942d2a17270453832ec137609970fc38fb02c5fb080705038241c197609bb0fdd85b5c172e0a372636513f63ffe7f7d04678297c2fb24e3cb87ec27ec120e7bbcb07ec5b9449523e68bfbec286417ee737cb7bec20f43fd60a1b062582d2c14b6083b11f156df652d22c00b5bec7ffc3e9a1e9cb9bec7ddc8f7a08610bfb969f41bb208392c86969b45c322797134c985f47cd20a3b062587fac1a36647cb0bed51b414c61f5b0625959f414ea0a8d333e559f614aa2c08b33ec200414ea747d1227569f611ee1f0f0647832dc101e16f738ee85d14bf7a0cf706149e1f2e8fb0c4106909def2c8fb083d16358bf62f0fb1f8b070e95cb467be4b0d1dff8343cac79407d860092a3418795fbd9d2885f64b4d94fbd8f619c452ef7b08010fb08cf64130147bd8bec95cf2f77b081d24d656ef62de25dbd0f7852ef618021ff106f882fc471f67f2cbedec5ba4dc195dbd840085fc42ea208d11338556f6173a09130696516f6172e27413a96566f6ae5a3bff25869d8f2e37b1ff105038291c198e08a7050b85c5c152e0b57395e96af48d7b0b093d5ec21944de55abd8ff883424124a7f94b95ec5ecc9e1a0bdd0b3983194df9a095cb65ec7aec52d2423cba5ec20042fe208b11bd8512f677620980bc5ec239c189a44f4b45ec2e5c13ae274104d9836ccea5a0b1304898243c43d20cb106fb55cf61002083d2d36994f47cd20a3b049d8312c1a961feb04ad835d412ea0a55072a82cf42e6a0980b29ec2004107a546d06ba825d414aa0e5504c085cd4167a0a5b062587d6c73514e3d96a5939b2ec7b33df2b1ec26ec142e0a97060087fc4444a416d23f4837c471f652f4a11ec22ec2f760cbb0fdd85b5c2f2e4c6caa1ec5b5c2f2e57aca21ec200411ee7ddd0f8282d142e8a0e45067b82a3c13ee1e8b2db68918cfcda401d06258e9441bd61feb05ed835d49cda16b3066082f8c11a97ddd84d1973741bea0c4d0fb38239c197609bb04cb85f5c13ae51dd38eec5f6442b551dda6368383c18aa46dd06ba829d410c20a3513ef837b4121d46dd85d987fac10360c4b0725828ecfcda0b1b1ac087c7454895cdda66e85f645a954cddbb2e87b941bca294b186d82004caba0cf71d2882a143d0a0d7504ba997d41bee09f7049a828d41302090f0451823041aaa0ded0b6987bdcebea0e0f0b7482e9412621f130b8287acc981a0bc6b2aec20041c3a572d04dd8281c106e539d20b68effc17e20df12a868a41c110a09f6bb2ec20f4141e6f9d0b4587a2c2fca3e6905478a52c1c76093b07258352c3e36095b069182cf4c9da716d067b821841c3a4b0d33ce905b477fe214505f8837c477f6090eb7cec5f6493394f9d8ff885ecc1b3a532cb3cec25542f6a0e0f04c6836743fda0d5d3f8654e7610c2222506ba825d4117617bb049a832ec3f7609810b6b85e5c1aaa4c6d070752676b3da6bad14a58c36c107a0bb30bd9833dc1c3a572d04dd8281c144e08a7054b820dc3e6e4a1d384e825d4e2da0e35051a82cf4121e095b07118228c2e460d4b0f7b824ec8f5a32fab84ec20042fe21ff1041e85ecc10c2)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1ef704c083084a9e6400b2a05c8544c817082b0515838ac18960d4b0fa582f6c12b60b3b15665002e18027fa30f7885bc413ee0d510498822c41a621f310487837dc70ea0ba50fc085fc4b21a0da90b7497bcc14b6095b06258352c17b60a2b0b5982acc12120ce305c987d442e0a35c9070757bce107a0c3d28798383c89ea09bb0fc387f1c172e1f190b82910cc3ffa0b9306078ad8c15665393055e8dfc4167954f384e587f2c54c60c4b0fa5830ec2d6634631bde543ce107a6f730fe58a98c3e966392b7b9c5fc4107a1ef10b7887d441a62090904158312c17b6310911f154dce101e57b305728854410560a2b07158312c1a961f4b04e5825ac3eb6095b059d919ccace627212359826ecfc660c6722599540cb2e95673ac869f8ccd4e54673bf199c9ccb21a6a73bc9991d8c181d7273861e89c848d6609bb05cb8275c4e820db304d98338c9f6609f73d998344c2e260e0f10f4832f419a20df7066982bc41962090ea7d9c2344115217b8abd9df8ccf56656d321a1904cc7cd24eb304e58372c17960c4b07258352c10560c6b06b58336cfd6627212359826ec172e09d713a0836cc19c609c510f15faceb21a79332db18303a9d671ef10b7882b44ca660e0ea359d4f0c72d17ab384fb9eccc1c1e55633c59912ccaa06793327e198e0cb21a090f18ac9ab8c72d262aca259dc94c181d78b3866887bc413960dcb05e58312c1c960d4b0415828ec1a561eeb299996434f2665f6306075ecce89ea1f1304dd82e5c13ae34c0a999c5fc417660cd12699824242d4a2398a699c2ecc2f8a09112271594ce89ea09bb345e5e4ce3fe2550322d69480a92671713068992cb2a2670bc31fe3584ce10720d6ea099dee8c14757e338bdd882e44bb16e33ab69888d29c670bdb061d8312c3e961f6b0fe59e0cc59b56a3386e182f14504d7233ad7182e346d261f5b127985acc189669d2a619cb0141ca64fb4aa19c20041c8227d8a219cd15c18797833845c833c2b067094b12d099d4a90670cd32d415c0ce3fe20b090b8485c8cdc597fd38f5d826eca80626e106328a092afa744f504dd87aecd4197bd3845d87aec2f760cbb04dd87eec2dae08370bcb89d041b66507504d95d74e2f326d630b545974eeb4616b315d887b8c502569d385298214c6f7971d38600830f417520da931e15fb4eb84637aaaf69dcb4cdaa56ed38ff8837c48fd26ce2ab69c5bac3dd60c4b06a58212c10560bcb2dde5cb4e2f1a2d4b3ff658b4e137642d38f5d87e1c172e64d2b669c5b042ef14cd3a24185a52e9a7178d16a59e34ac9a70c99203e82a62f1a70801041e825d41aea7253071a82304d1c540d38f5d87e1c172e2b872dda8a8caeea70ba51e3455d4e74a27fa2b3a9dd54c17654753991089a6474a262ad14f08bc62e6a74bc3138054d4e18020ca1055085c12faa70ca10fc05754e3e8a09f0b6a9c7f64cca54d538bc69a3b2eaa7084b0ba58312c3e960bdb05ad85acc5e2622f0b8a9d594ca8a5515386e882922c2a70c0106f88b31cbca70da1060c5b94e107a2c7922f69bdb2aca71e8b30295994e107a178d16a5917b412ea7cad15f55c94e1002083d0bc68b52cd02664ed27d6825d298a70a310bea834b2a8a7178d3229d018cb7263b5abc29c2ecc2d660ab3323a85b8ca12950538bc68c36ac0a7178d34318deaaff27084b0ba58312c3e960bdb05ad82acc2d663ccd165856e4e107a0a3d071a9bdf412e9539386fa9ed8ac7270c3b114850e4e100217f12d7187d6c11b60cdb06258392c1a96082b05958266c13b60b1b0b4d87b6c1796429313ec8310414820941067885cc41212089d2e5a828343d9a082506e287b0c18254293840085fc41c420a210690833c43ea2090905ae82d24115a09a506918354ae1270cb13f895424e3fca215118f496b8afe2708010bf89b44c7cd25ae30fad8336c18960d4b041582f2c19e20cd10fa882b444fb2090904908fceada2708010bf8828ec1c76093b059d8312c1c960d4b0fa58272c11d60a6b0715833c419a21f51056889f6412120a3904908aae2f4273a5104258252c2e960c4b06a587d2c3eb6093b05ad91d8ad827178d168c5304e3fd60a1b062582d2c105617cb27915604e52b2638cb409c5e345a967d62b809c7f947cd20a3b049d8312c1a9609cb05558252cc00557e385a185d14136547e38bd082bd2f7c70b8d2d36960d43eb60cdb06258352c10560bcb0b5588544c0054de3840082ecc171a27f32c1a9940c9f7a16b3046d8336c42a20e4b06a582c6c3f360bcb0f7882d441a8208c1050687dccd6f95ae385c6960d2d5c71f5b066d8312c1a96082b05e593c8af9c74ce313095738e2e8a2bdeb671c7d2416114ce38bb39d38e4a421fdcaa71c334448125c22a271c2624102a0c9d19885a38e167a48e3852d8256c18960d4b04e5828ac5fe15f63a7b19ed8ceec54f6386fa9dd8e2f1a2d4b2cf659d8e13ae4c82a3b1c5e3460e57b638fc69d7f2b6c7178d32fa5ad8e3d761f8705cb8a8cc4e82407d064c5f58e2f1a093504ba5b58e1002085905a085e62aac708010bf887f947cd20a3b049d82cec18960d4b0fa58272c12960e2b0f789e18c2de176638ff885ecc1bda3dfca331c20042fe26c230b5982f6c18762409062587d2c19a21f510425820ac3f9609810484885444ad1786386689618e3ea22670b431d018cb84548638bc6828d45a960974b031dd2f42de140638bc689fcaff470bb33ad190d0c2d663b350f71829cc79c67ba3849d82cec18960d4b0fa58272c12960e2b2dde5f68e1bea1f8d045b9fdf29b473d8f0b595d68e17b60c3b1fd28312c3e9609c9042587f2c522571a385d98c0b46d9a17f105d982f6c2fb61fdb061d8312c1c960d4b0fa5820ac18d61f6b0f9d87bac3f9621513451829cc154a0853040a8371412120b31067898a3417f168a38bf887b8c178a0dc3057982a747e8d7f238f5887cd411596f23ab5890c8a9e472151353a5dc8e3fe217b3050382a5c5d82091d068e827729647083d05d982f6cb0da1fdaa191c9fccb845) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1ff1045d8d3e44d120cbb046494b82bd771f77061e9d2eced777da305079c5d4a786274104dd8bce4a2860bfb0b438275cc8020bf1319d826cc2cf23e10ba5ddbeb4b21a0a8f110287a2cfda66452b45dc37644e220b452fe59ff4c1376673abf9dc36348d6609bb0f5d8319c172e7b3ab39dc88944fbe6facbd9dc203c2dee279905c692c0c141d533b84128dc42c6770c01061e9e6341872274128a1826cc2e7a0b03044c82f0418d1593bb26d87c14111e0801221d87f6417ca17e505b282fdc3eee0cf70b87821142e8a0e4506fb82a3c13ee79eb2c198918caea67fa32a198388412420cf1271985ae42d65443ba8ed836348d6609bb0f5d8319c172e0cf70b8787ddc17ee080f0b7b9336cbbb608450ba2839141bee0a8f04fb8228ce34665d3050792c0c181d5ddb8430821142e8a0e4506fb82a3c13ee7f9338d18e944141e4fc306075476e2e1e61db85fb87ddc101e16f7067b9336c2e8a0a8f3fc99940c42a208450722837dc13ee7beb38d195d4c10c20a0f2a6d8303a99b71e8b3a6dc5d14151d54db842693f0ac9b74c2b06c691fac10c21f770b8782fdcfeb60be504479156afeb7088f2dad57d6e107227df19ef958ac137657e30523820dcef355b5b867b9156cf4260c0f04269424c141d435b8bf882ecc102a0ca505528242414e60a9d36625156e1002080f0b7b833dc97361e8b0fb285b941bca17e51f349c04c151e7a13051d838ec1a760c0f06258392c16960b430fd5823ac2f565fcd0fac820e42d3227df19ef8effc1376592b0523820dcafc60b933bcd837dc9f3627d92a198310417314f9bb04a82002ef3716e905d28864c11a60ad30f4c9713485194b9ba2cd87b942f0a0a850f429e84c151e0df704fb8303c16867bd32fb55166e2fb2651b05479e84c8e9617f1060782134141e58353df187d6c11b60cdb056d8312c1c960d4b05a589f7c16864b0d19ef8effc10560dab0635821ac1ad60bcb04f5826ece0660a170b8b82d5c106e1f37072482424ce36771b04329346c3d8a5ce2bb8dc7bdc114a3388b38dc20041bee0e390bd29738c3d8a4d1b37b5827dc2ea20cf10f5c83884a8654d1b8fac85a644f2e2faab28ddfe4c74a26875060782134141e27f32c1a93ef42d664da30fad8236c18960e4b06d587cac10d608a30b4c8bb5c94370bb3047982b8ceba5621b9dff9c0cc168608653d5e958ac422a0bdd395e95f8c1b661f530ba985f3498da099706cb832ec2d760b870fd382e9c19320cf50f74836d28fd717d928f55efae100217f13cf587bc42de21f3105988260416a2090904158312c17b60ab30b598294c657979eb8fe587d2c18760ab33c4585acaa3d708010bf894bac10a20c5105048333c3d9e168f26fa9f7d4129e75f5042682f2cbb5a0b4ea975c5c3c111e080f2935833dc2f0a0a850f4282fdc2dee0a8f06fb827dc5a967bd32735938f4181e0b432a8197dae1146496ab7b5c7fc4e6d65ce30bd287e941612720d0b6e919342da657e2b9b5c30f42f6609a3060a83894144a510306b987b744cb208d304458375c2d4609031eaf525aeb21a1ef705d2958acb9c657e306d9838949c054e6b850782134181e08a304ba964343d1a0a8d266e529ae3d5e084d06d7549ae2dee083d05fb833dc92562d4b323585d2c89da4f6cb235c20042fe2692b060782134141e71ab054787a2ca9e608a327de9c8ccca064de313f9960d43de216f10f7b964341bee0981055987d6c11b609310b74834c417260c4b07259622c12120dab043587b143e122512b8d5dccac1896082b051d8f9a4b06a08db066d82b6c1c960d4b05a582d0c10d60beb058d82f2c13d61ef10b789d2f4121e772b2a8191d2c2fe2083d25869c0ccae560e490f62824244f2e1f510f848322416a20a0d366a83162ee574833113d55cae2fe24b0d38199738c1c921f251cc482422e6571f5b2d718f9a4aac60b4320998383c13ee6cbd0f899540c1b66792bafe6964ae1072562ab495dc5b4e9a5492b90a8820ac14560e2b06258352c3e961f5b04ad82cec60e5562b8b6b8375c19760bbb04cb8211cc9a54a2b8ff8830942d2a086505d282c241a720c3106bc530ae2dee0bf72c15550ae172e09d7327a510ae18020ac13669560ae3eee702ab415c5e14a9e60cf0b815d7b2cd7960cf6b015d7f2c805709bb0f5d93b2abf9708a7054b8d9842fba57cb8ff885ecca80626e10f858ef12d7971785054287a14111e080f0b8782a3c1bee09f73f1999d2c181e7da305079c5d4a786274124e5c26ec13ae0db304d985c4c1a2621e8af65c223c2e1e76caa765d540ca40576cb867b9122c10c2080f35c59432c151e1e8b0bec9fe4c74a20c0f27e18283cd19609bb063382e5c8d166ff52219837542de968cba27a91accad160e0ea865ded2cd6963e693f19824ec1a96094b1d288303cce97793323a5c228cb2197b4b86ec8effce2956b4bb4a5885441b9209c90415828ac1c563d2106258352c3e960a610fad8256c16767c8b06075a52efc666e4b38a5de4cc4fbe0c0f04dd9f68ca7860a0eb725c20e4b21a5a4b04dd9ee0c181e178d170c5692e10020a07054b820dc89ea366129e191acc2fba7663070785c744f2e218906ae8243c14c60e21069087d6c11b60cdb06258392c1a96099b1ac487cec17961f2d0fe282bcc2e9a0cf0b5c5c200410820d6104b08390418820c0f27e18283c2fb2468b04dd913d48d660e0f2b4582a3cfc66793331c196434121e28a113cb88544c1fa709321c955a2e3d164b232e1151a2e18021ebb0fc38319c172e4dad0fc0910cc8fc60898be45df8ccf2667b8306ec96434137646b313905122e2fb2508abc45c294c5285588b85d285c142d2a216105e35422e18020bb329b99e82c1082080f054787a2c11467f932a71953cc3dee0e0f227a826ec3d761fc70fc09502c17667fa30f7885bc413ee0b5104989902c2fe21ff13a5e82424121e0e490598837dc174a1fe90b828274cb21a3fa93c2682c22f417080f35055682e3d160a8eb505c200417660a8f0f458228cff26) (ReplayFast.packedGroup 6 0xb8333d68245410724596aecbdfc5cdf5a0915041c9165c9bce73e6a2cbd6b84908244a7159d827ec1bf60bfb065d85aec13760c7b05bd8201c1a0e1ea706f387d5c126e08e7227a92f9c18021ff1061e85ecc1b3a0bdd046e87d7416121f9106b98374483c23769270685ab4195a1f81065e85fa43f417f1785c182a3abe2f62fd35f39400a9e2f09fb0ffd832ec3f76099705eb931b2b62f0861250b94c5ce3ce2c00a98bc2d14ba2e222535f387aeaba2f0d9d1112822ec3d760cbb04dd8225c17ba08dd0fae87fc42f660a070583820dc82060b0906b983744e54e090d1112822ec197609fb04f39ffd2942f78170637829bc2f5e6c170fc587d14b8056c17873782e0c1ada539304d793f9c9bcd781785a29805cdfce4017380bc2ffcbd4e43e6b00bdff9c802f1f8b2e015ff9e1bfe6ea721f35bf9eafce4fe786c585e2cabcd57e7a6f39700ce7cd47e78ff88281c152e4aa6b5f3c26ec97cf09a33c5e5cf9efbce09bf2cf387efa87cf0b8325035f79e151e0b8338d39fdf29bcf0df506ce9479aabcf45e70bfb9781a8bcf17f724f385ecab3cf0b8306b69281a93cf0d7338f3df834106d51e78ff8830f42f66726704419a39c3e7a08bd04b982ddc3ce64fa705c185ffc57a62eb30b6b8275c17ae0cbb04dd87eec11760d17054b87fec444a0bdd2b86837c2d1cf0cb70f878203ccece4f672fb39bb0c2e7d5f67be338303adecf46bd05ee53d9e3d5e4a6b05f096e0acecf0b8315e985bdcaace17f7054798bf4d97a22252eb3826eca0055d67854b820dc17ba792b28c15559e3fe217b3068e82c7415fe0bdd044b8325c152e0cbb0b5d826ec1176099705438379c17f61f8704eb888949d4e0bf10f8998ceae4cf08b70687832dc2fee6866be33c21343fba0897054b832ec137608bb04cb8319ccaea7b02b433c3004187a4da729d393e9cd74e1f95042a9f3ec11bd4fa7861e85ecc2ec608e30b5f9520c109a58a6b5d3c5bdc181e59032a6d54e9e187a17b304618330c197e084d3e715369e176a1f0f057b87fdc191e080f0b7b9281ca34e71a7980282a3aa34f1f45365e888948e9676a6af53dd55417fd6ea7b2aa837fa9d4f7a8315305da9e3fe247e937d6905b4c5fa0df1308282c22954f3c2905ee5ca9e3fe217b30b3982e74b40608dd058482c94a2a574a7850382a5c106e7662a253cacecb2a978a7867695a2ab14f74e306f35a29e116e0c0f2d409281aa14f0cf7057682a3a814f1fd105f85fc9e3fe20a0705238331c114e0a17054b82d5cacb20b08ad93c2ed48f8e4e26a593c3004187a1ebb05fd8269c2f4e0c6705cb950ac40f60bf106f8951d4a24e1f8105d0833d416fa0c34a893c3004187a0d810be0833d41a060db4a713c831ca9b65fcd041c95f1ce9b65a278ff885ecc151e0b4313ef8cf7c961a3bff2c95826ece0660db305238331c144e0a17054b82d5c106e0d0904329eaf4c436169505ee827cc8b321f130b9255f1e57a64f7b067b51f1e186617d9050c9a31ca78e4fc31cb454f1ec98e0df505fb97a94db8d5dc7a47d82ecadb8f7ec705a29410cafa65a070b878383c4f2e096d37918298c820e08db1f6b94c1afd8f1ff13563826ec140e0a97041b8b00489ea17dd2ac19ded2d58f0c01061e87aec18ce0b9722199288c15ea16f53bda87b5413aa7502b263de31c84460a0ebc63c2c54bd860a0eb463c3634109a708723a582ecc111e0a0f3ba3831cc199e6746bba3c7ddc17ee4746b3a3c5c3c8e8f4247045d85eec19761fbb05c385e5ca48e5ae32849910cc3eb608db056d8312c1c960b4b0415836ac14761f2b043587cec13d64c87054c8326411461ef70b4c93f042dd21ee906fb9c74cc70e09f704e290d6aa48f6c8705a2833da848f0a0f05fb96b8c3eb608db056d8312c1c960b4b0415836ac19d60a3b0f95821ac3e7609eb264387ddcd90e176d06769424c121e0e0f32c38228c2d32638721ad87f14be05638785d99d61c154a0a7306e19a28c9435758785d99e61c1029658786fb8228cc30d798784798bb5ab30f738d054c5a61e3f0e0b971792910cce71961878f7b82e94ed0e09bb0fc393a1e172e66fabb43c7fc4140e08a7054b820dc2d2a2ac50f6282c24102a0e49046e836943fe65a02b643d46b419ed4c8785a283914108a1f7704fb837dc19ee509334518bb5ae10f1f15064a8b0042fae0837065d826ec170e1ebb05cb95beace0f77fb05f851c1e3fe20b9d054982f742ef208dd148454c1e3f4e0a67065d82eec100e17fb3581827dc17c66a332f81837dc5f0e0c4506f85241e1bee2f87062296b84bc45410786009b48c3fe15e078f8a8b0042fae0837051b832ec13761fbb387e5681e3d765b7d24dd5281ed5f60c8b0f8a8325458021f8b0beb820dc146e0cbb04dd87eec13f60b870f5d82e5c120e4ffb06c68203c2dee6ffb2a8189e62dff7504313cc53fee111e57fabbfdcee04c2a557fb8fbb85c3c2fb20bf7040785bdc9bf608612a818303c151e6dfb2efdc889419ed6dfb8bc29914a9bf749fb2d709ac0cf77a0a8f04fb8383c130a6f22a4fdc33dc151e17853fc99dbec74a241f519f58fd6c5c7576fb860795bee114666fb9792910cc1932407d0f7b5abeeb2761e7104479fcec101e16f7267d5f3ee15be0be104269e70a99f7407b0b8785f64c9f7777b060782d14109a0be137bd523ee10560e2b33868312c3e961f5b059d8e8cadef7474b27bdd66f4df59777b85da82fdc3eee687b05a29f68c141e2d4b273582184faf6474b37d65f5ee18021ff10451964343dee572d1dff91fa46b3e4b0d04dd9a43416125bc305f89bb4c110e0a47066385c5c152e0b571379837dc7c0a0bb10fc08243cf286084110c39def4c8f60b930b4687bd4fe463b51048d591ee100277bd051091d2c8879687baf698b1e410960c4b0ff59b94a80f768bb3ddd821842e1e0be1060794e4c141e488311125eeee168a0bf73edd8303ce35a474b28d658eeebb6a0c1514f25f6ee2e1e5ebb061e9daec151e7da30b4282614141e0df739a9827da9377)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc29060782e0c15ee088f29d794abc105d53af8b879429c19ee17852b57576be1002170f30d787a0414de16af05c19a6bc15da5cceb4d7c2f3c919e0a6d2e2b9fb02c35f0c0f05c18223c3fee7aaf0bc282bb4ad5f1f7738678deacdbf57aaf8fbb833dc42b60a6d2e2b91e3aa55f0aed230158abeb19e09bb04bd8281c160e0a4705a38331c114e0a9717609682c2e1e088f3b9783054184a1e99045187bdc2dd20e230b6c5dcbe3fe21695366782e942f4a0b7304cc82c2418ba1ef70ffb822dc15ee0a8f2297833dcd69e088333179cd3a8a5f17852b1788814f8460e0f0bf6830c43fba7c370524821341bc21f75331785a42ac5f1e831504598be3fe217b30f54825641ab20d890b7985de4138e0dc7065d85aec117617872a818bd8aa85f16d706eb832ec17760997042398ed45465702f84698388c1115602f85038229c106e495726695bf3eae5a7ed7231b5df3e40765474abe7c20e4c9a567cfa250835ca8f9f21510bb6820ac18960bdb0b5982acc3f260c531bda5f73e2fee4dcf044a9d08a9b9f55cf376193f0aab9f0c953a115973e1bba0a9504ee5e73e100217f12a7187bc4b0c616f0a8e7c20ac14560c4b06a582f6c12b60ab30b598278c799a2812a367c30a491066574ad67c272c57e60bcaa567da20c152a52cfbb9198b3e13761ebb2a815f33ecaea7c36ae67d233c2d5d6ccf8bd98851cb19d74cf85d29633c13760837160088452b19f1ebb2a819a61a919f172330675c33e2f0a7f9337a75833ebe9e178d23a795d3abe9f0af727a75bd3e2f0a774ea7a7c7ddca0a5774f9d289198aae9f080118a9820f28e9f0bb30ff589aa418356b4f85f082874df59734f844182e0cba9e0a1d06075f53efa462a08aea7d353c17c20c0ea6a7c223c3fee6e4eaaa7c3004bf965a0704dd82fec1b0e1f8705cb90b4cb7860bf1064c9661cb4ad6e4fafe687fc485a609bb04bd87dec140e0887052382d1c198e0a2704538285c152e0b57041b87cdc3d320c0f22c196d5c1a12170f12498256c1a96093b3027c2ecc2f660bf7071185c8cfae221c5053955e3eb71e0a8f23c7c2e0c7ff24a06adc7d2e3cf8ae0cf6a5c7c79c4fe2e618ea9c7c7fc42f661fff050382a5c106e0d3723f382c243eba2ac506b982dcc152628db0f4e82b0c1419618f845b9429c940d7e8f8fbb97a3ec6ee09bb05038239c152e0b57041b834dc3e6e5ff70b6b87b5c1bae0cbb0b5d82eec11760da7057385f9c132e085705438379c108e790f047b85fdc17ee0c0f044785c3c3fee0bb30bd98268c6232095b06a5824ec189a08a30f7b9f43c1b3a0bdd0fae9d43afa1f0bb30bd982534ca1e750f86b982dcc5489650fa77b8328c8f59790f845b85fdc11ee1ff7060087fc4187a17b304d18303c8c6e2741377b92f9c9f3a0d9d300782f7411ba1f5d2f4182c241ae61fc30706832f4ab7a0c2d0669820c418620cad0fc0831a42fd21f190f81820e43d45600f8bd98367412262cc4affbc23dc181e1ff7045b82fdc2f666cf7044189d041886099706cb85e5c197616bb0fdd8279c174e1fe70bdd85fdc8c6e6ef72d7b835ccef065a0325f382e743d660aad2f418383418596ef7a5bb833da9def0c010fa987d74175a1fad05d0826d2b5ef1f530fae87acc17ba47e706e68ab1c175a0c7104da5b3de13660db3066987d4c2da6088f0bfb97b5c8c6e0cf70bd99de0c1ae60d1325bb85c3c6232095b05ad8352c3e960a2b0ba58854474a241b6a5bbd281c11da0e0ea9bbd31dc16b563778f5d82fec172e09d70bec830f4ed6e08833a96826cc1b660cd30b698338c197a17130ffb8223c2e1e0c010ff8951dc1ca20951055b8213c1a9e174f0fc782e3cbaa63119044287a3c16b608ed0568931de3e965d8d2471551de2fe20bb306078c46414b6095b06ad82d6c18960d4b05a587d2c12d60a9b05158326c2e960e4d36db82314198a0ac5042f8247c3dde4637044287f3c15a20db8b6dbd26dc10c20c750fda9e6dc74a268b6bcdbc26dc18ee598d345b526de116e61b72efd9a2dac36f215120dbc37dc13ee0e0f0542823b4868576b7845b982dc10c20c0f3e5b8393c133e0d9f0fef9a95c94ae2e1904175f2de896e78b704e782d7c940e45bd252b964da896f16cf249b5e2ded16e0bf73d095a2de4e8209b306699450c19ed60b7860087fc4f26e0e5104a88213c1c9e16cf04e78353cbaa673370f475acde11da556337365ccde187a274122de826cc2e9e0cd30b69823b4197a1f8f055e82a14e9a579378ffb9b8dab26f167f047685cba926f0d5f045f9281c8b7a4637053f823b4165d6e37860785fdc940e7a37067b918de444a4a56bd1bc23b48b7a0e0eb51bd281ca08657d30707825b4920e56b0be1bd1f1c940d5c378f9485ca494e94c37a21b82fc4977a615738de510de13f657570bfd560dee06e2ec0b41bc2d0cee565502b81bc201c140e0907065d826ec3f7616d705cb828dce15957d786008265c1b2e0b97065d85aec13761fa7044b85b5c3e0e0ba7041b95f8c1b66518323f39680c17ba0a650ba985f3419ea0db505d0826842d9141d7ad939281afdaf29692f6bc22ec2f760cbb0fdd950f2adaf6ad70ff698bf45d8252eaad6bd272ceead6ad78ff698bf4eeae2ec104dd9c5d4cec57cd7865e85c4c88556cd785cb9034ce9af0c01061e829ec3f0e1fc70f8c85b04175217e1065e82b4ca6a540d7942082e1afeaf09b306d99c2b48e5a2c58bbabddc8ca7855757865d82eec132e0847332b56d5e3fe217b305849fc9c10ca7abd2fcc8f81417ba0bf335d29029c2e495557845d85eec19761fbb05c385e5cccad49578ff882f243f920b08b0abd2104ccae0b870423832ec177608bb0bfd8bc1accaf0c3d27e088b8c15315a579dc09794ad4af083935b15295ea4ae484113a05495eb5c2484122469c2b2f8af08b72e2bc5fdc3e1e5b172f0382bdc8f2e1f45202b5e15e13f61ffb065d87eec132e17d705eb982b280af6cbd317e9400c13760837278b965549bce5f16a3cbc5c3c168a78032ecb9c05c17fe) (ReplayFast.packedGroup 6 0x57e306d9828ec12760d3b041baec0418960d4b05a5b22043f56095b0bd587d4c2d320d7306899ff7c13eddc818ff885eccaa066837045d82aec3d766cbd113d832ec2d7609bb3f9385c9c112e0b17041b83424ba923a4717b0722064fbe33df1dff826ec2e2e0a97041bb7c0341030c3d249985ecb01030d092ea49e8fb7e030de52ab177c063fe27f272b158342413665d49351f85a536e030bb5050c97f35ce031f593b6f69c062f8609c52d1661c06c0c648e2fd80c2db4121dbb018bd9931b4122674032beb6ac0693fe08610b7b82fdd26020a8ee980c2864bbbd93018f4582bdc111e170f5e8087fdcbdfdbd018bec8203c116e1f777a80b3406141e084d30157d4061beae5010bc282f8419ede5018ffb82f84c0565503067b8363411760abb0f5d836ec197616bb04dd82eec138e1727040b8225c2ef608c705038291c106e1ec762008924c14b60e5b04ad82d6c18960e4b06a587d2c13961fab0b7585cec15d60a2b05d5824ec2e9621512fe687d642d32537f56008243d18020e0f395e833b43eba641f3a67837db5803176d303187bc318030bb334ff87de41a7275ff04fb9a28c5489c401a5039e29ca1265dc72d7185db41c1e1f5b046d82b6c121e0c4b072582d2c1b560ceb051d87b2c10d60b1b0fcd827acbf9a08010bf887d642d3269ff36ef827dc9bfe6fdf048485b441c920d11046094e3a9bff17c5311f5d7fe3d520c2525158f11c8e0e082d19c35a7fee5fe0df6a4ffc5bdc15ee7aff2b7f87fdcddfe5effa91f8303addff17770f5f85e34af1d56ff8f4a8237ca47e0e3ebd7fd7f343eb20bf70fbb94bfae5ff0ba53b4354bfe101e170f32bf8223c116e0cf70ffb85f64151e1e8b0bc29f0dc49260883052d8256c8b060c4b06a587eac14560bab049d85a6485a60a0f04dd87dec148e0cc7041b83664a6ff17f105d987a64c09e17230724829cc12120825311f595fe3ce2457f864785bdc101e487f37d68220c15ee7e7f06c69553afcff7a7f3b01828fcc4861f5f21699cd3c1bea6c7ebd3fde1fc8b0642d304dd8281c114e0a17054b911fce69e0a8eb63fc26ec140e08a7050b82a5c88ff5557261b5e1fe1432723f231f87afa90ff1ff13d5f82bdcc37e73bf31df82cb4b5c27e8f2f11976d417620c1505848895c100e0dad19235cefe1b1a63bb315a58efed4ae4b0d34868effc82da423f04dd9ac0c10ca0a4706638289c152e0b572e719b3bc698961bf8ff8834248fd20883292b91afcaa7e6a5704dd9e8fa8d7f0dd13a9f5eafe3fe2640321869ecfcc57e0d09336458afe3fe26b3f377a982fc17e20df13f9f826c416120a070483826ec3f760b972a15828dc8e5960bf84fd9df3cf0ad7f3f860085f443f0208bb2ffe832ec13f6564506f85ecfe90825475292b5acfefe4e09bb0f5d82fec172e4b2705f8837c4a8ea70371dfd5d4fef0ae0bf0aa9fc7fc4144a0b2505c482fc413f60dfb05fd87fec197616bb04dd87eec2fae1f57054b82f5cba927bb0a31fc3664e69d7a3f8b8b980bcd47f0c65221c9c832e47f6edf291fc2ed4b2dd623f85888d6e2847f0c010ff882c24887e0a0705c085e0413766a56a21fc7fc4161208070603832ec2d7609fb0b7d859c4b7857fdf841e9f3bc8add6fdf8bf891f7c12120b312d6787dc28fbf0e2b2ee387d2c16763e68a5efc20042fe253770b7882cc43e6244bcaeefdd36cddbd6ddfad7187d6c11b60adb06258392c16960a5b0f9d827ac107a0d23176b82cf4178a17e321ad5bb7eedbe0a8ea76fc2074f8ad76df8fff90d7c152a0e150587830a45d8217c904038301c140e0907317e832ec2d7609bb0fdd85b5c2f8e16c705cb9a95c146e27410430975bc3eee170f0447822dc19ee0e0f06fb98bbc150a735f04879957c9826311936095cd7e1bda7036a9afc2a143d0a16eea1afcad1c3f1608b736afc5c3c111e1f770bec9e57acabf53770fa898e32f2bf178d040085fc43fe217b337779467c19ee0e1d2b969bf3c940e09bb04878220c15063119050382a5c106e536f052d8396c12b609b306d98312c1c960d4b05c98338c2e760cab04758366c1456093b1f34993bc1bee6d9f301787c9418ca086506b982c24ddfa0d130b848357413ee0909044285ac43ff208ad0f90823a2db3f0bb30bd987b1413e65d4906b99440c3fe6171d05399c67e1b460af2a8cfc79c48e3e1fed06f68383c121e429f1d288212c1296174b06258352c3e961f5b049d82d6c62324762a14fd218c2f660883188c9604c150a1e8506fb827dc2dd20ba53cb7913bcd80609bb07128291c198e08370f9b835cc3d3216d905859c0ba8e3f4a0704418c46414b6095b05ad8312c1a961f4b04e5828ac2e9621511d2890bbc13ee561f288f8383c3e260db335f38275aa23f0b4d320f837dc174a796f2277826ec144a7f26ab0fc5eccf03e0e0f320f837dc174a796f227796b5c13760e250512820dc3e6e510306b987b74e05d641f8542949bc91c5781f860087fc42f6662fd0f89836741b6616d70f6b8275c1bae542f065d85aec13760bbb062387d1c158e09570beb8371c1bce08a7054b859ec98a64a2b05ee85f843d327abd0f74822843db27753058482b642e160d39061882894cf9d6eef853692bbc11da0b6d07078243c8b7a7e8f04dd9d29a95df0cf73e2b9bf3cb50162ef85369fd5a85df1e852dde5f3be19522fd8ae77c2cb4fd1d6cef8ff885ecc164a0bf337b3593be174a676ea277c30042d2a56fd0b938229c197609bb045d82b1c178e6a573cb7824e42d827d533ede59dbe1c3a536f3de9826cc444a08d32e269a432a6df16d7065d822ec444a562aaeb7c3004f2de16e9049c8381419422b68a2b7c5f0c2f31796f8b749b35ab2df0c330f4582e0c15ee088f0b879b9bc1a1e426f15a35b9be2f0a0aed0fbb822dc17ee71530fff82f94161e0bf73ed19354aa4df16f1066889b6284df0c0f3637971be18520cf6b637c5f6419ee0cb7047b8323c116e0bf70fbb8203c2f1a215b053687db41c1e16f72e2b57ebec55e5a0b045b82a3cbb5e)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbde1a91f8203c151e17f70b7b822dc3e1e0d0f0fc5b87841b1a91e10ba29f68c141e2d4b54f0833dcb8de0e1d327d6a7863ce27a132b6b9c94c1aea0d550707647861bb2bee0f0f0edb84940e08952e37a7b857dc30bd9698089c433dc3cee106c285d84daa5cee1db709281c2e2adba0db70c29b417ee17d9537079b8790820c0ed370eab84181dc6e1860087aec172e40d30fc089d041bd274d6d570d48fc2e1e1f77045b85bdc101e0a8f06f687fb41c3a0cf7070785fdc121e178d66707b3863dee590d3caf7338789c2f8e10b8a82255ce022e190f7bafc048ea5c4e18bb083614d66df8e1854787e2c1bda1fed070e833dc1c1e090f0ba2a7d857e022f190ff58306c18960d4b052d828ec19b644c2cfb0ce9445c3234a1041c9b57b1ec30a195dd07dd86143a9760dbb0c307546c1d761860ea5d86191ea760f3b0c30cd3741a761847b85f6417eecb6115a36ed8613760bbb05cb8bc94886663b4e5b0c32dd16c30af70ffb822dc3eee088f0b87a8d861a1ec3618bfbaca8548c20c0f0426a25843e0a9961054785e14130a1685067b971bc13ee0df705f089c04137608371600a910332c31f8b64b0830a54881c961fc30833db12c3a1610fc5bb98419ee0c290fa2a910342c30a8f7f30bb984b8ddfe61e730bb98419ee0b4552207b9863ce208a37b50739863e2a0c95160085f5c3fae0837061b828dc197616bb04dd82eec3f7609fb05c38261c3d760b970483a49843ce2f860c930d10ccaa0657cf064c82a64c76a41d705948924c14b6095b06258352c3f560bab338385f3d4e020a2ed230ee1843ce20c0f7c30c228d9741b861d43085c541852eba106176a187a0c20c0f58309f73c141db061fc208283ba0c30df5050caee8418660c0f067b82f84168a5a0728219ebfcafa6590d070789e5dcf427ccf0b429a8dbcf4324930f418296c1896173b3ea76ee8657a6dba18547a6e863f16cd40f5d0c225480569920e5d0fda843e0a1ee50f4282a142f0a85a156d082d7c11fe0cef05ff820e43f1695a158206b6861a1e17f7054787e2d2b42590d7fc065686112a2ec1050398b3c961985a1860082e7c13be0c3f0bc0984cc1ade0def058f838fc174a16e90fc582d0d2482ff8171a08201c140e17c9065d826ec56d216d70fdc836cbed43080f044785fdd6942170f068785f65a5421715044a8bb04100e0a07065d826ec170e1ebb27436ca863d16b8c0e950d64353942b0410f7b8322c580241d7041b8220cc5a59ca18ba282114151e1e8b3e1bba4841bedb4a1843096434aa0608bb0f5d832ec13761727044b8281c106ec72106c6821342fb2170f48508343c5d8190a186878b00560820e45042285d14151e1e8b0507a3c841beee921284963c8613ee0df7749096b8c8fbe1f5b1e389b77b8e439921429089a2470ea3661160091accaf9688410722821142e8aad2105f285f942e1e0df705478243c1c1e77b51c3c8c5644925ad218b8782a3c3d1677b530ed8924dd24248e3044f82b442ddd85218ff885ecc123a0d1d32e766486152a7722f490c5fc5f7820a6d054785e0c49260c830699824cc14b60e5b04ad8356c18960e4b06a582d2c159609cb0fd585bac2e760cab0475828ac1756093b073588545c04216994e1087cc4166225390484af08486b61f0f06478203c181e0a0f042692b3cfb9dbc2184b28371448f19c218400a508412ca0bf90ffc98a3411d209210fb8650862fe20bb321ad82054154a0ca5053982424662608010bf8828e46db608e9049087dc41912719ef010c22942fe2249304998296c1cb6095b06ad8312c1c960d4b05a585bac11d60a2b073582054138a0a391c618ae83f78308010bf882a3c49261e83052d8396c12b60d5b05ad8312c1c960d4b05a587d2c1396092b0b7582a6c2db60bdb0b9d823ac1456093b07358326c2e962151776087cc419620b3104c08393412120b51247182505438208157960820943d120ccd72606870617660965055285be4759a0a730fb9822cbdd8308010bf882ecc2de20cf105208260412428ac104b282a94194a0a73048485d4419120a391b6d828cce33d8ac1906cbcb062fe20bb312498296c1cb6095b06258392c1a9609cb0b7582f6c11d60a2b049d820545e020dc505398e24c1211e4c185d9829cc1426085304597e306150a4bdedc60c322c1bca3e69051d824ec18960d4b05558252c12b60a8f0f878323c3f46f34167a0a7d042e8ac640cfa0c5c54112ab341176073d06176a3a5175a0a6d050e8217450407b35041b1aba40c3a0c5c545d82080f317e8383b368308ed2ab17ad0616320d190400970dc1079f34195e9a99036683080f0607b89049619e3418f8c9035d2481c3418400832c4d0560cd105688260414720921261973506196ec6412e3782fdc116ec6410f648225554822ec13b9185c3c15ee1ff70fbb8241db08209bb317e87eec10c2c44105cb8275c1c1e0a370607b9c044e8209b30476a82043dee50755f80827dca6be0df704529b8cb4c835c6f6320c32dc8e96e040fd20c7f145411ba41a503973bdf6019a41d520823dd4881aa418ff885c54105217c9065b823dcfa1992419760b8103c4830cb70bd987ffd98821f8b05c58262c1cbe0d733167820db98832b470bfb9540c3d7609bb05038bb054883474b582071106a59e34392a817e106109a46cf067b76106120e4b0d0fdd828dc8905c841a91f82a3b10837723227a7c1062e2a5836d820eac041866088f7020c2bdc3fee17d97fc06010616da8700ffc0c2fdc101e16f75b808303c116ead816680837d587021f59301582d0d1b020cf7054287a141bee09f734619ef4c1376550305038229c142e171705ab820dc3e6e6f6ae1c0c7bddab02dc81054282d0c77fe5f5b06fb6b607eb021f592fe66360617c27742fac0c5c3d7d02d5818ff8833dc3dee457f32019640ccaea1f75045d87aec2f76772b113d832ec13761fbb044b85b5c106e179706d991cb501027f26df40c7bdc2f66602b05a182134141edc812d138effc4fbe592b0b728f9a41376) (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x8a376706ed463ce21ff743c8948fc110631190fc18260c14b60e5b04ad82d6c18960e4b06a587d2c1396092b0ff582a6c2db6172b051585d2c42a23a51040782a3c3f16a9514020b65442e8acc50eca8d0d0df18272ad61286a5463e0a0d650f4282a1598a2dc5104fb837dd84a2f651070a83454112a2ec11e248281c13760b9767c89034beca3ece14b2885e3534a19651840085fc4ebea0cd10fa882604121209911b346694610020b7104588f06413020d550488859d4a676172d060985b3384a3090f06f6bc1051322e760ee28c27dc1c1e1fed0f89a690398a30a6d043a823b416dae76143a09fa3c121da451840085fc5df221681042883144149e0e0106808253d0f22d0517bb085a3ba0a30a195fc88312c14b6249306e78307516c1bf9184658272d3a22d690f7c8c203daf220c0ee7c8c30f4d9aec6e105f49f35baf231ff75bb0b0c44b4169e91568861e46196e08f7057b87c3c3ffe0b0f068787dddd32208b74cc882ed4a47e0a8f0fc58323defc217f70407b564419ee5c6f0fa2a3d841b1a5cef276f9a29bab230b6d04768243d0b2217456cc8616461b1a174543a097a3bb3230a1973b066646191ef610f4c8c29b52a221e8b78c8626461b1a7e8ef8c8c30cc3fee523f040787c3c181e08f74f4887ffd86229311069767a462f0a0d0f0b8782bdc568e0a19045ba5a43ad2308e13afa65a46191e17f70407b0d8414daed115d8887a0dd2420a5b04ad8356c16b60c4b06a582d2c3e9609cb04b585bac2e760a2b049d839ac2e9621511f31a9245c922590d737085fb5b6220e0ef248ea2457121a49184228fc742e3e17ed7d886e24613eee6e12177821854121a8918722b9b842fda09ed50488383c121e08611cac682463feeed115d888296c1ab60c4b05a5825ac1cd62b470bf6ba4847cc60e0f06fbb4c4413eebd11043197ebbf623d311044f6ec464926ed10ed88fac45f4820814f588c25941766692d0f52829cc2dc65132e988c2b44450993118f87a5d84143a2b46e188c33dc143a080f4bb06f446192acfe116006744614da9760f688c5e15f421ad11861e82a3c183ad5110f9ea5d83aa23080f5bb06544772220bb5047b87ddc568e0c8f7bf06e4463ffeb1110f5b85edc2cee09770fdbb5d842eedb1118fffaf844131e0a4f046782b3c129ed76106e76f8462deeb611040787c3c151e9761060e8ad1bec23080f51b06d8463ffe1f3f046f832fc2e7e0d4f0b5fbf783f4231e8b291f953ccff262b47450885afdefc18a1186478203d86c209ed0bf68243c2fee0e0f23e79473cf0a679cf05ed87f6c18960d4b0635833ac3dd6c34106fb821148e9658cf174487fc42f6658cf04dd8281c114e083716008228c3dee0ba50b4a87b150fc2081504fb83894144a0d73058487fcc1c920da4e7f0c20dd76c20c36fbf0ef78411be0cbf0b9f87abc3f6e17d97ef061f8615a20be30b5982f6c2fb60c3b06258392c3e960c6b06b587f2c1b7217b906788f98c3e625432fef0edb8586c1) (ReplayFast.packedGroup 1 0x17ee17d90b7b87c3c191e08f70fff82c3c196e0d0f057b8223c116e170f0bfba9144176a1f775da887fdd0f22523f0fc18af4c101e0a8f0fc5833dc1852))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = pos 8 ||| neg 22 ||| neg 32 ||| neg 39 ||| pos 45 ||| neg 55 ||| neg 56 ||| pos 72 ||| neg 84 ||| neg 96 ||| pos 103 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 8 ||| neg 22 ||| neg 32 ||| neg 39 ||| pos 45 ||| neg 55 ||| neg 56 ||| pos 72 ||| neg 84 ||| neg 96 ||| pos 103) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed33Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 8 ||| neg 22 ||| neg 32 ||| neg 39 ||| pos 45 ||| neg 55 ||| neg 56 ||| pos 72 ||| neg 84 ||| neg 96 ||| pos 103)) (b8 : f 8 = false) (b22 : f 22 = true) (b32 : f 32 = true) (b39 : f 39 = true) (b45 : f 45 = false) (b55 : f 55 = true) (b56 : f 56 = true) (b72 : f 72 = false) (b84 : f 84 = true) (b96 : f 96 = true) (b103 : f 103 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [16, 45, 65, 79, 90, 111, 113, 144, 169, 193, 206] := by
    by_contra hno
    have : (pos 8 ||| neg 22 ||| neg 32 ||| neg 39 ||| pos 45 ||| neg 55 ||| neg 56 ||| pos 72 ||| neg 84 ||| neg 96 ||| pos 103).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 16 : Nat) ||| 2 ^ 45 ||| 2 ^ 65 ||| 2 ^ 79 ||| 2 ^ 90 ||| 2 ^ 111 ||| 2 ^ 113 ||| 2 ^ 144 ||| 2 ^ 169 ||| 2 ^ 193 ||| 2 ^ 206).testBit k = false
      have h16 : (2 ^ 16 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h45 : (2 ^ 45 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h79 : (2 ^ 79 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h90 : (2 ^ 90 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h111 : (2 ^ 111 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h144 : (2 ^ 144 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h169 : (2 ^ 169 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h206 : (2 ^ 206 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h16, h45, h65, h79, h90, h111, h113, h144, h169, h193, h206]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 16/2=8 by decide, show 16%2=0 by decide] at ek; simp [b8] at ek
  · rw [show 45/2=22 by decide, show 45%2=1 by decide] at ek; simp [b22] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 111/2=55 by decide, show 111%2=1 by decide] at ek; simp [b55] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 144/2=72 by decide, show 144%2=0 by decide] at ek; simp [b72] at ek
  · rw [show 169/2=84 by decide, show 169%2=1 by decide] at ek; simp [b84] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 206/2=103 by decide, show 206%2=0 by decide] at ek; simp [b103] at ek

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
  have b8 : CertH5.Sinz.extAssign p w 8 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (7, true, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b22 : CertH5.Sinz.extAssign p w 22 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (22 : Nat) = CertH5.slot 21 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (21, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 21 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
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
  have b55 : CertH5.Sinz.extAssign p w 55 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (55 : Nat) = CertH5.slot 54 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (54, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 54 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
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
  have b84 : CertH5.Sinz.extAssign p w 84 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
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
  exact Packed33Bank.L0Data.block (CertH5.Sinz.extAssign p w) result b8 b22 b32 b39 b45 b55 b56 b72 b84 b96 b103


namespace Packed33Bank.L1Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed33Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0xcac04ad0456802b07cb437fb0796039686cb41658065a1d2dc17f81a5a03fd02960c96824b61dfc012d0f16838b018b7868b028b4045a1c2c0c2d0216c1058005a1fcd07e603e6e1bcc0bcd01e68773037340b9b04e600e687b341d980d9be1acc0acd06fe80b307334199b02660466803340bf83e9a0f4dc0e98169a034d0ea606a681536194c094d00a68793067f7827f039340c9a1a4c01fd0526c0498389a0c4d02260426e004c1f8d07c681e307bf4371b05c60ec6836340b181dfbf0cc604c6806340df83d1a0e8d81a306a34151a028c1afd057ee0c8c048d044680bf002343e1b0e7e078681c343618161bc06183a1a0cfd0286027e863f6190c08fd04868043078370706030686834041801fa1c0d8303010343efa0f7c080df00060ffa83fd40fe837ea0bf580fd077d41bea077c19f504fae01f41ef5077a81bd06bd415eb017a0e7a86df419e809ebc11e801ea1f7507ba03ba86dd60b7403750eba835d015d70cba04ba805d43ce81cea0675869d029d404ea1c740c75fc08e810ea00750fda05be83ed607b41bb505da80ed076d41b6b816d00df4336a09b41d7d00dac3d681d6a06b50d5a055af015a0e5a832d40968116a00b587cd03cd40e6a1b340b35c06683a6a0d35029a0c9a824d601341e35071a818d068d7c1468046a1c35061a06be810d6083400350fea83f501f5437ab82f500f543baa0dd405d50ceac13a803aa1ed5076a036af0d6a056a80b5439a80afa0cd581350235401aa1f540f55c0ea836aa0b5501aa0eaa835560554195504aa805507957e0e5406550d2a865f0295404ab0e2a062a8115410a800aa1f95c1f280f2a1b9505ca01ca876560d9405950cca82650065787a503a5412fa06941a95054ac0528392a0c95024a044ae00941f15078a81c506c54162b018a0e8a834540a28322be017c0915008a8785038540c2b0d0a050a808543828182b8105079f4102a00141fe507f2c0fc837ca0be501f20ef2f06f202f2867941cf813ca01e587b903b940dca1ae40ae5c05c839ca0ce502720472819f600e41a7d0fb283d901d97f86d902d9406ca1d640d6502b2c32c814fa027d0e3e063e8259700b20f32839940cc834ca0a6580990719418ca04640865e00641fa507d281e906e94174b01d20ed2811f410f800fb836901694334a09a401a50f52c3f781d4a06a50d5207def82a900a94394a0ca404a50452c01483e4a07bd07920dde81c970d92059280c941778077a1dbd834901494324a09240125e0dbc1e250712818906894144b02de0112870941848337b826f01094104a00241fc507e2c0f88378a0bc500de01e2fc3d781d7a06bd0d5e0ee28371619c409c500e287b103b140d8b82af06b14158a02c402bd0e5ec1978398a0cc502620462f00620fa283d140e88368a0b4580d1075141a8a04bc08bdc01780a8a19450f9e079e825160144073d0f2286cf02cf7c1c880c8a1a45019e0522809161c440c4502228211001170fc207c281e143708170a03858761036140b0a19840985e01841e850742874f034f40a7b05420c9e872141908090b8221002143e0a0f0407050d82c1278160a03050e820682fe0504190504828041078141c0b009e0f1e838f40c08340a0a05c0408380a0c050202031e8201600041ff907fc81fe06fe782fe00fe4347a1df80df902fcc33f013f201f90f7c077ce06f81af9057c80be073e419f3027c0c7c823e401f0147be023c1f790e1e83de030f4087b03bc0dbc82de406f03af20d79c0af032f2097900bc0f3c820f60e7806790d3c829e009e7871e031e408f2087800790fdcc1f700f720bb901dc0edce0db805b90cdc826e000f403730f5c075c81ae435701573f015c0e5c87f741fb80fba1bdd82f700f7419721ddc0ddd039ce1b380b39019c874e018e43473051c011c870e418700873c107000721fd907ec03ec86f6605dc19dd04ee80f60776706ec02ec8676413b003b21ed9807703b640db21ad80ad9f016c0e6c8336409b011b200d987d603d640eb21b580b59c06b03ab20d5902ac0cac825661edc0edd00ac87960296781b70096438b20c580459042cc00b03f320f9903cc0dcce0b9803990ecc836601664333304cc00cc87a6435b815bbfe02dc1cdd074c81a606a641533066e014c87264093009ba0899c11b801ba1f5d07ae03ae802661f180f19038c86c606d7782c600c643a320d1805190c8cc123002321e19070c05aee035c06190eae86860286404330e0c060c8106410300033e1fe80fe903f486fa02fa41abb01f40ef4837a40bd033d209e9c03d03dd2055d0774037486ba6195c0ae90174873a025778057033a409d208e81e5d072ec0cb83ed21a5d07b403b4e1b680b6901b4875a035a414bb02b40cb4825a402d03cd3f07340334869a404b814d20269871a031a408d208681c5d0034e0c5c1fa9022e821703ea400bb0fce07ce81ea437501753c07503b520da902d40cd4826a601a81ea9075481aa01e770d54055480aa43950195204a986e702e74115200a81f29f079401ce81ca4365016520329874a034a40a521d9c0d9d02cee199c192904ce806707a741d3b07140314868a414500453c3850185204290414001487f260fc8069d03e486f206a77054e014e87274179007921dc9837201724339209c80c9dfc03903d920ec9024e036486b260ac8089d0164873203324013b87c70132411920f1c071d0d8ec01903e920f4903a40da4f05a401a4875241a90163a054980c706524129201481e49c1c900c921d1d0d240524809260d1c1c490624811202127c00903f120f8903c40dc482e260388051d0c8e8762036240b138662026240312091c011d0f44c1d100d121a8905440144f0e44064481224111001121f0983c201c243c3a1b080b09c1c380612061d0684028486426090801090f04838201827e1a080a09010487020302408130404000487fc41fe00fe21bf1c17e007e21df106f802f8867c609f001f10f7883bc01bc786bc02bc405e21cf00cf10278c11e001e21f7107b803b8e1b700b7101b8875c035c40ae30cb804b8805c43ce01ce3e06701a710538809c071c418e302380d0e821c400e03f6383ec01ec4143a1bb00bb101d8c3b601b6205b10cd804d8f00d80f5883ac404380d621ab182ac00ac439620cb004b1c116001621f310e0e079883076041c0731040e86cc02cc7f80cc074c41a62053019310498c3c60003a0e3103180d18828c701180e18830c4086010621fed800c07f441fa207d01bd1e0bd003d10ee883fb037440ba30ce804e8807443da01da381b406b4415a202d01cd103f6c37d817da03ed0ef606f6f817b067b419a204d008d10068c3ea01ea207510da805a880d470ea806a8827b403d83dda0eed81bb0154432a209500151e1e500e51032886940294435db057601288714408a005db8214001443f220f9007910dc8c172007221d9106c802c8fc3320132201910f480e76833b60e9006910d4882a400a4409db823b003b43eda1c900c910248c112001221f1107880388f0d88058883db406203a22076d86db02db41a2205101911c06d8122201110f080eb6835b60e1006110d08828400847c38200ada0c1102080408800461fe00fe103f086f802f8701f00cb6825b402d83cda1de1839b019b434da0de005e1e19e009e100f087b803b840dc30d70057080b8439c019c381380238401c20a6c1f6107b0c0ec036c20b6101b00136fe1d600d610e3681580658412c300b00f30839840cc034c20a61c04c038c20c6d063002308218600601fa107d081e8011b786e802e8407421da00da102d0c334010da006d04d000d0e1fac1ea1075081a806a84154301500e508328409401f5be08a000a10f9081eb03c840e430d90059080c843a401a420521c3240124201210f100710818861a200a21011087080308781080208400421fc01bad05d6c07583b5a0fc106d603e0e1bc00bc101e08770037040b830ce004e0816b403803d83f0760036086b04158005821cc1833001304118200c01f4107a0e19ac09ad03a086d002d0406830ea006a08150432801283c02803c820e4103200d208290602401c41062081100210700d6002087e041f003d5a0ead81e006e04170203801d81f06c002c086604130003021e8183a001a04350206ac0a81c050039020c8102400440802061f000f01038086c002c0780c007404355a0d0005010c80c120002021e0107000300e1a000a010100870002ab4055b06000200872b410000003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1ecb0af587d62745315f10b3282b942c121f090a854b0a6479234298b3e87dcc3ce6097305218234c14721deb05f582b2c3d9637090abd8c4c247931f73043d829ec159615cb0ef5825ec1376163904f1879946d930c630af949b262b1615f29d64c7dcc199609cb05658572c10f637090ebd894c271932eb10a784a3266e622ab11064c82c439e13f498fb98332c3b56097b0a7d882c455620af11298857c43ee60c7b053d859ec3d9615cb05e582e6c1336165b12d885824129215490a8a8242c689315f304698562a709309490a8a4a1262b0216310b04481265f1209e29fc4c2b2c12f52f898fb985aec13760acb0ae5825ec14f615f30469879ca6b131e490b1c496262b02093114c4c55442c1131898400859f4140609030a81892245fa2288913848560416421ef51f688296a49130ccb1c44c2b2c6e1128899b8482b2c3b5620b110e8873c26e1316bb04f149c266c1221091e8482b2c10b63fd09e84c57c43b5620b10b04825242a2a36b104cd48426179215511704c874415e136098bf28a8243d9a17e29504c20042d761ebb04dd82b2c3d9615cb0b75857ac3d56085905788550411b137f18400857c42cfa1f73057e824ec3a76173b05658572c3f960aab0b4d8766c10b61dbb043d85eac2f96097310588bf4439e20af112d885824129216310a8a856042c161d790fa88564a4ee31e6516b84edc63c721cd30ff44cdc663a2167c91b8c224c192614d096b8c59f42c721deb05f582b2c3d9616bb043d854ec73a1367184b98280c15f93a718b3e87dcc14060b131a38857ca58e314d30ac54d1c63cca09e30b1c85aec15961dea9038c572c13763ab097d8c55ec2be537b18b3e876ac2f560acb0ae585aec10f61d3b1ce84d6c63ab2163892d8c20042aa20b510ac08575416421ef49758caac4426136b18ae58296c7fa13ab18f6682f8a55631f73055587aac2b560acb0ae587f2c12f609bb0f3d8d4c2416315f105e4877242c1137318fb9876ac3f560acb0fe585aec10f6177b1a98c278c4a631e7304b98234c62630c0b0af9484c62cfa0aab1728859f42b5621d10fe58280c3cf609729e18c57c43ee617090f84854543cca15f30589898427fa31ecd0afa4bf4610020c610f308560277a3167d066585f2c15961fcb0b5d821ec2e7639d184b98a74615fa31d185018278a43a31eab1f68c572c5da309bb04f14db46162615f29368c572c3a753ad185658572c12f622d184dd8b28279a31e7d0b418c34269a309ab05e58596a71a30afd0449825ca61a309830645483462b320b39056c831626ea30acb06658560276a3156904b485e9266a31e7d0fcc82d0c2b312d5184008272c29d635210ac04a5462dba168898a8c2ae42c1d2151849d82bf27ca33d810acc4b94615fa36518565824ea4ca31e650af94e94613c62a519388829ea64a30ad3057e489462e2609729e28c543414992c5185e5873aa68a33051063d491461596087a9c28c21ec15960b1a9828c7b2c13b52051856182e627f231e6306454be462ff61547048449e462ff60c469dc8c79f42a860943052548e4611e61e4705a3827ec140e0b6704ab85adc2f2a0a7d063e830f4642126918ef887b2444221795061e8539c14fa0a070bab4924613ea389184dd8572c14b53091857e85e8c2fc53f118b4c85f8c29d627118ae5826ea76232f8104844ac463be208f30aa387d9c3aae0cb717f08242418fa1ec90f5e85e5411161ff29b08c7d9c2f29261185d18542a74231795047287fca64230c4b0ff9488463be208f30f5e87b243fe617950f9b8c04613f60b669008c5fec3aad3fe18f5e87fca5fc31d57065b8b00414f93be18f3e8535c3a6e1dfd1ef0c75cc2a8617729af0c232c18021e7d053e8255c2aae1d5704fd877ec2ff61f57054b874dc2ee61d730aa1877f43caa155505d64a3862be2088906448542a7ec308650aa282a126ec31f7317a08e8842fc52b618f6582fac187123618e9d8f5862b961d7a96b0c77c411e61e47066387cdc694131618f9b8858613f609569f30c79f411e617170fab87cdc185a1dfd166087fcc3f2617730fee82eb450c315370efd82a5a40c30c0104ab8850413f608e105708c4825743167d0fb98332c53422a2096d0c59f43ee61dab1c108a68615960aa31c40486863cfa1703054185dca6d431e65061c49a862f361f9b056587b2c2d76157b1650cbd04424134a1848487fcc714315b10a7282722614308011a00857c27e4315cb04e54bc8610021fff0faa87d0413ba16889990c5c341219232184328751411092d21848687d326a431f69054c494863bf615569c90c77ec3b4d292184fd8c4863df608409090c59f43ee615e305f182a8c7443094b0af94a8863ee60ccb04e582b2c2b9616bb0ebd89f0270431f730ed587eac15961fcb0b5d85dec4f832f410af98252c17c533c196608766247831df10414828a4121135c18f238551c13f617fb049b8535c7d832cc10bb94bb063f0e0c4704fd85fec3e6e1d571160cb00418f93cc18fc9877f259831e7d0b918548c3bf938c18af887dcc181215f29060c252c174617e297a0c792c17c537418f3e8255c3aae09fb0bfd87d5c3a6e1dfd0a9185dca4a831ef104f882ec4628309d10420485063cfa09570eab827ec2ff61efb0fab8311c144e1dfd04f88548c7b0217989c20c7b2c3d752841856585aec40830a630af14fe063d22158097c0c27ec3c8d3781857e89e062b023b818b9d87f2c2f9533818565821ec3ce53d818600879f42a320b430420877043f3131818ac4829f243031d230bcc4fa0613f617fb0f7d8311c7503084105d887bc265030c0105fd8311c10821db10f784920613f61efa9c40c5aec2bc5288186628288c2d3120818f92879142a292f01860082fec188e1ef104f8876c446031ed104204f4063be208270b13827ec100e1e4705238242413621ef09700c79943c71360186318329439b13a018f0c8210254031fa30e6c4c80610ca16e50bdc85de25803300104794d0062b02160904e58572c2f55300185a587d2c3fe5) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x21551172855042e8220b58e6c8278c5e6b38410af54dcd6100215f10b3e82b94194a3d291024892242c1236990f24878c4126215810f2c87d047e320afd04f18b5a4127532358fd18756458693c358ebc825ca586b15f10b3e87dcc43ca3ed50565876ac3bd6093b0a7d8582415fa16650f248552418c61e390af98290c2b1539d596aa8cb5443ca3d551f6ac7dcc2d36087b0a8a825cc3cca3130996ac20042cfa1f7304858d55415961dbb043d825cc3af20a030ac987d4446aa3ac91a14824842b0123559a2a8ac927aab0acb1aaa4b556711235558af8876ac3bd616090b328d62242ab0973043d831ec14f60acb0f658572c3b5608fb04cd8e8a42a2934558400859f43ee617010f808e654154616f304f185aec13760acb0ae585eec3d560a7b0e788daa43ce539958400859f415fa2eb1049d854ec39e20acb0f65874843a6215310490821ec17d61fbb170089aa2512b08010b3e8ef9410aa2c150400857c42cfa1f73064082f842fc216f70bf882bf45d622771049d874ec15e20acb0ae582cac10f61d7b04b9857cc3a5a2a64960ac303c5649341595f285f8a482b1f7304b9821ec18f62015856587b2c12f608fb13f2c542c2be53be586078e39257cb36290f5d4cf962b4e1da704fd877ec3c8e1f370bb388f045c5131e5864587fca43cb15f104bd85dec15961fcb0b4d87eac628932e58b328582245cb1f730b898582c3e2623450a684e396100215f10b3e87dcc5db23265054082f842fc216f70bf882bf45d622771049d874ec15e20acb0ae582cac10f61d7b04b9857cc2e262a658f898534264cb08010af8859f4564a0c55149287bd410b60c5b052d8596c3cb60acb0f658572c17961fcb0ed582dac3bd617bb05dd8266c137609ab0b3d82bac39e20af10f39825cc7e4a16090b32878c412621e490a8a830cc76e230a584f182d642d313f258fb982d443aa215931d92c302c13c52b258400859f43ee6158106658ef4415960aa31b844a4961002167d0fb987ffc3f2a0c55052a85ddc3e9e0a5f05ef87f7c107e0c3f0b1f82b7c42f22ff90e898f314438a22390565825ec2be61e6516e28f716114a151496e2c7a6c13361ecb0ae582eec3d562c3890e2c7dcc181617130aef831745c12095114ec85b343dbd3cc58af887dcc7c8a17130b0587c4c468a14d1057882aac3d560acb0ae5876ac1336314491a2c57c41656172b056587b2c3b561e9b18a2c58242cca15149f22c57c43ee628450af9825ec2ef60acb0fe582aac10f61fab0e78896e43ce528458f32857c43ee63f05056582aac11d6169b0b5d821ec39e2151504f1879cc2d161cd30a6982d643ab2169919428572c2f5617eb1542c80142c1132858af8832ac3ed616b10ff48792418721feb0fe58536c39993f058af8876ac16d61deb0b048b814595209e31444826ec3c921e310ae58b8042c721fe90a758cce25c0b15f1100285454133615cb0f55853ac14f61cf10f398792476e216390aac85a62400b1d5904c8858e25ff315f104b9821ec18f60a7b0f3d8d5a415961ecb0ae587f2c12a21f2b0ed5877ac12f608fb04cd826ec2b561cf11c7c858242cca1e490a8a8d6c413c538f98af887dcc17e20b510b8487c242bbe1515062e8799410ca15f30b588542c14da08630f6f877542fba341890bcc7dcc68f20973043d829ec74f30acb0ae5825ec137617e317a08db2268f315f10fb98744c7072233918dc82b2c155616bb043d873c45e821e730af985dec3f961fab12dcc58243c620931188c4c6e62be21f730ed582dac3bd6097b0b04857cc2cca2f4104dd856ec2b960bcb0f55853ac14f6159b0e78879cc2a2a1e491db8858e466731e590b4c48ce62be21f73111c82b2c12f615f30f328bd04137615bb0ae582f2c3d56159b05788c8e62e121514911cc2aac3b762c39857882d443aa215929c1cc7dcc2e260a0b06058577c2fc60c5d0f5d826ec3d9615cb0bad87aac3d1a0af10f6f8254453b31dd50bee88fa243b3151505e58566a5db30acd0fdb82c3c75b3080115d08560265b3167d04be855f43afa0b7d0bbe8f9a442623bd10e7882bc468b208010af8874043a6215311b4c85c2474b20973043d831ec14f60acb0f658572c12f608fb04cd8f0c274b3167d05898280c4bd22ca9188c879ca68b308010af88560417c217e10bf889dc47b320c9304498e9c429a2097b056582caa7b331f7304b9821ec14f60acb0ae5825ec137615f305d18278a6d3308010e80858c479d12a998bfd8551c478122998f7d82fec13f617fb04ab832dc458128998649876a463d120999fc4857ca7e333a190589897a43ce6311904f185aec13760acb0ae582dac3bd614eb0b4c8edc262331f730af9830cc2af61ecb0fdd498663a46160c9d0cc200412e631e90f3d85d043f9638e89a0ccffa447822fe10bfd87c5c2d2e33e89ff4c791c2a8e09fb0bfd8325c3e2e33e9861685eb247d30c6d10d48325c5f0223c092f4c29ec2b9609bb19b84c7a612e60b03063d87b2c3e7536e98af887dcc1012166504c88edc42be53ce98af88dec42c1134e98afa8e2442fc538e98ad582bc251d31ecb0bad4c3a62fa209089074c2cac10f6237104b94dda63ffe14d10aee87c942a1533699a148b5c246d323610af94f5a63bd6163896b4c2b2c2d753569843d879ec15961fcb0ed5856ac68d13e698400857c42d020851062883024139e0bcf1c644f1a66e622ab11a34c82c415e12469843d829ec159615cb1fa48bb427f53167d04818580c4f5309731dd4ca9442fc52ba98ecd821ec2baa1d2d04b94b6a63ce61e43043d82b2c117529a98afd877ec170d21a997f0831b42ff616969b54c54c4755126a98619879ca75531d3106194aaa615960aaa9954c7d442ea215929e54c548418712ca98f328278c2d7615bb056582f2c41531dab0acd8bca6416215149b94c22942c112729848485e5460221e469994c7c4c2be523298a86831327a5338890ed54b4a613c62a5104b9494a63c6216089c94c57c417561d6b0b04875443f512e29960085e526c53) (ReplayFast.packedGroup 6 0x1ff31251c58f475f938a38ec282fe251471df10f3e823cc55fa30c3051e82e242c7a083d0ac4876f465862bfd186e85fec3ece0cb70bdb85e543fe60a4b1c11827c43f0e164704fd8281c3eae17370efe8ee4416e538238600879f453861dfd0fab8735c13f60a070b038739c126e0c0705b982104133208a30f1a87f0253871e7d1dc887d0c16e6093704fd85c5c3d2e2fbd180e4cb0e18021e7d0b9487ca45a3a3b6d0b388a1f42b4d30c38507830043cfa08f31821824dc2a6e1d370b9b827ec3bf617fb050387bec3eae1f370fa38769c3aae16470420877f43f7a1dd10a99827c43f1209c1040285e4c3fe60abd11ee4c10e18021e7d04798a7f42f260c5315fe82dcc4a0617fb04638745c3aae0cb70fde87fcc157a3c830efe8735c140e0c0704208228c5a0532839f90875ea45072d690ed54f20e18021e7d049182d0c5a0608410f7d857ec13f61dfb0fc382e1c3f4e1f85052285be413e20c709681c238c3ba22bbc9281c30043cfa08f305fd85e1c10ce1f170acb8535c5e0208410416877f43ba2092305a18750c148a0c7105f682af43fe61f3704fd85d1c2a2e3bbc95fec79f411e61e330a998b7f63fe61dfd065b85fec29ad29fd9df0875cc2ff61e330e998595c3aae3afd8ade87ef255fb1e7d0b7e87bf410a628fd0eb9878cc573a337c947ec3004126e153704fd877ec3df61da70420877445279337d8600879f411e6177310d08320c64fa08410ee8820142b4e0ba704fd85fec3e6e15b718f24c9f611e61efb05fd827ec2ff61eb7065b8c79250fb09fb0bd38bdb43a661f8497dec20f43b7a27bd841682fb2777b08e315dec7e243a221dcc91dec5e1c10ce17850fc2874cc18e139bd8600877c43cfa32bd0b9487ca45cda2d1d0536859c471d932bd8b878d2f2457b3aad17f04f2f610460afc965ec270c16e534bd8600877c454ba1e3317ae828f41712083d0ac48c4f410a61d731eb6854dc13f61dfb0f7d8769c727b0841149ec55a41009313d8600879f461ba17fb0fb38755c2f2a0c7d055e8c77447ba09f10fc38211c2c8e09fb0efd8281c3df617a70f0382b9c2e6e0841110e875ca47bb1523048c82dcc126e09fb0ec385e9c503931dd8f3e877f43eae08d704fd877ec3f0e093705c387e9c13e20b73063887a64148938dd8b18873c251bb16cd04474c3763cfa14d7188e877f25ebb1e7d17f0829f42ff609570bc38219c29ae1d371780827ec3ae60b730edb8214c3bfa0b431dc882914157a0c70952ec23cc6d3a2b9d17f0829f47e3a17fb04ab8555c10a61d3704fd877ec43421f3704db8c792573b1e7d0479858f43fe61f37065b827ec2ff615a7049b8535c3bfa085314f64da763be21e7d047985bf42a663f1d051e82e242c7a083d0ac487fcc623a209d8bfd832da7e3b08f317f0829f42ff609571df0827ec2f263d1d8f9b87fca5a3b0c2f0568827c476da392104234c47618021e7d05fd8241c10ce16e70e9b8ef841082221d85b982d0c12461f850f1a82be43f81281d863882912603b1e7d04798761c2f4e1f370edb831c4148a1ff304618292a7bdb1e330ff94b7b6139615809af6c77ac12f62e010af94a7b618021df10f3e823cc2c7a15890402855a4190608410ab982fec3c6617fb065b87fca71db2f6d04fd8569c12ae31811db64bdb63b0e17a7063885e1276db0c010f3e82ca43e521df89eb6c77c43cfa15a704ab824dc14fa17730ac48320c10092e6d8600877c43cfa0b290b9487ca43cde1d330fc285e9c10ce09fb0bfd8569c5fc215890efc4beb63ee61e4b1d1049eb6159614fa9dd6c273414c60b551a7448eb62e7a1f489ed6c58c42b012dad85a882bc26b5b15f51a6882bc2735b0bcb04d54a6b63a621f511850486b618320b389f56c22d42b012ead8fc5856f26d5b1f490565829aa755b17fb0ff34aab62cc2086115928eb242b012cad84798791c168e09fb050382d9c12ae16b70bca831f4134a3b2d855e87fca565b09f10f7882b444b993d2d853185f8a5a5b1ecd0b9a8d8b417c5392d847985dcc16e60b0b1f16c2e2c3fe52e2d8b44858226c5b16bb05658256c3eb62d209916cd8042be5222d853d879ca785b0a070e6b4b0b612f61cd90565827aa705b1df90bfc859a42aa5202d8600857ec3b4e084104e087b043bf12bcd8b298598c191523cd8bca85d943fe52dcd844982bf26b9b163d0ff949736136209089ce6c2c0c3e761ecb0f5d8278a7d9b1f8704fd85e9a6d9b0c011e8087bc42b321f8705348a482799b2ec10f784b3365e9a08009a66c20042cfa1f730ef5824ec15fa1ea317a6cf2a42c71374d8b3e87dcc154609e295a6c73342d9a090c91a6c74b413a93d4d84d485a625a9b16990ae5853aa4a9b33510efe4e5363cf61fcb0ad54c536107a090890a6c92442fc53e4d855582bc25c9b1f9919a887c8c3bf93a4d85b2821c41391324d8400857c4581a09e51b068ce3415020be10bf085bdc7ad20acb043d8cda24f1b0a7d18b087fca571b1d230efe4ce3641621dab0bd587eac159615cb0fe585aec10f61d3b0bbd879cc12e633710b3e87dcc13c60aa30605857cc11a60b0f057e4e2362d7a09089446c77c411e60b650bb2824243fe60b47050385ada561b17a70fd38219c13f61dfb0bfd8569c116e2fe104028b004107a089515884d8361002167d0494854a414ee20b115b082eaa581b08010b3e8ffd4120217010bbe853f451293ff58b3e87dcc5aea28f5137a8f9d43d46157d0fbe8278c46aa16bb04dd82b2c2b961eab0e7882bc42aa23554937ac20042be20be10bf085bdc2c021d01196c8a25474a23428947ac20042be2167d0fb982a8c7cea0be10bf0858043a0232d916148a2525aeb08010b3e821542a021f0105be823f471c93e758400857c45d621cf1057889ad42aa21d51058485c2465b223551d64856043a420b2116d48234c4b6a2bb505658b6d2576b1f73043d825cc1816223896dac7dcc12f636c892dac278c3d7609bb0f658572c3ad62d510fd4882d24d6b08010fb98e754646a373510f28b2a42be6))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1ee90fe589eac2e7638329d3dc30043be208f3042087bec17f61ffb0603827ec2ff6080705038569c12ae09370aa3832dc134e1cd714b98242410f21f0f0a848798418c22fd111698c284199609cb04e687dd43b921e3105658572c12560aab04f5875ec122208f104a8877e42ff208a90bc987fcc15161f7304c78c8b27a770c010ef88856c3f6e0c0f0bfb8763c121e226b05878543c10ca32db0aa28283c10821efb05fd8301c13f617fb05038255c126e1547065b8735c52e609090f87854245982098f11ad8287414ba0b9d188d8323c151e1f511fe982cc455c62b331554853c265b70c0104078757471b60a0f04204936e3b5616089c6dc77c43df60bfb04fd85fec3f0e154717f0827c456b7158904844cd6e725a0c7c91adc7bec17f6229904fd85fec126e0cb71c968bf8242b70c010ef882e041882369b0ad38769c13f61dfb0f2387d5c3e6e08470aab854dc12122a7314b987edc181e17f70ec78243c44d60b0f0f87821942a1e080f0aa28c46c5116083d064787c746fd5369b970d8543c3f6e0c0f0bfb8763c121e226b05878219476d615450ef88c46c5116294b06478dfac3e3a1f0f04478228c147a17d50484878343c8e09fb05f34c46e143a0a5d1bf58323a5c37324b14458537452960c8f1fb587edc181e17f70ec78243c44d6086505878543c76d615451bf5c200467d629eb11758deaa67d708010a98878c42b0230a1066582f2479e529eb947582b2c155620c905d585eac3d9615cb0b8d8286c41d522eb86658272c159615cb055585eac419128eb840d82c6c41d70bb904424fdae2a1e396b1db54ddae12120abd1ae64edae101e1ed11539829a43bf21f87043c827ec2d4d396b848e87c743e321f0f0fdb8303c2fee1d8f04878551478d6226b99f18583a78d70801048782c3c131e08651ad58228c56560a6313d58deae2dd2158093d5c332c13960acb0ae585aec3af62fad04f14d6ae138608010b3e8acac16d216e904218560419961dcb056582f2c3db60abb0b6d8788c15aa1ffd0fe6829a4173208ad04138254413f61df90b53821e256571df104c7829a447961531131587a14110a1f530edc82dcc3bf209370ee88ec424c570b1b191582b2c2d35322b8af887dcc2e361f1b0f658572c1756157b0bf5882c45f5a15150452832942c1215f305488b802479708010ac08332c2d9609cb0ee582b2c3d9615cb05e585a6c2e3617ab0ebd8586c41622fad05dc85454110a08a50f188c282519717cb0ac04c32e1002153b059d85cec3d960bcb0fe585c6c2c3617cb1aa54f52e5b66080096a5c78442c11354b8ac082ee42a62088494a5c77c43fa20c53041e82014121215690aa385fec77c1324b850e8757412ba0a5d05ce8203c72161f0f0fdb82734191e0c0f0a878f22c2fee080105aa857d410b6165b056582f2c19961dab04d585604651620c9060a855143ee20b511b694ca2e3a62153104cf4f22e107e0a3f0aef82b7c139a3aa29445c77c45fc20a7d0bfd8255c2aae1ea704fd877ec10f21e470fa3880b412121dd10fc44e42e12ba0a5d05ce87c3c3f6e150f048782c3c131e1d8f0bfb8303c191e0a8f0aa28ebcc55c5380b8600877c4180a3fb304848791c128e154705a3827ec3bf617fb05038209c2b4e09370fd382fec29ae16b711398adcc108136f385558d94475653af39fe98abce179232f3849d8ff4c79e70acb05a88f93269e717210ac0493ce11e61ff30a9e878cc18a60a5d0eb94bdce15e239ad0e7549dce3a3a1f1d0fdf4adce3cfa2cc1053482e6412321dfd04298e28c2ae529738f3e8257414fa0c7d1c968d9ce12460b230efe4e9ce10a61dfc9539c75743da209f09139c30043cfa08f3059485ca43e520bf90fc285e4c7bd93fb38a848c68c7f460a1d0eae8257414ba0b9d17998a0ca5b670ccb1a66856024b6715f11d598bf8c63671dab0bd582b2c2b9608eb04e58d2ca75670aab04d582b2c17960ccb0e758d2ce153208010b3e823a46a420afd1ea6856025e671ecd0f874dcce39e20af104988a6b2566715f10b3e87dcc3b56097b0a7d8582441622fad04988599439e21eab0ae58266c137615150652857cc3e7a158b04f18274c70671fa3057e4a0ce6da61f0e9819c59f417863cbc9fe9c57c412761d3b05658572c155617ab17f148f4e1002167d0430859842b023ad90be582f0c10463ed38fe585cec15f936d398698543c161e0c0f0ec788b4e3f6e080f04c785fdc41c62fd11469cee0455c530d3860785fdc3f6e355297a9c7dcc12761d3b05658572c2d761d7b17a08db246ec1355384078543c52a5395386548560252a708010b3e8ae4c122a20b10ed585eac3f560acb0ae587f2c10b616bb0e9d85dec3b1e379317c98215418aa0af497c9cf24c151d37938b3e87dcc15461de295c9c763c5b260a8e91c9c7d4429aa35ac96c9c2c3c2be220930b04876ac2f561fab05658572c3f96085b0b5d874ec2ef6098f1e49c59f455c62fad0afa827d42fc616031d714824e1002093104c78b04c15960aab042d873c43ee216e519f18323c2c1e3de30fa88ab8c3b86153b0b9d87b2c3f96166b05ed87eec2f963ce30ac04b04e1276097b15718323c7bc60a5b0ae588b427fc71e03057e4bf8e2c1220b10498873c277c71ceb15f1ce6b439e133e384dc8be8a47c70bdd06564f78e100215f504fa8fb8c29aa0ab513c04c78e3a62158090f1c53542b013ee38b3e857d413ea08d51d71c32d415f92ae38b3e87f0c3b860afc9e71c2ad415221f49057a87cf43c5a17d30fb64838e3cc20c61060782c3c2fee1fb71d6c4ad8e2be2093b0e9d85cec159615cb0fe582aac2f5617cb0b04882c45fa209310fb84998e2be22da10af185824416216bb0b3285cf4132209311b564a18e14d61f489831c5e4c191520638a86879327f470cb917d1c5e5416ce1f6704fd85fec3df61f57051383004434608411660829a43f3131a393518e6f243470c010f3e82ca42e5215989351c5c3c51453aa385aa8eeb42bea22a397d68fe2410b52ca38565876aa6947) (ReplayFast.packedGroup 6 0x1505047849abe3ee61dab0bd587eac159615cb0fe5821ec1436177b04b9879cc2f723f2f8f8989f9a5e5f167d0fb9873f4154616a30fbe85bcc173e0b1f17178c4bc2c2a3d2910584c4be605e1e050a82898ba5c5f0be50b3c8b4a24c5f222f0abc825cc645f2c2f053d488be11e21eab1617c572c133616b90a8a4e0be438e16bd114c4c0be3ffe1e73043d829ec159615cb0665854ac1636179b0fad858ec1376374d055c87b943d0a1e310a9882cc474ae0cbd0ac88cb3a559f16b915a74cb3e5fa21db50e664f33e3e820af09667c55442d120a4105784e33e2cfa1f730bd587eac2b961fcb0e9d85dec769f36d1057e4ad3e2be21f7315478fc3c29e6368f044f85fbc4f1e0acb0ed5824ec4162304f063d829ec3d9615cb048d8266c164a17790a8a8754412ca16089827c59f412e61e7306498234c15f9278f8b3e87dcc2d36087b04b9879cc19261e8b046982bf43a7615cb0bd5882c45d1f0b250a8a4da3e14ca1cd319c08805a551f374d05cf82c7c2d761ebb056587b2c696e091b0b92875442ef13f0f8400859f43ee622f705658332c3b560b1b049d825ec416215f31c7385fbc183e34b705528cfdc15fa16d30f3985a1418f60a7b0f3d854c43d9615cb0fe58560418d609bb0ad58554415e20a410b448782c13c533f78400857c416260ba304b98c7a4482a0c7b1fd4832342dba1f090f658d5a417362fd104a087b5245ef1f7305558786c2d3616bb043d825cc3ce62f7706058dc225eef15f10fb9857cc2af61d7b05bd85dec3d9615cb05e587f2c2e3608db050d874ec3ab61fab1058896dc2c1224770bf78b6dc2e4a1d5119008545248ef3dc50432881da50ef0c930b6982bf240ef15f112db858245b6e3db70a8a85c1411e21d510f074f6de6e6e1e0e96dbcb15c2e4a17ee92dbc57c42cfa2c47044f85fbc19260afd062182f8c164a15150ba48752456993cb78b1e8322a596f1cd30f394d2de2be21dab058d8b11c2c1130b7847987d9c196e2f37968b85e526e6f15f1057285c94402e16090565878c41556087b1e1a823c2726f1ff30a7285e52626f3b1105b3484de47ae1daa9f1bc5aec17c52e379a8b87dca6c6f1f7304858582c4f512a37845c82ce411860b629e1bc566c2a292c3785558aea415e124378ef888e4412121f6513488f49a7faf37d70fb94bf5e14b23bd69bebc77ac12f635669debc925c3cf92bd785318d05267af097b11ebcb5a417c53dd78aa1877f25baf1df10f3e823cc2d4a086913ab87d9411ca1d6504848791c2a8e0b4704fd85fec140e08270ad387a9c29ae16b719a8821e43fe61dfd0b2982fe24eaf1e7d0bca8cf9416ce1f6704fd85fec2d4e1f5705138566466a21f99060c877f410f21f0305fc4e95e2be2087b1ab482b2c3aa224da962bc7dcc2be6097b0abd8a15e15961ecb0b4d82a6c2aca15149bcbc79f43c8e09470aa3827ec3bf617fb04138329c3f4e1ea70a6b856643f720c69056c87e143bfa17430b9c4aa5e592e1e7c994bc58ac29d60c9905b04b25e144e14d717264925e10d239269c4bc292c3fe528978a69857ca612f08f30fc38311c13f617fb066387cdc3ece09c90bca87af45a2f1da50ff94d45e2d76087b0bf18302c12e53117860082b8411c20840970bc2b2c18c616bb0bf14e85e196e2a179ae68bf82642f1df10f7d82fec13f617fb05b38bf84502f17890bca4c05e7ece14ea900bc7dcc1636097b064289f9e39a615f29df3c77c411e6178905d28f79e765a1fbc96f3c59642f4935e784a882b443d5e1f451bb34c79e39a2084090f3c300411e6179d10e38210439a209f115e387e1c5d82163d04fd82af47a3938e78f8988d9c56ce09729073c296c7ecf15cb04dd82f8a6ecf0a9313b3c25cc29f22b67863d87b2c123523678fa287c4c3e4a1f789ab3cda842be52567860087bc413e21eb111804859e3be208f30664853943de21f870623827ec2ff61f370eab8d19e3fe624678fee87ef270cf206705f14a19e15260b25047c4819e13762ba70ae58534c445927a78af988d8415f92ba78fb985aec13760acb0ae5825ec14f622510af94a69e2e6a3a2698d3c5604104208409f53c7ac43b2209c89b53c79f4136208450bc282b0c116522a7843d8eb4414f52ca78ea287b4c3ce524a78e7c822a43f3128a78ba98ef82614f1f0f0a8e82a3a7e4f171d06474bc9e3be22b110bfd8311c3de20ac906648f49e18fa17951a93c5d5c140e14e69c93ccd443f32262704ec4849e199217949f13c79f43c1a32271313c5c0c3bf93a278e7a881c414b532278f3e830343a861e0c9613c74fc3c3a0b3e9213c77c43df60bfb04fd85fec3f0e09570aa3827c456b60a7c95e3c27c44f222fe091e3c30042aba09f10f78831f417820a7104f683032438f1df1047982fec453217fb055e8551c196e2fe11ae682422598f2aad04004d31e100209611f034e31e17720c849463c2cc43da61cf11ca6879ca5e8f1eb31c058e41a4e8f08790efc4ed1e3f0e0c470b23827ec2ff60a070fab87cdc3aae173714b94c51e14c614d890a3c2f9c3fce081704fd85fec100e1f570f9b8755c166e29729623c78c418ca08849223c30043be21e7d04848791c2a8e09fb0bfd87a1c2b4e0bfb042082ca43e523b6d05fc8314c106139878ed585eac159615cb0475874ec606616989343c75ec5f593a8785038735c5981328784138289c2c4e09fb0bfd8201c3e6e1d5717f082cdc66b53f078b3e8210c2fd13707856587e8c42a13b07962885a62560f1e7d060388d6c140e0b2304918941e39ae1dfc9c83cbe8c19723d3b0f8c8a81a7c0f0a610ac04b81e10020ccb1475828842b012a078fdb8303c2fee1d8f0487889ac161e150f05078219467f6080f196d8a9cc108e1dfb0ed38edaa67f708010fb9859c42a8a3a7b06208263c5af63b7b051085ba44c560c2104428a3ac17720acb060d8286c2d361ecb0ae582fac2f561d7b1700882c45f5a15f313bdc32942a293b7b84008560416c2237b866582b2c14552d7b8b3e831845fa222d311e585f2c11ea)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8f10f1882cc42c1215910fe68e67c3e5a09dd0b6687b8c111a1f4caaf0c59f415fa49e1055c87ae42c2a7f00a4f0c20043ee61f192e70882c4fe0216e91592821947cea09410a8a85904160608f105d1875643e0a15f313b88bd042a9a158aae70c20042be21f7305f085f843a023aff0bf489dc410ca324d0af9882043e4a0b710e7c5fd863f4608d8afb0c2ee415096f618400857c410a20a5115ff59d862d7269c10bfb90d82b6c30aab0ad582b2c3f964bc10f3d8b2da86c308013650995846e9a43c104dd858845a996561840092184b0c27c612f30882c42f5639870ae5858842cc22decaf30c2004ccc216210e908ef8c2d316661b53082b2c11d62cc714405a98610020ccb05b585604103216611ffa5f1861002167d05218eb2415d21e730ac0859ec2cc23b06ac30c25dc3d8a1e76a430c20042be2167d0fb987c4c192670013d008a2042c4216612e5085ee4854249a105218590c75921e730ac0821ec14f60be10ff082b2c2b961f5b04bd8266c2be62e8f04c587332934308010af8859f43ee60afd0a9d874ec2e761ecb0ae587f2c2ed61d7b0be5820642be615810f3282f842fc22d70a150c5f9416e21778ae50c897c3ee56ca18a74873a4878278a10f899e804fb0178a18400857c4ea4209e50bf282f243b9247210565823ac510216611850877842fc27d20a390c206c16364bc105dc8734c3ce60a850b3d875c4760d7d2184f585d62ba430c7d053e85af46ed575218400857c42cfa1f732610877842fc216010bf89a8843ce61f050e6982c1497820acb055585a6c11e2151510748582c4f4d6a218b3e821ec18f60acb0f65824ec2bd60afd050182362984308013810879cc10f6167b056582f2c19961ceb3ce05c08610021f730f828734c160a4bc1056582aac2d361cf10a8a859842c1615811941857ca9783167d0fb9824ec12f63b4ea1e0c20042dee374d0b5d826ec159615cb0665853acf38315810b308a202d38355411d7f9340467fe7ec105e282c7afd83167d2d60882c43b560acb043d879cc14867ac18e698e33ab58308010b3e97d0414861f050e69953045d6216e91ffa8ac942c8208f0aa60c20042cfa1f733d8082c4c140615f31444855ec2c421ecb0bb585fa2be831f730f39821ec14f60acb0ae5876ac10360b1b04bd8266c13760bb92ea082994764a15f2aea0c57c42a2a0a850f188dca2aa83167d0fb987c4c19264a813d009f604d8825a410521879cc10f60a7b308082b2c2b96097b04cd857cc3cca2e8ead20c20042cfa0afd0a9d87b2c2ed60be90ff48588468a96c418400859f413ca17e531c095e041596087b0f398290c15fa153b0e9d87b2c2b96176b0bd587fa43a0220b0abc0c20042be21dab05b5882c417c217e10e808f5a43bd1638184009da042be17d818400857c43ee6295f0af98299439a61e73043d831ec14f60acb0f658572c3b5615eb04cd82c942a2a66813b40c214414a21778b340c20042be27a819058877842fc21758a540c5bdc139e374d04e285aec137615bb05cf82b2c2b960bcb0ed587aac14f6159b1058879cc160a1f053040c54543af208f0bf80c200410f61e7b056587f2c16d615ab330085fa2f60308010b3e8290c3e0a0afd049d854ec15961ecb055585dacaa014d0184e282f142fdd55018bf48588439e145018400857c42b020b6105f087f843d9a1f4cb080c200410f61e7b056587f2c16d615ab0ef4998062c421d210e785e8063ee61e1b048d82b2c3d96093b04bd831ec7f3d7c018400857c447fe1e8105288273c77fe33ff04e28253c6d1e295f1c605c0063ee608eb0e7582b2c1796093b04bd859ec7f3d3bff9c738cffa57ff276719ffc2f142c9d23ff8400857c44d3e0a8105f087f842dee16010e8085fc43fe2325f157f8ebfe178a1e76957fc59f43ee61fff13cf8de7c52be3b3f0a798e39c3e261f2504b9821ec18f60a7b0b3d879ec15961ecb0ae582f2c3f960b1b0bcd87d6c2c76093b0b958246c187608fb04cd826ec3c5615ab0e7c823446d7e1ee517df87b4c2da60cbd16df82bf25f7f1fff0f4282cc4197a23bf057182332477f37690b6687b8a5b7f167d04be82e8c63d224151bb485d54191a1db50ba64dafe797e0ba310608c7a4482a0c8d1bb44f2fe2cfa0afd0b698dcfc2a2a16050e7882f8c5b52097505b04dcfe13ca1e710f424ecfe2cfa1f730af98734c6d1e0a650f39821ec18f60a7b0b3d879ec15961ecb0ae582f2c3f960b1b0bcd87d6c127614fb048d82e6c133609bb0f158596c2b561e8505988a77c2fca16150f38873e419260afd16d48562c129a0be294efc59f466be3f5f04be8ba3c17ca1cf90468825c449be1ee318f487b342d9a1ed4926fc59f415c616030fa6857d43b693f5f8b3e82bf45b52158b04a68ad7e2d720be299afc59f419261579057e82bc45b521f3505b04a57e2cfa097b0ebd82b2c2b96087b0e9d825cc50ee1e72992fc271412ed225f840d8286c2c360acb0ae582f2c10f61d7b059d8fe7e609e15f297cfc85843c8d379f8f5c832624f3f1f730475873ac15960bcb04bd859ec6b3f09731f97879ca733f2ccf04004a67e12e61e731b4f857cc11a629d09b4fcec943ee5269f8b3e87dcc3e3209c505e28ab3c5e5e251f0bf78307c1772081b050d8586c159615cb05e5821ec3af60b3b04b9879cc2da61cd31da74947e2be226af10588e07c2cf20a790b92825cc2c12087b0f3d82b2c3f96081b0ad585ee43c6208f09c0fcb7bc5fde1cd305328c8bc3ce52fef844f85ee41036161b056582f2c10f60b3b18274b7be3ee626ef0bdc8206c14360acb0ae5821ec3af6332904b949bbe100215f10b3e87dcc535e0acb058d824ec12f615f30f89825cc18f60a7b0b3d879ec3d9615cb05e587f2c2e56091b061d823ec133609bb0f158596c2b561cf90ea885d4411a216090632878c441021e850e7885b4c4f5e0855062a87c0416c21cf504e682b8c6ed127af8b3e82bf4174631e9120a8dda4191a1ee29ad7c23cc3e6e1db71c4b4a6be1556087b04b9879cc2af2) (ReplayFast.packedGroup 6 0x9cb05658572c2d7626870bf155b26145a6e4933a49ab242f1d5ac98f9a82bf2d59308010b3e8552c2fc6214d1a7485aec3d7609bb056587b2c2b960ccb049d857ac14f650c9057e9c32639aa3eaca864c20042cfa16b50621856043ce60b4104608779439b16749a6a49ad228e93167d0b01925242be96b498b3e87e8c15fa093b0e9d82b2c2b9616bb0ebd979229a9349490f9a827d2aa931ecb0ae582eec14f608733e68940229293085b052d82b2c2b96097b04dd979265f5a0be2b724de024c712178ebb24c5e8c2bc556498f9a820042be21cf504a08560414420c210b108790c80921fd30bb69b7c42e7a1f0d0586858246c0214d90a8587ea410b20b790f1c827942d114049bdc4878e45c0e0885042c984c429b209790b468542af71315f10632821942c12085929c4c784429b163898b3e8552c9112097d1d648d31cd1123637171b82b2c3b5616eb0ef5820042be2167d0fb982f8c3d7609bb0f658572c3ad615eb05cd8296c14f61e7304b98310c14860c0b0f89873d4128215d50ac087ea4184258891b00984c43c2232e4ac44c78e4c261688997c482f8a9113167d0fb990824ac1214f3278497c2615fa23d7049d53c267f521fa30400859f42fc624890b5d87aec137634c7056587b2c2b960b6b0b75877ac2bd60a5b053d873d43ce609730f108540c2b020a41105a978246dd208a51e745782610b27f60b704c57c43ffe0a890eee558262cfa1f730af98b8dc1596093b25e082bf412e62a511060508262cfa097b0ebd82b2c2b9616bb043d874ec6ce217e2bc04c28542dca1de530045202614821e410e6c5402618161592b004c20042cfa43f10520825043c820be30b5d826ec159615cb049d8296c39ea1f35057e87e8c416943f190739a7c42f1d5df191eb8332adbe3080105f185aec15960ccb0fad85604b3e30c210fa65a7c610021f4506628f8dc15960ccb0b75877ac2b021e2106108588439ea0be30f1c87aec10b21ecb0eb582e6c85e162f18fa48582285e36cf10aea87ea457ad6cf18b3e8580c3a063414aa78c30043cfa09f10fc38211c188e09fb0efd85fec3df61f570f038299c3ece08410efe85e5476a21fc0a3b8c57ccf6e3167d04bd875ec159615cb0b5d874ec6121437184719e5c43f795d718ef8879f411c61ebd0b648c2dc18b22a36bcb8c5f743b9959718ea2879cad2e308b90b9c87a841721517184798238cf8e20c2d055e8ef9c777a1ff30fc4877341622178d06368294c3ca621a32938c79f4c4e31dfd2138c75a466a17c718600879f43f5a17ad04c1961c43f1215c10bc6824d2b0e308f30b8587a943aa570718e7482bf2a0e31df136d8824243c8e0b4704fd8281c12ae16b7053e831f4ee6208f2add8c5f742c6a17aca5d8c2ec42b7973b18f3e9e6c411e563b18ef8824dcd3623b10aed8c2e2c2d656db1860082fec188e1ef104f887ac4628179b18b098784c3ae569b18ef8874dc2e6e17fb05038755c2c8e0c7d056487bc29d630c01158885fec2b0e0c4705138535c13e20c310ee09f2c2a5631d7305b987c0c2ea57cb1966087e62b9630c010f60830c42fba1710aa58c77c43a4e0b2704fd877ec3c8e08470bb382424424e1ef0a058cc60413e17f31861282094155d6f318eb985fec3a6d77318fee876b43fe60b8b0eb95ecc62e6a6b30ad98c2cf42be56b31b9988a69a966314d51fc05ccc645461cf4a998c215418aa1cf4a198c59f414c634150bf18540c5ca216baaa98c59f43ee61fe3040982ffc2ce6154b1dd45c4c62a962ba70bf1584c6100215f10e6c87d643bc20858a718c3164114e0bd7151b598c63bf615faa318c5d4c3ae57a318479875943c662f36a518cfd9c14f572318b3e970c412e61e7306498c942b86358310b3e5b0c639a61e310539823c42af20a84a218c59f4609e58318be18570c15f94831b44887e3ae0630c630a6c87d642b5228e1048857f4610b214d8b7e8c572c2f5620b0bbe8c20046ad21cf11d2b85d447b595bd18efd826dad7a31dd50bee83132e7a30957053e54f4629a61cd304cf50f46174a3cb6bee8c2e9412115dd19a6387aa42d314dd18b5485602eba31cdd0a85557462be220b10a8a821942cca17b90b048754411f151d18fb9824ec12f63f9ebf68c20042be208510528823e2eda3097315b3823e2cda30c010fcc85e6413823a00b568c79f411c61dfd065187d5c13f61ed6be68c7d143ce55cd19af687dcad9a3167d049d876a415f954d19ff18278ac9a315f10fb9824942f7158d18af883124709148d18400859f4f80260510ebb82d3c107e1f01047e99d442c2a338cb3a8d6d44138a089ebda8cbdcc2d315b51ae289154412e6087b053d82b2c2b960b6b04cd87c642fd20bc504328ba3c183d45518f8c82f14183e1f13352882194dca21e73053d8572c13362e8eb728c7dcc39a61f050af9825ec15960aab0b4d98202d4a31f730bf49fc042ed61e730f658734c5f615c518fb982ae43d7217e93f8085dac178a09730f3987b2c183e1cd30abd8cca2c0a3167d33b0825cc10f60c7b053d859ec3cf60acb0f658572c17961fcb0665854ac3b560b6b040d8256c3eb61cdb0b1d824ec12f614fb0635857ac123609db061d87cec133609bb0f15856acb52216f704e787df46e9a20b1055c87ae4fe015a91b38898244d12217b921488c97cb9214291855c87ae4c2015c918400962449a02610113b385d447cea16210ac056246f8c25e60b448c20042be208510628823c2c12317e5278898e04129e1ec50b2753c462f7220b10fbc96182ce2308010af8859f4dec255e10e748590c3dd215e927089b4442fca7a80b688c20042be271110ac09ff842c8208f10e829a4463c6237290a8a5c4463ee63aff2f08857cc14ca2e8eaf08c8204140a38e6a708c20042c2a0be539088580475fe1f7904829140439e172118400857c43ee61fff0ac09ff842c8208f10f1882cc42c1215911ccf980442be60cbd0f058ad343dc560118fb9853ccefc17fe18af88d5a439e2155112945df86100215f10fff859041282)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x68f939d885ffcd4d20ad30fcf82dfc2f621ef10fc3827ec3c8e17a7042287e9416ca1d650484877bc2a121e392c7cc26442c1168f98600877c4126e173704fd8281c3df61e470b23827c43de24be905bf82f4cd1721f9eadbcc55743aba46a90b5f5cde6e7721fff1510961e415ee767936bcc57fc16ba085d0f2e87cfc12fe087f3354820042cfa0c43314c9252413ea1cf50ac082d5418422d2cbb3cc59f43ffe66a9062182b4c17c6494904bf85aec3d761f9d0ace82b2c3d961f3f043f8256c12761f3b223cc27d4ae526fc8ac3cc59f43ee6155d0bce87574a97246a92ddc82cfabf73167d0fb987ffc3efe179d0eae879fc15fe5bb98a6982b4c977355190af95cee63be208f30fff91ae42eba1f5d04b787dfc3f7a1d570bfd8311c3a6e1ef12b5c8567c2f622f010f3f8547ced720aff335485e0cbf5176b98fa2921a2ad736a693a8c82bfa8d730a0f395c5eae62c120c6510405aae63de23ecd06225cae6bb327cb9215c58ae62ec635aea15cc7ffc3d1d7cb98b3e9c2e4be116cb98bfd87d9c196e23ccaa5cd1aa43d7d64b9a35482a7a897308f30ef98928ab1732161063e5a2e613621db131f45c2e618021df10f3e87dcc11e6178305f185aec3d760acb0f658206c123646a921ec8574c17a616d30af987afc2efe080b391c856c41762403923b4827c43fe61f8704238311c157a09fb0efd85fec3df61e470fab8781c3aae08410484877f43f7a1e69061a82e243f8172398600879f411e61ef10fc38291c13f608070f7d87a5c3eae1f370b13877f43fe61f23262c87e64c0731e690420500e618021df10479856c4176266d923b4821043fe61efb05fd82af413f617fb04ab8551cbcb143d98bdc87dcc8d5264d90f5f8217cf5b209f10f7885ec41362177f04e9857cc10165ed90bfd99b6465015ed984798551c3ece0cb7372c87fcacdb30c013dac877c2f5b30c010f3e87e1c148e09fb040387bec3eae16270efe87c8c3f3217990f348e802c9b31e7d0fb982b4c11a615f3040590164b4b27f59252c87bc2feb30c010ef89b56496b2099f0ed8826c410827b598ee0873445f222a96a5acc300497d20bb10aa3821042ff65d598ee08aa5adab31df1047987bec17f609fb0bfd82d9c12ae1547065b87fccdcb2099f055e856c4bcb32b5b0fde5b9663be209b10bb28242413121794a32cc243c2f620a8ead2cc79f413e24a598fc38291c13f608070f7d87d5c2c4e54590efe53166157a17b5060e5516618021f230fcc85e6411521e690b3488d9c10821e190bf750166180208f3054f82cfc2f621ef10fc3827ec2f4e1ee70f4b87cdc3fe60abd0bb283074148a0ba1063a576663ee64a1937b4857cc101643192c8c9d264c13271993b0c87bc2e3330c010ef8856843d6209090ac482624f53217fb05138535c8d332cc10bcc5ea6611e61f670eab832dc2f2a32110fde58a661002167d06219252439ea094104fa5d2663ffe48990bc182f4c9fd270193c8c825fa913355190b3e5c26613f61f5716605826618021e7d22b482dcc3ae61f030a918b3049fd21f570420827ec106e4918a58cc200412c215f5046085a6286331e470aa3827ec2ff609373a8cda464bf515519857e8b85c1275451984f89e46697d21ef0ac8cdd86413e169198a9182dca923309d10f6885d4aa2330c010ef88242414e21cd105c3998c4108176198fc38591c13f60a070fab85cdcd4332cc105b952866cd5217832fd485fec2a8e4fe9380c827c43de20c01220c9e064108144198ed88243af0331df10e68824241362090eb80cc79f43f0e164704fd8281c3eae17373bd453fa63cfa1efb0603827ec140e09370e6b9dea2d7d309b132b452fa618021df105d89d5a2c7d36569042050fa618021df104799e3a42b9a4ee9042087ac4176209092cf4c562413121fbd0bca947a6189615bcb0f4c591c85d20a07049185cdc16e54ee98ef8823cc13e21ef104e88734412120cc9056485e543f7a62e98445854f285d31e7d0fc38591c13f60a070fab85cdc3bfa0b2305b95e3a63be23b4730345a3a63cfa1efb0603827ec140e09370e6b8d9cc16e56f698ae999aa29ed31d372fd48248c16e567698432878e28ed30c010ef887cdc196e16b704fd85fec140e1f8705fd82d1c13e21ef13ab4c21042b6265698e68824228ad30c01049b82cdc2e6e09fb04038281c3df61f570b138591c10827cb10ee0827c2acd3173106328a3aa8cd31df10f238e2345ac16a698b6999aa294d31df10f7d82fec13f617fb0fc38551c13e21ef10b68856c4121164698400829043c820b250bac5a1a694621e72a434c2b4c29a64aa8a834c2ec41081606984f88bf842b122b10afd4c79f429ae1d373bd4c77f416e61f030eb951ea63bfa7ba984fd87d5ab75317dd0eea829f412ae155704fd877ec182e091711945b6a63cfa0a270a6b874dcc35245a99660877f42a660b72b4d4c26142dca1684b8d4c7a5ca35309fb0fc3586a63cfa7cb116608560c2ee56ea98aa2822129d5320110fde5daa6151615f2ab54c7f74191566a9af84859f28d531fb72c545eaa694620972ad54d78a4b2516aa98431857ca955342092b045caa61002167d24a48a88417c615f504fa85aec116a0acb0ac0824ec39aa0afcac54c263ca15168a98400873d412826df0a854d5b242f1e154b3a14954a4ae524328a794c7d1418c66888ab94c20043e6a494905f1873d42d76094105659b7c412b63320a194c59f417c637070b5d5b4a63ee60c0b0f05832b2aa53167d23a4978a4be1259298b3e87dcc92920be304fa87aec13760c432aa4578a69c526e29a4a4827d29c5308012d1485ad492922a2110f1857d2b45308010b3e82bf41276173b056587f2c10b617cb0afa853547d597429a0e485f8c2d761ebb04dd82b2c3d9615cb04ad824ec3e760a5b35648323cdf9347c90e7a82d5429aa090d36f851f261002167d0f3a878842b021e412d648224c160543c98af9857c4fec21cd9042c85f9415ca08a50b04822f42b16173504c8820cc3e921f052e68507261996) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17eea91ac23cc3f121fbd3d4c8312cafaa17f723549c0d4c82a1f11241a992e43aca2fd6a41ad639477ad70358600879f43b0209c137ea8b9342c3d6fd59016821e42b0a1598abeac30043cfa15cd0e8887e34c82a15bd28b88210487a2165305d8820b43bfa0875040e87ccc129e64b8a2eac303c2f1e42b92e3282b342d7208010b3e99b5410aa0c55052a8317c107e0a3f23aa59b563b1e150f04c7859f411e65cd50b1e87fcc15164aa904be9b852b9ab1f893d4c8204410164a651fd49c354111e1f8d06458744cf55170d58fff85e8c2fc61ebb0f65928c42eb60c3b04b98763411261ddca3aac23cc8aaa1edf2eaa858f4107a1ff30aef82a2c14c67130aeaac7e2410224d5585319d5562fc6098d32aaca3a43d7545558ae69e55615be5955a4a4873d2d2ab167d0fb9824ec12f614fb1a2482bf2fcab1f13064992992dcab09730f398324cf18956558f1e831b2ccab15f10ef8859f43ffe09510e6882b442b1216d10f4498a542dfe1eff057b87b3c2ade0b5f0fef857fc3a3e087f0fa282a4c12e6087b063d829ec15961ecb0ae5876ac10360b1b04ad87d6c1276091b04ed830ec133609bb0b0493a54bd2a0afd0b5c82c942be2167d047c963442f720c650b69854543d0a0a490b248590c56995e958592876a439f14e958fff9aa542d7217e31fd4883042f4623e2b54ac59f415fa16b9279485f8ac52b08010b3e85e3cf22a55150fa28263ca12a5115042a859542bbe68958549825cc68a21f2ca84ac59f43ee61fff0ff18304c14261cf3053f825cc18f60a7b0f658572c123609db061d826ec11f21f2d0b9682f9417ba0c8d054685f8aaa2b171f058f8307ca22979158400859f43c521d291af3829baa22b6015320a91054ec2a16b9370ac5fdcf18a6868bb0ac59f4d82a0be50f078324c12e60c7b053d87b2c2b96091b04dd873e43c061ee2b60add05419267aa8ba0ac787c11267aa8b20ac7d143c1d44158af887dcc3c4a09250aaf87fbc152676d0b00ac3004159a58651213829f45fc2179504208255c2aae17fb2e32827ec3bf616e70ff38535c3de20c17048b87684adca167d0f3e8a3742a1a6ae50f07859343e8a16830efe85e0c15fa093b0565821ec12e60a93064755b963cfa0bfd0efe898642a6a6ae59e288a37295cb1ecb047d5cb962be21f7305f185aec15961dab04bd853ec2c1265c50af95939617c64ac5104c85aeab1cb0c010479827c43f0e08470623827ec3bf617fb0f7d8541c3c4e0c570f9b87d1c3ece1d57052c85e5411ca1d390a9c87fcc2c7a44b90fc485444108217b505d885e828acb1df104c48569413e20c590fc3827ec3c4d6165979390e9282cb080b0bd25f996cdb20c30af32c298c77516e658f918ae329ccb1d450fa2992e45e02161ea332c23cc3aae0cb71ff087ef294cb688933545c99614c6088ea932c30043b6215a10f9c87392b8cb08f30fc38311c5d8209fb0bfd8312c3e6e2a16ac32c77c43ece14e70bfd8281c188e175720585fe96180273a5158898ec42ff6158706239b29413e242c50ec0941c4186173a58ef8826242f122bc6a1d2c77c411e60909158898ec43c8e23910bfd875cc13f60c470ecb8255c13e20a7d0585876b42a797ea58ef894a942ff67a990ac4820f413e208470b23877ec140e0c370b9b918c2a54b0c47051b874dc13e25b450eb95b29618021e7d047982fec188e0a370e9b97ea4108209f10eb985bf42e164918a052c77c4f64a17fb062387bc419920ac90bca8d49c3f797b258ef887d9c3aae17950f6487ef2a64b5e2531e2821ccf9a259710e89994942ff6492525e25949617f60c470f788959c136217eea492c7d9c2b6e1795064582d94187a169eaf12c7434b44a17fb0fb385e5416ca178f2cb88243ab44b0c010ef88238c17f6158706239b6c413e21ef112b383324186217950ee08239c100e0b17154b87732904b1df1110892f142ff60c4736d887bc4199217950bb38539c3bf60a0705cb85d5c2a7a1fbca5e2c23cc3ece0cb71c9b58f16a97215cd0bdf5f7163be25fa9380c85fec13e215893d4c5971612ca46c4a2e2c77c4126e1d370b9b827ec2ff60a070f7d8791c18ae1d570b23827c43de215893362d2fa475f946c5845e8562af58b16933ae856b16180215a1053852b1617c6158b13d685aeac58b16dd0a8550b163be209f104fc875cc126e09fb2a62c7bec3c8e256704845e3163ea6082519eb8563cd68970c58ef887bc43f0e09fb0f2385c5c3d2e0909041685af43fd967458b5e87fb42d5a1fbcada2c5b442ea56b45a1fc87c54152a64053ea258d1613e243850f785f5163be208f30fff8a8849c8a1f5d046e87dfcbf7208cb057f9a9a42b3e66a90569879fc2f621ef138d487fb29c8b0c010f3e87ffcd88a17290f94875bc11962c010477822dcd4d21dfb0ad787e9c3f096c458b3e87dcc9a0a7d8504658b0043e6e0cb70b5b827ec2ff60a070fc382fec168e09f10f7892fa4870a73850bbf8217cded20bd325dc5ae164ace0ad104845ce16d4d266a905698267a870b6d050ef85f6162cfa1fff3842857fcd4d21d9f2f84830043cfa1f73047987ffc2f060ad30469825fc2be617b1040587bc43f0e084704fd877ec3df616a70bd385c5c3d2e1f570f9b8769c108a0a450efe87fcc3f721d8b0ff683074105a0ba104a985744727970858ef8823cc3ffe174b0ea587fcc3e6e0cb70b5b827ec2ff60a070fc382fec168e09f10f7892fa412fe66a905e98767cda0b6be91940534163ffe7905228282bdcdaf14505846585e3af20b167d0fb999aa418860ad3046982f8c929215f30b5d87aec15961ecb04ad824ec3e7642050aae85e742cba0b3f0e7b8318ce85142058fff82bdc12fe1f9d0ace87cfc88f2087eb202c79f43ee608f30fff8544c2bee09ff046585ffcd4d21f9f2dfc855742f3a165d0b5f82dfce85214d31b6456fe6cd520ad305bf85ec43de23ecd042250fe62cfa1e7d047987ffce6f215fd0a8985fcc2bee09ff2dbc97c242be21df10b3e8290c17c616bb0565876ac3bd6) (ReplayFast.packedGroup 6 0x16a704b38305c3d2e0c5705eb87cdc3e8e09c70ed382b9c122e0a9704db8745c3aae1627040b821043fe6080b3c0e908742c7a45ed0fde859d42f6a1d3d37e6828b42d3a17db056587d6c9839421d8fff87bfc3fbe7bed0aff53076b8ca0acd3f5685e3c3b1e7becbc0ec59f43ee61fff055185bfcb8ca45ed0566859d42f6a1ee337e6826ec145a15cb0fed85a72f7db0c0f0a87879f43ffe776d22f687cfc2e3a087f0b68824f4c1da1dfd043a826f4183945ed8f3e8238c2c7a5c65277687e242da26fcd043a877f479a24f2d0ee653bb618021df10f3e8238c3d125f6d062c9e3b4df9a087504d082e843bfa0b630f9c87394d5721fb90b298322c3d060804bc76d83b4a4e21e5306368322c109a0934b076cf34414a60c6cbfb6c794c2ff15f6d847182c443b994f6d8f9a82d32eedb1fff0b3a85ed4df9a0c1d0516824f43a7a169d0bed87f6c159615cb04dd905b43ffe1d653cb6827bc1572516cbcb6c79f4ed5a1dfd0fc882c642f41516d84f187e8cd2a9416daf3687392fcdb1fd50efe579b63cfa09bd3b56976b43bf9566d8600877c43cfa08f30fff82ec42f62084123b487bec2bf60bfb253487fcc13f61dfb0bfd87e1c3d8e08270e7382f9c3c2e0957041b87adc2ace0a1704f88739415a215890f44916b42bfe087f0b8e87cfcbb5a1dfd0f9187e643d0615830645576b62c322180b6d6dd6b494620c72bad6c7dcc39a665ad99eb857ca8b5b1fbd17f0827b4f15a15cd2d565c6b62cfa1f730ff18204c18e57ead8400859f418aa0a5505a65dab63cfa3cd1050687c0c2e0643d0ad56dcab479a24aad8f9182832e55b1e7d0efe874d43a460a0cbe56c29bc2e3a17aeb656c2ffc14fe171d055f552b629be155f0b8e8797af15b1e7d3056877f416a64acd1fc8909c2c15b3cd1279692b32fe5b1dff045f85c7418fd4f2d8b318818aee5b08f30bc596cb2ce5b0c0105b38fa043ecd5b2d84799a4b43de21f870623827ec2ff617170f4b87d9c3aae1795062587fb4105a42b9041e87ef2d25b0c010ef887ffc176208410f7d929a413f65a2d0fc38255c13da09f10ac487ef43d1d5a2d8600823ccdf9a09fb0fc382d9c3de2179505d88312c108215fb0ffd929a43bf6080704cb8225c4f79482d8600824dc2e6e09fb050387bec2c8e3a80b7e6c30043df617170f4b82104105a0bb1040e56f363cfa09333a7a997343bf953cd8fab8535c39ae09fb0bfd8281c3f0e1547060391462cb9b1d932206875caf39b08f306239c0642ff6178b1b08547363ee6097b0a7d89b22fd9b1e7d0f789c2348f521f86bb66c247c2c3a1e1eb366c3004108245692b7a56b3614fe161d0ebf52b36180208e30ee68545c162e09fb040387bec18ae0b57042092ec43f7944cd847987fccdd1a0cb73d4685fec650150cd864785874151d40cd856f8577c2c3a1ddeb7a6c233c399e161d0b6755d3688ea674dada690ae28e9b67f505199a462b69b784d0e68827c43f0e084706238591c13f61dfb0bfd8281c18ae1f570f9b87d1c136e1f670e8b8755c2e6e17952e3294934fc9b08f30ef999fd414667a9930f4828f48c9b08e30ee65e936100215f10ef087f84926a08f6a926c79f411e61ff30b1e93134a89a1dfca626c764c43420c8aaa26d12e4126661e91dde5e13611e6420d3fc6877cccfea0a333f5282b449ce97f8db8869c23411e66b8d194085ec42ff616570eab832dc69456b8dbd469ba342c7a6d8ca9c6c2cf49589638d9ef0879f2871b08410fde885843df56d8db4c682ec440c21523228687ef4100e1e570ade5a6361802084138c6c7bec180e09fb05038209c126e6af4b746c23ccb6ea1ff30b6887cdca35209f0bd46c23cc15a209f10fc38211c13f61dfb0b5387cdc3b4e08790ff985e4c2ff1548d86008210453520a70bc46c20042cfa1ea90b548de02e11b0c01047987bc43f0e0c470b23827ec2ff60a070f7d85c5c3d2e0c570f9b8755c2e6e08410ff9858f43f7a15bd0499954343ae60b9304165543612660875040e5143618021ffb0b13821042a321798b886c79f43bfa4d750fab8235c29ae1cd70b1e827ec3bf617fb050387e1c12ae0a570aa38301c13e266c50f78508363cfa16fd33fa935d43b26163d2206917143ae5440dba7a886841916327d0f5b826dc2b6e09fb0efd85fec3c8e1637042398d14d9ea09f0b3fac77c411e61df33ee285e2c171617950fb38539c2ff60a07062385d5c13e215890fde557d63be258650bca9719413e2158917f09c7d62ff651f585138535cb9e941f58bca9fbd616ce1f6704fd85fec3eae7cf4ab7ac7bec180e09fb05038209cd5eb1cd7293a52bd6d5721ce4b97ac291c2c8e08070503929d2f9eb0a272e7ac74dca4e96cf58f7892fa42d6574f58600824dc2e6e09fb050387bec2c6e1647042087bc417621db10b595fdd616e60b3737bac201c2c4e1798bbbac248c16e61ec3049b827ec2dad5b758f3e823cc3fe64d750f9b832dc2dfa09fb0bfd820dc514d4d758600823cc3fe61f37045b832dc13f61dfb0bfd87e1c3c6e0bfb194097ea43de250690b59539d613e276758fc38291c2c8e09fb04038281c3eae4a758b1385cdca4eb1e7d1660986a416e617990561877f298eb15c10e9a5d1d63b260b230bb9591d619860a0ca23ad995413e21f8704238311c148e09fb0efd85fec100e1efb0a838321c3c4e16a70b8b87a5c18ae1f570f9b85c1c3e8e09c705938769c15ce0a97061b826dc3ece1d170eab8589c2f2a45d5040a877942f1e42b92e3282b342cfa1f730479875143e8a66350fc487ef4f5320811062595cd4f16a1fe3040985e7c2e3e08730eb2829ecfa6a15cb05df826ec7a5978b58b3e8303cc26a1cfd04e782e7c163e46a90eb29f4d4e06a0a591deb87c42ae6b15f10fb9854943e3e1fef0eb29f4d412be0a630bf18bcd429b17d358600879f43a222bcd0fc8856f410821dfd05d88786410ea17a0a49ac298c2fc665550ac6584d61002167d291a8215418aa0a5522aa935543dbd66358479858f4107a1ff30bb2821e4705a))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1ef0ab31dae8c3f0e084706238291c2c8e61e904fd877ec2ff6080705038315c3e6e1f47057387d9c3aae08170b9b9418c2f2a68a30e689be8aa0c71df1047985e24174a3e2d0fde5be8e3be208f30ac4826243f7a7a9905c596f3489716ba38ef8879f413e21ef10e68856242da209892106877f4124671a304fd8739c17ce09370e9a991d416e571a38600823cc3df61e47062b92fa4108215a10ed09aa8c3f7a15bd0fc582e2ceee96aa38aab8755c3bf617fb057387f9c3a6a0a0cae51dce94abe96ca38400859f4bba234c7057e82a642d320ae926e85a28e18021e7d0479874542f161ff33a3a877f4c71a0cc3049182e4c16160a0d263a87e22b6470acd399190ae2964717930ff95cc8ee74a55f50bc758c8e3be208f33681874943a2a09890bc487a94174a1d8922b2827c43f0e084706238291c2c8e09fb0efd85fec100e0a070f7d8321c114e0c170b8b87a5c3eae1f370f0387d1c15ce0917054b830dc3a2e1d570b138205c2e6e1ff3054597a0c2cea16b90fff9ff0c159a73a50f475ff0e11e61fff2ae19eb0c16be7bc30fde82e2cc3d17bc38fff82d7c29be1fef1df387d14185a1d5f2221928c42abe0a930f0e825caab8708f30fff87bfc2e3e73a51df387ef42b9a0c2d0ebf82e2c177e61e905319110c17fe0a7f0fa287874aa617ac384799030c77ce1fbd061682e2cc3d20b0f22218303c131e52033a61d230c3f9e16cf0b27928c45ea61f4539185230e2f1e1e0f0fa29830e94626e54a061c7ffc2dfe0af70f67855bc3fbe1d1f0600879f411e61fff0a86928c4cb0615ff0fa29b954d08609ef3621829b4b886169d051682a4c105a0c730fa99190c3b7e4e830eb187e2c3bfa0bed05ea85ed43c9a08410f4187f028c871f73053185f8c2d761ebb056587b2c12f608fb3d62857cab8873f670fed5b10e3ffe0c2d04bf8787410fe44438bd687eb43faa1d52b421c20042be2167d0fb989a845b42160905f185994132216bb0add82b2c17961deb0fad825ec2b361e390af9854543e26164906398533414861e6d0b90876d2cb071e7d0471987a414661dfd10d082c8c2ee609830f2682f343c195e83bb418ef9c85714e83b4b883002ed070c2d215c823cce74a1fbd056682e2cba067d03328185ae4100215f13c419fc0c11020c810504827dc8d521f76bc41c20042cfa0855062f820fc147e1ddf3d9882b7afe074b030a8785e3c3b1e0c0f04c785fdcb1521d3f0b0f87d1470cd4b038b3782cfc3abe1d7f0b6791aa2fa0752b10f3e5740ea4ea5f9cb681d5d34ce9a747d30819f00aca0769030bbf82cfc2e3a1fbeb481d440c3d7e161d0b3f5440e2a3a2c26b081dd80c13e216d129015780e2c1a0c0d0441874d2ec071f870623827ec2ff60c570eab912e4f532083d2901c323c2f1e1e1d05475f00e180215f10ef8879f411e61fff0b7f87bfc15ee1ecf0ab782d7c3fbe15ff04bf854743c3a1f3f043f85b4413e21f8704238311c13f61dfb0bfd87bec2d4e17170fab87cdc3c0e0a97061b826dc3ece0c2d0bca87e94d8fa1dbf0b66993f410820c41041a85ae42f5a086d05c4824f43a261fc10ff98560c11ca17650ea9827bc3b3e0c7916d08eb643a8a1ed30b0485ba4acd224510639593f6104216b90af8879f43ee608f33ebe85d943b621ff30405824f4c1da2da10fd6877f42c121e530bc182c643f727b71355c857cc3ea61f3d282e5f5f62be21f730fff8767c3a8a1ed3213e82a2c11ca09ef16d08eb642c1208b10531858442fc616bb0f5d82b2c3d96081b058d825ec2bd61e850542857cc6c021ee9366882ee284fb08f30ff98202ce5c96c7d8eea878f42f59747d853694f34973a43dd05d885ec4ad7a7ebd0bca87e94857208f324de8734413e208470623877ec2ff61f47054b8755c8b7a7dbd0b1e820f43fe6178b295e5f6f618021f890fde857042bda16ed0bd694af28b7b08f32d1e94f742f161ff2a4dec23ccee5a689d0ff9858f4cb397ebd8fb399cb42ff61cd10623827c2ad7b15170e8b827ec2ff61efb0f238311c97d209f0a95ec879c2b9a433d04798238c3fe6689d0b1e8734413e21f8704238311c148e09fb0efd85fec100e16a70fa38275c186e09b70eab8205c10f21f890fde85444405a09ed3b568558c16a60c8aa19ec23cc3be608e53b968734413e21f8706238291c13f617fb04038771c2e2e1e973d4c8589c5f7a0bb505fa85c642f31763d8bfb857c475b20a910b045e8f6cb5a1f72ad1ec23cc887a1df33b968734413e20c470bfd90ae4f532083d0bc78fc9c3e1d643d8f898542a887b08f30fff87fccd13a1cd104f88211c188e0a470efd85fec100e1f47054b826dc3a2e162729ee857fc3e7e6f9d0b8e821faa7bb5c650b1e8eef287bb08f3047187bc43f0e084706238291c13f61dfb0bfd8201c190e1e27045385a9c12ce17170f4b858dc3e8e0ae7054b830dc136e1f670e8b8755c2c4e08170bca87e9485725c65056692574d1ba1ff3344e858f439a21f890e889fd743b9968dd8479877cc18967a990ff6820f410597f5d8600879f411e61ff3344e858f43b021cd105c887e242b82151104e083164d2ba081d3b5682834105a1dfd063682d0c12861e530f9c87ee495e9695d85fa87e6292bb0c010f3e823cc11c61f530bc587fcc1016163d0fde874f415da1eed3e2e873443f121d110ae087734141a76ad1eeb5f176fb3a1e7d2fce952b4fe5a6cad224e879f42dfa0cb30eb2981741572505db27287dcac0bb1eef057785c7417dd5f9d8b689f1c2df3b0c010f3e823cc3fe6689d049e87e24c1da09c112a652e763e6e476904fd82ec4873b1f870f785f6762c7a729d32ce87bc4108e5bd12cce5967618020bb10af690e32b33b0c010f3e87e1c108e0a472e32827ec3bf608070ae687bec15ce0817042085ed4ed5a1dfd0e9a8550c1419729d8f3e85b4413e208470523877ec100e0a9704db8589cc1da449d8efe8550c15861798b44ec300411e61fff2b3687bc43f0e084706238291c13f61dfb0bfd8201c3df6150706438789c114e) (ReplayFast.packedGroup 6 0x9fb0bfd8201c17ce0c97041b82fec3e2e14d70420830b43b4257d3050682eb43e061d52a0e5c30043be208f30ede856b4e19609090f238251c2a8e0b4704fd877ec2ff60a0705f385f5c3c6e0bb705fd8ca042d6e08410ff987684ba960a0d05258ee44156570cb8600879f413621eb136d8821042ff61efb0afd87f5c2f6e30b704fd877ec17ce1e372ea58292c15660cc31dc882832ba971e7d047185d8c77221f4305065952e18021df10f3e8238c98966cb30ecb82e5c2f2e1f9704fd877ec2ff608070f238789c3dce17e70ac38221c3e4e1dd704848296418625cb10f58877041782738aa625c30043be21e7d04719f62c15921eb1233287ef42ff609570aab82fec2bce1fe704fd877ec10821e2705938275c3d821dc105e082964e71715d904b185bf42e0668b2bec5c77c412121e4704fd87a1cfcc9558b8ef8823cce91609090f238251c2a8e09fb0efd85fec18ce1d9704ab8295c85160c8f29019b2cc3f7a15bd0545877cc2f4a2f0129d98ae9c17c5428b8479857442f4a1df30fee8ebf2e9171df1056487ac4c1166db10ae885fec2cce1d57123385e92c117470b12b3826943df60bfb04fd85fec3b2e6cb3233251c2e1802430b0fde8255c3aae09fb0bfd87becbc15430b84798222cd96617a5042b8281c3ccd550b8600877c4dc16179505b387d9c13f617fb0f7d8791c12121eb12f05d756410816e0b8ef8823cc3f4a0cc904848791c128e154705a3827ec3bf617fb050387a1c3b2e09570ab38295c2d6e55f30fde85374131e150f32f987f742ba21ff3144682a2c2f1e154b3a6195fcc194a7a3cabf9c223cf47a08630bf185aec3d760acb0f658206c163608fb0a8587ecc3e2615b32fb085fbaabe751e90479597ce11e6153d0ef9873945e027e64a4f9c77c43f0e084706238291c13f61dfb0bfd8201c3df60c870f238331c3c4e08a70b5385e9c2e2e1e970fab82f5c2c6e1f370edb85c1c164e1da7053382a5c172e0ad70fb38755c2c4e0817048497dcc181e7fb2afb9c30043cfa08f30ad885af43f7a647320d987f7442ce1ff32334979cc7d4e084104e8820d4b2e61dfd2a788ed44112249730f8187e62b2e73b9105da8283292e71e7d0efe953c412d216d90f9182e0abce70c010f3e829642f221d81262c85ed42e220b330b9985fb43bfa08790b5687ab4155a0a0d064185c0c3ff215d90bd2591ce11e6082d38629b2cc2a7a17ed0bca877cc176a407385b2832caff670c2d0b5c9c6cc8f654fb38fb2975c42f2a67b3b65987ef28f670b0f21d985e5416ca098f235994ece2f1e1d45048750ece3a2a6cb30fde919943d7a09a50fdc8da9c131e46b30bc787d143a8a17eeb8d9c2c3c8366150f2f59506ce904a1fdd205257ace3a4a1d1504c791acc142a4cb30bc751aced7a61d250e8a8543c2f1e154b26599b2cc8cca080b04d29db4ad96762e90479532ce11e66333359987fcc8cca0a8b0a6e922cad1670a750506522ce111e1e7d3d1e8218c2fc616bb0f5d82b2c3d9608fb0a858744c9782086d0bc19f9b2d66708f30b858222c3f59533390ec856eac6670c010f3e823cc2ba209d10fdc821043d6264330bd2877cc1016170b04458da9c3f7a0bad0e9e975c43faa1dfd0bc1918ccd866423304df518ce3ee652333db8857cc14ca1e650a77548ce2d3e08650b77508ced866169f0f6994172d8671f733db8857cca7a24ac4b219c300411c61da5185b8c25c8cca1ebd0ec8826843d4215ad050685e1477220ab3315c55f4e3cfa08350bfa87f54b7a7450d0efe5af4e3be208f3241285e54814a080b05b287b2442ce1f0b24e98557c29be1d5f0f8f8552c3c3a4ed2a4e9c5e3ca406154b0b3e9299412fa4aa929e896b4a9da74a3116535db4ea4064a651fd49d0543f462898ad69c2a3c191e1e1d251894c92a5a71df10f0485424c6461e4b04a58552c3fca0a150f0a96c8c85725f530bc75a34e3be209890bc487624f9c560d38f3e85c0c3d061f98afa9d728cdac67f6304c79264c8726635339a99f54c13ee6493055f5cd4e14ee64930bd758d4e3aee6493056f5f54e3be2167d0f3e87dccc726161f0f2f87ddc2be6097b0ebd82b2c2b961e1b04e58286c3a764a530e899aa4c13e21cd10b68826243a7e420d0f499ce4a94a72cc12fc99094c12a27892a129c200411f21cf90bdc822a4180a7cb104138589c13f608070f238291c13e21ef1288c820842b521580afc9c77c4973a7ebd26f1873442b120989241691d3416e65bcd22665ce4e3bfa1783057e58e4e3f6e6492a1c9c20042d021e8105e78e3042c9e097b0ebd82b2c2b961e1b0e9d9c64a93270ad13c495c64e3be2167d0f3e98e04fda21d130a8182bf42f061dfd3549827c439a2098921065aa4e3f0e084706238591c13f61dfb0bfd8281c3e6e09b70eab85cdcb1256493abf19bc4cf12772f504f85624e3cfa08f331c6875cc3bfa506310d09e73487a21ff2b789c77c43cfa09510e6882b442b1216d104c4908343bfa17830a8787dcc11e66c130af9825ec3af60acb0ae58786c13961d3b2f099684c3a263be131c685fecf5321df322e25784e2cfa1eaf060f8247c3c3e76cd057e82354f6615a138400859f439f21e2939b182bf42f521581041099b32d827167d0fb987ffc3fc60c13050985c7c14fe5acd047c8546c3a3615cb0fe5828ec2bb6172d0f9682d5417b957e38ef8879f4973a7ebd3c719378ad7c715f10fb9857cc2af6177b0f6587f2c2cd61fab31785378e11e609f10fc38211c188e164704fd877ec2ff60a070f7d87d1c136e1d170eab85cdc77ce17953d71858f4fc9a1ff2bd71c300411e61fbd3d4c8312c989a53dd28349fb32f9c709f104238311c3bf617fb0fa38755c77ce1f88bc71c73441312420d2471d20b43bfa0933350c5838e2e7a173505a65fd8e3be208f30fab8235ca79a09fb0efd87e1c16ce0957052b967a413e173638400859f410aa0c55062f90334b2a96d638ae69598c3eae08d70a6b8735c13f61dfb0bfd8281c3f0e0b670ecb8255c14ae15470603827c487d2)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1dab06358b8b28e0f154b3fed828b4ca0e43070ed78797caa0e1d5ea183c303cce764d070b5c9b81a9a0f0adf0a8e8777aaa0f151d339d5941e3be24a692b9d87e1c188e09fb0bfd8791c3a2e1d5715889dcec12116e078ef899eeca40e09090f238551c13f617fb0fc382fecae7630a6a903c2124db6217fb0b338745c3aae0cb71588969ec83661d250e8a9dcecc37671bb26fd8c2dc2d4a1da505459199429ba67fb0a9f96fec2c3d67fb8a8e826fc123e5bfb85f187dcc2d761ebb056587b2c12f608fb0af98218cc8794dfb8af887dccdef6151d0e7b85b3c137e0a630bf185aec3d7609bb056587b2c2b961dab0b75825ec3ad615eb0bad858243c2214d90e6c8216489f617a5048f8202c3fba1da90af987ef43cca1d3d34aa513ee1002167d063c9f0ec897614dd0a818763411821d7516a887ea2def708010af8859f4119e1f770a9f82cfc14c617e30b5d87aec15961ecb0ed585bac12f615eb05cd85d6c2c121e110a6c8736410b27e7b3e1d853743b1a08c120bdc740c13a97e7b8fb985e9410161fdd0af987ef43cca14d30e9e92b12b4f70c010f3e823cc2fba7c3b2815902948cca1fbd0f78876942e1616bd0fc38211c148e09fb0efd8201c2e2e1f5704e382a5c2c4e0c2d05d69accc17820a35313859eee3be21de50fa2875143f667ebb04849b6c42ff61d170eab8ac44b37617dd3e1d87ef42c3e16bd0a8e8247ab377773b30dd96aece3770abf0a8e875fac37708bf0a8e855fafd771e470aa3827ec2ff61f8704f88574413a232810bf756aee3ee608f336d8906cc2ff61d170eab832dc5622773b225d854742c3e48bb0a9f512ee3ee608f3048f826fc91777c3b04d28298c29ba1ff30bf182a2c2d7620150f5d5dcee2d7a4370ab9dc95041801673b8ec79b0ecc6757b3b8400859f410aa0c55062f820fcf2a9633b8400859f4e276593b042a8315418be083f0e7a914ee2d724948bc9dc5a2c2be5593b8a87924ead27755f30bca524ee2d72403ab89dc797c117e0adf0467938ec2c3e16b93061538ee3be215d104f887e1c188e09fb0bfd8791c3a2e2b1104849f0ec2fba464cbe1dd1994134a40a4b61dc20542a1e1f0f0400859f43ee6403b042a83154107e1cf5042d8e9e414b5403b8bfb91aa2ffb717f70ec79f66c181e16b923ed55f6e3e6223acb3edc534c46d147db8400859f43ee6150f3b6d9940cfdb60855062a820fc15be15df0eef873d440ce085b0b2d85f8c15960bcb04bd859ec12e61e7306058a25afdb74b0304c79bb6e90d26868a76dc218c94c976db8600823cca79a4b9d23ad8ac44705e17fb0623827c43de217b105d892fa410821e470f68827ec12ae0a7d063e85374157a1ff30405830f4131e7a4d058799d6c2c3e0a9f0e9f82a4cdb59675b9f93962a28eb708010600877c42cfa739b04fd87e1c104e1e170ecb8255c13e21ef104a8856c42f620bb104848251c2a8e1d470efd85fec100e09e704cb82fec3e2e16170420820b43da21ec105e087704b8b608550b2a82b7c2bbe0c1f0b8e9a252b8b75b9b3f968fc9c3cfa161f054f874fc15264a31063987d4c39a616d32bcd8f9443bfa0c7530698818c3b7a0becabcdc7dcce7d6153f040591dc2b73746a90b0f822fcc185739b8ef88791c198e669b04845f66e102a1f450ea28303c2a1e08010b3e9466c10aa0c55056f8577c2e3a3a26a8cdc77c4b13617fb0aa385b1c1212669b328191aa43e1d669b8600879f42b6216bd0f789c3143f0e09fb0f7385c5c3d2e1637041685fb41986449b04d0831d2893709c91c50901cab1370c0105fd8311c13e21ef13b8d9940c176217b1042087b442fdd771ba35493992ae3717f70ec79ec6a8e375e6538d65ec6ed0362b110bfd82fec2b0e1787062385b9c2bce1fe704f887bc4ca365e1aaa8dc787440cd651b8600877c413a26db10420824243b421e470606827ec2b5a73d0af0dc30043be24a1b3e0d8210418621eb1048488e443df22a96a50ddf06ce4370c010f3e821043b425e02be0dc30043b020bc119138303414ea15b10bd892fa45f3e23c6b40dc30043be20acd0ae6927cc13e21ef1051898fac2b620bb104848551c2ff60bfb336c82102d7d715f30e69831cae7d708f30a9e8f79ac7d7612b3bd59b5aca5d654b135758b75ccbd555ebaa62877c2cbd70c010ef8823cceed60cc90f5892094814a17950f8582d9c2ece09fb0efd87bec2e0e09870420972c43b821dd8b575c77c413621d65139454bae3a2a16a50600877c4fed6776b056487ac486d609fb0f7d8791c10821dc1154b85fec3ece17970eab93ba2fed71df104d8830646f2e0908bbb5c30043be209090f238251c13f61dfb0f4382e1c18621d81053850dae3b2e095733d9575ae10c6150ab6b5c300413a2466b0f58940ac108215ad0f7d857ec180e09fb0efd8281c104e0be704f38735c3cfa5dad0efe829d49559466b8600877c412121e4704a38551c3a8e0b4704fd877ec2ff6080705038209c16ce095705c38329c14ae0bfb19408549c2d6e08412d6285a849f5620d10bca53eaeab5608f2bbd5c77c411e645ab3915906cc12121e4704a382d1c13f61dfb050382d9c12ae0a570b5b85e54ab5708e52af98d19a8b571df10f3e823cc11c648ab05648332411926cab3d1587ef412ae155704fd877ec3df61e27045382f5c14ce2567062c82ce42f4a08b90461877cc16c56cab8f3e823cc11c61795241282d9c3be609fb0f13938c291570c010ef88238c12121e4704a38751c13f61dfb04038209c16ce1d9704ab82a1c170e0ca70ab38295c2fae1527062c964ac2f2a1d650472829c42d4252652ed682d8ab25708f30e8a9b2cc9d062ead0fde584ae62a20b0f06079542c3a2a7fcb0a8785e3c2a96098f2ac55e8ae86166cb312b3892043b2d722b847985744e8566db1281585fec111616670bd25d0ae3be209090f238251c13f61dfb06338255c14ae428aa815c77c415924ea936d85ff2e3be216a50ed29952c13a241cb35e582424db6217fb23325af2e18021e7d0f238551c3a8e) (ReplayFast.packedGroup 6 0xa7cbc9bc2b34f46e09370e9b82cdc13f617fb040387bec3eae1f67271bc589c59825637ac4b9f2c48c6f79870bcc5e8de3f6e0b0f321b5a8de2be21f73055c8bd045b4272e50b5d858242d160acb0f188264450c56437847987c64fdea48970bfd8759c2cae0cb70adb9629c3fe61d3d05d285e542fee62d731eb826bc3aca16af0ade82ae43a662cbd2eb358f5e99ae5cd70ade829b4ebae0acb346b5d75e100215f10b3e8332c3b561f5b0bdd853ec5fa216090ac587d4c10661d73062182e4c95ae1f1d11c9827d42b02165b0b188af8a95af1e9f0eb29f99c3ddd62d786028739417b240d6ae6bc5854426e20b0a66bc270c55c60b730a9d87d4c3d961cfb0ac55a35e2d762b5ea46bc5cec7fa61fcb306bc5f2c5fa140d78ade829b41002167d32ab878a412521d291a5b82b2c3c3616bb3eab85dcc87a209c30ed187b8afaaf1d130bc982e4c3d5e0a6f0468853e2caaf7e570b0a882c43b5617ab05658572c2d761d3b157182f8afcaf167d3e2b8bf44199616cb0be582b2c3d961fcb0b5d873ec2e76158b15718574c70661ee2be2bd2e5c3ea60b730b5c8270c54420be30b5d87aec137615bb056587b2c2b960bcb0ed5829ac16d616eb0bcd8256c3eb614fb0f9d87aac2b36085923f352e5e2b1663971554853eac72f08010af88562c39f60afb0b7d87b2c2b961fcb0b6582eac18361f1b0f35858243c621f490f4285dc4e54e152105dc85d442b0156978f3e87c3c114644b90bb9824cc3a26179305c9877f42b161e0f064787d5c29f608d12a4bc27ec159608270f0d8929ab12f0937384c9bc5a912f0a2734b35c25e11a21f2ca84bc82c43b56409785659fc5e2d765f1785318778ade2f0c010f3e823cc126e0b3704fd8201c12ce1f570f9b8589c3fe617990fcc82e942f2a1ce5268bc28642c327186aa8bce85c11e56517853c82ee28a2f1dab0bd582b2c2b9608eb04e5874ecb1cd61178ef88238c2a8e0aa70feb8242416c61f650b9c5985e126e173704fd8281c3df61e470b2391462a42f15f10b9285824117a46c53ab38574c8dcd741786038f0b43bf964178af8859f439a65971063982274cb8a16090b9282ee42b265327100b825f42a6217e8abf3d629c3eca30b6a3f3c57c42a121609045e91b143ea615d337b482ff48bce20b10f1891b9c3e9228eb0b4885fa28bcf08f305179989c2c5e6ee70fab8535c13f617fb049b832dcb6cd6ee78f3e877f4598216193fba59b9e18821580a373c200441621e310a8a87d242d2215812d1385ea42ea216790bb88798412821db5058182d342f46090cac73c59f49f0e0a9930739c1c2a1cf0ac90ade5839e10020a991ea69191abecf08f30aa382d1c2ff60a071df085adc96457b678ee994e32b6cf4b230eb95ad9e2ff658a6a5b3c791c2a8e536784fd85fecf2cd43678ae69f31afacf35c104845759e5e822d692b335359e92ce09f0bab3c59f412760afd0ae994732f2cf0827049b9a59e29ae5274a4b3dae143be171678ef89b6c42da20908a0b3c26e42c1d7e678b3e822f48d8a0991062185332accf08010b3e824a42a523fd6ad33dd9d49c4e1ef0a533c7994c4ce66a8a933c2cf4c4cf09d325625099e18021df10f3e823cc2f6253cd25ce8f334ad4e1ef10ff987e1c108e0c4704fd877ec2ff61efb06438331c2d4e17a70b8b87a5c15ae1f670eab9629ced4e082d0fde8782416ca1fed0bf682c2c3e16088b0bca87ccc3a6609a10efe99a6c108217910efa82fd412720b830bc2855a43f714ea78e9997ea2ed4f3a4d2c5355a9e11e64b9d253495cec3fe60c470fee93aa2e54f0a65054254a9e2ff60bfb188b50a9e3aca1784be53c77c43fba1fbd0b5e824242da268d330765129e188e1fe72f635629e3be208f30aa38755c196e09091ae687ef2fe4f1f870423827ec3bf61717054b830b410d947278ef88f3345fc216bd0b1e82422e64f763d0a6654c9e2cfa1cd3053282a1416360acb0b5d821ec2fc60a0306395149e3be22f010bfd8551c565a1e7d0fc38591c13f60a070fab85cdc8b514e278ef8826c45f226da8b313c7e8c3b520b251a0a5689e16d60b1b0bf482212e44f167d2913c25cc14061ee2a113c5eb42dda16f0ae13c30043cfa0bfb051387f9c29ae1dfd19138748c2c1a1fb50b61821042f820b98a013c7e3c9f8e57c7050a95d1a9f8f1f71060a853c2af8f3f670f5559f1e158a41c6a3e3c77c4ec8e08f2ade3c27ec2f4e0a44a5e3c79f4b68e0c0734748281c2a662506aee3c30043be261e927b49a3a42ff61ef104f88551c2da209d138e3c24243d620840b0e3c7ed4108141c79fd491d2469d15ec7ada3827c43de216d1328d55b1ec08e1772b363c77c411e615470eab832dc5fc20c7d0fee820f4cc8d42c7ada39f31e3be23b4710a39951c13e21ef10bfd8551c3aae2fe1063e8562415920908a863c7dcc29e60c6315d38278abe8f0bb50bda877f4186a0840aba3c24545f5a097b1554920c2b68f754706005ad1e3be20be70ff3827ec2ff61e470eab8bf8418fa0a3d1c465d51e29c216e104205951e29ae1d3732235e51e3bfa59478ef8823cc3eae14d704fd85fec12ae1547065b8bf8418fa7647851e830f4cc8f3fe104845191e29d21580bd23c2004199615810fa8832a4f6a1524796d68dccac48f0801046882bc4f6a20aab0b548dd42e88f15812a23c2ba415f964478f3e9811c9ed217730b0687834198609830efe5811e6ce61e7ca023c59f43ce6097305698b7329f0f08010430859842b016787840085cec65e61fcb043085984519573878f3e823cc2a661e333ec3c77f43b261ff2b6c3ce144d3514d87b2c382cbc163a1fbeb2c3c7874113a172ebcc3c30043cfa09190f0c9c61ec0721dfca8c3c79f414d216692de95fa1e3be263b1158885fec17f60c4704f887bc4a0e248873fd294a1c4ace4eb0a943c77c411e609090f238251c13f61dfb04ab8295c18fa15ed05c5856f2b10f571b17999021a910f179517938c4daa10f1f0f04e68223a810f47070bc75fc1e2be216bb0f5d82b2c3d96))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1ecb042d85aec11b672eeac8fd25242fc616bb0f5d82b2c3d9616eb0ef582c6c39b61ddb045d85eec18d61d6b0af585d6c187608fb3ff7963bc2cfa17cd220f85d548fde0afd057287994ac927a3ca20fc200439ea1e212f37829043c821d8d1b009b82441697fef840085b943bca47ef0e7a8788490125e6ea3f7d27bc10017bef84718552c89de17e30b5d87aec15961ecb04ad87cecdf920c8f31c4859743e8a1d450f078243cfb5e2f00a4f7c5d543eaa3d4b2f37827a418421e38af77c7fdc2b1e0b8f043b85c3c141e5d2f0612985bc101e16292ab75cbbe1002167d3b2482bf43e6a1cf50af187d542e1a5e6f061090b3a89df4949040a97cbab1df0b550400859f43ee616b905319252417c61cf50b5d87aec3c421f35056587b2cbcde7b710ed5829ac2dd6093b0bdd853ec2bd60a410f2082bf46c0243c8aab7c232c3aba7e4f3f7a92d9ce31a168f30575c5be18024d170f3e585be5fa216b915105f9be2f464edaaf37c20043ac2237b0ac05d9be2d7261aeab37c5974f99d666f8e78969bc15e17a6f860c90a9ab4df08010af8875442ea22848a937c7f7417260c6ca137c535c5982424eae37df93ce31a4b6728575d1be3be21547049382a9c3ece17970b2b8755c3fae77af2fd7901be12127faf8fb2975c2bf5f1df10f0485694d27577af847995f9c3f7a1df304729243c2a796baf85fd88274b65d73af8400857c43a622588a1d7ca6242b017daf8bfd976be3a2e1dcd3363536be29ae1d37166082dcc2ee6424f0fc982e4c151e2bfd05988243ac35f08010b3e8a884855e2fad04bd875ec159615cb042d874ec2bea09f50baa87d5415fa16b50ac050abe1002167d24a4857d413ea17550faa856042d6a0afd049d82b2c2d763d2cb857d2524af9d50afbf7a982be2ff617970eab9bcbabe5f53cf0b3e5bcbe18021df1188b9ff3ca5a61ef127749c71ab65f1efb0603827ec140e09370e6b92f3a865f09370e6b97b3aba5f16b92c545b4be3be208f30bee9e93aaa5f09f50f9a9caa28a5f0acb0b5d8eac2b25f2a211a63940ba925f2a2117e8940baa25f167d211797f3c15960aab042d928bc5fa216cb0be587b2c3f9608db0b9d9df3a945f08010578857d43e822c36a117c59f4e85e0acb0b5d821eca44d742f86658bf44a05e0a5b0b2d8572c179609bb0b3d9c89aa05f08010afa9c32413e97fcf8eae9d9d2bf9f167d0fad824ecef9f42cf057e55f3e1002167d0afa827d42eaa1f5528e752f3e14ba2cc134a754f3e10b60a5b0b2d82b2c2b960bcb049d825ec1376167b0f399c73c3ee608d3355487b8ae39f7227057e5473e116a41ceb0e7d4b4cb10d41cf8f9a8de02fd9f4665048457b3e5982794eb767d4b4c8e0d4ecf855e823942c660a4ab367c8f5c163546cf8f3e9709c3e461d830f0652b3e2ff62b110f0494c3caa2d42cf8f9a87d32f99f716704f85733e144a7cc6b667d4b4cae354ccf8565825ec5f5954cfa3e3831f2c99f0c530bee85744b19f35e1051a88fa2919f167d0b5d9fd3c5ca160cf8ee287f142fdd7f4f840085aec13760acb0ae58332c29d60a990b4c82ba472a56b4f8fd182aa47e21734f8400824ec2e760acb0fe5823ac10b617cb054c827d4963234f2a2a7d545c1211794f85b99653ee29e1772b4a7c2dcc929f6e4f0bb95c53e3cfa08f30b19824ccfb0d7e4f85fd8c45ca3e96e4f8f3e823cc3f260b933327c77f414661ff2bd27c7ef42d7a0abd048487fcc77ce0b931fc85093e3cfa14d70e9b82dcc2ee609331e605513e2d7609bb05658572c127614eb36515213e2be2093b0e9d82b2c2b96169b0bd5882c462894f8fb5c79c43aef1f7a3d2e6b82f8c2b760bcb0acd89dead71f1df104c78543c3b1e1f0f0fdb85fdc2d72530f056685734111e7b0f04319263cfdea08a33b475263e3f4a1de30b5d856ec15960bcb0ed58566c194a2f28bb47c5e543a4a15a50bc4823cce31a51f50bfd85a1c124e0aa70eab832dc18b250630fde82dcc3f160937059b93a0c13f608070b0787d5c2c4e7cb10bcc8778cf30e16bb0add8243c15960bcb0432882a2f61f1f730af9825ec159616bb3c8754c3e3be2214732a385fec3ece16570eab8bf8418fa1789055e9a4eaf21f0acd0ae69a43ee4ca1de2a487c56942f29710f8f3e87dcc11e644b705668263c2a1e1d8f060782c3c3e1e1fb70bfb95fdc17ca7ef538c6947d496ee08a30bfd82dcc2ee61657065b9629c3a261ff30ade8202c3b26179305c9824cc2be61e0f0647877f412f608d12a4b87d5aafef1f732dfb996b4c7ee08f2adfbc7dcc11e609c321fb857ccc7ef080b279b50fde100215f10479825ec2af61d7b0bbd82b2c3d9615cb0fe582aac2ed6171b0e9d87eac606620b10b04902dcfdea718d28fa92ddc3f4a17fb05b985dcc3ace1657065b9629c3ea61ff30ade85e4c17261d330f078323c121e1ce50468878c417b217710f42858847e0d40f78b5d8778afeef1f73057985bcc3de60a8b0a799c2dc896e0acd0b8787edcdaed4b77849b82cdc13f608070fab938dafaef3033204b824eadaef1f0f0bfb982dc11e64c77279b858f4174a44770bca857c411464bb7060287594db5231510b0785fec17c6213739728595c3aae44b90b5d8582414da0acb0fad85eec29f66c77bf33820ca98ef08f304e19dcdcd76e1ff2a23bc79f416ce17670fb38539c13f61dfb0bfd8281c18ae1f5704db874dc9ed21757262687ef43bfa09330ade5aede936e4bb7bf7a9c634b12e747505b985dcc912e1f530bc985fec3c1e16570eab9629c3a7a0b252b4b526dedb527ef538c685fec2cae1d57225c874cc16e60937059b827ec100e1f570b13958dad56f15f1049d854ec3a760acb0f658572c2d3616bb05f585eac2a2a2a850ef1512deaa2e17fb0ff385c3cca8e1f0eb85bc5c3cf66e60b78fd2902de11e67ef50bca82e949e6f1ff33b9bc7cdca6ce0cb6b39bd0cdcd66e1794bd9bde4dce3ea5516b59bc77c411e60ba50bc489e32c66f3161053e50cde11e60b670a73827ec140e1f370bab87fcc2c7a) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xaf1055582b2cf48de8419b798c6cc68d1c8418b44854542dba2650d820c59f412e608931e3482bf340830afd6020c24ec3a760acb0ae582aac2f563468f7c0c7b34b9aedb80e7c0c74dc8dbd8f818ba885aa4f6a1b78184e690e7baf0308010af88dbcc39e20af1049885d042aa24abeedc0c20043d9a57c724a48f33c2be98b818f6695f1be70315f152c082bc439e20b5166c09e91c61420acb04a4823ac2d3616bb1852854539b0308010af8874842c620a990b048b28c11d5a5818400859f4155609ab056582f2c1996093b0e75856042d320a9905549511ba3030bfb05138535cf9622cc138b785e63fd030aab042d928bbbd031ecd045a827d3dd0308010a6c875043eb18e818400857c4122a2fad04bd875ec2ef60acb0ae587f2c155609cb0fd582bc5b1021cf0e540c77c411e60b9d2e906ca06100215f16a40825cc10f61e7b1ab482b2c3f961f5105a88332c3b5615ab0ac085824416238dcea40c20042be208931bf88eb2478d237311464b62063ea2988185a88a123d103b0810f66b400391031ecd0b9a9b8a3e10373af0e786c2063d9a4a30e840c7dcd8e0272bf04b98c13c3e2615f328e8b7c063af6177b05658572c3f960aab04e587eacccddd7018e86827343f6e4c9ed380df95412e5c701843d879ec74ae0acb0fe587724199615ab3be872c063ee6295f1acf857c43ee6087b063d829ec3cf60acb0f658572c3f961dab040d82c6c11f6099b0ad5882c5d20215f305328734c2a2a17250b04878c411e2651705427a4062be21f130f928218c2a161edd3d5c74406196209b50476784063ee6097b13289a55302031ed10568957ac13f61ce705f39c86b5c03167d066585f2c15961fcb047585cec2d320a990f549c1c30c03520379007e80641625246dd00c77c411e615470eab88f042eba1f5d05de7c8069462d000d900c5c4c194a75d0c900d2e75a8020bb10ad88210443ce09090f238251c13f61dfb0fc382e1c13ce7c1b04f87500611e61ef11e6687e1c188e0abd04fd85fec3fe61e4723937a00618021e7d0f0697d1c2c19f0018ac7a80036003089d6800c25cc2e2608932532680063be208f32dff85d743eba67ff317f85ef4132a65feb3ffc2e543d2a65ff05de56ffee7fe1e952d7f88f02e7ff1e7d257f967fc132a1d230f919e51adbff1629041287bc2ebff551b05f1557fe2ff645feb2ffd397c3aad45ff865b9ebfaf3ff74170420567fea47e42df160087cdc196e09fb0bfd82f9c29ae6f5eb77fc303417ce1fe704fd85fec3e6e7aff96009f57ab5ff1e47219f8551a95ff42df307f5cbfe2f564f7f16d058bfe3be208f30bae87d7412de08ff0e7f856fc3f7a15cd04ab8755c13f617fb0f7d87d5cdefd60ffa59f9f57cb28e17fb37bfc7f9c81bd4f7f9368970c2eeff0c010f3e87e1c104e0be7049b87bc413e20b730ee082f0417320a0d056182e143bda0a750b8c8779c140e1fc6bcbfc30043be208410f7d82fec180e68e935d7827ec2ff60a070f4387e1c126e0cb70e6b87bc413e2177306189ce1ce29e1e092a46509fe18027dbf27df8210454e61ed1053487e1c108e0a470b23827ec3bf60807050387d5c3b4e16270b9b8adcc4e8d4fbf8f7d82fecd75e09fb0bfd87e1c3b2e093704f885dcc15a217930a9e98d7afb7f16a70f538269c13f617fb040387e1c2a8e1ffb26b3566fe3cfa14d70e9b93da4c08e15331d3985dcafd7f7e4f3f7a92d9cff9e718d0bfd87bc413e217970b2b8755c87d14abf9cc385822e57f093b0e9d85cec159615cb0fe582aac2f5617cb3337552fe3be208f30ef9830f4a1ce1fbcb45fc30043cfa0c470be38289c29ae1d37244b97ea43de21dfd0bb9826e42b060b990ad082e142e314b3f8eca8b0043e6e0cb7219fc27ec2ff60be72b2f5b4fe3cfa08f30fc982e4c5bf9653f8ff39951a8a7f17dd0eea829f43c1a3aad0eab5c4fe3cfa1f573f368f982827f424f0bfd832dc2b6e443f3f2f5d8fe3be2214732a385fec2a8e1d57063e928fe157a16bd22a7548fe2b9a59473eaf90b7c2ff61fe737af530fe11e6177305b982e4c7c59443f8ef8823cc157a16bd0ff982424172643d0b01fc79f411e663df0bb982dcc3f260b930efe8aff43eae08d704fd877ec12ae1e372ed887ef2c7bf1e7d049b854dc13f61dfb0b8b87d5c152e0c2d0efe87e4cb3bf0a3505d65a77e3df60bfb060393fa413f617fb0503824dc196e1cd72ca75db7e3fe64adf3a3a877f28dbf17dd319b92f3ab5bf17dd0eea82eb295bf08f30ba58752c3fe562dfadaf90b7e17f622990bfd8551c196e47c717f05537e3ee616bb04dd82b2c2b96097b053d9afaae1bf1dd51f1396ea2c1bf17c526b35037e3cfa5b5f37329bd7e18021e7d0f068583417aa17d53dafd871c3bf95b5fbd2f83002d6bf5b470ae682fec2ff67d5eb1afc77c42a8e7ecebeafc551c3aae0cb72a678bf82eabf085315fe5557e47ae1f5ab2afc53743f79455f86119eceaf2bf15f10abd85dec3d961fcb046d87eacc1c61608bf2fc23cc3aae0cb71a335397e2ff6765f8ff39597e8d9e2a96b32fc28cc3bf9465f8f6e8542af4bf1ce10f7082102d4bf0acb055d5297e3b461de2b92fdaebc622d525fb474987a49acd425f8b1987fcaf8bf551715885717e2c522b0721635317e12ae1d5704fd85fec3c8e785f8623959bab0bf4f87054c9ae7c2d31705f8f7d82fec180e09fb0bfd8281c126e0cb70e6b9811cd1d2177337279c53ce8dd6b9f8400873c415e21d210ba085602873f08010b3e9167c10aa0c5f229d857d2ab3f162935b39f93a8b3f0c0f354f5e67e18321d650bca82d9c3ece09fb0bfd87d5c144e33c0af4fc791c2a8e0b4704fd85fec140e09370a6b85adc979d6a9f8fff9327c3d9e0b5f0b5c9c2ba853f1f8705a3959bab93f1fe516168beb2993f1f190a879e27aa93f209d16005927e3ffe152d0eee5e27e2fee766f0fd08743cbdde0cb90aca876542d2a170f20b38a8843fee158f05c785a3c10ee0a0f10719c9945b42080f17a99efbcb23e2fad04bd855ec1596) (ReplayFast.packedGroup 6 0x95e10bfd8535c3a6e2cc10bb98744c164a55d0f6f0d059d40c28b810f876378615e21cf10468a0384191d95e1a2ff8a373cbc31e0f75708323d1d02b1e178f096d7ce7fe763f0547a090451ba0be2f8f0fe7043e1db1e18400828043ea20af1602082aac2d561eab056587b2c2b961dab05b5877ac10360b1b04bd853ec18d6099b04dd82ee535c241675030bbe043e1d9ae1de70acb83d5c366c7062985fed15c314d70e9b8fb0365c315f10b3e87d4511c216090b3285455358209e2de70c57c501c20c8f474087d4415e20aab0b5587aac15961ecb0ae5876ac16d61deb04bd853ec18d6099b04ddb43842c1288e18fb9822941822c840e870c57c43c6209492c68a2b0413c580e1b36385fec9b5dbf618400857c43cfab8a172a0bb585f58236f36c9082a3c39e283610f07a518546c217410aa887d44730e16090647878c4cd8e0c53048785fec77c216fd275368d861002e0610ac060d86e57e8f8104688c6cdfb82666ef6b0c20042cfa160f5330831e4e57e87a10487875951f02f1610e7888bac1356158105e5873ac2d320a990f549511be2c308010518a05843a42cd81054c875445ee5816184009891c2b020c8f066599b1c159617fb047587a9c10ce0a990fdc82da42f09a66184008783d24c20a017a208323ccd8e0c530bfd8535c3a6e17733023a50843e1d9261c6308332c15960aab05788254413c6f38139328323c2fba0c532c6763186100215814a30a960439e194618400874c43a42153166c082a3c1532090f0e75874cc179609ab057882d44191e66c706299bcc3c0c3f3817ee0681863be25b5f25679d97bff4308530bc99993bbf4315f10fb985454410217250af9858243e7a4b96ebd0c318cc58997a184dc873bbcf43df0104bd69e86180e3a8711ad61e868a2eae0178906ee87c6422e8eedd0c21ec3cf60acb0fe582c6c2b568da137546ce8610c61f253d6264e87848216cd251885aecb2e209730565afc83bb432ca70f699b61bdb4308010f208edeb9b436e650f3e636863cf208f0fad0c272c7ac2f220ead0c5aec13760acb0ae5824ec29d634b2fcd0c24ccd3bdb9a18400830843c4214ccf4d0dad3c919da9a18ff98318ced5189a18ef8824242a127f7727c764686148208d8f0d0c20043ffe324d7350ada8476f60c210b10878845c021e390a66859941979b6a184008250414821d8cf350c7dcc14167a3d37048b2a3f5430bfb0bfd9f17c562208e5190b6aa863ee6097b3c9db8403e54366c70bfd82fec894d92a18b3e8542dc202097d056a82c0d914209590ec6672863df60bfb0603827ec2ff60a07049b832dc39ae2cc10bb99ce1c16e584a18facbba043f51b8a18b5d826ec159615cb0665bb903914316e50ea28331418722ccd0ff4642878e028a2104b9882c4631237311bf86fc862da61cd325e067c8618021e7d0b34829a4f3fd8f218400859f4756216bb0f5d82b2c3d96095b049d857ac121a68a90f9aaac83d643d00131c46ac863c420afd2f378790414822a00e990e5084142a9d20f190c5a6c13360acb0ae58332c3b561eab3337674863d9a494971106b4862ff6cd2185fd8289c29aec120da90c79f411e60b730bb985c2ce70e1ff34c909997b724316c10402764878082e840cc90c79f42dfa15830b8c8766312434adf0bca7c486b1ce1ceb05e5826acccdde1218f6692525fc41c1218bcc9c5bc3f31fe218400859f413ea15f57ce087cd43e82a040c710f90845fa20c610b658272c2f961ecb0ae587f2d7841fa2185fd8289c29ae46993cc39f2c354431d6510d67288610421580c510cbf45a101f221d7e087dcb64430be31c488f78b244355ff178078887f782552ed110c300419420aa105227f08619420840de10c74ac11b6155b0b9d824342be2167d0f66908bd7f81d421851285bc328431eb96de079086100215f10b3e87b34845efe810565854ac12b61f5b049d8243415fa512f27b687cd4169209f50ac88596c12422be2dfe0c2bf4a25e4f6d05a4856435f830ccb0be582b2c3f96087b0b9d825cc88623328d3e0eef056381c7c18b6887e230f8315a10b8c7ef06544234c6dde0c552d5d81dbc18b3e87b349292592f04fa9cd3cb591f3c184fa940bcb591d3c18b3e87dcc3f461cd916548540c4fc9fdc18af88332c2d960acb0f6582cac11d608ab054c85a646a421769047485ac4f11a0bf10a687e7061002167d0f66925251682492f20e7827d313831fd10b1a831b363831ecd68e0e9b04e55191c18fb9825cc3ce640470b8999f6bfd831ecd23546fb071d82167d0be58eb247da5aec18f66ba204c7118ec18b3e8332c1596087b04b98280c4911a6c18f9a8839c13e986c18b66bc803f583f14159a06eb063a1ab780ed60c79ec71a19ac1c56087e8c110a1ee9057e62b062be2167d0fb98242c3ab216390af98da841692158b5e60c290c3fd1dcc18400857c58482555f0b5d87aec13760acb0f658572c3b56175b04ed82eec3d56ff411dbd829042c8209410478824c42c120add3f8387634195a0aa50b9285e8c1325ff418400857c414420c210f10823c416a216090b9e853336e830915105888a0d8481e74184e69327b4e832fd163a0c7b34544187418f668fb8bf683085b0b2d82b2c17961dab04d5be80396832af3246b62d063d9a49496f406cd062cfa2d511b798572c2f5609bb1058873c415e273af066585f2c15961fcb047585cec15321699047495343ca83091517d6825ec3af60acb0ae582aac11d609cb2c2f6a50611460c2505b9625061742160cf8a0f5e042fca0bc92427896cbc2830a630e6c685062d9a2a2105f185aec13760acb0ae5bb9063b561eab0a75a39064162585efb20c20043ee616cd251882f8c426e7e6f04b987aec137620b10f658572c2eb60c3b0f5582bc42aa215410fa0876341416649ee120c5b3417c582418b5d826ec159615cb0ed587aadf401ac418b669bb6b9883b44135e863106184a41f4fa20c7d458881b441848bb51064a420a7cca20c7d446ad2c041582071107708220b106548e61b7083))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1dab0b758206c2bd6091b0f558566c2ff689a10bcb8595c3fae0cb70bdb821242c12da717d3887d9504e21d2546207e9c62c1e08651ee2769c61002090f0bdc82d9518821d254138b0cc43c1e1d51047885de41442eda0c138c2f6410b2726529c4771c61002167d0fb9afb045fa24f870f8785734111e4a3105f19f9bcaabe93a15620a1b043ce60973538085aec3d7609bb056587b2c2b960b6b0b75877ac2c76097b0eb5857ac2eb60c3b70d0821650f6215f32532881242d16150305f4ae68523423296c3d8c7dcc2c160b13425076ec63d66718d44d08228c3eca7faf5f688c2dc3f7a77af54a085dcc2c660a3304d692f3c3eae08d704fd877ec104e0be704f385e64141a0a19053a796c62d729eb0d2d8fcf042cf9c5b18400857c583620af10e78854c43c6215810aa8858243b560acb043d879cc12e616d33d60706c62b561fcb0f3d879cd33220972cf58c20042be296b1042883144181209cf05e79009b2d63098f0ec7a1ac34d6308010e9087fa30d63170f7718828542dca1de5040782b142a8a17450a87823cc141e178f04878783c92929ca1409887434e15e2a2105f187c3c2d7609bb0451966fcb6be0acb0ae585fec3bd61eab0aa387d9c2f2e16570feb832dc2f6e893105ecb0cc4162a72657398abcc43ea61d330f1982a3c3fe6538d04059e8f35e63a941049b82cdc13f608070bd38589d3661e73184008300416d21e190f1c821043d2266e6cd98c200418020a4505cc828c411520a6927e3882d410821541651070cc63be2f531462082d942eca09092c53856f496ee1d3354a07d4c63cfa08f3047187454134a1ea531af87fcc3b7a24f30f198292c166e176304619bdd3126341670b07875957da28c4154a085dcc134a755ec098c223c2b9a552f0f87778c63f5e15cd06377b8c6141e150f0407bfb4492922a210400857c503a21f0f0ae68223df062178f0aa58bac4649a7e6f49d0884ddec824a3105f182bc439e2160f20b38243c2b021e730b5d87aec14620c190b1887d4c15961ecb74c8858242dd615eb0e9282c24bfa1f8318af8859f43d66e1d10565876ac16d61f5b04bd8beb417c6a1410f5d826ec2b761ecb0ae582f2c114615eb05cd85d6c11f61eab0acd82bc439e273af0547ba744b6beadd120b39c99547a216092c68878c42c621e490aa483294b9a214cd0b2187fa347a315f105f885c2416121f090aa8b4f04725220b4d6e8c57c42cfa4b6744d0aa74410921d250b049c99416a20b090f84855443b1a417b0e6c7a747f34268e8d4e8c57c496ce89a14620821243f4a32390b04787462d76a1d1b9328578b83a309b95f6860746a05ee120ff68c2454b9adbed1849b82cdc13f608070fab8589d82418ed18ef885a942f2a1f650eb28242410f217d10bfc61b46141e150f55686eb4629ae1d372b6366b4618020ac15c906ab462feef2d0e568c2b145d6208f0f968f0d44102a0a157a688203bc5a382d15168c5fec17f6fd50c168c7d9c3aae2fe1063ea73463be208f33e2f8ac4418962816fa68c2b142a8a17450ec785c3c131e178f04878783d4f4290d10f87b5c04111e594722ff8b30561a317fb0e9bb4d4321a35b5f5030994fc428e73ff0451878342c1a41670bfd8223c3aaa0b3539328755c5fc295e1063e853742fc62da10e9e85aec3d760acb0f6587d6c2eb61d8d0b0887844e64dd3518bb982dcc10a6a3518bc98aff386a31d8f04c7af543faa35b5f3b2f6f546101ed9910fd085c3d2f22f1510bc78552c2d72bec117e887c3d52a217fb0ff38535d3b225c2766d0830d43c19a951b363a5785bb220c8ef8a8c20052ca2a6510af28beb54f42157b0ebd87b2c2b960beb04e5856045fa21621061087c3d40c21e3920b3659461972718d712869947a4a220b105e4877243b561fab185082b2c3f960c610b5d85dedcb221f0ee928e9e85b8a2e251d030947d43e1e17fb6b80917fc111ddc51a0b3bd1442ff6653f0f8787b3441c5f45184008551c3aae0cb733638bf848bfe95e1063eb2a04191e14dd39328eb643a7a0a8f0bf18588414420c210f1085aec3d7609bb056587b2c2b961ddb2e68823ec3d56176d06528542c125a08f0cbc8c200418821e610b308790414821f0f39ff8223c2d729d910bfd99b1d2bc20c8f6ec885e3cec7e0a8f16d09c99441625c9f6e60776462a96f200cec8c300417f60a270ff38535c8d9e084166d0a25041731e591d3d0a8184ca7e0cb90bfda57845941d9918b5cbc643332316d32db07a6463aca0a450bca8c0442f4df1918600859f43ee6e2115048831042e1e178f0aa58c9357d82944117588583c191e66c70bfd82fec10ce08416148882c43b5617ab0fd582b2c2b961fcb0b5d876ec10f61d3b0bbd825cc6d3e15f322188c7442b25c2918b3eb420415e21cf10f07855441462c4910ed582b2c2d761dbb043d825cc6d3e31d11954712462be21df139d785824151e08490f188243c3aca1d19052285ccc82ce2cad339b824234123170f4048702462a96178ec048c20042cfa1f730bc78552c649abec10b078560410422eb16588882c43b5617ab0fd582b2c2b961fcb0b5d821ec3a76177b14cf72c461802d0810578873c43c1e09510518874c42c62153105478243c705e1d650420857c482ce0a69060cbc44412761d3b05658572c10f617ab04b9879cc2c121d130fa982d44148a2b0d06477c4462cfa1e7d73088323ccd8e17fb05138219c29ae1d990522b36842a861f530f879ab443ce6bac105fe891a415f9e6118b3eae8442b562ab10fe5b6b03742315f10b3e82bc439e20b510b18858243b560acb1074a48466e620afcf108c5c3d6fc217e51058876ac3f560acb0fe582aac3c3616bb0bbdbe044594295e10bfda9e843fcef1e12daf9951bf0231e7d1650a57842ff614d70e9b8b3042ee60b730e89a3f843c1eeae10bc98214c191e2bfd0efe87d44121e09330a7882cc4151d8fe18ba8856a439f1b7e1dfb0a9e85cbc2e32173d08beb51bc20aab0b5587aac15961ecb0ae5876ac1036091b04ddbb7845942) (ReplayFast.packedGroup 6 0xc2a98400857c5848216bb0f5d82b2c3d961dab0ef5857adc8522a9766d0822a4a30e17990f0782da4f30e090f33b487a44132215810b04858442e4ae140d854c5f8c5e8208633d1e782a63be21fdd0f2987ef4100a16bd187477ca617ce081704fd8201c3c8e0a47306f8783c1526b3a12a6f8243c8cb215c50f787eca6121e46590ae292e75a801eb298600a48043be1cb2984ca8b0043e6e0cb70b5b827ec2ff60a07214f70ca617f6549f62447f4a7b052164b04ca87654580208cb0f9b832dc2d6e09fb0bfd8281c3f0e082705fd8535c168ef129056685c3c141e89292daf8bccb12534b3f17997c4a63b1e17f704c785ae42a1e170f0507bb8a43f425b5f68e087c3b3c53311704077b8a7cc524b9d306f959bc2f1e1e0f064787d150c01e629840785e3c158abec117588c05c426e8e4159148bf44cf8e6ac92d5499aa364531f0f7c14928c4fcdedd910f39825cc2fc648690b5d87aec15961ecb0ef587d6c2c76175b061db8685c8532a9766d085e64e2de160efc14d2cfc2b9a088eec14f14242ce21d8f5d8485c3c141e9028f814c277c13c215cd377f640a77b12098f0b5cb00a7249217f7432487c64100215f10b3e87dcc2a1e1f0f04128573413c2088f69248a884162a416716d088a9ce4ca2f530af185aec3d7609bb0add82b2c3d9615cb05e5830ac14d60b6b0ef587d6c2c7608bb04bd853ec2bd6175b05dd8226c12d6159b17d6b9525619215810b08abb24132216090452bba04416a083905d4823042b521515057e9d5543b1a1d4d0f6e94175c20215f30ae985b135d9308010af8859f43ee6e2c90b0482294416a0ba90460856a415fa1d8d0f6e82b742be65cd10ac98799414861ee9043985b147b89e2c98af887dcc17e216650f1cad324194a15f339729f99c117a1fe90f8287d23699308010b3e87dcc2a2a20b505d4823042b520afd0ec69f99c14861ee90af985b1414160872d864c20043d2297490b32878e416d216e90e908243c3e921d3d0b9e91964151e1ef1213387e1c2e665bc6cba4c57c42cfa1fff0b04822943c2220b549a482bf42b6a09e90a668b8043e421e430eb6832f3269308010b3e87dcc3b521d030a81876343dba15f32e68879942dd217210a8a85b14299a168b043979526100215f10b3e827942fca81490ac087a443c7209e90b9082bf4299a16490b04874243c221d8d0e81882d3029308010af8859f43ffe1611105a82ea411820afd0ec6874242f9216490524853342c861e38c324c7c6410021f0f0ae69c9942bc609bb0ae5858ac3ec20a010bb074926b8de61cec924c59d42a1e17f77ec482095ae0249497a24a04c45f5a2a210ebd89b454b61f4498400859f43f42f7890aa58beb42f1e097b0abd875ec16f60acb0f658572c17960a2b046d874ec3ab6090d6fc482bf417fab3892f37822d4b3e1df89840087cd4859e1cf50610825043ac1f789cbc4a3c243bca8f20cbc4d14bc1002167d04ad824ec121a8b8904a0873d43e6a0afd05feace2317135e6f045a9b7c367131e7d06208735439ea1735054794f3491c5fd89fde0b4c837b1397096ac487e84131e09e10f87aeb04111e42df188b75626104ac48952c479627a51209f0d2c4c543d7311c5898acd82f2c2b760be2dcc4f7224131e1f0f2e67bca84d99e178f06478552c95fe088f6ec8877943a8a1f4504878783c82ce2f015184b0904e4ca17fb176085aec3d762fe10e9e82b2c3d9614dd05b5877ac2eb61f3b047da4a841126171370807ca26fd0e1d15121b74a265982177305b9a7424d17e0853051997d9cc1bddc898b3a8263dd1121e7d444485e3dae021d450fa28223c121e92210f07712263be21efb121388a6413f60ac921ce7a2262fee1e7d4784a2227ae02088f2ca3917fc598217fb19439a2fc188e15c70e9b98e3413e29d0905b9857e440a18f098bc788a9c2a96eb2168e065c26197231510412a0b45f54217fb45846ec26159a95e10bfd82fec3fce14d7598462c26622e51f530e76cc262e1e0a0f179985b357a11a3098be2bca8413e281010f786f42681be088eee84c2a9452a19d098600879f4912e15b916609a2fc16e616fd056182e643b821d68e284eefc42c8a1d8f0400b98243d7216150f0a87b942a1e17f704078263c138a0c2505e28243c2f1e1e0f60d8bd68491a28a216840bb684144216210478b6e8416f20972f304e2024159a95e10bfd82fec3fce14d704078263c2fee150f0b878283d8fe28c0904e283094178a090f0bc78783d7d82324d6580a4284111e40df0f87630263f4209c5061282f14121e178f0f07afb0596022fd104479cffc3e1d98098fb988205bf421dd30af962026131ef0098a8785fdc2e1e0a0f0407b1fc4184a178f5f60884dc416209c505e28243c3c1ec5b16580a28843f42088f7df887c3b4fe32a2127c371fc62a9687f1861285e3bf7e315cd39ff6efc70da20acd72d887e842fee098f0a87a4fc42c2a1d8f6cf864fc63b1eedf0f1f8c26e4a3ea7ef55f6885fed52820927065ba87c3dbe3080f6cf8a9d043e1e15cd5ba08223babe315f10fb98545418ca0a6542f8c58242be61edd2eb5767c62e1e0a0f0407bbbc43c2a2fad53a0825ec3e1e0acb0ae6b874343e30c190eb29e8c43c661533062c902dcc22deef1f478820542dca1de50562823142a8a174553a085e3c121e1e0f0f878228d394289312cdf85734574217fb05f1832dc2d761ebb056587b2c3bd615eb3932b9cc5c9e20b9904138589c13f608070fab82cdd528273870bb9793c610020c010454829a439b2084105208208476f5e8f18af887dcc2d72dc710bc7a9d043e1ef5710ae68223d4282555f61209059c2d761ebb0add8b684e4ca0acb0f6582f2c2f76097b0a7d831ac2bd608fb0acda75c526e215151654859942be6160979b8c7b7566e31e1151e885a2326e315f1057282294194a160913319cb94d8ee778eceb8c21942a2a08a506529a8dcef1df5718af887c3c2b9a088f05f1a85042d761ebb04dd856ec15961ecb0ae582f2ca3ea08a325b39fbd4e31a)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xabd8cbecc573414fa09570eab827ec2ff61efb0fab87f9cb68e70ded5ecc30043cfac5d97aecb0f655bb21e5504aabc0a42dbdc3d98f3e823cc2c2609130b5f96b7c2b9ab458d6ecc283c3e1e6b5f7df87d7663cfa08f304d18568c197e15cd6620717662cea158f060782c3c171e170f0507bf4a5e3b289d9985385e3be3b30a2542ac82a3c2fee150f0ec78263c3c1e2a2124a485cd58db20b452a2782f8c5f5a097b0ebd82b2c2b9608eb0e9d9b28b8db3080135d78c45d0cb2416717a982c957eb216f56a6c8252c122a2fad04bd82dec15960bcb04358766c107616bb0ead8578c121a1fa33caf8575416822f20ea6cc20042cfa1f731d588b4b42d761ebb0f4882b2c3d963ad9040d825ec2bd6091b05a0856a43e821cd519008d80415fa52670af96fd6610021f7355ac8eac45a5a16bb0f5d87a4415961ecb1d6c8256c3eb6097b0af5829042b52090d1b0096cc41699ab598b3e8beb412f6157b05bd82b2c3d960bcb0515827ac2d7608db065d8756c2bc6090d0fd187d34169a0afd0f48859b48a021e430fec991a38ab371bb05ff6156611e615d132678314d6cb217fb04638595c3aae0cb70adb87ef5dcb2635f0ff987a943f120b8b0bc6875cc50c25654f72cc2694a97e56a96a1082e34fe4db6598f8b85a5c185a1facf32cd86ec3bfda659acef8ef838cb309d12dd8619663be252d330e79ff3cbd3e1ef128158242394b3314d0fde629663be208f30ef987f74fcbe16bd048482e958f8182598aa38755c196eca80ee2cd29a4ae759c59844eb7643d8b31f730b66add04ef1e14f3351b6d167a8820a96ea2cc77c43a6e173731d885fec140e1d570b23902c3b0b31fb70f8794335fa51a8598600877c43df61e4738e36c16629a6538ce82cc203c193a178ef02cc77c42a8e0927055387d9c2f2e1d570feb93ecc1211af99863c8bd1b9f3316757e0c8763d6f33098f0a87ab6632f330c010f3e82fec188e16e70af387f9c29aebad127b4827c43de2604751cc821043b420a0d04c1874d347330c010f3e8760417820a0d0661829d33b33a7f174d0b09035b3345057df88223c2d9ab5998e86a5a641372b8990b38a1fc50b331df1047985e3c114651f53f7a92d9ce31ac1d10bfda26842ee6092705538599c2f2e1d570feb832dc3c121f653fd7b6ec42f2a1fbd0b859b2cc18a617a4cb4cc5fdd2632080b0431a62643be2160f055cb09042b760bcb0acdae2642ce2b7414eb8a1265c5a2178f04878228ca3ea7ef525b39c6342ff689a10b3385e5c2cae1fd7065b85edc978ac3310f048b79b09330c2504e28217b71337f3169248203b313308010af8859f43ee60cb91510884dd8482555f0b5d87aec2b76160f056587b2c17962f5362c4832943bd6097b0635857ac1736175b047d825ada6321515443485994141616090f088d8042d121d8d0a81acc662e82234ce98cc82c5ca919319d70c832e42d2a2a21109b9710d8482555f3d1e85e3c2d761ebb0add82b2c3d960bcb0ef5824ec2f7614fb0bad825ac2b36160f3932879956232b7411654a75c526e1b1198fff87a74101ee549059e9ed9c94ce090f0a8a82ff4164a45270f076b8670c3231510bc7b0904184a7ebf0add82f2c2b36da190407618663dca7a3d0f328583bb43316715ba0b08642c1e178f0e92a75c4184a4b6746208243c16ca89a0e10ccc544a666c240fe0cc7acc2d721f196df4b3064e7fe28dce60cf1fa43a1a150f238dbc064104a4b3f7950b0ca4131e0c8f3932878750c0217e3759487aec95cadf28f80cc77c5bfd217fb0aa38755c196e2c013363831f4947e4d86eff4c30043cfa0bfb0ff38535d9b42e8010b06878349b0e1fd5041a9ed7b8fd3fbe978008223bf7d31695257f8223bb7d30acd0ae6afaa5e1d2150f04478263c8e3617f749f4c20042be21f732ef8928c482ce72652e21b0904aabe2da10b5d87aec2b762f5362c482b2c3d960bcb053582dac3bd608bb04bd831ac3ad615eb0bad830ec11f6096b4b7482274b9aec0690639a21a42a2a0ca504529e8f42c1208d30b45826446dd21f490e90878e32dd315f172a4a6ba529d208650a8a858e4114a58f8cd74c7ffd05d20c73443485454194a1e5955509e8f4739a0ad50a6985a7305d31f730fff856cd5f5215150f3285f642be64bc10f2185c4c3d6a169cca74c59f5ef5215b357d490cc457ae151577408536412fa1fa90f3287844d085f0e98fb98763c111ec0e904f98273dfed1c0e98bfb8543d7ed1ff6984c7afda752d21efb0603827ec140e08270e6b928c532d2c2415ba0b36842d761ebb0add82b2c3d960bcb0ed582dac2dd6081b04bd853ec3ad615eb048d82eec11f6159b5cd487e642f32b5694eb88243c12321e196dd4a7c843c1db5698b0782164bb5a0c19050c8243d3e42a2690f0782c95abe19969fcd482094101da9698447928c42a1ec2410b5d87aec2b760acb0f6582f2c3b560a6b05b585bac3bd6081b064d825ec29f60c6b0eb5857ac18760bbb047d8566d735217f77cd482c74113ab74105478323d18d29d71042ca89a5abe20ca52a6f689a63ee69c690532857cc10c6e90143d8671a63ee615150b059905c2be58c698af88243dc7520a636034831cd10d21515045285824ef1e0991045e8234c3c72a6b10fa4621a62be21f730572859943cca1609232f857cb80d315f10ad9b9a855f5215150b32acdc42c11afa98fb98582c114a72e4fbd4c57c43ee60c7343d482b942cca1e6542f861ea62cfa2ccd5e60830e3b7531f73053182c94595233292ae862ea68c6e1f98f9d4c289c29ae2a9766d0918dbc753160f0eb2b76a42ff60a275ed4c535dc851dda98ef88551c3ece1d57065b85e5477ce1d25048485454109216bd0ab282a2cfcbdf9a9b6678203b7353082505e2827142fee1f730f078243c101eb74174809537c2be615b305329cb942e4a1514df54c26543b2a2c010f9b832dc156e09fb0bfd8201c104e0bfb0a6b8543c111e5df10400857c5855266cf062882944552ecda1609085e64149e0b693cc388c84129d) (ReplayFast.packedGroup 6 0x1d632767781163bc61da30ef887dcc11e60c630af982a2c3fe6413f061e8323c3f7af5850b5e9f7432f0b0cb9044a87c3c3f6e1d8f05879059c131e080f1571824ec3a76173b05658572c3f9616bb0bd5875ec2f9620b117d68bf45eb0a0c8f745cab6162fba1fbd252f910fbeb0b1f1d5ac2c7dcc11e608e30ee68778c3b460c630af982a2c3cca1ff3061e8c18c3c1e17455dd07c6163f6e1d0f0ffb82c3c18021df10f3e823cc11c61f0f7b7c8b305be0ae8b9369785f75850a1fbd0b5e82af4887e09090ff98598c171a1dfd293782eb412660bd10be8873b410821d690a8c876643d8609b90fb170a1611e617dd05c98f79b790b1ff70f8782c3c3f6e150f0479b2c1413862cc10a9187d5c11ae1cd704fd877ec140e0c9704f38265c180e1d0f7b7cb7c154e0a1ff3369f9f97dd1721fdd0eb982bb4887e0b8d05d677c170a0a080ecf82c323c3e3a080ed782c30042c660abd05f687fb43b420c74cb82c77c5aaf20908d382c58cc157a1d730fdebe2e42d5a674505f687ec418e9cb0585b985dcc126616330e998763c3a1ec0f97b7c8203c11e66d3f0ff985e4d0a0a098f1571874ec2e7615cb0fe585eac2f9620b117e8a7fe30a0bfd290f8e8323b720b8a050b9d7641617f60c470a6b874dc2d721e7d7bfc8270c849e0b730bb9824cc3a661d130efe8214c161e1d8f04c7830043be2b2050b288794418ee1d4f0a6782b3c2a9e1e4f6a108ab8c3c8a084f0b9d87c7411a28a058fe59835d8081b2058af887dcc3e1e2ae3049d874ec1676173b05658572c17961fcb0f0d87b6c2f5616db0be587f35900a16250f12824942abe1f1f0ff7bdbe43c8a1e2f0468823e3900b80050fd0853d416eae00517e8a8fe3c00b1e770a7b9c25d47f180058fdbb7fe53c52a3f8effcc82c53ff3090f0f078323c2a8a1f1d395f7dfe63f6ebdf90fd087c3d37f21f4f062f8297c147ee6791071824bb37f3d3f949fc85f3c11befd292137b99e5a3f1d3f98ee7b87e327f3a3f90a87a9d0347f32cc105b9824ccd17e080edefcc30043be2b1f90b28879443a9e1f4f0ee785f3c299ed4210427879f45982426f05b982b3c12661d330f8e877f42a9e0bfd0aa2b848363f30b0f4f7c747e614fe1f1d0657787e63ebe08bf7e94909bdedf20c7f0f8e822bb3df31f0f0e87bf4a56df2080f7b7ccc45dccf1b6f98f8e909bc191d96f9fe9492cfde5420c8f0f0ebeca4a405baf9fe0cbf4a3b5f30aa906549d11bd5f38af911e06abe61146e9d12daf62be63c8e154705a3827ec2ff60a07049b8535c2d6e794efe7cc30043eae08d70a6b827ec3bf617fb05f38255c126e0ac704f3832dd52821773261fbe2e4fcbe1fbd0a72828cc135a0a0d053a87684134209c8e87cf3e65fa5190f9849d8a15c2a75a0f9904eb03e63df60c0704fd8281c865ddf79dbbc82974bd3e23c14b5873de6100215211f837dde761a28d78dbbcc2974bd3e8d7911e085fecb28ecf80c3bcc77f410a69ad0ddbcc535df4429b798600879f43a0e0a270433876642d8216690af0877f42a66a220e1bccbe04104d837985b985dccf29e6e4f13b9675e63be208f35d00bd5e505a18d79dd00917fbeaf3175d053e6d5e6967ee2d0eabcc7394816d957996b48778bcaf30b3d0ac5695e63be21fc9061482423f2f31f730592854543cca08650af99934418c61f131d14823e3a2f31dab0bd582b2c2b9616bb0e9d970c417c5be798b3e85ff418061cd8f73cc59f418061ffd0e7c639e78b121514fb3ccf6050f81b67984dcb4603acf3fd292866b99e754f253cd1660719e6b28e17fb06238571dcb11da798b3e87dcc2d46090cd53cd2e74a79a66173ca77c9e6145a1fb7693cc743c2b1ed9b965948303df0f20a257a3c6f1e63f0e164704fd8281c3eae1f370b9b9a53be8f36baf2f4f9e17c2ff60cb772dc95cedc172d5b8fc3cc263c104a4c5f683cab2e417fe0c233767822541372ffb8e83ced6e4c39e089504dcbfee5c172a8b8ffdcd2e74a79adc59253487e1c108e0c4704fd877ec2ff6150706438791c3e8e0ae7054b830dc136e1d173363ba2e418021df10f3e823cc2fba1fbd0b5e82af412121f910ff985b44bf3a3bbd3e5385bb439da08410efe854642f41b5b9861185e3bab735e9f4c5c9e17bcb731f870b23827ec140e1f570b9b92f3bb3731fa1755cb26e55e722c00e4dcc2095a37231174c5c82feba37317dd188b87bec17f609fb0bfd8255c3f7a16bd055e877c411e615470463832dcfabe09090ff985b4514b2178d188b87bec13f61f87064b9089bd573bcb905b785dbc2cde92b9046582894e4bd92b98fb78308c2a3abac10437b92e5c171bcb98412a32e52972f4b9565cc2ffd8ab2f0b8c65ced2e5e97308cb392f6d2e63bfee659785c652e78972e4b985a587d2d8171c4b9f05c9c97d5171f8b98ef88551c3aaeca58cc5cc5fedd17308e32ed76a2e7617209bf6f9c85efbe1730c237e946c2e62f1e0c2344ec9327bc1731d0d0beeb3ce38173ff390e87b2ca3fe731d0f779c823cbbe730c230a8ebf4a3de731ff3579cd4a9c196dcf398ef8879f411e68fd904e1a74e413fa15fd0bf9877dc17e6c3d9061185ffcfe6273b1049b874dc2e6e09fb0bfd8281c3df60c570eab8591c622e1fbd287387bc33a7308770ac785c3dea71cd398ae688af41019f539dc9cb14e5ca7262ff0b9f794e72fb21f0ed29cd01bc3f79c5398fd7b78c413c2453edc9cc308cfe620a0f609c7a4e6104e0a270b13827ec2ff608070f9b8755c166e4c3f0fde704e7f072e6390abb82ebc14be1f5f046f8ab8c2a761d3b0f658572c11b6155b5e1c798e62f1e5e9f392f9e17c2ff61d57065b87ef4987e09370a9b85cdc13f61dfb050385c5c152e16470616b196588726dfede1cc743c151e178f048697a7cd75e1735188ba50e42ff6785eca1cc755c3f7a1d3d05a6710e613e216d1542c7e0e63be208f30fae8237415fe1fbd04ab8555c3aae09fb0efd85fec3df61f5704e382a5c188e0a270e9b8c45d4cb209f10629a74231fb31fb70b47821dc3a1e)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8010af8877c411e6f5654cf28203c3abaf2793f27b80959f4afd290bfd82a3c13861dc315718551c3aae0cb76d32824ec2a761d3b05b985dcc15961ecb0ae587d4c3a26085b0f6d87dec3a56176b0b8d8236c17b617ab0aad875ec5f5af5e548b28243d77caf0250fd2823943eca1ff304849567c2f2615090e9e8783c2c121e45045887a1411da17210bf46ef963be25063702c824243a1a0849048685cd415ea1f4d0ac8857c43ee6d101065882cf42e7a1f6d0af9858242c5a0aa506318542bebcb1fa10aba82dd4ff9e6dff04f8828c412a208ed0656874f4cabd99e58b38a1b9414ba0b9d064782a3d03ca2fd10be587f2c2e762ae363a060797910208f304e18ab8c12761d3b65a082b2c2b960a150aa285d142d761d7b0487aa3943c1d86e5fe948270c55c6093b0e9d85cec159615cb0fe582aac2d7617ab0ebd85f2c41622fad17e8aa5943c1ef8e57a728323d59cb0c530bb9a62e43a6df4e58516b8394121e1d654132b85942ff61ea5702c7e39611e6c0e50647b8394121ea8e58eb2a0995c2ca17fb04d2832dde84a1ff2f072c5515d0cac040e072c30043be208f32f4f8314c2fba1773049b854dc3a6e0b375e12827ec3bf617fb04038789c114e16a705eb87cdc3b4e0a970fb38755c160e89c1476887ef42bc20c593fd78286411421f395510824241672084b043c85f443d4af7c4fab2c287572ca1f1d0e8e8323c151e426f55a285fed04b1b9658407bc9e532cbe02528667a596143a8378d4b2c5d14ccddc9658536aad1312cb1df1047982e941116a538c8b2c75952cc9e165860085e54f33e0b670fb3827ec2ff61efb0b5385e9d6cf282650fdc85b05f8427a6ecb32c7575b4ca9ca105b98c45c3c6640b72d3376996126e09fb0f7d8c45d7da1ca658600a099418321fb90bc2832844779e26586009699c3b6231e6c132c306576f1fc658f598552c18460c0f0ec78263d68ca168f643290ae368cb0ac5064e85fdc3f6e150f53e087ffc157216150f47b5c051c41e8658e7887d4467d5c8658f87ac195e0cb162904076c1962d72080f043b87fdc171e1fb70a8785fdc2e1e1ecd2c54828742e3acfa586478283da4f1f7a58fb9854ec3a761ecb0ae5873ec3af62c710af97ee962c52155d0fde76e973d4ac0910fdb85e3d3b4a16290f878308c181e1d8f61d2b7a94125dc3a584c7b4165ae02080f0562ac6933b4b080104c7ae6941302176f0bd78308dcb4a0c9d60e279696105e9ec5050e9f2b42e3ad278dcd2c7c3c18461d8f0587b8694158a0c9d6b80ac6962fee8ec531c4b4703c34b17f70407962a4143a171d693cb8313bd4b0c9d22af67a962ceabec50bfd87c1c2a8e08c7049385c9c154e1f670eab832dc4782c09104c78763c2be21df10479b14943a4a16a50f528269418b209090ff9821243d7a0a8b6d928303c161e17f70fdb85e3ce5fe16097f1287dcc158a20b1505285734111e72650ef185aec3d760acb0f65824ec12f60c6b0af5823ecb862f3710af96829610029d79043e8287418ba1d9d0a6e8323c151e0b513aff970c41276173b056587f2c1556086b0be5823c4733e31e2ed92c303d5a4a17f70fdb82c3c2f1e0ac55192970c43a766fd1487c68c97a2f2c589105882f8c2a2a16bb0ab282b2c1935ad25ff1282fbc155eaa21060c876442aba09b104f08db338a4b1df10bcaa07143f4a1d6505b282964121215090b1e8583c161e17f70fdb8303c2f1e72ff5f12bf897744a080edf12c2b144162fa251153ac004191e0c5d0be8829f575f21f890ae687b843feada250f887e896d56e5c30dd12fab150d89da258ef8823cc10d21ed904ec87a243a1608050ad38769c13f61dfb0f7d8309cb6be66d0de12c24dc166e09fb040387d5c2c4e51873e587d0963ee60a8b0af98318c3bc5e4258400857c43ffe08d10ea885d44b4de0a9d0b04856042e7a16910fa47c0962a8e1f67065ba95e51241e025bf27a83e5edf1c025ead082f8b004b1f0f05478203c3a3ae740cfe2c7c3c191e080f0f8eb9d031f8b7ba930237df16feda1ff2dbe2c82c4163a1dab0565821ec12e61e730a6982b4c719ddbc58400857c42ea21d510ac08582429d22c470f3c82263278b1d0f61e2856554001c3c5fee298bfce7fdfdc58ecaa80037b8b091d33c3777162f7a0b9505de7b717938a91c539ff73716100215f14a2082bc531021cf0cae2c59f43b5617ab05658572c10f61d3b04b98224d2421e9c58b1490b7cb68dc9c5b16f82e55e38bba0158e2c5fec17f65b5ec8e2c5654b7fde1c5ada3aebe3438b0acd7168707173d8a17aec0e2c23ccd972bec585fd96d7de7519ec58607a5b143d9a4949536263b16158abec10562b9b13ad8b0859425065b162feefec0f362cbf456501a6c5840094cc42cf986c584f085574c39dbac58fb99431de58a15f2f562c270c1846d2c50aae87c3be58b14d30f32b95e3a58be2c504f087c3bc58bfcc505668763c161ef8c4fe62c300505a2c3290bfd8311c2f8e0a270a6bb3484dbfe09f10bcca2ea5ecf1a4c5ae189c9952af2093afc62c7c3ca47e098f2e18824ed518b0acb0b5d9c9942d721de2d862c5ae5818a178f7062c308c7e4efd28e062ffd15e4f2080effa2c59c56b729b44efa2c77c411e61fff0aa38755c196e15b77c5c82424157a3be70ff98202c3ca656a90eee8768c3b199b458fdbb4165fa51ab458bfba2d13968bf2790fc762d17b20a17fb0aa38249c154e1d170eab87f5c196e15b70bdbaf214126e1537059b827ec3bf608070f7d87b9c2e2e1e970fab85b5c138e0a970b13bc61413861ff70e87bdbe42a1e97850fdba05143e1d91458b3e82bf43c466a5f049d605163b1e16b904c782c3c101e08e31571824ec2a761d3b0b9d82b2c3d9615cb0fe585aec11b617ab0aad875ec2f9620b117d68bf443b9a1d0d0486b81142c1e8445062cab6143be208f30416b41143fe60c3d0fde874f42d7a1de30466824243b460c911df3aa8856089844584799b4bc105ad0450ff98c2dc3cc60c3d0ed287595608b30634ffc741175e0a) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc8f181982475fa51d575848a85f941792a9b524278c0cb0aeb997517d69f5dd3b31d975e8ba8203b32eb097b0ebd82b2c2b9616bb0e9d8c0cc4081d17584f09fafb22eb098f6f3a785d63cfa1f930bee877543bfa0cc3669c779d7a4ea9e758ef88203c2c1e86552e2f9ad7cb68e1ff50f7d82fec180ee9d13474827ec2ff60a0704ab824dc196e1cd70bb99b93d336ae058e93ac59c5a0ea160ef13ac24ec2a761d3b0b9daf71415961ecb0ae587f2c191e0aab047585c6c2f5617cb05c987e4c18a64f8715fe8783c121edbc5059885dc3d0eb15cd2ca39ad1d05a260470bfdb16d3a0eb1df171688228c2b9a088f4ddaa1664e31a51f560e88beb42ff6a9410bb9825ec196eb1d50565a36d5c0b216bb0b19878242a1243f7102066ed63be208f32dafaabe43df615fb05fd9aebcd1d209fb0efd85fedc0b20b6704ab8295c196e1e092831912e474218db5a8fa9fbd4e31a17fb0b2b8755c196ebeb4e2dac74dd75a2a1d527b46e6d63cfaffa10479666d63c125063774a6a6d65442c024e4daec6d4122ae7a117d66c6d610ca7f170565876ac12f620b17190a6023fd6b0a1547406fad63be2e0595f688782416e65063674a85e53ed6b16750f66ab0d4131e1fb70bfbafcd43f42ef350fb9823cc13861623157182dd429ea093b0e9d85cec159615cb0fe587b6c2d761f7b0ebd85f2c5f5a2fd106478203ca3ea4b673f7aa48d4e31a7675553c9b7fc13e217fb24b382545c4ca1d670bcb8595c3aae0cb70f07a64d4111e54bf0ff98778c15166d290af96fcd63e329235679abbcd7fa5299654f8273cd6100209c31571824ec2a761d3b0b9d82b2c3d9615cb0fe582aac10b616bb0fbd8236c2f56155b0ebd85f2c5f5af6353f27b80942ff615470eb387d9c2f2e1d57065ba44d4e31a767504f887bc4c1be0c8f7ab28583c151ee2650f07a64d4121af234cc9ac7dcc3a1ab3a12774857cccd9a0a8b0f58a5c13226b08f3188b823843df615fb0603a728413f61dfb05038209c126e0bc7711a7d8d6101e20b10647bd5942c1ee0e554b28243c3c1e5f17040082434111ef77964b282a3de46b1735057a92cc43e99923585ecb9c53c46b1cd705b985dcd6a4217950bc5873943fe60b0b3d926b0d7e3aa97d504c787edc101e51f50bfda0b4592cad83557ea85fdc51a6a740ec1ae2755fa5209c31571adf5412761d3b0b9d82b2c2b961fcb055585eac2f969fd51058aa5943c1d9fd58400b3f542be1afd58bfb8bf439fab08510628a84549f8db7d58629af0942ee597d58fd0b1f543f6e87d4e3eac29b53c2987d5d4ea8270c101e89d504c78ab8c1276153b0e9d85cec15961ecb0ae587f2c155608db0bd58556c2f9617f71058aa594151ed9d50486879f4111e1e0f0bee8314cc07e17350b7e82d346e828594eceac743559ca1e0ef4eafc2058081a9d5fe948203d13ab1d1d05477c7562ce29714d8eac23cc979e0b93212fbf3e343ab1e7d3ca7824cc3e6e1dfd04fd8260c12ae080d0f76831f31dab8b550fd08283c2a1ea6d50bc779b563e32f894d36ac552c181e1d8f04c7a6b54161ea354cd6ac5ae42e1e1fb70bfbb4b55e5ab088f0ae6b8b43a5ab1d0d616a82b1545ab09e1040770b56161e1f1904f0b8b44b6be080f056682fec2ff6a4c55a6a7d3562d76690eda6aff4a538b2b741109bb0904163a0c8f0b5d87aec2b760a8f056587b2c179616eb040d8326c12f6172b0af58246c2eb60c3b0acda3d542c1e9d710487b6ea53d4a1e0ec7aac20042be20bd9042cb2d55712a1e0f55aaa72542c1214d10424858443e82df44d5aac22956d29cb55d0aa8243b16ab0a0f0607bb5557aaa0b0f61aaa8d57ed2a1f0ee1aac2fdc3d7e1ecd58626f5563f2a16df7b4a824fbdaab167560aaa55542e1e178f0407a7a54c39d95558bc78552c158a1fb70b8782c3da1f209c3291f8763c62a2098f2e18824ec159616bb5abcb8556159a690ed0aac7595bb51c1558b878263d8caa1d8f0fdb8203d438a0b0f0bc78552c158abaf92e188270c1276523f5462719562ce2865585c78283c2e1eca5530e78303d3d2a178ee52ac77c53f2a0c0f582aa315568aa0a6d25ceaad15a8027e870ad887454121261650f23857b4b1718c558566bca24a10db455db3c92d9cb4ce718d3fe7b5a542ff660df0fb28249c154e16670eab87f5d1882896516f36c1563be21e0929698270d54f2df955ccaad9e42ff6ee94efcac5b45f3299f958ef89717c86ce9d955bca87824dac5b7958ef8ab654bb8eb39504f887bc5272a1eb104848551c168e17fb05038535d75a216b737276ce563f0e8fc55e3c64e56180209d1042087bece0be09fb0fc39deac3de19d95a9e69811d54f1ad95f02c85fec17f60c470a6ba5e6413e21ef13023a2be497d185958e9e87ef3f32bbc7904f86e6563be21ea505d28262413e21f8704238311c2c8e09fb0efd85fec140e1f37061b8755c2e6e50633e8167a562a96eac4f74ac595de04ace958472957ccb14df6958b3abf1936d2b1e1118a375a5618021df10484b4a542a8e17810fc085fed6cf1da958ef887e1c12ae09f136ff825441592655f0b4474a563be209090f238251c13f61dfb0fc382e1c14e26dfece4ac57c4704216090f1885dc415564ccf2be375256100215f15c82873c43c62153121d77e2570fe2d714dc4af0904544257c72aaf85aec3d7615bb056587b2c17960a6b0b7585e6c12b614fb0af587cec2b36cf150a8a8298cf711cf158fb982b943e4a52170af975c57ce2a178ecb8ac5975e4f1e7158fffa2454172a17150f47858a4478208290f238251c2a8e0b472f4f827ec3bf617fb0503824dc3f4e1ea70a6bad9e42d6e2cc10fd0b29942fee098f0ec787edc101e0c8f0487ba5942a8ae9150547b5855f6822ae343a07a456173a8af8d48ac55142e8a17eec48ad0ae411961fb704c78763c2feeb614d08ac28759c2a1f1d0e8e8733c2d9e9e15d5a2909bc2ff682d0e70ac7e3d968ae02537a66d8562d728614eb0aee41416a248d6f30acab8d720a1d51246b618563d9a) (ReplayFast.packedGroup 6 0x2fd17072aa594121ef7790f077c6b6111e72657d5685fec29ae8ae11660a3ab418a6424f0f0782a3d004a17450e8eb98531d5b9fc51571824ec3a760acb0ae585aec3af62fad2f8b7eab7b51a8259064794335b0b20a8f1571824edac2a0acb050a903db255b1e7d047987c3c1146214758c692bfcca7e1e0d0b068a374111e17fb49968755c196eda8d17f08260c18fa0b0b1c9687fcc126e15370f5e827ec3bf61f57061b877f42ea61fb557cc782b7e0ca087704078303c161eea8d0f87859d43d9a087753d08203c131e311778eab59e5a8b209c315718ca1c12761d3b05658572c2d761d7b17d697c5c111ec67946bc74cb610eed08cc996c30946b82a7a10451ad5e42b72bad11da38851cec7e72650bb98ca1c162a089520b385fec151e09370a9b8755c2bae0cb70adb85eddb51a09fb0efd8323c3eae1da7048eb0d35fa521de30b5d87aec15961ecb0665876ac3bd6093b0635857adce99f62dfe94b259513a9d62df8eab2594a199e62d84c7b3f3592ca1f0f621687fdc151eabcd55468747413862ae3044a9059c2ee6093b0e9d85cec126e15370e9b82b2c2b961fcb04fd877ec2ff616bb0ebd85f2c3e6e09b70e8b8bf456b09c42d8ffb82a3d579a09c3157185dcc12761d3b049b874dc2e6e0acb0ae5827ec2ff60a070b5d875ec3df60c570f9b8745c3aae164773e673f363be21e950514820a410ee1ff73eb379f36101e31170f7887dcc11e608e30ee68778ca97ea9a0d5e6ff4a5b0b21d1d78ea8203b679b0bcb0b928f0db279b16750ae68309575a217fb0aa38755c2bae0cb70adb85edc10ee150f7ae6c5ae4181e1fb70bfb8200418021ff70ec78263c161e088f11e0ade34162a08950f8c856e482ce08a3393285dcc126e1537059b85cdc13f61dfb04038281c3df616a70bd387d5c3b4e1627040b8591cb6bec34d0ef185aec3d7615bb056587b2c17960ccb0ed5877ac10360b1b049d825ec18d615eb048d82e6c2eb608fb0acdb4335fa52b7990b7287795919a080f0ba2855143c1e090f739882e6411520a690e6c821042c22ca20e466db7fcc1be1fb977a68783ba19be74d04079b7fcc1be1fb90f0782c95de9ab40d04f2a2133de9b1df10b7287914121e09b1739882425de1a45c4f3a6c20041802167d1058b38342dca1de50ba285515c49a1e0f048782bf5ce62be7905cc8584414d231a6e1a6c2004180215f10ef8859f43cfa08f304718792c129615e50ff282854122a2fad04bd855ec3af6177b056587b2c2b961fcb0435827ac3c3616bb05f585c6c13960a1b0e9d87eac2bc6884d0407b893415fa0bfd5f3c877f42ac61e110b08858242b02084904c8820842c6209090f1c9af8c108243d105b4874f42e7a1ff305cc82a3c2f825972f126c20042be21df10b3e823cc2f0608430f1c87a44132215810b04858442a1215510b4487364121214dd056e822a42b52466506478783c3be6e0a9389f621361002167d36ff9837c13e20a310f0782545dcf29145042187e0c3c721e850f48993442b0215a90bbc6de364782d08cebc6c27ec140e1737634669e363f420877047987ffde71a08cb0ba58752c2ebe1ff358e2832dbe71b42b9516a8303c3a1ee38d8587bf83411465b5f557cac6343df60bfb06039a3a539420a8f05668573413f617fb05038243c111e09370aa3832dc39ae177311e0ae6d5551a1e0f64da9059b631bf1c570c6746364782b1c50aa378636560e5b5ed0c6c5735d38a080ec0c6c2fec413af28cdf46c2d1c96ce0a070b5b92b7b5d1bf6950bc773a36184ab778c746d6d1dd91a0bfb0f8a82a543b2a17fb781271a363cfa08f30fab87cdcedbdda8ddd0099b1b351b1e95757c7aa36144a5c5ed546e3b543d661d8f68467ca363cfa08f30f7d8301cd1d209fb0503854cc3c6609370e6ba12343bf9ec8d847996d1c978e1efb05fd9a3a413f617fb0f19824dc196e848dba3a87fcbf11b1efb05fd8301cd1d209fb0bfd8281c126e0cb70e6b9253ba11b0c0f058785ae58119a08d8e8eba753811b150f0b87a7c33fe1b1cdd056eb0434e5c99f0d8507b3c33de1b1e330bb287e139e1bf6b56b8682b35c5a21f0eeb86c7c3c3f6e17f75286bcb543a1abb0cfd86f95e42be5bb0de68682f65c5a208a368ba8203c2a8a174504878783cb37e9ca10bfd96d7c2a8e1f670bcb8595c3fae0cb70bdbb0cc39a1b160f4f3aa6ed42a8a08a338c6b8fc4121da50dc8ba82f65b2ea167145ba8263de5aa1d0d71688228d621a0915284b6c437cdeaae0d7e94bf8356b32c10d97d68a10412f5fe0dadafaabe4d75e0a8f048e8323b5c1bb00d6706c57c43ee60a630ef185aec3d7615bb056587b2c17961dab053585e6c3eb6097b0a7d831ac2bd60b9b0bad823ec2b36b40d057283294114a15f30b04822f4fcce09910fa4853342c6209310eda6d036100215f10b3e87dcc2a2a16650f32a21a42c1215f30ffe878443dba36010b44acc643b19b00d8400857c43c96094b0af287f945f5a14e304bd855ec3af6177b056587b2c2b961fcb041582aac10d609eb0bed859ac17d609cb0e9d87ead43eaedf50f1c87a44132215810b04855442c221cd90b44856a415ba1e0f06479aebcb6beb7d4f6fac20042be2167d0fec8210c15fabe790f08858442c1215810b1885ba439e26be30bb88243c2e7ae4254e5082a3c3c1e5b5f0e99af09416e5a1f58400857c42cfa16391666830e4132215810421858242aa20afd05088300c10060cc0f37ac7e84a3ea718d25b39fbd42ff616670bcb8595c3fae0cb70bdba83d42bca1fe517d6825ec2af61d7b0bbd82b2c3d9615cb0fe5827ac2d760beb04e5874ec3f56a1d10a71b93d61002167d547a878e410861621057e856041482be78d47ac20042be21e9104c8bb6842b02160905088736341eb15f10ef887dcd134208490f04bd35415961dab04bd85824d21e15bb05e58566df4e2090f619882d943c1e8c410b92854543cca15f30b2c9059316eb098f11e9b55d50aea088f0ae69651dd0ea82d1302382a3c2ff6bad127b4b85d5c4ea))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17450aa28783c121e59bf4e50b9cc42ff615470eab8575c196e15b70bdbbb0f413f617a7711e87fcc2f26f5ccf11efbc343c66a941059b8201c2c4e0b99057cbd733d87b1e7d0413824dc1732177354a08560d46a1943d8fd096d7c3df60bfb0603827ec2ff60a07049b832dc39ae2c0155469c9943bc616bb0565824eddfba178f71c6a4f355282818d5cdaaa453dfbb0ac52e18a4fa5fa518fddd5ee96d7c17f6382f0bfd832dc5802b18d4af0b6a342f1e0c8f0562b38350c01abdda59f9c99567baa81d0bc76cf76158abaf949eed70c412760acb0b5d85b343bc5fddd9058876ac159616bb64ee8743d9bbb178f0465b8555e8d9b5dd8b2285a543d2a0c2505e282715a3ba1f5f0e6f8207c2a9689dd1058b27762d9a72fec4eec5b34e5fece0d5d367477743ba154b0effbcd7343bb098f0f078243dbaba08650fd096d7c3df60bfb542e827ec2ff60b6704ab832dd0cba0acd5854add05d8b2b3cd0add76b762b9aedc4cd6ec565545a2e85cd56ee3d742c8a08150ba285514158ac4dd766e8237c29fe15ef05ff826e41196d4dd55467b3762d1e1d0f0bc78232da9ba41676046753762b2a23c10aa3ac71496cdc4dd86008597c2fbe1e3f0fc0a5e8439de0a1f064f824fc3aca0c1904658228d6f1ac08d43368791c2a8e082904fd85fec477a0937057c85dcb1ebb170f0ec78743deaba098f0b4785ae566ba1e950aca88f043c8e154704fd85fec104e0bfb5ed47cd762a96b61cd9aed059dbabaaa8d0b078592c5802d0f9065b8270d5a41dd5d8612827142f1e154b5d7caa174121df55d8fd09059cb6be1efb05fd827ec2ff60b6704ab8551c196e865d0566857342d72098f68ae85a3c4781d15d8b478b005551a0bc504e2830942f1e154b0447b3974121ea85d5ba0739763c1e090f542ebf4a584823821058e85aec7f12b894c32efa175f0ba22991c178bf84580295e14e68b6a34178a09c50612b31742c2a1e1504c78243c2f1e0a8f06479361c518e32f32e1873176131e178f0aa59361de0125c31542eb01043d3e08d10bf77e1763be208f30bae87d75bb89e85d85caae80350bb15f1694e828742f1e0a232e188570c163a17b30ed9824ec2a761d3b059d82b2c3d9615cb05e5824ac155609eb0b4d87dec2ed6171b046d878ec2f561eeb0ebd8586c4162ce9d042ca36742a621e311f83858255b3ad5f10ac782e3c2e1e1f0f044785735938a93c4d6cec2b942e4a38c6c6cec20050b3a0ae5054287a14ca2e17e90b1085dc30b3b15f10fb987ffdabe215150532831942be60cbd0b049c0c4100215f105dc9a6a42fd2cf790b1085c842ee21f090a858738c2999ce9d8432857c4b8621db3049d854ec3a760b3b056587b2c2b960bcb0b4d85c6c2f56161b0a8a82c94177269111fb074a76100215f10bc7970c42f86093b0a9d874ec1676173b056587b2c2b960bcb0fe582aac10d6169b0f6d876ec10f61f7b0b8d8236c3c7617ab0aad875ec2c3616db0be5882c5763a15310598878c42b021fcd0b0485545808209416b8e854554a3a0aa5054482cb57c39d71d8fb982b9414ca17051ccf857cc14160a72dd8ec20042be21f730fff873c411e216410ac0858841842e51d05728299418ca15f30b04875443e120bb934d487b4c13660cbd0a85b57c439c6da790466794766196a51d8af887dccb862093b0a9d874ec15961ecb0ae582aac2d36087b0b8d85eac3af61515104085c942be66c310b046f8763ee615f30ac98734c14e5ae1d8aa2b52539c3b1de305a68318cb661b61d8b25857943fca0a15048a8beb412f6157b0ebd85dec15961ecb0ae587f2c155608eb04f58786c16b617db055d85aec1156166b05f585c6c11b60bdb04e58286c15b61d3b0fd585e3c2b1e0b8f56f6a1fb42ce2a01d4c0e93e1d2fd9981de80ea2075503b170f0612a2eb3103b0acd0f878573543a1d01d8f4a856554bda23c0d00ec59d45fa297ed6bf6b3fb4184a170f7a3682b35ec59cfed8f4a88f042e1e5e9f064775fb63e3a8e80cbf6c5a64153208016d7c859f30fdbf3ed0b3abc195fa527f310b878203dc15a0acd6b167cfb63e320c2561f6856542c52f9ed11e070fb62e1e1f0f0407b11b413c2fbf10566a87435bdb09c30b718538c60662ae30612a67b56f1aa5ed8b8787c3d4f1a4b66fcf6c74bc2a5ed18d25b3667b62b2a0b15044a826e563da170f7a366c7b7d6da16710f8785734100215f10b3e85c3c82ce088f53c6b93d501dad0ed6176820842b0216112e4faf9e4118215a948a287634177208430fc1853743c720c8504c88243c2c12e731056e82e65d2720c8ee176c2004180215f10ef882104188215810f48878e416d209e90b748748417321e23048785dc439e208275f3c82c25c84a09fb0b048783c3c8e0849135182423a1dbe9d17c4682a3c191e091d7d00603b6100215f104549727c2c221e110ac08582410421e910424858c43c7217710e7885ba5c84a090f0f07829a44d462446f5b6c57c42e1e1f0f20b38203c2b9aa78d0447aa9e4151e8d6d0410826d43d22816d0a66822a42e7a2d4b2e4f635b6100215f10b3e856042c225c9f5f3c823042b52914504c687634177208430f5a87e0c3c720c8504c887534156216090a7682b742f99816d8400909fcf2fe777f0620827ec2b021efb0f2387a45109a1e39052382da4100e162705cc619b63b32c3795bc66e9b7615216bb0f5d856ec15961ecb05e58206c12f6091b047d8566df2f1a26d840082cc595a21f51046885604177216216ed06b1b6188e15c70a6bb9623e8db08776236858a5e0ca150f0fdbaa1b388dbd32d058a822542a1e1fb77056859c5a759a86dc5d6857242b2acfcd11e0ae804131e0c0f058785fdc168ebe8d0bfd97a7c140e1fa158c68535c3a6e0c8f0b5b87c3d246a2cc105b987c75736a160f39c3bfad43c1ea91504878219577418bade99682c54112ad3ad84c78303c161e17f74956859d5bb5a508778d6776b79d1a594706478b3043e3ad8291571824ec3a76173b05658572c3f960aab0bd585f2c4162) (ReplayFast.packedGroup 6 0x1e0f06478297418a6eae10566b98b366870a1d0bba87c743a3ab1fd67f6aad14151dfd438400857c512861e810428831442e9e1e0105808233dbc86a54354fe87e3b4a871f1974a182b2c12765c310fe782575ddf9e943851582aad0906a042c4a1c5c3d42861f0ed8a1c79f576f2a3fd048ca1de342870b0f64feb720d8122c8435c417790e10ee1ff706078563c3ffe1e8f0b4785fdd18861fb76621859d5ed2a178f046582e3d14061d0f0b87a890c101ef0650512ba7f4159ac9654b8ab616344871d1d0f8e82a3db8860c2556217710e159a0c2567f6a2d1358871f1958fe7310e171eeb02c621c28751106154b4a217510e159aab44ca21c7acc161ef6950b878563c3e1e1ff7642187ffdb90682830f977210e158a168f04c78303c85721f190fdbb010b40870b6127e37010e171e1d0f0b87a5bf4143af8836541aa17412761d3b059d85cec159615cb05e587f2c15561e1b0b4d87dec2f561d7b0b0d85f2c416264d15ec1bf60c82ce93fd062e87674191e8a8305477f60f6b06ad82dec1c27149a020a9f062eaaa0b5b071e0f49feaa5943f42b982dac1c2f1527fa0c5d0eceae60c191e0a8f0fd08ebcb73070b0f7c41b2a0c2f86093b0e9d82cec159615cb05e5855ac13d61e1b0b4d87dec2f561eeb0ebd8586c416242b9062e8767550ba64d1064782a3c121ec2830f07a920db74a1ce3564182b956506d6c4d541f0a0c3d3dca83ae18be20b1507ac830572aca0e3ee6484f0f32857cc2e26d7a0e141c234450cd82838ac7bc7f42aba42b8ee41c203c2aba170f78fe6b20e2be21f730a8a82294194a16090af987cf5ef49a4838ecaaa80c58018483850ebc7f3f1070ac571816e20e3cfa178f04aeb220c13faf1fce441c5c3d93f98883d041859d43fee17f7215c82e3d1405a0838fffabc0c2cee0b77057b87bdc3eee89fd05fb6bc0e3ffea703062785d3c3d9e15cf0467a27f43f9da7038507aac0c2e1e158f0bc7bc7f412ba42b8f581c5c3dadf9ab038fff87cfc2dbe0cbf0b9f8533c2d7e8402f181c552ded2a2eb15f6090ae53a0616bf45016740e171e170f4b7e8767418ba0a8f0e878323d6f8a95c548e0b371410f60a7b05658572c10360c9b04bd853ec1336a26d0487827158206bec5154ca040b8207bac520b36040e3be208f35f6285fec2a8e1f67065b8b005758a160f0eb285e543a4ac2030a8a8783c134a1ea50ff982424151608490ab26a80e196ec1fd055b6280ff00616df065f85cfc3f5e1f770b5ca100b840708d10549825cc10f60c7b0f3d82b2c3d961fcb040d8246c2b5608f90e7c823c4c9a2153176d06100fe7fa96fcfc01fda542e1e178f0e878283c3f6e158f0b478232d2ffa0acd6bfe83095ae02088f24a4bbff4101ef0650eaeb00a3dffb167153a0b7de5f38215f50a6a8323baffb0cb97dfe65ff7e7fafd290acabc195b7fafbfd855cb9b5462a1dbfdd5fe823142ac29420d5fefcff5fa521e95799e7cff6143a150f0b5cb8ff327fbae8d0f8778ff7dbfa1f0ed1fec300417f614d77d108210459821e194dbc7b7f7ed2a098f0bfb87edc3d9a95fcdafec583c82ce8614cafec5e3c173a0a5d0eae8203c191e0a8f1071bfad56441e9fd8f8ca2cf353fb155d78fe727f612bad6fcc4fec2575e3fb0b8f68fe6c7f63d66b33ce8fec7fdc2d72150f4f7e90ae383fb17fb04038535c552ecda128c367bf610eeeefd860782c3c3f6e17f70ec78263dadfb168f4b7ec743de6bae0bd056687c3c2b9ab3bd0b22830542dca1de5727e82314198a094505a285e3c1196080f0b148783c121e59bf40c6a3a342ff61547306f9497c3f0e16470f19854cdaf19e4fde6be85e3c158a1f450ea28223c2be21fff0407bc1943c1e090f04f08bc042ff61d57065b8b005551a4167397f9c9943bc616bb0f5d826ec15961ecb0ae5829ac3eb6093b04bd823ec3fb65c31481487ecc1766c37d0e9e941756402150b0b4e87b742c1209910fa4825b42999c37d8fb9bee9429ba150b0af982a2d60b242670547735f610021fff0f598232de77a16710b14aaa34111e41673932b377413c2e6790b5d87aec13760a8f056587b2c2b960ccb0ed5829ac3bd61f5b049d825ec29f60c6b0af585d6c11361fdb463ea40a4133a0a2d4bcc85fec2a8e1d570aeb832dc2b6e17b767de878e544fa158104da85ba4299a16c5059e9190b44fb16110b6a873643b1a15a905d4bfc3439ba16c537b49e8f318fb08010af887dcd20fa09910f48858242b020a110e6caf9e42b5208c148a285b14131a1d8d05e9875343dba26c8c83ec20042be2167d0f1c8210c15fabe790f08858442c1257db0ac073ef6100215f10ef8826443d2216090ac085424142209090e6cb6a55eb9a15a904fd8783c3eaeb9b5292f7cef7fe7a080ed9dee12f43d6608cb41de859c43e32b0bcc1dec203c2c520a255546a9e353b2ad0f904e1857c43ee61f1904479059ce4ca0a8f66ee85aec3d7615bb056587b2c17960ccb0ed5829ac3bd6081b058d87d6c12f614fb0635857ac12360b9b0bad823ec2b36babd5a0682b94194a08a50af985824167a099123628533416da1f48dd5ec7dcc13ca17e5495e9aebc9f7e68e906478783c3ea6c4bcc95ec7dcda17a17fb0aa3832dd109a1f870b23ace54c3d209fb05038323c3ea61f570b9b85dcd736a1e0f625eece85f61984bd8bc7a62f43e32f0bd7832662f63e32f0bd040782785498ad0f8f85ec59c5617bd33d47ae742f6144e1d375636782f77e7a16710f8787c65fe7bd33d556e6fcf75e7a1e950b14a6b743a5daf3deb9e87c3d6e7a93c504476dcf7431a088eeb9ec74343e328b3d0f5987c3c101e09e10412b0ca4e4ca93dd70e2875152df18b3dbf98bccf62f1eb33d8465bd1b3a67b1d8f0b478263c3a1ef35d6d6e8223d6bbafddd0e87b24f4172a159511e0a6b742a8e0acd0bfd82fed7d8a5b5f0487947d42a8a0865542ebb164114a8e78e49ee3f74159a943d709e82b159c1abaf8f09ec5e3d9bba08cb045185aec15960ccb0ef5b38f59c1ad0f8e71ec23cc2dca)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xb0f6f21bda5455c609c30b11824ec2a761d3b3f9882b2c3d9615cb0b5d8236c2ab61d7b17d685c3c2f1e08cb0f66b1d0c2e6a1f7363a197c5db4f2ce1cc0e1c59c4161ede437b4a8270c55c616230fe1824ec2a761d3b0b9d82b2c3d9615cb0fe582aac10d6085b0f6d876ec2cd617ab0ebd85f2c41622fad17e885c3c2f1e08cb5661a8235b9860c2559a17730ee57eae1d3067b1d0b598716450b7285d142a8ab3436da18783c121ec743786185c54192a159511e08cf942a8e17fb0a6bac50df441f0c3dafea430c3d9a9f42c861c20042be24fc70fa882d442b021609054888eb33e8708010ab8874c456c615810a6a8304415eadd090ab68264c3e59c743854782e75351ad44358fe76d0f9fda) (ReplayFast.packedGroup 1 0xa8785ae4141e158f05c787fdc3ffe1e8f043b85a3c181e1d8f0fdb8263c3a1efd430b3a85fdd0386))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = pos 8 ||| neg 22 ||| neg 32 ||| neg 39 ||| pos 45 ||| pos 55 ||| neg 56 ||| pos 72 ||| neg 84 ||| neg 96 ||| pos 103 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 8 ||| neg 22 ||| neg 32 ||| neg 39 ||| pos 45 ||| pos 55 ||| neg 56 ||| pos 72 ||| neg 84 ||| neg 96 ||| pos 103) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed33Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 8 ||| neg 22 ||| neg 32 ||| neg 39 ||| pos 45 ||| pos 55 ||| neg 56 ||| pos 72 ||| neg 84 ||| neg 96 ||| pos 103)) (b8 : f 8 = false) (b22 : f 22 = true) (b32 : f 32 = true) (b39 : f 39 = true) (b45 : f 45 = false) (b55 : f 55 = false) (b56 : f 56 = true) (b72 : f 72 = false) (b84 : f 84 = true) (b96 : f 96 = true) (b103 : f 103 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [16, 45, 65, 79, 90, 110, 113, 144, 169, 193, 206] := by
    by_contra hno
    have : (pos 8 ||| neg 22 ||| neg 32 ||| neg 39 ||| pos 45 ||| pos 55 ||| neg 56 ||| pos 72 ||| neg 84 ||| neg 96 ||| pos 103).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 16 : Nat) ||| 2 ^ 45 ||| 2 ^ 65 ||| 2 ^ 79 ||| 2 ^ 90 ||| 2 ^ 110 ||| 2 ^ 113 ||| 2 ^ 144 ||| 2 ^ 169 ||| 2 ^ 193 ||| 2 ^ 206).testBit k = false
      have h16 : (2 ^ 16 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h45 : (2 ^ 45 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h79 : (2 ^ 79 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h90 : (2 ^ 90 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h110 : (2 ^ 110 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h144 : (2 ^ 144 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h169 : (2 ^ 169 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h206 : (2 ^ 206 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h16, h45, h65, h79, h90, h110, h113, h144, h169, h193, h206]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 16/2=8 by decide, show 16%2=0 by decide] at ek; simp [b8] at ek
  · rw [show 45/2=22 by decide, show 45%2=1 by decide] at ek; simp [b22] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 110/2=55 by decide, show 110%2=0 by decide] at ek; simp [b55] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 144/2=72 by decide, show 144%2=0 by decide] at ek; simp [b72] at ek
  · rw [show 169/2=84 by decide, show 169%2=1 by decide] at ek; simp [b84] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 206/2=103 by decide, show 206%2=0 by decide] at ek; simp [b103] at ek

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
  have b8 : CertH5.Sinz.extAssign p w 8 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (7, true, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b22 : CertH5.Sinz.extAssign p w 22 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (22 : Nat) = CertH5.slot 21 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (21, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 21 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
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
  have b55 : CertH5.Sinz.extAssign p w 55 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (55 : Nat) = CertH5.slot 54 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (54, true, false) (by decide)).mp ⟨i, (coord (q i) 54 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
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
  have b84 : CertH5.Sinz.extAssign p w 84 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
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
  exact Packed33Bank.L1Data.block (CertH5.Sinz.extAssign p w) result b8 b22 b32 b39 b45 b55 b56 b72 b84 b96 b103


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
private theorem check : Replay.Compact.run s0 2 code 0 1 == pos 96 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 96) := by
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
private theorem block (f : Nat → Bool) (h : Valid f (pos 96)) (b96 : f 96 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [192] := by
    by_contra hno
    have : (pos 96).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change (2 ^ 192).testBit k = false
      exact Nat.testBit_two_pow_of_ne (by omega)
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl
  · rw [show 192/2=96 by decide, show 192%2=0 by decide] at ek; simp [b96] at ek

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
  have b96 : CertH5.Sinz.extAssign p w 96 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (31, false, false) (by decide)).mp ⟨i, (coord (q i) 31 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact Packed33Bank.L2Data.block (CertH5.Sinz.extAssign p w) result b96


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


theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 :=
  (Packed33Bank.R0.main (Packed33Bank.R1.main (Packed33Bank.R2.main (Packed33Bank.R3.main Packed33Bank.L0Proof Packed33Bank.L1Proof) Packed33Bank.L2Proof) Packed33Bank.L3Proof) Packed33Bank.L4Proof)
