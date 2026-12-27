import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
  (∀ z ∈ ([(12,false,true),(59,false,true),(59,true,false),(1,false,true),(42,false,true),(31,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
  (∀ z ∈ ([(12,false,false),(59,false,true),(59,true,false),(1,false,true),(42,false,true),(31,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro A B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 u2 u3 jall
  by_cases en : ∃ i, q i = (fun h : Fin 6 => (12 : Nat).testBit h.val) ∧ (s i == s 0) = false
  · exact A s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 u2 u3 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun _ => rfl, fun _ => en⟩
      · exact jall z hmem)
  · exact B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 u2 u3 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun h => False.elim (en h), fun h => by cases h⟩
      · exact jall z hmem)

end Packed313Bank.R0


namespace Packed313Bank.R1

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
  (∀ z ∈ ([(60,false,true),(12,false,true),(59,false,true),(59,true,false),(1,false,true),(42,false,true),(31,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
  (∀ z ∈ ([(60,false,false),(12,false,true),(59,false,true),(59,true,false),(1,false,true),(42,false,true),(31,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → Packed313Bank.R0.H1 := by
  intro A B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 u2 u3 jall
  by_cases en : ∃ i, q i = (fun h : Fin 6 => (60 : Nat).testBit h.val) ∧ (s i == s 0) = false
  · exact A s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 u2 u3 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun _ => rfl, fun _ => en⟩
      · exact jall z hmem)
  · exact B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 u2 u3 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun h => False.elim (en h), fun h => by cases h⟩
      · exact jall z hmem)

end Packed313Bank.R1


namespace Packed313Bank.R2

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
  (∀ z ∈ ([(37,true,true),(60,false,true),(12,false,true),(59,false,true),(59,true,false),(1,false,true),(42,false,true),(31,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
  (∀ z ∈ ([(37,true,false),(60,false,true),(12,false,true),(59,false,true),(59,true,false),(1,false,true),(42,false,true),(31,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → Packed313Bank.R1.H1 := by
  intro A B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 u2 u3 jall
  by_cases en : ∃ i, q i = (fun h : Fin 6 => (37 : Nat).testBit h.val) ∧ (s i == s 0) = true
  · exact A s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 u2 u3 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun _ => rfl, fun _ => en⟩
      · exact jall z hmem)
  · exact B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 u2 u3 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun h => False.elim (en h), fun h => by cases h⟩
      · exact jall z hmem)

end Packed313Bank.R2


namespace Packed313Bank.R3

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
  (∀ z ∈ ([(14,false,true),(37,true,true),(60,false,true),(12,false,true),(59,false,true),(59,true,false),(1,false,true),(42,false,true),(31,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
  (∀ z ∈ ([(14,false,false),(37,true,true),(60,false,true),(12,false,true),(59,false,true),(59,true,false),(1,false,true),(42,false,true),(31,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → Packed313Bank.R2.H1 := by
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

end Packed313Bank.R3

namespace Packed313Bank.Shared0
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def bank : Replay.Store :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 2348867587) (leaf 4496351235)))) (.fork (.fork (leaf 2348965891) (.fork (leaf 4496449539) (leaf 638797008801739530532833755139))) (.fork (leaf 9060786307) (.fork (leaf 9866092675) (leaf 10939834499))))) (.fork (.fork (.fork (leaf 13087318147) (.fork (leaf 10939883651) (leaf 13087367299))) (.fork (leaf 10939949187) (.fork (leaf 13087432835) (leaf 1089541)))) (.fork (.fork (leaf 11545744547843) (.fork (leaf 20342374440963) (leaf 37934560485379))) (.fork (leaf 78582687194285503361908741) (.fork (leaf 77524764762243) (leaf 81922811273347)))))) (.fork (.fork (.fork (.fork (leaf 90718904295555) (leaf 108311090339971)) (.fork (leaf 81923079708803) (.fork (leaf 90719172731011) (leaf 108311358775427)))) (.fork (.fork (leaf 90719709601923) (.fork (leaf 108312969388163) (leaf 117273036364967636236304517))) (.fork (leaf 1105927) (.fork (leaf 21441483431939) (leaf 39033669476355))))) (.fork (.fork (.fork (leaf 21442020302851) (.fork (leaf 39034206347267) (leaf 39035280089091))) (.fork (leaf 79187223900077411688054791) (.fork (leaf 78624276406403) (leaf 83022322917507)))) (.fork (.fork (leaf 91818415939715) (.fork (leaf 109410601984131) (leaf 91818818592899))) (.fork (leaf 109411541508227) (.fork (leaf 109412615250051) (leaf 1122313))))))) (.fork (.fork (.fork (.fork (.fork (leaf 22541666164743) (leaf 40133852209159)) (.fork (leaf 40134925950983) (.fork (leaf 40133852209157) (leaf 40134925950981)))) (.fork (.fork (leaf 40134926082057) (.fork (leaf 84122371432581) (leaf 92918464454789))) (.fork (leaf 110510650499205) (.fork (leaf 92919001325701) (leaf 110511187370117))))) (.fork (.fork (.fork (leaf 110512261111941) (.fork (leaf 92919001391241) (leaf 110511187435657))) (.fork (leaf 110512261177481) (.fork (leaf 118482109776551452888604806) (leaf 85221614641283)))) (.fork (.fork (leaf 85221748859011) (.fork (leaf 1155085) (leaf 42333143932933))) (.fork (leaf 42334217674757) (.fork (leaf 42334217805837) (leaf 80999653353768227677749252)))))) (.fork (.fork (.fork (.fork (leaf 86321394720901) (.fork (leaf 95117487743109) (leaf 95118293082253))) (.fork (leaf 119691183188135269272494218) (.fork (leaf 1171471) (leaf 25840603750407)))) (.fork (.fork (leaf 43432789794823) (.fork (leaf 43433863536647) (leaf 43433863667727))) (.fork (leaf 81604190059559036492267526) (.fork (leaf 81605370723245044590043146) (leaf 87420906365063))))) (.fork (.fork (.fork (leaf 96217938927759) (.fork (leaf 113810124972175) (leaf 113811198713999))) (.fork (leaf 113811198828687) (.fork (leaf 120295719893919480815894662) (leaf 79724190736521)))) (.fork (.fork (leaf 114908697059469) (.fork (leaf 114908697059465) (leaf 114910844559503))) (.fork (leaf 114908697043081) (.fork (leaf 120899075936032527735685256) (leaf 120900256599710839184916616)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 120900256599719085723467916) (leaf 120900256599719085723467912)) (.fork (leaf 120900256599719085723451528) (.fork (leaf 1204243) (leaf 14844816416771)))) (.fork (.fork (leaf 14844950634499) (.fork (leaf 85222151577731) (leaf 85222285795459))) (.fork (leaf 116008879808643) (.fork (leaf 1220629) (leaf 15944596496389))))) (.fork (.fork (.fork (leaf 29139004497941) (.fork (leaf 46731190542357) (leaf 29138736029701))) (.fork (leaf 46730922074117) (.fork (leaf 46732801155093) (leaf 29139004465157)))) (.fork (.fork (leaf 46731190509573) (.fork (leaf 46732801122309) (leaf 83418980840616371454885892))) (.fork (leaf 86321931657349) (.fork (leaf 99516339658901) (leaf 117108525703317)))))) (.fork (.fork (.fork (.fork (leaf 99516071190661) (.fork (leaf 117108257235077) (leaf 117110136316053))) (.fork (leaf 117110136283269) (.fork (leaf 1237015) (leaf 17044108140551)))) (.fork (.fork (leaf 30238650343447) (.fork (leaf 47830836387863) (leaf 30238247673863))) (.fork (leaf 47830433718279) (.fork (leaf 47832447000599) (leaf 30238650327047))))) (.fork (.fork (.fork (leaf 84023517546408279781031942) (.fork (leaf 100615985504407) (leaf 118208171548823))) (.fork (leaf 118209782161559) (.fork (leaf 118208171532423) (leaf 118209782210711)))) (.fork (.fork (leaf 1253401) (.fork (leaf 13745439023113) (leaf 48929945346069))) (.fork (leaf 84626873552489231146975240) (.fork (leaf 84628054252200188107210772) (leaf 84628054252196339615170568))))))) (.fork (.fork (.fork (.fork (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376)) (.fork (leaf 123317222723171364021371016) (.fork (leaf 123318403422882320981606548) (leaf 123318403422882320981606536)))) (.fork (.fork (leaf 123318403422882320981590152) (.fork (leaf 26) (leaf 2080612379))) (.fork (leaf 3959660571) (.fork (leaf 6107144219) (leaf 3959676955))))) (.fork (.fork (.fork (leaf 698225385127853240133640929290) (.fork (leaf 10671595675) (leaf 10537361555))) (.fork (leaf 12550660251) (.fork (leaf 12550627475) (leaf 14698111123)))) (.fork (.fork (leaf 12550627467) (.fork (leaf 14698111115) (leaf 1286173))) (.fork (leaf 15944730714125) (.fork (leaf 33537051025429) (leaf 51129237069845)))))) (.fork (.fork (.fork (.fork (leaf 85837127663781805736230924) (.fork (leaf 103914386186389) (leaf 121506572230805))) (.fork (leaf 121506572230797) (.fork (leaf 121508719730843) (leaf 124527476834463938610626700)))) (.fork (.fork (leaf 1302559) (.fork (leaf 17044242358287) (leaf 34636696870935))) (.fork (leaf 52228882915351) (.fork (leaf 52228882915343) (leaf 86441664369572614550765582))))) (.fork (.fork (.fork (leaf 87421577519247) (.fork (leaf 105014032031895) (leaf 122606218076311))) (.fork (leaf 105014032031887) (.fork (leaf 122606218076303) (leaf 122608365592731)))) (.fork (.fork (leaf 125132013540254747425161358) (.fork (leaf 35736342749209) (leaf 35736342732825))) (.fork (leaf 106113677910161) (.fork (leaf 123708011454623) (leaf 106113677861009))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123708011454609) (leaf 54428308889603)) (.fork (leaf 54428443107331) (.fork (leaf 54428711542787) (leaf 124805644050563)))) (.fork (.fork (leaf 124805778268291) (.fork (leaf 1351717) (leaf 29140078370853))) (.fork (leaf 24741763391493) (.fork (leaf 55528357437477) (leaf 29139809902597))))) (.fork (.fork (.fork (leaf 55528894308389) (.fork (leaf 55528088969221) (leaf 55528894341157))) (.fork (leaf 88255274414894044026257412) (.fork (leaf 99517413531813) (leaf 95119098552453)))) (.fork (.fork (leaf 125905692598437) (.fork (leaf 99517145063557) (leaf 125905424130181))) (.fork (leaf 99517413499013) (.fork (leaf 125906229502117) (leaf 125905692565637)))))) (.fork (.fork (.fork (.fork (leaf 125906229436549) (leaf 126945623585576177102004386)) (.fork (leaf 1368103) (.fork (leaf 30239724216359) (leaf 25841275035655)))) (.fork (.fork (leaf 56628003282983) (.fork (leaf 30239321546759) (leaf 56628540153895))) (.fork (leaf 56627600613383) (.fork (leaf 30239724199943) (leaf 56628540137479))))) (.fork (.fork (.fork (leaf 88859811084653856798556166) (.fork (leaf 88859811120682653817520134) (leaf 88859811120685952352403462))) (.fork (leaf 100617059377319) (.fork (leaf 127005875314855) (leaf 127005875364007)))) (.fork (.fork (leaf 127550160291368085293949090) (.fork (leaf 127550160255335989672951942) (leaf 127550160291364786691915910))) (.fork (leaf 127550160291368085226799238) (.fork (leaf 1384489) (leaf 57727112241189))))))) (.fork (.fork (.fork (.fork (.fork (leaf 57727649128485) (leaf 57728185999397)) (.fork (leaf 89462576903014139050622984) (.fork (leaf 89464347826477860678582308) (leaf 89464347790445215167578120)))) (.fork (.fork (leaf 89464347826474012186542088) (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896))) (.fork (leaf 128152926073696271925018760) (.fork (leaf 128154696997159993552978084) (leaf 128154696961127348041973896))))) (.fork (.fork (.fork (leaf 128154696997159993552978056) (.fork (leaf 128154696997159993552961672) (leaf 1400875))) (.fork (leaf 90068884532266470469812234) (.fork (leaf 90068884532267569981440010) (leaf 128759233702948603344208010)))) (.fork (.fork (leaf 128759233702949702855835786) (.fork (leaf 1417261) (leaf 24741897609229))) (.fork (leaf 59926403964965) (.fork (leaf 33538124849165) (leaf 59927477723173)))))) (.fork (.fork (.fork (.fork (leaf 90671650296583557193433100) (.fork (leaf 90673421238059478307651620) (leaf 90673421184014633310388236))) (.fork (leaf 90673421238059478307651596) (.fork (leaf 90673421238057828838834188) (leaf 90673421238059478307602444)))) (.fork (.fork (leaf 130304812884139) (.fork (leaf 130304812884133) (leaf 130304812884109))) (.fork (leaf 129361999467265690067828876) (.fork (leaf 129363770408741611182047396) (leaf 129363770354696766184784012))))) (.fork (.fork (.fork (leaf 129363770408741611182047372) (.fork (leaf 129363770408741611181998220) (leaf 1433647))) (.fork (leaf 91276186993368266130636814) (.fork (leaf 91277957943850287122169894) (leaf 91277957943850287122169870)))) (.fork (.fork (leaf 91277957943850287122137102) (.fork (leaf 91277957943849737030778894) (leaf 131403384971407))) (.fork (leaf 129966536164050399005032590) (.fork (leaf 129968307114532419996565646) (leaf 129968307114532419996532878)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1450033) (leaf 35737416622125)) (.fork (leaf 35737416622121) (.fork (leaf 35737416605737) (leaf 106114751783057)))) (.fork (.fork (leaf 132504104607919) (.fork (leaf 106114751766673) (leaf 132504104607917))) (.fork (leaf 106114751733905) (.fork (leaf 132504104607913) (leaf 132504104607889))))) (.fork (.fork (.fork (leaf 92487031319405306755432466) (.fork (leaf 92487031319406406267060242) (leaf 131177380490087439629828242))) (.fork (leaf 131177380490088539141456018) (.fork (leaf 1482805) (leaf 29140480991253)))) (.fork (.fork (leaf 93089501971846011145191444) (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364))) (.fork (leaf 93091568007182266614972436) (.fork (leaf 93091568025198314593222676) (leaf 103915996995733)))))) (.fork (.fork (.fork (.fork (leaf 134702859460787) (.fork (leaf 134702859460773) (leaf 134702859460757))) (.fork (leaf 131779851142528144019587220) (.fork (leaf 131781917195880447467733156) (leaf 131781917195880447467733140)))) (.fork (.fork (leaf 131781917177864399489368212) (.fork (leaf 131781917195878797998850196) (leaf 131781917195880447467618452))) (.fork (leaf 1499191) (.fork (leaf 30239992635415) (leaf 93694038668630720082395158))))) (.fork (.fork (.fork (leaf 93696104730989123407855654) (.fork (leaf 93696104730989123407855638) (leaf 93696104703966975552176150))) (.fork (leaf 93696104730989123407757334) (.fork (leaf 105015642841255) (leaf 105015642841239)))) (.fork (.fork (leaf 132384387839312852956790934) (.fork (leaf 132386453901671256282251430) (leaf 132386453901671256282251414))) (.fork (leaf 132386453874649108426571926) (.fork (leaf 132386453901671256282153110) (leaf 1515577))))))) (.fork (.fork (.fork (.fork (.fork (leaf 35737953558569) (leaf 35737953558553)) (.fork (leaf 35737953542185) (.fork (leaf 35737953542169) (leaf 35737953443865)))) (.fork (.fork (leaf 106115288719541) (.fork (leaf 106115288719529) (leaf 106115288719513))) (.fork (leaf 136902151184567) (.fork (leaf 106115288703145) (leaf 106115288703129))))) (.fork (.fork (.fork (leaf 136902151184565) (.fork (leaf 106115288604825) (leaf 136902151184553))) (.fork (leaf 136902151184537) (.fork (leaf 1531963) (leaf 67624059232283)))) (.fork (.fork (leaf 67623924883483) (.fork (leaf 138001394393243) (leaf 138001528610971))) (.fork (leaf 1548349) (.fork (leaf 35738221977645) (leaf 35738221977629)))))) (.fork (.fork (.fork (.fork (leaf 68723839311925) (.fork (leaf 35738221912093) (leaf 68723839311917))) (.fork (leaf 68723839311901) (.fork (leaf 106115557138605) (leaf 106115557138589)))) (.fork (.fork (leaf 139101174472885) (.fork (leaf 106115557073053) (leaf 139101174472877))) (.fork (leaf 139101174472861) (.fork (leaf 134200063987519584241811612) (leaf 1564735))))) (.fork (.fork (.fork (leaf 35738356211759) (.fork (leaf 35738356211743) (leaf 69823350956087))) (.fork (leaf 35738356146207) (.fork (leaf 69823350956079) (leaf 69823350956063)))) (.fork (.fork (leaf 106115691372719) (.fork (leaf 106115691372703) (leaf 140200686117047))) (.fork (leaf 106115691307167) (.fork (leaf 140200686117039) (leaf 140200686117023)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 64) (leaf 4362592317)) (.fork (leaf 4362592313) (.fork (leaf 4362592305) (leaf 4362592289)))) (.fork (.fork (leaf 4362575921) (.fork (leaf 4362575905) (leaf 4362543153))) (.fork (leaf 4362477601) (.fork (leaf 8657575969) (leaf 792320313167227029817276104736))))) (.fork (.fork (.fork (leaf 12953575613) (.fork (leaf 12953575609) (leaf 12953575601))) (.fork (leaf 12953559225) (.fork (leaf 12953559217) (leaf 17248559293)))) (.fork (.fork (leaf 12953526449) (.fork (leaf 12953526433) (leaf 17248559289))) (.fork (leaf 12953460897) (.fork (leaf 17248559281) (leaf 1109271653573455062324326301856)))))) (.fork (.fork (.fork (.fork (leaf 54430456635395) (leaf 54430590853123)) (.fork (leaf 54430859288579) (.fork (leaf 124807791796355) (leaf 124807926014083)))) (.fork (.fork (leaf 124808194449539) (.fork (leaf 124808731320451) (leaf 1613893))) (.fork (leaf 46734412161093) (.fork (leaf 55530505183301) (leaf 42336097181701))))) (.fork (.fork (.fork (leaf 46734412128261) (.fork (leaf 117111478853765) (leaf 125907571875973))) (.fork (leaf 125908377182341) (.fork (leaf 136617030286625992909299906) (leaf 1630279)))) (.fork (.fork (leaf 47834058006599) (.fork (leaf 56630151028807) (leaf 43435608825863))) (.fork (leaf 56629748359175) (.fork (leaf 56630687883271) (leaf 98531217821735768159698950))))))) (.fork (.fork (.fork (.fork (.fork (leaf 118211393167559) (leaf 127008023060679)) (.fork (leaf 127008023109831) (.fork (leaf 137221566956385805480247430) (leaf 1646665)))) (.fork (.fork (leaf 57729259987013) (.fork (leaf 40136939708425) (leaf 57730333745223))) (.fork (leaf 57730333745221) (.fork (leaf 57729259970569) (leaf 99135754527527676485877828))))) (.fork (.fork (.fork (leaf 99135164195684672269221896) (.fork (leaf 99135754491495030974873608) (leaf 99135754527523827993837576))) (.fork (leaf 99135754527527676485877768) (.fork (leaf 99135754527527676485861384) (leaf 137826103698209809360273604)))) (.fork (.fork (leaf 137826103662177163849269384) (.fork (leaf 137826103698209809360273544) (leaf 137826103698209809360257160))) (.fork (leaf 99740291233317385788735498) (.fork (leaf 138430640403998419151503498) (leaf 1679437)))))) (.fork (.fork (.fork (.fork (leaf 44535388921925) (.fork (leaf 51132458688581) (leaf 59928551710789))) (.fork (leaf 42336231399437) (.fork (leaf 59928820162629) (leaf 44535388872717)))) (.fork (.fork (leaf 59929625468997) (.fork (leaf 59928551661581) (leaf 100344827939109294114947140))) (.fork (leaf 100344237589254090412032012) (.fork (leaf 100344827939109294114947084) (leaf 100344827939107644646129676))))) (.fork (.fork (.fork (leaf 100344827939109294114897932) (.fork (leaf 1695823) (leaf 100949364644900102929465414))) (.fork (leaf 100948774286038799349235726) (.fork (leaf 100949364581849158054887438) (leaf 100949364644900102929432590)))) (.fork (.fork (leaf 100949364644899552838074382) (.fork (leaf 131405532684431) (leaf 139639713815582235803861190))) (.fork (leaf 139639123456720932223631502) (.fork (leaf 139639713752531290929283214) (leaf 139639713815582235803861134)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1712209) (leaf 44535523156041)) (.fork (leaf 101553901350691461298454544) (.fork (leaf 132506252353743) (leaf 123709085573265)))) (.fork (.fork (leaf 132505178595473) (.fork (leaf 132506252353737) (leaf 123709085524113))) (.fork (leaf 132505178546321) (.fork (leaf 132506252353681) (leaf 102158438020455122562727954))))) (.fork (.fork (.fork (leaf 102158438020456222074355730) (.fork (leaf 140848787191137255437123730) (leaf 1744981))) (.fork (leaf 64327672045651) (.fork (leaf 51132995624981) (leaf 64327135158341)))) (.fork (.fork (leaf 46734814781461) (.fork (leaf 64327135158293) (leaf 102762974726248130400632900))) (.fork (leaf 102762089264516544363790356) (.fork (leaf 102762974708232082422267924) (leaf 102762974726248130400518164)))))) (.fork (.fork (.fork (.fork (leaf 134705007206611) (.fork (leaf 121510599237829) (leaf 134705007239381))) (.fork (leaf 121510599237781) (.fork (leaf 134705007206597) (leaf 134705007206549)))) (.fork (.fork (leaf 141453323896930263275028676) (.fork (leaf 141452438435198677238186132) (leaf 141453323878914215296663700))) (.fork (leaf 141453323896928613806145684) (.fork (leaf 141453323896930263274913940) (leaf 1761367))))) (.fork (.fork (.fork (leaf 103366625961301253300994070) (.fork (leaf 103367511432038939215151126) (leaf 103367511405016791359471638))) (.fork (leaf 103367511432038939215052822) (.fork (leaf 122610110882003) (leaf 122610110881991)))) (.fork (.fork (leaf 135804250415303) (.fork (leaf 119311441649815) (leaf 135804116164759))) (.fork (leaf 135804653068439) (.fork (leaf 135804116066455) (leaf 142057860602721072089546950))))))) (.fork (.fork (.fork (.fork (.fork (leaf 142056975131983386175389846) (leaf 142057860602721072089546902)) (.fork (leaf 142057860575698924233867414) (.fork (leaf 142057860602721072089448598) (leaf 142057860602720521998090390)))) (.fork (.fork (leaf 1777753) (.fork (leaf 48934106603545) (leaf 48934106505241))) (.fork (leaf 48933972287513) (.fork (leaf 103972048137830297584173080) (leaf 123709622509781))))) (.fork (.fork (.fork (leaf 119311441764553) (.fork (leaf 136903762043093) (leaf 123709622509769))) (.fork (leaf 136904298930391) (.fork (leaf 123709622509721) (leaf 136903762043081)))) (.fork (.fork (leaf 119311441666201) (.fork (leaf 136903762043033) (leaf 123709622493385))) (.fork (leaf 136904298930389) (.fork (leaf 123709622493337) (leaf 136903762026649)))))) (.fork (.fork (.fork (.fork (leaf 136904298930377) (.fork (leaf 136904298930329) (leaf 1794139))) (.fork (leaf 67626206978075) (.fork (leaf 67626341195803) (leaf 67626072629275)))) (.fork (.fork (leaf 138003542139035) (.fork (leaf 138003676356763) (leaf 138003407855771))) (.fork (leaf 138003407790235) (.fork (leaf 1810525) (leaf 68725718556749))))) (.fork (.fork (.fork (leaf 51132995575837) (.fork (leaf 68725718491165) (leaf 105181121531399715726983196))) (.fork (leaf 139103322218709) (.fork (leaf 123709890928797) (leaf 139103053717661)))) (.fork (.fork (leaf 143871470702081848601379020) (.fork (leaf 143871470702081848601313436) (leaf 143871470688569400049107100))) (.fork (leaf 1826911) (.fork (leaf 69825364418639) (leaf 52232641437727))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 69825364418591) (leaf 69825364353055)) (.fork (leaf 105785658228184424664186958) (.fork (leaf 105785658228184424664186910) (leaf 123710025162959)))) (.fork (.fork (leaf 140202833862871) (.fork (leaf 123710025162911) (leaf 123710025097375))) (.fork (leaf 140202833862815) (.fork (leaf 140202699579551) (leaf 123710025212113))))) (.fork (.fork (.fork (leaf 145080544100153216969932960) (.fork (leaf 145080544100153216969867424) (leaf 145080544100153216701431968))) (.fork (leaf 145080544100152117189804192) (.fork (leaf 98) (leaf 226)))) (.fork (.fork (leaf 7181475939) (.fork (leaf 6913024067) (leaf 6913024035))) (.fork (leaf 7718330435) (.fork (leaf 7718330403) (leaf 6644326435)))))) (.fork (.fork (.fork (.fork (leaf 876496006111077417330701516834) (.fork (leaf 15504023779) (leaf 16309330147))) (.fork (leaf 15369789635) (.fork (leaf 15772475619) (leaf 16309346531)))) (.fork (.fork (leaf 16309379299) (.fork (leaf 15772442819) (leaf 15772442787))) (.fork (leaf 16309313731) (.fork (leaf 16309313699) (leaf 1193447346517305449837751713954))))) (.fork (.fork (.fork (leaf 1876069) (.fork (leaf 64328477483107) (leaf 57731139264581))) (.fork (leaf 57731139264549) (.fork (leaf 64328745918563) (leaf 59930162520101)))) (.fork (.fork (leaf 64328209031237) (.fork (leaf 107598678076773038304034852) (leaf 130307766132963))) (.fork (leaf 134705812644067) (.fork (leaf 128108474425541) (leaf 128108474425509))))))) (.fork (.fork (.fork (.fork (.fork (leaf 134706081079523) (leaf 130307497681093)) (.fork (leaf 130307497681061) (.fork (leaf 134705544192197) (leaf 134705544192165)))) (.fork (.fork (leaf 146289027247455171178430628) (.fork (leaf 1892455) (leaf 61029942616163))) (.fork (leaf 65427989127267) (.fork (leaf 57731273482311) (leaf 57731273482279))))) (.fork (.fork (.fork (leaf 61029808365607) (.fork (leaf 65427854876743) (leaf 65427854876711))) (.fork (leaf 56631493189671) (.fork (leaf 108203214782563847118569510) (leaf 131407277777123)))) (.fork (.fork (leaf 135805324288227) (.fork (leaf 128108608643271) (leaf 128108608643239))) (.fork (leaf 135805726941411) (.fork (leaf 131407143526599) (leaf 131407143526567)))))) (.fork (.fork (.fork (.fork (leaf 135805190037703) (.fork (leaf 135805190037671) (leaf 127008828350631))) (.fork (leaf 1908841) (.fork (leaf 57731273269289) (leaf 57731139051561)))) (.fork (.fork (leaf 108807751488355205487820840) (.fork (leaf 108807751488355205487591464) (leaf 108807751488355205353373736))) (.fork (leaf 136905372803303) (.fork (leaf 132506789404873) (leaf 132506789404841))))) (.fork (.fork (.fork (leaf 136904835915977) (.fork (leaf 136904835915945) (leaf 128108608430249))) (.fork (leaf 136905372803301) (.fork (leaf 132506789388489) (leaf 132506789388457)))) (.fork (.fork (leaf 136904835899593) (.fork (leaf 136904835899561) (leaf 128108474212521))) (.fork (leaf 136905372803273) (.fork (leaf 136905372803241) (leaf 132506789159081)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136904835670185) (leaf 147497805479605312215908520)) (.fork (leaf 1925227) (.fork (leaf 67627280851043) (leaf 67627415068771)))) (.fork (.fork (leaf 67627146567755) (.fork (leaf 67627146567723) (leaf 138004616012003))) (.fork (leaf 138004750229731) (.fork (leaf 138004481728715) (leaf 1941613))))) (.fork (.fork (.fork (leaf 68726792429645) (.fork (leaf 59930162339885) (leaf 68726792233005))) (.fork (leaf 139104396091621) (.fork (leaf 132507057823917) (leaf 139104396091565)))) (.fork (.fork (leaf 148707174052606756505026764) (.fork (leaf 148706731317236538923385004) (leaf 148707174039094307952623788))) (.fork (leaf 1957999) (.fork (leaf 61029808201775) (leaf 69826438094895)))))) (.fork (.fork (.fork (.fork (leaf 110621361578709332567834702) (.fork (leaf 140203907735783) (leaf 132507192058063))) (.fork (leaf 132507192058031) (.fork (leaf 140203907735759) (leaf 140203907735727)))) (.fork (.fork (leaf 132507191861423) (.fork (leaf 140203773452463) (leaf 149311710749391465442230478))) (.fork (leaf 149311710749391465442230446) (.fork (leaf 149311194236051052899713198) (leaf 149311710744885116767158446))))) (.fork (.fork (.fork (leaf 132507192107241) (.fork (leaf 132507192107217) (leaf 132507192074449))) (.fork (leaf 132507191877809) (.fork (leaf 132507057856721) (leaf 132507057660081)))) (.fork (.fork (leaf 132506789224625) (.fork (leaf 149916247450678124873580752) (leaf 149916247450678124873580720))) (.fork (leaf 149916247450678124873384112) (.fork (leaf 149916247450678124604948656) (leaf 149916247450677025093320880))))))) (.fork (.fork (.fork (.fork (.fork (leaf 138005152948451) (leaf 138005287166179)) (.fork (leaf 138005018599635) (.fork (leaf 2007157) (leaf 68727329300533)))) (.fork (.fork (leaf 68727329169461) (.fork (leaf 64328208916533) (leaf 112434676557187077582389332))) (.fork (leaf 139104933028069) (.fork (leaf 139104933028053) (leaf 139104933028021))))) (.fork (.fork (.fork (leaf 136905641205973) (.fork (leaf 136905641205941) (leaf 136905641074869))) (.fork (leaf 151125025714356761367576756) (.fork (leaf 2023543) (leaf 69826975162423)))) (.fork (.fork (leaf 69826975031351) (.fork (leaf 65427854778423) (leaf 113039213253971786519593046))) (.fork (leaf 113039213253971786519461942) (.fork (leaf 140204444672231) (leaf 140204444672215)))))) (.fork (.fork (.fork (.fork (leaf 140204444672183) (.fork (leaf 136905775440087) (leaf 136905775440055))) (.fork (leaf 136905775308983) (.fork (leaf 140204310192311) (leaf 136905775554745)))) (.fork (.fork (leaf 136905775456473) (.fork (leaf 136905775456441) (leaf 136905641238745))) (.fork (leaf 152334099125940578825339096) (.fork (leaf 152334099125940578825339064) (leaf 152334099125940578825207992))))) (.fork (.fork (.fork (leaf 152334099125940578019901624) (.fork (leaf 152334099125939478508273848) (leaf 122))) (.fork (leaf 8389615723) (.fork (leaf 8255332443) (leaf 8255332411)))) (.fork (.fork (leaf 8255266907) (.fork (leaf 8255135803) (leaf 935920755438411884356153589818))) (.fork (leaf 17114833147) (.fork (leaf 16980599027) (leaf 16980599019))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 17114816755) (leaf 16846315755)) (.fork (leaf 16846315707) (.fork (leaf 16846250203) (leaf 16846250171)))) (.fork (.fork (leaf 1252872095844639916863203786938) (.fork (leaf 2072701) (leaf 70926889607285))) (.fork (leaf 68727732084845) (.fork (leaf 114852675792886373586534460) (leaf 139105067245805))))) (.fork (.fork (.fork (leaf 139105067245789) (.fork (leaf 139105067245757) (leaf 139105067180253))) (.fork (leaf 139105067180221) (.fork (leaf 139105067049149) (leaf 153543024963568506460930236)))) (.fork (.fork (leaf 2089087) (.fork (leaf 70927023825015) (leaf 70927023825007))) (.fork (leaf 69827243729007) (.fork (leaf 69827243728991) (leaf 69827243728959)))))) (.fork (.fork (.fork (.fork (leaf 140204578889967) (leaf 140204578889919)) (.fork (leaf 140204578824415) (.fork (leaf 140204578824383) (leaf 154147487882384119948886206)))) (.fork (.fork (leaf 141304358904001) (.fork (leaf 141304358772929) (leaf 141304224686273))) (.fork (leaf 141304224555201) (.fork (leaf 141303956250817) (leaf 141303956119745))))) (.fork (.fork (.fork (leaf 141303419248833) (.fork (leaf 4210947) (leaf 4235779))) (.fork (leaf 4243715) (.fork (leaf 4268551) (leaf 4276483)))) (.fork (.fork (leaf 4301323) (.fork (leaf 4309251) (leaf 4334095))) (.fork (leaf 4342019) (.fork (leaf 4366867) (leaf 4227333))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4243717) (leaf 4210951)) (.fork (leaf 4260103) (.fork (leaf 4243725) (leaf 4210959)))) (.fork (.fork (leaf 4260111) (.fork (leaf 4227349) (leaf 4243733))) (.fork (leaf 4260119) (.fork (leaf 4227353) (leaf 4260121))))) (.fork (.fork (.fork (leaf 4276505) (.fork (leaf 4325657) (leaf 4210971))) (.fork (leaf 4243739) (.fork (leaf 4292891) (leaf 4325659)))) (.fork (.fork (leaf 4342043) (.fork (leaf 4227357) (leaf 4243741))) (.fork (leaf 4210975) (.fork (leaf 4260127) (leaf 4227365)))))) (.fork (.fork (.fork (.fork (leaf 4243749) (.fork (leaf 4210983) (leaf 4260135))) (.fork (leaf 4227369) (.fork (leaf 4260137) (leaf 4276521)))) (.fork (.fork (leaf 4309289) (.fork (leaf 4358441) (leaf 4210987))) (.fork (leaf 4292907) (.fork (leaf 4227373) (leaf 4243757))))) (.fork (.fork (.fork (leaf 4210991) (.fork (leaf 4260143) (leaf 4210995))) (.fork (leaf 4325683) (.fork (leaf 4227381) (leaf 4243765)))) (.fork (.fork (leaf 4210999) (.fork (leaf 4260151) (leaf 4227393))) (.fork (leaf 4292929) (.fork (leaf 4211015) (leaf 4260167)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4227401) (leaf 4260169)) (.fork (leaf 4276553) (.fork (leaf 4309321) (leaf 4342089)))) (.fork (.fork (leaf 4211019) (.fork (leaf 4309323) (leaf 4227405))) (.fork (leaf 4243789) (.fork (leaf 4211023) (leaf 4260175))))) (.fork (.fork (.fork (leaf 4227409) (.fork (leaf 4292945) (leaf 4211027))) (.fork (leaf 4276563) (.fork (leaf 4325715) (leaf 4227413)))) (.fork (.fork (leaf 4243797) (.fork (leaf 4211031) (leaf 4260183))) (.fork (leaf 4227417) (.fork (leaf 4325721) (leaf 4227421)))))) (.fork (.fork (.fork (.fork (leaf 4243805) (.fork (leaf 4211039) (leaf 4211043))) (.fork (leaf 4243811) (.fork (leaf 4276579) (leaf 4309347)))) (.fork (.fork (leaf 4358499) (.fork (leaf 4227429) (leaf 4243813))) (.fork (leaf 4211047) (.fork (leaf 4227433) (leaf 4211055))))) (.fork (.fork (.fork (leaf 4227445) (.fork (leaf 4211063) (leaf 4260215))) (.fork (leaf 4211067) (.fork (leaf 4292987) (leaf 4358523)))) (.fork (.fork (leaf 4227453) (.fork (leaf 4432411) (leaf 4465183))) (.fork (leaf 4497955) (.fork (leaf 4530727) (leaf 4563499))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4424069) (leaf 4440453)) (.fork (leaf 4424073) (.fork (leaf 4456841) (leaf 4473225)))) (.fork (.fork (leaf 4424077) (.fork (leaf 4440461) (leaf 4407695))) (.fork (leaf 4489615) (.fork (leaf 4424081) (leaf 4456849))))) (.fork (.fork (.fork (leaf 4489617) (.fork (leaf 4506001) (leaf 4538769))) (.fork (leaf 4424089) (.fork (leaf 4456857) (leaf 4473241)))) (.fork (.fork (leaf 4522393) (.fork (leaf 4538777) (leaf 4440477))) (.fork (leaf 4407711) (.fork (leaf 4456863) (leaf 4489631)))))) (.fork (.fork (.fork (.fork (leaf 4522399) (.fork (leaf 4538783) (leaf 4424101))) (.fork (leaf 4407719) (.fork (leaf 4456871) (leaf 4473255)))) (.fork (.fork (leaf 4555175) (.fork (leaf 4424105) (leaf 4456873))) (.fork (leaf 4473257) (.fork (leaf 4506025) (leaf 4407723))))) (.fork (.fork (.fork (leaf 4440491) (.fork (leaf 4489643) (leaf 4506027))) (.fork (leaf 4424109) (.fork (leaf 4440493) (leaf 4489645)))) (.fork (.fork (leaf 4407727) (.fork (leaf 4456879) (leaf 4506031))) (.fork (leaf 4407731) (.fork (leaf 4440499) (leaf 4473267))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522419) (leaf 4424117)) (.fork (leaf 4440501) (.fork (leaf 4407735) (leaf 4456887)))) (.fork (.fork (leaf 4522423) (.fork (leaf 4424125) (leaf 4440509))) (.fork (leaf 4424129) (.fork (leaf 4456897) (leaf 4489665))))) (.fork (.fork (.fork (leaf 4522433) (.fork (leaf 4555201) (leaf 4440517))) (.fork (leaf 4407751) (.fork (leaf 4456903) (leaf 4473287)))) (.fork (.fork (leaf 4506055) (.fork (leaf 4538823) (leaf 4424137))) (.fork (leaf 4456905) (.fork (leaf 4473289) (leaf 4407755)))))) (.fork (.fork (.fork (.fork (leaf 4440523) (leaf 4489675)) (.fork (leaf 4407759) (.fork (leaf 4456911) (leaf 4506063)))) (.fork (.fork (leaf 4407763) (.fork (leaf 4424149) (leaf 4440533))) (.fork (leaf 4407767) (.fork (leaf 4456919) (leaf 4473303))))) (.fork (.fork (.fork (leaf 4424157) (.fork (leaf 4440541) (leaf 4489693))) (.fork (leaf 4424161) (.fork (leaf 4456929) (leaf 4489697)))) (.fork (.fork (leaf 4522465) (.fork (leaf 4538849) (leaf 4407779))) (.fork (leaf 4440547) (.fork (leaf 4473315) (leaf 4506083))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4424165) (leaf 4440549)) (.fork (leaf 4473317) (.fork (leaf 4424169) (leaf 4473321)))) (.fork (.fork (leaf 4424173) (.fork (leaf 4440557) (leaf 4407791))) (.fork (leaf 4456943) (.fork (leaf 4489711) (leaf 4424177))))) (.fork (.fork (.fork (leaf 4456945) (.fork (leaf 4489713) (leaf 4506097))) (.fork (leaf 4555249) (.fork (leaf 4424181) (leaf 4424185)))) (.fork (.fork (leaf 4456953) (.fork (leaf 4473337) (leaf 4522489))) (.fork (leaf 4555257) (.fork (leaf 4407803) (leaf 4440571)))))) (.fork (.fork (.fork (.fork (leaf 4489723) (.fork (leaf 4522491) (leaf 4424189))) (.fork (leaf 4440573) (.fork (leaf 4407807) (leaf 4456959)))) (.fork (.fork (leaf 4489727) (.fork (leaf 4522495) (leaf 4555263))) (.fork (leaf 9663807499) (.fork (leaf 9664815120) (leaf 1335307))))) (.fork (.fork (.fork (leaf 11274616843) (.fork (leaf 1531915) (leaf 1597451))) (.fork (leaf 13825564750) (.fork (leaf 1794059) (leaf 15033171979)))) (.fork (.fork (leaf 15033524320) (.fork (leaf 1925131) (leaf 1925259))) (.fork (leaf 16107044875) (.fork (leaf 16107266160) (leaf 1990667)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1990795) (leaf 9663832080)) (.fork (leaf 9866182672) (.fork (leaf 83572547584016) (leaf 9663963152)))) (.fork (.fork (leaf 10939924496) (.fork (leaf 92368640737296) (leaf 94567664025616))) (.fork (leaf 95667175669776) (.fork (leaf 98965710602256) (leaf 100065222246416))))) (.fork (.fork (.fork (leaf 9664159760) (.fork (leaf 12550537232) (leaf 9664225296))) (.fork (leaf 13087408144) (.fork (leaf 109960827043856) (leaf 113259361976336)))) (.fork (.fork (leaf 116557896908816) (.fork (leaf 9664421904) (leaf 14698020880))) (.fork (leaf 123154966773776) (.fork (leaf 9664552976) (leaf 15771762704)))))) (.fork (.fork (.fork (.fork (leaf 131951059927056) (.fork (leaf 9664618512) (leaf 16308633616))) (.fork (leaf 10201751576) (.fork (leaf 1335315) (leaf 1204259)))) (.fork (.fork (leaf 1335443) (.fork (leaf 11274616851) (leaf 11275493416))) (.fork (leaf 12080021523) (.fork (leaf 12214255635) (leaf 12215017526))))) (.fork (.fork (.fork (leaf 1531923) (.fork (leaf 1204283) (leaf 1204291))) (.fork (leaf 1597587) (.fork (leaf 13422977096) (leaf 13825064979)))) (.fork (.fork (leaf 13825630286) (.fork (leaf 14227767315) (leaf 14228283476))) (.fork (leaf 1794067) (.fork (leaf 1204315) (leaf 15033171987))))))) (.fork (.fork (.fork (.fork (.fork (leaf 15033589856) (leaf 876563)) (.fork (leaf 1925139) (.fork (leaf 1204331) (leaf 1925267)))) (.fork (.fork (leaf 16107044883) (.fork (leaf 16107331696) (leaf 942099))) (.fork (leaf 1204339) (.fork (leaf 1990803) (leaf 10939990040))))) (.fork (.fork (.fork (leaf 92369177608216) (.fork (leaf 94568200896536) (leaf 95667712540696))) (.fork (leaf 98966247473176) (.fork (leaf 100065759117336) (leaf 12550602776)))) (.fork (.fork (leaf 13087473688) (.fork (leaf 109961363914776) (leaf 113259898847256))) (.fork (leaf 116558433779736) (.fork (leaf 10201292824) (leaf 14698086424)))))) (.fork (.fork (.fork (.fork (leaf 123155503644696) (.fork (leaf 15771828248) (leaf 131951596797976))) (.fork (leaf 16308699160) (.fork (leaf 11274616867) (leaf 11275624488)))) (.fork (.fork (leaf 11544059948) (.fork (leaf 483363) (leaf 1531939))) (.fork (leaf 1335355) (.fork (leaf 1532067) (leaf 1335363))))) (.fork (.fork (.fork (leaf 13422362659) (.fork (leaf 13825064995) (leaf 13825761358))) (.fork (leaf 14228414548) (.fork (leaf 745507) (leaf 1794083)))) (.fork (.fork (leaf 1335387) (.fork (leaf 1794211) (leaf 15033172003))) (.fork (leaf 15033720928) (.fork (leaf 1925155) (leaf 1335403)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1925283) (leaf 16107044899)) (.fork (leaf 16107462768) (.fork (leaf 1990691) (leaf 100066832859176)))) (.fork (.fork (leaf 11274772520) (.fork (leaf 12550733864) (leaf 11274838056))) (.fork (leaf 13087604776) (.fork (leaf 113260972589096) (leaf 116559507521576))))) (.fork (.fork (.fork (leaf 11275034664) (.fork (leaf 14698217512) (leaf 123156577386536))) (.fork (leaf 11275165736) (.fork (leaf 15771959336) (leaf 131952670539816)))) (.fork (.fork (leaf 16308830248) (.fork (leaf 95669054717996) (leaf 100067101294636))) (.fork (leaf 13087637548) (.fork (leaf 113261241024556) (leaf 14698250284)))))) (.fork (.fork (.fork (.fork (leaf 123156845821996) (leaf 15771992108)) (.fork (leaf 131952938975276) (.fork (leaf 16308863020) (leaf 13087653934)))) (.fork (.fork (leaf 113261375242286) (.fork (leaf 11677687854) (leaf 14698266670))) (.fork (leaf 123156980039726) (.fork (leaf 131953073193006) (leaf 11677884462))))) (.fork (.fork (.fork (leaf 100067638165556) (.fork (leaf 12550832180) (leaf 12080144436))) (.fork (leaf 123157382692916) (.fork (leaf 12080472116) (leaf 131953475846196)))) (.fork (.fork (leaf 12080537652) (.fork (leaf 12550848566) (leaf 12214362166))) (.fork (leaf 13087719478) (.fork (leaf 113261912113206) (leaf 12214558774))))))) (.fork (.fork (.fork (.fork (.fork (leaf 123157516910646) (leaf 12214689846)) (.fork (leaf 131953610063926) (.fork (leaf 12214755382) (leaf 548923)))) (.fork (.fork (leaf 1531971) (.fork (leaf 1597627) (leaf 13423304776))) (.fork (leaf 13825065019) (.fork (leaf 13825957966) (leaf 1794107))))) (.fork (.fork (.fork (leaf 1531995) (.fork (leaf 15033172027) (leaf 15033917536))) (.fork (leaf 876603) (.fork (leaf 1925179) (leaf 1532011)))) (.fork (.fork (leaf 1925307) (.fork (leaf 16107044923) (leaf 16107659376))) (.fork (leaf 942139) (.fork (leaf 1532019) (leaf 1990843)))))) (.fork (.fork (.fork (.fork (leaf 13423370312) (.fork (leaf 13825065027) (leaf 13826023502))) (.fork (leaf 14227767363) (.fork (leaf 14228676692) (leaf 745539)))) (.fork (.fork (leaf 1794115) (.fork (leaf 1597531) (leaf 1794243))) (.fork (leaf 15033172035) (.fork (leaf 15033983072) (leaf 876611))))) (.fork (.fork (.fork (leaf 1925187) (.fork (leaf 1597547) (leaf 1925315))) (.fork (leaf 16107044931) (.fork (leaf 16107724912) (leaf 942147)))) (.fork (.fork (leaf 14698479688) (.fork (leaf 123158724870216) (leaf 15772221512))) (.fork (leaf 131954818023496) (.fork (leaf 16309092424) (leaf 13825171534)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 14698528846) (leaf 123159127523406)) (.fork (leaf 13825302606) (.fork (leaf 15772270670) (leaf 131955220676686)))) (.fork (.fork (leaf 13825368142) (.fork (leaf 16309141582) (leaf 14698578004))) (.fork (leaf 123159530176596) (.fork (leaf 14227955796) (leaf 131955623329876))))) (.fork (.fork (.fork (leaf 14228021332) (.fork (leaf 16309190740) (leaf 15033172059))) (.fork (leaf 15034179680) (.fork (leaf 876635) (leaf 1925211)))) (.fork (.fork (leaf 1794155) (.fork (leaf 1925339) (leaf 16107044955))) (.fork (leaf 16107921520) (.fork (leaf 942171) (leaf 1794163)))))) (.fork (.fork (.fork (.fork (leaf 1990875) (.fork (leaf 15033262176) (leaf 15772418144))) (.fork (leaf 131956428636256) (.fork (leaf 15033327712) (leaf 16309289056)))) (.fork (.fork (leaf 16107044971) (.fork (leaf 16108052592) (leaf 1990763))) (.fork (leaf 1925235) (.fork (leaf 16107069552) (leaf 16309420144))))) (.fork (.fork (.fork (leaf 113) (.fork (leaf 97) (leaf 17))) (.fork (leaf 738238467) (.fork (leaf 9329221763) (leaf 108311895646339)))) (.fork (.fork (leaf 12645390409731) (.fork (leaf 83022725570691) (leaf 109411004637315))) (.fork (leaf 91819355463811) (.fork (leaf 22541666164741) (leaf 1138699))))))) (.fork (.fork (.fork (.fork (.fork (leaf 14844279480323) (leaf 14844413698051)) (.fork (leaf 23641312026627) (.fork (leaf 41233498071043) (leaf 95118293049477)))) (.fork (.fork (leaf 96216999387271) (.fork (leaf 120295719893927177397289094) (leaf 114910844559501))) (.fork (leaf 114909770817673) (.fork (leaf 120900256527653245146988680) (leaf 99516339626117))))) (.fork (.fork (.fork (leaf 117108525670533) (.fork (leaf 117110136348821) (leaf 47830836371463))) (.fork (leaf 118207768879239) (.fork (leaf 118209782145159) (leaf 122712686017380005652349062)))) (.fork (.fork (leaf 48930482233365) (.fork (leaf 48929945329673) (leaf 1946378251))) (.fork (leaf 6107160603) (.fork (leaf 12550643867) (leaf 14698127515)))))) (.fork (.fork (.fork (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 86322065875085) (leaf 103914386186381))) (.fork (leaf 1318945) (.fork (leaf 106113677893777) (leaf 123708011454621)))) (.fork (.fork (leaf 123708011454617) (.fork (leaf 54429248413699) (leaf 124806583574659))) (.fork (leaf 127005338443943) (.fork (leaf 127004935774343) (leaf 128104447402149))))) (.fork (.fork (.fork (leaf 91277957880799342247591950) (.fork (leaf 96218744414351) (leaf 105015105904783))) (.fork (leaf 131404458746027) (.fork (leaf 105015105872015) (leaf 131403384938639)))) (.fork (.fork (leaf 131404458745999) (.fork (leaf 129968307114532419996565670) (leaf 64324987412517))) (.fork (leaf 64324987297813) (.fork (leaf 103915996995749) (leaf 135802505322675))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 135802505322647) (leaf 132386453901670706190794902)) (.fork (leaf 67623924949019) (.fork (leaf 138001260109979) (leaf 138001260044443)))) (.fork (.fork (leaf 134804600693310393056346270) (.fork (leaf 8657575997) (leaf 8657575985))) (.fork (leaf 17248559265) (.fork (leaf 127008023044231) (leaf 48933166964805))))) (.fork (.fork (.fork (leaf 57729796874309) (.fork (leaf 57730333810761) (leaf 57729796874249))) (.fork (leaf 137825513366366805143617672) (.fork (leaf 59928820162635) (leaf 44535523106831)))) (.fork (.fork (leaf 43435743043599) (.fork (leaf 100949364644900102929465358) (leaf 139639713815582235803828366))) (.fork (leaf 102762974726248130400632852) (.fork (leaf 134704470319253) (leaf 141453323896930263275028628)))))) (.fork (.fork (.fork (.fork (leaf 122609976631495) (.fork (leaf 135804653068499) (leaf 122609976631447))) (.fork (leaf 135804653068487) (.fork (leaf 122609976533143) (leaf 123709622395033)))) (.fork (.fork (leaf 67626072694811) (.fork (leaf 139103322218653) (leaf 140202833862863))) (.fork (leaf 140202699579599) (.fork (leaf 144476007398866557538517150) (leaf 123709890961617))))) (.fork (.fork (.fork (leaf 123709622460577) (.fork (leaf 6913040483) (leaf 7718346851))) (.fork (leaf 7718363235) (.fork (leaf 15772459235) (leaf 59930430972003)))) (.fork (.fork (leaf 61029808365639) (.fork (leaf 146893563953245979992965286) (leaf 110016824881924623630630956))) (.fork (leaf 139104127590573) (.fork (leaf 69826438291503) (leaf 110621361578709332567834670))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1990771) (leaf 67627817787491)) (.fork (leaf 67627952005219) (.fork (leaf 67627683438675) (leaf 67627683438643)))) (.fork (.fork (leaf 112434676557187077582389300) (.fork (leaf 69826975162455) (leaf 136905775554793))) (.fork (leaf 136905641238713) (.fork (leaf 136904835801273) (leaf 8389615707))))) (.fork (.fork (.fork (leaf 8389615675) (.fork (leaf 8523833435) (leaf 8255266875))) (.fork (leaf 16980598971) (.fork (leaf 17114816699) (leaf 16846315739)))) (.fork (.fork (leaf 68727732084829) (.fork (leaf 69827243663455) (leaf 115457138711701987074490430))) (.fork (leaf 140204578889951) (.fork (leaf 140204578693311) (leaf 4276487)))))) (.fork (.fork (.fork (.fork (leaf 4227341) (.fork (leaf 4292895) (leaf 4309291))) (.fork (leaf 4260185) (.fork (leaf 4309353) (leaf 4227437)))) (.fork (.fork (leaf 4260207) (.fork (leaf 4243835) (leaf 4211071))) (.fork (leaf 4260223) (.fork (leaf 4456847) (leaf 4407703))))) (.fork (.fork (.fork (leaf 4456855) (.fork (leaf 4473239) (leaf 4407707))) (.fork (leaf 4440475) (.fork (leaf 4489627) (leaf 4538779)))) (.fork (.fork (leaf 4424093) (.fork (leaf 4489629) (leaf 4538781))) (.fork (leaf 4555177) (.fork (leaf 4506029) (leaf 4489647)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4473269) (leaf 4407743)) (.fork (leaf 4456895) (.fork (leaf 4424133) (leaf 4506057)))) (.fork (.fork (leaf 4538825) (.fork (leaf 4473301) (leaf 4407775))) (.fork (leaf 4456927) (.fork (leaf 4407783) (leaf 4473319))))) (.fork (.fork (.fork (leaf 4489709) (.fork (leaf 4555259) (leaf 4489725))) (.fork (leaf 4522493) (.fork (leaf 4555261) (leaf 1204235)))) (.fork (.fork (leaf 1138707) (.fork (leaf 10200743947) (leaf 10201686040))) (.fork (leaf 286731) (.fork (leaf 1138723) (leaf 11275427880)))))) (.fork (.fork (.fork (.fork (leaf 11543863340) (.fork (leaf 11677319179) (leaf 12080021515))) (.fork (leaf 12214255627) (.fork (leaf 1138747) (leaf 548875)))) (.fork (.fork (leaf 1138755) (.fork (leaf 13422362635) (leaf 13422911560))) (.fork (leaf 13825064971) (.fork (leaf 14227767307) (leaf 1138779))))) (.fork (.fork (.fork (leaf 1138795) (.fork (leaf 942091) (leaf 1138803))) (.fork (leaf 10200743955) (.fork (leaf 286739) (leaf 1532051)))) (.fork (.fork (leaf 548883) (.fork (leaf 13422362643) (leaf 1990675))) (.fork (leaf 10200834072) (.fork (leaf 10201030680) (leaf 10201096216))))))) (.fork (.fork (.fork (.fork (.fork (leaf 10201423896) (leaf 10201489432)) (.fork (leaf 11543085091) (.fork (leaf 12080021539) (leaf 12080930868)))) (.fork (.fork (leaf 13423108168) (.fork (leaf 14227767331) (leaf 1335411))) (.fork (leaf 98967321215016) (.fork (leaf 109962437656616) (leaf 11275231272))))) (.fork (.fork (.fork (leaf 11543207980) (.fork (leaf 12550766636) (leaf 109962706092076))) (.fork (leaf 116559775957036) (.fork (leaf 11543470124) (leaf 11543601196)))) (.fork (.fork (leaf 12550783022) (.fork (leaf 109962840309806) (leaf 16308879406))) (.fork (leaf 12080078900) (.fork (leaf 109963242962996) (leaf 116560312827956)))))) (.fork (.fork (.fork (.fork (leaf 12080341044) (.fork (leaf 109963377180726) (leaf 116560447045686))) (.fork (leaf 14698332214) (.fork (leaf 16308944950) (leaf 13422362683)))) (.fork (.fork (leaf 14227767355) (.fork (leaf 14228611156) (leaf 1990715))) (.fork (leaf 13422362691) (.fork (leaf 1990723) (leaf 1597555))))) (.fork (.fork (.fork (leaf 113263120072776) (.fork (leaf 116561655005256) (leaf 13422518344))) (.fork (leaf 13422649416) (.fork (leaf 13422714952) (leaf 116562057658446)))) (.fork (.fork (leaf 14227824724) (.fork (leaf 15772319828) (leaf 1990747))) (.fork (leaf 76) (.fork (leaf 250) (leaf 154))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem bankLink {f : Nat → Bool} (m : CertH5.Model f) (extraU0 : Valid f (neg 56)) (extraU1 : Valid f (neg 48)) (extraU2 : Valid f (pos 38)) (extraU3 : Valid f (neg 8)) :
    Replay.Claims f bank :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)), (m.pinC 0 1 (by decide))⟩, ⟨(m.upC 0 0 [1, 2] (by decide)), ⟨(m.upC 0 0 [2, 16] (by decide)), (m.upC 0 0 [2, 32] (by decide))⟩⟩⟩, ⟨⟨(m.upC 0 0 [8, 16] (by decide)), ⟨(m.upC 0 0 [8, 32] (by decide)), (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩, ⟨(m.upC 0 1 [1, 2] (by decide)), ⟨(m.upC 0 1 [1, 8] (by decide)), (m.upC 0 1 [1, 16] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 0 1 [1, 32] (by decide)), ⟨(m.upC 0 1 [4, 16] (by decide)), (m.upC 0 1 [4, 32] (by decide))⟩⟩, ⟨(m.upC 0 1 [8, 16] (by decide)), ⟨(m.upC 0 1 [8, 32] (by decide)), (m.sepC 1 (by decide))⟩⟩⟩, ⟨⟨(m.upC 1 0 [0, 5, 9] (by decide)), ⟨(m.upC 1 0 [0, 9, 17] (by decide)), (m.upC 1 0 [0, 9, 33] (by decide))⟩⟩, ⟨(m.lowC 1 0 [3, 5, 9, 17, 33] (by decide)), ⟨(m.upC 1 1 [0, 3, 5] (by decide)), (m.upC 1 1 [0, 3, 9] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 1 1 [0, 3, 17] (by decide)), (m.upC 1 1 [0, 3, 33] (by decide))⟩, ⟨(m.upC 1 1 [0, 5, 9] (by decide)), ⟨(m.upC 1 1 [0, 5, 17] (by decide)), (m.upC 1 1 [0, 5, 33] (by decide))⟩⟩⟩, ⟨⟨(m.upC 1 1 [0, 9, 17] (by decide)), ⟨(m.upC 1 1 [0, 17, 33] (by decide)), (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))⟩⟩, ⟨(m.sepC 2 (by decide)), ⟨(m.upC 2 0 [0, 6, 18] (by decide)), (m.upC 2 0 [0, 6, 34] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 2 0 [0, 10, 18] (by decide)), ⟨(m.upC 2 0 [0, 10, 34] (by decide)), (m.upC 2 0 [0, 18, 34] (by decide))⟩⟩, ⟨(m.lowC 2 0 [3, 6, 10, 18, 34] (by decide)), ⟨(m.upC 2 1 [3, 0, 6] (by decide)), (m.upC 2 1 [3, 0, 10] (by decide))⟩⟩⟩, ⟨⟨(m.upC 2 1 [3, 0, 18] (by decide)), ⟨(m.upC 2 1 [3, 0, 34] (by decide)), (m.upC 2 1 [0, 6, 18] (by decide))⟩⟩, ⟨(m.upC 2 1 [0, 10, 34] (by decide)), ⟨(m.upC 2 1 [0, 18, 34] (by decide)), (m.sepC 3 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 3 0 [2, 11, 19] (by decide)), (m.upC 3 0 [2, 11, 35] (by decide))⟩, ⟨(m.upC 3 0 [2, 19, 35] (by decide)), ⟨(m.upC 3 0 [1, 11, 35] (by decide)), (m.upC 3 0 [1, 19, 35] (by decide))⟩⟩⟩, ⟨⟨(m.upC 3 0 [11, 19, 35] (by decide)), ⟨(m.upC 3 1 [1, 7, 11] (by decide)), (m.upC 3 1 [1, 7, 19] (by decide))⟩⟩, ⟨(m.upC 3 1 [1, 7, 35] (by decide)), ⟨(m.upC 3 1 [1, 11, 19] (by decide)), (m.upC 3 1 [1, 11, 35] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 3 1 [1, 19, 35] (by decide)), ⟨(m.upC 3 1 [7, 11, 19] (by decide)), (m.upC 3 1 [7, 11, 35] (by decide))⟩⟩, ⟨(m.upC 3 1 [7, 19, 35] (by decide)), ⟨(m.lowC 3 1 [2, 7, 11, 19, 35] (by decide)), (m.upC 4 1 [5, 0, 12] (by decide))⟩⟩⟩, ⟨⟨(m.upC 4 1 [6, 0, 12] (by decide)), ⟨(m.sepC 5 (by decide)), (m.upC 5 0 [1, 13, 37] (by decide))⟩⟩, ⟨(m.upC 5 0 [1, 21, 37] (by decide)), ⟨(m.upC 5 0 [13, 21, 37] (by decide)), (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 5 1 [7, 1, 13] (by decide)), ⟨(m.upC 5 1 [7, 1, 21] (by decide)), (m.upC 5 1 [7, 13, 21] (by decide))⟩⟩, ⟨(m.lowC 5 1 [4, 7, 13, 21, 37] (by decide)), ⟨(m.sepC 6 (by decide)), (m.upC 6 0 [2, 14, 22] (by decide))⟩⟩⟩, ⟨⟨(m.upC 6 0 [2, 14, 38] (by decide)), ⟨(m.upC 6 0 [2, 22, 38] (by decide)), (m.upC 6 0 [14, 22, 38] (by decide))⟩⟩, ⟨(m.lowC 6 0 [7, 4, 2, 14, 22] (by decide)), ⟨(m.lowC 6 0 [7, 4, 14, 22, 38] (by decide)), (m.upC 6 1 [7, 2, 14] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 6 1 [7, 14, 22] (by decide)), ⟨(m.upC 6 1 [7, 14, 38] (by decide)), (m.upC 6 1 [7, 22, 38] (by decide))⟩⟩, ⟨(m.upC 6 1 [14, 22, 38] (by decide)), ⟨(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide)), (m.upC 7 1 [6, 5, 3] (by decide))⟩⟩⟩, ⟨⟨(m.upC 7 1 [6, 5, 39] (by decide)), ⟨(m.upC 7 1 [6, 3, 39] (by decide)), (m.upC 7 1 [6, 23, 39] (by decide))⟩⟩, ⟨(m.upC 7 1 [5, 3, 39] (by decide)), ⟨(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)), (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)), (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))⟩, ⟨(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)), ⟨(m.sepC 8 (by decide)), (m.upC 8 0 [9, 12, 0] (by decide))⟩⟩⟩, ⟨⟨(m.upC 8 0 [10, 12, 0] (by decide)), ⟨(m.upC 8 1 [9, 12, 0] (by decide)), (m.upC 8 1 [10, 12, 0] (by decide))⟩⟩, ⟨(m.upC 8 1 [12, 0, 40] (by decide)), ⟨(m.sepC 9 (by decide)), (m.upC 9 0 [11, 13, 1] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 9 0 [11, 13, 25] (by decide)), ⟨(m.upC 9 0 [11, 13, 41] (by decide)), (m.upC 9 0 [11, 1, 25] (by decide))⟩⟩, ⟨(m.upC 9 0 [11, 1, 41] (by decide)), ⟨(m.upC 9 0 [11, 25, 41] (by decide)), (m.upC 9 0 [13, 1, 25] (by decide))⟩⟩⟩, ⟨⟨(m.upC 9 0 [13, 1, 41] (by decide)), ⟨(m.upC 9 0 [1, 25, 41] (by decide)), (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))⟩⟩, ⟨(m.upC 9 1 [11, 13, 1] (by decide)), ⟨(m.upC 9 1 [11, 13, 25] (by decide)), (m.upC 9 1 [11, 13, 41] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 9 1 [11, 1, 25] (by decide)), ⟨(m.upC 9 1 [11, 1, 41] (by decide)), (m.upC 9 1 [11, 25, 41] (by decide))⟩⟩, ⟨(m.upC 9 1 [1, 25, 41] (by decide)), ⟨(m.sepC 10 (by decide)), (m.upC 10 0 [11, 14, 2] (by decide))⟩⟩⟩, ⟨⟨(m.upC 10 0 [11, 14, 26] (by decide)), ⟨(m.upC 10 0 [11, 14, 42] (by decide)), (m.upC 10 0 [11, 2, 26] (by decide))⟩⟩, ⟨(m.upC 10 0 [11, 2, 42] (by decide)), ⟨(m.upC 10 0 [11, 26, 42] (by decide)), (m.upC 10 0 [14, 2, 26] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 10 0 [8, 14, 2, 26, 42] (by decide)), ⟨(m.upC 10 1 [11, 14, 26] (by decide)), (m.upC 10 1 [11, 14, 42] (by decide))⟩⟩, ⟨(m.upC 10 1 [11, 26, 42] (by decide)), ⟨(m.upC 10 1 [14, 2, 42] (by decide)), (m.upC 10 1 [14, 26, 42] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 11 (by decide)), ⟨(m.upC 11 0 [10, 9, 3] (by decide)), (m.upC 11 0 [10, 9, 43] (by decide))⟩⟩, ⟨(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)), ⟨(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)), (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)), (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))⟩, ⟨(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)), ⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)), (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)), ⟨(m.pinC 12 0 (by decide)), (m.upC 12 0 [13, 14] (by decide))⟩⟩, ⟨(m.upC 12 0 [13, 28] (by decide)), ⟨(m.upC 12 0 [13, 44] (by decide)), (m.upC 12 0 [14, 28] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)), ⟨(m.upC 12 1 [13, 14] (by decide)), (m.upC 12 1 [13, 8] (by decide))⟩⟩, ⟨(m.upC 12 1 [14, 28] (by decide)), ⟨(m.upC 12 1 [8, 28] (by decide)), (m.upC 12 1 [8, 44] (by decide))⟩⟩⟩, ⟨⟨(m.upC 12 1 [4, 28] (by decide)), ⟨(m.upC 12 1 [4, 44] (by decide)), (m.sepC 13 (by decide))⟩⟩, ⟨(m.upC 13 0 [12, 9, 5] (by decide)), ⟨(m.upC 13 0 [12, 9, 29] (by decide)), (m.upC 13 0 [12, 9, 45] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)), ⟨(m.upC 13 1 [12, 9, 29] (by decide)), (m.upC 13 1 [12, 9, 45] (by decide))⟩⟩, ⟨(m.upC 13 1 [12, 5, 45] (by decide)), ⟨(m.upC 13 1 [12, 29, 45] (by decide)), (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 14 (by decide)), ⟨(m.upC 14 0 [12, 10, 6] (by decide)), (m.upC 14 0 [12, 10, 30] (by decide))⟩⟩, ⟨(m.upC 14 0 [12, 10, 46] (by decide)), ⟨(m.upC 14 0 [12, 6, 46] (by decide)), (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 14 1 [12, 10, 6] (by decide)), ⟨(m.upC 14 1 [12, 10, 30] (by decide)), (m.upC 14 1 [12, 10, 46] (by decide))⟩⟩, ⟨(m.upC 14 1 [12, 6, 30] (by decide)), ⟨(m.upC 14 1 [12, 6, 46] (by decide)), (m.upC 14 1 [12, 30, 46] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)), ⟨(m.upC 15 0 [14, 11, 31] (by decide)), (m.upC 15 0 [13, 11, 31] (by decide))⟩⟩, ⟨(m.upC 15 1 [14, 7, 31] (by decide)), ⟨(m.upC 15 1 [14, 31, 47] (by decide)), (m.upC 15 1 [11, 7, 31] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.upC 15 1 [7, 31, 47] (by decide)), (m.upC 16 0 [17, 0, 48] (by decide))⟩, ⟨(m.upC 16 0 [18, 0, 48] (by decide)), ⟨(m.upC 16 0 [20, 0, 48] (by decide)), (m.upC 16 1 [17, 0, 48] (by decide))⟩⟩⟩, ⟨⟨(m.upC 16 1 [18, 0, 48] (by decide)), ⟨(m.sepC 17 (by decide)), (m.upC 17 0 [19, 21, 25] (by decide))⟩⟩, ⟨(m.upC 17 0 [19, 21, 1] (by decide)), ⟨(m.upC 17 0 [19, 21, 49] (by decide)), (m.upC 17 0 [19, 25, 1] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 17 0 [19, 25, 49] (by decide)), ⟨(m.upC 17 0 [19, 1, 49] (by decide)), (m.upC 17 0 [21, 25, 49] (by decide))⟩⟩, ⟨(m.lowC 17 0 [16, 21, 25, 1, 49] (by decide)), ⟨(m.upC 17 1 [19, 21, 25] (by decide)), (m.upC 17 1 [19, 21, 1] (by decide))⟩⟩⟩, ⟨⟨(m.upC 17 1 [19, 21, 49] (by decide)), ⟨(m.upC 17 1 [19, 25, 1] (by decide)), (m.upC 17 1 [19, 1, 49] (by decide))⟩⟩, ⟨(m.upC 17 1 [21, 25, 1] (by decide)), ⟨(m.upC 17 1 [21, 25, 49] (by decide)), (m.upC 17 1 [21, 1, 49] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 17 1 [25, 1, 49] (by decide)), (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))⟩, ⟨(m.sepC 18 (by decide)), ⟨(m.upC 18 0 [19, 22, 26] (by decide)), (m.upC 18 0 [19, 22, 2] (by decide))⟩⟩⟩, ⟨⟨(m.upC 18 0 [19, 22, 50] (by decide)), ⟨(m.upC 18 0 [19, 26, 2] (by decide)), (m.upC 18 0 [19, 26, 50] (by decide))⟩⟩, ⟨(m.upC 18 0 [19, 2, 50] (by decide)), ⟨(m.upC 18 0 [22, 26, 2] (by decide)), (m.upC 18 0 [26, 2, 50] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 18 0 [19, 16, 22, 2, 50] (by decide)), ⟨(m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)), (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))⟩⟩, ⟨(m.upC 18 1 [19, 22, 26] (by decide)), ⟨(m.upC 18 1 [19, 26, 50] (by decide)), (m.upC 18 1 [22, 26, 50] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 18 1 [19, 16, 22, 26, 50] (by decide)), ⟨(m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)), (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))⟩⟩, ⟨(m.lowC 18 1 [16, 22, 26, 2, 50] (by decide)), ⟨(m.sepC 19 (by decide)), (m.upC 19 0 [18, 17, 51] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 19 0 [17, 23, 51] (by decide)), (m.upC 19 0 [17, 27, 51] (by decide))⟩, ⟨(m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)), ⟨(m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)), (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 19 0 [18, 17, 27, 3, 51] (by decide)), ⟨(m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)), (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))⟩⟩, ⟨(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)), ⟨(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)), (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)), ⟨(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)), (m.sepC 20 (by decide))⟩⟩, ⟨(m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)), ⟨(m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)), (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)), ⟨(m.sepC 21 (by decide)), (m.upC 21 0 [20, 17, 5] (by decide))⟩⟩, ⟨(m.upC 21 0 [20, 17, 53] (by decide)), ⟨(m.upC 21 0 [17, 29, 5] (by decide)), (m.upC 21 0 [17, 29, 53] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)), ⟨(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)), (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))⟩⟩, ⟨(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)), ⟨(m.lowC 21 0 [20, 17, 29, 5, 53] (by decide)), (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))⟩⟩⟩, ⟨⟨(m.upC 21 1 [20, 29, 53] (by decide)), ⟨(m.upC 21 1 [17, 29, 53] (by decide)), (m.upC 21 1 [29, 5, 53] (by decide))⟩⟩, ⟨(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)), ⟨(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)), (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)), ⟨(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)), (m.sepC 22 (by decide))⟩⟩, ⟨(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)), ⟨(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)), (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)), ⟨(m.lowC 22 0 [20, 18, 30, 6, 54] (by decide)), (m.upC 22 1 [20, 6, 54] (by decide))⟩⟩, ⟨(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)), ⟨(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)), (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.sepC 23 (by decide)), (m.upC 23 0 [22, 21, 31] (by decide))⟩, ⟨(m.upC 23 0 [22, 19, 31] (by decide)), ⟨(m.upC 23 0 [21, 19, 31] (by decide)), (m.upC 23 1 [22, 31, 7] (by decide))⟩⟩⟩, ⟨⟨(m.upC 23 1 [22, 31, 55] (by decide)), ⟨(m.upC 23 1 [21, 31, 7] (by decide)), (m.upC 23 1 [21, 31, 55] (by decide))⟩⟩, ⟨(m.upC 23 1 [19, 31, 7] (by decide)), ⟨(m.upC 23 1 [19, 31, 55] (by decide)), (m.upC 23 1 [31, 7, 55] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)), ⟨(m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)), (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))⟩⟩, ⟨(m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)), ⟨(m.sepC 25 (by decide)), (m.upC 25 0 [24, 17, 9] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)), ⟨(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)), (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))⟩⟩, ⟨(m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)), ⟨(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)), (m.upC 25 1 [24, 29, 9] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 25 1 [24, 29, 57] (by decide)), ⟨(m.upC 25 1 [29, 17, 57] (by decide)), (m.upC 25 1 [29, 9, 57] (by decide))⟩⟩, ⟨(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)), ⟨(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)), (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)), ⟨(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide)), (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))⟩⟩, ⟨(m.sepC 26 (by decide)), ⟨(m.upC 26 0 [24, 18, 10] (by decide)), (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)), ⟨(m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)), (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))⟩⟩, ⟨(m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)), ⟨(m.upC 26 1 [24, 30, 18] (by decide)), (m.upC 26 1 [24, 30, 10] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)), ⟨(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)), (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))⟩⟩, ⟨(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)), ⟨(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)), (m.sepC 27 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 27 0 [26, 31, 19] (by decide)), (m.upC 27 0 [26, 31, 11] (by decide))⟩, ⟨(m.upC 27 0 [25, 31, 19] (by decide)), ⟨(m.upC 27 0 [25, 31, 11] (by decide)), (m.upC 27 0 [31, 19, 11] (by decide))⟩⟩⟩, ⟨⟨(m.upC 27 1 [26, 25, 31] (by decide)), ⟨(m.upC 27 1 [26, 31, 19] (by decide)), (m.upC 27 1 [26, 31, 11] (by decide))⟩⟩, ⟨(m.upC 27 1 [26, 31, 59] (by decide)), ⟨(m.upC 27 1 [25, 31, 19] (by decide)), (m.upC 27 1 [25, 31, 11] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 27 1 [25, 31, 59] (by decide)), ⟨(m.upC 27 1 [31, 19, 11] (by decide)), (m.upC 27 1 [31, 19, 59] (by decide))⟩⟩, ⟨(m.upC 27 1 [31, 11, 59] (by decide)), ⟨(m.sepC 28 (by decide)), (m.upC 28 0 [29, 12, 60] (by decide))⟩⟩⟩, ⟨⟨(m.upC 28 0 [20, 12, 60] (by decide)), ⟨(m.upC 28 1 [29, 12, 60] (by decide)), (m.upC 28 1 [30, 12, 60] (by decide))⟩⟩, ⟨(m.sepC 29 (by decide)), ⟨(m.upC 29 0 [31, 25, 21] (by decide)), (m.upC 29 0 [31, 25, 13] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 29 0 [31, 25, 61] (by decide)), ⟨(m.upC 29 0 [31, 21, 13] (by decide)), (m.upC 29 0 [31, 21, 61] (by decide))⟩⟩, ⟨(m.upC 29 0 [31, 13, 61] (by decide)), ⟨(m.upC 29 1 [31, 25, 21] (by decide)), (m.upC 29 1 [31, 25, 13] (by decide))⟩⟩⟩, ⟨⟨(m.upC 29 1 [31, 25, 61] (by decide)), ⟨(m.upC 29 1 [31, 21, 13] (by decide)), (m.upC 29 1 [31, 21, 61] (by decide))⟩⟩, ⟨(m.upC 29 1 [31, 13, 61] (by decide)), ⟨(m.lowC 29 1 [28, 25, 21, 13, 61] (by decide)), (m.sepC 30 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 30 0 [31, 26, 22] (by decide)), ⟨(m.upC 30 0 [31, 26, 14] (by decide)), (m.upC 30 0 [31, 26, 62] (by decide))⟩⟩, ⟨(m.upC 30 0 [31, 22, 14] (by decide)), ⟨(m.upC 30 0 [31, 22, 62] (by decide)), (m.upC 30 0 [31, 14, 62] (by decide))⟩⟩⟩, ⟨⟨(m.upC 30 1 [31, 26, 22] (by decide)), ⟨(m.upC 30 1 [31, 26, 14] (by decide)), (m.upC 30 1 [31, 26, 62] (by decide))⟩⟩, ⟨(m.upC 30 1 [31, 22, 14] (by decide)), ⟨(m.upC 30 1 [31, 22, 62] (by decide)), (m.upC 30 1 [31, 14, 62] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(m.pinC 31 0 (by decide)), (m.upC 31 0 [30, 29] (by decide))⟩, ⟨(m.upC 31 0 [30, 27] (by decide)), ⟨(m.upC 31 0 [30, 23] (by decide)), (m.upC 31 0 [30, 15] (by decide))⟩⟩⟩, ⟨⟨(m.upC 31 0 [29, 23] (by decide)), ⟨(m.upC 31 0 [29, 15] (by decide)), (m.upC 31 0 [27, 23] (by decide))⟩⟩, ⟨(m.upC 31 0 [23, 15] (by decide)), ⟨(m.upC 31 0 [15, 63] (by decide)), (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 31 1 [30, 29] (by decide)), ⟨(m.upC 31 1 [30, 27] (by decide)), (m.upC 31 1 [30, 23] (by decide))⟩⟩, ⟨(m.upC 31 1 [29, 27] (by decide)), ⟨(m.upC 31 1 [29, 23] (by decide)), (m.upC 31 1 [29, 63] (by decide))⟩⟩⟩, ⟨⟨(m.upC 31 1 [27, 23] (by decide)), ⟨(m.upC 31 1 [27, 15] (by decide)), (m.upC 31 1 [27, 63] (by decide))⟩⟩, ⟨(m.upC 31 1 [23, 15] (by decide)), ⟨(m.upC 31 1 [23, 63] (by decide)), (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 32 0 [33, 48, 0] (by decide)), (m.upC 32 0 [34, 48, 0] (by decide))⟩, ⟨(m.upC 32 0 [36, 48, 0] (by decide)), ⟨(m.upC 32 1 [33, 48, 0] (by decide)), (m.upC 32 1 [34, 48, 0] (by decide))⟩⟩⟩, ⟨⟨(m.upC 32 1 [36, 48, 0] (by decide)), ⟨(m.upC 32 1 [40, 48, 0] (by decide)), (m.sepC 33 (by decide))⟩⟩, ⟨(m.upC 33 0 [35, 37, 41] (by decide)), ⟨(m.upC 33 0 [35, 37, 49] (by decide)), (m.upC 33 0 [35, 37, 1] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 33 0 [37, 41, 1] (by decide)), ⟨(m.upC 33 1 [35, 41, 1] (by decide)), (m.upC 33 1 [35, 49, 1] (by decide))⟩⟩, ⟨(m.upC 33 1 [41, 49, 1] (by decide)), ⟨(m.lowC 33 1 [32, 35, 37, 41, 49] (by decide)), (m.sepC 34 (by decide))⟩⟩⟩, ⟨⟨(m.upC 34 0 [35, 38, 42] (by decide)), ⟨(m.upC 34 0 [35, 38, 50] (by decide)), (m.upC 34 0 [35, 38, 2] (by decide))⟩⟩, ⟨(m.upC 34 0 [35, 50, 2] (by decide)), ⟨(m.upC 34 0 [42, 50, 2] (by decide)), (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 34 1 [35, 38, 42] (by decide)), (m.upC 34 1 [35, 42, 50] (by decide))⟩, ⟨(m.upC 34 1 [38, 42, 50] (by decide)), ⟨(m.lowC 34 1 [35, 32, 38, 50, 2] (by decide)), (m.sepC 35 (by decide))⟩⟩⟩, ⟨⟨(m.upC 35 0 [34, 33, 51] (by decide)), ⟨(m.upC 35 0 [34, 33, 3] (by decide)), (m.upC 35 0 [34, 43, 51] (by decide))⟩⟩, ⟨(m.upC 35 0 [33, 43, 51] (by decide)), ⟨(m.upC 35 0 [33, 51, 3] (by decide)), (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 35 0 [34, 33, 39, 43, 3] (by decide)), ⟨(m.lowC 35 0 [34, 33, 39, 51, 3] (by decide)), (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))⟩⟩, ⟨(m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)), ⟨(m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)), (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 35 1 [34, 33, 39, 51, 3] (by decide)), ⟨(m.lowC 35 1 [34, 39, 43, 51, 3] (by decide)), (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))⟩⟩, ⟨(m.lowC 36 0 [38, 32, 44, 52, 4] (by decide)), ⟨(m.lowC 36 1 [37, 32, 44, 52, 4] (by decide)), (m.sepC 37 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 37 0 [36, 39, 33] (by decide)), ⟨(m.upC 37 0 [36, 33, 45] (by decide)), (m.upC 37 0 [36, 33, 53] (by decide))⟩⟩, ⟨(m.upC 37 0 [36, 33, 5] (by decide)), ⟨(m.upC 37 0 [39, 33, 53] (by decide)), (m.upC 37 0 [39, 33, 5] (by decide))⟩⟩⟩, ⟨⟨(m.upC 37 0 [33, 45, 53] (by decide)), ⟨(m.upC 37 0 [33, 53, 5] (by decide)), (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))⟩⟩, ⟨(m.lowC 37 0 [36, 39, 33, 45, 5] (by decide)), ⟨(m.lowC 37 0 [36, 39, 45, 53, 5] (by decide)), (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 37 0 [39, 33, 45, 53, 5] (by decide)), ⟨(m.sepC 38 (by decide)), (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))⟩⟩, ⟨(m.lowC 38 0 [39, 36, 34, 46, 6] (by decide)), ⟨(m.lowC 38 0 [39, 36, 34, 54, 6] (by decide)), (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 38 0 [36, 34, 46, 54, 6] (by decide)), ⟨(m.upC 38 1 [34, 54, 6] (by decide)), (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))⟩⟩, ⟨(m.lowC 38 1 [39, 36, 34, 46, 6] (by decide)), ⟨(m.lowC 38 1 [39, 36, 34, 54, 6] (by decide)), (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.sepC 39 (by decide)), (m.upC 39 0 [38, 37, 35] (by decide))⟩, ⟨(m.lowC 39 0 [38, 35, 47, 55, 7] (by decide)), ⟨(m.upC 39 1 [38, 47, 55] (by decide)), (m.upC 39 1 [38, 47, 7] (by decide))⟩⟩⟩, ⟨⟨(m.upC 39 1 [38, 55, 7] (by decide)), ⟨(m.upC 39 1 [35, 47, 55] (by decide)), (m.upC 39 1 [35, 47, 7] (by decide))⟩⟩, ⟨(m.upC 39 1 [35, 55, 7] (by decide)), ⟨(m.upC 39 1 [47, 55, 7] (by decide)), (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 40 0 [42, 44, 32, 56, 8] (by decide)), ⟨(m.lowC 40 1 [41, 44, 32, 56, 8] (by decide)), (m.sepC 41 (by decide))⟩⟩, ⟨(m.upC 41 0 [40, 45, 57] (by decide)), ⟨(m.upC 41 0 [40, 45, 9] (by decide)), (m.upC 41 0 [40, 33, 57] (by decide))⟩⟩⟩, ⟨⟨(m.upC 41 0 [40, 33, 9] (by decide)), ⟨(m.upC 41 0 [40, 57, 9] (by decide)), (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))⟩⟩, ⟨(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)), ⟨(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)), (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 41 1 [40, 45, 57] (by decide)), ⟨(m.upC 41 1 [43, 45, 33] (by decide)), (m.upC 41 1 [43, 45, 57] (by decide))⟩⟩, ⟨(m.upC 41 1 [43, 45, 9] (by decide)), ⟨(m.upC 41 1 [45, 33, 57] (by decide)), (m.upC 41 1 [45, 57, 9] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)), ⟨(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)), (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))⟩⟩, ⟨(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)), ⟨(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)), (m.sepC 42 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 42 0 [43, 40, 46, 34, 10] (by decide)), ⟨(m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)), (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))⟩⟩, ⟨(m.lowC 42 0 [43, 46, 34, 58, 10] (by decide)), ⟨(m.upC 42 1 [43, 40, 46] (by decide)), (m.upC 42 1 [43, 46, 34] (by decide))⟩⟩⟩, ⟨⟨(m.upC 42 1 [43, 34, 58] (by decide)), ⟨(m.upC 42 1 [43, 34, 10] (by decide)), (m.upC 42 1 [40, 58, 10] (by decide))⟩⟩, ⟨(m.upC 42 1 [46, 58, 10] (by decide)), ⟨(m.upC 42 1 [34, 58, 10] (by decide)), (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.lowC 42 1 [43, 40, 46, 34, 10] (by decide)), (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))⟩, ⟨(m.lowC 42 1 [43, 40, 34, 58, 10] (by decide)), ⟨(m.lowC 42 1 [43, 46, 34, 58, 10] (by decide)), (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 43 (by decide)), ⟨(m.upC 43 0 [42, 41, 11] (by decide)), (m.upC 43 0 [42, 35, 11] (by decide))⟩⟩, ⟨(m.upC 43 0 [41, 35, 11] (by decide)), ⟨(m.lowC 43 0 [42, 41, 47, 59, 11] (by decide)), (m.upC 43 1 [42, 41, 47] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 43 1 [42, 41, 35] (by decide)), ⟨(m.upC 43 1 [42, 41, 59] (by decide)), (m.upC 43 1 [42, 47, 35] (by decide))⟩⟩, ⟨(m.upC 43 1 [42, 47, 59] (by decide)), ⟨(m.upC 43 1 [42, 47, 11] (by decide)), (m.upC 43 1 [42, 35, 59] (by decide))⟩⟩⟩, ⟨⟨(m.upC 43 1 [42, 35, 11] (by decide)), ⟨(m.upC 43 1 [42, 59, 11] (by decide)), (m.upC 43 1 [41, 47, 35] (by decide))⟩⟩, ⟨(m.upC 43 1 [41, 47, 59] (by decide)), ⟨(m.upC 43 1 [41, 47, 11] (by decide)), (m.upC 43 1 [41, 59, 11] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 43 1 [47, 35, 59] (by decide)), ⟨(m.upC 43 1 [47, 59, 11] (by decide)), (m.sepC 44 (by decide))⟩⟩, ⟨(m.upC 44 0 [45, 60, 12] (by decide)), ⟨(m.upC 44 0 [46, 60, 12] (by decide)), (m.upC 44 0 [36, 60, 12] (by decide))⟩⟩⟩, ⟨⟨(m.upC 44 1 [45, 60, 12] (by decide)), ⟨(m.upC 44 1 [46, 60, 12] (by decide)), (m.upC 44 1 [40, 60, 12] (by decide))⟩⟩, ⟨(m.upC 44 1 [36, 60, 12] (by decide)), ⟨(m.sepC 45 (by decide)), (m.upC 45 0 [41, 37, 61] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 45 0 [41, 37, 13] (by decide)), ⟨(m.upC 45 0 [37, 61, 13] (by decide)), (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))⟩⟩, ⟨(m.upC 45 1 [47, 41, 61] (by decide)), ⟨(m.upC 45 1 [47, 41, 13] (by decide)), (m.upC 45 1 [41, 61, 13] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 45 1 [44, 47, 41, 37, 61] (by decide)), ⟨(m.lowC 45 1 [44, 47, 37, 61, 13] (by decide)), (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))⟩⟩, ⟨(m.sepC 46 (by decide)), ⟨(m.upC 46 0 [42, 38, 62] (by decide)), (m.upC 46 0 [42, 38, 14] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.upC 46 0 [42, 62, 14] (by decide)), (m.upC 46 0 [38, 62, 14] (by decide))⟩, ⟨(m.lowC 46 0 [47, 44, 42, 38, 62] (by decide)), ⟨(m.lowC 46 0 [47, 44, 42, 62, 14] (by decide)), (m.upC 46 1 [47, 42, 38] (by decide))⟩⟩⟩, ⟨⟨(m.upC 46 1 [47, 42, 62] (by decide)), ⟨(m.upC 46 1 [47, 42, 14] (by decide)), (m.upC 46 1 [47, 38, 14] (by decide))⟩⟩, ⟨(m.upC 46 1 [47, 62, 14] (by decide)), ⟨(m.upC 46 1 [42, 62, 14] (by decide)), (m.upC 47 1 [46, 45, 39] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)), ⟨(m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)), (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))⟩⟩, ⟨(m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)), ⟨(m.pinC 48 0 (by decide)), (m.pinC 48 1 (by decide))⟩⟩⟩, ⟨⟨(m.upC 48 0 [49, 52] (by decide)), ⟨(m.upC 48 0 [50, 32] (by decide)), (m.upC 48 0 [50, 16] (by decide))⟩⟩, ⟨(m.upC 48 0 [56, 32] (by decide)), ⟨(m.upC 48 0 [56, 16] (by decide)), (m.upC 48 0 [32, 16] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)), ⟨(m.upC 48 1 [49, 50] (by decide)), (m.upC 48 1 [49, 56] (by decide))⟩⟩, ⟨(m.upC 48 1 [49, 32] (by decide)), ⟨(m.upC 48 1 [50, 52] (by decide)), (m.upC 48 1 [50, 56] (by decide))⟩⟩⟩, ⟨⟨(m.upC 48 1 [52, 56] (by decide)), ⟨(m.upC 48 1 [52, 32] (by decide)), (m.upC 48 1 [52, 16] (by decide))⟩⟩, ⟨(m.upC 48 1 [56, 32] (by decide)), ⟨(m.upC 48 1 [56, 16] (by decide)), (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.sepC 49 (by decide)), ⟨(m.upC 49 0 [48, 51, 57] (by decide)), (m.upC 49 0 [48, 51, 33] (by decide))⟩⟩, ⟨(m.upC 49 0 [48, 51, 17] (by decide)), ⟨(m.upC 49 0 [48, 53, 57] (by decide)), (m.upC 49 0 [48, 53, 17] (by decide))⟩⟩⟩, ⟨⟨(m.upC 49 0 [48, 57, 33] (by decide)), ⟨(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)), (m.upC 49 1 [48, 51, 53] (by decide))⟩⟩, ⟨(m.upC 49 1 [48, 51, 57] (by decide)), ⟨(m.upC 49 1 [48, 51, 33] (by decide)), (m.upC 49 1 [48, 51, 17] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 49 1 [48, 53, 57] (by decide)), (m.upC 49 1 [48, 53, 33] (by decide))⟩, ⟨(m.upC 49 1 [48, 53, 17] (by decide)), ⟨(m.upC 49 1 [48, 57, 33] (by decide)), (m.upC 49 1 [48, 57, 17] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)), ⟨(m.sepC 50 (by decide)), (m.upC 50 0 [51, 48, 54] (by decide))⟩⟩, ⟨(m.upC 50 0 [51, 48, 58] (by decide)), ⟨(m.upC 50 0 [51, 48, 34] (by decide)), (m.upC 50 0 [51, 48, 18] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 50 0 [48, 54, 18] (by decide)), ⟨(m.upC 50 0 [48, 58, 34] (by decide)), (m.upC 50 0 [48, 58, 18] (by decide))⟩⟩, ⟨(m.upC 50 0 [48, 34, 18] (by decide)), ⟨(m.lowC 50 0 [51, 54, 58, 34, 18] (by decide)), (m.upC 50 1 [51, 48, 54] (by decide))⟩⟩⟩, ⟨⟨(m.upC 50 1 [51, 48, 58] (by decide)), ⟨(m.upC 50 1 [51, 48, 34] (by decide)), (m.upC 50 1 [51, 48, 18] (by decide))⟩⟩, ⟨(m.upC 50 1 [48, 54, 58] (by decide)), ⟨(m.upC 50 1 [48, 54, 34] (by decide)), (m.upC 50 1 [48, 54, 18] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 50 1 [48, 58, 34] (by decide)), ⟨(m.upC 50 1 [48, 58, 18] (by decide)), (m.upC 50 1 [48, 34, 18] (by decide))⟩⟩, ⟨(m.sepC 51 (by decide)), ⟨(m.upC 51 0 [50, 35, 19] (by decide)), (m.upC 51 0 [49, 35, 19] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 51 0 [50, 49, 55, 59, 19] (by decide)), ⟨(m.lowC 51 0 [50, 55, 59, 35, 19] (by decide)), (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))⟩⟩, ⟨(m.upC 51 1 [50, 55, 59] (by decide)), ⟨(m.upC 51 1 [50, 55, 35] (by decide)), (m.upC 51 1 [50, 55, 19] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 51 1 [50, 59, 35] (by decide)), ⟨(m.upC 51 1 [50, 59, 19] (by decide)), (m.upC 51 1 [50, 35, 19] (by decide))⟩⟩, ⟨(m.upC 51 1 [49, 55, 59] (by decide)), ⟨(m.upC 51 1 [49, 55, 35] (by decide)), (m.upC 51 1 [49, 55, 19] (by decide))⟩⟩⟩, ⟨⟨(m.upC 51 1 [49, 59, 35] (by decide)), ⟨(m.upC 51 1 [49, 59, 19] (by decide)), (m.upC 51 1 [49, 35, 19] (by decide))⟩⟩, ⟨(m.upC 51 1 [55, 59, 35] (by decide)), ⟨(m.upC 51 1 [55, 59, 19] (by decide)), (m.upC 51 1 [55, 35, 19] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 51 1 [59, 35, 19] (by decide)), (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))⟩, ⟨(m.sepC 52 (by decide)), ⟨(m.upC 52 0 [53, 48, 60] (by decide)), (m.upC 52 0 [54, 48, 60] (by decide))⟩⟩⟩, ⟨⟨(m.upC 52 0 [48, 60, 36] (by decide)), ⟨(m.upC 52 0 [48, 60, 20] (by decide)), (m.upC 52 1 [53, 48, 60] (by decide))⟩⟩, ⟨(m.upC 52 1 [54, 48, 60] (by decide)), ⟨(m.upC 52 1 [48, 60, 36] (by decide)), (m.sepC 53 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 53 0 [49, 61, 37] (by decide)), ⟨(m.upC 53 0 [49, 37, 21] (by decide)), (m.upC 53 0 [61, 37, 21] (by decide))⟩⟩, ⟨(m.upC 53 1 [55, 49, 61] (by decide)), ⟨(m.upC 53 1 [55, 49, 21] (by decide)), (m.upC 53 1 [55, 61, 21] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)), ⟨(m.lowC 53 1 [52, 55, 49, 37, 21] (by decide)), (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))⟩⟩, ⟨(m.sepC 54 (by decide)), ⟨(m.upC 54 0 [50, 38, 22] (by decide)), (m.upC 54 0 [62, 38, 22] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 54 0 [55, 52, 50, 62, 38] (by decide)), ⟨(m.upC 54 1 [55, 50, 62] (by decide)), (m.upC 54 1 [55, 50, 38] (by decide))⟩⟩, ⟨(m.upC 54 1 [55, 50, 22] (by decide)), ⟨(m.upC 54 1 [55, 62, 38] (by decide)), (m.upC 54 1 [55, 62, 22] (by decide))⟩⟩⟩, ⟨⟨(m.upC 54 1 [55, 38, 22] (by decide)), ⟨(m.upC 54 1 [50, 62, 22] (by decide)), (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))⟩⟩, ⟨(m.lowC 54 1 [55, 52, 50, 62, 22] (by decide)), ⟨(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide)), (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 55 1 [54, 53, 51] (by decide)), ⟨(m.upC 55 1 [54, 53, 39] (by decide)), (m.upC 55 1 [54, 51, 39] (by decide))⟩⟩, ⟨(m.upC 55 1 [54, 39, 23] (by decide)), ⟨(m.upC 55 1 [53, 51, 39] (by decide)), (m.upC 55 1 [53, 39, 23] (by decide))⟩⟩⟩, ⟨⟨(m.upC 55 1 [51, 39, 23] (by decide)), ⟨(m.lowC 55 1 [54, 53, 51, 63, 39] (by decide)), (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))⟩⟩, ⟨(m.lowC 55 1 [54, 53, 63, 39, 23] (by decide)), ⟨(m.lowC 55 1 [54, 51, 63, 39, 23] (by decide)), (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 56 1 [57, 60, 48] (by decide)), (m.upC 56 1 [58, 60, 48] (by decide))⟩, ⟨(m.upC 56 1 [60, 48, 40] (by decide)), ⟨(m.sepC 57 (by decide)), (m.upC 57 0 [61, 49, 25] (by decide))⟩⟩⟩, ⟨⟨(m.upC 57 0 [61, 41, 25] (by decide)), ⟨(m.upC 57 0 [49, 41, 25] (by decide)), (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))⟩⟩, ⟨(m.upC 57 1 [59, 61, 49] (by decide)), ⟨(m.upC 57 1 [59, 61, 41] (by decide)), (m.upC 57 1 [59, 61, 25] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 57 1 [59, 49, 41] (by decide)), ⟨(m.upC 57 1 [59, 49, 25] (by decide)), (m.upC 57 1 [59, 41, 25] (by decide))⟩⟩, ⟨(m.lowC 57 1 [56, 61, 49, 41, 25] (by decide)), ⟨(m.sepC 58 (by decide)), (m.upC 58 0 [62, 50, 26] (by decide))⟩⟩⟩, ⟨⟨(m.upC 58 0 [62, 42, 26] (by decide)), ⟨(m.upC 58 0 [50, 42, 26] (by decide)), (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))⟩⟩, ⟨(m.lowC 58 0 [59, 56, 62, 42, 26] (by decide)), ⟨(m.upC 58 1 [59, 62, 50] (by decide)), (m.upC 58 1 [59, 62, 42] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 58 1 [59, 62, 26] (by decide)), ⟨(m.upC 58 1 [59, 50, 42] (by decide)), (m.upC 58 1 [59, 50, 26] (by decide))⟩⟩, ⟨(m.upC 58 1 [59, 42, 26] (by decide)), ⟨(m.upC 58 1 [62, 42, 26] (by decide)), (m.upC 59 1 [58, 57, 27] (by decide))⟩⟩⟩, ⟨⟨(m.upC 59 1 [58, 51, 43] (by decide)), ⟨(m.upC 59 1 [58, 51, 27] (by decide)), (m.upC 59 1 [57, 51, 43] (by decide))⟩⟩, ⟨(m.lowC 59 1 [58, 57, 63, 51, 43] (by decide)), ⟨(m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)), (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)), ⟨(m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)), (m.pinC 60 0 (by decide))⟩⟩, ⟨(m.upC 60 0 [61, 52] (by decide)), ⟨(m.upC 60 0 [56, 44] (by decide)), (m.upC 60 0 [56, 28] (by decide))⟩⟩⟩, ⟨⟨(m.upC 60 0 [52, 44] (by decide)), ⟨(m.upC 60 0 [44, 28] (by decide)), (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))⟩⟩, ⟨(m.upC 60 1 [61, 62] (by decide)), ⟨(m.upC 60 1 [61, 56] (by decide)), (m.upC 60 1 [61, 52] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(m.upC 60 1 [62, 56] (by decide)), (m.upC 60 1 [56, 52] (by decide))⟩, ⟨(m.upC 60 1 [56, 28] (by decide)), ⟨(m.upC 60 1 [52, 44] (by decide)), (m.upC 60 1 [52, 28] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)), ⟨(m.sepC 61 (by decide)), (m.upC 61 0 [60, 63, 57] (by decide))⟩⟩, ⟨(m.upC 61 0 [60, 57, 53] (by decide)), ⟨(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)), (m.upC 61 1 [60, 57, 53] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 61 1 [60, 57, 45] (by decide)), ⟨(m.upC 61 1 [60, 57, 29] (by decide)), (m.upC 61 1 [60, 53, 45] (by decide))⟩⟩, ⟨(m.upC 61 1 [60, 53, 29] (by decide)), ⟨(m.upC 61 1 [60, 45, 29] (by decide)), (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 62 (by decide)), ⟨(m.upC 62 0 [63, 60, 58] (by decide)), (m.upC 62 0 [63, 60, 54] (by decide))⟩⟩, ⟨(m.upC 62 0 [60, 58, 54] (by decide)), ⟨(m.upC 62 0 [60, 58, 46] (by decide)), (m.upC 62 0 [60, 58, 30] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 62 1 [60, 58, 54] (by decide)), (m.upC 62 1 [60, 58, 30] (by decide))⟩, ⟨(m.upC 62 1 [60, 54, 46] (by decide)), ⟨(m.upC 62 1 [60, 54, 30] (by decide)), (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))⟩⟩⟩, ⟨⟨(m.upC 63 1 [62, 55, 31] (by decide)), ⟨(m.upC 63 1 [62, 47, 31] (by decide)), (m.upC 63 1 [61, 55, 31] (by decide))⟩⟩, ⟨(m.upC 63 1 [61, 47, 31] (by decide)), ⟨(m.upC 63 1 [59, 55, 31] (by decide)), (m.upC 63 1 [59, 47, 31] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 63 1 [55, 47, 31] (by decide)), ⟨(m.bitC 0 0 0 (by decide)), (m.conC 0 (by decide))⟩⟩, ⟨(m.bitC 0 0 1 (by decide)), ⟨(m.conC 1 (by decide)), (m.bitC 0 0 2 (by decide))⟩⟩⟩, ⟨⟨(m.conC 2 (by decide)), ⟨(m.bitC 0 0 3 (by decide)), (m.conC 3 (by decide))⟩⟩, ⟨(m.bitC 0 0 4 (by decide)), ⟨(m.conC 4 (by decide)), (m.bitC 1 0 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.bitC 1 0 1 (by decide)), (m.bitC 2 0 0 (by decide))⟩, ⟨(m.bitC 2 0 1 (by decide)), ⟨(m.bitC 5 0 1 (by decide)), (m.bitC 6 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 6 0 1 (by decide)), ⟨(m.bitC 9 0 0 (by decide)), (m.bitC 9 0 1 (by decide))⟩⟩, ⟨(m.bitC 10 0 1 (by decide)), ⟨(m.bitC 11 0 0 (by decide)), (m.bitC 11 0 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 11 0 2 (by decide)), ⟨(m.bitC 11 0 3 (by decide)), (m.bitC 12 0 0 (by decide))⟩⟩, ⟨(m.bitC 12 0 1 (by decide)), ⟨(m.bitC 12 0 2 (by decide)), (m.bitC 12 0 3 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 12 0 4 (by decide)), ⟨(m.bitC 13 0 0 (by decide)), (m.bitC 13 0 1 (by decide))⟩⟩, ⟨(m.bitC 14 0 0 (by decide)), ⟨(m.bitC 14 0 1 (by decide)), (m.bitC 17 0 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 17 0 1 (by decide)), ⟨(m.bitC 18 0 0 (by decide)), (m.bitC 18 0 1 (by decide))⟩⟩, ⟨(m.bitC 19 0 0 (by decide)), ⟨(m.bitC 19 0 1 (by decide)), (m.bitC 19 0 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 19 0 3 (by decide)), ⟨(m.bitC 19 0 4 (by decide)), (m.bitC 20 0 0 (by decide))⟩⟩, ⟨(m.bitC 20 0 2 (by decide)), ⟨(m.bitC 21 0 0 (by decide)), (m.bitC 21 0 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 22 0 0 (by decide)), ⟨(m.bitC 22 0 1 (by decide)), (m.bitC 24 0 0 (by decide))⟩⟩, ⟨(m.bitC 24 0 3 (by decide)), ⟨(m.bitC 25 0 0 (by decide)), (m.bitC 25 0 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 26 0 0 (by decide)), ⟨(m.bitC 26 0 1 (by decide)), (m.bitC 31 0 0 (by decide))⟩⟩, ⟨(m.bitC 31 0 2 (by decide)), ⟨(m.bitC 34 0 0 (by decide)), (m.bitC 34 0 1 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.bitC 35 0 0 (by decide)), (m.bitC 35 0 1 (by decide))⟩, ⟨(m.bitC 35 0 2 (by decide)), ⟨(m.bitC 35 0 3 (by decide)), (m.bitC 35 0 4 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 36 0 0 (by decide)), ⟨(m.bitC 36 0 3 (by decide)), (m.bitC 37 0 0 (by decide))⟩⟩, ⟨(m.bitC 37 0 1 (by decide)), ⟨(m.bitC 38 0 0 (by decide)), (m.bitC 38 0 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 39 0 0 (by decide)), ⟨(m.bitC 39 0 2 (by decide)), (m.bitC 40 0 0 (by decide))⟩⟩, ⟨(m.bitC 40 0 2 (by decide)), ⟨(m.bitC 40 0 3 (by decide)), (m.bitC 41 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 41 0 1 (by decide)), ⟨(m.bitC 42 0 0 (by decide)), (m.bitC 42 0 1 (by decide))⟩⟩, ⟨(m.bitC 43 0 0 (by decide)), ⟨(m.bitC 43 0 3 (by decide)), (m.bitC 45 0 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 45 0 1 (by decide)), ⟨(m.bitC 46 0 0 (by decide)), (m.bitC 48 0 0 (by decide))⟩⟩, ⟨(m.bitC 48 0 1 (by decide)), ⟨(m.bitC 48 0 2 (by decide)), (m.bitC 48 0 3 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 48 0 4 (by decide)), ⟨(m.bitC 49 0 0 (by decide)), (m.bitC 49 0 1 (by decide))⟩⟩, ⟨(m.bitC 50 0 0 (by decide)), ⟨(m.bitC 51 0 0 (by decide)), (m.bitC 54 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 57 0 0 (by decide)), ⟨(m.bitC 58 0 0 (by decide)), (m.bitC 58 0 1 (by decide))⟩⟩, ⟨(m.bitC 60 0 0 (by decide)), ⟨(m.bitC 60 0 2 (by decide)), (m.bitC 60 0 4 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 61 0 0 (by decide)), ⟨(m.conC 6 (by decide)), (m.conC 7 (by decide))⟩⟩, ⟨(m.conC 8 (by decide)), ⟨(m.conC 9 (by decide)), (m.conC 10 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.bitC 1 1 0 (by decide)), (m.bitC 1 1 1 (by decide))⟩, ⟨(m.bitC 3 1 0 (by decide)), ⟨(m.bitC 3 1 1 (by decide)), (m.bitC 3 1 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 5 1 0 (by decide)), ⟨(m.bitC 5 1 1 (by decide)), (m.bitC 6 1 0 (by decide))⟩⟩, ⟨(m.bitC 6 1 2 (by decide)), ⟨(m.bitC 7 1 0 (by decide)), (m.bitC 7 1 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 7 1 2 (by decide)), ⟨(m.bitC 7 1 3 (by decide)), (m.bitC 7 1 4 (by decide))⟩⟩, ⟨(m.bitC 11 1 0 (by decide)), ⟨(m.bitC 11 1 1 (by decide)), (m.bitC 11 1 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 11 1 3 (by decide)), ⟨(m.bitC 11 1 4 (by decide)), (m.bitC 13 1 1 (by decide))⟩⟩, ⟨(m.bitC 14 1 0 (by decide)), ⟨(m.bitC 14 1 1 (by decide)), (m.bitC 14 1 2 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 14 1 3 (by decide)), ⟨(m.bitC 14 1 4 (by decide)), (m.bitC 17 1 0 (by decide))⟩⟩, ⟨(m.bitC 18 1 0 (by decide)), ⟨(m.bitC 18 1 1 (by decide)), (m.bitC 18 1 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 18 1 4 (by decide)), ⟨(m.bitC 19 1 0 (by decide)), (m.bitC 19 1 1 (by decide))⟩⟩, ⟨(m.bitC 19 1 2 (by decide)), ⟨(m.bitC 19 1 3 (by decide)), (m.bitC 20 1 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 20 1 1 (by decide)), ⟨(m.bitC 20 1 2 (by decide)), (m.bitC 20 1 3 (by decide))⟩⟩, ⟨(m.bitC 21 1 0 (by decide)), ⟨(m.bitC 21 1 1 (by decide)), (m.bitC 21 1 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 22 1 0 (by decide)), ⟨(m.bitC 22 1 1 (by decide)), (m.bitC 22 1 3 (by decide))⟩⟩, ⟨(m.bitC 24 1 0 (by decide)), ⟨(m.bitC 24 1 1 (by decide)), (m.bitC 24 1 2 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.bitC 24 1 3 (by decide)), (m.bitC 25 1 0 (by decide))⟩, ⟨(m.bitC 25 1 1 (by decide)), ⟨(m.bitC 26 1 0 (by decide)), (m.bitC 26 1 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 26 1 3 (by decide)), ⟨(m.bitC 29 1 0 (by decide)), (m.bitC 29 1 1 (by decide))⟩⟩, ⟨(m.bitC 31 1 0 (by decide)), ⟨(m.bitC 31 1 1 (by decide)), (m.bitC 31 1 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 31 1 3 (by decide)), ⟨(m.bitC 31 1 4 (by decide)), (m.bitC 33 1 1 (by decide))⟩⟩, ⟨(m.bitC 34 1 0 (by decide)), ⟨(m.bitC 34 1 1 (by decide)), (m.bitC 34 1 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 34 1 3 (by decide)), ⟨(m.bitC 34 1 4 (by decide)), (m.bitC 35 1 0 (by decide))⟩⟩, ⟨(m.bitC 35 1 1 (by decide)), ⟨(m.bitC 35 1 2 (by decide)), (m.bitC 36 1 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 36 1 1 (by decide)), (m.bitC 36 1 2 (by decide))⟩, ⟨(m.bitC 38 1 0 (by decide)), ⟨(m.bitC 38 1 1 (by decide)), (m.bitC 38 1 3 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 40 1 0 (by decide)), ⟨(m.bitC 41 1 0 (by decide)), (m.bitC 41 1 1 (by decide))⟩⟩, ⟨(m.bitC 42 1 0 (by decide)), ⟨(m.bitC 42 1 1 (by decide)), (m.bitC 42 1 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 45 1 0 (by decide)), ⟨(m.bitC 45 1 1 (by decide)), (m.bitC 45 1 2 (by decide))⟩⟩, ⟨(m.bitC 47 1 0 (by decide)), ⟨(m.bitC 47 1 1 (by decide)), (m.bitC 47 1 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 47 1 3 (by decide)), ⟨(m.bitC 47 1 4 (by decide)), (m.bitC 48 1 0 (by decide))⟩⟩, ⟨(m.bitC 48 1 1 (by decide)), ⟨(m.bitC 48 1 2 (by decide)), (m.bitC 48 1 3 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.bitC 49 1 0 (by decide)), (m.bitC 49 1 1 (by decide))⟩, ⟨(m.bitC 49 1 2 (by decide)), ⟨(m.bitC 51 1 0 (by decide)), (m.bitC 51 1 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 53 1 0 (by decide)), ⟨(m.bitC 53 1 1 (by decide)), (m.bitC 54 1 0 (by decide))⟩⟩, ⟨(m.bitC 54 1 1 (by decide)), ⟨(m.bitC 54 1 2 (by decide)), (m.bitC 55 1 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 55 1 1 (by decide)), ⟨(m.bitC 55 1 2 (by decide)), (m.bitC 55 1 3 (by decide))⟩⟩, ⟨(m.bitC 55 1 4 (by decide)), ⟨(m.bitC 57 1 0 (by decide)), (m.bitC 59 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 59 1 1 (by decide)), ⟨(m.bitC 59 1 2 (by decide)), (m.bitC 59 1 3 (by decide))⟩⟩, ⟨(m.bitC 59 1 4 (by decide)), ⟨(m.bitC 60 1 0 (by decide)), (m.bitC 60 1 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 60 1 2 (by decide)), ⟨(m.bitC 60 1 3 (by decide)), (m.bitC 61 1 0 (by decide))⟩⟩, ⟨(m.bitC 61 1 1 (by decide)), ⟨(m.bitC 62 1 0 (by decide)), (m.bitC 62 1 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 62 1 2 (by decide)), ⟨(m.bitC 62 1 3 (by decide)), (m.bitC 62 1 4 (by decide))⟩⟩, ⟨(m.pairC 4 0 7 0 (by decide)), ⟨(m.pairC 4 1 7 0 (by decide)), (m.pairC 4 0 16 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 4 0 19 0 (by decide)), ⟨(m.pairC 4 0 28 1 (by decide)), (m.pairC 4 0 32 1 (by decide))⟩⟩, ⟨(m.pairC 4 1 38 0 (by decide)), ⟨(m.pairC 4 0 44 1 (by decide)), (m.pairC 4 0 47 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 1 47 0 (by decide)), ⟨(m.pairC 4 0 52 1 (by decide)), (m.pairC 4 1 52 1 (by decide))⟩⟩, ⟨(m.pairC 4 0 55 0 (by decide)), ⟨(m.pairC 4 1 55 0 (by decide)), (m.pairC 4 0 56 1 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.pairC 4 1 56 1 (by decide)), (m.pairC 7 0 8 0 (by decide))⟩, ⟨(m.pairC 7 0 8 1 (by decide)), ⟨(m.pairC 7 0 11 0 (by decide)), (m.pairC 7 0 16 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 7 0 16 1 (by decide)), ⟨(m.pairC 7 0 19 0 (by decide)), (m.pairC 7 0 21 0 (by decide))⟩⟩, ⟨(m.pairC 7 0 22 0 (by decide)), ⟨(m.pairC 7 0 25 0 (by decide)), (m.pairC 7 0 26 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 7 0 28 0 (by decide)), ⟨(m.pairC 7 0 28 1 (by decide)), (m.pairC 7 0 32 0 (by decide))⟩⟩, ⟨(m.pairC 7 0 32 1 (by decide)), ⟨(m.pairC 7 0 35 0 (by decide)), (m.pairC 7 0 38 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 7 0 41 0 (by decide)), ⟨(m.pairC 7 0 44 0 (by decide)), (m.pairC 7 0 44 1 (by decide))⟩⟩, ⟨(m.pairC 7 0 47 0 (by decide)), ⟨(m.pairC 7 0 52 0 (by decide)), (m.pairC 7 0 52 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 7 0 55 0 (by decide)), ⟨(m.pairC 7 0 56 0 (by decide)), (m.pairC 7 0 56 1 (by decide))⟩⟩, ⟨(m.pairC 8 1 11 0 (by decide)), ⟨(m.pairC 8 0 16 1 (by decide)), (m.pairC 8 1 16 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 1 16 1 (by decide)), ⟨(m.pairC 8 0 19 0 (by decide)), (m.pairC 8 1 19 0 (by decide))⟩⟩, ⟨(m.pairC 8 0 25 0 (by decide)), ⟨(m.pairC 8 0 26 0 (by decide)), (m.pairC 8 1 26 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 8 0 28 1 (by decide)), ⟨(m.pairC 8 1 28 0 (by decide)), (m.pairC 8 1 32 0 (by decide))⟩⟩, ⟨(m.pairC 8 1 32 1 (by decide)), ⟨(m.pairC 8 1 35 0 (by decide)), (m.pairC 8 0 38 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 1 38 0 (by decide)), ⟨(m.pairC 8 0 41 0 (by decide)), (m.pairC 8 1 41 0 (by decide))⟩⟩, ⟨(m.pairC 8 0 44 1 (by decide)), ⟨(m.pairC 8 1 44 0 (by decide)), (m.pairC 8 0 47 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 8 1 47 0 (by decide)), (m.pairC 8 0 52 0 (by decide))⟩, ⟨(m.pairC 8 0 52 1 (by decide)), ⟨(m.pairC 8 1 52 0 (by decide)), (m.pairC 8 1 52 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 0 55 0 (by decide)), ⟨(m.pairC 8 1 55 0 (by decide)), (m.pairC 8 0 56 0 (by decide))⟩⟩, ⟨(m.pairC 8 1 56 0 (by decide)), ⟨(m.pairC 8 1 56 1 (by decide)), (m.pairC 11 0 16 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 11 0 19 0 (by decide)), ⟨(m.pairC 11 0 21 0 (by decide)), (m.pairC 11 0 22 0 (by decide))⟩⟩, ⟨(m.pairC 11 0 25 0 (by decide)), ⟨(m.pairC 11 0 26 0 (by decide)), (m.pairC 11 0 28 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 11 0 32 1 (by decide)), ⟨(m.pairC 11 0 35 0 (by decide)), (m.pairC 11 0 38 0 (by decide))⟩⟩, ⟨(m.pairC 11 0 41 0 (by decide)), ⟨(m.pairC 11 0 44 0 (by decide)), (m.pairC 11 0 44 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 11 0 47 0 (by decide)), ⟨(m.pairC 11 0 52 1 (by decide)), (m.pairC 11 0 55 0 (by decide))⟩⟩, ⟨(m.pairC 11 0 56 1 (by decide)), ⟨(m.pairC 16 0 19 0 (by decide)), (m.pairC 16 1 19 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 16 1 21 0 (by decide)), ⟨(m.pairC 16 0 28 0 (by decide)), (m.pairC 16 0 28 1 (by decide))⟩⟩, ⟨(m.pairC 16 1 28 0 (by decide)), ⟨(m.pairC 16 1 28 1 (by decide)), (m.pairC 16 1 32 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 16 0 35 0 (by decide)), ⟨(m.pairC 16 0 38 0 (by decide)), (m.pairC 16 1 38 0 (by decide))⟩⟩, ⟨(m.pairC 16 1 41 0 (by decide)), ⟨(m.pairC 16 0 44 0 (by decide)), (m.pairC 16 0 44 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 16 1 44 0 (by decide)), ⟨(m.pairC 16 1 44 1 (by decide)), (m.pairC 16 0 47 0 (by decide))⟩⟩, ⟨(m.pairC 16 1 47 0 (by decide)), ⟨(m.pairC 16 0 52 1 (by decide)), (m.pairC 16 1 52 0 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(m.pairC 16 1 52 1 (by decide)), (m.pairC 16 0 55 0 (by decide))⟩, ⟨(m.pairC 16 1 55 0 (by decide)), ⟨(m.pairC 16 0 56 1 (by decide)), (m.pairC 19 0 26 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 19 0 28 0 (by decide)), ⟨(m.pairC 19 0 28 1 (by decide)), (m.pairC 19 0 32 0 (by decide))⟩⟩, ⟨(m.pairC 19 0 32 1 (by decide)), ⟨(m.pairC 19 0 38 0 (by decide)), (m.pairC 19 0 41 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 19 0 44 0 (by decide)), ⟨(m.pairC 19 0 44 1 (by decide)), (m.pairC 19 0 47 0 (by decide))⟩⟩, ⟨(m.pairC 19 0 52 0 (by decide)), ⟨(m.pairC 19 0 52 1 (by decide)), (m.pairC 19 0 55 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 19 0 56 1 (by decide)), ⟨(m.pairC 21 0 22 0 (by decide)), (m.pairC 21 0 26 0 (by decide))⟩⟩, ⟨(m.pairC 21 0 32 1 (by decide)), ⟨(m.pairC 21 0 38 0 (by decide)), (m.pairC 21 0 44 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 21 0 47 0 (by decide)), (m.pairC 21 0 52 1 (by decide))⟩, ⟨(m.pairC 21 0 55 0 (by decide)), ⟨(m.pairC 21 0 56 1 (by decide)), (m.pairC 22 0 32 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 22 0 38 0 (by decide)), ⟨(m.pairC 22 0 44 0 (by decide)), (m.pairC 22 0 44 1 (by decide))⟩⟩, ⟨(m.pairC 22 0 47 0 (by decide)), ⟨(m.pairC 22 0 55 0 (by decide)), (m.pairC 22 0 56 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 25 0 26 0 (by decide)), ⟨(m.pairC 25 0 28 1 (by decide)), (m.pairC 25 0 32 0 (by decide))⟩⟩, ⟨(m.pairC 25 0 47 0 (by decide)), ⟨(m.pairC 25 0 52 0 (by decide)), (m.pairC 25 0 55 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 25 0 56 0 (by decide)), ⟨(m.pairC 26 0 28 1 (by decide)), (m.pairC 26 0 32 0 (by decide))⟩⟩, ⟨(m.pairC 26 0 32 1 (by decide)), ⟨(m.pairC 26 0 38 0 (by decide)), (m.pairC 26 0 44 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 26 0 47 0 (by decide)), (m.pairC 26 0 52 0 (by decide))⟩, ⟨(m.pairC 26 0 55 0 (by decide)), ⟨(m.pairC 26 0 56 0 (by decide)), (m.pairC 28 0 32 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 28 1 32 0 (by decide)), ⟨(m.pairC 28 1 32 1 (by decide)), (m.pairC 28 1 35 0 (by decide))⟩⟩, ⟨(m.pairC 28 0 38 0 (by decide)), ⟨(m.pairC 28 1 38 0 (by decide)), (m.pairC 28 0 44 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 28 1 44 0 (by decide)), ⟨(m.pairC 28 0 47 0 (by decide)), (m.pairC 28 1 47 0 (by decide))⟩⟩, ⟨(m.pairC 28 0 52 0 (by decide)), ⟨(m.pairC 28 0 52 1 (by decide)), (m.pairC 28 1 52 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 28 1 52 1 (by decide)), ⟨(m.pairC 28 0 55 0 (by decide)), (m.pairC 28 1 55 0 (by decide))⟩⟩, ⟨(m.pairC 28 0 56 0 (by decide)), ⟨(m.pairC 28 1 56 0 (by decide)), (m.pairC 28 1 56 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 32 1 35 0 (by decide)), ⟨(m.pairC 32 0 38 0 (by decide)), (m.pairC 32 1 38 0 (by decide))⟩⟩, ⟨(m.pairC 32 0 41 0 (by decide)), ⟨(m.pairC 32 1 41 0 (by decide)), (m.pairC 32 0 44 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 32 0 44 1 (by decide)), ⟨(m.pairC 32 1 44 0 (by decide)), (m.pairC 32 1 44 1 (by decide))⟩⟩, ⟨(m.pairC 32 0 47 0 (by decide)), ⟨(m.pairC 32 1 47 0 (by decide)), (m.pairC 32 0 52 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 32 0 52 1 (by decide)), ⟨(m.pairC 32 1 52 0 (by decide)), (m.pairC 32 1 52 1 (by decide))⟩⟩, ⟨(m.pairC 32 0 55 0 (by decide)), ⟨(m.pairC 32 1 55 0 (by decide)), (m.pairC 32 0 56 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 35 0 44 1 (by decide)), ⟨(m.pairC 35 0 47 0 (by decide)), (m.pairC 35 0 52 1 (by decide))⟩⟩, ⟨(m.pairC 35 0 55 0 (by decide)), ⟨(m.pairC 35 0 56 1 (by decide)), (m.pairC 38 0 44 0 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.pairC 38 0 44 1 (by decide)), (m.pairC 38 0 47 0 (by decide))⟩, ⟨(m.pairC 38 0 52 0 (by decide)), ⟨(m.pairC 38 0 52 1 (by decide)), (m.pairC 38 0 55 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 38 0 56 0 (by decide)), ⟨(m.pairC 38 0 56 1 (by decide)), (m.pairC 41 0 44 1 (by decide))⟩⟩, ⟨(m.pairC 41 0 47 0 (by decide)), ⟨(m.pairC 41 0 52 0 (by decide)), (m.pairC 41 0 55 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 41 0 56 0 (by decide)), ⟨(m.pairC 41 0 56 1 (by decide)), (m.pairC 44 0 47 0 (by decide))⟩⟩, ⟨(m.pairC 44 1 47 0 (by decide)), ⟨(m.pairC 44 0 52 0 (by decide)), (m.pairC 44 0 52 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 44 1 52 0 (by decide)), ⟨(m.pairC 44 1 52 1 (by decide)), (m.pairC 44 0 55 0 (by decide))⟩⟩, ⟨(m.pairC 44 1 55 0 (by decide)), ⟨(m.pairC 44 0 56 0 (by decide)), (m.pairC 44 1 56 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 44 1 56 1 (by decide)), ⟨(m.pairC 47 0 52 0 (by decide)), (m.pairC 47 0 52 1 (by decide))⟩⟩, ⟨(m.pairC 47 0 55 0 (by decide)), ⟨(m.pairC 47 0 56 0 (by decide)), (m.pairC 47 0 56 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 52 0 55 0 (by decide)), ⟨(m.pairC 52 1 55 0 (by decide)), (m.pairC 52 0 56 1 (by decide))⟩⟩, ⟨(m.pairC 52 1 56 0 (by decide)), ⟨(m.pairC 55 0 56 0 (by decide)), (m.pairC 55 0 56 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨extraU0, ⟨extraU1, extraU3⟩⟩, ⟨(m.upC 0 0 [1, 4] (by decide)), ⟨(m.upC 0 1 [1, 4] (by decide)), (m.upC 1 1 [0, 9, 33] (by decide))⟩⟩⟩, ⟨⟨(m.upC 2 0 [0, 6, 10] (by decide)), ⟨(m.upC 2 1 [0, 6, 10] (by decide)), (m.upC 2 1 [0, 6, 34] (by decide))⟩⟩, ⟨(m.upC 2 1 [0, 10, 18] (by decide)), ⟨(m.upC 3 0 [1, 11, 19] (by decide)), (m.sepC 4 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 4 0 [5, 0, 12] (by decide)), (m.upC 4 0 [6, 0, 12] (by decide))⟩, ⟨(m.upC 4 0 [0, 12, 20] (by decide)), ⟨(m.upC 4 0 [0, 12, 36] (by decide)), (m.upC 5 1 [1, 13, 21] (by decide))⟩⟩⟩, ⟨⟨(m.upC 6 1 [7, 2, 22] (by decide)), ⟨(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)), (m.upC 7 1 [5, 23, 39] (by decide))⟩⟩, ⟨(m.upC 7 1 [3, 15, 39] (by decide)), ⟨(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)), (m.upC 9 1 [13, 1, 25] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 9 1 [13, 1, 41] (by decide)), ⟨(m.upC 9 1 [13, 25, 41] (by decide)), (m.upC 10 0 [14, 2, 42] (by decide))⟩⟩, ⟨(m.upC 10 1 [11, 2, 42] (by decide)), ⟨(m.upC 10 1 [2, 26, 42] (by decide)), (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))⟩⟩⟩, ⟨⟨(m.upC 11 0 [9, 15, 43] (by decide)), ⟨(m.upC 11 0 [9, 3, 43] (by decide)), (m.upC 12 0 [13, 4] (by decide))⟩⟩, ⟨(m.upC 12 0 [14, 44] (by decide)), ⟨(m.upC 12 1 [13, 28] (by decide)), (m.upC 12 1 [13, 44] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)), ⟨(m.upC 13 1 [12, 9, 5] (by decide)), (m.upC 13 1 [12, 5, 29] (by decide))⟩⟩, ⟨(m.sepC 15 (by decide)), ⟨(m.upC 15 1 [13, 7, 31] (by decide)), (m.upC 15 1 [13, 31, 47] (by decide))⟩⟩⟩, ⟨⟨(m.upC 15 1 [11, 31, 47] (by decide)), ⟨(m.upC 16 0 [24, 0, 48] (by decide)), (m.upC 16 1 [24, 0, 48] (by decide))⟩⟩, ⟨(m.upC 18 1 [19, 22, 50] (by decide)), ⟨(m.upC 18 1 [19, 2, 50] (by decide)), (m.upC 19 1 [18, 17, 51] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)), ⟨(m.upC 22 1 [20, 18, 6] (by decide)), (m.upC 22 1 [20, 30, 6] (by decide))⟩⟩, ⟨(m.upC 22 1 [20, 30, 54] (by decide)), ⟨(m.upC 22 1 [18, 30, 6] (by decide)), (m.upC 22 1 [18, 6, 54] (by decide))⟩⟩⟩, ⟨⟨(m.upC 22 1 [30, 6, 54] (by decide)), ⟨(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)), (m.upC 25 0 [24, 17, 57] (by decide))⟩⟩, ⟨(m.upC 25 0 [17, 9, 57] (by decide)), ⟨(m.upC 25 1 [24, 29, 17] (by decide)), (m.upC 26 1 [24, 30, 58] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.upC 26 1 [30, 10, 58] (by decide)), (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))⟩, ⟨(m.upC 28 0 [24, 12, 60] (by decide)), ⟨(m.upC 28 1 [24, 12, 60] (by decide)), (m.upC 28 1 [20, 12, 60] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 30 1 [28, 26, 22, 14, 62] (by decide)), ⟨(m.upC 31 0 [29, 63] (by decide)), (m.upC 31 0 [23, 63] (by decide))⟩⟩, ⟨(m.upC 31 1 [15, 63] (by decide)), ⟨(m.upC 34 1 [42, 50, 2] (by decide)), (m.upC 35 0 [34, 33, 43] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 35 0 [33, 39, 51] (by decide)), ⟨(m.upC 35 0 [39, 43, 51] (by decide)), (m.upC 35 0 [39, 51, 3] (by decide))⟩⟩, ⟨(m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)), ⟨(m.upC 37 0 [36, 39, 53] (by decide)), (m.upC 38 0 [39, 34, 6] (by decide))⟩⟩⟩, ⟨⟨(m.upC 38 0 [36, 34, 6] (by decide)), ⟨(m.lowC 38 0 [39, 36, 46, 54, 6] (by decide)), (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))⟩⟩, ⟨(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)), ⟨(m.upC 41 1 [40, 57, 9] (by decide)), (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 42 1 [40, 46, 34] (by decide)), ⟨(m.upC 42 1 [40, 46, 58] (by decide)), (m.upC 42 1 [40, 46, 10] (by decide))⟩⟩, ⟨(m.upC 42 1 [46, 34, 58] (by decide)), ⟨(m.upC 42 1 [46, 34, 10] (by decide)), (m.upC 43 1 [47, 35, 11] (by decide))⟩⟩⟩, ⟨⟨(m.upC 44 0 [40, 60, 12] (by decide)), ⟨(m.upC 45 1 [47, 61, 13] (by decide)), (m.upC 46 1 [47, 38, 62] (by decide))⟩⟩, ⟨(m.upC 46 1 [42, 38, 62] (by decide)), ⟨(m.lowC 46 1 [47, 44, 38, 62, 14] (by decide)), (m.upC 47 1 [45, 43, 39] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 47 1 [43, 39, 15] (by decide)), ⟨(m.upC 48 0 [49, 50] (by decide)), (m.upC 48 0 [49, 56] (by decide))⟩⟩, ⟨(m.upC 48 0 [50, 56] (by decide)), ⟨(m.upC 48 1 [49, 52] (by decide)), (m.upC 49 0 [48, 51, 53] (by decide))⟩⟩⟩, ⟨⟨(m.upC 50 0 [48, 54, 34] (by decide)), ⟨(m.lowC 50 1 [51, 54, 58, 34, 18] (by decide)), (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))⟩⟩, ⟨(m.upC 53 1 [49, 61, 21] (by decide)), ⟨(m.upC 54 0 [50, 62, 22] (by decide)), (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.sepC 56 (by decide)), (m.upC 56 0 [57, 60, 48] (by decide))⟩, ⟨(m.upC 56 0 [58, 60, 48] (by decide)), ⟨(m.upC 56 0 [60, 48, 40] (by decide)), (m.upC 56 0 [60, 48, 24] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 57 0 [56, 59, 61, 49, 25] (by decide)), ⟨(m.upC 58 0 [62, 50, 42] (by decide)), (m.upC 59 1 [58, 57, 51] (by decide))⟩⟩, ⟨(m.upC 59 1 [57, 51, 27] (by decide)), ⟨(m.upC 59 1 [51, 43, 27] (by decide)), (m.upC 60 0 [61, 44] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 60 0 [61, 28] (by decide)), ⟨(m.upC 60 0 [62, 44] (by decide)), (m.upC 60 0 [52, 28] (by decide))⟩⟩, ⟨(m.upC 60 1 [61, 28] (by decide)), ⟨(m.upC 60 1 [62, 28] (by decide)), (m.upC 60 1 [56, 44] (by decide))⟩⟩⟩, ⟨⟨(m.upC 61 0 [60, 57, 45] (by decide)), ⟨(m.upC 62 0 [60, 54, 46] (by decide)), (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))⟩⟩, ⟨(m.upC 62 1 [60, 58, 46] (by decide)), ⟨(m.upC 62 1 [60, 46, 30] (by decide)), (m.bitC 2 0 2 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 5 0 0 (by decide)), ⟨(m.bitC 14 0 2 (by decide)), (m.bitC 20 0 3 (by decide))⟩⟩, ⟨(m.bitC 43 0 1 (by decide)), ⟨(m.bitC 51 0 3 (by decide)), (m.bitC 53 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 54 0 1 (by decide)), ⟨(m.bitC 60 0 1 (by decide)), (m.bitC 62 0 0 (by decide))⟩⟩, ⟨(m.bitC 62 0 1 (by decide)), ⟨(m.bitC 6 1 1 (by decide)), (m.bitC 10 1 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 10 1 1 (by decide)), ⟨(m.bitC 10 1 2 (by decide)), (m.bitC 12 1 0 (by decide))⟩⟩, ⟨(m.bitC 12 1 1 (by decide)), ⟨(m.bitC 12 1 2 (by decide)), (m.bitC 12 1 4 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 13 1 0 (by decide)), ⟨(m.bitC 13 1 2 (by decide)), (m.bitC 13 1 4 (by decide))⟩⟩, ⟨(m.bitC 19 1 4 (by decide)), ⟨(m.bitC 21 1 3 (by decide)), (m.bitC 22 1 2 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.bitC 25 1 2 (by decide)), (m.bitC 30 1 0 (by decide))⟩, ⟨(m.bitC 30 1 1 (by decide)), ⟨(m.bitC 33 1 0 (by decide)), (m.bitC 35 1 3 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 35 1 4 (by decide)), ⟨(m.bitC 41 1 2 (by decide)), (m.bitC 46 1 0 (by decide))⟩⟩, ⟨(m.bitC 46 1 1 (by decide)), ⟨(m.bitC 50 1 0 (by decide)), (m.bitC 50 1 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 53 1 2 (by decide)), ⟨(m.bitC 60 1 4 (by decide)), (m.bitC 61 1 2 (by decide))⟩⟩, ⟨(m.bitC 61 1 3 (by decide)), ⟨(m.bitC 61 1 4 (by decide)), (m.pairC 4 0 8 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 1 8 0 (by decide)), ⟨(m.pairC 4 0 11 0 (by decide)), (m.pairC 4 1 11 0 (by decide))⟩⟩, ⟨(m.pairC 4 0 16 0 (by decide)), ⟨(m.pairC 4 1 16 0 (by decide)), (m.pairC 4 1 19 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 4 1 21 0 (by decide)), ⟨(m.pairC 4 0 22 0 (by decide)), (m.pairC 4 0 25 0 (by decide))⟩⟩, ⟨(m.pairC 4 0 26 0 (by decide)), ⟨(m.pairC 4 1 28 0 (by decide)), (m.pairC 4 0 32 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 1 32 0 (by decide)), ⟨(m.pairC 4 0 35 0 (by decide)), (m.pairC 4 1 35 0 (by decide))⟩⟩, ⟨(m.pairC 4 0 38 0 (by decide)), ⟨(m.pairC 4 0 41 0 (by decide)), (m.pairC 4 1 44 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 4 1 52 0 (by decide)), ⟨(m.pairC 4 0 56 0 (by decide)), (m.pairC 4 1 56 0 (by decide))⟩⟩, ⟨(m.pairC 8 0 11 0 (by decide)), ⟨(m.pairC 8 0 16 0 (by decide)), (m.pairC 8 1 28 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 0 32 0 (by decide)), ⟨(m.pairC 8 0 35 0 (by decide)), (m.pairC 8 0 56 1 (by decide))⟩⟩, ⟨(m.pairC 11 0 16 0 (by decide)), ⟨(m.pairC 11 0 28 0 (by decide)), (m.pairC 11 0 32 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 11 0 52 0 (by decide)), (m.pairC 11 0 56 0 (by decide))⟩, ⟨(m.pairC 16 0 21 0 (by decide)), ⟨(m.pairC 16 0 25 0 (by decide)), (m.pairC 16 1 25 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 16 1 35 0 (by decide)), ⟨(m.pairC 16 0 41 0 (by decide)), (m.pairC 16 1 56 0 (by decide))⟩⟩, ⟨(m.pairC 19 0 25 0 (by decide)), ⟨(m.pairC 19 0 35 0 (by decide)), (m.pairC 19 0 56 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 21 0 28 0 (by decide)), ⟨(m.pairC 21 0 28 1 (by decide)), (m.pairC 21 0 35 0 (by decide))⟩⟩, ⟨(m.pairC 21 0 41 0 (by decide)), ⟨(m.pairC 21 0 44 0 (by decide)), (m.pairC 21 0 52 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 22 0 28 1 (by decide)), ⟨(m.pairC 22 0 35 0 (by decide)), (m.pairC 22 0 56 1 (by decide))⟩⟩, ⟨(m.pairC 25 0 28 0 (by decide)), ⟨(m.pairC 25 0 35 0 (by decide)), (m.pairC 25 0 41 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 25 0 44 0 (by decide)), ⟨(m.pairC 26 0 35 0 (by decide)), (m.pairC 26 0 41 0 (by decide))⟩⟩, ⟨(m.pairC 26 0 44 1 (by decide)), ⟨(m.pairC 26 0 56 1 (by decide)), (m.pairC 28 0 35 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 28 0 41 0 (by decide)), ⟨(m.pairC 28 1 41 0 (by decide)), (m.pairC 28 0 56 1 (by decide))⟩⟩, ⟨(m.pairC 32 0 35 0 (by decide)), ⟨(m.pairC 32 0 56 1 (by decide)), (m.pairC 32 1 56 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 35 0 38 0 (by decide)), ⟨(m.pairC 35 0 41 0 (by decide)), (m.pairC 35 0 44 0 (by decide))⟩⟩, ⟨(m.pairC 35 0 52 0 (by decide)), ⟨(m.pairC 35 0 56 0 (by decide)), (m.pairC 38 0 41 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 41 0 44 0 (by decide)), ⟨(m.pairC 41 0 52 1 (by decide)), (m.pairC 44 0 56 1 (by decide))⟩⟩, ⟨extraU2, ⟨(m.pinC 60 1 (by decide)), (m.pinC 12 1 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end Packed313Bank.Shared0


namespace Packed313Bank.L0Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed313Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x19ac09ad00d687ab03ab606ac1aad055680ab072b706560256862b41158015b0f96079681cb43658165bc06583a5a0d2d02960c96c1258025a1e2d07160316e1a2c0a2d0116870b030b6042c082d001687f303f37c0f98379a0bcd01e60ee6c1b980b9a19cd04e600e6e1ecc0ecd036686b302b3602cc1ccd06668133063378233003343e9a0f4c074d86d302d34069a1d4c0d4dc0a98329a094d00a60f26c1c980c9a1a4c0a4df809307134189a044c084d801307e341f1a078c1b8dc1718071a1d8d06c602c6c3318131a018d0f460746f03460d4682a340518391b064602468223401183e1b83c301c34361a0b0c030d8743034340a18321be090c010d0f068383018361a0c0a0d010687030303702060406800343fe81feb03fa0dfa82fd407e83bebc1be80bea19f504fa00fac3de81dea06f50d7a057ae02f41cf5067a813d063d608f400f50fba07bafe07741b7505ba80dd075d60d7405750cba825d005d70f3a073a819d434e814eb013a0e3a831d408e810ebc00e83f6a0fb503da0ddac1768076a1db506da02dae19b409b500da87ad03ad606b41ab5055a80ad072d7c1968096a18b5045a005ac3e681e6a07350d9a059ae03341d35069a814d064d6093401350f1a838d018d7868d028d4046a1c340c35810d020d4006a1fd40fd5c0fa837aa0bd501ea0eeac1ba80baa19d409d5f807507b541daa06d41ad582b500b5439aa0cd404d5c31a811aa00d50faa07aac0ea836aa0b5501aa0eaaf06aa02aa8655412a802ab0f2a072a8195434a814ab80950715418aa04540855801507e541f280f2be1b940b9501ca8765036560594199504ca806507a57074a034a86a541528052b0e4a064a812541128012bc3e281e2a07150d8a058ac06283a2a0d15028a0c8ae091401150f0a8385018561a140a15010a0e0aff060a020a8205400283fcb07f203f286f9417c807cb8779037940bca19e409e5807907b941dca06e41ae5e0ae402e50e7283390139618e408e5007287d903d9703b20db282d9406c83acb06b202b28659412c802cbe1e640e65033286990299602641c65063281190219700320fd283e940f48374b05d201d2876941b480b4bc3348134a01a50f520752c0d48354a0aa501520e52e0ca404a50c528229002961f240f2503920d92fc1648064a1d2506920292c3248124a01250f120712e06241a2505128089070960c2404250412800907f1783f101f14378a0bc403c58771037140b8a19c409c5c03883d8a0ec503620d62c1588058a1cc40cc5f02620c628231401883e8b07a203a286d141688068b8751035140a8a194409458051079141c8a06441a45e0a4402450e22831101116084400450fc283e101e170dc205c280e143b081b0b02c20cc2826100617f0f42074281a143508150b01420e42832140908110b802107c141e0a07041b0582c100c143a0a0d040505e19040905008287810381606041a050502808107017060202028201400083ff307fc03fc86fe02fe7c07f03bf20df902fc0cfcc13f003f21ef9077c037ce1af80af9017c873e033e604f818f9047c803e07de783de01de436f20b780379875e035e40af219780979c02f03cf20e79033c0d3cc14f004f21c780c79f811e021e400f21fb80fb981ee06ee4177203b81db9c1b700b7219b904dc00dcc3d701d7206b90d5c055cf015c0e5c832e409703173045c005c87ce41e700e7386ce02ce406721d380d39814e064e412700273e1e380e39031c868e028e602381c39061c810e020e7001c0fec83f640fb037b305ec01ec877641bb00bb3c33b013b201d90f6c076cc0db035b20ad9016c0e6ce0cd804d90c6c8236003661f580f5903ac0dacff82d600d643ab20d58055986560256402b21e580e59c0cb034b20a59012c0e2cc18b008b20859002c0fccf07cc03cc86e64173007330ecc06cc8166433301333806607a641d3206981a9982a600a6439320c980499f0c4c044c802643e301e33038c0d8c82c6406303a338346014643232091801198786038640c321a180a19e02181c19060c81060206600181fe907f481fa06fa705f401f4877a41bd00bd30cf404f4807a07ba7e0ee806e90d7482ba00ba61ce80ce90274863a023a700740fb483da40ed036d305b401b4875a41ad00ad3c32d012d201690f340734c0cd034d20a6901340e34e0c6804690434801a07ea60fa807a90dd405d4f80ea076a41b5205a819a9826a006a43d520ea806a9c3550155202a90e540654c0950315208a900540f94f0794039486ca4165006530e940694814a432501253804a078a41c5206281a29828a008a438501853f810a020a400521fc80fc981f206f24179203c81dc9c1b900b9219c904e400e4c3d901d9206c90d640564f01640e6483324099031930464006487d241e900e9386d202d2406921d480d49815206524129201481e49f0724032486924149004930e240624811241090009387e203e240f121b880b8980e2076241b1205881989e098801890f4483a201a261a880a89014487220322702440444802243e101e1303840d8482c200c27e1d080d09028486420242601081e0907048182068270504010487024181008130404000487fc41fe00fe3c37e017e203f10ef806f8c0be033e209f100f80f78e0ef006f10d7882bc00bc61cf00cf102780c78f823c003c43ee20f70077186dc02dc406e21d700d71c0ae032e2097100b80f38c1ce00ce21a7105380138f0e380638811c410e000e30fd807d881ec43760176380ec076c41b6205b019b1826c006c43d601d63fc0d6035620ab101580e58c1960096218b104580058e1f300f31039886cc02cc603301d310698814c064c7824c004c43c620e300631868c028c404621c300c31c0860106200310fe807e8c0fa037a20bd101e80ee8f83740174433a209d001d187b403b440da21ad00ad1c05a039a20cd102680c68c11a001a21f5107a803a8f0da805a880d443aa01aa302a80ca88254402a03ca383940194434a20a50025187140314408a010a3f00280fc883e440f20372305c801c8876441b200b2386640264403221e900e9181a406a44152202901c91e0c9004910448802407c460f1007110d8882c400c470e880688814443220122300880f08838401847c3420142202110e080608c0820102200110ff007f0e07e01be105f080f8077860de005e10cf082780078787b803b840dc21ae00ae180b80738419c204e018e1c11c001c21f6107b003b0c36c016c203601d61fc1ac00ac2196104b000b0c3cc01cc206610d300530e02601c61063081180218600601fa107d081e806e8782e800e843b420da005a186680268403421ea00ea1c0d4035420aa101500e50c1940094218a008a1f00500f9083c840e40364305900190874841a400a4386480248402421e200e21818806884144202201c21e0c2004210410800807f060fc007c10de082f000f070ee006e0817043380138300e00f6083b001b07e1ac00ac1016087300330604c018c10460803007d0707a003a086d04168006830ea006a08150432801283c02803c820e4103200d20c148004821c4106200220e084000410fc083e001e061b800b8101c00ec0f83600160433020980018187a003a040d021a800a81c050039020c8102400440c01003e020f0103800d80f05800180874041a000a030c800480804043c001c03818006804140202001c0183000100410000003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16d89094c2004445217010450835541a3217c111e487f2a44531f5d06058222c14160c8b0fe58326c14322029871482f727f930b810b804bf261062089c9be4c59a41bf927c9842e8352277930a3b0bad85e9a67931f0d05c648f2614161e8a9ee4c20042cca08b90fe48286416320a69055085c0445920c0b0611836f414160a9a9964c2d5417b922c9840087d7414d2166914e04932614160c0a9c64c7f2c10560a0b0485824ac2e562ec09ba4c2124149220a09da4c8d242e012b4985b08310266932b41047a48d2611e20a29152482a8416c2091904f88b3c43f952149846e8278c1bc60da3169049926549217009d24c247419652a49851482e54154209191624c922418813449848585a2a489308dd1e68898242da9304986058382c1a160a0b048582c2c3f9608ab0695828642fb21fc90f4c4d626172a0aa1049a4e6261142298986aa878d263130d5b06134862613c60de31744c348c12460cb31d44c7a8c2e792a898fd483294187122899e50826aa79131e5b0f634b22618820b191244cd9c42d153889848e8e50251130911062e82e441a9217db0f2d87cea4e130d4b04f84ec263c9231411ca082e441bc61fb3061d8dc842eb9390986e382f1c1ab60b5b0bc3830ec60421f349304c280c13c53a098fff85b143d8a0b9f0f2b85b3c168a0d151c04c241c4a220b069804c25a41a09200993908e3c27fe30b4513284bfc610021f5d068c8286411420aa1071485c045aa2088b041a8322c12aa3d5098f8c31b42ffe166d05ef4bbc65d420bdd06358282c16352af185858cbc62e9609f09178c27c418d62cf185058352a69e30e2b0645825aa71e308dd06f18278c13460ba31e904bdc615420a290f688310276e30b7d0b9e4adc611ba272106f18278c1346173d0711859f419660a9904b38f9c63cb61fba9738c7aac6ce3090b0415499c66a420de311908278a64e33bc1041d8356c1276347186e887dc248e30cb50f7a4e1c61be21eb117d84c1c62fea1e55041a4fec618e6089c97d8c2ffc2ffe2bb1184885dfa576339b104058f44247631fb306f14f6c613d21e3896d8c2ad43fb63f11061d4e6c6180217ff05bf8ac4411ba1f3b04dd85bec3ff609470ba387f1c12ce310113e887f6c10760c3b051d8256c1ab60b5b0bad8381c127617070bd3835c46a420de304f1880c454621649068a87f4410e60cb30f9287a8c746309230b9e4a8c611ba0d490532832cc1c46173d05018300c1062088d0456480c612920cf3068a821cc196527d1860082e442f220a110b24838441a820b410570835c43c76093b04ad8356c2ff60e07045382c1c1b4e0d151a908d34279a308dd0ffe85b5269a308dd055a8378c13c60873065987c8c3e4a1ea30fb9831f41bf21ee90b42831e27aa30c9b05ee4b54610020c6b04b58282c19160c0b071585c04114236518434834624ca30bff0bff837c45b220b7f0bbf88e441722179104248be443cb61fc713908e1825f2334e106004de4612ce0b670f2d8356c422222e091c8c5f6c5c222d1096c8c2ad461220849062482924172217db0fed830ec3cb6095b05ad8259c158e170705e38c4041aba0b5d068a831cc4b8130919dd08796c66213f1184ad82d6c158e0bc7044e8357256231e5b15d04cc4612ce31011e88c31b46c212d118bed820ec4a231e5b06ad87f1c18f62be09088c309c4e413e118639835725c2336c118804d8462ee2093b1d08c356c51412a11868a83524124a39409e08c23c418160d0b050582c2c17d6174b04268ff86183a09f097f0c2ad415320de30f9487c8a57c32721064c89a0415313de19c908371a5bc317db041d8796c1ab61fc7063d8878611ba0c99054c833a44dc30aa90b9e4eb861aa209709570c7c8465c31f310f3848b862fb61fbb1670c8604153134e18b1d8f68249c31e5b0b1d4e38611ba0ab506f88317412220b910bed87f6c18761e5b04ad82d6c3f0e0a4706538259c158e170705e3832d462020b5d0f7a837d41aba0b6d1930c280c113a0a3306398298c48c30865068a4e1861802179106a082d041ae20a99069d82d6c14f53ba186008ae862fb6163b0bc88f6861a820d7096d0c2ffc534209b905dc838ba53430bff0fff8275c1b7217969750c20043eba0835061a8220c154208a114e04f28614161fca9650c25d4106a1f6b0485829aa5143083b06e38b10241430b9105ae830ec6e430b5b05e349c8611ba0d83052185cf266430c7d0b9e48c865c4208dc9e90c32cc5a430e230b9e4d486704208dc9290c29a42f81392186ad824ea52430db3063e87c8a42430b5b053d832625c4322210b9e8300c3d460cd306d9832ca444308dd063e8388c19a624218fb9832ca704308430f4185cf2604317910ba0830027f831f350b9a829f41406173c9de0c33842f212bc18f2d8321a6783179106a087dc27b830a6716e0c356c1b8d35c186ad85e1a4b830b6d044e4e7061142170094e0c5c0417ba088b06458326a5d8309990b2c4db063cb609669360c79a42e013ac18653838443cc532c1846e8370c17861ee29660c2ad42fb60cc70bc883224113930c18bae8378c13c62f418fd9833cc1965274186148796276830d5b063d4ad0611d633418505831aa4683088b0b804f5061aaa2d41864d85c041916088a9ca0c259c52830a5d06594c5062f4e175b051d8792417213641847887ffc2cae08d704f84c9063f8e1e5b0bed8b106172234418f2482d7248830d9504aa8be0250831e5b04b3832ca408308f50b5a833d25f0308f10fae88e0413e20bbf0b3f82f7247031f5d0f8f8267c17b93581848882e424b0308dd06218260c2e7931818bfa828d24303368106004fa06180217db1b40c2d042f2126818600823743f8e0b41055485e442e7a0a3b070185d6c2f4e09e29840c796c2fb52081857085e427e030801047882ffc2d3e16df063f8cc062e0209f1068582c2c2e953501847885ffc163e09bf04f84c40617fe17ff1e0082dfc2efe08ff0b8f836fc3de60df306594f00617fe09f305f98202c1bfe1e9f053f82bfc1965) (ReplayFast.packedGroup 6 0x3eb58b568d48414a628b506598a75418ca0be50fac85b4c127208670f2d823ea516b1f5d0bff8259c1ace1e5b04ad8219c19f616d30469827942c8a08130f44834e43dde17a905c08f0d43f96082b05058242c1636169b05ee838a46b313c358400859943eba0919068c838a419ca0bdd058d87c6c19360a0b05858322c1496174b04458d4042e020b510b98831c253ab0cb30b398319476aa17ff0b2e85bcc19ce1ee704f38796c16b6175b048382bec2d760d15069c835242c8a17a90718895543ddd3b558fe5820ac1416090b058d8216c2d363f6492aac59943eba0919068c838a41aca0bdd0b8d8242c1b561f9b05c98341244ab17ff19d28283c199231e905fa828341a1a163f05ef891945d8a0caf1f328889418d60a6b05058242c1a960cab058d8216c3d56169b1c8a87ebc15c223150f5085fcc592a1fc70f2d8ac52592b361505928ac543cb609670659838442f461e91051d85d6c2f4e2164958ac5f6c1c221e90918acf8543cb617db0708894563d421e909c8ac59943e720b1905148b5427c2b1fc704b38fd926c2b08010bff87a84602a177b04ad87f6c3d220e1105c087ebc774a1700980ac20042cca1f5d0bff8376413b217c9058c824643e7217650bd487ebc69ca1e5b047d87f1c3d12086507088d4041a722039172c82f742e02166905688ece269cb17db0f5387a442c7231f910b2483961ab60b069fb2c7d7411ba09d30fe18248c1a46173d065982df42ce60bdd0619838a41b2a0c1306de485966a4216e29f32c7d741816088b05058322c18d60c9b049a878d41b2a346584aa82f7248cb1fcb07158282c19160c0b04b5888925f4b1f0106004de96172a093493d2c7d146f513ba58b3287ce46ca133a58400859943eba17ff146282f1416a2174904b88292c2c96094b05058242c3e160c0b065582c6c2d161eab0515879ac5d8a0caf11128c0947c4a17011ce2880e417ba0b7d1eec879a43f5e09190bd187e8c2f9238790b1f8b66417bd3e258fae828a455720b610bbc82f74137a0c409112c20042ffe0bf50506834342c7e3d2905ef4c09610021f5d1de2880142e022ab905ee4ef163eba39c5178282f741c5209190f3c829a43f7139c58fe38796c2fb61f4905708eb125d8b1665045c87f2416313ac58bff85e441b220da1048882f7c2c7e0d550bfa878d2518b08010fae85ffc60b225d9159c832bc4ef226f91a0282804428a0bdd1eec8bc143f5e1fc70f2d883e2428b08010b3287d7413a60bff0bff87ffc1c520b19048c833941aca1765053485b0413820bc10f388292c2c961e4b04a58282c12160b0b0f858352c2d960cab042d8362c3d561f6b048d85bac3cd635010fc487ee411c20979070985af4137a0c130b1a830cc1c3a099d0ffa825d25e0b08dd0bff82df47bb21e690b9e87ebc123209230be48a8143cb60967188082b843e920e110f718ef241b213a058bad828ea540b0b7b0f5387b8c3fca2c05857083762680b08010fae8801417ba2ab91f5c480162cca17ff071482c6412321f390bd487ebc63f217f31a908278c3d4e1e5b047d8bbe263f3082704ad833ec5df308650708834e24df316650fae85ffc46f20bdd0714880e416321fc70f9c8796c3f5e20f98bed87d241c2237798570836424ef308f10b3287c6c4872393891bcc5ffc16fa3dd9155c87ebc2f461fa30b1f886e43cd209190be48a9e460720bde953cce1e43f8e1e5b0bed836843e922479870882e4270f308dd0b9e8960412460ae11edc8378c3fca310106ec8259c3cb60b7a9edcc7a9c2f4e1e5b0bad8eb0414760da104c8486e610023eb98b808342c1616174b0f448d40255731665051487d4416320919067285d942cd2097105258592c7e730a0b0485832ac3d563b398fdc879e2567316650fe5828ac70b20a0b0f8587d444131393984008599416361f1b064d8282c16160c8b052585d2c111635010b8082d243ea20970921cca36416160b4919784c0e62fea2cd8901cc599411ba17ff0f9e838a42e7a0b1906d187ce43f5d3dd98b3287ce418d20d1892ecc20042ffe0bf50506834342c7e0bdf166c88a6446b2170104aa8302c66821e34966cc599473120c6b15cc879aa51b30b1b0f8d8282c16160a4b0ba5879c41262350095acc28a41c5229c091acc20043eba22990b808302c11160a0b0645831ac19362528972cc7d742ffe1e69043482f743f5e0b1b0fd18282c2c7e0c6b16cc4e16610023c190b324c1662cca08b90fe48e66416321fcb05158ae6614161f0b06a58252c7fd12d998bfa8e6226b330d9506de496661a4a0dd89cccc59941b8a08b90fe489c627d330c2305ee4ba6610021f21065085c02753321490bd1832ca65333fc1046e48a662cca1f5105ca824d418d61e6b050587c2c41330d4b04a58d4046e330b4904b849c6610021665058c87f2c10560a2b05058242c3e160c0b06a5832ac3d56094b0b808d4043ea20b490f3c831c41a621fb89e0cc7f2c14560a0b0f858302c1a96094b0b808ffa66a022fe984988dfa616921e7093f4c214c19653be98bbc8592c12161eaa91f4c7d143d42327096f4c2e8c2dea0e2d0b794e7a6199a08be94f4c31cc196531e98fa28fba243d30c310fb84fba63d4237a89774c300476d20a510b2887fc4101216770fa282dc42c76093b059d8796c1ab6175b0fe38259c1b4e1e6713384eda63d42236895b4c5b143d8a0d1491b4c91a42d8a1ec5054f87d141a2a0907058387c1c3cb60d5b0bad87f1c12760a670be38d4842ee216d3051682d7248d30c010fa28dea413da175d06e38cea4178d37a99ff88e1c24f53091d14a04eea610c23a0895d4cc30416b933a986ad82d6c12760c3b19e04d6a63f3a0cb292d4c217416b939a985ae87b1c3cb621a98f9d835227d530bfd0b9e4baa612aa37c89b54c371411721fc9058c87f2c10560a0b0485824ac2e5609990f2c4a2a63eba1fcb04158282c12160b1b0fb582f741b2a09749994c2374100609e89e94c24d473120b950b80494a6126a392986ca82f72525335c1041d4c4a610fa)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa0f0fc285a8464c6096f12de87c0c17ba0b1b13a18282c149532638b3287d742ffe089306698219c14ce1e5b06ad826ec2cf608fb0ffd82c1c1a2a09c50512832bc1b321e89045c8da8c17ba1f0312328f88c7bb20e110fd74da8e1002166504e982c6c3e360c9b050582c2c19160a4b059585d2c1a560c5b04458d404186617490fb08288c3ce2097106ac838c41aa209990b4285c0417b20ac10f744f88e2ffe24651f3283464163222250bd4820a43c722d510fd74d08e2cca17ff04b782e144b793023840082a8473813fc3977887d725f8716650fae85ffc130a37830b818220c3e060bdd058d87c6c19360a0b05858322c1496174b04458cb0c141e1e6d11a14cb0e11e216650b508e30c13e20d311bf44e30e100216650ba4879c412e2173106a885c024e87166513bc85d2416a2097091a1c7d1448863a430f2d87f1c3d4227f518a1c2374167627ed0bad831f43cce1ed29d21c23743d4e08670b6987b4c3ee60c7d0b714910e14ca1ea119be8796c10ce3f83842985b4a5f07170d04e64de0e100216650bff8b2f4141e3a7d059082a841142170106058382c1a16170b04458282c12160b0b0f858322c3f960c6b0455836ac1a560aab064d87d143cda33fd04b78f00c520608a5063287ebc3e721fa9050c888a43f920ca30f4c87f625207337d0f2d85f6c2c760a07048387dc42ee20d150f84893b43e493c038fae85ffc3e7a084305ee82554106a0995045f87c4c3da61e670bad82cec681933fd8fae85ffc14f217b9117e87cf41126084305ee87b4c12aa1e67041a85d6c132a0b3b10f4822fa45fb17ff1dbe8229418ca1faf0fd4830141c6217710b1d881746efb1e5b13bec7f1c6a413b7d99be8796c5af9337d846e87f1c7512257c96bec58ec3fa21f7092bec23743f8e0ce71a9085cf440ba1f930bb8829242de53a7d8bff89194547a363d065787ebc18ca17a30fa2896f4144a0d15048385c1c3cb60b5b0fe382e9c6a4216e3049189d742eda29bc92dec5ffc44aa096e94dec2ad4144a0d1506838256c11b608870f508295415c216a90fe883302597b08dd0bff85a8448ca2a3d0657898f41a8a0a251b1e87ebc18ca17a3068a8241c2e0e1e5b05ad87f1c174e35210b718248c2e7a1f931d2e4d8f66e9a1664931ec5ffc674a096e951ec599411720b19068c830a4105222c8921ec2374156a1f87052387f1c196a16f5056a85cf24fbb1f0d0bc64ef761a2a20e51ff64cf7617c20cb1152e4f77617c20cb10be04d7762cca1f390fd4832941a321fcb05058352c12561f2b1a8087a6465bb1fe10bec48b767cca17009e6ece3743cb61ec7052e82d7271bb08dd0fe38339c7282173d0f5187e4c2de5275d846e835141a2a090705838796c1ab61fc71ff687e4c2e79295d8400859943e721fa9068c8a92464ea1fca9d2ec339c43692a5d84008302c3d16170106aa8948268bb0b0b0685491767b3a296c9c2ec309c17320d5b04bd4817611ba163b059d8796c2eb61fc70f3385cf43f2616d29ecec214c7fda0d5b041d832ec12f61f7b06d382d9c2dce0a650b2e85bcc2f461ea305d182e64413a2ded04b187f1c2da6309d8f2d8219a413b08dd190e8d47410ce1e5b0fe38d4842e7a0de30b48826a43db1351d94f685b4c104e0b6304ad82a1c3e8e261d04248dde24c3b0d490f968284479a1321d846e82b842f221ed905b1826a42da6173d04338796c3f8d3fed86138299c6a4216d293f6c24ec16760d5b0bad8369c3cce29ec96f6c237412463b711f764e7b649da177094f6cd4842da61f730b714fbb6100216650fae85ffc76aa34ed0fd787ce4774a2b59058c4d3b617b228f49276c2124701938ed8b70834942fa21ea10fb8858ec3c761e5b04ad8259c2e761689058e832ca5adb177b04ad878ec5959396d862485dc252db17ff17e68283c60da084314368796c12ce1ea1065987ac41a2617710f69891b61676175b0f334a1b62c762ff49836cf33419660b2506918aeb43cb60ae114564aeb62c760b7b1a568b0127b5b16e1069288fa4465a28ad0f2d858ec16f61fa704338d2b44b320d230fb187b4c152617d11656c7a843ee134ad8600879043e821f709456c23742cf61fc704b387a846a42173d06598348c5c5a2f4c9196c248c1086382d0f2d859ec12ce1ea106598344c3da62e2d86338299c12b60d5b0bbd820ec1b4e09d90f4885b8c2c720b989c16c237416f6086712cc825f43da52fcd8bff87ab4579a08be9de6c219c3da52bcd95268f33419660b25069182c4c769a35210fe38309c3cb60d5b05bd8241c12f60d15043282e6415c209d89e66c237412ce0b670f2d8356c10ce0c271a9085cf45e9b0a530b694dd363e721fa9068c4ed3611ba1ed304338299c3cb60d5b0ba387f1c160e0da70b9e834542dc60a5305018252418921f2c9526c23742fba0923042187c4c3da6086705338796c1ab60ca704b38369c19660de30b7188e34141a1e6291c6c2c941a261ed305338356c160e246094c6c20043eba17ff0fe5838ac14160c8b060582c6c3d36096b05ee82554146a1e9505ca826542e0208bf0f34837f42d2635210f898234c18ce095b0493826a41af9350d8b3287d741b8a08b90fe48bb146eea38c9071585d8410ea0c8b113a825ac17ba095518c04d03610621f709206c2e044591380d857087a42501b0a2905ca83102401b1ea10bb84ffd61ab60b6697fac7d146feb1ea113fac7ac42ee13bf584aa859a4146a09190f4a85f241af935f58fae82c6c3d362ea905ee4c7d62f922c0490fac59943eba0b19048c85d94459216690fa882f7416360a0b0b5582e6c12261778947ac5ffc3f863775065787d244ee937759b54859924eeb092306918f9d4104e0c2704ad8356c15ce0b670659821942f46085310da4f9d611ba173d05be8368c15c20e111fda4c9d649921700913ac200416360c9b05058322c18d6088b18c0835542e013fb58bff8fad4141e33b506598f6d412cd33b586328d6d47b6b1e5b0bed894526b6b08dd047d8339c1a720d0310dac59742de5) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x95b06ad82d6c2fb61fbb05bd82fec140e0907066387b1c3e4e08bb06dd833ec154e0ae704bd82d9c1bf61719188085ea410062b691e7d836fc161a0a7e9e7dc300417fe235b060682c3413fe1e770ba785a7c2dbe0c7f067f82bfc1a7e29bb0f44837c44db6086f18bd8e5ee2f4a297b8f80837a262f70d1504e28f1ec3d220d610b3282ffc17020ae11d2d8c96a78f708f10b3287d7417fe3e3b0b5782e042e723a5b0bac87d8413e23f0106a585d2c1aaa0a0b0585831ac3e363929041a4a6ee12aa21ba98ddc302c2e0121bb8b328274c17fe1e8906f889b6c2cc6086f0651898ec3d2209e10b24879241a2a09c51f1d85abc2e722d5b0bac82cac14161f2b0f4d8216c18720dfd04d285a4c186616f30559832ca7c770ab513c582c941645263b86b08224415c2080106008599417fe16af0f8082e042e720de90bd283454138a1759059585cac1416090b0605823ac14d61701041a878d42fc22041174c83274121e16b106a449b6e18020ab50708823a410ca1e91063c8345415c20d4106cc824e418c60a33052e87c941bf21f5306498cd6e113a095c91adc2ffc2ffe34ca96adc23c43ec209f106a582d2c1416090b0635833ac106a0db50fba4e96e10023c5b0fae4c96e2d5e17390bac4f16e1656172b05058242c18160b1b053585c0417ba0d5506ca820d24f372d9b06b085e442fb61e5b0fe38e66a5b373b1b1f758fa6c73370bff10cd82d0c15fd219b9a25823727d370ab50fe38309c3cb60d5b0bed8241c198e1ec705b385e44172231011920833842c921e49068a835744e370c7310f54ec6e2cca0bff0bff82dfc2efe17b70b2782d7c1b7e382b11c88ffc43f8e0c27197585e441722358105078796c1ab61faf0b1f8241c16ce17f50b248c4041a2a0ae104e2832bc2e721759059585cac1416090b0605829ac73d72e9914c48c12a63d70d5d10f5c36b411393eeb85ff829fc5f96080b0fe38f2246d5532eb8fe38796c2fb624789675c7f1c184e1e5b06ad87b1c16ce310119204fdae59e6166497b5cba643c69376b846e82ff42ffa08030b8c87eec18f61e5b06ad8259c19ce083b05838371c62020b910b24879241a2a0d5d0b798a7a244d734ab11558eaac53561fc706138796c1ab617db048387b1c16ce0b9118808daac648216490f24834541aba0c7306b68b302535708dd05ff85cf44e421f830fef4daae13da0ded06ae4eaae17fe0aff0ba185f7a45570bff0586824343fbd34ab85ff85ffc2efe174305ef4c2ae180208dd19158370c62561f6311c88da02565717cb045585da418713d2b84aa8328c669208349295c5dac1c360e1d04ba4c4ae11ba0ab50bc185cf43f8e1e5b0f9387ca42e45322b9f658796c3f8e096718808ef2c70570bff0bff82dfc4e42177e9fe5c5cec2d112fcb85ff821fc4e420a7e9de5c2374689633cb86008237417fe0bc3057f82c343dc617a70bad828ec6d013ecb8bed8281c120e1ec705ff85ffc2fe20df106548e32c69970b430bbf4932e2de60cb29c65c21b4619528cb8b248a12a61970c011da582d043d2216490ff98345276971fe518a587a443c92095d06398d52e3e521f2492a5c2f443ee1394b8589832ca5297086d05694c52e16820c0090a5c5c4c19653e4b858d8326c14160c8b06358222c6095324b84ad8359a44971f2d0456836b41119344b8bc185cf248970cb31c25c7e742de5284b85a087a42609708010b808ba646f492f8b8b70827626f170bb106a449e2e11220e1105cc87ca43db1238b9ac58dc2a7b17094b0f85879aa6b1708dd1785834547e161fbb063d8796c1ab61fc70673820ec1b4e173d0f5187e4c2dc616f3066c879243d21288b850589c2261171f0b04a54822e15520a989f85c7ca415312f0b8f948b7ca6e170c01046e8c02c13420a99064c8b02c3cb61fc7067385cf416821ea30681887cc2de60d1506f8879243e4a1e9107038256c3fb52c0b85038241c1a2a0df10f924a02e19520a989805c2374156a1fbb043d831ec3cb6095b06ad87f1c114e0da719794b7ce160e0d5b063d82684153129f39da082c1a63e70e310b42487ce156a0d070b838256c16b608a705d38dd8a65e71f230b9e87a8c2dc52cf38bac82d642e7209989c79c7d7417fe0bdd064182c6c1416099a9bb9c59943eba08dd04e985ffc17d22fc30f7787e9449a628b30b818220c3e060bdd0b228314c77ba0b1b0f8d8226c193616d304e28282c16161f0b06458799c14960b2b05f585d2c18b60deb044585d6c18663023059d88acc57c60a250bee832bc3d1208b905118d4043ec21759040c8c98c716522b38b3285ffc12de0b8513a18e2ce6fea0a0e9459c5ffc76661e850422829144b7a16a105074ecce2ffe3633059085a8460460a0f06058222c14160c8b06358326c78063b7d14814d8ce100216650fae8274c2ffe3e651a118889418d60a6b05058242c1a96092b0f9582c6c10b6172b06198314c77ba09c50512832bc11720a230f448d4043ec2175906ac830a41052099905ee85c045aa20c69065185f8412ca0c389269c5ffc2c8a0c5313b18bd4c2d423be297a9c59942ffe2b530fc28ef8a56a7166504e985ffc4226342312328f994444a0c6b05358282c12161eeb058d8216c2fd60c331ac982d8c6a421fc704138309c3cb6095b06ad8241c19f60ae704bd834542de60a250657836643c9208b91f114d64e3eba17ff104982f741b2a38930657828941a2a0b0706ad8299c19a608130649822fc103a0acd19e44e24e2cca08b9061482c62412708dd0bff82ad416fa3dd90b9e87ebc3f8e17a30f2d8241c3e4e1ea7068a85b8c144a1f229089c7d7413a617ff0b818220c3e060bdd058d87c6c11360a0b058587c2c14960beb062d837ac18662be304b789d0c77c71e6d05074af8e11ba36e306698219c14ce1e5b06ad87f1c160e173d068a87a8c144a24e29b71c5ffc10260c93045f82654103a3fc305c6879543e1924e3855a8319c14ce095b06ad8229c1b4e37638f9185b8a4ec716650fae823742ffe17dd0f9e8210c3cda) (ReplayFast.packedGroup 6 0xb5b05d34f97e18920a650bb8832cc12760b3b06ad85d6c1b8e1e6704ae8917e17661ed29c2fc5d4412e1285f85a1821b47f3d205f85b085c227f3f08dd184f8219c14ce16670f2d8356c16b61fc705838371c1b4e0a7b054c83264453e095d055485cf41c061f29154fc5b8c3f6624e2914fc237412923941068a821cc2dc60e0313704c27e2da61ed31d0f829741292391f1a7787eec18f61e5b06ad8e504160e17b3068a4e47e3f8e0c270f2d8356c120e0b67068a85ecc19653a1f846e8d7bc3cb61fbb048387b1c3e4e1ea7054c8d3bc12ba097d061382ecc1ab60b670659829943ee60d150f948f21c2dc535ef855a87f1c12ce34ef043d831ec12b60d5b05638371c12ba0bb306598227414ca1f131c6e4d3be11ba0a9912b78326251df08dd0b1d834ec16761e5b05ad85d6c3f8e0a7b0f3382a64193216d30f69895be1a06097d0b9e4a5be11ba163b059d8796c2eb61fc70f3385cf43e261ed29937c382c2e16090b0f858206c1bd62f829c37c2924129217710b1d824ec16761e5b06ad85d6c72820b070f33834542f661ed29ad7c7b1c1b8e0bc714d7c796c1ab60b5b0fe38259c6d5f0a6705d3899c2755f166506c28e30a655f166505868dea467ee085d12278fcbc11ee3a8f06c28dbda7e5f08010478859943eba09d31dc7831ac14d61e6b04b58282c12161f0b06458302c1a96092b0f9582c6c10b6168b06e587dac12960e2b1811827c4669e08e504b287e14130a0af70f7b85e94519e170105ca82d84799e0bdd049483104161216d104ba87fdc10460c2306b6830cc3d3237491cd482a8c13c208389e67c328c18d21fd9070c820a43d3128cf8fae821a42fc20e190bec830e43d320ca3061482f72669f0801047885994749e0af712a7c5d243ce2097106a882d44161209090b808270479ed3a4f8400859943eba3ba51eec87ce4416e17009227ccbac1c22284f85c885f6c10760a3b0f2d8356c2eb638769dc7c20043eba08dd1ac48e62463ae17011f3285a846d1e0d9504ca82f74521e1ff69b47c7d74491e08dc9d47c7d7411ba08f71a078bcdc63ae230f1247c20d412aa0bdd0436821743e7a2ceb05ae85cf41b8e0a5306ad8ffb2461f1f5d046e83654132a0bdd05e78a43e16fa0d6d16758d4842e7a1f130f698219c14ce1e5b06ad8ec24581f0dc705ae4d03e11e20c6b0f358282c3e160c0b06a58252c5d3209f11c618dbda57ef1f310b804cfde1686379111708796c3f8e2be1063d829ec1ab60b5b06d38599c4ce136f7866789bde10da085d157bc794c16ba2dc11ff64f3de2cca1f5d068c8246411720b2906ca87af412e93f7784788274c3ffe0aed0b7687bb42de208d705868dea4101e2bb70635829ac1416090b06a5823ac16361f6b103b8a9de2fb6083b051d8796c1ab6175b0fe38e1de12ce0a670bd3899c240ef0b910bc8827841ac217751220829d2576f2f37139b8302c1c163e6505058242c2d42176b067585f3c5a220b910bc8827841ac2177506ea829d2456f08dd05818340c449534b7842e831b43d6217711ef082d72416f0b19049482f725e6f0b950650824d24e6f0801174c8a6242e01333786598254c7e4e224b0f5185b524a6f398918254e4de7cca093505ca8975a426f096b16a88322c15420e2b068c4e8de180216850642821e4542209250710832cc7e4e17a30b884c0de161609ea901bc23743ee60c030f314df5e11ba28d70f318300c449533d78400828041052304b1a7882c624baf080116a88e6242e0131d7840082c6c19360a0b0645831ac111617011cc4835545ed608f6966bcf8441a2934d7868a835744e360b5c946bc7dcc449530d785ff85ffc13fe1f170f3b85d3c3d3e16df053f82bfc2efe2ba7069f837c45f2e22ab14d587f7c59d61fc70613825b43cb60d5b0bed8241c3d8e0b6705c88c4042c921e49068a8357418e62cc097cbc30042fea1ff31f4b821942f4a17831ccd87f1c104e1e5b04ad87eec1b76297b0b8c4fa5e3eba0bff0bc18e66c3f8e082706138289c3cb6095b06ad82d6c2fb61fbb05fd8281c120e0d47066387b1c11760dbb067d8201c154e0ae704bd82d9c1bf61719068a89b6c2f52086f0b318a51c3d22296718f38be94702e0ae104aa8fa642d5d381784008300417fe0de905c0835042e8228c70b80832cc18160c730bd98282c690e0c6b055f82654106931e7860087d7417fe0ac10bf0835541bd20ae106a085d04518e16af06598308c18e617b305ee8d21c157e0995041a8f4ac18d60c9d0505835243d160e310b5885f043e42090e94b3c300417fe0b1b064d8282c19160c6b044589e9c15820d5506f4820d41a82174114638265419660abf063985ecc1ada0ccc93d3cff2410013ba79f2582f72574f0c0d1b434ce9e10021f5d05ff85ffc520e16c905a1827fc3e2e1e770b4f87a7c2dbe0c7f053f833fc15fe177f122382fd4181a22ab069f87a241be237271ccd4fc9e196639410b794dc9e180208dd0fe38209c184e0a270f2d8256c1ab60b5b0bed87eec17f60a0704838351c198e1ec7045d836ec19f60807055382b9c12f60b6706fd85c6462020803136d8598c528e1e9106b08e5ec1a2a0ae10600823c417fe16af0f8082e042e820d4106f48a31c196617b306398c31c690e0955055f826547a0e0835060e88bc2518f0a5d1a234c31e11e21f5d05ff85ecc18e609251a4382dbc157e0d2904ca82f747a0e1f1b060e8abc2528f08490508859243c920de9068a8d11c19660c7304928257410f20b5306424d11e18a616f29223c2374156a0df11bb585cf43f8e0c2716758796c1ab617db04838331c3d8e0b6705c88c4042c921e49068a8357418e60d6d044e4da1e733626878fe38c2046b012a878bd385d6c147635809e43c2ad410e61f229a43c2334199a0bcd1bc54a21e10ca09389843c28346b01208799608269c174e314104ad82d6c158e0bc718f582d727a0f08011650825d41aaa32750bb54a41e17fe3e0705a187c5a7c0f08dd05ff85ffc44d6279b05fa8e66c3f8e082706138289c3cb6)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x625184008c08c2e020b950b1a5b14618021fff055a9d6442c920865053285e9410ae0a5732b085e5cc7221e5b04dd87e1c148e1fc7065a837d44e422b710f7a8268c1b4e0d5b063d91084193163918f6387a9c1aba6de10fd982d0c1bc57591846e87ffc156a4a113e8885e5c2d4268910f2d87d6c3db60907066387b1c3e4e1ea7068a82d741aba09250512822743dc20a4d0f269924413460ba3065982d9c1ab60c270b9e836a419816491846e8278c3dc60bbd1e435a2463ffe0ab50fc38291c3f8e09670673832d4e5c2085734308295c96220925065982e8c12a63f26a588c3454160e170706ad82d6c6d5d7d11ac8883454120e17073a88c796c16b61fc704b382e9c40115911849282894ec221e5b0f9387a9cdbc20ba304f187b8c14863c86bb08c7f1c12ce27211c788369c1ab60c7b1405528463ffe79e10bcb97f843cb61fc704b389c8471e209a706d382e9c12b60d5b05ad8381c18f6170705e382a641a2a594106ae57f86156a1f5b05038241c198e1ec70f538345416ba0d5d0639822743e4a0a4d0f269b784174655e0b6f0c32cc56e275e198c482d9aabc31ee3066c82364198179e1855a82fa42d427ee138f0c796c120e0cc70f638d35afdc30c010fff82ad43f0e0a47065a9cb8410ae6861052b87c04176258e0b970c2c44a5c31fa306fa58b86df426761040582c341772085d22705d3862f462886aa70c35b4c9c335af05ae513866b5e086d05ae5638611ba09bb0b7d87fec10f21f0506428340c3dd15f61861d8b6c416b6170705e38b35acec30bff063f834fc181a0911062e91582e6c30ab505c88a2242fb637490f2d87e1c148e7561865a820b43de965618b509a1828ac308dd055a87fccc4c20b910bed87f6c18761e5b04ad82d6c3f0e0a47065382b1c2e0e0bc7065a82d741aba0df50f7a835b464c1626185ff837945b420cb904378d2dc121e54618b509a1841bde086d05d88e6a2d0c3363d2430c7f2c14560a0b0f858302c1a96094b19615be862cca0bff28d0834fc181a0911062e87fcc9b420de516d087e14130a090f06f7823b42d6239a8a6d0c599417fe5aa1134382e443f0a0d850717837bc9b822de0a8d0c599410160b0d05dc8dea4cd421f8523508cfdc1b9d66a18bfb91a8612222687142756a8617fe0d3f04878303471c152a185ff87ffc1aea17f52680831fc13ae1ff33250552868d820d48b250c21b4be4144a186548b7caf143096705b38796c1ab61fbb061388782c1430d150f2d8241afe430c6d048757c86d582085d339053c8611ba17bd05de829cace43166505ff9d704f0421ee504328312414ca17a50437837bce8420e2f159f826143e721fa90487884dc2ee239370b1d878ec127630230f2d8256c1ab60c0b0b7d8259c2ff60dc70505831e41966095d0fe58247417660a19055f85f24132a1ef917f882dbae8431e4318558c35c674d44218690837a2f0430bff2fe08243c567e0e2f0f218c2ac3c863e9719d357f063d626fc18bb8858ec12761e5b06ad87cec194e096706738dd7c1a920cb307089770410a63f26aee0c237417fa1662a6e0c790c733575c185ff837945b422b3f04879c704d3831e5b0b1d89fd2e3831f3b3760547062ee20d49049d82a441ab62c0eb760cd2dc3d620a9106a455b063f8e0a7b10f051b0614220e11115b837a2d5830c0105ff92604121e2b3f16d0838bcdf024b410b2482994de820cb329c09e3062da61ed305d9825743d8e0dc70f2d8356c3f8e0c7b1a775bd0612ce0b670f2d8356c3f760867061385b4c69de1ed2a5a0d250418ce0a670b338256c1ab60b5b070382c1c1b8e0a7b068a825741532594186399a5061952354aa4a0c2374156a16d30f6995a0484821e5b0fe38259c69de0cb3043d831ec3f26095b06ad85cf4158e0dc70f898cd6a848308dd0bed87eec16f60a07048387c9c45c20a991a77834546296097d067c8309c3e4a1e9106ad825ec7c756f818f2482974129273810b6987b4cab02391f1ca08f9c469dd7381860094e0614ce166706ad82d6c10760a7b0f4882d04153155818b6987b4c723e17b31a778a7cc1a294981842e90a04950216d30f6989dfc52fe1e5b04b389fa4ad030bb30bd9825741a2a17c70bad87c1a950308670f2d8259c7cbe32bea140c2ffc16722da1065c821bc8002166505ff85b4c3da60813358082ecc2e260b1304ae82dbc157e0dc705c2826541ab6093b0fb88254478220b8112eb5ac06a6021e5b04b389fa2a6030ab50b1d8331c3d8e1f711e3f825729a031fff055a8202c6bfe2da105dc8235c10da2b3f04cb8dffc10ba5a010f2d858ec198e1ec7043387dc412ba1ed305d98f1fab4030ab50fe38259cd0020cb31fc18319c14ce1e6704ad8356c2eb60ac706e382cec12ba2fc90fb85a00611ba40013800c7b4c5e9a0d130b9e500063cce175b059d89fd26fff0ce31a9087f1c3cb6163b0f6385dc414920b5c9affc7ffc156a3f7719578a17c2f2e086d159f8265c5efe35210fe38796c2c760907066387b1c2ee21f7105248312412ba3b3f068a4bdfe70de237f13bfc31247cbe177112708259a46ff2c7f14bf8796c3ff61fc704b38d0fa52ff0ab50b1d8241c198e1ec7043387dc41a2a095d0f6985ecc78ff0d4d044e4b1fe156a2bbf0f2d8241c198e1ec704338345412ba1ed30bd987c4c11392bbf846e82ad43f8e0967195f87b4c1a261f13063e832cc53da09a705d38256c16b60ac705e38cd6a657f0ab506338299c3cce095b06ad85d6c158e0b0706e382cec1a2a095d0fb88ecfe18e62fc8959fc200411e216650b5087e147cca25370635829ac3cd6096b05058242c3e160c8b06a58372c3ed6094b07158953c13e1343f84788599411ba1fff0b9e8e37c132e16a10fc28f9944a6e0c6b0535879ac12d60a0b048587c2c19160d4b058d8372c3ed6094b0715827c4755e334f0ba48295c10ca1e7105748594c63e538df9f2f8cdf41966335f1fafc299c1ab6375f85838371c1a2a0c7304ae4cd7e11ba16d30f698300c2f660db3068a85b8c2e0e) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5e69129b831ac3cd6096b050587c2c19160d4b058d8252c1c5632c31d2782cbc1a5e16450f29821b4174a3bdcaf34d19a419ed6e699bba8308c6a1976698f44837c4e4e166698ba48eb828cd30c6d17745e9a66b5e086d0bae5a9a62e96345d3934c352c2e960a0b058587f2c3e363a4eb634c599416920b310f38551a61496094b050587c2c18160b1b05158e93ae0d34b292b54541a611ba08ed05ae87b1c138e0dc705e38796c12b60d5b05ad87f1c194e096704538299c7fda0ba71a9087b4cf3520ae3101b8300c1746173d22d4c344c196579a9846e82ad4524169a985ff87ffc3d421ed704eb8217485517ea985ff87ffc101609d70f508243aad534ca9042e830043d620c6d05ae8371c1ab61641049d82dc2855308ed32705f2a61802163b3654c590416e14ca985ff87ffc1c1e090f04cb85fdc2fea09a1047b93ca4815226f70f7b502a68e520af70708821748de14f29843285e9415ee1ef72394c59943e721fa9109b8e4da96531fff0bd8953c49b9261c90f428205413ca61290bab9e4a410ba086d3d785e4a61c220daf04d08373ccac216450577584a617fe1fff062e9d8a415fe4b490f6b5d8a617fe1fff35148244413ae5fd13ee85a8a618020ab53de4900a4148268290f2d87cec3f0e0a4706a4832d43dea082d3d789d224fba16829866d85f6c1b2216613014c2fa4fba14029860082ffc3ffe0ab504eb9ebc414820d9125f885f6af7930c01055a8208414420d49045d82aec12b60b5b04238791c48e14dc9860082ffc3ffe091518808202c12ce09d7069f8796c12225df0b0e4dbfc410ba0c010b3287ffcce920de50bf28b68417720ab906dc87e1410ae6561052b9f324b91255f0be64c3004156a1fc104248598419b60adb0b6d8796c12b60d5b2c7085fec158e0dc70b20879042ff20b5d06ae82ecc2c9a089cb3a4c7ffcd61273490f6b824fc9693091122045cd26180216650fff97a243f82084920248244416220857312485e5c2cc21f8532b08336c15b616db052b8796c12b60d5b04b396384114e0b0706e38369c1a2a0d5d06398289419660ba3324858926eba20b5d06ae931243cb66048a624c2ad43f8e096713908e3c4134e0ba704ad82d6c158e17072f8458126156a4088a024c7ffc156a17570708836bce3c20c010b328321c128e174704b38339c13420dcf0b20879043f0a6561057796384fd120cb30492834541a0e1f0704ad85d6c2ff617c70bfc82ecc1ab97e8985198ccdabd130c010fff96a242eae7af10520836441b5a5f60ad44c30042cca1fff2c449efc42f2e1f853a44972263cb60cdb0f8085982e9131fff2af8980c414ae6861042b56226eba20b5d06ae82ad4de121e5b2044c241c198e5f09938d83452de130ab50f9d87e1c148e0ce7370483524196a2de8b584c59943ffe0ab50b248219414ca17a522049e0242eae0a57042b83614cac217973ae883574dc121e5b066387a9ca9c20b4311d882272dc130c01046e82ad43f0e0a470fe38259c196a272106598790412820df51c7882ecc3f6609a304d385cf412b6092706be510269012093ebc04c300414822a7706c85202611ba0bc30be18cb041bea1ea70f2d8291adfe30bff0fff8275c1a7e0c5d0488997c2f7e30ab53d789f7c497e31e5b0f9d87e1c148e756106a45f7c618025df18bed933c2dbe30b5b057d537c614160b1b05ee557c63e76378ab2f8c599417fe61f106f28b68419721f852a30821bac3e3166505ff96bc41bde0d8523788219410de656125b851bc695e20c00bd78d4bc418015af1860085e9495e35cf106b694bc616ba0bc705ad830ec99e15cf1860097d8499e30a4106c85d3c614ce1ed2aa78c23c42cca0bff0fff85fd47cca7c311cf5831ac3cd60a0b0f858352c129609f11d5785d24fae21e850ff99cdc413ae4b7184d0838bae6e3437104d0828bc6ded43718fff915c2fae31fff04b882d443fe651712cb89b9c48ae31ed7137b8295ab2e349710b228333a92e30c450f22829baa2e30bff0fff8275c1c5e17453738c2ffc13420a2f1b7b838bacce30bff05b7837bc157e1e5306498a52ae4e30bff0fff82ad4c8e20aff049987b5c10160b0d05dc8821ac8e365d10f4282054142a09e52ad8976c4af625fb13e1885d14a7615fb185ff900c4161a1f45048755ec617fe1fff35d88275c101a1756b5d8c2ffc161a0c0d069f54ec617fe1fff0bcb82c341c5d5db185ff87ffc18fe0b0d046b556c610ba1fff221894ac411ae0c3f0bfa859142e8a1f450b7785f3c101e16a11f32894dc12d6086d06458dd2473520e2b07088d8f4175d52b1b858962c4b862174505ff9fcc41c5d4cb1860585c2c14161f0b05f5837ac4fb958b18fff9f0c4c2621756b858c2ffc3e8a403104879fcc610da0b5d1ba48b3ac73521ec705e38d48414220e110f2d82d6c190e09470ba38329c174e24491beb8278a9a6308f10b328302c1a160a0b05858292c2e9609f10ba482d4414e1613185ff9f0c41a7e16450577995841b5e0e1105c885f6c14761e5b0bad87f1c12ce17a71a908ea6413c57c318bfa8acfab8631fff0bab85fd42e8a1797159f900c288630bff0fff90f4411ae09d73ee897f4480616031855a9cf4280631fff0fa28265abfa31fff3be88591414ad77d18fff82ad4cac20857043682d743d8e1e5b39e8c7e1c148e0cb5397050f4612227360bee8c7ffc2e8a1796b6e8c31046892164abae8c7b1cea220bc6b2e8c2ffc3ffe52a131708235c13ae1757040583174101a46d10b3287ffc696e099706c29b94414ad46d18400823c42cca1fff055a9294416722da1055c87ae410ae1f971a5b8265c2d420b8116a8965442e023ba50fe5820ac14560a0b048587c2c1a96172b04a5827c43f8a1f610ba4879c412e20dc104a8858d43c6a086d0f4a82ed416ba175904e385f2412b608db04ed87b84198159518fae8302c11160a0b064587f2c19363dd91c4982f72dca3086d157b5394610021f5d060582c6c65921700bd28c23442ec208291644529463ffe6c512928cd2dc132d) (ReplayFast.packedGroup 6 0x17d30f7f8375cb68a69c5050587f2c5d8a176f06a28d6bc10da5af8b4e2c200418160d4b0b8090314998a0d1917628ee942f520a690bb7831bc17de08450fd183444174a0d39047d8796c120e1f270f539b316c9220d14a662c28ac1c561f0b06458252c12d632c30b1a82fbc132a16453e3c85afa818b08010478859941b820bc1068c828ac3e16094b2a1c91112b68b0b9504149e944163216bf0fe5828ac14161f0b06058352c129632c305f785914f8f179458fae8274c8f0a1edd04ee82f4c2fa60d770f7f82cfc2fea46451ac48cf5c49920c6aa322c200411e216652c22878d418d61e6b04b58282c3e160c8b06058352c12960e2b38ac85c02888b09f10ba4879c2b08b080106aa85c0418160a0b0fe5831ac5d8a09350bb7826541a8a16bf042e953828f0b08010fae9b7e4b90a5a850fe5820ac14560e2b05058242c3e160c8b06058212c2e56094b04b59ea142fea70e9049a8d6242d9209c904ca9da143cb208750b2c5da162cca1f6506e287f14a9f17a8586c79ffe2b50b08010fae8346416322ec51c4987b2410524d04ae42c200411e216650fae82c542e2a1f150bf78597c3f3e16350bfa831ac14d61e6b05058242c3e160d4b047587dac1296530504f887d842e920a750584825c2a60b08f10b3282d243ce2098905c485dd29a0b08010b3287d7413a67ff90bfa9cba463ae0ac30b6187b0c13861fd306e99e0141782170106058342c14160b0b0fc58292c16560c6b070d85d2c126a0995260287d84fcb22440a602c59942ffe4ff906ac87f141c3978058400878d418d60a0b0605823ac2e0216c10fba5ffe6143e1e3f061f928629ff308010fae8274c13fa0bc10b809396418160bdd050582b0c3d861e3f0bb585fd42ce96df98400823c43eba0d0105808214418a20877055b859c42fea0a4b04a58282c3e160b1b0515879ac1a3238930f1a827f417b97af98f2a878d2b5f30c5d05ae5abe62cca082b05158242c3e16084b0b958252c1ab21f6506e2953e613a20970b27cd6164dab268f905c0945e2d1f308010b3282c6c2e361f1b272c8282c12160b0b04508292c3f960b2b06d5834ac1a323ba505e082704133216350f1a82654176a17b506ac87d943ce251b92cbc990e49431597985ff87ffc189e095f3acc545e617fe5c7906768313c1a3e095f0bdf831fc187e6679843685e7416ba1ec705e38796c16b61fc704b382e9cf5b17c79862e95382b8f30c0123dc94964c0f20b21343c8320410da575936dc5a1e63ffe09970bfb821b4f37160798fae824d43c6a0d9505ee9394413fa0a0b0fe5834628f7371b9059085a8410da57592edc8303c3eee0df70beb9d9a2bb73743936dcd3664cb714db99ee4828641c2622c8b2dcd3d6483b27668bcdcc96a4178e0b5b061d8d602e37341b9250c546e611da0d6d0ffb506e610026ad90fe5828ac14161f0b06058352c1356094b0b8082b0410da08010478859943eba64390bd89aba4a87209f1070485d243ce2097107188370412a2175105a8858d43d2a0d9505ee82df4e8725738bb9cd2ca4e4e157398600823742f3a0b5d0f638271c1b8e0bc70be38796c12b60d5b05ad85d6c2e8e1fc704b382d1c2db60c3b05d387c1cf87252393f1c832542d2a0d2cbf1cd38e4987216613938538e6180208dd05ff879442cee097704db87d342e7a17bd1c78548e62cde2b69042287dbaf87309ed05f685d343e7d4c39a5948d602e8730c810600550e65fd21664b21cc3004aeb2179d05ae87b1c178e1e5b05ad8291c2e8e1fc704b3830ec174e67d9064096762cfb30c010b32823743ffe0c95054a85a541aae0df70f7a824b41a5a7359068885a4c1c620a6904d79e766194a0d04acecc2ffcc3b20c0f07079eb64121d61d9a76c9076617fe1fff053f8bba419ad4ed985ff87ffcb5b21ed704eb9eb666a4238f0ad6cc7a846b016ad98400823c42cca1f5d1c498346417ba0c6904fe879a42c6a170105da85ed418160d0b050582c2c1656174b0695826641ab21fc537acc7a2413e14f598fff99a643d2d575985ff87ffc2d1e081f0f4f8795c5dd209f6b9acc300411ba0c950b4a833bc13620d2cb6acc20043eba0c6b04b58282c19160c0b058d838ac604644e8b8acc346413821e7120acc2d24bcb17e5984e88dc62bcb3174904f85b9663f8a0d58a72cc200416360c9b05058322c3f96088b181185c0410520b18a92cc20043eba16a1049a878d41b2a4e51050587f2c1a3209fd05e08ee9ab0b30bff0fff9cba4164216a105508c08c18160d0b050582c2c3f960b2b06959f66418da0c0f04fb8383c121e09970fbb837dcb5317d9986009366419024598a6ccc2a0418017599863f8235c5dd2080ea2ccc7ffcd332403129285a66617fe669920cc829fc5dd20c0ea0ccc2ffc9d321e9f13d28243a9d332ee904fb8383cb531669985ff825dc5dd217d6ad4cc21b45dd252991ad7896a2a53316650b22835143dee16f70fe48371414321fa911648266418461e58ac4cc200411e216650fae82ffc2ffe1fff37f4928642e5e1f0f065787e5c2d5e1eaf0f9782b241772080b0bfa8f994e1d20c6b0f35825ac14161f0b06458352c179608eb058d8252c1c563a4f2f348cb0cf8620b490f38825c412620b8904c485c043f0209190fb4827f415fa08f4a50cc599417fe17ff0fff822e4e5d20a170b5b82e3c10be173f051f8387c2c7e093f0bab834fc15920bb9040598fa417ca5ee8aff4d33c417216fe98b3285ffcf7d208b9397495ec42c7d7be985ff85ffc3ffe0caf0fcb82c342d5d63e9bfb48599417fe17ff0fff822e4e5d20b8f042f85cfc147e0e1f0b1f824fc2eae0d3f25749aba4edd20aeeaf74c7a241be2706931705dba62c8a46e93374c5e941a2946e9848382c1c535e1706b574d218454794ae9a33485fdae5d308010fae85fd47cca70e90635825ac14160c8b058d838ac89d33893068c82c6417ba082913605c3a610022d991ac485c0281d31e531dee5fda617fe17ff0fff85cbc3e1e0caf0fcb85abc3d5e1f2f055785fd47cca))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x170d05059d3d41496081b15708242c16965f54b286c36b42eba0b5d048e8d6a2d21b1f5d0f818220c17b9510d840082c6c3e360c9b050582c2c19160a4b0ba58222cbeaa5e94bd06c7b1cf8aa0dc6b506c5fd47cca17f5129b9f0c43cd6308b2a1c57036981a480cb606c590419994c0d840082c6c89ea0a0b06e0831ac2c69580d854482272d01b1fc723fa520361636171b064d8282c12160c8b0fe5831ac10d6088b1eec87d54c4a147f584b38e3c2f7eb0cb33af085cf2d7eb0b81193a52fd616361f1b050582c2c1496174b2faa99552dbeb3aaf286a537d6183a1708bafac7d743dd61feb058d82f742e1a74f4b4fac7d8493eb16650ba485d448de961f5846e85f6c14761e5b0bad9cbd29deb0801047885d843ec23300a37ac307412e217090b258242c159572f58fe38259c2f4e2188a17ad7d5412e17cf5841485d842cb16cf58f75963d413d574f58fae87df411fa09cca27ac2c6c3e3658f5850582c2c1496174b2faa879c2c1eb08f10fae8274c17fe17ff0fff979d4151a0d8d0f46859c41496164b0f258282c12160b0b06a5835ac3fd60b1b042d87dac2dd609f105ee87df411fa0dcd0b4e87a743fea08b5061987acc18e95e758400859943eba09d305ff85ffc3ffe5eb50f38859c4d8d20ae505b287d9419ca5f550668823442d1a098d06a582d2c2e961f4b04658282c12160b0b0f858322c13961fcb0bb582bac1336165b04c585e2c1156081b068587c6c16d60a5b0b8082f742eaa1f7d0bbe833f41b9a17c10b418306416527eb5061982a743fea08b50608831d410b21fd8bf5ac288c13655eb58400823c43eba09d305258592c1416090b060587a2c1a961feb058d8216c2fd609f105ee87df419fa08fd06e685e243d3a17c1061985c04103a08d10bca82132c16b0801047887d7413a64fd50fbe984d41496164b05058242c18160d4b0b6587fac1636085b0bf597d5413e20bdd065e822f4171a4f55040e85c041866177305b987e243d8216ccb09ac20042cca1f5d04e982ffc3ce21671067297d5411a20d4b05a585d2c11960a0b048582c2c19161fcb05f58266c10360d0b0f8d8296c2e020bdd065e82af4117a0b8d040e830cc16e616cd054182f0418314fd58400859943eba0bff20ea879c42ce20ce52faa823441a960b4b0ba58282c12160b0b0fe58266c10360d0b0f8d827342e0208fd05e082f74157a0c1905415075611e21f5d04e98292c2c960a0b04858352c3fd60b1b042d85fac13e209cd0f66823f43d3a0bdd0619832f4117a081d05c6553561b4264d59c84896a289ab08611ff85e35611e25f5504b8879c416a250d58698827c2c1ab2cf12faa503562e620a69048257d5611e241590b3253d5611a21f8d0bf58242c2c9646952daac23c42cca08d104b887e341692288b05f55f5562e8a09a119fb5b55610020c0b06a585c04caab08f12a1c825c416a209f0b4aac2e442fb60c3b0f2d82d6c12ce0bc71880896a2dcab1e55272ac22c42d9a169d2698599562cca173915955e9561bc60da70bd38356c2eb60c7b051d8268459c17c558f2d8356c3f8e0c7b04d08af82a8ab0bff0fff82f9c161a0896ac2ac5ffc3ffe0ad70fd787bbc11d20ba50b4287fec3cb61fbb04d083262af2b0c01046e8372417921f18adcac59942ffe168b0b9587dac12360c411fb59365412e96d958bff894aa9b2b08d1041283872ab2b0d5136e891a528b2b1e99051c5e6562cca0b1b0f8d8282c16160a4b0ba5825c416923640af4ac25c4dd2b08d10b8053a561802272110f0879043e314695b33485992f52b08010fae8352c2e960a0b058587f2c1a161f1b068c8e24cbe294c9585c887eb468815495b634827c2c92b0d450b22829baf12b08010fae8292c12960a0b0f858302c16360a2b227457c564d820bdcb78ac7eb465314f158f6a9cc54da2a0db704278247c3cbe1fbf0f3f993e2e62b08c5059b8323c3fde0c9f06cf993e2da2b0801047887d74f28a0d75260a83404160208510628821dc18ee0d770b388292c12960a0b0f8582c6c14561e6b068c8bb1471261e3705ee859a413fa09370b1a82114132a7c790f5b5305610021f5d2ab282c542e2a1f1506ee85fbc2cbe1f5f046f8277c12020add0b1a831ac14d6166b0f35825ac1416090b058587c2c19160d4b05e5824ac3e560d9b042d85cac3ed617ab04a5838ac1a320b191762879bcddca1f99042c826643cea363d0ff693592ddcb08f10b3282ffcb9ca5b650fb08316413e20b493072879c42d460989069883624f6c95ce584788599413a60a23052c830ccc1ca09f10ba4825c42ea20c5f06a29f1e2c1cb08f10b328274c16920da50f3885b941a62098904b99ed9610721f68adb2c23c42cca0d590f3a87d943f8a1fed0f38827c41a624d65847782114f4d155658400823c43eba5bc52c3285b241392088f0fc7838042dba0b190fe5820ac14560e2b05058242c3e160c8b06a587eac2e56094b04b59919413e26c690faa878d42c6a0bb50bda82562c8cb16650fb087f142cb15865847887d7413a65a252dd29ce942ec20829058c820ac1216172b04ac8596415860cc5327c56e9613a6083305df993e2e74b080104788274c854a0cc50f8f82bc43de26d59292c95a942c6a0d9504ca82ed42f6a7e25357c8282c1a320c0b06a582c6c2e021e6917c055a96f54a0d191c4998892f54b1fcb04158282c12164e510b958308c4e8142a5840087d7413a664f9066182b0c19ba60a53112834643f960a0b06058352c818a1700b052c2004fc4a0a0b06058352c2e026d2504a587c2c14561e6b068c8bb142c6a0a6906b78265413de08453e3c832fada4b0801047885994a87209f10fb087f142e920d590f3885cac1382090b041583462fc4b1f8b052582cac18d61e350b1a85ed4132a768506ac5689611e21f5d04e982b14138664f8b112c200411e216650fae8274c13fa0bc1272c85c0417ba238106058382c1a160ac304e18282c12160b0b052582cac10d6174b0faa9b1a413e21f61372c56f163eba09d30fff8277417a6) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x27e8b4dec2374120616d4b8dec274c2ffe3a5d065982acc18660aa3320e832b43d5a41dcb35ec216c18b60a0b058587f2c1a161f1b295eda434749d62bd8400830042cca1f5d04e985ffc999a2a8718a085e4417220caf0b1f85d0416820e110b248212411721faf27ee82a8c1946493d229e8e97419660ab306198216c18b60a0b058587f2c1a161f1b0b8082f742e4208690614830628a7b08dd0fe68240c3e6a16d4a49ec200413a617ff059a82f7c2d4217f5301e9f0c4d21a0883058d87c6c11360c9b227a8282c16161f0b06458292c17d6174b062d837ac11162743061985c046586096f1b71837043dde1e532e56580f611ba17ff065687ab4e7ba1f2ca7eec23742ffe4ddd059a9297417be16a122ce87ab4e7bb08bf04298294c1966173d071182c4c1af94dddba96823742ffe0bdf0b6a85a841206459d1d2e832b43d5a0cb320eec22fc162608d2af6ec5ffca1b96edd8b3285ffc89b976dd8b3285ffc1146425d0f538369c2f4e1e5b06ad85d6c190e1747065385e1c14ce0a3b05c087a2491ba44dd8f4287e14b8da37a90507523762ffe60dd286ecc7a4141d60dd86008599411ba17ff0bd89157416420da1052082f7c1b2209e10488838443c9208490b1f87ebc406e17f50f9c99074195a1f2d32aec280c2da9455d86008599411ba17ff26668aa1c6282179105c8832bc2c7e174107088212411721faf101b929741406752d0b6a529762ffe1f2d059a832b49b39425d8b3285ffc1bc6576d3f8e9333417020caf045c942742f621f85204e858fc3d12419d05c885f6c3fb6083b0f2d8256c1ab61fc706538259c114e0a671d4c9e6a43f5e2037046985ffc195a0a6d26cec2f7c2d42459caacec2fe4d85a17f8a2cec20042ffe0bdf0bfa91e14c83a690d0bf08b502833b08dd0bff827841c221e49042487ebcd53a20370fb98300cb4396a9db14e8796c128e1747388e58a76180217ff0bed8361c3e4e08670bc89e6a42e820b3505ef85a842fea641d06568234aa13b17ff13d28283a813b604d18435fc762ffe0b212e369d1b4180216650bff97db42c7e1e892ef6827843e220e110f24821243f5e1f3906d08790417be17f5208e8796c128e17470653880dce23b1f2d045685eb41119411d846e82dec3e4e0867320e832b4a43a08530529880dcb43b0aa704ad8209c1ace3d20a90ec5b4c3e5a08d305f287d1cf352095b056c879ec1731641d847885ffc567e690d058d85c6c3e360a0b048582c2c149608ab0ba589d0caa5a5f5504f8825bc3dde649504b883424121249f50f298334c192608beaef6c36842ffe0bdf0bfa8200418020b810520825042c820d910bed87f6c107661f50f2d8256c1ab61f3b0fe38329c12ce0b4705638229c14ce3a993cd4880dcc9da0cb30fd99fdb4567e690d04418f504e95964ed855a828cc19e60af30f8e835241c627f6d159f913d4d2197f6d8bff90ab2bedb0c0130268290412220d90abb6c300411ba17ff0b2a8280c3d12546d0f508283cbada604d057a933c2badb17ff0b1f83684180208dd0bff82ad417be16d50bfa8321c150e16870f2d8256c1ab60d4706638219c104e0d670b5385cf47532203704a0859043e7a0c7d0711972b43e3a42acae36c59942ffe1f853a36c7a84141d546da66685ffc3d1268ad05ef901b41722668d0bed8af042da9406d8600823742ffe0ab5057a838442c9208490b1f85b542fea0c87054385a1c3d0e09870f2d8256c1ab60b5b0bad85f6c17f60a0704838351c198e1f2704338fa043df6082706b385a9c180e17bb0bc89e6a42e7a20370ba0835043e7a0e23329687c74d95a5cad2156c32b43d5a39e8ae56dd2b4567d6cad8bff87d14141d74ad8bff87c0c7f8608d304ca85eb4117d68ad8600823548a5a532d0bc882e442e820e110f2482124e65a1e5b04a385d1c194e088d101b829b41659732d86c39d4b2a65b17db041d8796c1ab61fc70bc39d334ea5b0a6d0f9a554b655121664b296cd3441a29452d8fca8300411ba0ab505d683354899a1f3506c382e1c2f0e1e5b04ad8356c3f8e0b470563820ec1b4e173d0bc88378c18fa0e2306a087c7419995c2d8ba085e42d85b0845063c530b62cca1fc906e285de2c85b08f30659510b610021f5d0614820a45381482d8bff82dfc65820ac905d385e9c16b6175b05e3828ec992957cd8600823742ffe1fff0ba193b34127a0dc3061e82dfc3dae32c10564829843d4e0da70bd39e9543cb60d5b0bad8311413760c7b051d8cf2c11320b910710838441bd14ecdab6685fc4a59956cd8bff87ffc149e0dbf066b82b2414c2714d1b5554b362ffe1fff24668793c15ae1f493eaa53336c3ea2080ba66c237419aa08550b9e5133619c21f950bc88a4a43e6948cd8600823743ffe5b4d06e482f24172e0ac905308226418f60d5b041d8371c99295b4d846487e84e29a4d4cb9a6c25b42eba27a905ae50d36100208f105a887d4466014d4d8fd6896a2ea9b0de3194c8278aca9b08010605826ac60121700b4a6c7d442e01494d974482372e29b1ec706e382f1c3cb60d5b05ad87f1c2f0e0ba706f19bc5413c5464d850582c2c1496174b3c6a5293612da175d1c4482d72c49b1e713d868afdaf89b0801058d87c6c193644f5050582c2c19161f31052585d2c11167b0d0b8054136126209f0b026c5f6c14761e5b0bad85e9cd0194f8d8b5587aac1416090b06a58592c85e95b8d86008798412c20d90b9c6c7a9c1b4e1e5b06ad8259c14ce245f0659536362cca1fc534fa556362cca0b1b0f8d8326cbd1a0a0b05858322c2e920a4b0ba58222cee195e8d847887c6c89ea0b0b05988cbc2cd1b2a87264682e42f51b66790bab56a362ec20c41054585a2c1416090b06a58592cf6195c8d85058292cd8d14c8d8bed8796cd019548d8ba58c0dc3e19448db33c85adaf11b1e8906f89dce2d11b0bff0bff87ffc2efe0bb9056b5023617fe1fff05f382ee4112d4f0d868894b82ee1b08013d868ab842e01470d84d08e022f61b08f1234a95252d61b0d9504ca8e3ccebea) (ReplayFast.packedGroup 6 0x7593069f85f841aaa17c1043885cc487066670bac9c5e74e32555938b3282ffc8d8616d306f785a4c2e6279d8b8c9c2374ed2617dd0bde82b4c122208530531837d2ed2708dd1f54890f2cd2708010478859942e024e5905ca85d8410523a4f0fe5820ac1416090b0655826ac2d160c410438835443ea209f1333885ee43d4a1fa906025024e17fe771304a785d3c119e7b12bb89d6c4cd42557138bfa9ebe2ce271665045c9b562f627086d2b0956c4e10da5312b589c302cb91a4002b989c34945f155313af099f44cac254313aff483002fa2708dd0bf187f8c10ba0b5d0f638796c2e8e0b2d1ba482124f5e14913840085fd4d41a22dcb089c299c82270d5b06e3896a2bc2732c13709c2e9c16b60bc712d45584ee68666139a909184e3f8e1e5b0f63896a2d42708dd05ff827fc1bfe1e770b4f85b7c18fe0cff057f821b48ac617033c4687ab4157e25a90f638371c178e1e5b06ad82d6c12ce0ce70b938299c18760b8139719d78c1bde16450f2982b4c2f7a0b130461832cc17fa6de38fce87e942de575e38b3282ffc2e6243a3053485abc11722a3d3d4a9e2543f965f550505831c4195609ab257182dbc2f720d450649824142d260ad2a571c7f24d44572e3840082ffc2e020c0b0b858222c14161f0b064587f2c2d560aab064d9038c6c7a086f042e83844f5e26954a071c599417fe0def0fdc92d8c2c8a1e53058c999c415a617650409825e296c71f5d046e82ffc1bde16450f29999c415a60e290bde82f7416fa08c2a2b1de98cd2c66aa2acb1c2d84ab29696385ff87ab4157e25a906e38356c14ce46c328be837bc16de45c33331c28a41c5222c8bd31c200417fe52a3355187ab4157e25a906e382f1c1ab60b5b0533830ec8d86517d06f782dbc3f920a290b579a68c8746170127618302c1a160a0b05858292c3f96174b1b1e97d5410de0c710718821741c2208651cd450e8e17fe173105708364413c209110708834fc10de2a5d1e508d8f2d3470801348682c6c3e360c9b050582c2c19160a4b0ba58222cbeaa17010b989708c16a20c70b551de234c646690cb951d7d54e70552a385ff9f28cde460abebe51c59943d5a7f23060c8246419ca690d058d87c6c19360a0b05858322c1496174b04459ce0afe471fcb306a95e0ade470bff309198c8cd21a09190fe5828ac14161f0b06058352c12967922b191c2ffc16361f1b064d8282c16160c8b052585d2c1116792392d48cb0c1b8e0def06ad8299c8d85612385ff896a41b8e0d5b0533945f48d860b6f06f79a88cf78617d532115a88e11e20b512e11824643f960a0b06a59bd62b84708f1348687c6c1616174b37ac5908e100208f13de19a43416361f1b064d9980c14160b0b064585cc41a620a8b0ba58222c2e022b4904f85ef0e100208f1048c87f2c14560a0b0f858302c1a96094b2faa9d7f418e20cf10b988ed228b870a69040099b0c9d866bf538e1c599414961fcb0b5582c6419ca17653b6153b0e3d12434cbb61c31c4100a1e78b361c220c481946c38b228794c2da55ac384788599418d60a6b0f35825ac1416090b0f858322c1a960cab058d87aac12960e2b2faa9a434163209190bb29fd0c16a26f58bfa1c79e418e208050fdc53d0e2fea1e55061a55d0e132a0b8cb3a1c31b4132d47438fff830c418ae1e893cfe52d0e12820c00b9a1c21b4ec855343852485dc2c6871e5b1de650d0e3e3644f505859b80ada870801058d87c6c19360a0b05858322c3f960b2b06958222c18321fa9053482664f9ea1700b721c2ec4746d4e438b2083002ec8708c934815590e3d8e0dc705e38796c1ab60b5b0fe385e1c174e754cb121c96a43d8e0dc70f2d8356c3f8e17870b9a9d3343e69444384a287dc2f087166504e9836943d4a0c3304cc8288c3cb140438fb0828742e115f838b3282a941c094f838b3287f142e1157838fe5828ac14161f0b06058352c1296738384b885d4497f963838511830ca87071665176287f241b8a1fcb1f9c820aaab07166504e9879942f8a1f8904ce830ca93073be906385c60e2cca5f553afe82f149be97e83851483102bd070ab506f18278c3f664303044e9800c12cd7a838b3285a842fea4b033f81826dc91060d372c41913d4d21a3e65159f894dc16921e6b1845879c2b1070d310b9892df2910716450f298d6bc7fda3ff532865fc0e132a47030f818220cd21a3fc306aa944328e073e65159f824d47b167bfca581df134ba061e553486878d28607175d17a082d72ba070c6b0f358282c3e160c0b06a58252cbeaa4dfcac81c7f2412f16903b33c8217416ba510385e382d6c174e0de329018278adc07174b397e5380e18020a410f2083762cc070b1b0f8d8282c16160a4b0ba597d5418e152038f639f00c3cb65f7cbe01c7b1c138e0dc70f2d8256c1ab61fc706538259c114e0a671d4c9e6a4406e08d2b001c796c198d400384788302c1a160a0b05858292c2e965f551c2f827c2f7fb08010b3282d2487f94bfd8400823c4beaa09f121fec25c4a8726e94aefec5e8c1b467bf4a6fed8934100175fd847897d5413e20d3106385e7f611e216650fe4837145d8a37750fe5820acb2a2726905058242c13e2092b0b9587d847ed57afd840092fd4d2996afd953b8d6bc588172fd847893634a09a510ca17ec2ffc2ffe1fff06bf82dfc2efe1f7f048b8345c2f6e1fb70b2782c7c16be09bf056b87d24fefb0df127be57df63f8e096724be53df62ffe7b7d3eaa820bacefb17ff2be682f7af6fb0c0105f487c04acf94b7dbe189a4341636171b0f8d8326c89ea0a0b048582c2c19160a4b062585d2c111632c30558525f61bc6494d04f1545f61a8a0c930f69505f6100259513d4a9e2542e025f551970559f61802166504e985ffcedba09e30f538269c1b4e17a70f2d8256c1ab6175b064385d1c3f8e0967049385e1c14ce0a3b05c087a24ddba5edd0bd898af416420da10520825043c820bdf06c88278412220e110f24859241092163f0fd785fd43e7266bd38de9a6f4c07a641d0551830cc1566))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd6705b38796c12b60d5b0433822ec1b760cfb05538309cf49608d3040a827942d260a530b9e8318c3e7a696b04378d8f43f960a0b058d8d7d419460bdcb4b5c38441a920d3906d8827a2c2d708f10b3282d4410e21f5104f888b241a960b4b05058242c3f960dab3069529ae11ba167304298299411a608670f2d87cec190e174704b38339c7e4e08a32835835243e5a0a1132ae541ae11e21665071882e04fb560b5121a6827c414d267ab86a582d2c1416090b0fe5836ac1a32091906b2859e418097dab847885994e35609f11f808352c14d20a0b052587f2c18e20ce5068c5c6ae100216650bff85d24178a0c7105258592c12960a0b048587c2c181608eb068d82b2c3cd6170105ce85c241aaa0a3506da82dd2995709d305ff85ae41972694aa255c30041a8a517d06498219c18ce1e5b04ad85bec12ce17fb063c832cc2ce67b2b0f7c87d0413f17b2b84788599413a60bff04e2828942d5e08b9151e87f2c10560a0b04858352c10b60acb0b9597d5413e20c330fb09010c144609510bac85f241bf16e2b8f819a4341636171b0f8d8226c19360a0b048582c2c3e160c8b05258332c1b561f9b0ba58316c1556088b2faa94f2a885708dd0b2291b0c3ca608670f2d87cec13761ffb0ba38259c19ce0cb305d885e94688e0d490f9685a1414220e11050187ba2a797080104788599413a6604b19618219c3cb60967065987a242ce6660b04f8830cc172617b90612903542e020d51102f5bb2e8d960a6706ad8371c9c9566cb8b2282a128d970bff28be91b0c16de0def30259e92c102a09e505f29f92cfe9608d3272587b1c138e1e5b04ad87cec168e618b0648821741a920c2d3b255fd2e11ba09d305ff82ad41aa60b130f89832cc2ce61f9d04ae87b1c138e1e5b04ad87f1c19ce3f270bbd8229cc316173d059187a2410c6594ba7019a52e10de16af335e98e0cf3f9614b8fe487ea4f7857e4b84b38796c3d8e4e4b842e82572ec974b4305a65592e3f5216af0fe49ef0af49708dd0b6987b4c14a60853058987c4cf7e9424b8f569fc0af8970cb3058987b4ad89708dd0f2e8247419660853053285bcc11a61f1306269c12e2e7a0a0304965812e100208f105ff8220cd21a0b1b0b8d87c6c19360a0b048582c2c19160a4b04c585d2c111632c30f5682f54157e517d05b79562ecc160cf106989d7f43ea222c90b8082f842f81518b8b5692c0ac3170acd3e459602afd170e05068285ee43ea222c8bb45c23c42cca0e0b06858242c16161ecb0ba597d5413e20aa5069887e22f91708010b3282ffc3d12085d04ae8371c178e0d5b05ad8299c187646c328be837bc16de660b3e8587a4413c20e11043782e043e72363d0fd4832943f963049050585c042e622a5cbe85c200411e20d613b0587f2c10560a2b05058242c3e160c0b06a585a2c12965f5504f882d4418e2280d0b9885c02ec172a3d05709efa2cc17080104789a4342faa0b1b0f8d8326c14160b0b064582a2c2e96088b04f882d44cc0617310b8082d84fd05580b85ff999cc3cb609672df987a24c8e2085d25be9a43412ba4bf506e382dbc1ab60a6728be56fce17fe0e093f79832cc3f3a085304ae8371c178e0d5b05ad8299c187646c30b69837bc17ca588336b9913d43d22690d05709bfa2fde70bff055982c4c2e4a6d7322799a434dfd26a0d1f3285b8460961e910635879ac10760a0b0f858356c1a96094b05338cb0c8ea544f3840082ffc16361f1b064d913d414160b0b06459620c3f160a4b0ba58222c1bde5f552361825c418ce7afd04e8821042f02095b36ca8239c3f860a72b6b9c2ffc11225673348682c6c3e3644f5050582c2cb1060a4b0ba5837bcbeaa46c304b88319c12a2095b1fe5559ce17024912b339c2ffc10ce46c328be837bc16de5883227a9a434d41a49131f328c12c14525ac2ba39c7fcc11ba0bff36a998ecceb660cad3bd982f8c2fc60b33051e834cc1bfe083f05dc9ff4aef670bff2dd987f7c2fbe0bb93d8956ece17fe53b3057f8350c816553b3aa599754ac7670bff04a785d3c119e098f05dc9f74aeb6708dd05ff9fccc164261b305f185f8c1bfe083f05dc9c0cac3670bff04369c2cc17fe7ab320599754c3fbd56b3846e8361c10ce5532bd59c2ffcc5661fdf0bef82ee459d63520b159c2ffcb1660aff2a59572ce2cca1ea5059887f843f1154b3a30982374170616430b9e562ce17722ceb2416950cae1670aff0bef82ee4905940b385dc9a8cafe670bff391985c0c92660bb906ff82bfc3fbe1fad2ea956cce10027f2326c69ac4cda661701046885e5410525a8cb699c7d743e6208692099554ce2e6a1f350f6985b4c3cfa09030b9e524ce17fe6e330fef87db4a9a94133b05a83064157a60f4b719c2374d4660be30bf182ccc147a0d333fe9820fad467734321e985f7ae46775d305dc970cca7a54233aa349a9a4f6195c33b21983684905a4dd32a19c9604e6856433846e82f8c2fc60b33051e834ccffa5703386a187db411a63a1105335ff4e1a861f6d04698219c14ce1e5b06ad820ec1b4e0da104f190c4c6b023ac0a9e9c20fc2fbe7b12a1e9c368490597dd3b9a1896041b424dd38fd68b3aaeba70bff04ff837fc3cee169f0b6f831fc19fe0aff0fef8237417fe1f6d2ea982e0c2c86173d0fe38309c3cb60d5b0f6382d9ce69a0da1055f8b3acfe460b39065c9ed4c1a32086904375534e11ba5f530f6985b4c16261f1306298594cf7e950d3afa9945f2c1a70d0506b283462fea7391f0b9e57d4e10ce0a670f2d8356c1b8e4a4cb3a9c7a2480054753a361837baf6a70bff059c85ae419720b19068c85abc10de0c6922165754e1b426242b6a9c2ffc3daa16a1204982ce4102a16b9065c82ee413fe0dff0f3b85d3c2d3e16df063f833fc15fe16af04379294cf11a17033486821b4c6454a5385ff82ad4195a1ead055f896a43d8e0dc70f2d8356c3f0e0a470fe38329c12ce0a67065a97e4c2e0616d30f698214c72955f9385ff96544e4d266931dd2821a43f960a0b0f45826acab26) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1ed52ac39361c1aea17f5212587d5c10da7b13322387a249c4d692784b38339c4895712784338299c3cb60d5b04b38371c6b52095ca713df0c4c00e61c73df49f09c1626091d05928348c14e608e704ad8271c9c957c27ba139bb1c3e7a08432fe35d09e804e08431a9082d8cd38e082706138256c1ab60ae705b38912a804f75c70f9e97f1e3e26092328a385a4c10a60cb304b38796c1c4e1ea70b718228c6bea0a0b0fe5831ac77ea540738e19ef0aeb8f69c7042e9071ca38e1e5b0f6382572d38f08dd05298214cf7e951c7af639451ac38f614b37345071e12ce38dd065957b1e189a56c6b763c279414ca3ccd065955b1e18021fff2e0d8796c16f61ea7043385b4c17ca4b4706b195d6c125a0b2d0490838c4109270c7042b951a46c7a0c71306a87f2ae18f08dd33a38256c104e0d670b9e9b12c16061ee736f8834e2ce8f08dd067d82a1c1a720b030b6a52d1e11ba1fff0b718228cba8e5dfd042b5751e2cca1f39065287ea46c7a7bc30fe585f24141616d90f9585a643fb151478b3287ffc11a6086706338796c12b609670493832cc14ca38dd1d2e8358c2f4608570f9c87ea4f78621370be49501c1afa09550f4a828d2c88f1fff052b8794c2c8a3fed06ad8371c16ce16e725c391b0c10ce1e5b0b7d87fec10f26b87065987e9417620c84b5c3c24749c954b879a9082d8c3f8e1e5b043382b4c16266de306595361e3ffe57b13d465561e1002166504e985ffc3ffe0b39055c87ae410ae1f97335e951a41b8a2ec50fe4965443f96082b06159c9a41416090b058597d543d1616cb049587cac1a36172b0bd599c1c87060b510fa88d904daaa17013c2185ab410e2086906f085f042dca0c390fc48355412e60d9cb383c20042cca09d30bff832943f5265610b729ef0c2d5a1f5104389801c2e02654d06f08cf743ce60d9d0fc45641e17fe747305fa8243445565db1060695ec4161a16a104ff837fc3cee174f0b4f85b7c19fe0aff043687fcca316424b055f9926c2e06085d2ffd5301e1a8a0c9305695501e10021f5d0714828a417ba0c9b33018322c2e622340b003c21c4869a0a692d9d57fee11ba0bff347d828cc1626091d04ae87b1c138e0dc705e38796c12b60d5b05ad87cec137608fb064385d1c194e0b4704738299c18761e89397d8294c3ca65c9b0631837bc9e421fbd0bf287b94164a092506669a5ac2d5e0b6f04a89116ae5f70c0105ff82b4c102a09e506a2859144c3a0b6f06f782124fa161e9125a19b032d1f70bff253d82dbc1a8a0c93046e90dec14a608530f299726c1966087d04b382d9c3cb60d5b05fd827ec18f20a3106fc50dee11ba0ad3234d8219c14ce1e5b06ad87cec1376167b047d8321c2e8e0ca704b382c1c19660a651d2e834544c3a0bfd2ee0828941b62084905d8836647b614a7b846e829e43d120df13e189156c96b667db0bee87cf42f7a0bbd043e9c1ec13ca0a65298d82b4ae0f70bff23dd837bc2c8a0bb105698219c3cb61f3b064385d1c4c3947bb8ffc974ec1146533b0b3993aec3cb61f3b064385d1c194e261d2ee0941ac17b21fed373482574f7d209c706e382b8412b60d5b0bbd8299c1bb20be5056953aee17fe0b7b0f638219c12ba0ad30ff682f94f176095b0f3d93e6c17b21fa905cc91cec2db21731043885abc9dea295cbc5dc22ec150e1f47055389874bb820e3105ec9b9a4f7d20dd906b091cec14d2434d2bcd51ceeb67623493ed556cee11e2166505a899eac13e1533b86598318c86770d6704ad82a9aba770bff2bad9f0ec1966096706b38796c12b617db05bd87b1c10ce08bb06dd833ec150e095d130e9a5ac3fda0db1043785ba42daa363d276d87f2c19460a0b283587a4c6be97c3b8b798e9742dce1ee704f38796c1ab60b5b0bad85f6c16f6086705dd85a1c15f616bb05699a5ac4c3a0be50b748212491b567db846e82ffcb9360b7d0ffe82ff4100661db2bad87cb417620def32ed8796c12ce0ce71f935976e156a17db05bd87b1c3e4e086704ae82c8c9db561db8624829943e5a0cb3192587d1a9db708010b3282ffcaeb61f2d0496838c410920c4d056982f9491b60cb306b38256c19f60d39043782e043e721fa91114884a42fc21700a46dc274c17fe16730b7987b9c16b60afb3e85834e4b2961e90abadc7d1c118e095b06ad8359c2dce24caa5adc7d7417fe16b9234d85abc3e262ec53cfe9726c3f960c2305be937c28ab708dd05ff85a4c14a608530f2985d4cb9360cb306f787cf4177a087d04b38359c2ece616b0f2d8256c16b60b7b05038241c11760dbb067d82a9c1af60c633c2d85ae41972605aa22dd852c10dd785b85ff9f42c80b61ee5043283764c0b7564b04375016e1a2a696b0f9282e643db14f9bb7348b014f7d1579b8b329266c87360a0b05458332c501a3f010ba482f142e11439b8fae85ffc3ffe0b8b04758346c163635f5040882e7417ba16fd047a5266e100216650fae82d241a620c7133018292c17ba0a0b0b348302c4c91469b86f28205419720ad304338796c194e096706739770449955c9b846e85cf411861fc70f2d82c9ac9370bff376587fb43cba091d2215837bcdc560bff0f44912ac16de78eb040987c4c129a0d4d062698c6c102a4cab3d25859cca6372841043358c6e11e26d1b04f882d44d0356d1b846e82ffc1a96174b050582c2c3f960d0b0f8d8e93c5d8a086f3df482194ec360a5304298354cfea5761b855a9706c3cb61f5b0bed87aec16f61f27043382c8cf4960be532f5917aab83708dd0ba387f1c12ce0ce7049685cf419660a030b795a06e2cca08dd0ba482f14add60cb30429829948fd61e5b0ba387f1ce0963a5ca3f5c2ad43eb617db0f5d82dec3e4e086705919e92c17ca45eb07189260c3f927be932f5d380c49d945eb859687d1c118e095b06ad879ec19760d490648822441c220b99066082764175156eb8fae8237412ce0d6705b38796c12b60d5b043387d1c184e7a4b0b9e8354c16fa0b2d07189980c40524982bc75c7d7411ba0bff2535832cc12ce) (ReplayFast.packedGroup 6 0x624f848382c1c3cb60d5b0fe38299ce41d744f843298284809d644f8b3285ffc3f5e1f39353492e3c195e0a2505709663a809f1fc704b38d484f4960a6706ad82c1c1a2a0a6506598a9341a463b4ca5c7c2004ce265951364787f842fc23501277a939642e023a4f041482e541aa22c48acc7d263c3cb65e8ea4c7c2dec10ce517d0fb18d48470ba09d8af47c59ec3f8e0b991a909e92c18ce0a6704ad8356c2ef60b07056c827641a2a1ea906919bb1ab91f09e129875b23e100208f10fae96544801e1701272c85d8410520b951d278c6043f96082b04aa8282c12160bdd049585a2c3ed60c230620825d416125b94a587c27642c7216e2a987c20042cca17ff05c09483c12de1e89070887ebc3e72546935348b544801e5f550b8090d3418160e0b06388282c12161fcb06258d8f41561660f85fd85fec3cb6095b0fe38319ce41f352128be5483e100216650bff838442c921faf0f9c8b544801e170106059654414160caf0fe5828946c7a49370f775003e3eba09d31dd2821a41aaa1fcb051a8282c1b2a1e8b047582c6c3d36179b05ee85f0419460dfd0b988810416e61792bafbc5ffcfcee73b70bff94edc2ffe1ed5247b943dc3d5a08bf0bf990bf46a421fc704138796c12b617db048387c9c3d4e08bb054387d1c154e7cf7070890c4af9ef68f72189879242c920849130e85d4c10a6203715e69b312d1ef09112189523de2e0617f3217e543de2cca17ff1a1185fcc1a8a2a77237490bf46a4208430fe38796c10ce63772e8195c4cccee163eb1bbc5ffccaee08bf3f9182654a26e163f213b9dedacaef17ff06499301cac6e69c70f7782494d0c20d15043287ebafcef17ff065692edcc76e0bdf0bd69f1daccef42770fd787ce4cac242330f77905f4195e0a253374509de1a224312be3bc5ffc156a08bf3f9182654a26e163f0bf990bf42e06352104138309c12b60d5b0b238311c196a0acd23db9dede3f5e5c0d33a98e93a8f6f4f0d0fd1834442f9a09f4a5dbc5ffce76f16a129dbc2f7cc76f17f306a190bf2fb6f0bff0fff994dc19da09ed06f682fb42fda0db704278293c123e1e5f06af87efc10fe0a7f0f3f825fc19ae080b058682ee46d561ec704e382f1c3cb6095b05ad8291c3f8e0b47061d82e9c896e16a106ef87eb4ea6d44b78b328237410da753706ef8d48413c60de3299b87cfc3d5a5137051f93c34134617af0b9e87ce4124608af278a90d0cd21953378600974dc1a8216410bc8574de1802174d25a1970b2ea6f0da112c09590aca6f0c0105409a4daf26f0d35208985e1ad26f17f1389b524de2c8a40e8b89bdd0e4946d51378bfa9092ac26f08a704ad8271c4b515e37855a8331c3d8e089d0bae558de3ca616450569518de3da616d3058989082d46f3dc10f69528de17fe1fff2eeb87e44106e17370f9b82edc14ee167704bb82ddc2eee1e97040582c341772734306a18d484196e1fc7061385a843cb60d5b0f6382d9cc7ae66793eeb85adc1ada17f53f81826dac7af1ead3286826dafbaf7a8322465775e17fe1fff2c8385a5c1b2e165704ab8235c2dae1ed704eb8375c17ae080b326b82c842d420b57070691b5aedaf08dd0b898224cf7e946d78fd69184cc22625812a198205411ba4fe70f6995acc14a608530f2d85cf412ce45a8b26bc59943ffe66e70b81821b48fce561705ab8220c3e06690d058d85c6c3e36089b064d8282c12160b0b0f858322c14961fcb0b5582eac1736098b0455836ac3f36174b069582aac11165f55388b82fd4af62080d212587d5cd72e1f970f4c87ae4bf2e7a4b04338299c3cb60d5b06ed87cec2df61ffb04b38339c160e0dc7042e82574123a0cb30429829942de63bdd045185e8cdc860857052b87ce4194a1fa90fec57e5e100208f10fff835142c8a0c57052b8cb0c17aa558ab5cbc59943ffe08b93acb835142c8a0c57052b837143f926d42bacbc2374f496086706338299c3cb6095b06ad8376c3e7616fb0ffd87f1c12ce0ce70bfd8239c160e6b17053c8324c2f724c672e4b8294c10a6173d06598388cfecd5c978fff95c5c10ae50970f7285e943ffe0a572c4bc31e43f521ef90be483062a12f1fff1dee8249419661673372182e4cefce0a56ab8bc219477ba0925065985e8cd24d6b178b328274c3ffe0c57043c837143f920c1936a185ea414ae1fb90f298221412f2591784528244c2d6616e4b88bc7ffce6866113040a87ae4f4961f970fab87ab4868556178b32823743ffe0e0d39a19184c16720815055c87ae410ae1f97299389bdc3eae0a570fd493f9c14a6173d308987b4c10260893062b837143f920cd1060c8b9c42ef14fe7a0898ffb2efcf1665065287ea4140947e78fff92a9ce6860b39040a82ae43d7208570fcb9379c2d5a558d34865379e2cca1fff05ab95b9c3eae7ca72a6997d4c18ae0a570b6987f24194a1fa9045885a4c18322289068255b9e155a5b32b373c7ffcb94e0c57043687ffc9f4e0bf5070695ec4101a0b57212587d5c1a8a0c93263397d9c6a4208430fb187f1c3cb608670fb39301cd38e7f6784929be9abecf517d04338299c3cb60d5b06ed87cec2df61ffb04b38339c160e0dc735c3859943ffe0cb338938214c3fda1e8905329f0c41a2a692704e2828942f461f97042b96544e4d25f551b2087d84dc860a57065287ea46c7a1fcb04158282c12160cab04d582b2c2f72170904388301298cf0de50bf28338c2ec608e328be8219c18ce1e5b04ad8259c11ce6fa706598214cd24d6fa7848e829ca9f4f08010b3287ffc1a8a7b13055c87ae410ae1f972ca89c9a4beaa26f7052b832943f52363d0fe5820ac1416090b0495832ac1356168b056585cac2f720c05069885cc46c821701277a87f141aa208291fb5831043f6a4f82a553c7ffc17ea0e0d2bd89462c16ad7ca786a19434ab94f1fff053c98c9c16ae0e0d0fff87eb48c2625812a198205415721eb9042b87e5ca8d22ec52ca8820ace4d2090b056596c9ca64e1f56ad93c3344870675fd0fb09c60aa64f5f533d2558c9e3ffe))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x65ff0f4f919a43cad55ff863690762cbff0bff0fff93bfc13ae7343047687d146a4242a90fe38796c2c7669a929a153bfe17fe0c6d18f48bba412ed46ff85ff87ffc121e0c0f04fb837dc1a1e5eef04cb50bfe17fe1fff3c7f8243c1a1e0bf704cb8202c1c1a7dd2bc7fc2ffc3ffe5f7f04eb82f5c16ae080b07068350ce6855f7f85ff88aac8efe0dff0fef831844f49477f84058c7c4b6ff1f450f508dd246c21737f85ff85ffc3ffe0d7f0bbf87dfc11fe0917068b85edc3f6e164f058f85c7c16be175f04df836fc15ae0a0f0664969fc142a310104b38796c2c761ea10f3689fd2b4ff17ff18f482fd41a1a0a0d05ef858fcc67e607eae3fc58ec3cb61fc706538259caf7d647fb0df9c1fc3dca5dbf13fa89384897d707faa5f829941a29607f8f3687d14bd7e1ee50f50976fc3d6267beabdfd42fc196567bf8bb8858ec16761e5b0bad87f1c12ce1e67065985ecc6a421ed2aedfc28ccf37e1e5b0fe389fd466fa45bf9a908c50af37f17db0b1d8281c3ee239ed0fe887c92c37f0b0706ad824ec4fe95ebf846e87a84a97e0a65068a8ef74120e0b070b8387dcc3cb60d5b05ad87f1c4afa0a6705d38d48453da0c7d0f69552feee7e1e5b225fc7f1c194e09671a90832cc4fea50bf849d82cec1ab6175b06d38799cb67e16d2bb9fc58ec120e1771062483452f67f0cb32d9fd50fc3da56b3f8ffd8259c190a0c53065958cfe2cca17ff07049d0fc3d0a0b8504c2825bc3dde0e2505e8879b45ada1ea112a5858ec3c76093b059d8796c12b60d5b0bad859ec3f8e0ca70b9d82b1c114e083b05838369c3cce3521068a945f4f33e0ba5241f5d0fe3d427fdeaa1fc23741b660d130b7185cf41b462036a41fcd4842da61ed3101b9e6a42dc57fdf8f3685ffccf3e1703348682c6c2e361f1b044d8326c3e8a0a0b048582c2c3e160c8b0fe585aac13161ecb045585d2c1a560c5b05558222c6a02302330ef96e7c12dd61df8bff93d7c3dde1fb92b6f832bc1a4a62deab6fc59941b8a1fc92c81879e4102609510f69891b43ee162df8400859942ffe17990b709717c3d3209510be8822fc8abe0b7906bc828a42fd21fe90f3285c0417c217d9389787eba9ebf17ff36af9ed7c195e0d2525af5ed7e2cca08b906e29b50a96bf17ff0b709717c12a217d1045f9157cfcbd6d5f8400828a4ccc6170106aa8f7728abf09d304098284c3da60c330433859cc3cb6232d14565f97e2cca09d30bbc82de42eca1f650be283064186608050b399560c465a09e10f4885f6c3cb628acae2fc7dc45ada163b0f1d824ec16761e5b04ad8356c2eb6167b0b9d82b1c10760b0706d38799c1a2a799f0b69823cc71d9679f8fa29087cfd3e5b9f92a5838942c76093b059d8796c1ab6175b04b382c1c3cce0d150f6985b4c2e26642cbccfc2ad42dc216890f4885c741a464b0f05cc9cc4afd3f17ff04b7823742ffe571f18118302c14161fcb324f822fc2fa21f710b1d82cec52de1e5b0bad85f7412ce1e67102e9f12ac93f09950bff9427c2da67f1f04298f6b4195d509f8f3385d6c16763470bf8fc5ffc3da646c304098f7243ddd571f840085ffc4b7a245d065799c4cdcd22ec52ca89a9a43f96082b05158d4041416090b0f8587f8411d6168b050d9787c117e0995051a835542e027e1f8bb08bdc2bc3f17ff064685f44135a1f710f2a85a7452de0a350bba82df43d6a09b506da8a2a2843f277d0f2d858ec68e16c1f8b3285ffc3ffe17b10fc29007cf03f08c92c0fc7d2415ad681f9a909e92a903f17ff0fff82f9c15920d16a00fc300417fe17ff0fff937bc2d021e8106048282417ce0d170b8b8225c152e5455204696e34101673431bbe85f6a9bdf0bff0bff87ffc9dde0de70bf38205c182e0e17048b82c5c3e2e0c9705dc97bbe10160b0d3d8953bbe2cca09d305ff85ffc3ffe7db706bf82dfc2efe1f7f047f85edc3f6e164f0f2782c7c2e3e0b5f0baf826fc1b7e0ad734469d7dc17ea0d0d050682f7c2c7e16a1289b9462c117e17f30bd69a8bc2e06690d044187c0c1636171b0f8d8226c19360a0b048582c2c3e160c8b052587f2c2d560bab0bb582e6c3d9608ab06d587e6c2e960d2b062d82aac11165f553f579efa41172406f2637825bc4e86532f06e287f243dde1fb904bc9645c926d4c6f8bff8324c1a8a660f31279e93c1a2a08650fd7981bc2f4a1eeeb037c7fe4b12d406f84e985ffc17ca1ee53d258219c3cb616fb0ffd8259ccb5e096f0492832cc3d1216731a808ddcc18660a1d0fb085f5414460974b2d7c5ffc14f22743299787f2410f21eef060c8794c2f520884bf57c5ffc2f321e99265782f943dca0b2505129e92c12de2bcd043389d0ca65e08530f2d87bbc74ba0cf32215532be2cca09d30bff91cbc14f20c9306a29893c2f720d153a27822943f5e1f390bd287bbcefce1fa905c9835cc3fb1472f8bff825bc4e86532f0f779c4bca25d532f8400823c42cca09d33305833c4154a0d313afe9fa2c3ea20b9305b985c0417c21f88b897c2e94926d512f8b3285ffc3f5e1f39331787bbc2c8a49370fd28af32cc5f16653305832943f5232dcb517c5ffcb91e654f04b7896f4da9e0caf122e8279417ca16450f7793d3c3f5e402f0f2d85f6c16f634ed05709380c3d21402f84dd823ec3f8e09671a90823743d1260071a769b33cfb9e1f1305898354c2e7a0cb306d18e972fb9f08dd046985a4c14a608530b9e832cc3e7a0ab3057083004e59e0d5b069399b3c11460d390b71827a4184217a71d0287a42cd9f35f514c68282c43ea0c6b1dfa9501ae59f1f7b06d3837642dc617c904519bd3ad99f08dd06338299c12b60d5b0bbd8369c2dc608a306d185e8c2e7a0cb30f9e8c7d415666f4f94c6887d29e9f08010478951a4d4d235dd0fd48d8f4beaa0cf105a887f2c46920c71050585cc463756d4f8b32822e4dcd26a6925c75953e1a8a644f3127821941a2a0a2504929593c10ce1e5b0b3d823ec12ce0d993a70832caac9f517d26038210cd38d7a4f8b7d837ec3cb60b5b04338289ce41d) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1e8905587698618021fff0ffc9e35515820c570fab8324c1ada9d413d279983c18f21e4106fc7f1863ffed4611cf5831ac14160d4b2faab16843ce2b461c6a08295ba8c31fff45d08295c755eb8612faaa35043ce1b861840087d743ffe0d4b05a58282c12160c6b06d5b9e842e020b957e80830d563820955043687d5c17ba7a4b055e8599d77820b5b062b829ed8f829d40f3d0c59943eba0d550b98830d43ce20d9505b282f743efa0cfd068262e8610021f5d0fffb16841a960b4b05058242c18d6098b05c085c0415820d55061a87a541b2a099505ee87d5c16fa0cfd06b6b3c838b4308010fff97d54e7061e7104b887d5c1c62095106b6acd043ca67a4b1ff68219c18ce166706ad8796c12b60b5b05ed832ec3f8e17fb053d8ff2418021fff05609955418ae1e41274a8324c1bf208e9058285c44119227c8e550c292c2c96094b05058242c3e160c0b0f458352c195609ab047587bac1a360b1b042d82b2c3cd62e992faaa5283a9436c1f29d86528610021f5d0fff835d42fea39eb0b819a4345b4217973014bb88414aefc210f4a83654172a099504ea82f742e021f5705be833f415820d6d4b10b3c86180208dd0fffacd043ca67a4b0b208219c18ce16670f2d8256c16b60c870ba387f1c168e0a7b0b6a85cf49d2a1f1304748333410ae1e5d0bf087cb41c6217c0ce90c2ffc2ffe1fff057f82dfd54421ed6da90c200417fe17ff0fffa048419fe177f04ebb600415920be972a082fd4af6239eb5e108200411e216650fae8274c2ffea420c090c7ffddc426c1f6710aa8842f2dee2185f4a68851c41ce218bffac9031c4317f305a1b9884af6296218464b9503cc4317ff0fff85c7c1b7e0ad7217e828342c7d9a218bfaa288473d5aa21856482c35ca818a218400823c42cca1f5d04e985ffd38420d7f5210bf0861002bc21861a835547f919c2184648200411e216650fae8274c2ffee5417aa0bbf0548430d9505ca8275417ba17010bbe87df41ad217313586824141a0a17b90f3285a94154a0c3305ce827c4143a0b7505a8836d42e11efc18400823c43eba0c3506aa825542e020bdd055e9658cdeb1c7c184008eabd57823fc8dde0c59943ea2a5c10fb2825c357830c010478859943eba0d550b98950e489ea1e7104f88790416ca0d4b05a587c641416090b0bd4831ac1b560d050f1a830d43efa3928d2e0c7d743ea278d527c69e6541a9617790505831ac126a0c35045e8d193638308010fae8265532028ac147608eabc97fa0d4b0ba58282c16160c6b04f5a1b031d8308010fae8292c12960a0b0f8587bac3cd686c18f86824d4186a0d5504aa85c0417ba08bd27aa62b062cca0c0b20018282c16920d310525879c3858308f10b3287ffc16422e990f908302c1c160d0b0b858282c12160b0b0f858292c18d61ecb0be5836ac2e960aab2faaa4d04132ab341052ba5d0410dad0c1c7a087ec419a217510bdc827c4bf060aa50b49830142da617a910908599b1e8308f10538932c41a623fe0cba0c23c42cca1f5d1838822c414e20cd10ba885ee413e25f830b4e82a943efabd00d9a0c21b5868246c2c9a0c7ffc3eae0d6d6ea070d0610ce16670f2d82d6cad81dd4186f88fe7b3a83517d0b3382d6c14f6280ac6a0db7d411e1f5418bff87ffc1afe0b0d0b6b7950617fe17ff0fffa850419860d4f064f8337c3f7e0cff0b7f835fc2dae0bb904059f554d83e0c2ed0a0c2ffc2ffe8241050a824546202096705b38796c1ab617db0fdd8309d8c82da410baf8202c3dbdc64185ff85ffc1bfe080b047f769062ffe1fff71208202c3c9e0ad76920ac906d83e082ee920c268470562ce0f120c2ffc2ffec2418ff985dfb04830bff0bff87ffda8820dff0f6f82bfc2efe09d76c00826e59a01d4418bffac104d83e1fcf0b67828bc139e2da10417824bc2e1ec840d420c7a249a61c841b33c821b5e40225a8d820c36e55f02a0410b99a1e0340831fff43c085a3c103e0a9f0f2b85d148e1a2b68d7c0c5ffc3ffe0a4f06af836fc10fe097f066b8daac2e8a7a0cc3c0c30043ffeb3810b4087a0417ce1717054b96e342e8a2a76d9c0c23742ffe1fff4f40bd60417c617e3059987f741c6608ff05eb87afc2e8a0d6d51007d60611ba1fff7cc0878f4127a1ed70ba282d0d3a01f98185a185d153301d981b67a9ac33330317ff44c085d7d7d020a5ec4c0c3004110217ff0fffa06043efe1e4f3fbe82b5b0303c6810bc7afa061adae80112d467a062ffe1fff0646a2a04172e0d57056b87b5c17ae17455340c2d0d8d0308dd043693f9cdc26461330898294c1bc633210f6962a06180217ff7a40826041b021fb70b3b85ddc17e2174505a18d6bc10da7a69227097a0c3f3a738cfa40c23742e8a0b436c4082f8c2fc60b330fee838cd710382010669762062ffe80810f2782d3caf2a1fbb063d8796c1ab6096706e38369c10da2ba8c040c23742ffe9d010baf82b7c107a086d3089984dc2da646c30f698214cdc260de33cd4836cc1966096705b38796c1ab60bfb0f6387e9cbc6e09fb0bae82a4c1c4a0889063c85ca42df1fd01ae8193d0b7a035cb305b4830133a0308dd3eaa8370cf4a9cd0185ff87ffc112e09770fa787a7c14fe0cff04eba900489aa090f0436b040332030b1b0f8d8326c14160b0b06458292c2e96088b2faa8ba64e705c10185ffa68043fbe0bff0ba2ad8043d5a0abf23099844d70027a4adb00c2685cc0296018b819d083cc0325a906e382f1c1ab60b5b063d830ec59c19a018f6a8298459d664d504a18a6abe4031ec71bbe9440ba403092f4900db07d800246fed100c2d0c15a6820186338299c2cce095b06ad82d6c114e0da7053d826845fc1b4018fff85e5cd83ec400f200c2ad47f61a401ec00b1006affe46fec200c2684df02b8018f218866bb0030bff360f838bbd0031ec706e382f1c3cb60d5b05ad8259c14ce0ba7231b8278b80030bff0fff95ffc1bfe0bd70405831b4b6fd57ff85ff87ffc87fe0a150405825dc3d3e0a7f04eb9faa470e143ff85ff87ffcabfe) (ReplayFast.packedGroup 6 0x1e5b04ad8356c16b61fc706538259c114e0a6705d3becc43da679a914f669cc62cca1f390fd483063f66308dd068a8ef74160e170706ad82d6c14ce0ba70f69950fc19661f931d188a7b386630bff0bff87ffc15fe0b7f058687b5bda6308dd05ff85ffc3ffe81310b1e878f4127a1f33045982c5c18ee167704a78227c11be17bf057f82dfc3dae0ac95098828bcd83e31e90707684c689aaaa210707604c62ffe1fff3c0fb10c5846294315518b58c42d1e081f490085b3bac631fff4318b68c4116ef23106ab618c63ffe0c37791882e5bb46392015a00858dde461aa3185278357d24021fcef918c300544620c81060082a0463d1a231d618a08c38463ce217a18608c728628c31237f8202cd83e09cf46e86b0c62e1e6c1f0fbb630c617fed430fa18c5ffc3c9e9dd0ea18c7d3ddba19431846e834f4167ad200e218c300415020bff0fffbaf458fa29fd10b4b8365c172e165704ab8235c2dae09d705eb8379d4d021fff05a2b5104132d9fd1846e82ffd4fa20be30bf187f741c660dff0ba282d0d7101a7d1c6e8b34038fa317ff047f8793c2e3e0dbf11ad90bf3d7a317ff0fff828546202c64104b382d9c3cb60d5b0bed87eec184e1ff30f27b490415ad9dd1b9bf820bbdba30bff06ff87b7d48018dd1d2e882314151e091f3eaaa4804159da5d1cce887a3c3fde1e5f3eaaa48043d9d99d1d8e887f5c166e0db73eaaa4804146db1d1ba1ca0744102e0e173eaaa48043fcd81d1e768a4804185e0b0f0be7919a5a88246fee768c2fa5ada20c8f04279f553ada3af813eaa8347c7752e54104fb61b4618020bff0fff85a0418120a0905f385c5c112e481f153b96e33a5a39d21060082ffc2ffe1fff5a68a13441b021fb704bb87a5c10160b0d2be6b2044196db4d185ff85ffc3ffe0be7068baa884112d84d185668300411ba0bff0bff87ffdbea20895064a85d7c3dbe0d57058682b241016ff5153b085e7bfea31fad0ba19e4dbbea30bff0bff87ffd6ea21e4f0fa7aa884172db75185ff87ffc2e8a8e514ca8bf945daa2ab5149a8829fc19aed35106ef6ad4617fe1fff0f4f8795c183ed351915595f3326a31fff7ea8a95442dae9d5105ab7f54617fe0cff0fefa75463eda8d50f6a8c2ffc16861f430fef635463ffec95142a8a954416ae0e0d246669546159222ab3eaa6154617fe1fff04eb836843fbd995185ff85ffc2fe6c240e4a8c2ffc3ffefe5150a88275c16ae0e0d2da668546159222ab357ead803fca30bff0bff87ffc2efe0ad705ef83434cef98e518fae8237417fe17ff0fff87b5590220d7f0bbf85c7c1b7e0ad711ada38842fe642fd0bfaac645b5c209a10f77b11443e42985106ca826543faa08bf1f259e92c17ba08670b3382df43cb60b5b0fe3829ec4116173ce228c5ffd638208bf4ea0af38412dd98518600823c42cca08dd0bff8ba6418160e0b068585c2c11160a0b048582c2c3e160c8b05258332c2d560b9b06d585d2c15560c9b2faaa2644117e7a4b4ea08219c18ce0a670b33825bc3cb6095b06ad82d6c3f8e0b4706d3829ec15320c990be4aa1043f620d3104f882f142ef2081342c887cf42e7a08c10fa087ca41c062a9f0666616463eba08dd05ee8244c16fa40430b9e822a4f7d189918478b43042cc9b1918478859943eba17ff6188b72442f5a08bf04caac7045d321f2106058382c1a16170b05058242c16161f0b052585f2c1b561f9b0ba582aacbeaa8f41066885d443f6217b904f897e0c154a0c050f7e82da417261fe104ce9da2bb92308010fae879541162d8917e8095634ba06571306ca82e54132a9d1105ee85c041b26326eec48c23c43eba09d3174c832843e420c0b07058342c2e16088b05058242c16161f0b064587e2c14960c6b0bb587b2c2f960dab040d85d2c18b60aab06f58326cbeaa96e105388c9bc2e1a0d9304c99b95417ba0c3304e883654143a08230484825d3862317ff0f77a6b842f5aed10ee88c249419659d118f98b6603da2308010bff822fc132a990105668794c19a608137e08b84451d827bfd788885c041aaa0c3506358282c1a9672a2f888c23c48d2a5b552a46827c3c22308f10b328274c18160e0b068585c2c80060a0b048582c2c3e160b490525831ac17d617cb0455834ac18b60deb0f38950e4186a1f0d0718826241b1209552ba1961542ed2081d061982a8cccaa4594fe08c274c2ffe0b21174c9e28418160d0b0b858282c16161f0b05f58316c1bd61f0d2ba187e34103a0cd10619825bc2ce6214ae408c2ffc3ffea76106ff825dc3e9e1e9f0f6f829fc19fe09d76c0082b2413720be972a082fd4af6217450ff9b1b854dc20b21174c87c8418160e0b068585c2c1416090b058587c2c14960c6b0f6585f2c1b56081b0ba582aac1bd65f550436823c42cca0bff37a0b9b843ff2eee172f082afc132ad0c0f2f0c2ffcf4969d4104338299c2cce0b6f0f2d8356c16b61f3b04dd8251c2e8e1fc706e3829ec1932a8410718a1004a942dee184ae829947491eee185ff879552dc20abf0b86a75049caa0b6ecb70c26552e81e6e185ffaeb834dc3086d437071b8613429600c370c2ffda5c2bae186f7b6b868d869ae184338599c3cb60b5b0fe3829ec134221e0e970c2ffc159ab1c1055f826853a820b6f5e70fb3841816464d06857b387fec2c8e105258592c12960a0b048587c2c1a960cab04d5823ac3dd60d1b042d82b2c3cd65f555a9072386100278d506a582d2c1416090b0635836ac73d6e7a11fe47fd86100208f1058d87c6c89ea4bf5050582c2c1a621701052585d2c8d2a09f0d3b0c7ffc1016aa210f4b82e5c3cae0d57066b85b5c17aeb360c5b0c7ffcd83e1796d9b0e588417ea57b10406b528417d2602906dc82d0d9542ad610464b0b035ac31fff42b087c6c193644f505858322c2e96088b62d0ad1830ac308010fae87ffdf8c20c0b07058342c1416090b0585831ac13160c4b0ba597d543ce2097104a8b698414aefa61056083554a87209c1061a9000c3d2a0d950fab821b417ba0b7d67907e986159a)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbd7040587d154b9183c9f200824945282095ceee4d044c12759dc984d8837bbdb930bff0fff825dd6b921e96fae4c247412b9b5c985dc82c35da6195c9a04695155da61a5c9e5c4be1255c9299c92046951550da199c98fffb9d2416720de50bf28b68417720ab90f5c836e42d2e0d970b2b8255c11ae16d706eb8379c10ae1f9745b08265d55920b13048e87b4c18ce0a6704ad8356c11ce0dc737d38238c2eb9aac9ea64832cc14ba89710b3287ffc2c761ec7043382574a2fa16d30f698353418ae1693062982e143f920a570652bec23a99316650fae823743ffe096705b38796c1ab6163b04338309c7fda517d0f6985a4c681a0c570f8982c842f420b850fe4837142e7a0b5705be8594c14ae0ca536a1bec24d21a0bdd061191d0bce931fff769882fd5ea820b0d2ed895ec4101a0e0d0b4b8365c2cae095706eb8379c16ae814948a4a7525ffe20a6504a4a852576e19d498f72a2524f496e14904338319c3cba1e5b04adaedc419ce41c707038249c10a61f130b798358cd2820c5506be62526a762d4a1237fa43c50d119149868eb8526e24e7a4ad0a4c796c10ce7a4ac0a4c28cc16261ed304338796c10babb70d724c23742ffe1fff056b9a23485fa0a0d6118826853a826f417a24828cc16261ed304338299c2cce1e5b06ad82d6c10760b0706d3829ec19320a996624821cc629616e30f488380c7581cc4986008a32c1a29f44986599e92c2cce0b5b053d82a6414ca0aa911c57e1261686352104218350c3f8e0c270f2d8356c3d8e0b6770249a2358461e049efc4a04c42eba0de5048e8f3741965df898fff82fd5ea8292096a508338ca7620b0d2ed895ec4101a46ff217f85a5c1b2e165704ab8375c1bce90f1553872e27c7e2fa096d44bb4c5ab120b431a908210c16c6c23104138309c12b60d5b057382d9deb12085d1baf7d626196669c71c25756262ffe1fff54c482b5d84620a0d0430bffc451de1f710f84991fb5313080d7ff8a46242f661ed3042e8fd7b2313b6890429ab9c4196609670f2d8331c3d8e086744d882a243e12095d051682dc36d130ab51ff685b4c1ab671270b63960330d13ba89553894ec375130ba16ea076a263ffe2da120469a23417720ab90f5c85a5c1b2e09570b6b8375c1bce08570fcba18255912080d0bce941a359131fff408485d8c1c1a0b575c44be224146608530b698c274d24df889c584832cb711316650fff8259c16ce3ccd0f2d8356c2c7608671ff687b4c8d86169304098224c14ae0c570652826143f92fb0904a8930b42d561eab05058242c18160b1b04158c08ca579fb098fb882dc416420e3105c0a9cc47942654cc584c30051a121e5b06ed87cec3f8ecd090f3385d6c1676085d0f58835242ee21fc10b8873426e00208dcc684c59943ffe163b0f638219c2da61ed323618294c102676d705d98295c18ae095d04c287f24145a177105b882c8412a2a7311738930b3021350690fce823749fce6e130529984dcc22646130b9e87b4cf3520d130571832cc86761e62c304c338ccc25fa098fffaa82417720db945b08265b5413ed314904a88241686c2316a5091bfb241317ff2a2a8345b441316650fffaffc4bb620b0d0706820342d2e0d970b2b8255c1bae0de705ab87d5c132e8b610f5682fa509a2178506c28315c14aef0f17ff883894124a0cb306298ffb42da60d5b0b63b9004e24dfff1c858b06c37fe316650bff87ffc3efe09170bdb8593c163e0b5f04df82b5d8462fe51045f8283c17d21ead426885e141b0a096f0f77a6b842da61ed306298594cedade3f18b3285ffc3ffe1ee506f2bb4c5fde21f7f048b8345c2f6e164f058f82d7c137e0ad76118bf94446b608bf05f482684de8228ef1cb68283c3d5a84d10bc28361412de1eef0fd2a6b84196617130f697fbc618021fff2ed895154161a0e0d040685a5c1b2e165704ab8375c1bce0b570faba0bc595e20a650b20952fb35e309470ba3822341a59caf18b3287ffc132e8b610f5682fa509a20d850bd28295b05e316650fffbcdc4132e8b610f5682fa4168684d10bc28361418ae0a570fd2bc3c4196617130f698219c18ce1e5b04ad85bec2ff60ca92ace7c3c612ce1e5b043391b0b21e316650fff83235fae2098505c28295c18ae0c3106499893ccc1ea7710f7287e9413f2ae710b8282dc34ee30d150492a4dc42d620b70ddb8c7f1c12ce352106598247416266a3704ae7cdc614ca0c49573882dc326e3163b57388796c3f8e45bf20e37f5c62ffe1fff0566826b418360a1b050587c2c18160b1b05158c08cd21a3a4f042ba05c43d62085d0432b19c412ba163b048ea25c63cb608dd0fe39071c6a4217dd0f588a5bd8ce181718f638371c3cb60d5b0fe38299cd03dae718b1d8ddf4b8fd8e718b1d824ec3cb60d5b04b38371c10badee0e338c5dc49c860b70fd38c3004160e0d5b049d87ac52761aa718636859943ffe1f457dd885c0c6a420b630fe38209c184e1e5b04ad8356c120e0dbb067d82b9c16cecfb10f729d9a416423e653874831ac12d60a0b064582c6c1c56d07104c282e1414ae0c571463b7443a0e30c010fff96264749e0b25042b832cc518e7ca904108212466520d38e7d8c59943ffe0d15383f85e9410ca0b21052b8215c130a4728fdd8e0ac4b8fe0df1060087ffd2d62d1b10f72b8ec414ae16b149d8db2a42ee1e3b18b3287ffdf362086705338796c1ab609670659824946ebe0b25062b8e1bcf7d20b21045c87f24e5d27b5f34867e6c63da617b306598259c3cb60cc70f63a26c610ba7a4b720082573a3630c012a5fb06c418926ca8e0d8c345477ba0907058385c1c3cb60d5b05ad87f1c194e0967053382e9cf67d96b18b3287ffc130a0b85052b8315c2d6217a505b8a4ac41a2a3bdd05838594c1ab676d73a7864ac6124a1f79057c98d0cd67d82b18519829952162085306008ffb42da60d5b04338319c2d8e0dc705b385b9c3cb6095b0493837c47e4e41c71ca092a041ac6095d72008790412821f1306be642c61a2a0907068382c1c2e0e) (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x9ff0f8b879dc2e9e1f4f0b4f87a7c2dbe0cff56748243c168a846907176b3a62e8ad800e674c2ffc3ffe1edf5ae48355ba9d30bff0fffae3a4172e1e57066b87b5d3ed1b8e985ffad7243e9e1e9f053f82bfd21d21ea1048782685b00190e9d334bfda3c1d30bff0fff837fd6b920bd6ffb4c2ffc3ffeef694fb4e972413adef6985ffad72413fe1f170f3b85d3c2d3e16df063f833fc121ed80105f4826e5da620c0d1155837c5ead26f410b3282ffcdf024b410bd2829941bde0cb306c29e305a5a20a670f568356c157e0dc77ae47d5a617feb801637085e0c3c8630ab0fe38209c184e0a270f568796c12b60d5b05ad82afc2fb61fbb05fd8281c120e0cc70f63833ec154e0ae704bd82d9c1bf61719042e89b6c12ba5dc1048e832cc14caf588d334c2ffdd792b5c904ff837fc3e2e1e770ba787d3c2d3e16df0f6f831fc19fe0df11a5b88aacd382166505ff8251c2e8e1fc759d4ae004a762846904c2837bc2d62a2a904468794c10ba0b2cc234c7b55cb521703348687fcc2e361f1b064d87d1412160b0b06458262c2e96088b181187a8411e20bff6154acea41c12509f04f885b4c3da646c305298214c1bde76d705b7a6ea42d7216af0fe49ed7b37530bff769895ec4dabea7293daf85abb67531eb1042e89dfc2ee2fa710b1d878ec12760b3b0f2d8256c1ab6175b0f9d82b1c1b8e1e6728e0a26c41a29e5a985ffacaa416de09450ff9a8aa43d42a9a90fe89110b535308dd055a858ec3c76093b059d8796c12b60d5b0bad85bec128e17470fe38259c2ff60ac706e38799c111a0df10f588217507929af1059682574120608530f29822742e7a76d7063cb342410fa1ef8d954c29e43fe61f457254a8aa63d42c2a993fa858ec16768e710f5882174696e1e5b0bad886a4181a1e6705489bf04f495e4a985ff82afc132aee29769895ec4181ad72906f78300413621e530f5085dc42c760b3b0f2d85d6c2df61ffb06438251c2e8e1e67043c822348d8666cb0b968348479a1d729ec949efa43d42a7298f5885dc42c761e3b049d8796c12b60d5b0b3d8251c2e8e1fc704b385dec158e0b0706e3822355a520d15069282c95c802394104ae6b4a611ba1ee5042e829947cbe086504ae834b419660b990ffe87ecc6252173cec94c599411721fc948948c08c15420c0b050587f2c9b719129840099c4cdcd2595177e487ea42e0217610f688a923dc5308010b3282ffc16720de50b5c832e42d5e086f0fe483714ce26a8290718bf0a413620def0fd4828643f96082b05058242c1816168b18119f87ddf921700fe14c2ffdbb929dc90b3287ea4194a0a190fe5820ac1416090b04d587aac1a0a1693308987a8415a61f710409825442ef1a8298400a3f243f520a190fe5820ac1416090b060585a2c60467e1f0b80bbf25bb92200cf7e4c2fd4af620d55051a63f2617fe0def7de4858ec3cb616fb0ffd821e43ca60c84fde4c5dc416e20b2104a890e0bd7930bff0fff82e5c3cae0d57066b87b5c13ae) (ReplayFast.packedGroup 3 0xe8198bffb83a411fdc819cca8aa7a4195a09a151f4b4fa42cca17ff7cf4ad7243efe09170bdb8593c163e0b5f04df88d6c141ed2d10bc28361412de1eef4d708a02c2f4a1fbb0f2d912843ff61e5305d88345419a608f9064274fa617fe17ff043685dfb47d30bff0bffb77a42efe08ed42f4777a62ffef9e95ae485c7c1b7e99510f36a97236bd3d8016af4c23b48dfd95e985ff87ffc3e9eb5c905cb617a63fe6a9e8fcf4c5ffd99d2175eecf4c23242ffe1fff2c0f6a7a617fe17ff4f7482dfc2efe08ff0fdb8793c2e3e175f06df9a2358462174552e467ba617fe95c976e4b83a599d2d4e90f4282055da62c3312ed8aeba56b920a7f55746eba63ffeebc904cb980a5a941aae985ffad7244556))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xbe905a2be8643efe09170bdb8593c163e0b5f04dfb4b44141dfa1985ff976c55432b5c956748243b54331fff740c85a5c1b2e165704ab8375c1bced2d104cb708662ffe1fff560c82b5db3d2086d42f47b067a942d5e8d60cf60652832c2316cf4ad7256bd285e8ca0cfa065b032f81905f4b67a59031f8198bffbb7243f6dd8198bffa57a43c9d) (ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x688d54f482fa4d83e674305ffbc4641c2a091516d09a23553d20be9360fad724fe41f119ec0cbb4c58662c2190f4283054142aa9e90656a7865d832c230cf0cc5ffdd032) (ReplayFast.packedGroup 0 0x3ffef119070a824545b42))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 38 ||| pos 60 ||| neg 66 ||| neg 77 ||| neg 79 ||| neg 96 ||| neg 107 ||| neg 124 ||| neg 125 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 38 ||| pos 60 ||| neg 66 ||| neg 77 ||| neg 79 ||| neg 96 ||| neg 107 ||| neg 124 ||| neg 125) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {f : Nat → Bool} (m : CertH5.Model f) (extraU0 : Valid f (neg 56)) (extraU1 : Valid f (neg 48)) (extraU2 : Valid f (pos 38)) (extraU3 : Valid f (neg 8)) :
    Replay.Claims f s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed313Bank.Shared0.bankLink m extraU0 extraU1 extraU2 extraU3)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 38 ||| pos 60 ||| neg 66 ||| neg 77 ||| neg 79 ||| neg 96 ||| neg 107 ||| neg 124 ||| neg 125)) (b38 : f 38 = true) (b60 : f 60 = false) (b66 : f 66 = true) (b77 : f 77 = true) (b79 : f 79 = true) (b96 : f 96 = true) (b107 : f 107 = true) (b124 : f 124 = true) (b125 : f 125 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [77, 120, 133, 155, 159, 193, 215, 249, 251] := by
    by_contra hno
    have : (neg 38 ||| pos 60 ||| neg 66 ||| neg 77 ||| neg 79 ||| neg 96 ||| neg 107 ||| neg 124 ||| neg 125).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 77 : Nat) ||| 2 ^ 120 ||| 2 ^ 133 ||| 2 ^ 155 ||| 2 ^ 159 ||| 2 ^ 193 ||| 2 ^ 215 ||| 2 ^ 249 ||| 2 ^ 251).testBit k = false
      have h77 : (2 ^ 77 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h120 : (2 ^ 120 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h133 : (2 ^ 133 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h155 : (2 ^ 155 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h159 : (2 ^ 159 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h215 : (2 ^ 215 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h249 : (2 ^ 249 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h251 : (2 ^ 251 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h77, h120, h133, h155, h159, h193, h215, h249, h251]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 77/2=38 by decide, show 77%2=1 by decide] at ek; simp [b38] at ek
  · rw [show 120/2=60 by decide, show 120%2=0 by decide] at ek; simp [b60] at ek
  · rw [show 133/2=66 by decide, show 133%2=1 by decide] at ek; simp [b66] at ek
  · rw [show 155/2=77 by decide, show 155%2=1 by decide] at ek; simp [b77] at ek
  · rw [show 159/2=79 by decide, show 159%2=1 by decide] at ek; simp [b79] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 215/2=107 by decide, show 215%2=1 by decide] at ek; simp [b107] at ek
  · rw [show 249/2=124 by decide, show 249%2=1 by decide] at ek; simp [b124] at ek
  · rw [show 251/2=125 by decide, show 251%2=1 by decide] at ek; simp [b125] at ek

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
theorem Packed313Bank.L0Proof : Packed313Bank.R3.H1 := by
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
  have b60 : assign p 60 = false := by
    rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (59, true, false) (by decide)).mp ⟨i, (coord (q i) 59 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b66 : assign p 66 = true := by
    rw [show (66 : Nat) = CertH5.slot 1 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (1, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 1 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b77 : assign p 77 = true := by
    rw [show (77 : Nat) = CertH5.slot 12 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (12, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 12 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b79 : assign p 79 = true := by
    rw [show (79 : Nat) = CertH5.slot 14 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (14, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 14 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b96 : assign p 96 = true := by
    rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b107 : assign p 107 = true := by
    rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b124 : assign p 124 = true := by
    rw [show (124 : Nat) = CertH5.slot 59 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b125 : assign p 125 = true := by
    rw [show (125 : Nat) = CertH5.slot 60 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (60, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 60 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact Packed313Bank.L0Data.block (assign p) result b38 b60 b66 b77 b79 b96 b107 b124 b125


namespace Packed313Bank.L1Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed313Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x3358135a01ad0f56075681ab61aac0aad0156872b032b702560c56822b401583e5a1bfd83cb01cb4365a0b2c032de1d2c0d2d0296864b024b4025b0f1605fe838b40c58345b80ff028b4045a1c2c0c2d810b020b4005a1fcc1dfdf07e606fe81f3437980bfa0bcd80f3067f413fa01fc1efdc1df83b9a0dcd02e60ce6c1398039a1ecd07660366f0d66056680b343998199a04cd863302334019a06fc1f4dc1e9835fa074d0da605a6c06983a9a0d4d02a60ca6fc1298029a1e4d057e017e83936064c1a4d0e7e8293009370e26067e831340898109b0026027e863f41f1811fbc0f18371a0b8d01c60ec683636058c00fd0fbe83df0663704c603be8063436f83d1b0746034686a3416f8391be037c0c8d02468223075f4011b0f8606be815f41e1832fb81c3025f402fa1b0c0b0d80c3079f43a1a0d0c050de190c090d00868783038341cfb03060d06828340418381b819f069f4181a040c080d800307fd41fea07f41bf5fc17e807ea1df506fa02fa829f619f409f5013e807d07bd7077a037a86bd415e838fb063e017a811f439e819ebc09e810fa18f5047a003e803d61f740f7503ba86dd02dd701ba0fde875d41f781aeb02ba0cba825d402e83cebe07bc0e75033a86ef069d414eb013a0e3a831d408e810eb801d07ed41f6a07b41bb582ed00ed43b6a0db40bbde05b419b501de876f026d4036b0f5a075a81ad43568156b80ad072d4196a0dbc04b5816f062d4116a00b41f35f83cd01cd4366a0b3403350e9ac1a680a6a1935049a009ae1e340e35031a868d028d602341c35061a810d020d7800d066f43faa09bc0fd503eac37a8037a0bd501ea0eeae1ebc0dd5075e817501af61abc0abd015e8675072f7c197813aa04bd0c5e045e802f61f3c01d5079e87b501cf70d9e059e80cf43a781dab036a016a8735419a81a7bc0a78327a04d50c6a049e8235600d41f5507aa81d506d5705aa01aa875541aa80aab0caa04aa805543ca80cabfc34a8027a0a55012a0e2a831561e3c0e3d022a8215001570fca07ca81e543728172a03958765036540b2a063c1a3de1994099500ca87a503a540d2b051e0d4a82a540528192b8125022543e2a023c1c3d83c501c54362a0d140515f061e048a804543c281c2a0615810f020f4142a1c140c15c0078082a0815000a0ff2c0fc83fba0be501f207eef0ef206f28179433c813ca01e587b901f741dca06e41ae5c15c819ca04e50dee05eec36c807ba1ddd06ee02eefc33b816ca03650eb206b28159609dc01dd0f6e86590259700b20f32839941db834cb0432003287e941f480f4bc3748174a06dd0d6e01d2836960adc05a50cd2826900697016e0f528737419b81d4b03520d5282a940548394be0ca404a50c528229002943e4b0792026e81c943648164b80c9074941a4a052419258789038940c4a1a241c25e0c2404250412800907f141f8b03e20de282f1407883b8b837101714338a09c401c587b103b1431ba06c41ac5fc1588058a1cc5066202628631608c400c5046e83d101d170da205a2875141a880a8b0ca204a2879141c880c8bc3488148a1c450622006e87d7604440845002287e103e1703c20dc282e1407083b0b06c202c2866141308030be1e840e85034286a102a14050b0e4207ae832140908110b81d70021436ba0b5c0f0581c106c14160a03041d05e0d0405050c828241004143c0b070201ae868141408040b870103014080a1d5c08058357015741ff207f81bf9f82fe0657407f21df80df904aec02b83cba05f90cfc04fce01f81ef9077c81be03976065c1cf90d2e813e063e7823e003e43ef20f7807790dbcc16f006f21d79052e06bce0578197904bc805e079e60e780679012e869e029e7c04f038f20c79023c043c801e61c5c0c5d022e8217001770fdc07dc81ee43770177301dc0edc836e40b703373c137003721eb9075c015c872e60cb804b90c5c822e07e77005c0f9c83ce41f380e730d9c059c80ce40f383a73fe0d3805390dce864e024e402730f1c031c868e414700473870e030e40872083800390fecc1fb00fb20bd901ec0eecf06ec02ec8676413b003b21ed983b601b6405b21cd80cd9c09b0173a18d9046c006cc3eb01eb207590dac05acf80d6075641ab20558195900acc07383cb20e59032c0d2ce0a5802590e2c831601166085800590fcc83e601e6786e602e6407321d98059904ccc3b3803321e99074c034ce1a980a99014c8126062660d9c0899004c87c603c67e07181b19058c816706674063304ce0e8c834640a303233824600464033a1e9c1e1983a701a74353a02181c19e0c180419040c87fa01fa437d301f40ef482a741bd00bd3867a027a403d21ee80ee981ba06ba415d202e81ce9f014e0674813a431d011d21c9d803a03da40ed21b680b69c06d03ad20d6902b40cb4c12d002d21e6907340334f0d340134871a418d008d20869801a07ea40f520c9c049dc3138113a009d0ed402d4c335003521ea907540d54fe1f1c0aa90154872a032a41e3b0054079481c740e503653864a024a402521e280e29818a068a4145202281c29e0c280829001486c707f241f9303e40de482f2407903b9382c7037240b9219c8031d87470272403921ec80ec9f03640d6482b24059039920cc981320632411920d1c00c9c3e901e921b4905a401a4c0a383a920d4902a40ca4f04a400a4879243238123a0e49819200474349202481e1dc389018920e1d02240424c3f101f1207890dc405c4fc07103b120d8902c40cc48262601881e89074481a206a270544014487224191009130444004487c240c381e13c0e1036120b0901840e84834260508190904848042078270d0e030482874141004130e040604820240010043be0ff01bf101f8877c037c40be30cf804f8807c43de01de381bc06bc415e202f01cf1833c063c411e200f01f71e0f7007710e0e830706dc416e301b8020e875c41ae00ae3865c025c402e21e700671869c009c438e20c700471fe087000710fd8820703ec40f630dd805d8800743fd83b63816c066c4136201b01eb183ac01ac435620ab002b1e1cb00cb10258862c03fb41e6303980d9882cc406600fdb86fb074c41a6205301931824c004c43c620e300631f0d180518808c4386018620431820c000c43fa20fd00bedc07d83bda0ded0de802f6c33d813da0bd101e80ee8f00f606e88174433a013a201d183b401b4405a21cd00cd1c09a031a208d100680fa8c1ea00ea21b5105a801a8fc3aa01aa2055104a800a8879460e5006510f76869402947012806288114400a03f2307c80dc883bb41b200ddbc0b203322099100c80f4883a4606901a91054880a4072470648024887c441e200e230d88058880c443a201a23e0510091100888784038440c230d08050886bb40420382382bb0304408220810001180bb07f8439da0cec1be1e0be004ed0f7081b806b8415c30e7006708138431d831c38238023b401c21f600f6181d806d8401da0b600361fc3ac01ac21f6d07b60cb080586076c1e610730819806db70d3005308098438c018c30430003087e841f400f43c16d806da1ba105d001d0875b60d6c05a102b68068065b70f50075081a843540154301500e5083284094012dbe016c1e6d0c508228002843e430790039086c8416401a43814806484124201201e2183880188434420a200221e1c200c2102108208000841cdb07e00336869b4178007838770029b43382026c06c186b002b0405821cc00cc1f871b06304118200c01f4107a0c0e8036820b4101a00ea0e0c6c046d0436801b07eb60540194104a080500790783900190434820a4002410e20c18801f5a044104200020e1f800f8103c081eb06eb61b800bad05c080e007607c1b000b02198104c000c083a0603ac06810d4082a0076b701400e40832040900110300400f8083c040e003603c160006021d010680028086406090001010f008380036b703000d008280404003803060002d68100410000003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x97b0635823ac5b931da115d04d7262fba0a9c92e4c20546d1139c98fc2857643d920ce90af9877cc14661e3304058782c2fd20b189164c2bb42be61df30519878cc17960a4b050e82b9414693f49857682ffc15ca0895050e85f2c3c661e4b0f958cb025a930a55133885b942e013949852a8a52615ca0a1c98a4c7d542ed61f6b047587eac10d60c6b0bdd878ec12f60ced05aa8279413592449851d8bf0413ca0c8d0f2a48126100223890b8082a84182a08e90be0894242be523898576830cc3e660a330459857cc1856176910c4c2f2414393e8985c085c025d132741053d4da262d520bdc9344c28243fd617ab051d829ec1aaa0c8d04764d22618360a1b0435829ac2ef6158716c08fd043e853709860087fac2f560b6b051d82e442e820b549684c33ac14d609069284c28cc2d6539098400830942bb21ec90bb4833a4155209a10b8089fc4186615fd0bce828cc14553409840085dc43ec20b270493833942f6a26c10f9a4dfc6142a0a1c93f8c200415da0aa90b548c48247e30a3306194f7c62be61df30519878cc10161e0b1b104c7c67de2170090f8c5b8418813ef18bb88772471e209a10b7087da413e222f19698857ca79e316ed0ba187d0c2d0635609c78c77242dca09a10fb48fdc65f620c4097b8c78cc156537718b768db446b62171495b8c30cc2c6609330519878cc1a6615f306858302c2ed20b991f38c7b2417d12e718b728268414a9267185508e9c6182a0c549538c21ac2ef532718ba1889c63e863c71840187ff411260c83054e4e1c63e520ac5062c4c1c62f560a7a9038c310419d22fb1921882aca6f631e7304f849ec63cf6097b0435831ac3c7608eb103082d526b63163d0ba1496c610d61efd0b0387d0a63631fff04c285614113e0ce7054785c1414ca32b184ed8da443bb53cb184d487de259631feb060d85eac10d61f1b0bbd8ed8472213f318b828cd425e630b4d1b98c5ffc3e9a09de9d98cef84143a1d8b1198c28cc17953d3186b9827c25a630a330f394d4c63fe608b304254e4c62ffe0b4d065f4c4c62dda1f430ba182a0c3d062d609318c326474632c310ef94a8c613421dc906688310278630b4d1c184b0c63c661e0a9a18c222c48631e330ef94e0c62ffe1fff15d085f9a406325610fa18f5842e8537d196e88282477a32ba115e8c7dac10d61deb1ee8c5b4416e12dd18ff585eac16d6339105c84a7462f6a1fe505ca487463f2609ac9f68c7ff415392ed184018214a6da316ed041e85c5275a3085d06064ab4610021d8b0425828cc11660c330ff985c04154230d18454823a241a30a870f4385eac10d62c9119084ed4616d620911f484cd4617fe17ff18288c40442a2177f0fbf8ca447d223d8090a8cb144141238510fb5823ac10d60c6b0ef5825ec169a34909628c7fac2f560b6b1c28c2e44169a37909828c561c71223f9185358286c1411379199c88282479c2389118804ce4618021feb0bd5827ac5641359186038241c2f560a6b0ff5833ac7b013e9185b587dac6d2317ab0435875ec19362d109948c306c7422086b1648c5dec76c1349185b88222419d9389185438a2462f56309185b58ae8241233a2118804fc4610d632e09788c5dec10d60c1b1ec04ec46165a09f09588c7d543bd21f431e88c30a43c052d119db0857a47d021de89c88c5bb42bd21de90634878a415392e1184a8879c26c230ca10598859c274231feb0bd58c84616d61f1b1e08cc6043bd12c1185c8877ac10d61f6a9c08c2ffc7fc20839051c8293a7fc30bff0fff8305c187209669df0c200415da0b950bca832f413420aa118904978617220b6b0bb585eac3f561feb0f0d87a24141126e186698236275c30a330af94ab86103216989970c7dac3cf621409e70c28247c8217090f3d8a58416e128e18476879ec12f6086b0635877ac11d637209db0c5bb4137a087d054e48d862cba0a9c9eb0cd9842dd92d6184498d5862ffa0a9c92b0ca1842dd93961855485f0252c3086b0ef54c5861326165d0f014f98618d60a9b0af44d98678c20a9d051e8320c16c6099304494f1862dda165d0bfe82d8c70c3175304494a1862f7a16bd054e481861722174106004be8616aa0d550f2e858f415392ba18ef082e4267430c010b7685ffc16ca1f65062f8c284153e0ce50acf85b3411da0a7b0b3d825ec2f561fab063587fac2d7608eb050482e442e1233209850c27343caa08ed1e90878ea6e430b710b8482e4276430b911590c350416e13321865685fd246431f071e90c21ac3cf52d21855085c026a431fab0b5d49486168617430fce8780a62431701050e8f8863e6608b306154d8862fd20d189310ce9045f813a218bd582a1a54431ea90b804c8862ee20a1f0fdf827c2584316ed057e85bf41685382184838dd0414d60a89067582e425f831f5505b582eec17220a8904d64cf062ee20bff048f829fc13e135c18656833b24b830c1b0f4389e0253830aad04494c70619da1f430ba18bb0617260cd3044949b063faa164b05198312a65830883045a48b062b920b189e60c28cc3b152cc1863682824155a0a89044982e4449020a869fa0c2e4c11252f418f9985c026e830c0713a0c5eac76831feb05044ad062ee21fff04738779c13e12d418ebd85dec2f56086b05b58306c42830b911f20c33b415120a089b20c2b94102a3c409d20c5eac54830a8704494c906116a08d5065a4f1062ee20aed1820827c42f7e1e7f050e4c10615da0c1f058f828725f030b4d1bc0c21b411d92781844982ab414112b818bb885c7c12fe09f09ec0ca60417212d818b7687ef43d7a0a9c9cc0c5ed43f2929818ef08282263030c0110c0c2d0417213e81860085bb43af60b410f1482e44153a0ceb0f1e829ac120e17429240c5eac16d5388185ed831ac11d6208185f082e427e0308010bb882ffc123e0d5f053f8cc062e0209f10499834cc1ae535018bb885ffc3fde1dbf04f84c40617fe17ff1e0085dfc3efe0cff040f82efc13a61dd304494f00617fe15d305e9820cc3bfe0d1f0b3f85bfc1125) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc25057685ffc2b62399514ea821141aa208490f38831cc14e616730519878cc2e660c3305e582acc111617f30fc58d754139e27d5196a8e0d42e0221551ed2828743eba3a250f54858bc3ed215830b648d9542c7e353904ef4e0d615da1dc9150a85b8413720a1d05ce831024fab08010bff82ed418ea1e750b1f8b52413bd35d58612857643d920ce894eac5ffc59f221c515f28273c61aa34d5196a4eb5614d60cea956ac2f842b3132d590aa85f4c4ac22cd59ba085d0a69ab0aed1baa8287442aa3da4986ac5dc4184a1fcb15b28e7926eab17ff0fae8e8942c5e15830b1f8c1543d521f690b648c554474a09de98aacd95442ab177b1f2ac21ac18360a089b2ac5bb4153a2d810ffe82f846e821f430ad28c4042b320a870bd582e6a60ab17ff11528277c14121feb060d8286c2f56086b05358301c2ef6158716c08b192732b0801061282bb42dda17ff0b048312459f209cf0bf082d14438a3cc519528d19413be2d8112728e79457ca3da5050e87d74153a1ffd150a85c04186609330519834cc18e60d731a8087e243ce208d1065f859342fa63bd90fa14a856184a1dc90ba8833a43ed21725049285aa43ce20c7305398ff9614661e3305858222c3c720cb895f2c30942be617f3117c828cc2e6617511fec4e79610020c2505e587f2c18560a330699822cc18e60d730f998d4042e021f890ba8879c249cb08010bb88309415da0a01117c8f6947aca0a1d0fe58ad96780a0d330fc48f4c27acb16ed0bff87d743d523a25054e87da42c5e1ffd0b64894e41736179b0bd587eac150e0a071632cc4044c7134658400830942ffe2ea5050088be47b4a39f90474827642c5e15830b1f88e962f6a3a049ed2c30942dda17ff0b4e82f24153a0ce90b41827642c5d2ea58b768d714454a0a9d0b4e88892654b3485111c48a9610020c250bff8949414660c330f3985c046a0217511e1c87e242f6a1e710b1f859cc2b0617330b1785fcc744925258bff857cc3b163a250b178560c2c7e17b5040a83152744b0c2504ec832a411d1222584008309415da17ff1bfc828742f6a0bcb0615858fc146608b30ac1857cc3e66162f0b80827643b920ce89ae2c5ffc3eba0a831bfc85ed42c7d21c5840085ffc176a0c750f3a858fc13be3a051e1c88412798b0c010b7685ffc648a3101054387a1c130e17ab0435831ac16d60b9b0bbd8766c172215910bd08277c3c8225390b4c87ff410320a9d058887d742c7e17b51d028dfe2648b2845111c82e4419d60a6b04838e1164ac217429422c30042ffe348512b085d0c180e0a07048385eac3f560a6b0f4d85bec150e0c470f0d85e6c19d617a10ac88277c10220b810b20879043d121699040c87964513134858400830042ffe1d7b0bbd85eac10d60b6b05cd8566c2b2217a104ef82e043c821699040c82c442c7e17b51d02884166ff21701040a830cc79820c549d02c30944ce21d8b1fbc87e2a780b0bcb0fe5828cc1a660c7306b9859c42c6235009ffcc7724179231209bfcc200415da3c390b80830cc3e660a3304598762c185639489cfcc2bb42ffe1ea90454828742c5e0bcb0ac1828cc2c7e1d8b1a9c48be610022b1906124b3e6184a15d90f648e4e419d215f30bf98fde6146617330f39859cc6bd13b798400830942ffe223912b085d0c3e8609030f7e8aee42b4216a104508277c2e022a390619828ec3c760a330bd5821ac2c160a870fb5898e41722162f057085f8413b209cf1ddcc7e145a712bb9861285ffc7e720b9105b587dac2f56086b054387c1c626226391018858fc2c5e090504ec879bc158a1f290474857cc14661e7304858d4043c220c589f9cc30942ffe0ae10bf08273c3f0a15d90f64898c419d12d398f64832626a7317b51338494e6168a15989c9cc30943f0a15d90f648b3627c730801065087a842e0126399e788260c11252a3997d085bb264731e5d054e488e651221d7a9e1cc30942ea216e5052a8762c3f160a330b998ff663ce616731a8089f663f121e709decc301c140e1607048385eac3f56086b0535825ac15d61e9b04dd875ec2df60a8706238786c2f361f0706758c56457412cd984008309419d215f30ef985fcc14661e330b99830cc3ce60b0b0445859cc2e0235010ba887e24197208710f18878e262b317ff0f9082e843f1e17a104ef8958453d20aa50f5282414180216ed05ff85ffc3e020b810520859043c8209b10f4485644102228990426832fc2d5a0893062982e8c1ac61ef5069185634131a0a9d0bf2856b42cda1f5d0b1f85c442f6a1d991fa48e26677d23980944cc2004184a17ff1c8c8273c2bb21ec906748ac662be617f3051985ccc18661e730b398b7a2723316ed05ff85ffc2d321599040c859641ab20b930ffe8766416220893054e858fc18a61f5d0ed185cf42f6a1ed30bf2856b418aa3be98ec5828cc2c96172b19604f7a63bc2159096f4c5c046bd3350112f4c58c473d31f890b384a7a64ac208e30fb18eba4174608929b74c29cc3c66088a9d74c5bb455d316230fd182a7245d308851e74c768477a12ce98fff856cc189615e1051a4a3a616d62dc89874c3034197d20e98bf085a627ed31da115b44bda6185a166f0676878147ad12b699a1488da266d30a89173448da6110a36689eb4c30043cf6097b0435831ac3bd608eb0ed08ec827cd31da11734cb044692136698ed08b74414113a698fc98564c3f71326986008b6a418a20a510bf887fc42dae088504b8827ac3bd617eb0bd5821ac14d61d7b05438581c190e203096d4c7684735135a984c28561414c939a99f94826142b0a1e1f04428299413b61ddb0bed85eac10d60a6b0ebd877ac3e0e157b12b0835c43ec60a8d04764fca66e520bf11a144dca61802088516e882824185a0ced0f3d898a412f5352985308c6c24a5309eb0ef585eac10d60a870f3d8581c6c5331c10476498a610d60c6b0ef5823ac764122299c108b0844c412c2986368224a685333c90476833b4155a0cad1c108bf04584217ab0ff58b30277930a8b0f1987aaa6793) (ReplayFast.packedGroup 6 0x1da105b84ff8e18021e411bf1c7d0416e127e38b7687a6c3af60a870ed089584153a0893040188b8c534529e38ffe85ef46ec617ab0f4d82a1c3b4208930b118238c45c717070f8387eac10d6179b0fb58581c13321e9106a183564103137638b7682e6c160e253905ae8238a46c717ff0426832fc60c60b45133182a1c774617ab0bde8348c6cc70b0704714998e112608030f1185ab410a61d8705c385eac3f561d7b0b838a7a260c73ea31dd18224c3c463ca310aa89582774716ed054387a1c2f56086b058385dec4ac20a9d14d1c7e8c3ec531a384ec87ca411d13ea38bde8348c11c60b070bd582a1c112616231e51c238c5947274105834d28e10020aed0bff857cc3fe60a330459830cc17961e2b042582874102a1f95047285b9419ca1701065f87aa417ba08a312b08348c1ac617070fd5833ec1652175c9111c309415da1f850aec87b246baa22831ef887fcc3dc20bd504598f3f410960a1d040a8e60247871dd105b84f70e170227f096e1c76841ae135c3843587a1a4b87256104428238c2c463a7d04494fb0e2ffe084d065f895841a4608e306b187a94120a08a30f378a50c146615f31aea8273c14120a1b05358561c5c86089306498d90a468708150b5487e543ed208e50b6485d7252870aed05e5878ac4b920a1c9721c5b2455a93643861282bb419d21f69049289fc42d521751050e82f2c14661f0b04558308c13713f838b7685ffc3dfa228304e787ff410063c8305d2828243fd60c1b050d85eac10d60a6b058385dec2b0e25610fb182a743b4608929141ce72418493c838ffe8200c42aa0aed0b7685ffc153a1f5d0b4182f845efa08110588828241702163f0ff58206c143617b50bd587eac14d609db05838296c148e15870449896f418a61fc51dfe82994153208d90b94834f43ed21ed305e4856b4143a3f491e7e4eff610020aed0bff895843b460d63048287b4c17861e6f0ad68fd2479fa0a1d05e487da42f3a0aa9051588bf647e217009e7ec200417960c2b0519822cc3b161f331cc0830542e012f7d8bff88df4136e3b410bd582dac4bb9237d8fc6895843f463a7d04498a9f43f8a1ea5054c87d8c19b20b070bd58316a74fb3f910ac34a9f610020aed0bff8224c18a61fc512de828243fd6081b0bd587eac13b60a5b053282b64120a17290f378daf43ed20d311ffc496f62be61df30519878cc179616ab0b158c3b26d7b0c25057687da411d20bc90b12828742f961e33054582aac13461f78985ec5ffc6d6a09b70b248bab4176a0c750f3a858fc13be25ad1aea8273c7f5a27d50ec582e2c14661e330f398592c179616ab0ed5876cc1496162b16ae8db742c5e0be11aee85f4c42aa3cdd0ba289d04180e0a09050d829ac2b0e089304c1881b26bbb39dd0504497763b421e909ceec306c1436086b053585dec2b0e30ec9b6ec309413b20ce90ee48ab4265bb1d7b05438c3b279bb1da1126e89d04173524dd861285ffc2b3209990b64833a413b2162f13a082dac180e1e9106ac8855440d92d5d8bb8858242fc20b4504f887684184a0aed067185ffc2fa6249d1ff68240c3f063da5050e8e894102a162f04c18ba743d220b6b0bb585eac3f560a870bcd8224c2b320c930b648204c19d21f6905d6877143e4a15dd05a94ba7619c6081106ac822d413320bad05cd8204c2f560c9315204927610020aed0fff875ec16f617ab0fd5859ac16d6161b05cd8276c1ad61e9105c085c042bc216c10b8885b443d12092d1a0e87bf4146a08e5057282b04143a16c90f5487da2683b17ff0acc826642d921e591a7687da27fdb08010bff893b4180e0a070f038241c2f561fab0635829ac3d360a870bcd82f6c19d630ed0acc826643d2216c9040c82e043ed21e590b808d3b6155226cc9276ca5b461da206c9476c21ac3bb530ed857685bb419c61efd0ffe8200c153a08930fae8314c143a081305e482b942f86179c94b6c2bb42dda1fff054385eac2c360b810af085b443d12092d103687bf43ffa0a35054e82b943eba0a1c9036c95841a853fad8576830cc3e660a3304598762c185623ad852a8315415ca35ad840a828724b5b15f30ff9828cc11660c33042589f525d5b2acd19e68cab462021da11c484cab645d221f510568e114120e0a6b067587684786130ad8f8083002415b1da11ac885bb42ffe37cd05c882dac2ed617ab0fd582a1c2f36262d04e7889c42dda17dd0bc182a7414ba25389316c2004184a1f850aec87b246baa15f30ef9828cc3c660c330f0585c043dc227cd064c4df367e7227cd8f7e895843e852bcd8b7282952679b3b410bd582dac100217ff14da82e04139e17011aea8eb8418652ecd8ac3829ac143526cd8f378781414c92acd9bc6889343b420c2505768338c2ffe3b410bd582dac17220ae114da8273c3f0a15d90f648d7542be61df31ef8828cc3c6608a9048582f2c2d561e0b1a3a832643bfa15fd04098340c1439224d90fa87684612217ab12b08a132709b0b110b174a136150e31010ef085d0c5a120b909bc6c2bb42ffe0903177a8582443ea2f0d1aea896d47b4a09cf0b1785f842b06163f12b08f594143a0bcb05198762c6a7209df0b3082e4416d60ceb0bd5829ac150e090716324bc362ee216ed0af987fcc146608b30f398242c109609f115fa82a742dda17ff0ed0877842da20b9105b585dac19d617ab0fd5829ac150e1e6b04838c40445d227f50b1f8c4c418ba0a5d056049fd66a7237309dfac22c42f812bf5861285ffc2d060a830b17858fc13b208a90b088271418b121f58ebd85eac51d12ef5861285ffc7b6a15f30ef9828cc3c661e7304058242c179616ab0f058c6d4139e1f850aec87b2442aa1771061282bb42dda17ff1e3a828742d3a15fd054e82c6419320a830bf4827842c7e08a90b0883164138a09f09e3ac7aa43b42347586128338c768217ab05b5876441722081105708f7c419320c590efe8571410253db58bff8d754636a09ce92dac309413b230d094dac7684410131b58ed082f841722274105b54dad61002))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x27410f8d4a61e2e221e9098c3c28cc6f6121878b99859ca7d0f1e290ef44ba1e18521de89b43c30a47bf52687860085bb43eaa280705d0877a42bd225070bd5825ac3af60a9d0f8082d04190608690b8887a442ed60ceb0fd5829ac17f609071d3d4941e180216ed0faa82dac3bf60c070f0187c0416820d430f488260c19061711054e835ac3f560b7a9c03c58a43bd128078b7687d543e36089b064d85eac3f56086b0ebd82fec2c0e39fa9efdc776c10d60c9b05d0877a273f71e03054e8320c1a8521fb84008309417961fcb0615828cc1a6608b30b058762c18161f330bca830542e021ee1107dc326411321ed90bf44ddee15da0bff050e82af417960a3304954f5ee16e22d7b8b68828226af70c250aec8572419d1297b8faa85c1c3e0e1fab043582fec2c0e3a7b8f018350a54f70a65193dc25141411227b861285ffc3d5e0805185d491ee100209a116904a1ee76620aec983dc5dc4184a15a11ddd827c43c6239e89dddc2004184a08490b38879c41a6209510b80496ee184a30d50424835443ce121bb86438238a7d7716ed060382c1c3ec608e30ba9859741a8522bb86ba8783279770c1b1cee821ac2ef63a529c5dc5eac51771d7b12b04c2ee2ffe30bd0f574fcee63460c24979dc5ffc6d6a1eae939dc30942bb20ce9047485724139227f0969dc5bb43eaa0b3b0f9d875ec2eaa16b5068a82a725c770b3917a585824168a2ddb04ba8e0ea44770b75067a4f0ee14ca28ed17294d0ee1722243b8f2085a627077204b0b76829ec12f617ab0635875ec3c0e0a9d12b08320c2e8523db850887cc447152ddb8400830042ee217ff0ff7876fc617a36b305528ce6c45d209b71dec8213476f20cbf05d18be6c2e861e6312b0875ec16f617ab0fd582dac15760a470ac887b4c102215ad0b36858fc170209410b2085ed475960c0d049689e2c2d52225b0f18834c46601225b861288e2c14660c730af98ceac11d21f69045c85c9410e12f9b8bff8260c3d06162f1d65858fa67370801057685bb42ffe0bb5063a87e0c1486163f1d658b86c2f561d7b054382a744b7a1f5d05c08f46c2e020c15055487da417920a1d0be587f2c3c660d330f59835cc6a02331b850887cc42f813d1b8619824cc3e660a330699822cc145609ab06158cb725c37166b05b58586c17760d0705838b9ac5dd608010bff82e042e020c330499828cc1a660d731a8082214136e084d0f18832fc3fa20ba30f448358c125a0bc316748ceac15ca27f09775c20042d820a0105548ddac3d2217ff0442826dc109a0d31065f87f4417461e891955857d41ac5376b860087d543b4216410f4487ab417461ed306b18591c3dea086b0f75876ec1362098c9735c20042ffe15ad0fa98358c17861f2314558221414020aa904db834c43fa21e8904968ceac14661e7311c5828446a0133ab86128338c18e615f30ad5823a43ed217250f9285894124a08710f4985ce410263bc904bc4caae10220c9111c582b04146616c90af987da25157080105e187c8c7c560811064882e043fa217010f44830cc125a15f5051989e2c158215f30b5485b243ed13e2b840083004184a0ce30f4882e042c8217010f44830cc1266092d0519834cc59d215f30ad5826ac15ca081313f88311411d21f250f494f72e180216ed06108288415b20a5b0b2d87eac10d60b7b0f7d85cf415393acb8612827643e520ac50474857cc14661e7304058242c6a020be91fa5c784417312f4b861285ffc4c962a4b0edf8c2f45f26162f04ec87ca411d215f30ef9828cc3c660bcb0b55858ac6bb9264b8bff87fbc5497097514258ed0244973fad0b804f12e768217ab053d823b43ea621529425c5eac14f6204b8636823b27f17274104ed4be2e5ca61da3054e49e2e15da3f4915f98f3f44311238b8400830cc2d661701060a8e58273170801060085ffc110a090504db879bc109a0cbf05d18edcc2f560b6b0b0d82e6c180e0b07187982dec2ef61fab04358291c1836159b05f0826642b3208190b648766413061ed305a1856b42cda0bb50b1f8282417021e410fa0858243d121e9104968204457e608150b5487da42be60a33061985acc2e020d310be04afce10020aed06718fd2479fa0a1d1979828cc2be62ce90fb4827f4155208130b80826ac55e70d3304994cbce10020bff06198592c2e561701044183054116930f38b76895841a860d6306418348c15393b738ff587a6c3af616fb06238958417c23e73043587e6c2c0e313304cc4f9ce180216ed05ff85ffc3e0e0d63069182a743eba0c8306a187b4c140e09070ad6859b43f560a6b0b1f828242f360ceb0bda894e4133208190f20876643d2208110b2c8fd242e7a17e51c4c4dace75260c5318a9858242fc20b45121989ccc2f561e9b1059821ac17462e529059c7e6c3bb609991c19829924e670b9b04ed8301c160e099905328e94c3f8a25338bbd8206410d6159a9899c350c130608189f19c2dc457a209eb0ef587a442f56086b0f4d8776c10321e590532490ce3ffa33d29c19c7f14103128338b76827ac2fd617ab0535875ec190e0a9d0ed187d8a67a70c25067185ffc17463ba31729821ac2b361f9b0eed82994198a1fc50be2858bc10321e6f04ec85a643e5216c90474857cc4b7a0a330ebd879cc1016090b0b5585eac6a020be905cc8204c13d60c1106228ff8c59b209b698a9c2e8c42a73e5517294f94e2f560b069729c5dec3e0e25610fb14e94e4ac21f630ba98350a44a716ed05048306c10d6177b12b087d8c2ea61da31f688350a5f271d991fc14de4e2fc20b4504e88768416e209eb0af585eac3f560a870f0d87a242d5a089290c9c2ca42b313e938bcd87eac2bd620129349cce4414113a938bff88d8c136e31131d8985ef44e8228929249c5fac14d60c869449c2c1c4b8608e30bbd8588c10d627138f438224a76273ba3044985d14100625130bd582f844fc5251384f582e6c7fc62ad49889c5f84168a22e914f189f8c2f5609eb05cd8341c160e3fe3129c8200c148608e30f91827444027) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2db70fa54fc7e17fe1fff0ad08feb46a1e1d8b0fc58212c14661733045982ecc2c960bcb0b95859cc3fe6224f1f8782444166a1f35040a8220a443f0c330599828cc2e66174b05a5888ea503f1f050ac74c07e2ee20c250619824cc14660d330639835cc13e2084906a8831c25bdf2561131c85d0a4bdf17b518574e7be3ffe29ef84428299a63df1fff0f828259a7ddf0c4117b8829ca6ddf0aed061987ccc146608b30af9830ac744a357b050e493be1a9a258e9c77c200415da0c3305e58dfc42e012f6f8fa887b84139220709db7c5bb42e860b430fce89fda7adf2a710f434b5be2b0615b49ab7c2b344adf374f04764e5be6e9e0d4d04764c5be2b42216f9f9d8f9be2be617f3051985ccc18661e730b398c1ea44df17ab0f8d8e01a58df0a870f4385eac10d61f1b0bbd8e44240df17ab04ed4febe169a0bb697d7c5bb410ba1f9d04294eebe14fa39d7053e8cfda475f16ed0bee8760a5b5f1d7b054d8e4424b5f0a870f438a6be2f56086b0f8d82c1c2ef61f6310178238a755f1f5504f582eec14f60b71145785db2695f08e314d18e2be2c460a9c9457c77d4135930af840085dc4184a15a105028feb46a1e1d8b05c587e2c10960a330f1985ccc11661e730b798292c2ce61ff318a7827c24c5f159304714e8be16a21e709517c350c1726297a9117c75ec2ef617ab04358276c3d0e0a650ec98224a405f16ed0ef48fb3c2bd137cf8b76827ac17d617eb0bd5831ac14d61d7b054d8321c3bd215e90fb18238c7d9f0d3d05ae82a726d9f16ed04f585fac2f560a6b0ebd8321c153a0d2304714933e2c660b330f1985ccc19960b4b115d4bd3e4e8209ea9ba7c29ec3cf6097b15a7c5eac10d60c6b0ebd82a1c3e0e1e0710184e53e184a1ff91ddd4c53e109216710f38825441aa20d090f0485c042b82318e9127c2004184a0aed12da8e89413b23d0f0b804c13e166217009027c79f441a232110bd5875ec5a220c9b054d821ac18d616070443880c24b1f0c6304768f4845ca5318f861282bb411d21f690aec87f2415ca1d9d051a4ca3e16d61f6b067585eac10d60a6b0ebd82a1c3e0e090710184fc3e10020c25060a82cd413821ec1047485c942ce13d0f867485f241439350f93388871a4a1f0815060a8dfda521f0d3306a54c43e2dda1753051e82e0a5c1f0801050082724438e353106744c83e10020bcb0615828cc11661d8b0f9985c044ce20c151e9b830da5fef3e8904004dfde6c4e0a1c93fbc7d542f261e0295fbc31d45e2133f785ff85ffc5a6e1f151a3b8a1dc3af60b7b0bbd85eac3f56086b0b3582dac3e3609db0fed829ec1ad60c1b0f4385ba4620235a917bb82efc12ea167e97bbc2ffc78ee087504ba85bfc3eaa0a091d3b8c9dc14ca1de10f8485a243e8a0ac1044982f94159a0c6d0bb64e9de770e2a779deb8300264ef0b591dc3489de186617009e3bc2ffc2ffe26969a3bcbedc436e2ab7143bc2ffc7f6e1e7d0b7f4fede4b8e16ec97dbc2ffc2ffe177f0fbf8207c177e3d571da88bc425b6f0a330f19830cc171629b79f1c8e9c4438d21b785ff859fc62ae08330ebd8c1c4406d2ab78ebd85dec2f56086b05b58276c18361e8705c88c4046b5229809f9bc75ec2ef617ab0435829ec3d0e310116a048cde41f60c249e9bcf8e418a92d379eeb8af5c5fae34370ebd85dec2f56086b05b58276c14f60c1b0f4382e44620235a9101b8a602686f16ed05ff82a7476c20bbd05ef480de185a0a2d0fb64bf5e17fe16ff04be8777a77af1e210b884af5e17fe09750b3a82f7a7baf0bff0bff87dfc12fa09de9cebc30042dda0ae91bab82bf469ae0a431da88860275af09f3068582ea418b122d786258272c3e5a0a349a6bc5bb43eaa1dbd054e875ec2f561dfb06148580a6eaf27970bd5875ec150e3101172b8f55e17fe17ff0bbf8ed843efd39578f0d87a2252af0d390fdc4c55e17fe0c7f1db0859fa5caf16ed162b8971a4caf0c010f8087d042e221e890fe28970258af0c010b7682ffc2dfa16ff04ba82d0c120e0a6b0675886024f2f0bff0bff82dac13d6161b04ed829ec180e0d0705838761c552e16ff0bbf820cc12ea2c20934bc79f43efd3a978f698224a552f0c010b7682ffc2ffe1e7d04d387b5c121e0d1f06af859fc3efe33c70b048f79c17be26e70bc687f4c3b7a3fe7054e83294168a0c890b4487d1416f6177b16a087a442eda1fab0435821d43e020d6b052d8566c3d0e17110ff489b8411253fe785ff8fc9c5c4e0bb7195382134195a1ebe91f3c7b4416e13de78b76859d4177a0b91054e82a242ef6086b0f438c4046dcf094d067649b9e10020c01061285bb417fe1fd30ede82a7416f6177b0fbd87eac10d60c6b06b58296c19b6159b0f438356c5c4e0bb715938fc9c3d220b9105da821d41a7e242718d382994128a0b450b4487d142b5e09390ff48224c3e020b810b8885c047e0208d9061987e242ea60cd3051985be42eda0c7306b782b343c621ebf14d3c234418e131a786528929c2c523ca70bb18ca9c195a15930f914ca9e694e0c009153c788c11253ca78600835b4694f1f410f444929e11a60a6312e08214c112520a786a685d8a7e4f0b4106004bc9e2eda17630b698ec9e124608929593c309417fe0c050ffc856bc1ade0945053285f144b82089304918214a5c4f15cd18e34d89e17960c2b0519822cc3b161f3310e34f09e3b1a0b8d052685dd2484f0c25060a8328418aa1d8b0fc5828cc2e661e730b39897a4678133c78b76828241836086b0bbd8971e3b7a0a9c9ce3c224c538f0c6d0f694c71e6fc60c0090e3c20042e023e3915e64db1e2fc209989363c991c1a862f470ef487c6c113628070bd587eac3fd61e9b0bcd82824103220e897a3c30043eaa2147050487c0418521de10f01877ec17f617ab0fd5825ac2ed6298690a3c7d543fd617ab0efd8f4424c8f16ed06038581c120e17ab0435829ac12d61feb0ebd8326c19d60a09054e857a414d217111dc3c77843d212b879ec389a1a670f16730b9987e2a7b0f3687053282d145d0e) (ReplayFast.packedGroup 6 0x4a010476833b414120a6d0556888a2c6237e6124a082ffc3ffe7e2129d09404482220817060b822146e9e4a011dcf833b414120a6d21205044617fe32690b7f822147ad22dd10476833b414120a6d055689882d42339090bb48208c4fe15211a8f083004dc425fe124a082a0498237e2129d0940445f020a7b04bd85eac18d61feb047599702a0230bff0fff8279c64d20d3eaff0c7ffc3d6e1db705338245c156e5f813df0c29ec12f617ab063587fac11d63d80b1f0d7784ba0143e18ae682b34156d5de184009e6842be617f3051985ccc18661e730645859cc2e020d4d3f705478683c20a4d055b507862d9a3930bf70c20042ee20c2505769b98468fe5e6104f885824109216710f38828c43b821e5105a88354410aa08e50572828743eba7e61060085bb410da08ed053d859ec12f6157b0bd587eac18d60a6b0ff5826ec3af60a870b5d8781c2fb6516134b090d8416ca1f650f4650d8614120c010b7682ffc2ca216d704eb8255c101a0a9d042e8c4c2d2c31f2f1ad485814175d51618616858b42fea08bebf30c2a0418015e6192f483092dcc30c013710821b411da0a7b04bd85eac18d61feb0f9d826ec3af60a8704758781c98c20a8133d05318618020c250b7687ffc16ca17650fb285b9c3e6e1eb50b4687a348f820b110451828c41552082f2bd0c2b143ef167a185ff9f884e7421eb70edb99684176d73a1aed094e8617fe1fff0b3f8c9a417cd5da185ff87ffc8b420817060b996864ac23130a2d0c76847b0179a184008309415da0ce31aea8d5ec11d20ce9139d82874195216c90eee87aa42bba09dd042a85c0411ca0ce504ea85754186616330499828cc3c660d330bd9831cc2c160bab0605826ac2fd21f19069282c94144a0a450b2282b4410261e71062982d4c2b5a0d4d0476829ec2cf6097b0bd587eac18d61feb04dd82a1c2eb608eb3710830043ffe6121349087604bc4169218fff9688417ce2f690f5b584863e2e1ff72d105f8863ffe5e21b0208319adc430bff0fff87ddc19de0d1f06738c9a4166d5a21860085bb4141253c1221082b243c1e08370afb8221412ee08930f118274410f1442185ff980843b6e0bb70f9b82adcc702356eb010c2ffc3ffe47c10ed08205c182e15e70fb3824146add47c1860085bb416ca1f650fd785ac43d1953c18fff9b704cb8216e719d087cdadb831fff0f33820dc110a28e0b2e0c2ffc3ffe3d812b205670610020aed0ec58212c146608b3061982f2c3fe6247b11df53b0611d215c10b3899b063f127ac0a360c2b444fb17ac18424827c2b5830a450f8c5ab0610020bcb0615828cc116615f30f99891ec2e0209c906745d30610020aed0ad08295418aa0ae51c77828cc2be608e90eee82f046fed7f4185ff87ffc70fe1f210ad08268448f60c330499828cc1a6615f30b058302cf2820b4d0f5b82cdc3b6e0bb705338245c106e1f3723c05e506180249410540905029283168106005c50614fe1de7193485ada82830bff0fff9710418ce0ce705f395906102e0c172320ce7bc14ce303f1dcf928046e9e0c6d0504909064b8229611a485710617fe60413220859fc64d21eb6b220c2ffc90820d1f05db9a106110a37d0a420cc9a4166e1db723c05810617fe09d719348245abf0308ed0636823b419da08ad1cbf8b3028f030d4d193498e046e9e4a01181f8b30411d96381861282414160a09370f1b87b243f0a17690f9489fc42fd215fd058c5a6066e9e4a0138c0c33b4a3030cad05045860610021771061282bb417fe17ff0fff94004ba021f4f0b3b8271c139e0d6705e785f3c199e0949051c820cc2f6a3fad1cdf8762c3f16084b051985ccc11661e730f798592c179616730ff98893c6c7e307b12f787e242ce21e710b1887624131217010fc087da42f521ddd04ee822d2ba030c2505ff85ffc3ffe15d91c3f8349c2cae1ef70f4f85cfc147e09ef0b1f824fc13ce0d3f04a4828e410662dff0f52891fc68fe0c6f3500cdd3ca8014a018ff58306c143617ab0435829ac180e0b070bbd8561c4061540186a6893bc18da267ebc00c30043fd617ab05b59c006473e1d90a800c30942ffe27ff0aec8e1fc633e163e93ffc2ffc2ffe1fff04e78359c12ea0bce96ffc97fc138e2ebe92ffc309417fe17ff0fff8576470fe0d270b2b87bdc3d3e173f051f827bc2c7e093f04f3834fc48fe347f14bf831ba41ff08ed0676831b45afd377f853d825ec2f560c6b0ff5823ac7bd20a0896bfc32b4115a3c3f1cbfcbb341125297f84828dd3c44fe0a650be2835344cff0ced12e0821ac18c62e52913fc276c3bb62b4f05ed4d1fe7cde273a923fc88fc196d387f840082bb42f6a3fad1cdf8762c10960a33045982f2c3fe623bf9abd823a419d20a1d04e48a882737f08011a9c8b9c42e0121bf85e28fafe18c63c3a975fc2ffc2ffe1fff0fa7859dc139e0d6705e785f3c199e1dcf0bda8feb46c7e350f0ec587e2c10960a330b99822cc3ce60bcb0b3987fcc60f6224f06a78253c120a0c6306a682f147875363f911f828da4c7f22830afe8888a547f084917084c8fe13b60a64911fc2d3464d13c3f851f827bc1411343f9610890fe2dda1f5512904a0fe3f56179a981fcdd3c407f0d4d06764ff7e18021f111befc59043d1127df8fa28299277bf0a6504ed8576c2f561fab0ff582e1c14120aad04294a77e1ae62af310efc79cc1ae60a330699857cc3f96224e956fc30943f1209310b384f37e18e61673051985ccc18660bcb0bf98893a41bf0c0106108208413f1375f8b768573411da0a7b0b3d879ec12f617ab0fd5821ac18d61d7b0ffd82a1c17f61f0717298781c4ac208e3142f8250c621e0a3d0f418917e153a385f8b118224a50bf16ed0faa8c58240bf0bff0fff820cc182e1da105db4ee7e2b9a256e95cfc79a463dd339f8bd587cea473f0a410ac84f67e17fe15af06b787afc18c6172310534c67e17fe1fff134f8305c3f6a09e6934fc2ffc12ea0875069f4ca7e17fe1fff04b3825d4149d349f85ff87ffc14fe09750ef34c27e2e96)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1fcb04748d5ecc8d14e6985c8825347c815669956f827c2ccd30a7b06038d22419d95a698fd585d6ad4d3086d1277529a6160a09050597549a610020aed0639859cc14661733061982f2c2fe623beb234ca8841439446984a68a8e2f0d37fa933d48355c17ee0bef05cf821fc2afe4550bfd4c3214132e0b7704778587c3e3e4550b3d4c20042ee20aed3af8858d4f5520d01058085e443f220851046b8335c2bae0a710639859cc1466173305e585fcc3f1608e91aea8d5ec152e0a1d0b54877742d2e08550b0283394d7a21e56bd54c200415da4bc90b328799412ca0c1d0bcb87dbc3b3e0a5f0b2f85d7c12020bed042a8762c1716178b0fc58212c14661e33069985ccc11661e730f798202c1216172b0b558782c14961e8b0b3987fcc11d20ce91aea822bcf2520a190b0c85fa4186a3f3b049696f22f2531771061282ffc8c52402904f08786413e21f893a14859c43e0609890f1885624c05146298bb88309419c61dfd048c8204ce85209f10424879c416a2099f05829af42e853177106128338c3f121dc50b38822943c6209890b29980a610b217a8a014c5dc4184a1f19061a83494148a092d0b38827c43c625bc98bd785814607d4bc9840085dc415da7f092164835242e920d770efb878042fda0ce90af9877cc2fe61ff30519878cc2e6608b30f398262c3c16167304259cb2413e22adf0f0a8315410aa09d50aea85c62e5930c2504f0829141a3142c98bb882bb419c67e8920649bd243dc209c90674877cc3c661e0b0b8c834642efa0a8522a85032619c61fe30bdf91542de9308010bb88338cac920a85060f833c42de259c13a609252410aa0ae50672827542baa458925e8828cc11d20c330f3982f2c2e021ea91e2052526c29208e91abd95a22c29315f30ef9828cc3c6638ef0f05857f445815649840082bb419c6455105be85df415ae09ed2a2495a2411d215f30519830cc3ce648090b8055126100245890519830cc3ce617012dc4859cc2e6617f30fc5823a46baa08550554826bc19ca096f0b029af44157d5b89840085dc4184a5e6104f882784148a08490f8c859c43c1615c10f19877cc11d145898bd9831cc2c161d8b062a821542baa0ce52f3887c62fd13177105768338c3d0a0cfd22a855a2610021771061282bb419c61ddd05e09ab042e020a1d1820830cc2c6609330bbe833f414661e330699831cc2c16158b06b98785455be09f104f096b02fe130aed067187ffc103a15e30ef182f5c13fe0a172bf899424146615f306748d7542d921daf05829280444fe374f06a69c0c2ca1308010619879cc2e0248092104823a46baa25b50b9482aa43b5e092f05b7858142b060b1105e282b6418b617ab04ed877ec180e3b6f0532508262fe61ff30b99822cc2ce6084b183d8215416de0ce504829a026d7a209bea404c20042ee20c250ee082f0411d217f30b99859ccbcc274f0abf8c5b9413922f6f0674826fc2be617f3051985ccc18661e730b398c1ec16de090535e85d7c615da0ce33bb887fb4103a15e30ef18575c17ae09ff059f85ed4ede22e71170788fc43b1576f1840085dc4184a64f1062a8762c3f16084b051985ccc11660c330f39859cc3fe64ec10b805d3c613e208490b38593c610020c150b80830cc14660d4d0af98762c6baa0a550ed783394160a4f71b4c0826faeee30801057690cc4c4e266710af9877cc2fe61ff30519878cc2e6608b3061987ecc3c1616730425959c42f6a39bf052a8b9c41a9217490672979c416320bd5068c579c6184a0d250fc282914baa156718b7b942c2cce308010576823a419d235d51abd82d2413927db0b138c20042ee20c250576859943cca09650fb78767c2d3e08550bda8762c17161f8b0519878cc2e661e730b258292c2ce66bb104f88278410921fd50684879c2d7631771061287e242ce209890ec482cd2fb630801061282bb419c650b10bda8e1fc641e177d0fbe823f419fa0be30571952c4178217010619824cc14660d330bd9831cc2c161d8b04e5835cc14aa0ce53e58827848d823640be58c30942ffe7f310f8c829143e5954b18400831543b160a3306198592c2e0209c10b9a542c63dde1e3f061f97402fe63080105768338c3bba0bc10b809ab0418660a1d051985df411fa1e3f062585ed410694331840085dc415da0d01058087e4410a208d7052b829c42f6a0c730b39828cc2e660bcb0bf987e2c11d2357b062a8777414395631840085dc417fe1fff22a88358416c217610fb08791c1a8e0cc70be38309c2e4e0aa704d38580411e265510ad09b5449ba148318ff283152e06308ed0676829b44b820a09043582224128a095b0fad8b94c14ca0bb9067c834e2d7a30acd34c052f46184a1df30bf9878cc2e661fb30f05859cc95a14dd1861282bb41a9a6f5105198242c17960a1d3a6898b443be617f30ff9878cc2e6608b30fd98782c2ce6084b042a8315419ca09d52568c7c641a4a1f852ea858b4611d235d50b548771c178e0b0535005d34615da17e50eee820543dba09270fcc821b42b8e08ed0ac182c4414f6339f0eda5bd462be60c4b1aea8771c160a303f1ba7824b411da086d34c08249c164e17b5067287f52baa30ad10f385b5462bfa15c91abd8e8c42e316551911f85d1a8aa37f412ce09254417026050a4a8c2004184a0bcb0be587f2cd5820a330f19834cc15420c730af98582c15160c0b0474896d4178215c10bf48215418aa0ce504ea857543e320d250b3890f84d0a26e612e805a14617fe1fff0bfb85e7ce281605185ff976443b9a17f70bf785e7c3f7e0a7f33c8c30fc8f230d4d3dc8c21b411da0a7b04bd85eac18d61d7b05438781ccb415d9186009ca44e9826e910f909264415020d4d371092504982149918fff87adc166e0a67048b832dc1a9a4a90b748c2bb414aa0c5505728287471de1ddd0519857cc11d14a91bdf08de02e5230bff0fff98f843e4215a1123d830cc12660a330699857cc2c160c0b290887dd41a9a6e21318887adc106e1f370edb82edc14ce0917065b98e046e9e) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17ab060357e161a9a45193dc88563cc3026579185698e12f70b0c730ba59856419ea738586b98a43c16e96385860085bb43eaa0d4d228c9ee442b1e61813642823b419da0c6d12e0821ac2ef6256105f0962e417221e41214285eac17760c070ba187d0c10061ffd04d68224c153a0b450b419f6e2850b1feb054397216bad20a08b642c29ec12f6377f0bd5831ac12d61d7b05438781c5bde1710b842d1e442cad50859610824fc3c0e0d4d043698ee2de0b0c2505ff87ffc3bfe15a704eb8347c2cfe16ff060b83534ec0a1ebf3c82834fc10da43f904768293cd2f20bcf0aec958c2f20b17710bda83054484e0c550fb88762c3f160a330b99879cc2ce66df8bb02c309417fe0ce53e02834fc2f6a2427052a8212416a21f8b10c3879c2f80b0c0105ff821b487f208ed0527825ecf7c20c6b0475829042b220b110f17896d445e26478bffcc2ffc2ffe1fff0fbf828e42fcd57f985ff87ffc1a3e0a39067356fe617fe1fff04a3828e42b4d53f993ef8224ac7f30b1116b750fe610da08ed05d09ef82dbf3177105ff99c6467821e710b0487824121264b9050487afc3fd60a1b0bd5829ac14f615872fbc53be6b4d20bb8bb7cc2004184a1dc105e0859c42e4a67191178823a2e5f308012e7c8d8442e0142f9ac7485d3af9f30ba11958573e62ee265692b34533e6116616e517a0553e615ca0ce51bbd90ae41aea0a33389c831cc199636110f19825ccce315f798526833b411da08ad161455de615da08bd065e82872f6f3080105e587f2c18560a330699822cc18e60d730f9999c648ed14d798bd5926e2eaf30a7b35f4879eacaf30a4d34bc883faf2f317b51fd6971e2d2f30a7b0b3d85eac3f561feb0f0d9f9e614125e79865682d143fc276798fe887a22acf316ed053d859ec2f561fab0ff5875ec2d760a09054e87f44195a3ad0ae3cc5ed46a1e25ef0fc58861cbcc1647986128276490122ad1042a5a1e62d1209aca43cc75ec150e3130a83cc5bb43e861743040187ff43d060a833bdcc224c7ade0a9cb3dcc2e0445f947b985e587f2c14660d330639835ccce325118b1dcc31ac12f608ecbedcc2a1c130e17ab063582e6c3b362ae0b2dcc7d643cb217430b4c8a0fc140d49b986039bae2e373394f272c546e66e9e4a01194782e441a9a3e40b75cc240c2e854eb9857687fb4f47156b986128f8e41866301f051987e2418e60c70b95cc2cb4161152b98400830cc7d1142b985768252c11960bcb050e835d4e27154b984f0992e6184a084905a89bce2b17316ed05b5833ac2f560a6b239c582e6100217710f708278466016f398596879c416120a730f1987dca8e731d7b05438241c64e16b39b38c879c2967309c90f7083462a6730cd3131058ce611a20a711b7485ae2ba730bc5331c5b4e612965e3906a55d4e62e961f4b0519878cc3ce60a732b1c5a4e63c6a09350bea5c4e615da0cdd056e8783282730bcb0fe5978e614660d330639835ccac7367190b38598e614ca17a11c405e8e615da0ce305ff85ffc3ffe081d04618330c158616c30f618578c3bc61da70bd382f5c2e1e1f1f046f855fc13fe15ed0ef6857fc11fe0a17041982524147209753eec85f7cf7b3094d2decc5e84d7b3370913d89cf6611da2cc1067658f662d4208a10b805f766b3b217b704429d7629bb30a611f985d7662b9a374f12948d9a43b423490acecc3094a3b20a05228c8593aa3b34b590bda876542d2a0b3f366c829cc2ce61e330b9987d2c1a567cd905ff82c14120a0abd0ed79a96416dd7cd9b5e898664137d6cd9ba6c821b472dd74d9840082ffc8eb21e7304b9835cc14661e330699824ac15160933055e82414160a0b6f0ed799164ecb21700a3acc2414160a0b6f30ac876ba96b30801228c8593c2b427859048282c1416de1daf352c9d964c2b2097306b9878cc1a660a8b0499991642e0161598bb899c643ce2167106a8939663c6209f0bb2cc77242ea21eb90f3887c2cb4b32d31338c5a96610020c730539828cc3c660c3306458222cc8b217010ee485d443d716459869882aa42ef17859a5008dd3cf6327e990b1a9af44137e0ce524cc99e64ce321e73051985d2cc3316799840085dc43ce2167105a8966642e020c330b19824cc14661e3306998762c2b160d730bca827c455be1e14acccc34c4d4d20b6ea4ccc29cc3c661f4b30ccc23d4125a303ebf4cc2004167e62990639859cc14661733061987e2c2e020c152f0c85e5419ca4f70b14cc200491321701060a96264ce321e7305198762c2f2a0ce53404562662ce20d312b8c522662ee209330699835ccce3216713b8c9bc6613e24f198b0482822ee331e312b8cd500416dd67198bb899b0418497b198b729a024d6331f510b7a87d2c3c660a7332b49f4662ee20c250fa8879c42dea1f8918c385d2a8a331f0505d08813ab23308010619879cc2e0251198bb8979843ce20d5104f857866100217011f1c830542f2a0ce50526826faf4334c19310c82e42d4331fe5250cc5cc42c1a1dad180f58866149a5f81053d85eac3fd62980a60cc2dac11d617ab063587fac12f60a0906568293419d97019861287b6475ad60198b768770cedd215beaff4c7b842e016fe98fa18581c120e086b05358326c19d60ba11e085afa62f56086b0ebd8326c17422d10a1f4c2ffc3ffe094704ba8569a9bd31fab0add5d7a62ffe1fff0bf3858bc3cde1fa905e2857e411b617ab0f8d82e842bd17ee9860085bb411920cc90f745dba6149a158cab74c30942ffe0ab30f058292c2b960c41119b90ba4146962e98bff88b5a85d31f510b2287cb2b9d309511f77995a299d30c250bff82f2c43f60a330b2288b5ab1d30c250aec9e1a291d30b890519823caa1d30be9052c583a6184a0bcb0fe5828cc1a660c7306b9879c43f122b40a3b4c79c4f6d31f510b8056da62e22377eb5b4c300476c239110f2087ba2c6d316ed061e878f42e855d698476833b418da29c0bab4c7fac2f566668b2b4ca8fc184945698b8885642f2d308010576879cc1ae60a330699857cc1266) (ReplayFast.packedGroup 6 0x30d52bbc575d62ee20c250bff85e34109a0cbf22da9db14c8ea1f430ba1941e490f2158304e785eac2c5e15d90efd82c1c50be669506b187abc11460c630f64879bc3e520ac505b4857cc14661e730645827c43c621f78b23ac30942ffe0c0705038581c2f561fab043587a6c2f361f07272299a54139e1eaf0aec87b2477b2577905e5830ac146608b30af987ccc16d27db5840085ffc17021de10b80856441152384ca2dac30042ffe163f0bda93cd4183258b90bf082d142b221fc105c087904896a0a070b0387eac10d61e1b0bcd87c1c7fbe2539334a824b43dfa1eaf1dec95de43d2a0bcb05198b3a2896b17432f9a85eac1736169906ac85c4410320d6b0fd58266abe6b1d7b05439da529e6b0c01061285ffc139e15d90f8082e043bc209410b20980d43e8617430481924d4160e1f070bd5821ac12d61d7b054387dac4c724568a49ac5ffc3eaa66950f5787b24986a17ab055d877ec50be571506b182e4c11460c630f01879bc2d3a27f105b4857cc14660bcb2bbc8a50a986b0aeb041d826ec10f61d7b0ffd82a1c6ee23d612e6a8241413616035861285ffc180e0a070b038241c2f561fab0435829ac12d60aeb0f4d826ec3af616fb05438311c3c36179b0f83833accd2a15910f5785c443d921f8518ac87664aef20cbd05e587f2c10560a33069985ccc2be6160b0f85822ac1816170b05b485fa44fe20b190f1c877f418460ab8ae6ac5d0c4c727764a66ac5ffc13be17a10ef095a9417220b6b0fb5833ac2f56086b0535875ec3c7609070fa185d34547177558400830042ee20c25057685bb42ffe1f550f909de5413be47950fc7822842d426aa50ef085c04ad4a09cf05c8858cc12661f3304818576416d6176b0fb5833aced8a1e330699822cc2f561fab0435829ac2c7e0d0b06b9830ac3af60a8705fd878ec120e09f1131c87d0c2c5e09c50f088316419520a1d0b4e89fdc153a1e030b1e82e4c12aa08c112f05de562ffe15a133cad14643f1d47958bff9b99413bd5b95860087c04a5294b958ff58306c143617ab0435829ac180e177b0ac39da52eb2b25ef2bbc82f2c2f961fcb0615904e414661e330699822cc18e6087306b987ccc60f60cb0bb4ac7d0cb84a1742b34ac2c142e4608e2bd4ad5a9414121feb0bd58301ca1295295b24a8b352c52b16ab04d5828cc1a6615f3049987f2ca92b57791127592566e827714a24ac31e493ca0a78ac4addb1457ee3d8117668c4c2a12b0a09050d99c5414d676c515fb8561c62617715bd8a99c52ae2b17ff298a59c56141243153c005ec56d28a0a08ad8ac30942ffe0a050ed0826daa62b178d04268c3a2862b0a09040d8306c14361fab0435829ac1ad6177b0ac3898e42e2169159c3883092922b0c0135f29ff943e867bd90ef88584ce82a0ccd04f28c52416aa0b910b1d878ec1a820be10fd5821ac2d760bfb0f3d8a17c11da0b0d04065d05618021f5504a689ec419da314904d682e442f7617410fd5858ec16a97fe586008581c120e086b0535878ec19d60b910ba08253416a96be58600957943e8616070483821ac14d61e3b067582554ebcb174105c855796c5ca71e50fb5821ac3c76094d06aa527962c0a0d38b8f2c300417221de10ba0825541476163b0f1d85eac3f56086b0ff585eec3cf60a090faa8584c135a36e6b172c3004199a09e506aa858ec3c76093b0fd5821ac18d616bb05fd87dac3cf6088705c8823b41a820be1142f820342e1a0d62bbb2cc43c3b1a0cd30f3651d96184a1ec90fc2826e2d6cb08d3044952d962ffe3c3104db54d9677720c24b1b2c200415da15c904e48c482dacb17ff0b8987c4c2dae177f161082524180e1e07048385eac18d60a6b0ff5825ec19d64e68b732c5bb42ffe1fff04be909942dfa17130f8985b5c2efe081704a487984ad494265860085ffc3ffe7da53cd28207c3be216130673825243cc21f0104a68c52417221d9105a085d0416aa0a3b0f1d834ec2f56086b0535825ac3cf616070b4d9c7142e8609e90bac85c42fb4b17ff0fff87fdc177e0be704a487984d84a2036bcd2c5ffc3ffe62a50fab8303c2fce1e61228c82e9418920a090ff59bc94183556a58ba18301c2f561feb142682822d54b58b9104052a962dda09150af282a72c54b0c010b7687ffcfe4a08c9066487c5c3cce09490f30827a43e360c9b0bd5821ac3fd61f6b0f3d939a2fe4b0c01064091c92de4b17ab043587c6c180e177b329251c96ea4a0a4905d2828243fd60c1b0bd5821ac3e360c070bbd87d0c18c25024ba92c3184d84a7124b292d40943e85452586669c602f24b08010bb8835442ea23300b892c253419da08ed063690a144b8217ab0435828ec180e177b2312c7d0c54721742ad12c200418660c8b1e5885c02a44b0ced047682e4ca6717c258ba885c02b84b3c710b765b09614f61e7b04bd85eac10d60c6b0ebd878ec3c0e1f43223485d0aa04b16ed0af4877a4c6d2095d054e5bf16139a252906b88d2444d1167c58519834cc18e60d7330ac5af16199a4bc586769cf16195a3b40a9e2c59c4b9f2304ea1e2c200417961fcb0615904e414660d33045982cc418e60d730f99973e42e0171c584368253411d961c58b18827c2838b0a7b04bd85eac18d61e07243c5db1616d60ceb0bd5829ac120e4878ad62c28249c8a3d80a562c7c2c11160a330f19879cc14e66b38ae62c300411c20ce10ac85d3162dda085305b185ff4f18b0863054e56316180e16070bd5821ac150e1f0713178224afe8b1fff0f73935148aa14f45861282914a9715745861282f2c3f960c2b2aa2828cc1a6608b30424831cc1ae61f33397c57516aef247b93dbc535169d725778baa2c2c1414f155458bb887f2c82720d3304988f4c2d28b1feb060d8286c2f56086b05358301c2ef6158732d05391618020b450bf08564416220819121d569163ffe5f852522d1e4413cd72458600829046fbd62458bb8830cc12660a330699831cc1ae62adf338c827c43ce2167106a885cc494d1704586198c07cc08b0a3306398ab7aff0b))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6bdd0b9782c14d3016bdd8f6482ae297bb0aef042b85b7c2bbe665ca1eec5dc419c6665d05e685f343f9a082d057887bc42dc609e338ee888fc2d6d71ddad6e85e34fdba7bd90b6f5fb76109a1f3f376ed1e44eaba7cecbb6ec29ec12f617ab06358781cbe695add85ff87ffc81ba0c19355285e842dbe4791061f85ed47e3e5779065e82f2c146615b3062582cac17fa17d5041a85b942bc140dd861285b3c2bb27bd90b6f90324aef20cbd05e5830ac146608b323c887c2c2e9608ab0f9983534dcba1f3f061196572eabb097b06358781c3e8676ed0ba15657610027ced34c09b214160a16c10b5785c042ea24764b72ec339411ea0cf504688288accbb745d06038781c2f560c6b04bd93172e4bb0d7321465497618020a410f2085662f8bb0ced0476829b44f014c5d86a690a12e8bb1f430ba187bf41206223f210e90172d0bb5f81291252176aef20cbd0615933e450f5405d840085dc4184a769d3b62962542b065079343685e842c6e0a370bc6822dc13b245512bbc85f2c3f960c2b34a2878cc1a6608b305048342c1ae61f330b04827c4138a4e9d0ac88204418b208a91f4453a7614820c00bb4ec3534d23a451d314e85e84184a08b73556828dc2bb2429cb14ed88741801429d860096bb418021f550676823b417260a8906698224c4b8242850b43821ac2f561fab0f8382dac3bf60d6b0ac88a17c3c061fc10b888238c2d3a1d99048282c14170209370f1b89fc43d92228305b495de4466215f2b28ec3054bfd1451db5529e864dada5224b48ec30943e426aa53dec828dc116e15d904d0891ec186609330f99828cc1a6608b30af98582c18160c2b2bbc91e02c43b1f01338a50876a65a1f213dec921b42f1a4eed34569a1b4c039441d85e587f2c14660d330639835ccce320870b00ec3004d55a08cf2d76830943eaa0ced047682e4c19a6089312e082a1cf9da086b0bd582b7cbb5a1f070efd8582450be1e03047185a74120a0b050437832bc17021ec90fc2823444fe2618d05b488bc485994eed842691bb2eddb0a7b36b685eacbe6946edb4369aab499d95aed853d85eac12d61d7b0543898e43e025b68be76c33b4bef20cad1d3e533b6dada0ced047690a14172615ad066985eac11260b6b0efd82c1c2b0e285f05358238c14360b0505049f9b4195a0a892bbc82a542b2a083f0ac885f2c10221e330f25822d2dadb0a7b0b3d879ec2f561fab0435875ec3ff60a8705fd87c1c4c72285f18878358afcdb16ed0faa833b411da428505c98334c2f5608930efd85a1c2b0e1e030fd5829ac2c3a169d04038286c17060a090ecc832b4155e0acf1111820fad0db41c51bc0521b6875a4791355698604aef20bcb0fe5830ac14660d33045985ecc18e60d730f99952b4ce3242ad0f3891e34b15943ad86a69a2b4fd595dad8faa833b4172609ad1da0996b62f560bbaa2d6c5dc4186609330519834cc18e60d73338c8e8bc13e17eada3c89aab4119e638d1ba790a142f561dfb058396ab650be08e2b556d62e4972a572cb956c2004184a1f89265650ab610021771338c827c4995b1e712f309eda2a95b08010b04995a4e65a6714ac56c2e0415a168ad861285bb42bb209d90467830bc10061ffd04c185a0cef71772da9e282002ae5b0c01050485f84168a15910fe0879048969732d8b6085c02a65b0c25355296254f7b245cd0ad082284ce1a0cdf0467830cc2c6609330aec828cc3c660d33063985dcc2c160d0b06b98302c135667193a16835342ee26a8d0b049e86413e20adf394682414160a086f0657878c4534d742d861285e343f626fcd394682414160a086f065787b243f0a0b190bf487844d2296fcd8bb88309419c660b904f8829143e320c99058485fa4c6ca092d0b96876643eba0ced0409829ec18a617ab0ffd82e0a8b9b644d0bc694734119e084d3d0c82b3aa39b0c250aec93334184a6a8d0b049ca34120a0b050437832bc3d921f8530c69e86415be08d122c690b362ee2671904f8878c410e14ccd84269ca34120a0b05232695de4b69958cd8bb8830943d921f851aea88a0c2be61df31b778877c14661e3304f88202c3c1609e1119b56d361002177106129aa342c12664d0f6487e146baa22830af9877cc6dde21df0519878cc13e2080b0f0588cdc15c21ee105c885c04983216310608829bc4716083eb326de864155d464d85e5828cc2be6160b312689cec6baa4a68b126c32f4f4320a6f055787b24a6ca0b690f7089fc2c89b5b8d30c095de417961fcb0615828cc1a6608b30639835cc3e666719183d879c48f1a4a6928dc51e36100247b93e1256e36184a08cf0aec83534e51a638d861282414160a086f065787b243f0a618d30ac916363ce60b73051985ccc2be6160b050591a32c31b0c730539859cc14661e330b998202c3c1617f32346c2c6416d21f290bf45aa3618021f013d4a5ca36651e4a011ba788502851b177127a298714f6f16c8d85ff85ffc3ffe0b7f0bbf87dfc11fe08a7065385d5c3eae080f0ff78217c3b7e17e7238682e941892570da50082822ce1b63d9040051c36184a17ff2dca85824ca1a0bf93e86826dc140a6794be86c5ffc2b624dd90fc796c54b21a3ce8b286c5ffce21a690d04db56436651e4b64b486c2214119a3ce8b886c5ffc2b627755266a87c54cf2a680d3552998346b225894b306c30042ffe163f0bda960342f1a1f010ef095a9417220b6b0fb5833ac2f56086b053587c1c120e4c350fa156036dbea5374b406c30042ffe5d7529ba82514b9ea163f0bda9b7d4b17217e10ac887f043c8244b506038781c2f560c6b04b582f6c2e2265b9058282992dbeb08010bff8273cc3025779045e82f2c3f960c2b0519834cc11660b050639835cc3e666719183d8f0143ce21e6f3dbc98d942e0208410631832fc3dc21e4d2674896c45ca55cf5b7ba8301c140e17ab0fd58796c3c36175b0bdd830043eaa1e410b209c914892a15930b9187ab2deeb1f43283c921e42f560b5b0efd8a17c160a0c010f208590414f153758bff87abc5e76) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbff055487ca43c5e4413069f9ef841622239ea209c200417fe73e3131f82f3cafc65013b3dc9804e184a0c730af987c2c19d2172504929af8aafc71e510504832b4168a5be38bf087a22d7c708710f3c832e2e7c70cbd1ee154f8e120a0c630fb150f8e17fe1d8b0425828cc11660bcb0ff995de46baa79e3bf3c82f3ab3c70801057687ffcdac67ba306a487d24118e0ac7068b85c5c1aee1df70b3382524f7b20cf73e719d38c2f1a64e304269bb7413ed7ce38612828143fae4ce38ae68fda2e9c70d4d22719938e7ed21fd6a271c30942b4247912d81833b4f9da09f7214285eac16b61dfb060387d0c2e8646fd291285a241112723d053b8a17cd20675450f3b823443f0a4ac5065c5b58e10020aed0fff859943cca096504138289c172e17970fb78767c15ce09493dec8327cbf46466306a696c0ca7fa4a62a331c309417f20a053aec85cda94c7177123d1856848f22169f0bda85e543b160b8b0fc5828cc3c6617330f398592c14961673338c9aec43faa1e710f04827c2bf47178d2d8195e8c7ed21736abd1c2134f9da099ea3d1cc9a42e6d7ba3840085dc43ffe7ea304b08358416c21e4706a382524f7b2162706a696c0c19da08ed0496856b4f9da47911a04935e4850961a38bda87f942f297ea385768338c3ffe60a3066185b0c2f4e15d705eb8285c12927bd90bef83534a1466ca304269bb74137d6ca3a75c91e44eaba0b3f067685ed4125a309f38519f3b4137d70a38672823d2a1473f690bdb5828e184a1fff36018219c18ce08e70ef387f9c128e6d2305fc8281414ce1e490ae68dd3c94023b9f12949690c19d96d238fff9008c1ace4b953b6e9648c14920a08ac91c35349245692385a68299a92471fff1294833b411da602305339988c8c461ee704269bb742bcd6623bd119188ea4467124bd11c7ffc3dce15a1252287ffce0455223860085bb418da428512e085eac10d60a3b060385dec3e861ffd054e8245412821654b811c5ed4cefa5dc2b011c2214b48540238612830642bb257430bc4834949b86178d12949af0af78709d1050456f0e12820c00b5e1c7ffcb6060ced04769b70c14ce4d432ee1df3b42bcd6dc384429e90a9b871fff06a696c0c19da092d356187b9cfe8a0bcb0fe5820ac14660d330b9985d2c1ae60b4b338c8299c110a5ac334c08579ab5870ce533c15ab0e3ffe7743053399c643ce60d730519834cc18e615f30f85824ccce1a7ced0af39f20c3ffe0b05048285d9c3ece1ec9046882da419721e7905385dd0e10c25702aba1c7ffc920615e706a69440c3ffe25292c419f10cb6060ced04769f20c53de4d438b7687ffc3eaa084d0f73831b4850a75690bd58282414761dfb060382c1c155a1f43142f8780c3cba0d63044685952f4874a012d21c31b4141225c10444821ac12e20a8d17295f10e3ffe738305339110c110a5b031a4895c3288871fff043087b9cfe8a0ce505e5820ac146617332d81822142e960b4b0676824b4cf070a0d05ba823d4850a0bc30bd58d98ae70777fd32419fd14ce065b03057687ffc3eaa0ced04769f20c3d4a0c6d21429d5a44b8217ab0504821ac16b61dfb060382ab41112095b0fa18a17c3c066903224a85a742ece0a1d0f648d7542dba0b68be41d0a142f561dfb060382c1cb55a1f42b241c7f2c82720d33392e5620e3e427f03338187ffc3dce7f451f10891eafe071fff2d819c4943dce084d232055c0e110a6fc4b381d680ce24947038f4485d0418195b03a0e29d572d607080105e587f2c18560a330699822cc2be6160b060587ccc16d21f29055485fa496721700b481c79041801490385669bb74a2070ba53081c2924ae194103853d879ec12f617ab0435831ac3af61e3b0f0391892f4077ced2d01c29ec3cf617ab0435875ec3c760d55255282d52b8070d0505b85b00e1802094932be8320484f964038bbd82a7288070c25067187714138a08130bf4877f41631600384f085cb416117ffd861285b1416f16ffd861282914161177fd8af985fcc146617330619879cc2ce64bfd8f3882d44855953fd8496833b2c7fb15f3067450ff610020aed061982f2cc8d14dfd86128d7543d921f850af98ff943be559fd85d891e32d3fb0c25067182894188a0b8905d68204afdfb17ab04dd57bf6184a6719216682114e57156fd8ee483102cdfb08d90b8851bf63eaa1f430ba182e4ce4fa09ad32d682a1ac5fb0c250ad085ed4bafa677d04ab97df43d2e40fd209c95de47f5a30af1a8787e243f1621870b38503f63c620d313aca57df6120a0c631ba78b94c6b865f78b3bec3394a6fa08bd065e95de450f60c153dbc54df67f5a30af052a8ce1ce5595d7da1e2914f43fca5779062a555f610320998b2bed731416d6176b0fb5833aced8a58b90bd587eac10d60a6b0ebd87fec150e0bfb0f838241c3e861743142f898e4621e627cb93ec33b45d8208ecb13ec35341ac5427d86129ef64af7a178d303e8281497ba7edd0426941f4e0fa665d376e857bae0fb6edd055f541f6ddba1e56b03edfef47ed21e16bfdec30947ed25bbd05fc85fe4fb7957bdb6de976f4e77a223f2ddec34dc2b6e16b7332e5cef6184a0bf90bfc9d764fb7b6a01049b576f6447e1e16b6dec20042ee20c250576856c4140a4bdd0ad091e44b57a1f9104288235c14ae0a710bda831cc2ce60a330b9982f2c3f16577911d656af615da0ce3209e85df411fa0be30bf1878fc2f6a58bd385e8353419da38210fa19a1742e8558bdb51e8573cde7a70bd84bd831ac3c0e1f430ba183534edd96f3dbe9e82afc19ca4f452d9e85f54125a203ead9ec312c14960a330f19830cc3ce60a7321565f4f6159a0ced06568ed042f560c07314e85d0a8a7b1d8b0fc5828cc2e660c330f39859ccce32772ca09ec5dc419c643dd054285a143d0a1ee30f7785ed4847a6aa5351eddb741a9a723da1429fe14d559623da42e82002847b0801061282d3cb1d215d92bbc822f4197a0bcb0615828cc1166160b0f85822ac3e664b390b808305450f60ce50af78308c159a) (ReplayFast.packedGroup 6 0x1e7304b9835cc14661e33069985d2c1156087304998352c2e0272ad05ba87b943ea216f50f38829c419ea1725065885a4c19d208e93de985f24144554ab85ff99c6497fa16713469916b2d15753e306b7522ae17fe16d90bec8776419d208e905e7878bc19526364bb95c5e84f405572b840082ffc3e2a15a1246585b643b4a17d90eec828e42bfe1dff0f6b8243c123e0d5f053f82bfc2dfe0bcf0f179f0acd4563cdf1b778c5bc43be671925fe879c43d7e0a4d36fc9434cbcc217010ba88f67ad4570bff0f9e95de41a9a648327c987afaf8570bff0bc6821343d7e7ced053d879ec2f56086b0ebd82a1c3e0e5fcb0f9e87d8c11c60ba3115357f2e17fe36ef10ef9bb2c4b6a08a90af9828cc2d660c8b2ae59d72c1a7e1611060a85f0417620d3126fe8f67aeb97086d38e55572e184a0bff29f187d8c1ade08a3069895e82e39716ed3f658587418ba5678bf65c5bb46b922d3ab765c20042ee20c250b809ab042dca1ee104e48893c2be61df30519878cc16160c8b055983104176209510ba8827c47b3e163904e287ca412f148cb85ff9fd2c141e090f05879622afe9740f33ba58597c3ebe588abba5d1d2c118609ff2c4551d2ed6960b7d0f7f9622ad697634b066b8775cb115534b8bda920c2c69716ed3a4587cf4aef20bcb0fe5830ac14660d330459831cc3b160d730f999692c2f1a084d28c59b00c138615c30ee1856fc1ac60b073e0585eac97895a4b840085dc4184a16ed23c585c042dca6569364585bc43de21f893956904e460f61e713d45828c4b3fa4a690bda85e542fca518b36018270c2b860b63300c9fbf4160d478b840085dc4184a5e613645833c415e208491ca79446482724bfd0f38929a43b821e513d4585ed42f2a08e520c59678ca31716bf056698bca831716ed04e18570c3b8615bf056687d8c101a35210b835ea2e2dda508536018270c3b8615bf0b9f82b3410da7c0b04765b22e64422b8136015d22ed1160a1f0b8f9622a89170c250aec96702b1170d4d32795a22e2ee20ce3238585f34105a1fbf04bf87bc413c6570b0bc6993caae1767910bda8fc7a8e170d4d25855ec2e1866604522d65ac2e168a36c6a585c2e0480161679368598bcc109a49f328425b42eea1664f2a685dc0041801750b860085bb4138615c30ee19202c109a15bf3e05833b411da0cad0436828243fd6081b0bd587eac180e16eb061d856ecf002620b0b1082484c031620b9bb8826c4c0317c0b8600829ec2cf617ab0fd587fac2d760a0906569602e17ea08c10ffa5202e93e6316f0b9f9854c1a5d400b8b76987cc93e650852d228570c3b860a130b9f821b411da0a7b0b3d825ec2f561fab063587fac3d3609bb0bcd82fec11d61e070b469f94cb58a0ab51a1f527ce100217b53cbc8892ac3e7084d0b7698bccc9e609c30ae1856fc2ede09050bb182c1c3e0e17ab043587fac3cf67180b179cb0842d7e0c070f0385eac18d61feb04bd9c602c9e759e32279c9584f1e71d7b0bbd85eac10d60a7b060d87a1cb90940f38b7682ffc2bfe1dff0f6b8247c1abe0a7f057f85bfc1a9a71330f9e97ccc109a1ebf3e76829ec2cf61e7b0bd587eac10d60aeb0ff5832ec13760a8706238786c2bf61f0705c0936cca4e60d6f04828318c2ec6085d0f11875f4112617dd063685f143da55273861282ffc2cf20d313f3c82aa4179e15d9139d9e5a4a4d215f3338c828cc10e20b0b064595ecc2b5e1639058285c8c2ef208a30bb155ece3d927692b3d9c5bb417fe0d6f04828318c3d623d9f0bb182ce410ba09390ebe830f413f14db3840085c0418660933059987ccc14660d330b99822cc18e615f30f85835cc2e160c2b2b5993c64b96556b3861282ffc1ade1e392a598241418c60ce91ecf85d8c124a0bc3055c572ce17fe273b216695f8c179d54b3857685bb417fe0d6f04828318c7b3e176305e482174143a1f5d0ebe57cce10020bff349982e042e025b33069f85ed47f595b3385ff821b4fca608ed0588829ec2cf6097b0f1785eac3f560c6b1b7787fac3d36179b04759794ad267080105009bc12e267080105ff9af4c986666332bbc904e49f2615c13dbc87afacc670b813d19518ce2dc25ce8bd19dbc14100217010619824cc14660d330639835ccce3278d30b38530ce17fe084d0f5f9f3b414f6167b0f3d825ec2f561fab0435831ac3fd61e1b0f83823aca7c6669506b7856bcc4267bd38ee482f244fe16bd385ff9b94ce3a6084d0f5f9f3b414f6167b0f3d85eac3f56086b0ff58786c3e0e66950ad787b24f3c571d385ff9bd4c14660c730af99cb4caef21fcb061593e4c1a6608b30f5f835cc3e664ad3b38c92ff2e5a708010612823a42e4a16710f3887e04de0a17010499834cc1ae678d385ff9b7e4d1a71e3106b79c34ea7c650d3858387c1c81a717ab3fa9c21ac3cf64284b7a9c2ffc18661e7305e599c64aef26d530f5f9f3b43cf6086b0f8394f8c1ade347f34bc82f3adaa70bff06729514c97fa224f0b39878bc2e661f8b052a85ed41a7e61538588821b4fca7377f04765794eb58a0bceb729c2ffcaca644530f5f5594e184a084d2a2982da43ed217252bbc82f2c3f960c2b0519834cc11660c7306b987ccc97f954538af996964eff9445385ff9364c9f2657790fb4857cc2fe60a330b99830cc3ce6167329c953e4e17fe0bcb0fe5830ac14660d330459831cc1ae61f3329c9df3b460f61e7b06b7821ac3e0e53e2a6c9c2ffcf9da0a7b0f3d85eac10d60aeb065d826ec3e0e669529f1856bc1ade7693208987a54a6257693840085dc4184a0bff0ba882ec41aa25f130fb4857cc14660c330b59879cc1916170104f885b0447b616c504d88ddfc1a7e1f790408821b4114617c10bf28f09abe270801054a95de42f960c2b0f19822cc3d661f330b8085f041022377ea989c20042ee241132bbc82f2c3f960c2b220e828cc1a6608b30698878c419660d730f9985c0443e209f0a089c20042ee21f690af985fcc146617330619879cc2ce667192166821c43ee20d3118f85884e1802))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa7b0b3d85eac3f561d7b0f0d82e1cca8e0a9cada3c5bb417fe176d0b869051c2f561d7b054e9e91c3d76086b048d85e1cca8f1e890429879443dfa0c0305e788a0ca28f1ec90f949044a828f0abb2c235f91e150e15870bd5829ac2c360a1b2f439c91414117a47ade182fd2b48f16ed0fb18238c3f460ba30f118348cef717c47842699df2b88f08930f118238a988f1ed306b18348c3dea0a9d0b1e85a32b08f176d2f43831b411261e2306b196f0c2e1a0bf4afc3c20042ee20bff065e95de4179617cb0fe5830ac14661e330699822cc18e61eb306b987ccc60f6084d054a87afccd2a15af3cc3d11ec3ee21e31216685d444fe21701050885f02fd0f1f8d2ebe57a1e141a08010bb88309419c60bff35dd828242c1270073403832f4117a5779054a82f2c2f961fcb0415830ac14661e33069985ccc11660c73067982a2c3c960aab06b9826ac2e161f33338c827c49c0e0d6f216685b143c621e5120838268c12a60b890408828443d221701064485d442b5e0b05334a85c8c160e17070bd587eac3cb6175b14ab5041e16f21f790b1c9b81e2ea227f0a703c338c17fe090529f182c1c3e0e17ab043582a1c3bb61e7b0bb6856b418da0893064987d1410260a6505e2878bc3c221703045a5a01e3bc265fb0f485c01e2dda0b6b0bb587dac11d617ab0fd5821ac18d61d7b054385aec170e1f0704bd85db418da08930f1187d1410a60d630fd185c34153a1e5d05fa597ee17fe081122bd85db42b5a0c6d3a7d835bc120a53e3063182c1c2e0e1f070bd587eac10d6096b0f2d8236c150e1e1b0eed8224c3e8a1e890532820c4178a09392f6d5d3ee10021771061292dec5fee0a01060a82aa41a6217c111c587acc13660a330f19834cc2be609730579823a4ce3209f10b1282e2296f717710612858cc12661e330699833cc1ae6671904f885b143c620b88a2bdc2004184a0bff053d859ec3cf617ab0fd5821ac12d61e1b0f8394f8ccd2a0d6f0ad79b1ec2d820d110f178276479be1f2905628adc443be7ddb0b805b1ee17fe17112f3c87664c8f7263f05e7511ee100217712bbc87a5417961fcb0615828cc1a6608b30659835cc3e6609f106a8910741a6217010b7095bf2d7774a3b0bd582a1c14120bff0b0495aec11260c6d05d185db43cf6097b0435831ac3e0e08eb29f187d8c1ade1ea5207e914ec82721e912bbc82f84a00156bb85ff8324c3c461f45229d9c2ecaef250013cbc8feb42fc221c70f488762c3f161f6b051985ccc10d61e730b3987c1c60f668aab85dc200417fe0bcb0fe5830ac82720a330699822cc81fa17b30639835cc3e660d6f338c94f8c3ce2170723c682b44108217810fd598ba4170e1efd0429514ee17fe0891351d95de417961fcb209c828cc1a6640fd0639835cc1ade671929f1879c42e0e1e510fd58e55ad4770b8124f9528ee17fe161b058394f8ccd2a0d6f0ad7903f4827257793cbc8feb487c621c6bc1dc7f4c2dda0bff2b959776c8bb6178d2bed8270c2b861dff0fef828e4bf3557db85ff9af6c17be1ddf051c9622ad7b70bff31ed85bfc2cfa7b5ab1edd836c2f4272dabeedc5d4485995ddb85ff8283c121e0b0f067b828e4bb3545db8b7682ffcb6b61f212b6d8270c2b861dff0fef828e4e0b55edb86008a9dc2e22162104fc55b6e17fe0d4d2bad82ffcb9b67b5b05ef9cb6eb2b61da535ec58b6e2dda0a3b05839356ab9b70bff226d82f7c3bbe0a391f9b8958289b70bff37ad85bfcc1b568db86128271412621e1105c45836ef1e640db8b76856f418fa0a9cb7adc28e47e6e6d653c2d55d6e2dfe1ddf051c9b592f6b70a39212d56d6e17fe5c5b0f9e9d96c3b4a0a390eff85bfc17be094d2cad5356e1aaa0b55047187d8c1aba093d054e5656e2f425a030476833b418da25c12869821ac3ec61e3b044683552ecb70bff352d877fc2dfe0bdf0f6696f62d4b716ed212d8270c2b865f9b0fef5096eb3c67d9b0eef5716eab360a3931cd9616c2f426d653acd9e16e5b0259e2ac2dc5bb4138615c32fcd5c16e2cfa1ecd1b848358c7e221f06afcdc59f43d9a0d63058387c1c2f56086b0fb5879ec2f420ced05c882a247681639b8fef8777cb1157d9b8bd09b592bb3759e316c085e84eb37094d1f9b5566e17fe15ff0eff87b5c123e0d5f053f82bfc2dfe0bdf0b7682ffc3d9a649b0ade831f4153a1d7b0bbd85eac10d60a7b060d914942f421ebf1f9b9514c2db21dd92455823a411521e2eb24dc200417fe426b21e29e46cd636173106b782414de361ebf3d858fa22de3716ed30f58238c3ec61e23069185e8c10c677b8b58dc2004ab5608010612859c414e22adf0b9282124ce323f010f3987e04146663fcbc8dc200417fe0a0105989b4e49dd61ebf06ba987accd2a15af38229a86c3c5e1dd923f594face4360d6eb50dcf37c43be5638b90dc2bb4f0361ea3050e82f243ed215f30bf9828cc2e661e730b3998562f0370c2537f5831cc2ce60a330b998322c2fe61f790b12823a2dfd776f930ac8783412e61e33066551fae2dda090505e28238c3ec60d2324f554fae15da16ed05ff822a415521ea90f17835bc143a090505e285a7411c61f6324f5c5e8c10c6222f054e587ae160e1f070bd5821ac3cf66bc4a775c309417fe545312da878bc3bb244eb0b38829c42e4a67190468823a4f2d215af055482f3c160a1e452e9c835ba89d70bff0639829cc14661e3305858322c11961e2b0b558222cfad60aa921fe835bc3c72357b048282f3cba7217850f22856bc11a20bc9065c5f5ae184a0bff047487da42bb21625049282f3cd4d60d6f0f1c8241482d615af0f22974e282d70aed067198ce417921fc3050e8204c2c2a0ca304868354c17b96a6b8576825e43ef216390f518862284d70c2505768338c17fe772b0f5f9514c9b5670d306b7834c415526d39209c9d4e411d21f6905ba85c942c4a16710639828cc16160c8b0b5587de412f216390f9c8234417920af5050e834b415460812a6d5c2004cb5655abb3dc831cacb57080106128338ca956) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x86b052387a1c738d7b0fa70785a741a461ffd26878358cb24e17070b0487eac3c366836a687c228c17460893054385eac11f60c0706a18240c52860a330af98762c46865b5730099044a9c1f0c0136fb9b03c12da0cad2c93828243dea081b0fd585bac2b76168d04c682c8413616c0f8fff9afdc2c122b410f39835cc14660d330af9824cc3f96224f05b391fdc11260c6d04c185db43da60a7b0bd58311a8fef0a870bd58586cd06d6bf79da0828242f560a1b053d829ac2eda158716145b7de2dda1fa305d19dee2abef5147131f597de3ffe1f670631824145ca6086b060d8776c3cf61e870bc398bdcadee089306369b79aadef1fff0f11822b414121f45042987bf4100658cd06b358bde184a1fff0fc482824195a176d0ad6831b411261e230fa282994437e0853066282d9c10061e1106b3986046baa4dfd0af982ec491d167778fff8c67c94897b7784008309419c617ff0fff85b6417b21fd905b38359cc52a3cdf0fc28d7543d9236ef0af9877cc17e621df0519878cc1a6667190b59823cc1016090b0ee58782c3d16587726fe835442ea22b412c8c85c0488061f8d05d8822a4182217c104528316417120c150b2985eb2b0ef080106128338c2ffe0ac50f948c5bc114a41130fc685d4417626d570b8096894182223db052985eb4171173b785ff9e0ec176a167515eb8d27c10ea319f04ba856842bfe1dff0f6b8243c123e0d5f057f85bfc1a9a1fd33e2387afcde4e1f3d388b856b418da096d258b93f5c11260a870b4387a1c2b0e17ab0fd5821ac14d60b6b0b0d82e6c157609fb0583835ac14b60cdb04ad8286c141216092feb856bc12725d370b6c826942fb21dd9054882f3c3c5e1e8929348dbbc3ca221df2166937f2ba6f16ed05ff998dc1a461e63313387d74187a5e3706b799ecc2df26c7b065287784e48a1e90af1bc3094d06e1f890f1893a5cffad6637861285bb417fe17630552824141ade68370fc4878c4eb2e6267062e87e7414ba0c0d0f2885c2410e2253926cb5a0de2ee209f10f39828cc2be635d53febd79e44ffd5fd7858285c8c2ec54fd785ff87d5419261e2324eb9a75c2b5e0b0506a285d8c160e17070bd587eac3fd61e1b05fd82e1c1412085317d7820c4b7c61602b4ebc2ce4cdad49d78faa826943b4a17d90bb185c1c3f560bfb05c38214c5f5e1602b36bc7d54e9ae17ab0ff59515c14120ca5055285d8c2e0e1fab0f0d82fec170e4a16ba6bc200417fe0b6b055d82c1c3b0e17630f528241410a62faf06b787bf4c4ce1f5d2aab897bcdaae5b57208982aa4a0255b57840082bb417921dc9050e830ac883a08b306988bd02daaf0bb13c9282aa4a02d5557860085dc4184a1f710fc485b143c626e570f28830342e82094120cb87a42dcaf0aed0bff9107410e20a1d0639829cc2ce60ae50519878cc2e6608f305258572c3f160b890f969a4e43f295457861285bb417fe1feb062d8796c11b60a09049c858243e8a72970fc49d65cc4ce0c5d0fce8bebc77be17870482821ac1ade1ebb0f18830343ca2170904389dc5c9b2f3cdf323d5d65e2dda0bff0fae85f74187a4a9706b7878c4fd2e1e2f056c9065e102274fabf4bc309413b23cdf234b53a5e184a15d92934898fc8d2f08710f94878442ea22048a54bc24142df17297840085dc415da09f10f39835cc14660d330af98762c3f9635d513ff85f84ee2e62670fae8287417920ae505c087da43f2a0bc11f805dc5e2dda1f9d052e8bebc2b321f8706358216a962f16ed0fd18298c2e1a6267062e82fd415761ebb0bd5821ac3fd60a870bc38282411261f4517d75c45ec42e1e23045685db414f6167b0bd587eac3fd61e1b05fd82e1c14121f550fa29285e10a62faf2f3c8580ac42f0bff27f3856bc160a172339f38224c17461763058387c1c2f56086b0ff59c05e3cf66de6a80bc5dc4184a0d513493827c2bfcf16870fd58201a9fcf16ed3eb38217418ba1f9d052e9379c1746089339f3c2a1c2b0e17ab0535829ec14366de7a8c085db29bcf6767397385eac17360a7b058385db42ec60cad055287a941412081b050d87eac14d6080705238561c11261ed311d7876644c7e2ad513ff5cb9e17fe1feb0ffd82a1c188e0a090449832b42eda167b0f3d87eac10d6179b0b5d87c1c181a17630f8485c24154a15990f6982f3c475e1d99131f59d9e2d4a1da50eec85d8c160e17ab0ffd82a1c188e23af1d4b5f59e10020c25057685bb417fe62670fae87f7498ce16d90bec87764179e1e2f22458d7543d921f851b77857cc3be60a330f1982f2c3c160a1d0afe82b941932651d0fca5899e2dda0a9d0ebe875ec2f5609faa633c5bb4854e7ba70bd5829ec13f60b070bb6875f4195a1ef50bee828242ec6081b050d82a943f560a6b05238561c752d7ba7840083004184a16ed05ff82bac3fd609bb0ebd82a1c188e0a09054e8224c195a1f5d041e85f742eda1d8d0f69825ec3f8a17c50635878bc1ade09b10475827643e5216c1041085884471217010f4885d4415c238f0a153c5bb4f14e17ab041d826ec3af6168d054e82c546da178a78b76829ec13f6176d0ebe832b4107a0a090b46937a410356f278b769989c12da0cad0456828243fd6081b060d8286c2f561fab0435829ac160e15bb052385dec2b0e5a47044982a9417464c46ac93cb28c1ac569278f39825cc14661e330af982a2c11d21f690b1285ce412f176278bdc87d043f716627b41382c1c2e0e1f070bd587eac10d61feb05438786c3cf6176d06368224c14121f45392297a1c15227678ac13c241413f16827860082ffccd2a53e30ad7835bcbf0e5a470ed282a943d4a7e473ae39f71c1ac62e890bb685c3414121feb0bd582aecb0157dc78f118224c18da2e890bb65d71e2dda160938039a01c3bc252c70b318788c1a460893063685db414f6167b0bd587eac13761d7b06238786c153a1ed30f44858f413ea168ca963c5bb41ac61fa305d18224c818e176d2da385c343fd60c1b0bd5821ac15761d870bbd82fd464720852a063c5bb417fe) (ReplayFast.packedGroup 6 0x6c7f0f9789584160a1d7b10378d6a2d8ff167d12b085bbc3af617ab05b582e6c13b635a9048282ebcfa7e1fcf0ac1827bc4c7e5b3f0ba753efeb97e48bf28df87f3c2b0609ef25df9f0fc2ddd4bbf840085dc4aef20cbd05e585f2c3f960c2b291f828cc3c660d33045982ebc18e61eb306b987cccb03d51bf861282764f87e16ef2bbc82f2c2f961fcb291f828cc3c660d3305d7857cc1a160c0b056287ca416d23e710bcc572fef87e16ef291f82ebcfa7e1fcf0ac185a0c13de7f3f245fc7cbccd2a0b050f838a3b46b517f3f8b76898fc2e9e4b3f054e875ec2f560b6b05cd96cfe18020be11a1d52cfe3ffa1f43050387eac2f366edebe9fc309413b229df1f9d82b143e5267190af982fcc14660d330619823cc1016090b05858322c3b961e8b0bcc82fa4f47e1f850f64961daf47f1f2f0b1c82c14e8de08a31e1d548fe120a3ebeb11fc2c4419b1423fae1f9737af87f17a1248a570feafbe25610b5e875ec16f617ab0fd582dac13b60a7b06b585c6c14b635a904768241410da30ad0b3499bf49a1557df8b7685d0c180e0a070b038781c120e17ab0fd5821ac18d60a6b04b582bac18b609bb0ebd85bec2f361f0704bd833ac19da08ed043694f8c9dbe0a9d0ffe9bb7e16521e98a76fc5bb43f460d630f7a94b7c13624d0b0ac685c44167a08d8a96fc3004162a158d069085cf2b9bf0c250ba785764f2be17ab0ff5875eccabe16ef0ad0895842e8616070f03821ac18d61f0704bd823b410da3c3f29f199a54175e1f2f0fc287b24d6065779217c898fcabee4a5f0bd882ec4daae0b033f4b5957e2f422d81248a5e57e3bf6695eacafdf984f0bd695f853d8301c19da0b4305c9890fa82bf17b53e235f97e3bf60bfb0bd587eac2cf64284ab2fc7d5417760a7b3d2fc26b419d95a5f8631824142ec54a5f861289cec158a1f290af9828cc12160c590b0894ae2e8bf08e30fb18788c70c1445f91908238af0bf0bff0fff9867c2f2217170acb85e5c16ae0ad70b6b8275c17ae17d70633820cc12ea0a392cf1859f44ac20c570ebd85dec2b4217ab0435829ec3d0e499f23c89467c2cae0acd0bda99df412ad499f842697de412ad519fb17e9c212c33f0bff0fff9cedc10ce1667047382b9c3bce1fe7040b8305c142e1617041993c7c3e4215a10f73829d4e93d5c9f8b768248c164677b8ba4fc2534f1e650d316c09e16c3b4a16ed26378238cc5b61fa305d185eac153a0a871c2f53c7e3ffe446f0f9e83534aade1ee7065e95de4179617cb0fe5820ac18560a330f19834cc2e6608b30639857cc3e16168b045587acc1ae6170b0f9999c64e6de0bb518cf9f11c2bce481f06b39b07cb48e0b070b8385eac3f560b871da09887e195a0b4527a78788c5da16c1f840085dc43ffe0b05048285d9c3ece581f983d82a54f30d481f861287ffc2bb257ef0582824142ece1f670fc287b24d60557ef8b769691c160e17070f8385eac3f56086b0ff58796c11b61d7b05438786c2eb616bb05c39a3bc2e4661af20f787e8c17460a9d044985ff4c75d41ef860087ffcf9de0b67317783294f5de17c512e0926baf5df1fff0fb39abbe1a721f290bdc85b2416d162ef9e1d90bbe128a3b40be77d53bc78760d4504498260cbe9d54ef865282f1414120d39041887ee2d1df0c25067187ffc2ece09390fc287b2416d26b030b9487d9c3c720c630b7c82ae4b6df0cc5061182a4c1149736f8fff9ee8ca1a61da50fec9691c1ace15e704269920aaadf0c250b7687ffc14ea7ba33c7985b643b4a0bd90fec82d9c1ace6c2f38698579c3ece1f29263787e8c153a50d3047182f0c164617670fc287b2411a20b691a18826e298df50d30fb15d1be184a0ac50f94835e288df1fff229785d9c1a9a1fff315782ed414ea319f0f739f11c2bce172321d7895842f7a0a430ebd85eac160e1d872feb9b7dcc75f0d45295750ebe18026695058385c1c2f561fab0ff58786c2d7651af045683514935f0a09041891c0aa35f73c527a7586be2d4a09a50f218310c2c866695058385c1c2f561fab054382e1ca55e089305d197d3aa55f08ad042958abef1e60801061287ffcb116256105ec87f6416ce0d671b778877cce3270d30fb382b143e523f3b0af9877cc14661e33040582c2c19160ab30fb98782c2c7209790f18834c456821701305c8291412a209c9119b831043baa6ffca297c7ffc985e1ee7053a87ffc129a78f316c09e16c3b4a0bd90fec82d9c1ace3cdf1aea8dbbc3be621df0f1987dccc45e6c2f0af3588be11a24dfd216682784bdf96c2fb0f59691a985f0c250b7687ffcf6ee67770b1a85ed4f88e15e706a69622ccbee167922c787e243c625d4f20e785a742f7a0d2332e793d3c1ac60ba3044982a1ce7ce17ab0b8682aec3fea0bf50f28879749a1d65cf84b6832b4e7ce0a09044987fac174617ab05838358a839f6df73ea79333c12da0cad39f38282476820893040d8306c2f561fab04358301c160e0a470bbd8c3cc3f061ed2a667c5bb43ffe6bf72da782a743eba7e97274b82d9c4ffe16832fa785eac2c365e78afa7c2a1c188e39c6a7a7c2c1c3e0e17ab043582a1c3cf6434eada7c75ec2ef617ab0435829ec3d0e434f961485db2fa9f0aa532475753e3c4608ad34279c93cf29e1ea50fa28854af29f414f06b18958414861d7b042985eac3b0d414f8b7687ffc160e17070bd587eac3af60b87054e8214c3eba0803274b8359ae49f16ed0fd182a743af6177b0bd5821ac15760a7b060d85db41412170d0fe887fd2d09f169d0bde85ff4ef1e085305c387eac2e0e0d63045191e3aef1f1ea50fa299e3e59465a46a3c7c2e1c2f0e1fab0435859ec140e1ebb0bb68350c2e1a09030ffa8a50c3ca20a330639821c28b1f25ef36ab957dc4ffe5a8f0f11822b42e8a080304298761c108e17ab053587fac1a360a090b049a0dab51f508f05529923c2d3a17bd069187ff49a1e592717298582410d6091b341b5923edbee3ba317298224c10d60c6d060d9c05aa11f7b0f0bde8958410866df705bd85dec3f56))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1e6f0482948fc18c617c517298c18c10d617e10acd87e6caaf9f7a18612911ec158a1f291fa579e862ffe8fc1489087abc6176892104e78dacc154a1ea50482879bdea42162f4d5085eac16d6161b05cd8301c160e9da10521ab6833b43e5a146d0ab68617c2525d0f48636863dfa080317c98fce42c12b340f2d0c5bb523420a9d0fd185a0c1ac60d430f1187bf45f263f390b0487a447b968f41392264686184a169d0ffe8348c1a860d6304818260c114629431f618d28c146617e1063987c2c2b3216c91b21833a43ed20c450b929b81cd7c59aa18b7682bac3fd60b1b0f4d8316c1376087b0ebd82a1c4ac20a090bf0b62842c3a169d0ffe8348d16420d63045182e8c11260c930b56a028410a61e51042387a2414d60d1aec50c5bb4153a9cc10fd185a0c7b960ad904d882cf43b1a1e6d06298304d698180a18600aec8410d60afb4b908240c15b20d430b3483084120e3ad50f4865c86528634a305198d90c3b1623432dab6ec863f3616070acc8350c2d920903469062c862dda17070f8387eac10d6179b0b038350c1206168304c182a741126169d17218324d1a4334a31b217d486100217711e6f8a77c75961f291f9d99c643ee20d510af98fbc410e20a330698889db12430c250aec898fc53bea420c890c5c8c160a91417610b0885cc42ce212a778a9eb3c4366952feb85ef4dbedce218f2d8356c2f560c6b058387ded1c81e62184ed8776c2f56086b0ebd87c1d1c81da218504820c42fc2a94165c085eac1a52161b058387a24bfae16ad36fb708863fd60c1b0bd5821ac160e177b47207b086184a17ff0b178276453bea42104e78791417c29020d210c2004891636ef6be0878442c223501305c9ab042e02224f04e485b9412a23f70c810eff042f561feb0504820c41252cb80dfe0c2e6c160e66950521895844a660998c7e0c204411220c9156e075f061002177105768dbbdec821701356087b84139216e511278e6042be61df3040a828cc3c660a1d040582acc149615fd0620828d41a1256e8cee0c26641ab20d42d6e0c30042ffe1f0105c0927cd7a821eaf0400830942ffe96c10b1785c4413b262951568bd90412d60d6b0b8085eac3f560c330f998dbbc1736099b05bd85a1c146608b304e78dacc10320a2b061587a9461da0998cb60c5ffc3b32263f04e78dacc154a1ea50482879bd898217ab0f4d875ec150e25614e6087ff43bca0d230594b3d042eba1f9b043582beb398316ed054e87e8d298208930629ad30673161efd171d653063c46080311718358b8983161b05cd8301c160ecf41706085dec10d60c1b0504858243fa21e890b56acd03c18316ed12b082a742d060d4304018be4c2c121fd147a087a239e831ffd10c963d062dda6df7054e8358c2d061ef506a187bf5e68208930b4387eac2dd615bb063d826c43cda098cf9a0c314c6735b3418bbd821ac3d0e089306298e62c3dfa1ffd19cd6f5062e460b050618af9042e22914154a085eac160e66952feb9697c4ac217bd36fb87dec1a8a0c6b0fdcba5061ab60d38d4a0c7fac3cb60a092a7782514a47e2956c8a0c2d6c2eb617ab0fd5875ec2e0e8e40df20c25ac1ad617ab0fd582c1c16f68e4192b099a53ec830aed0671896d411520c150af987e5414660ae50b598592c17961e2b0655828742f820b0305ee834c4648209530ad1689062ffe90817a8085ffd6a020c010bffa6a055502084d0fc6832fc2fa66c8d12b085ef43af60b7b0bbd87dec2f561fab0435831ac16d60b9b05ad8276c180e0b0706b587b6c1836159b0f438356de7021d995f80858fc14121de10fe882e443c82cb810f57898fc139e36b3129c824143dfa08030f378224c18a62e3ae5c0c5c8c128a7544f9c0c30942ffe162f04ec8a77cce32f9812685ad6042e465fd705829697c17466df706a28209414c9b5818bff87abc18020a090b88858243f823b78fcc0c309419c617ff0b1aa5a043d5e4d0b040882824b58a160904e78d4046baa36ef1c9c827142be67db50b18828cc11e6090b0ee582e2418b20d530bd665a06180217232feb82c14b4be6df7069c83514ec4d9a818f9e85f4cd919aa81913d85f4c160a328f2500889fcd91a25610bde875ec2ef61f7b0bd5821ac18d60b9b05ad82c1c2b360d5b061285ffd71020cbf2a299057c2c7ebf0171806e2062ffe17232feb9697cdbee1e6f06a2885bc14ca54ef0b17642062ffe178d4680b540413be1e4d6f806fc0616224d0aef80c30942ffe1f55065f9514c82be163f0be99b234d28a1f3d12b08258c3af60b7b0bbd8ca3c2f561fab043582e6c1176159b0b9d85d553a02e3018b17827644b6a3a25067498d94b58a09cece80d8fe42b060b110686826d31a0317ff7a80c56856a0309df6a80c5f4c2cfa6c8cf280c2ffc3ffed8010ee6830b4145a162d0f168355c17ee1ff705f782e7c3f3e087f063f859fc2afe1d7f05f3820cc12ea0a39101b829ec2cf6097b0bd587eac18d61f3b0ebd85aec11d61e074d00856843dbe094d7c0066806184a16ed06a6be0043dbe25610ba187d0d680208bf04269057c147e63f90541828bc153a09d90ffe87b3cf0d264832bbc6d0061802a40106a0859041721a401860085fd4b78675e4fc00c5e845b024102ec00c30042d028800f400c5954147640d30f1d6200617fe1fff2caf83214130a15850ec282e14132e1d9705bb87ddc11de17ef0b0f8787c1a3e1f1f044f877c42c261e13067395fe41066097506a69f3fcacbe1def0bd58316c3af6655f0b7785684109a415f2a29827bcb5fe35a90582824143e5e0baf3d7f87f3cba8a3f3abd7fc560cc47d5aff8faa8576c2fb61fab053585eec2af67a5ebe7fc30942dda423f04819a9fc3e4215a1338685bbc1866163304999245414661e33069985f745b02160b0f258302c3af60b7b0bd587eac16d60a3b053d8336c100e1d9105c8833b411da71c5040882b842b5a09ef05c1876642eb217e905f08912413ca174f0f2a857642fca088d045a832d43bf20cd505d787c64148a4b7ab53fd3efc3e7a) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xdd3113a09597bba6333c9067682a24110a3e68e698c300411020bff0fffb64c46202083304eb8347c2cfe0c17102f8c143b2630bff0fffbc4c562620d1f111f8339be2630b4d29d06c4c617fe1fff5d188319c182ece312cf1604c613d61deb0bd5821ac3fd60a870f3d9f1739c6315cd0442895846e9e4a011dcf875ec19da17ab04f59690bf46315cd34206e8c617fe0b4d74888c9a413adaa3185ff87ffc176e1eb7059b87cdc3f6e1f47048bb678414cd823185b5823ad786317ab0635825ec8509ec318fff8792412920a66c618c2ffc3ffef83105db87edc116e0a670419829d4bb35f83185ff87ffda0620c170b0b87b9c10660a750b3e9678b606334910504740c617fe2bd77fe882f7c2cc209cd34207ff4610662f3104428f5a419da1da116e88cda41411f7d185ff85ffc3ffe0b7f0fbf823fc19fe08a7065385d5c3eae080f0ff78207c10be0c5f0edf82efc2fce09b70b24bd7442f4a310105438561c2f560a6b04f58286c3b4208cd1ebd7d7462ffe991105da879d418ea09df0b1fa5d456da1f9d184f585eac3af61ffb0543ab34353a33f8b4768b3345e3a30a0958e8c7fac10360c1b050d85eac3f56086b05358301c160e08070bbd8b94c2b0eb750c768e6345b1a20a64db68c2334110a84d10ed0828243fd6081b060d8286c2f561fab0435829ac13d60adb060382c1c100e177b0ac382dc44ac22e530471b65443b72089311298231359a3e8d10449733461826274104f582b6c180e0b0705b88894c2ba208c4c268e6345b1a23f8b05327634611a62152cc68c9d0521a1e8d18ef585fac10d60a6b0b038321daea21f62c868c301c160e0a09040d8306c14361fab0435829ac100e177b17298561c4ac2b7518449b5d47b2a208e2cba8c30942ffe16095ca882fe4100a17f90f57879bc128a1ed104668fa4c3b4223e704f5857ac3bd617eb0bd587eac10d60a6b0f4d875ec3ff61e1b0bdd82fec3ed61ddb0b038321c4ac20a65334abca44178af150dca8c768542a1d9518b768264c2c460d43054e85a0c621df15192b087d8c11c6310f142f8350b42a308cd0bffbba443e7a577905e585f2c3f96082b06158221414661e33069985ccc116615f30f8587acc19e60d0b06b98302c1356170b0f998d40448f692515b4887abb24a317ff5fc8879bc3c72dc5104e782d15c8a1dc51861287e143d926bdd065c82f0c3ca208e3124982dc328a30a6b0bf57914610020c250bff830642fc2859105f48794413a20cbf55c887ae42d721dc904b4835a4144a1701050882e6510c2162edfc8c5ffdf722cf9104e782d156f21cf918612857643f0a6b02dbc8c5ffc2fc285910f2882744197eab9161c87ee4610021dc93de985c04182a331ad5c8c338c17861fc304718204c160e0c530bd58a78c4fc5c39186128338c13721eb9049283494188a0b690409879e418a669fd14f1820443d220b6b0bd589f8b0b230b711f49827ac2bd61deb0bf585eac3f56086b053587a6c3c3617bb0fb58776c2c0e0c870532bca443ec608d31bc97ba46110a8e90d748c200447b61700c748e1445f922b69191f38251413d61deb0bf585eac10d60a6b05438776c190e0a65047187d8c12466b64f948c7d542fc21e890f4887ab410069dc1040c9ac2bf92317ff0f5785bb42ffeaf11123d830cc146615f36448832fc13a20b7104f585fac6d9e17ab053585874150e0c8714199711b91230ce50bffa82443ec6ff1105d18c44c139da0918643829ac2fd63dd0ff88c5ffc11c653e305e18e4243cddaf11840085ffc6176d91104e79122c4c7e35d51b778a77c2be61df30bf98d40414661e330b99878442c960ab30f65af444197e0ce50fca830542e02fd118f708a8c37a2317ff0fba82744189a0b710ff2876b46d9e1f95059a87d7415aa16d50f6a88b230a2328bb7c88c5eac13d63dd0ec88c30646d6599118466ba44645d22368d488c309417fe17ff0fff856c4140a87e1063282e943f4a97e1660882dfc2efe1f7f047f833fc114e17570fab8203c181e1fef040f8217c18be1dbf05df85f9c18920a090ff58306c2f56086b058385dec940217ff05da879d418ea09df0b1f85684f88e0cbf12b087934b48dcc1185ff87ffc12920a4904338319c2cce1e6704738339c15ce16e70ef382f9c3fce0817060b8285c2c2e1e47050487fac183617ab043582c1c2ef64a0105da829d4633e0b6d0f7385684f88e15e76bf0c9584b48d97e18bff87ffc128e0949065361f8618020bff0bff87ffd3bc21e8104c08202418120947065387a9c2b4e1fa721f496fe4b98a08332cf18e2ec16d59de185ff85ffc3ffee9e10f238351c198e17c7061385c9c114e0aa704d382e9c1472d9e18419825d4b115e9e186128338c17fe17ff0fffb940416fe177f0fbf823fc19fe17570fab8203c181e1fef040f8217c18be1dbf05df85f9cfff2a24105da879d418ea09df0b1f8568482be7e87065f85f4c3c9ae7a10f9e95de4197a08bd05e585f2c3f96082b0615828cc3c660d330b99822cc18e615f30f8585a2c11560cf3068582a2c15560d73060585c2c3e6667194cb089ffc2bb2c3616fb087abc4b76f4610fc287b243cde1e39055c96dbca47ddf61860085ffc2e460b0548a0b0885cc42ce21334a82994160e17072a7785eac3f56162f054385aed46c21e6f0be28224c141216ad0418b2e0419820c0cd1b0c59e4d5ddc3618bff87a94194a5a47058385eac3fd61e5b046dad58464f61eaedab0c5ffc167225bb7a3087b2412721e6f05b48318c2e5216f8ccb0c306417d2f1610f5282d14cf1df16186128338c2ffed261059c85c8c160a91416110b9884cd2a16390532b6884160e17070662858bc2f561fab04ec82a1c170eaa610f379d1bc3e5209a30f2985e6354c317c5044982824100616ad0429749862ffe1eaf12ddbd1843cde0905291f8318c2f8a88611729bc18410d6080313897d1861002177106128338c88f61f710b62878c4859a41070ba88268c12a61701050882e2310c30bc5291f7c186184a17ff0b1782765ef42) (ReplayFast.packedGroup 6 0x1fff0b1a85ed4536e1f3d2bbc8e04412ce2b9f42a487d9da49208e5057285b9419ca0c95050e85c042bce1f5d0b6e85b04159ab8c93081a302371930c010b7687ffdb2120c632d2385904160e1707044385eac3f560c6b041d826ec3af616bb054d85c54153a6b69069187ea4181a0b6704b6858443b1a0a310be071d2617fe17ff0fff85bfc2efe8649040b7ad2610020bff0bff87ffdaa920aff0fbf8305d5e6209490f34a3024176a319f14dba492410021771061282bb419c617ff6424755263ffe85495488ae5250c920966c2a4c79a5bc92d948dca4c5ffdd7e1d9498fff85f4c3cfa914918cfa192518120ce705f39840b229317ff0fff8207c177e17e73646831d42c7dde498bff858d42f6a29b70f9e85f4dcc928649040f82efd7491e6498fff8339c17ceba48c324c252412ea8c08dd24c20042ee20c2505768338c2ffea24905bfb2125a49308014924c5e54182a3e88d124c5bb5c8920a49050487fac18364a010bd5821ac16da177b1729ac7443b463ebb054e7912610021771061282bb419c617ff4604a702412eaa7896424c2b942dca0c95050e85c0411ba0cdd0ad4834c4a9f217790fbc858e4144a1ec50b628204c3f5a09f10b96834d41aa21ed5058469e2610020aed0fffa06c42f2afc89060a820542bce0d4d0b8082874b48e1e9d0ace82c1c2e0e46330bd587eac3fd60b8705049887c4ffe1ee12b74636261002394f62c48fa23ab130c250ba8b3a241a4a1e70e2c4c30042ee20c250576830541a625e61209c859c413e21e410f12879cc12e61ee90519878cc2e521d8b054587de418aa1795066e8a5239d130aed0ba898564958a60e90f39826e414661d8b052a85e54133a35aced44c200415da0ce54358be225f912394f2156879cc1ae60a3306998762c1a96f488fe44c200415da0c730b39828cc2e66094b0fc5bd22616ea0a550bca83054102a1701050e82674d631f8898612830cc8b5a0a330fc4878c418e61670c444c5dc4184a1fff0f908f8e419420c330b19824cc16660a330f19834cc2e660c730ec5833cc13e60a8b06b985c2cce32e9090672b64243eceed0906a6a6c27fa121db1046882d442c7209f13ffe85b14114609790fb185ca47cc20886fe84c5dc418e2221f0f188ec43da131771061282bb453a2173106388234416a2163904f89fff43b5a16c5066ebfac3b2130d4d588494f8bd2131fff0af382b3542125a475884c2c1c110e17ab06358b6bb42135a476f0482c1cef1e17ab28d777826b48e0b070b8387c1c110e17ab0fd5821ac18d61feb0b6d875ec170e1ddb0f3d82a6c14ca15e90b7682824195a176d27a7831b43c4608252957821a46ac1c209b34a8221c18d60a9b1c0377026e3721770ce04c5ffc3ffe0b7f04ba87f9b18130bff0bff87ffde0120b7d0b078587c3cbe087f057f87bfc16fe1fe7051c820cc8a32a91104277c02617fe17ff69f885e9410ca3101054387a1c2f56086b05b587c6c2ef6b7f153f88317c10660b5edbf8c2ffc2ffe1dff0419833fb4fe317ff0fffa2fc410660c0f0bf3aafc5d7e3a9110fc76afc617423d571e0862fc617fe17ff59f8c7f4c3efdd3f185ff85ffc3ffeadf10eff82d7c2dfe1f7f060babcc41072aeb0d6f8c5ffc3ffe8771548885e3c151e0c970f638259c189e1e8f1c0887e3c3c9e0c770b27a47c42f1a084d0ec79f3b48f22d4b0c8f8c5dc54ee2090505828223c3e1e92f10f908f8e412660d3306b9a6bc43c6209f106a691e44f1e6a1b10b04b52c44ac21f433e76976b335e356b904688763c159a3f3712b096c0c6b826a8cc978c20048f22281f0bdabd3c43fca453d40d885cc4c48a0c550b729b4e56961f4f1857687d541a9a78f350d89f97da96208ed0676a08c44ac21f430ba190a14f9da15ad049682e4cd0ba09030bd58763cacbe723d0672a1ac411a20a890f019ee142b22169d051982044143a164b040a822d34ee3947106a6913cb0ee30c3949b8a6dc41626ad70cdb8c7ffd5ae21f7706778787c19ce1f0569b8df3e46b5193718bff87ffc3fee1f9f05df831fc3afe0be7101b87c14eaf1ad71860087ffd0ae21e8104c08251c3d4e1fa72e6287c14651d85718b7685ffc3ffe827160b88270c2b860913048e8284c19fe16170adf87c14159a84b0e0b8c5bb43ffece710b8e87c74102e1f050f3eb7ac39ce31e7d0f82ad9c3ece36d392a7c6d9c62ffefa710fcb8317c2b3e0acd47989f3b3f4e30c01064085ffc3ffef271047f8303c8e1a17e6f938e51c4fdd215f70f8d82b342f568f312142609c62ffe1fff0fbaba1c418ce1e670b7385f9c102e16170f82b51c63cfa94718b768353498dea1b13c799434c3f461f4311b08238bd0e30c010bffabec42b021d810fab85b5c2fae15f10f82879f46e9e0d4d181f8e5bc8dfa0c6d2c626bec62dda1f050f3ea1ec4138615c30489824741426c7b1dc5882d8b0f6317ff71d88303c3c1e7ee90f8d8326c2f56086b0543879ec2c0e0d4d1b1478ec62dda17ff6f588317c12be0d1d06a69434cfcbe1f6329f18238c1746a1b10fa18a17c13260893054387a1c2f56086b05ad829ec1a0e565f04ad833b43e4609450444834e410520bb8d0d8c301d78621e06c0d8d14f4c345feb1b46d876a412f1deb18b769146415fa6fe8d758c2ffc3ffe15a704eb8343c1a3e167f060bbfcc41a9aa2b0c358c2f2c3f960c2b0519834cc11660c7306b987cccce323e3925fe74ac615da17b5128782e5345631f056158c2e857962fcb18f9e8eebb79633a1139ec879ec12f6086b06358326c11d63c10da58d53e42e01d4b1853d8e2eceab9e4b18f27a92c75222bb315518612c63cfa17635c58c5c1c3e0e08870fd5821ac18d60bfb0b0382a6c17422b10c858c7ffc12cea9114f98702c754620c36c058c7d5443a1ff3185ff8293d5e629f31e698aa8c3de630a7d1fdb6bcc617fea911052763cc614f61e7b04bd85eac10d60c6b054387c1c3c0e745f0ba16ecc617fe1fff66988344c16261fa70beb8284c3bfe1617041982d35fa62236919e48d703fa63)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x540104477d1663cd2e45905bb82fdc8a31e459c9b8914642fde3529059ba302417f2d371228c7a16618020bff0fff87a0410120c0904a387a9c2b4e97e119479731300b316ed05ff85ffc3ffea7990b8e87a9c2dfe177f040b820cc12ea6e6563a48777b4f330c0105ff85ffc3ffe939968cc876043eae09d70633820cc12ea6e656d348315b27330c0105ff85ffc3ffe1e8104c08238419c2080906048251c194e15a74bf090fa41066159105b5823ac19d617ab0635829ac3af60a8704bd8241c76c2362904a6a19243c4dd1998506830042dda0bff0bff87ffd0d320d6505b2833bc3f3e0c5f05af85b9c12ea09490419a9a65b9520a9ed34cc253412fae800c34cc2ffc2ffe1fff714c8303c1a1e1e6704ba8252410666e65460482bdb25331fff664c78a6617fe1fff0f82a9c65a132cf19544cbd2658932167f664cc2f9d49321edefa4cc2ffc3ffe0d1f067385bbd49332bd73732712663ffed899784cba2643dcdd89985ff82f7dd1331ecd504c6a26617fe1e7d0abe82f7be133094915eb91463a1330bff0bff85f4d67e1a09985ff87ffd9e32ef19060b87b9c14ea4724f78cc252457aec2b0e78cc2ffc2ffe1fff0fbf85f9c13be1e7523ca69c6615da16ed05ff85ffc3ffe1f156d3482dfc3efe081f05df85f9c78eed9490be99b2342f6acbe966d482e843cde25af548c83285a2320ae5067282654197e36272d2382874160e08870fae85eac18d61d7b054d8fa1c1539a9198bffb6a24197ec20954d487abba2330c010bb8830942dda17ff1f1c830cc2c660933059987ccc14661e33069985ccc11660c730bb987c2c3b1608ab054582aac1ae6170b061599c65d7d20cbf2d23b0824160e17070f838221c3d5e17ab0fd5821ac18d61feb0ebd85aec2c0e0a9b0ef4857a42d9217296ff4876c43c6209f10422826e41786d0190b4e82a7419821f410614878f4545e0c0ce80cc2bb42dda0a1d061187d74c0060a9d051489ffbbfd30c250576831c4603e1e510b62828243ef2a7e90f7683375a561a7e986008268c18a6089306608788c2d5a0c0cf5f4c5dc536120c24e5f4c5dc4184a0aed0bffa43a503d21e4d065f83395b5123e390650830cc2c6609330599828cc3c660d330b99831cc13e60a8b0555835cc2e1667197e848234416a21db10b1c827c4fffa16c504bc857743b5209a30f0882eb496f581e9840082bb43fca17314374a06c4ae8a453d29a582b942dca0ce54074828742e021ea3126761ba62ee20aed06718f8e43d420ca10619858cc12660b330f99828cc3c660d330b99822cc2f660c730ec58312c19e609f305458332c1ae609ab0b8582d2c1856671941d4831c4499e0d750f5185a8cd4320a1d040982b4415ca172d04fe87824146990e98bff879bd1b521e4d7fb4603a61662f670ffb4c20042ffe0cbf0672a1ac4141a0c6305b182f0dc2d2f3697e449cab5d6d21701060a85e543b160a330f3992b4bd6d3177132b49f464e70a09f0f9b4c5dc4184a0ce30619858cc12660b3322d6828cc3c660d330b9987e2418e61d8b0ba5827cc1a160c0b04d582d2c2ce25e610bca82dd4146209890ac482054e14675e905d4834b410261703380c943a3c2d30ce30bff87c847c722c6f0619824cc16660a33069985ccc2e9609ab05a582dd4e14616f506968234410261eaf06298ec9bb4d30bff0fffb72a43bfe09d706878347c16be167f057f8305d5e620949041c879a518120bb518cf87c143fa6dda95ed487c847c720ca10619858cc12660b330519878cc1a66173306398762c19e609f305458332c1ae6170b05a599c641a9a1771061282ffdfb52f3a967d487afc19ca9b08e7d4d691c160e1707044385eac3f560c6b0ff585aec15361de9060082824195a4f4f066087d043c460c0cf9d4c2ffc3fca83a90f5f835d584124a190ad760ea619caed08fed4c2ffd5b51bda986a6a76a3bb530ba17e58676a617fec5a956d4c35bd9b5353e346d4c2c1c110e17ab0635875ec15360ba11c88716a617fe0a0d6d4487afc1742c2090ad7aa6a7e3520c3333e2824cbe353aaa94b54831cc14e616730519878cc2e661e73040582c2c1916164b04a58772c2d561f730fc599c65d69196a98400985643ce609730519878cc3b160a8b14dbb9f247d11aaa9840085dc417961fcb209c91ee414660d330f1885c0418e60d7332b4827c3b9531fff0419a192418ce1e67067385b9c17ce1fe70b0bb12a3c9531fff54888259b8953dac905da8c67c3f6abac90f348ae7c18721e7d70e4a5ca43e428889052482db414121feb060dac7442f56086b060987c6c180e0b071f5d85dec3bd221471d2965ca63ffeab290fe5830ac82720d330459835cc3e66c5c95a146aca63ffefc290499834cc1ae667190b38879c414621e516d1487d9c1a9a0c6366948b94c14923e54e694c30042dda0d4d6c848318ca7c62e53058385c1c110e086b0bd587eac18d60c1b048d8796c11b6083b065d826ec3af616bb054d82825ac52094135b4831a4153a17150ec68563412da1775069183033ac530c0105108308441be1d8d0f74824e42b72b1c8ed14c30043ffe167930acbe2242ece15e70b9182b358412ce2148a0834e43c820878fe14c7ffda85229b70ec5828cc3ce6671962e4859c56853dc090fb3750a63ffe8bc90fb38e53d705267196e04859c370530801057687ffc3ce609730519878cc3b160a8b73e485c042dca81b10bcab6a24102a0d4d0af382874b48e159d0443b562418d61767054da36258411e7c9861282bb4182a0d310bca859c415ca1e25050e833742dba1f78c5e4c200415da1fff62e4879cc12e60a330f198762c3d660b810b8085b04182a1795047282b9419ca0a1d0af387d742dba0acd5c647172610021fff338c92ff42bce0acd06318b94c10d60c1b68e48fa236393096d3922747262ee25e61378c7872618e60a730b39828cc3c661733061985acc3ce6080b05858322c2c96094b0ee582f2c2d561f730fc58f8e4ce32aac8dd64ea444653ddac9c60482e943f4a6102d564c200415da) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x167ac682c2825b1a2c404da82c5b4d2ff20b7104b8a1344151ac678c282c30943ffe1f755b0285fe4100a1f670bb382f45844217237310a450454f60ca50be287ee52ff208f904b8778163af60a8712b08224c115a1e23222f85db36c0b17ff0fff82834189a0acb0b6587b2c14661e330b99830cc3ce60bcb0b55858ac2fe6247b2bbc8893c16ce800576028274417a217671aeab80144ffdec05da0283295ec722b410b04a1343680ba0051fc582995b00a0c6d4c68710161836b1d1043585dec4ac1d8058fff85db4115a3b410bd582b6c160e9e210bb382315c00bf939050468016195aaff90bb66001614f61e7b0bd5821ac3af61f076bf06bfe618020c6d4bfc82dc412e2094153fc65fe613d638bb7ce869fe618da8bf9055d85aec2f561fab05438576ca7f1abf98fd58786ce4898bf984b687c342fe9b3f985a682215e3f22561052185af43af6177b0bd5821ac13d609db05838761c18361e874afcb1be4141195f98532a3b44184a1fff125385d8c7ba293790bfc820143ece17670be29727be3f3fcf97ce8a63458df29af940fca4de5a6f181f98600830943ffe17f9040287d9c2ece23e70f68825c411f20af90fb1879049df21706e37cc30943ffe0945587c820142ecd9af985328f0ec13b61ddb05ed85eac10d60c6b0ebd87fec150e1f070f03add43f9f30c250fffa93e43ece17a30be28f0ec3ec6d8f90583820142f5642ef0bb3693e6184a17f9487cbdde41746d8f98fb182c1c190e17ab053585fac7682b0f98f84a4de416e190f9ec6885b4c11a69379172987d8c10d60c870f3d829ac2eda17eb044482dc3eef30a6504ed8576c3bb60bdb0bd587eac10d60c6b0ebd87fec150e0bfb0f838781de57208e3142f8e94ba6f3f9d11ee864de62ee21fff0f90b82e43e7a5779045e82f2c2f961fcb0415830ac14661e33069985ccc116615f30f8587acc15160aab06b985c2c3e66d8790bb3858e5d8f282790b0487b4413e2de790fb394f8c2d620c874a28825c3bcf30c250b62a19e58cf208a305bc828c412e21fa30bf59727c14d621bae33cf22e45ca586798fff8314c17463c3b0fe282d9c3c22746f585c8268be4f316ed0ff58306c2f56086b1f5d85dec5f158279850487fad63a217ab6c688c8fbd8f309450f22828243fd60c1b58e885eac10d63ebb0efd8301c160e177b13fb8e94bb0f316ed059cbe6e42f5609eb05cd8276c180e0b070fb18238c17868bb90bc2a1ee5af722b410b04828241836b1d104358768c7d766402ebdcfee459f2227ff05d182d15e3a187b98fff87d9c3c7217a335eeac7444ffe0b45050462ee62ee21fff05328234d63a20a090b04827c57b720c630fb36f6e63ffefb9167c8aaae44ffe0b674adc8ff8cdbee080362dc656e62dda1ffd05aeb16e61a8609590f4c7e6e62ee216ed0fff87fac3cb608db0ebd87fec150e0a09049c8582413e2ccb90fb3bee459f2227ff05a2bcae555720b670fe28224c155a0803435c821ac3e0e2e5315748238b0d7316ed0b0385e1c1a8608530b418e2bb55730c2504ec87ca416d1f2b98b768299478761ddb05ed821ac18d61f070f038238db2a208930ed18fb4474a5ccb98612b62e4194a0b450fa289ffc112615d90f6485e8c16d21729254b762e618c6523f172985f159173086b048d89704e489b0b98ff2988f411523bf4f05cc5dc42dda1fff28008feb4737e1d8b05c58212c14661e330459879cc179616ab0b1587fcc449e0b67589c85d9df2720a090b0482d1413e2e5390bd5875ec150e25614b1c87d9c178a0a651e1d8576c3bb608630bd187eac10d60a9d044982e1c3e0e162305569d313ca731fff04ed82994178ad638fc9cc7fac183617ab04358301c160e177b1e5d8958563a1b1398f22ab8e414121feb060d85eac10d609db0bbd829944ac21fc558e86b8e62ee2160904f8bd8e63ffe88616b1cc7d9d2c730b815748798e617fe17ff0fff85bfc2efe0975040b768e62dda0bff0bff87ffd60720b1d0b8e87c742e261f13055387a9c19ae16d705078287c2cbe1fbf0b7f878742efe081704198252458420c070bd5875edb0720c4f54889338c3b6dd839a6ec9b9943b6e1ddf432482fe450eedeb0d81cc5ffc3ffecbd9063282e952fc297d9067f87d5c181e081f062f82efc2fce89d936468f55c18922154cbecc2ffc3ffe094905248319c3cce0ce70b7382f9c182e16172b8672f67b5b289d9436cadb655db2083372ecaf7643eee0cef525882a3b7bb31fff66ecad7643f2e85d90b73737663ffe1f1742ec8799b6bb3a4b148588325d0bb1e5d98ffb87e7d4962178ec2ecff1657db2c0b1548887a3d42b2a6d90bd0bc76313b3b9496b6c7c7670db2b6d9576cb02c41066a9110f47a85653db2a6d8df6cc31dd52220836cf6cd2454eb362d80d76cc30043d020981525887b1b6db30bff736c75b662ffe0c0f54ac79b661a1ec958d36cc2bdd4962098ec36cc5bb4113a0c9d725876b6618021681060082ffc2ffe1fff486c87a0412c2080906048251c168e0ac70fe38289c3e4e0ca70b538569c3f4e5cc5041982dac11d60ceb0bd5831ac14d61d7b0543825ec120e3b611b14825343c4ee85905fc85c155be21f46c86cc2ffc3ffead5941acbad6410ce0c670b338799c11ce0ce705738779c17ce1fe7060b8585c3c8e6e650f73b51c43ffe0bf90b82ab7c414cdeb598b7682ffd86b209c30ae18247414261dff0f82879f58f61c359f4acabac306b317ff067f8303c103e0bbf1e3b9b2335ab317ff0fff85e946202b7f1054387a1c2f56086b05b587c6c2ef61fd30607aafc42fcde959d0acac56352b3f7d10fc77256617fe1dff05afbfcc362b36e657a4ca4a6415eef098d0ace7964190a177705f79146549620c8ecf2ced96411ee08ef05cf914654962168edb2ce1964162e099706ab9146549620896c32cdf985b4b1fa598faa82e4c3c05da59c52c85f1c2e4e4519525885b1b14b3f45952588213c10ee0b8f0bc782a3c192e223f5e2c7f1663b42fa30de2cc30958162adf105fc87fe46e9e) (ReplayFast.packedGroup 6 0x247b04d0830cc146615f335086fb963b428ae504f5857ac3bd617ab0fd5821ac12d61feb0f0d85e6c3ed61ddb050482f842da20b450f488f8cc14ca26570b4c62b9616e2d4e50652ad39585ca17ab0ff58b5eb85cb0b6b05cd87a442da20a0918e38206c2d321fab0f2c835ac2e21b4e58bf089a4ba9cb1f550b68828247f161feb050d829942f560a6b0ba282eec14f6158704d690d3be1cb08012245898fc6ddebe650f9485c043dc20cd11c786fd9610020c2505ff85b642d4a17d90eec82f3c3c5e1ec90fc29122db2ca0a3151b285ac41ade1f290bb4857cc3be60a330f19830cc1566247b7e88af9942e01a36585ffb7195d0ca0c250f9482b142ed215f30ef9828cc3c660c8b044587de4114650d30ed085d8c16e20bc30f28826e3b2cb0801773287ca42ed215f30ef9828cc3c660c330559891edfa2217015f32b71945b85be6585da8c67c182a1f94f732c2ffc1adea66504f585eac3cb608db049c8318c3df1a66586b8825c43e421e5126fe6e9962f5609eb11e16699617fe1fff0f338339c2dce0be7040b8305c2c2e08330442b7e9384cb8865054d831ac17d63dd0ee32c27ac81a61deaf632c5eac12d6b46506b89fd4c3bd5b46586008f7443bd68131043587dac3cf60ced0544826442c421710f432c5ac41adda86584f5829ec69218865860087d043bd1b06585ff87ffc13aec065063368196f7860b70e032c28e412eada38ffd2d6fe487d2da38efd2f18956a4af0a57bd296fe487d2e858fbd2c7ffd654a09a51c08828e417b21fd9061c8219c2cce0ae70f2382d9c1acee4a90533bb6943c4608ad047185c1c3e0e1fab043582e1c3cf652af0b21833b3db4bc2a540d28224c14121feb060d85eac10d6c5a50fa98b94b8b4b0c250fff827ac14f60b070bb699a543ec608e30efa85d9c114617a3040287b243ece0ac54b6260696184a16ed0fff82a1c3d0e15870bd5821ac14d609eb058385dec5ca60a1b334a8238c114617670691820143d920a9d043187d9c158a7bc34b626ca97b47209750fdabf294cf1ec2a58656a0a969e9e5a46fe52c7ffc18261e230456ac74411c60b070b8387c1c2f561fab0435b78143c361ddb050487d1414ca88a50533b92a4e48ad9096f046229613a2b504f852c5ffc3ffe0ca70bf39ffe4d91a0c7544ec82e844b5ecb2506098788c11c60b070f838221d1b5217ab0435831ac2db61f6b0eed82a6c2bd23b414d92c7d1414ca3277041272c962dda08932d2387c1c110e086b06358776c2c0e0a9b0ef4a349414ca1fc5056989b1c12ba0d42c692c32947d0e2b86da92c79f44ac21d7b0bbd85eac10d60a7b0f43a6494fff289d8cc92f449560720ced2dfc832b4115a3c4b0449744963ffe0bb54e04a751575921e43194f825d4693e319f0fdab02c5186208670b338239c15ce0a170f23a141567f1c625f622bcd152f8ada394ea2bd0943cfa25610bde8210d13b21d7b05bd85dec2f561fab04358276c148e0c1b0f4382995984a1f4505047309611266df714e37d0962ffe1fff4c1285f9d13b20c750530bd9146f9e0b710f84aa743304b1fb57b22adf153f8a0ba358e8a5fe411260a870bd5829ec141216890f8485db4151a0970cfe2c7d545ca61f63043593d3c3f766878dbe2c304c3e8af1d0cbe2c7ffc134a38112dfc9ffe414720bd90fec8219c2cce0ae70ff38285c3c8e0b6706b3a2d15078a1fb504368dd7b078b1fff47a28310c14ea1ee772e2b571418260ba30fb18f94cbe9dd5c5e862b6b141125e5c5861287ffc150e1e871dd185eac10d609eb05838b94c11c653e3045182f0c16461f670bb382b142ff21ec94b62879448eca1f0b0445828cc3c660c3305e5877cc48f65494cb62c2dc412e21f21051882e0555723ae12d1276b17b98a17ab0ebdaf3142e0e1f070fd5821ac3c361e7b6162897042ed9c2c584b682824e48aa090de62cd2bc2dd9dcc5861287ffc13d60a7b058387d8c11c653e30fd182f0cb93e15930fb385d9c2eda17f90f6482a341ae209710f90879455572343123b2743162dda1feb060d8286c2f56086b053582c1c2ef62e530ac38238c3f46245ec7a2cdd7c18da16ed2637a86c43f467e5f28699e3cc153a08e3142f8588c128608932ff382e0b168b1e4322797cd163ffea345051c830e5c9520a66d1a2f68e53a8aad450f3ea27657592c0b0cea2c5ffc87d20ca6d6a2c30943ffeb6451a4f825d414ea1fb504338599c11ce0ae7050b8791c3dce15e70533b92a4109a1e6968cc830143ff217670fb3b7a15ec8a094506a28224c2f462e530fb1821ac3f7680b127a77d917eef29af8db22c30942ffe1fff047f8229c2eae080f0ff78217c3b7e17e744ecb3c64197e09b70f3482135a3320c050ffc87abc3cde8da90fb18238c2f4608632e4f7b116184a17ff0fff832942d4ada394e04b9e1411fe08a7065385d5c101e1fef042f876fc2fce89d9678c8f1dc197e0c750f3482e844b5e37cf6bc2826dc109ad199060287fe43d5e1e6f0be2a36a411260923047175e1616e216d1413c79e163ffe349f21f48c67c12ea0a750fda8219c2cce08e705738285c3c8e1ee70af3ad615870a16d1468270e16184a1fff0533b92a4109a1e690f3eb4664180a17670be8a09e36b0b0c250fffaba1414cee4a90426879a43cfad199060287fe42ece1f670be2b7a1411260923047182c1c2e0e17ab0fd58796c2eb61629224a77a16150e17ab058394f8b5d0b0c010b76ad4151a0aa085060987f142f8a08d305698b94c10d6159b0fcd879ec2ff61607040c85db41512c4850bd5820ec197609bb0ebd85dd44ac21f6306a18321c14d617eb05b8825c41042168d0f2085c542d32161d7d2c71216180209eb05ad8341c160e0b710bb187d8c4ac217bd0fbd87c8c3c820c6b74a082ee3410b0c010fffa5fe416e209710f90ab414155a0a8912e08224c10d60a870b438256c3eb6177b172985eac3f561fa112b082be417361edb194f8790503f21f67069c82094dbee0bb90eccb3d042ece27ff0f64b3e44aef2263ed682c5db557f2))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0xdb5505db85c15e92a0a4eedaac7c155e619b5585ff87ffc16bec0650b7362d5617fe1fff61aa8799c19ce0be7040bbe55386ab0bff60328343c1a3e167f0b7fbd5543b420bb705d0abcc3eaab885552aa6d55617fe1fff0effb01942c2da55585ff87ffd72aaf955efd28305b72ab0bff6032857fc134e1ed704878247c1abe0a7f05dbabcc43cd208396d1c821d457aece556ed4828243fd629af060d73957bb52f2550bd582dac3e360b070af48238c3ec6202f05bd87eac1ad61de10f488a9dc16b20ba311177c95617fe16db0ebdb915500b2084d0f5f832b4b48e70074152b36a43e0e08870609821ac18d61ddb054da6c942bd1e455861285bb417fe0c050ffc856bc1ade8da9047187d8c164678c4c42ac2ffd34cac0650aff877fc134e1ed704878343c123e0d5f05af829fc15feb99562ca859d410eac7955dca820e46f9ec26505b871e57772aef317c88875eb772b0c2505ff8ca7df52a08050ad788f9d582a09eb0af5877ac2fd617ab0fd5821ac14d6096b041d832ec13761d7b05438786c170e1f6b0eed879ec190e17756f0a716576072a8650eecbb193732b0bff70caac0e470220a090ff5b0a542f560bdf04f5b7a5416e1e19595eb8ed042f5609eb05b8aba553629de95861282ffc3cd2a694d74ac309417fe0a09060d821ac2ef6ef31194fa9a57e92a08050ae8856bbf52b0bff0f34bd25417bed03115eb8598410ca1da5764ab0a544e8209eb053dac0c3852b1feb060d85eac10d6177b206d98b6bd92ba8650bd5875ec81b6595afa4ac7c55fa2a1f3d2bbc87f4c2f961fcb0615822143c660d33045987acc1ae61f33123d876842ee20bff660aa6c542c12a09104f887d8c11c653e30fd182e8c1ade5c9f0ad7b9c542fb20bcf0f64b3e43ce2b0bff6d1c8c67c10eafb9149f2b3e44179d9b15850487fac183617ab0435827ac160e177b06b887d8c11c6bcc505468eabbfa2b0bff5e0a856bc1a0a1fd3560a876856a2a15d12e016d45613d615eb0ef585fac2f561fab0435829ac12d61feb041d832ec13761d7b05438786c170e1f6b0eed879ec190e17752142821d41412de158f68825158c2a0a910f44825b44b82c21505d182ac43ec636d10b467185614caca15054489705842a1e910fe282ac42e21ca158b7685db45e4e0c6d0fd18224c153a2faf5e627085612da25c105d182633782b0b390fe982215a02aac158ed0b3057a82ab41517a7a8193682bba650ff57505613a20cad504882dc4b48e09eb0ef585eac10d60a870f3d85db418da0893258b8788c2ec5d01585ff87afc19cabf656d1c8c67c10eaf3e506b7830042d620c630ed0835c413d617eb0bd5829ac3cb608db041d832ec13760c87049c85dd4a7c658270ac685c846da1f3e5f8f289ffc3b4293e5c4f2835c413d615eb0ef585eac3f56086b0ff58786c2f360bfb0eeda579414ca0b451da065796194a0a090bf085b442dda1f551f1987a242d326b0b055682574140589e58558afb93e3cb0c250aec87b25e1ca) (ReplayFast.packedGroup 4 0xb635471aab8d43cd296350632825242c920c490b48a7b543efe178d561a6b8d62ffeb0650fab638d62ffe99d506076d8d62ffeb555067f658d7a1320ba156ea8309417febed56e6a85e35106aac350aff8269c3dae090f048f8347c1abe0a7f0b3f82edd00b20a096ed4830143fd6226f0ad76b0d6184a17ff5f6ab019411fe08a70bab8203c3fde081f042f876fc177e09b7402c828243ff22cb10f37620d6184a17ff5f6a877c417e2ddd56032823fc114e1757040787fbc10be1dbf1e3b826dd00b20c050ffc87abc3cde09451637a36a4700e1f1b044d8326c2f561fab0435875ec2eb60b870eed829942f8a0893049182d8ce98a0cf904448e9a3bbab0bff0bff835343efdadd585ff85ffdabaa1f7f0ae6a2753abab17ff5f6ab0194103e0bbf684c82335bf49b9d5d798b67562b9ac0b0cceac2ffc3ffe0d0f60328799b13ab1fd36e6a7c7563ffebed5063282e943f4a09496d1c8205c16da9ed4df6ac5ffd36aa0c5ecf6ac2ffc3ffe9ad55aaa8c67c1292ec310524858d43cce0ce705f38305d75920a090f3eaf35335ab0bff0bff87ffc3efe0cff06078207c177e17e744ec831d418920a091e3baf357e4f2b1d0ee6ac2ffc2ffef8d50bbf87dfc19fe1f5706078207c18be0bbf3ffca27643e0adfa4fc6ac2ffdff4ab0655aaaa6d5516aa0bf90ed2b68e5cc72349f606ab01942cfedf54e06ac7ffd34ca0a6715cfaeb23beab0bff60328af5c2bfe09a70f6b8243c1a1e091f068f8357c15fe)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x17a56e6a85e352e6aa53544ec65cd62ffeb6350f3485c15e66a08ff045385d5c101e1fef042f876fd00b209b6f99ac2ffc693ea3356032b6d54176da3358fffad8d410ce1667047382b9c142e1e47402c8299b9a6b17ff0fffab8d58a6a17e778ea8353513a9a535dd64b67538a6b8e35571aaa4d513b2f1d56032ae75513a9a93585ff85ffd7daa) (ReplayFast.packedGroup 1 0x3ffe80b50fd28219470227ff96e6a879a55222692305ffa02d43f4a08651c089ffe5b9aa1e695488b01947f5d80b5c71ab68e5cc729d45669a82fe4174a))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 38 ||| pos 60 ||| neg 66 ||| neg 77 ||| pos 79 ||| neg 96 ||| neg 107 ||| neg 124 ||| neg 125 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 38 ||| pos 60 ||| neg 66 ||| neg 77 ||| pos 79 ||| neg 96 ||| neg 107 ||| neg 124 ||| neg 125) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {f : Nat → Bool} (m : CertH5.Model f) (extraU0 : Valid f (neg 56)) (extraU1 : Valid f (neg 48)) (extraU2 : Valid f (pos 38)) (extraU3 : Valid f (neg 8)) :
    Replay.Claims f s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed313Bank.Shared0.bankLink m extraU0 extraU1 extraU2 extraU3)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 38 ||| pos 60 ||| neg 66 ||| neg 77 ||| pos 79 ||| neg 96 ||| neg 107 ||| neg 124 ||| neg 125)) (b38 : f 38 = true) (b60 : f 60 = false) (b66 : f 66 = true) (b77 : f 77 = true) (b79 : f 79 = false) (b96 : f 96 = true) (b107 : f 107 = true) (b124 : f 124 = true) (b125 : f 125 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [77, 120, 133, 155, 158, 193, 215, 249, 251] := by
    by_contra hno
    have : (neg 38 ||| pos 60 ||| neg 66 ||| neg 77 ||| pos 79 ||| neg 96 ||| neg 107 ||| neg 124 ||| neg 125).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 77 : Nat) ||| 2 ^ 120 ||| 2 ^ 133 ||| 2 ^ 155 ||| 2 ^ 158 ||| 2 ^ 193 ||| 2 ^ 215 ||| 2 ^ 249 ||| 2 ^ 251).testBit k = false
      have h77 : (2 ^ 77 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h120 : (2 ^ 120 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h133 : (2 ^ 133 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h155 : (2 ^ 155 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h158 : (2 ^ 158 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h215 : (2 ^ 215 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h249 : (2 ^ 249 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h251 : (2 ^ 251 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h77, h120, h133, h155, h158, h193, h215, h249, h251]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 77/2=38 by decide, show 77%2=1 by decide] at ek; simp [b38] at ek
  · rw [show 120/2=60 by decide, show 120%2=0 by decide] at ek; simp [b60] at ek
  · rw [show 133/2=66 by decide, show 133%2=1 by decide] at ek; simp [b66] at ek
  · rw [show 155/2=77 by decide, show 155%2=1 by decide] at ek; simp [b77] at ek
  · rw [show 158/2=79 by decide, show 158%2=0 by decide] at ek; simp [b79] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 215/2=107 by decide, show 215%2=1 by decide] at ek; simp [b107] at ek
  · rw [show 249/2=124 by decide, show 249%2=1 by decide] at ek; simp [b124] at ek
  · rw [show 251/2=125 by decide, show 251%2=1 by decide] at ek; simp [b125] at ek

end Packed313Bank.L1Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed313Bank.L1Proof : Packed313Bank.R3.H2 := by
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
  have b60 : assign p 60 = false := by
    rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (59, true, false) (by decide)).mp ⟨i, (coord (q i) 59 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b66 : assign p 66 = true := by
    rw [show (66 : Nat) = CertH5.slot 1 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (1, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 1 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b77 : assign p 77 = true := by
    rw [show (77 : Nat) = CertH5.slot 12 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (12, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 12 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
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
  have b107 : assign p 107 = true := by
    rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b124 : assign p 124 = true := by
    rw [show (124 : Nat) = CertH5.slot 59 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b125 : assign p 125 = true := by
    rw [show (125 : Nat) = CertH5.slot 60 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (60, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 60 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact Packed313Bank.L1Data.block (assign p) result b38 b60 b66 b77 b79 b96 b107 b124 b125


namespace Packed313Bank.L2Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed313Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x3fe).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x0

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 2 code 0 1 == pos 38 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 38) := by
  have hr := Replay.Compact.run_sound f s0 2 code 0 1 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {f : Nat → Bool} (m : CertH5.Model f) (extraU0 : Valid f (neg 56)) (extraU1 : Valid f (neg 48)) (extraU2 : Valid f (pos 38)) (extraU3 : Valid f (neg 8)) :
    Replay.Claims f s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed313Bank.Shared0.bankLink m extraU0 extraU1 extraU2 extraU3)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 38)) (b38 : f 38 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [76] := by
    by_contra hno
    have : (pos 38).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change (2 ^ 76).testBit k = false
      exact Nat.testBit_two_pow_of_ne (by omega)
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl
  · rw [show 76/2=38 by decide, show 76%2=0 by decide] at ek; simp [b38] at ek

end Packed313Bank.L2Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed313Bank.L2Proof : Packed313Bank.R2.H2 := by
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
  have result := Packed313Bank.L2Data.last (assign p) (Packed313Bank.L2Data.link m extraU0 extraU1 extraU2 extraU3)
  have b38 : assign p 38 = false := by
    rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (37, true, false) (by decide)).mp ⟨i, (coord (q i) 37 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  exact Packed313Bank.L2Data.block (assign p) result b38


namespace Packed313Bank.L3Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed313Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x7fe).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x0

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 2 code 0 1 == pos 125 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 125) := by
  have hr := Replay.Compact.run_sound f s0 2 code 0 1 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {f : Nat → Bool} (m : CertH5.Model f) (extraU0 : Valid f (neg 56)) (extraU1 : Valid f (neg 48)) (extraU2 : Valid f (pos 38)) (extraU3 : Valid f (neg 8)) :
    Replay.Claims f s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed313Bank.Shared0.bankLink m extraU0 extraU1 extraU2 extraU3)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 125)) (b125 : f 125 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [250] := by
    by_contra hno
    have : (pos 125).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change (2 ^ 250).testBit k = false
      exact Nat.testBit_two_pow_of_ne (by omega)
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl
  · rw [show 250/2=125 by decide, show 250%2=0 by decide] at ek; simp [b125] at ek

end Packed313Bank.L3Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed313Bank.L3Proof : Packed313Bank.R1.H2 := by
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
  have result := Packed313Bank.L3Data.last (assign p) (Packed313Bank.L3Data.link m extraU0 extraU1 extraU2 extraU3)
  have b125 : assign p 125 = false := by
    rw [show (125 : Nat) = CertH5.slot 60 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (60, false, false) (by decide)).mp ⟨i, (coord (q i) 60 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact Packed313Bank.L3Data.block (assign p) result b125


namespace Packed313Bank.L4Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed313Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0xffe).1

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
private theorem link {f : Nat → Bool} (m : CertH5.Model f) (extraU0 : Valid f (neg 56)) (extraU1 : Valid f (neg 48)) (extraU2 : Valid f (pos 38)) (extraU3 : Valid f (neg 8)) :
    Replay.Claims f s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed313Bank.Shared0.bankLink m extraU0 extraU1 extraU2 extraU3)) _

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

end Packed313Bank.L4Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed313Bank.L4Proof : Packed313Bank.R0.H2 := by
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
  have result := Packed313Bank.L4Data.last (assign p) (Packed313Bank.L4Data.link m extraU0 extraU1 extraU2 extraU3)
  have b77 : assign p 77 = false := by
    rw [show (77 : Nat) = CertH5.slot 12 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (12, false, false) (by decide)).mp ⟨i, (coord (q i) 12 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact Packed313Bank.L4Data.block (assign p) result b77


theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 :=
  (Packed313Bank.R0.main (Packed313Bank.R1.main (Packed313Bank.R2.main (Packed313Bank.R3.main Packed313Bank.L0Proof Packed313Bank.L1Proof) Packed313Bank.L2Proof) Packed313Bank.L3Proof) Packed313Bank.L4Proof)
