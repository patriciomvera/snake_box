import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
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


namespace Packed312Bank.R0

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
((∃ i, q i = (fun h : Fin 6 => (37 : Nat).testBit h.val) ∧ s i = s 0) ↔ False) →
((∃ i, q i = (fun h : Fin 6 => (7 : Nat).testBit h.val) ∧ s i = s 0) ↔ True) →
  (∀ z ∈ ([(35,false,true),(35,true,false),(7,true,true),(31,false,true),(21,false,false),(11,false,true),(41,false,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
((∃ i, q i = (fun h : Fin 6 => (37 : Nat).testBit h.val) ∧ s i = s 0) ↔ False) →
((∃ i, q i = (fun h : Fin 6 => (7 : Nat).testBit h.val) ∧ s i = s 0) ↔ True) →
  (∀ z ∈ ([(35,false,false),(35,true,false),(7,true,true),(31,false,true),(21,false,false),(11,false,true),(41,false,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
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

end Packed312Bank.R0

namespace Packed312Bank.Shared0
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def bank : Replay.Store :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 738254851)))) (.fork (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9060786307) (leaf 9329221763))) (.fork (leaf 10939834499) (.fork (leaf 13087318147) (leaf 9329238147))))) (.fork (.fork (.fork (leaf 10939850883) (leaf 9866141827)) (.fork (leaf 10939883651) (.fork (leaf 13087367299) (leaf 10939949187)))) (.fork (.fork (leaf 13087432835) (.fork (leaf 955748349207967563039883952259) (leaf 1089541))) (.fork (leaf 20341837570051) (.fork (leaf 20342374440963) (leaf 37934560485379)))))) (.fork (.fork (.fork (.fork (leaf 37935634227203) (leaf 78582687194285503361908741)) (.fork (leaf 77524764762243) (.fork (leaf 81922811273347) (leaf 90718904295555)))) (.fork (.fork (leaf 108311090339971) (.fork (leaf 81923079708803) (leaf 90719172731011))) (.fork (leaf 90719709601923) (.fork (leaf 108311895646339) (leaf 108312969388163))))) (.fork (.fork (.fork (leaf 1105927) (leaf 12645390409731)) (.fork (leaf 21441483431939) (.fork (leaf 21442020302851) (leaf 39034206347267)))) (.fork (.fork (leaf 39035280089091) (.fork (leaf 79187223900077411688054791) (leaf 78624276406403))) (.fork (leaf 83022322917507) (.fork (leaf 91818415939715) (leaf 109410601984131))))))) (.fork (.fork (.fork (.fork (.fork (leaf 91818818592899) (leaf 109411004637315)) (.fork (leaf 91819355463811) (.fork (leaf 109411541508227) (leaf 109412615250051)))) (.fork (.fork (leaf 1122313) (.fork (leaf 22541129293831) (leaf 22541129293829))) (.fork (leaf 22541666230281) (.fork (leaf 79791760605869319544422404) (leaf 92919001325703))))) (.fork (.fork (.fork (leaf 110511187370119) (leaf 110512261111943)) (.fork (leaf 92919001325701) (.fork (leaf 110511187370117) (leaf 110512261111941)))) (.fork (.fork (leaf 110512261243017) (.fork (leaf 1138699) (leaf 14844279480323))) (.fork (leaf 14844413698051) (.fork (leaf 23641312026627) (leaf 85221614641283)))))) (.fork (.fork (.fork (.fork (leaf 85221748859011) (leaf 94018647187587)) (.fork (leaf 111610833232003) (.fork (leaf 1155085) (leaf 15944059559941)))) (.fork (.fork (leaf 24740152582149) (.fork (leaf 24740957921293) (leaf 81000834017453136196747268))) (.fork (leaf 112710479093893) (.fork (leaf 119690002524450360552145028) (leaf 1171471))))) (.fork (.fork (.fork (leaf 17043571204103) (.fork (leaf 25839664226311) (leaf 43431850270727))) (.fork (leaf 25840603766799) (.fork (leaf 43432789811215) (leaf 43433863553039)))) (.fork (.fork (leaf 113811198697607) (.fork (leaf 113811198828687) (leaf 120294539230241169366663302))) (.fork (leaf 120295719821861886777966726) (.fork (leaf 1187857) (leaf 82208726765350394861289480)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752)) (.fork (leaf 1204243) (.fork (leaf 14844950634499) (leaf 28039358603267)))) (.fork (.fork (leaf 85222151577731) (.fork (leaf 85222285795459) (leaf 1220629))) (.fork (leaf 15944596496389) (.fork (leaf 46731190542357) (leaf 46730922074117))))) (.fork (.fork (.fork (leaf 46732801155093) (leaf 46732801187861)) (.fork (leaf 46732801122309) (.fork (leaf 83417800140907063963435012) (leaf 86321931657349)))) (.fork (.fork (leaf 99516339658901) (.fork (leaf 99516071190661) (leaf 122109330011298504329281668))) (.fork (leaf 1237015) (.fork (leaf 17044108140551) (leaf 30238650343447)))))) (.fork (.fork (.fork (.fork (leaf 47830836387863) (leaf 30238247673863)) (.fork (leaf 47830433718279) (.fork (leaf 47832447000599) (leaf 30238650327047)))) (.fork (.fork (leaf 47832447049751) (.fork (leaf 84022336846697872777953286) (leaf 84023517546408279781031942))) (.fork (leaf 87421443301511) (.fork (leaf 100615985504407) (leaf 118208171548823))))) (.fork (.fork (.fork (leaf 100615582834823) (leaf 118207768879239)) (.fork (leaf 118209782161559) (.fork (leaf 122713866717090412655427718) (leaf 1253401)))) (.fork (.fork (leaf 84628054252200188107210760) (.fork (leaf 84628054252200188107194376) (leaf 84122774184073))) (.fork (leaf 119307280490633) (.fork (leaf 123317222723171364021371016) (leaf 123318403314792081432674440))))))) (.fork (.fork (.fork (.fork (.fork (leaf 123318403422882320981606548) (leaf 123318403422882320981606536)) (.fork (leaf 123318403422882320981590152) (.fork (leaf 26) (leaf 154)))) (.fork (.fork (leaf 3959660571) (.fork (leaf 6107144219) (leaf 3959676955))) (.fork (leaf 6107160603) (.fork (leaf 3959644171) (leaf 6107127819))))) (.fork (.fork (.fork (leaf 698225385127853240133640929290) (leaf 10671595675)) (.fork (leaf 10537361547) (.fork (leaf 12550643867) (leaf 14698127515)))) (.fork (.fork (leaf 10671579275) (.fork (leaf 12550660251) (leaf 14698143899))) (.fork (leaf 12550627475) (.fork (leaf 14698111123) (leaf 12550627467)))))) (.fork (.fork (.fork (.fork (leaf 14698111115) (leaf 14698373275)) (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 1286173) (leaf 15944730714125)))) (.fork (.fork (leaf 51129237069845) (.fork (leaf 51129237069837) (leaf 51131384569883))) (.fork (leaf 85837127663781805736230924) (.fork (leaf 86322065875085) (leaf 121506572230805))))) (.fork (.fork (.fork (leaf 121506572230797) (.fork (leaf 121508719730843) (leaf 124527476834463938610626700))) (.fork (leaf 1302559) (.fork (leaf 17044242358287) (leaf 34636696870927)))) (.fork (.fork (leaf 86441664369572614550765582) (.fork (leaf 88521357615247) (leaf 87421577519247))) (.fork (leaf 122606218076311) (.fork (leaf 105014032031887) (leaf 122606218076303))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 122608365592731) (leaf 125132013540254747425161358)) (.fork (leaf 1318945) (.fork (leaf 35736342749201) (leaf 35736342732817)))) (.fork (.fork (leaf 35736342700049) (.fork (leaf 106113677910169) (leaf 123708011454623))) (.fork (leaf 106113677893785) (.fork (leaf 123708011454621) (leaf 123708011454617))))) (.fork (.fork (.fork (leaf 1335331) (leaf 54428308889603)) (.fork (leaf 54428443107331) (.fork (leaf 54429248413699) (leaf 124805644050563)))) (.fork (.fork (leaf 124805778268291) (.fork (leaf 124806046703747) (leaf 124806583574659))) (.fork (leaf 1351717) (.fork (leaf 29140078370853) (leaf 24741763391493)))))) (.fork (.fork (.fork (.fork (leaf 55528357437477) (leaf 29139809902597)) (.fork (leaf 55528894308389) (.fork (leaf 55528088969221) (leaf 29140078338053)))) (.fork (.fork (leaf 88255274378863047984037892) (.fork (leaf 88255274414894044026257412) (leaf 99517145063557))) (.fork (leaf 125906229469349) (.fork (leaf 125905424130181) (leaf 126945623549545180858433668))))) (.fork (.fork (.fork (leaf 126945623585576176900653188) (leaf 1368103)) (.fork (leaf 30239724216359) (.fork (leaf 25841275035655) (leaf 56628003282983)))) (.fork (.fork (leaf 30239321546759) (.fork (leaf 56628540153895) (leaf 56627600613383))) (.fork (leaf 30239724199943) (.fork (leaf 88859811120685952352403462) (leaf 100617059377319))))))) (.fork (.fork (.fork (.fork (.fork (leaf 96218610196615) (leaf 127005338443943)) (.fork (leaf 100616656707719) (.fork (leaf 127005875314855) (leaf 127004935774343)))) (.fork (.fork (leaf 127005875364007) (.fork (leaf 127005338427527) (leaf 127550160291368085226799238))) (.fork (leaf 1384489) (.fork (leaf 57727112241189) (leaf 57728185999399))))) (.fork (.fork (.fork (leaf 57727112241161) (leaf 89462576903014139050622984)) (.fork (leaf 89464347826477860678582308) (.fork (leaf 89464347790445215167578120) (leaf 89464347826477860678582280)))) (.fork (.fork (leaf 89464347826477860678565896) (.fork (leaf 128104447402149) (leaf 128152926073696271925018760))) (.fork (leaf 128154696997159993552978084) (.fork (leaf 128154696961127348041973896) (leaf 128154696997156145060937864)))))) (.fork (.fork (.fork (.fork (leaf 128154696997159993552978056) (leaf 128154696997159993552961672)) (.fork (leaf 90068884532266470469812234) (.fork (leaf 90068884532267569981440010) (leaf 128759233702948603344208010)))) (.fork (.fork (leaf 59926403964965) (.fork (leaf 33538124898317) (leaf 33538124849165))) (.fork (leaf 90671650296583557193433100) (.fork (leaf 90673421238059478307651620) (leaf 90673421184014633310388236))))) (.fork (.fork (.fork (leaf 90673421238059478307651596) (.fork (leaf 90673421238059478307602444) (leaf 1433647))) (.fork (leaf 34637770743847) (.fork (leaf 25841409253391) (leaf 34637770743823)))) (.fork (.fork (leaf 91276186993368266130636814) (.fork (leaf 91277957943850287122169894) (leaf 91277957880799342247591950))) (.fork (leaf 91277957943850287122169870) (.fork (leaf 91277957943850287122137102) (leaf 131404458746023)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 129966536164050399005032590) (leaf 129968307114532419996565670)) (.fork (leaf 129968307051481475121987726) (.fork (leaf 129968307114532419996565646) (leaf 1450033)))) (.fork (.fork (leaf 35737416622097) (.fork (leaf 35737416605713) (leaf 35737416572945))) (.fork (leaf 106114751783081) (.fork (leaf 132504104607919) (leaf 132504104607913))))) (.fork (.fork (.fork (leaf 92487031319405306755432466) (leaf 92487031319406406267060242)) (.fork (leaf 131177380490087439629828242) (.fork (leaf 131177380490088539141456018) (leaf 1482805)))) (.fork (.fork (leaf 64325524299813) (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364))) (.fork (leaf 93091568007182266614972436) (.fork (leaf 93091568025198314593222676) (leaf 103915996881045)))))) (.fork (.fork (.fork (.fork (leaf 131779851142528144019587220) (leaf 131781917195880447467733156)) (.fork (leaf 131781917195880447467733140) (.fork (leaf 131781917195880447467618452) (leaf 1499191)))) (.fork (.fork (leaf 65425170161715) (.fork (leaf 65425170161703) (leaf 65424633159703))) (.fork (leaf 93696104730989123407855654) (.fork (leaf 93696104730989123407855638) (leaf 93696104703966975552176150))))) (.fork (.fork (.fork (leaf 93696104730989123407757334) (.fork (leaf 93696104730988573316399126) (leaf 132384387839312852956790934))) (.fork (leaf 132386453901671256282251430) (.fork (leaf 132386453901671256282251414) (leaf 132386453901671256282153110)))) (.fork (.fork (leaf 1515577) (.fork (leaf 35737953558569) (leaf 35737953558553))) (.fork (leaf 66524816023607) (.fork (leaf 35737953542185) (leaf 66524816023605))))))) (.fork (.fork (.fork (.fork (.fork (leaf 35737953443865) (leaf 66524816023593)) (.fork (leaf 66524816023577) (.fork (leaf 106115288719541) (leaf 106115288719529)))) (.fork (.fork (leaf 106115288719513) (.fork (leaf 136902151184567) (leaf 106115288703145))) (.fork (leaf 106115288703129) (.fork (leaf 136902151184565) (leaf 106115288604825))))) (.fork (.fork (.fork (leaf 136902151184553) (leaf 136902151184537)) (.fork (leaf 1531963) (.fork (leaf 67624059232283) (leaf 67624193450011)))) (.fork (.fork (leaf 67623924949019) (.fork (leaf 67623924883483) (leaf 138001394393243))) (.fork (leaf 138001528610971) (.fork (leaf 138001260109979) (leaf 138001260044443)))))) (.fork (.fork (.fork (.fork (leaf 1548349) (leaf 35738221977645)) (.fork (leaf 35738221977629) (.fork (leaf 68723839311925) (leaf 35738221912093)))) (.fork (.fork (leaf 68723839311917) (.fork (leaf 106115557138589) (leaf 139101174472885))) (.fork (leaf 139101174472861) (.fork (leaf 134200063987519584241811612) (leaf 1564735))))) (.fork (.fork (.fork (leaf 35738356211759) (.fork (leaf 35738356211743) (leaf 69823350956087))) (.fork (leaf 35738356146207) (.fork (leaf 69823350956079) (leaf 69823350956063)))) (.fork (.fork (leaf 106115691372719) (.fork (leaf 140200686117047) (leaf 106115691307167))) (.fork (leaf 140200686117039) (.fork (leaf 140200686117023) (leaf 64)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4362592317) (leaf 4362592289)) (.fork (leaf 8657575999) (.fork (leaf 4362575929) (leaf 4362575905)))) (.fork (.fork (leaf 8657575997) (.fork (leaf 4362543153) (leaf 4362543137))) (.fork (leaf 4362477601) (.fork (leaf 8657575969) (leaf 792320313167227029817276104736))))) (.fork (.fork (.fork (leaf 12953575613) (leaf 12953575609)) (.fork (leaf 12953575601) (.fork (leaf 12953575585) (leaf 17248559295)))) (.fork (.fork (leaf 12953559225) (.fork (leaf 12953559217) (leaf 12953559201))) (.fork (leaf 12953526449) (.fork (leaf 12953526433) (leaf 17248559289)))))) (.fork (.fork (.fork (.fork (leaf 12953460897) (leaf 17248559281)) (.fork (leaf 17248559265) (.fork (leaf 1109271653573455062324326301856) (leaf 1597507)))) (.fork (.fork (leaf 124807791796355) (.fork (leaf 124807926014083) (leaf 124808194449539))) (.fork (leaf 124808731320451) (.fork (leaf 1613893) (leaf 55531042021381))))) (.fork (.fork (.fork (leaf 97926681079912863791333380) (leaf 125907840344261)) (.fork (leaf 112713432342661) (.fork (leaf 125907571875973) (leaf 125907840311429)))) (.fork (.fork (leaf 1630279) (.fork (leaf 47834057990151) (leaf 118211393167559))) (.fork (leaf 127007486189767) (.fork (leaf 113812943986823) (leaf 127008023060679))))))) (.fork (.fork (.fork (.fork (.fork (leaf 118210990497927) (leaf 127007083520135)) (.fork (leaf 118211393151111) (.fork (leaf 137221566992417901034094726) (leaf 128106595147973)))) (.fork (.fork (leaf 128106595131529) (.fork (leaf 137826103698209809360273604) (leaf 137825513366366805143617672))) (.fork (leaf 137826103662177163849269384) (.fork (leaf 137826103698209809360273544) (leaf 137826103698209809360257160))))) (.fork (.fork (.fork (leaf 99740291233316286277107722) (leaf 138430640403999518663131274)) (.fork (leaf 121509793849541) (.fork (leaf 130305886871749) (leaf 130306960629963)))) (.fork (.fork (leaf 130306960629957) (.fork (leaf 139035177109791426989342916) (leaf 139034586759936223286427788))) (.fork (leaf 139035177055746581992079500) (.fork (leaf 139035177109791426989342860) (leaf 139035177109789777520525452)))))) (.fork (.fork (.fork (.fork (leaf 139035177109791426989293708) (leaf 1695823)) (.fork (leaf 61028331806791) (.fork (leaf 100949364644899552838074382) (leaf 122609439695047)))) (.fork (.fork (leaf 131405532717255) (.fork (leaf 131406606491851) (leaf 131405532717199))) (.fork (leaf 131406606491847) (.fork (leaf 139639713815582235803861190) (leaf 139639123456720932223631502))))) (.fork (.fork (.fork (leaf 139639713752531290929283214) (.fork (leaf 139639713815582235803861134) (leaf 139639713815582235803828366))) (.fork (leaf 101553901350691461298487368) (.fork (leaf 123709085573325) (leaf 132505178595533)))) (.fork (.fork (leaf 132506252353743) (.fork (leaf 123709085556937) (leaf 132505178579145))) (.fork (leaf 132506252353741) (.fork (leaf 132506252353737) (leaf 102158438020456222074355730)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 140848787191137255437123730) (leaf 48933972369477)) (.fork (leaf 48933972369429) (.fork (leaf 102762974726248130400632900) (leaf 102762089264516544363790356)))) (.fork (.fork (leaf 102762974726248130400632852) (.fork (leaf 102762974708232082422267924) (leaf 102762974726248130400518164))) (.fork (leaf 1761367) (.fork (leaf 103367511432038939215151174) (leaf 103366625961301253300994070))))) (.fork (.fork (.fork (leaf 103367511432038939215151126) (leaf 103367511432038939215052822)) (.fork (leaf 103367511432038389123694614) (.fork (leaf 122609976533143) (leaf 135804653068439)))) (.fork (.fork (leaf 135804116066455) (.fork (leaf 142057860602721072089546950) (leaf 142056975131983386175389846))) (.fork (leaf 142057860602721072089546902) (.fork (leaf 142057860575698924233867414) (leaf 1777753)))))) (.fork (.fork (.fork (.fork (leaf 66526426882133) (leaf 48934106603545)) (.fork (leaf 66526426865689) (.fork (leaf 123709622509769) (leaf 136904298930391)))) (.fork (.fork (leaf 123709622509721) (.fork (leaf 119311441666201) (leaf 136904298930377))) (.fork (leaf 123709622395033) (.fork (leaf 136904298930329) (leaf 136903761928345))))) (.fork (.fork (.fork (leaf 1794139) (.fork (leaf 67626206978075) (leaf 67626341195803))) (.fork (leaf 67626072694811) (.fork (leaf 67626072629275) (leaf 138003542139035)))) (.fork (.fork (leaf 138003676356763) (.fork (leaf 138003407790235) (leaf 1810525))) (.fork (leaf 68725718556701) (.fork (leaf 105181121531399715726983244) (leaf 105181121531399715726917660))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139103322218701) (leaf 123709890863261)) (.fork (leaf 139103322218653) (.fork (leaf 139103053652125) (leaf 143871470702081848601378972)))) (.fork (.fork (leaf 1826911) (.fork (leaf 69825364418639) (leaf 52232641437727))) (.fork (leaf 123710025162959) (.fork (leaf 140202833862871) (leaf 123710025162911))))) (.fork (.fork (.fork (leaf 140202833862863) (leaf 123710025097375)) (.fork (leaf 140202833862815) (.fork (leaf 144474900589715786290544798) (leaf 144476007398866557538582686)))) (.fork (.fork (leaf 144476007394360208863641758) (.fork (leaf 145080544100153216969933008) (leaf 145079400388508748315492512))) (.fork (leaf 145080544100153216969867424) (.fork (leaf 145080544100153216701431968) (leaf 145080544100152117189804192)))))) (.fork (.fork (.fork (.fork (leaf 98) (leaf 226)) (.fork (leaf 6913040483) (.fork (leaf 7181475939) (leaf 7718346851)))) (.fork (.fork (leaf 7181492323) (.fork (leaf 7718363235) (leaf 7181459523))) (.fork (leaf 7718330435) (.fork (leaf 876496006111077417330701516834) (leaf 15504023779))))) (.fork (.fork (.fork (leaf 15772459235) (.fork (leaf 16309330147) (leaf 15369789635))) (.fork (leaf 15369789603) (.fork (leaf 15772475619) (leaf 16309346531)))) (.fork (.fork (leaf 15504007363) (.fork (leaf 15504007331) (leaf 16309379299))) (.fork (leaf 15772442819) (.fork (leaf 15772442787) (leaf 16309313731))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16309313699) (leaf 15235309731)) (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 1876069) (leaf 59930430972003)))) (.fork (.fork (leaf 64328477483107) (.fork (leaf 57731139264581) (leaf 57731139264549))) (.fork (leaf 59930162520101) (.fork (leaf 64328209031205) (leaf 55531981545509))))) (.fork (.fork (.fork (leaf 107598678076773038304034852) (leaf 130307766132963)) (.fork (leaf 134705812644067) (.fork (leaf 128108474425541) (leaf 128108474425509)))) (.fork (.fork (leaf 134706081079523) (.fork (leaf 130307497681093) (leaf 134705544192197))) (.fork (leaf 134705544192165) (.fork (leaf 125909316706469) (leaf 146289027247455171178430628)))))) (.fork (.fork (.fork (.fork (leaf 1892455) (leaf 61029942616163)) (.fork (leaf 65427989127267) (.fork (leaf 57731273482279) (leaf 65427854876711)))) (.fork (.fork (leaf 56631493189671) (.fork (leaf 108203214782563847118569510) (leaf 131407277777123))) (.fork (leaf 135805324288227) (.fork (leaf 128108608643271) (leaf 135805726941411))))) (.fork (.fork (.fork (leaf 131407143526599) (leaf 131407143526567)) (.fork (leaf 135805190037703) (.fork (leaf 135805190037671) (leaf 127008828350631)))) (.fork (.fork (leaf 146893563953245979992965286) (.fork (leaf 1908841) (leaf 66527500754985))) (.fork (leaf 66527500738601) (.fork (leaf 108807751488355205487820872) (leaf 108807456308923179341512744))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136905372803303) (leaf 132506789404873)) (.fork (leaf 132506789404841) (.fork (leaf 136904835915977) (leaf 128108608430249)))) (.fork (.fork (leaf 136905372803301) (.fork (leaf 132506789388489) (leaf 132506789388457))) (.fork (leaf 136904835899593) (.fork (leaf 128108474212521) (leaf 136905372803273))))) (.fork (.fork (.fork (leaf 136905372803241) (leaf 132506789159081)) (.fork (leaf 1925227) (.fork (leaf 67627280851043) (leaf 67627415068771)))) (.fork (.fork (leaf 67627146567723) (.fork (leaf 138004616012003) (leaf 138004750229731))) (.fork (leaf 138004481728715) (.fork (leaf 138004481728683) (leaf 1941613)))))) (.fork (.fork (.fork (.fork (leaf 110016824881924623630630988) (leaf 110016382146554406048989228)) (.fork (leaf 139104396091621) (.fork (leaf 132507057823949) (leaf 139104396091597)))) (.fork (.fork (leaf 139104127590605) (.fork (leaf 148707174039094307952623788) (leaf 1957999))) (.fork (leaf 61029808201775) (.fork (leaf 69826438094895) (leaf 110621361578709332567834702))))) (.fork (.fork (.fork (leaf 110621361578709332567834670) (.fork (leaf 140203907735783) (leaf 132507192058063))) (.fork (leaf 132507192058031) (.fork (leaf 140203907735759) (leaf 140203907735727)))) (.fork (.fork (leaf 132507191861423) (.fork (leaf 149311710744885116767158446) (leaf 132507192107241))) (.fork (leaf 132507192107217) (.fork (leaf 132507192107185) (leaf 141303419363561)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141303419347177) (leaf 132507057856689)) (.fork (leaf 149916247450678124873580752) (.fork (leaf 149916247450678124873580720) (leaf 149915694034844014924660912)))) (.fork (.fork (leaf 149916247450678124873384112) (.fork (leaf 149916247450678124604948656) (leaf 149916247450677025093320880))) (.fork (leaf 1990771) (.fork (leaf 67627817787491) (leaf 67627952005219))))) (.fork (.fork (.fork (leaf 67627683438675) (leaf 138005152948451)) (.fork (leaf 138005287166179) (.fork (leaf 138005018599635) (leaf 138005018599603)))) (.fork (.fork (leaf 2007157) (.fork (leaf 68727597867109) (leaf 68727597867093))) (.fork (leaf 68727597867061) (.fork (leaf 66528306045013) (leaf 66528306044981)))))) (.fork (.fork (.fork (.fork (leaf 66528305913909) (leaf 68727329300565)) (.fork (leaf 139104933028069) (.fork (leaf 139104933028021) (leaf 136905641205941)))) (.fork (.fork (leaf 151125025727869210456785108) (.fork (leaf 151124878140404171691163828) (leaf 151125025714356761367576756))) (.fork (leaf 2023543) (.fork (leaf 69827109511271) (leaf 69827109511255))))) (.fork (.fork (.fork (leaf 69827109511223) (.fork (leaf 66528440279127) (leaf 66528440279095))) (.fork (leaf 66528440148023) (.fork (leaf 113039213253971786519593014) (leaf 113039213249465437307715638)))) (.fork (.fork (leaf 140204444672231) (.fork (leaf 140204444672215) (leaf 140204444672183))) (.fork (leaf 136905775440087) (.fork (leaf 136905775440055) (leaf 140204310323415))))))) (.fork (.fork (.fork (.fork (.fork (leaf 140204310323383) (leaf 151729562420147570182111414)) (.fork (leaf 2039929) (.fork (leaf 70926621139049) (leaf 70926621122665)))) (.fork (.fork (leaf 70926621024345) (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216))) (.fork (leaf 113643491687329514818043960) (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072))))) (.fork (.fork (.fork (leaf 136905775554745) (leaf 152334099125940578825339096)) (.fork (leaf 152334099125940578825339064) (.fork (leaf 152334099125940578825207992) (leaf 152334099125940578019901624)))) (.fork (.fork (leaf 152334099125939478508273848) (.fork (leaf 122) (leaf 250))) (.fork (leaf 8389615731) (.fork (leaf 8389615707) (leaf 8389615675)))))) (.fork (.fork (.fork (.fork (leaf 8523833435) (leaf 8523833403)) (.fork (leaf 8255332411) (.fork (leaf 8255266875) (leaf 8255135803)))) (.fork (.fork (leaf 935920755438411884356153589818) (.fork (leaf 17114833147) (leaf 16980599027))) (.fork (leaf 16980599019) (.fork (leaf 16980599003) (leaf 16980598971))))) (.fork (.fork (.fork (leaf 17114816755) (.fork (leaf 17114816747) (leaf 17114816699))) (.fork (leaf 16846315755) (.fork (leaf 16846315739) (leaf 16846315707)))) (.fork (.fork (leaf 16846250203) (.fork (leaf 16846250171) (leaf 16846119099))) (.fork (leaf 1252872095844639916863203786938) (.fork (leaf 2072701) (leaf 70926889607285))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889607277) (leaf 68727732084845)) (.fork (leaf 114852675792886373586534460) (.fork (leaf 139105067245805) (leaf 139105067245789)))) (.fork (.fork (leaf 139105067245757) (.fork (leaf 139105067180253) (leaf 139105067180221))) (.fork (leaf 139105067049149) (.fork (leaf 153543024963568506460930236) (leaf 2089087))))) (.fork (.fork (.fork (leaf 70927023825007) (leaf 70927023824991)) (.fork (leaf 69827243728959) (.fork (leaf 115457138711701987074490430) (leaf 140204578889967)))) (.fork (.fork (leaf 140204578889951) (.fork (leaf 140204578824415) (leaf 140204578824383))) (.fork (leaf 140204578693311) (.fork (leaf 154147487882384119948886206) (leaf 2105473)))))) (.fork (.fork (.fork (.fork (leaf 70927023808577) (leaf 70926889590849)) (.fork (leaf 141304358904001) (.fork (leaf 141304358772929) (leaf 141304224686273)))) (.fork (.fork (leaf 141304224555201) (.fork (leaf 141303956250817) (leaf 141303956119745))) (.fork (leaf 141303419248833) (.fork (leaf 4210947) (leaf 4235779))))) (.fork (.fork (.fork (leaf 4243715) (leaf 4268551)) (.fork (leaf 4276483) (.fork (leaf 4301323) (leaf 4309251)))) (.fork (.fork (leaf 4334095) (.fork (leaf 4342019) (leaf 4366867))) (.fork (leaf 4276485) (.fork (leaf 4210951) (leaf 4276487))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4227337) (leaf 4227341)) (.fork (leaf 4227345) (.fork (leaf 4260113) (leaf 4292881)))) (.fork (.fork (leaf 4227349) (.fork (leaf 4243733) (leaf 4210967))) (.fork (leaf 4260119) (.fork (leaf 4227353) (leaf 4260121))))) (.fork (.fork (.fork (leaf 4276505) (leaf 4325657)) (.fork (leaf 4342041) (.fork (leaf 4210971) (leaf 4243739)))) (.fork (.fork (leaf 4292891) (.fork (leaf 4325659) (leaf 4342043))) (.fork (leaf 4227357) (.fork (leaf 4243741) (leaf 4292893)))))) (.fork (.fork (.fork (.fork (leaf 4210975) (leaf 4260127)) (.fork (leaf 4292895) (.fork (leaf 4227365) (leaf 4210983)))) (.fork (.fork (leaf 4227369) (.fork (leaf 4260137) (leaf 4276521))) (.fork (leaf 4309289) (.fork (leaf 4210987) (leaf 4292907))))) (.fork (.fork (.fork (leaf 4227373) (.fork (leaf 4243757) (leaf 4292909))) (.fork (leaf 4210991) (.fork (leaf 4260143) (leaf 4292911)))) (.fork (.fork (leaf 4210995) (.fork (leaf 4276531) (leaf 4325683))) (.fork (leaf 4227381) (.fork (leaf 4243765) (leaf 4276533)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4210999) (leaf 4260151)) (.fork (leaf 4276535) (.fork (leaf 4227393) (leaf 4260161)))) (.fork (.fork (leaf 4292929) (.fork (leaf 4227397) (leaf 4243781))) (.fork (leaf 4309323) (.fork (leaf 4211023) (leaf 4260175))))) (.fork (.fork (.fork (leaf 4227409) (leaf 4260177)) (.fork (leaf 4292945) (.fork (leaf 4276563) (leaf 4325715)))) (.fork (.fork (leaf 4227413) (.fork (leaf 4243797) (leaf 4211031))) (.fork (leaf 4260183) (.fork (leaf 4276567) (leaf 4227421)))))) (.fork (.fork (.fork (.fork (leaf 4211043) (leaf 4243811)) (.fork (leaf 4276579) (.fork (leaf 4309347) (leaf 4358499)))) (.fork (.fork (leaf 4276581) (.fork (leaf 4276583) (leaf 4227433))) (.fork (leaf 4276585) (.fork (leaf 4309353) (leaf 4227437))))) (.fork (.fork (.fork (leaf 4243821) (.fork (leaf 4292973) (leaf 4211055))) (.fork (leaf 4260207) (.fork (leaf 4292975) (leaf 4211063)))) (.fork (.fork (leaf 4260215) (.fork (leaf 4276599) (leaf 4227449))) (.fork (leaf 4260217) (.fork (leaf 4276601) (leaf 4325753))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4358521) (leaf 4211067)) (.fork (leaf 4243835) (.fork (leaf 4292987) (leaf 4358523)))) (.fork (.fork (leaf 4227453) (.fork (leaf 4243837) (leaf 4211071))) (.fork (leaf 4260223) (.fork (leaf 4407683) (leaf 4432411))))) (.fork (.fork (.fork (leaf 4465183) (leaf 4473219)) (.fork (leaf 4497955) (.fork (leaf 4530727) (leaf 4538755)))) (.fork (.fork (leaf 4563499) (.fork (leaf 4424077) (leaf 4440461))) (.fork (leaf 4489613) (.fork (leaf 4407695) (leaf 4456847)))))) (.fork (.fork (.fork (.fork (leaf 4424085) (leaf 4440469)) (.fork (leaf 4473237) (.fork (leaf 4407703) (leaf 4473239)))) (.fork (.fork (leaf 4424089) (.fork (leaf 4473241) (leaf 4522393))) (.fork (leaf 4538777) (.fork (leaf 4407707) (leaf 4440475))))) (.fork (.fork (.fork (leaf 4489627) (.fork (leaf 4522395) (leaf 4538779))) (.fork (leaf 4440477) (.fork (leaf 4407711) (leaf 4456863)))) (.fork (.fork (leaf 4424101) (.fork (leaf 4440485) (leaf 4407719))) (.fork (leaf 4456871) (.fork (leaf 4424105) (leaf 4456873))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4473257) (leaf 4506025)) (.fork (leaf 4555177) (.fork (leaf 4407723) (leaf 4489643)))) (.fork (.fork (leaf 4506027) (.fork (leaf 4407727) (leaf 4456879))) (.fork (leaf 4407731) (.fork (leaf 4424117) (leaf 4440501))))) (.fork (.fork (.fork (leaf 4473269) (leaf 4407735)) (.fork (leaf 4456887) (.fork (leaf 4473271) (leaf 4440509)))) (.fork (.fork (leaf 4489661) (.fork (leaf 4424129) (leaf 4456897))) (.fork (leaf 4489665) (.fork (leaf 4522433) (leaf 4555201)))))) (.fork (.fork (.fork (.fork (leaf 4407751) (leaf 4456903)) (.fork (leaf 4473287) (.fork (leaf 4424137) (leaf 4456905)))) (.fork (.fork (leaf 4473289) (.fork (leaf 4506057) (leaf 4538825))) (.fork (leaf 4407755) (.fork (leaf 4489675) (leaf 4506059))))) (.fork (.fork (.fork (leaf 4424141) (leaf 4440525)) (.fork (leaf 4489677) (.fork (leaf 4407759) (leaf 4456911)))) (.fork (.fork (leaf 4489679) (.fork (leaf 4473299) (leaf 4456919))) (.fork (leaf 4473303) (.fork (leaf 4424157) (leaf 4440541))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4407775) (leaf 4489695)) (.fork (leaf 4424161) (.fork (leaf 4456929) (leaf 4489697)))) (.fork (.fork (leaf 4522465) (.fork (leaf 4538849) (leaf 4407779))) (.fork (leaf 4440547) (.fork (leaf 4473315) (leaf 4555235))))) (.fork (.fork (.fork (leaf 4440549) (leaf 4407783)) (.fork (leaf 4424173) (.fork (leaf 4440557) (leaf 4489709)))) (.fork (.fork (leaf 4407791) (.fork (leaf 4456943) (leaf 4489711))) (.fork (leaf 4424177) (.fork (leaf 4456945) (leaf 4489713)))))) (.fork (.fork (.fork (.fork (leaf 4506097) (leaf 4424181)) (.fork (leaf 4440565) (.fork (leaf 4473333) (leaf 4407799)))) (.fork (.fork (leaf 4424185) (.fork (leaf 4456953) (leaf 4473337))) (.fork (leaf 4522489) (.fork (leaf 4555257) (leaf 4407803))))) (.fork (.fork (.fork (leaf 4440571) (.fork (leaf 4489723) (leaf 4522491))) (.fork (leaf 4555259) (.fork (leaf 4440573) (leaf 4407807)))) (.fork (.fork (leaf 4456959) (.fork (leaf 4489727) (leaf 1204235))) (.fork (leaf 1138707) (.fork (leaf 286731) (leaf 1335307)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1138723) (leaf 1335435)) (.fork (leaf 11274616843) (.fork (leaf 11275427880) (leaf 11543085067)))) (.fork (.fork (leaf 11543863340) (.fork (leaf 11677319179) (leaf 11678081070))) (.fork (leaf 12080734260) (.fork (leaf 12214951990) (leaf 483339))))) (.fork (.fork (.fork (leaf 1531915) (leaf 1138747)) (.fork (leaf 1532043) (.fork (leaf 548875) (leaf 1597451)))) (.fork (.fork (leaf 1138755) (.fork (leaf 1597579) (leaf 13690830859))) (.fork (leaf 13691347020) (.fork (leaf 13825564750) (leaf 14228217940)))))) (.fork (.fork (.fork (.fork (leaf 14362435670) (leaf 745483)) (.fork (leaf 1794059) (.fork (leaf 1138779) (leaf 1794187)))) (.fork (.fork (leaf 15033171979) (.fork (leaf 15033524320) (leaf 876555))) (.fork (leaf 1925131) (.fork (leaf 1138795) (leaf 1925259))))) (.fork (.fork (.fork (leaf 16107044875) (.fork (leaf 16107266160) (leaf 942091))) (.fork (leaf 1990667) (.fork (leaf 1138803) (leaf 1990795)))) (.fork (.fork (leaf 16643981323) (.fork (leaf 16644137080) (leaf 286739))) (.fork (leaf 1335315) (.fork (leaf 1204259) (leaf 1335443))))))) (.fork (.fork (.fork (.fork (.fork (leaf 11274616851) (leaf 11275493416)) (.fork (leaf 11543085075) (.fork (leaf 11543928876) (leaf 11677319187)))) (.fork (.fork (leaf 11678146606) (.fork (leaf 12080799796) (leaf 12214255635))) (.fork (leaf 12215017526) (.fork (leaf 483347) (leaf 1531923))))) (.fork (.fork (.fork (leaf 1204283) (leaf 1532051)) (.fork (leaf 1597459) (.fork (leaf 1204291) (leaf 1597587)))) (.fork (.fork (leaf 13690830867) (.fork (leaf 13691412556) (leaf 14228283476))) (.fork (leaf 14362501206) (.fork (leaf 745491) (leaf 1794067)))))) (.fork (.fork (.fork (.fork (leaf 1204315) (leaf 1794195)) (.fork (leaf 15033171987) (.fork (leaf 15033589856) (leaf 876563)))) (.fork (.fork (leaf 1925139) (.fork (leaf 1204331) (leaf 1925267))) (.fork (leaf 16107044883) (.fork (leaf 16107331696) (leaf 942099))))) (.fork (.fork (.fork (leaf 1990675) (.fork (leaf 1204339) (leaf 1990803))) (.fork (leaf 16643981331) (.fork (leaf 16644202616) (leaf 11274616867)))) (.fork (.fork (leaf 11275624488) (.fork (leaf 11543085091) (leaf 11544059948))) (.fork (leaf 11677319203) (.fork (leaf 11678277678) (leaf 12080930868)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12214255651) (leaf 12215148598)) (.fork (leaf 483363) (.fork (leaf 1531939) (leaf 1335355)))) (.fork (.fork (leaf 1532067) (.fork (leaf 1597475) (leaf 1335363))) (.fork (leaf 13690830883) (.fork (leaf 13691543628) (leaf 13825761358))))) (.fork (.fork (.fork (leaf 14228414548) (leaf 14362632278)) (.fork (leaf 745507) (.fork (leaf 1794083) (leaf 1335387)))) (.fork (.fork (leaf 1794211) (.fork (leaf 15033172003) (leaf 15033720928))) (.fork (leaf 876579) (.fork (leaf 1925155) (leaf 1335403)))))) (.fork (.fork (.fork (.fork (leaf 1925283) (leaf 16107044899)) (.fork (leaf 16107462768) (.fork (leaf 942115) (leaf 1990691)))) (.fork (.fork (leaf 1335411) (.fork (leaf 1990819) (leaf 16643981347))) (.fork (leaf 16644333688) (.fork (leaf 94569274638376) (leaf 95668786282536))))) (.fork (.fork (.fork (leaf 11274772520) (leaf 12550733864)) (.fork (leaf 11274838056) (.fork (leaf 13087604776) (leaf 112161460944936)))) (.fork (.fork (leaf 113260972589096) (.fork (leaf 116559507521576) (leaf 11275034664))) (.fork (leaf 14698217512) (.fork (leaf 123156577386536) (leaf 11275165736))))))) (.fork (.fork (.fork (.fork (.fork (leaf 15771959336) (leaf 131952670539816)) (.fork (leaf 11275231272) (.fork (leaf 16308830248) (leaf 136350717116456)))) (.fork (.fork (leaf 95669054717996) (.fork (leaf 11543207980) (leaf 12550766636))) (.fork (leaf 11543273516) (.fork (leaf 13087637548) (leaf 112161729380396))))) (.fork (.fork (.fork (leaf 116559775957036) (leaf 11543470124)) (.fork (leaf 14698250284) (.fork (leaf 123156845821996) (leaf 11543601196)))) (.fork (.fork (leaf 15771992108) (.fork (leaf 131952938975276) (leaf 11543666732))) (.fork (leaf 16308863020) (.fork (leaf 136350985551916) (leaf 11677425710)))))) (.fork (.fork (.fork (.fork (leaf 12550783022) (leaf 11677491246)) (.fork (leaf 13087653934) (.fork (leaf 112161863598126) (leaf 116559910174766)))) (.fork (.fork (leaf 11677687854) (.fork (leaf 14698266670) (leaf 123156980039726))) (.fork (leaf 11677818926) (.fork (leaf 15772008494) (leaf 131953073193006))))) (.fork (.fork (.fork (leaf 11677884462) (.fork (leaf 16308879406) (leaf 100067638165556))) (.fork (leaf 12550832180) (.fork (leaf 12080144436) (leaf 13087703092)))) (.fork (.fork (leaf 112162266251316) (.fork (leaf 12080341044) (leaf 123157382692916))) (.fork (leaf 15772057652) (.fork (leaf 131953475846196) (leaf 16308928564)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12550848566) (leaf 12214362166)) (.fork (leaf 13087719478) (.fork (leaf 112162400469046) (leaf 12214558774)))) (.fork (.fork (leaf 123157516910646) (.fork (leaf 15772074038) (leaf 131953610063926))) (.fork (leaf 16308944950) (.fork (leaf 548923) (leaf 1597499))))) (.fork (.fork (.fork (leaf 1531971) (leaf 1597627)) (.fork (leaf 13690830907) (.fork (leaf 13691740236) (leaf 14227767355)))) (.fork (.fork (leaf 14228611156) (.fork (leaf 14362828886) (leaf 1794107))) (.fork (leaf 1531995) (.fork (leaf 15033172027) (leaf 15033917536)))))) (.fork (.fork (.fork (.fork (leaf 1925179) (leaf 1532011)) (.fork (leaf 1925307) (.fork (leaf 16107044923) (leaf 16107659376)))) (.fork (.fork (leaf 1990715) (.fork (leaf 1532019) (leaf 1990843))) (.fork (leaf 16643981371) (.fork (leaf 16644530296) (leaf 13690830915))))) (.fork (.fork (.fork (leaf 13691805772) (.fork (leaf 13825065027) (leaf 13826023502))) (.fork (leaf 14228676692) (.fork (leaf 14362894422) (leaf 745539)))) (.fork (.fork (leaf 1794115) (.fork (leaf 1597531) (leaf 1794243))) (.fork (leaf 15033172035) (.fork (leaf 15033983072) (leaf 876611))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1925187) (leaf 1597547)) (.fork (leaf 1925315) (.fork (leaf 16107044931) (leaf 16107724912)))) (.fork (.fork (leaf 942147) (.fork (leaf 1990723) (leaf 1597555))) (.fork (leaf 1990851) (.fork (leaf 16643981379) (leaf 16644595832))))) (.fork (.fork (.fork (leaf 113263388508236) (leaf 116561923440716)) (.fork (leaf 117661435084876) (.fork (leaf 13690953804) (leaf 14698512460)))) (.fork (.fork (leaf 123158993305676) (.fork (leaf 13691084876) (leaf 15772254284))) (.fork (leaf 131955086458956) (.fork (leaf 13691150412) (leaf 16309125196)))))) (.fork (.fork (.fork (.fork (leaf 136353133035596) (leaf 13825171534)) (.fork (leaf 123159127523406) (.fork (leaf 13825302606) (leaf 15772270670)))) (.fork (.fork (leaf 13825368142) (.fork (leaf 16309141582) (leaf 117661971955796))) (.fork (leaf 14227824724) (.fork (leaf 14698578004) (leaf 123159530176596))))) (.fork (.fork (.fork (leaf 14227955796) (.fork (leaf 15772319828) (leaf 131955623329876))) (.fork (leaf 14228021332) (.fork (leaf 16309190740) (leaf 136353669906516)))) (.fork (.fork (leaf 14362042454) (.fork (leaf 123159664394326) (leaf 14362173526))) (.fork (leaf 15772336214) (.fork (leaf 131955757547606) (leaf 14362239062))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16309207126) (leaf 136353804124246)) (.fork (leaf 15033172059) (.fork (leaf 15034179680) (leaf 876635)))) (.fork (.fork (leaf 1925211) (.fork (leaf 1794155) (leaf 1925339))) (.fork (leaf 16107044955) (.fork (leaf 16107921520) (leaf 942171))))) (.fork (.fork (.fork (leaf 1990747) (leaf 1794163)) (.fork (leaf 1990875) (.fork (leaf 16643981403) (leaf 16644792440)))) (.fork (.fork (leaf 15033262176) (.fork (leaf 15772418144) (leaf 131956428636256))) (.fork (leaf 15033327712) (.fork (leaf 16309289056) (leaf 136354475212896)))))) (.fork (.fork (.fork (.fork (leaf 16107044971) (leaf 16108052592)) (.fork (leaf 1990763) (.fork (leaf 1925235) (leaf 16643981419)))) (.fork (.fork (leaf 16644923512) (.fork (leaf 16107069552) (leaf 16309420144))) (.fork (leaf 136355548954736) (.fork (leaf 16644989048) (leaf 113))))) (.fork (.fork (.fork (leaf 97) (leaf 77)) (.fork (leaf 9866092675) (.fork (leaf 9866109059) (leaf 13087563907)))) (.fork (.fork (leaf 108311358775427) (.fork (leaf 117273036364967636236304517) (leaf 117877573070759544562450567))) (.fork (leaf 118482109776547054372307076) (.fork (leaf 113810124955783) (leaf 45631544647683))))))) (.fork (.fork (.fork (.fork (.fork (leaf 98416693764227) (leaf 119307280507029)) (.fork (leaf 119309428007063) (.fork (leaf 119309428007061) (leaf 119309428007049)))) (.fork (.fork (leaf 123318403422878472489566344) (.fork (leaf 6107127827) (leaf 10537361555))) (.fork (leaf 10671579283) (.fork (leaf 103914386186389) (leaf 103914386186381))))) (.fork (.fork (.fork (leaf 54428711542787) (leaf 55528894341157)) (.fork (leaf 126945623585576177102004386) (.fork (leaf 127005875298439) (leaf 127550160291368085293949090)))) (.fork (.fork (leaf 127550160255335989672951942) (.fork (leaf 127550160291364786691915910) (leaf 128105521160359))) (.fork (leaf 128104447402121) (.fork (leaf 129968307114532419996532878) (leaf 103915996995749)))))) (.fork (.fork (.fork (.fork (leaf 134702859460787) (leaf 99517816152213)) (.fork (leaf 131781917177864399489368212) (.fork (leaf 105015642841255) (leaf 135802505322675)))) (.fork (.fork (leaf 135802505322647) (.fork (leaf 135801968320663) (leaf 132386453874649108426571926))) (.fork (leaf 106115691372703) (.fork (leaf 134804600693310393056346270) (leaf 54430590853123))))) (.fork (.fork (.fork (leaf 54430859288579) (.fork (leaf 54431396159491) (leaf 136617030286623793684693124))) (.fork (leaf 127007486173319) (.fork (leaf 137221566956385805480247430) (leaf 137221566992414602499211398)))) (.fork (.fork (leaf 120410416455883) (.fork (leaf 121509793849485) (leaf 122609439694991))) (.fork (leaf 135804250415303) (.fork (leaf 123710025212121) (leaf 123710025179297)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123709890961569) (leaf 7181459491)) (.fork (leaf 7718330403) (.fork (leaf 130307497681061) (leaf 128108608643239)))) (.fork (.fork (leaf 147498100627510491568734376) (.fork (leaf 140203773255855) (leaf 132507192074417))) (.fork (leaf 67627683438643) (.fork (leaf 139104664461493) (leaf 151729562424653919393988822))))) (.fork (.fork (.fork (leaf 151729562424653919393857718) (leaf 151729341059218685667492022)) (.fork (leaf 136905775554777) (.fork (leaf 136905775456473) (leaf 136905641238745)))) (.fork (.fork (leaf 136905641107641) (.fork (leaf 8255332443) (leaf 8255266907))) (.fork (leaf 4292943) (.fork (leaf 4440453) (leaf 4407687)))))) (.fork (.fork (.fork (.fork (leaf 4424073) (leaf 4473225)) (.fork (leaf 4456855) (.fork (leaf 4424093) (leaf 4522399)))) (.fork (.fork (leaf 4473253) (.fork (leaf 4506031) (leaf 4555183))) (.fork (leaf 4473267) (.fork (leaf 4522419) (leaf 4424125))))) (.fork (.fork (.fork (leaf 4407743) (.fork (leaf 4424133) (leaf 4440517))) (.fork (leaf 4473285) (.fork (leaf 4506061) (leaf 4506063)))) (.fork (.fork (leaf 4538831) (.fork (leaf 4456927) (leaf 4506083))) (.fork (leaf 4424169) (.fork (leaf 4473321) (leaf 4456951))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4473335) (leaf 4424189)) (.fork (leaf 4522493) (.fork (leaf 4522495) (leaf 13422362635)))) (.fork (.fork (leaf 13422911560) (.fork (leaf 13825064971) (leaf 13422362643))) (.fork (leaf 13422977096) (.fork (leaf 14227767315) (leaf 14362001427))))) (.fork (.fork (.fork (leaf 13422362659) (leaf 13423108168)) (.fork (leaf 13825064995) (.fork (leaf 109962437656616) (leaf 109962706092076)))) (.fork (.fork (leaf 109962840309806) (.fork (leaf 12080078900) (leaf 109963242962996))) (.fork (leaf 12080472116) (.fork (leaf 12080537652) (leaf 109963377180726)))))) (.fork (.fork (.fork (.fork (leaf 12214689846) (leaf 13422362683)) (.fork (leaf 13423304776) (.fork (leaf 13825065019) (leaf 942139)))) (.fork (.fork (leaf 13422362691) (.fork (leaf 13423370312) (leaf 14227767363))) (.fork (leaf 14362001475) (.fork (leaf 112163608428616) (leaf 113263120072776))))) (.fork (.fork (.fork (leaf 116561655005256) (.fork (leaf 117661166649416) (leaf 13422518344))) (.fork (leaf 14698479688) (.fork (leaf 123158724870216) (leaf 13422649416)))) (.fork (.fork (leaf 15772221512) (.fork (leaf 131954818023496) (leaf 13422714952))) (.fork (leaf 16309092424) (.fork (leaf 136352864600136) (leaf 16643981427))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem bankLink {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) (extraU2 : Valid (CertH5.Sinz.extAssign p w) (neg 38)) (extraU3 : Valid (CertH5.Sinz.extAssign p w) (pos 8)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) bank :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.sepC 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 3 (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), (sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))), (sz.lift (by decide) (m.sepC 6 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.sepC 7 (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.sepC 9 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 2, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.sepC 11 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 9, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 11 1 [9, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), (sz.lift (by decide) (m.pinC 12 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [14, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 6] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 15 (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [14, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 7, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 0 [11, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 16 (by decide))), (sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [21, 25, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.sepC 18 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 19 (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 51] (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 27, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 19 0 [18, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 5] (by decide))), (sz.lift (by decide) (m.upC 21 0 [17, 29, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.sepC 22 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 6] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 30, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [18, 30, 54] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.sepC 23 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 0 [19, 31, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [19, 31, 55] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.sepC 25 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 0 [29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [29, 17, 9] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.sepC 26 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 27 (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 29 (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.sepC 30 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.pinC 31 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.sepC 32 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), (sz.lift (by decide) (m.upC 33 0 [41, 49, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 34 (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [38, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [38, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 33, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 1 [33, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [36, 33, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [36, 33, 53] (by decide))), (sz.lift (by decide) (m.upC 37 1 [36, 45, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 1 [33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.sepC 38 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [39, 34, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 34, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 1 [36, 34, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [36, 46, 54] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 54, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [34, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 47] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 37, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 1 [38, 47, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [37, 47, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [35, 47, 55] (by decide))), (sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.upC 41 0 [40, 43, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [40, 43, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 42 (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.sepC 43 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [41, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 44 (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 44 0 [40, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.sepC 45 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [41, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 46 (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [42, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 0 [42, 38, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 38, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), (sz.lift (by decide) (m.pinC 48 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 50 (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 59, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))), (sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 55, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 55, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [55, 59, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [55, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [55, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 52 (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.sepC 53 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))), (sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 37] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 61, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))), (sz.lift (by decide) (m.sepC 54 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [50, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [62, 38, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 62] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 50, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [55, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 62, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 1 [55, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 55 1 [54, 53, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 55 1 [54, 53, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [54, 53, 23] (by decide))), (sz.lift (by decide) (m.upC 55 1 [54, 51, 63] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 55 1 [53, 51, 63] (by decide))), (sz.lift (by decide) (m.upC 55 1 [53, 51, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 57 (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 59 (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [58, 63, 51] (by decide))), (sz.lift (by decide) (m.upC 59 0 [57, 63, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 59 0 [63, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [62, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [44, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 63, 57] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 63, 53] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [63, 60, 54] (by decide))), (sz.lift (by decide) (m.upC 62 0 [63, 60, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.sepC 63 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 63 0 [62, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [61, 59, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [62, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 55, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [59, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [55, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), (sz.lift (by decide) (m.conC 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), (sz.lift (by decide) (m.conC 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.bitC 0 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), (sz.lift (by decide) (m.conC 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 1 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 0 0 (by decide))), (sz.lift (by decide) (m.bitC 2 0 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), (sz.lift (by decide) (m.bitC 5 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), (sz.lift (by decide) (m.bitC 10 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 10 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), (sz.lift (by decide) (m.bitC 11 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), (sz.lift (by decide) (m.bitC 12 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), (sz.lift (by decide) (m.bitC 13 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), (sz.lift (by decide) (m.bitC 14 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), (sz.lift (by decide) (m.bitC 18 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), (sz.lift (by decide) (m.bitC 20 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), (sz.lift (by decide) (m.bitC 21 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), (sz.lift (by decide) (m.bitC 22 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), (sz.lift (by decide) (m.bitC 25 0 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), (sz.lift (by decide) (m.bitC 26 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), (sz.lift (by decide) (m.bitC 33 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), (sz.lift (by decide) (m.bitC 38 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 39 0 0 (by decide))), (sz.lift (by decide) (m.bitC 39 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 39 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 2 (by decide))), (sz.lift (by decide) (m.bitC 40 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), (sz.lift (by decide) (m.bitC 42 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 2 (by decide))), (sz.lift (by decide) (m.bitC 45 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), (sz.lift (by decide) (m.bitC 48 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 49 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 0 2 (by decide))), (sz.lift (by decide) (m.bitC 51 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 51 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 0 3 (by decide))), (sz.lift (by decide) (m.bitC 53 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 2 (by decide))), (sz.lift (by decide) (m.bitC 54 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 54 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 2 (by decide))), (sz.lift (by decide) (m.bitC 58 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 2 (by decide))), (sz.lift (by decide) (m.bitC 59 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), (sz.lift (by decide) (m.bitC 59 0 3 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), (sz.lift (by decide) (m.bitC 60 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), (sz.lift (by decide) (m.bitC 60 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), (sz.lift (by decide) (m.bitC 62 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), (sz.lift (by decide) (m.conC 6 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 7 (by decide))), (sz.lift (by decide) (m.bitC 0 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 8 (by decide))), ⟨(sz.lift (by decide) (m.conC 9 (by decide))), (sz.lift (by decide) (m.bitC 0 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 10 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), (sz.lift (by decide) (m.bitC 5 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 5 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), (sz.lift (by decide) (m.bitC 6 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), (sz.lift (by decide) (m.bitC 9 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), (sz.lift (by decide) (m.bitC 10 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), (sz.lift (by decide) (m.bitC 12 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), (sz.lift (by decide) (m.bitC 12 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 14 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), (sz.lift (by decide) (m.bitC 18 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), (sz.lift (by decide) (m.bitC 19 1 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), (sz.lift (by decide) (m.bitC 19 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), (sz.lift (by decide) (m.bitC 20 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), (sz.lift (by decide) (m.bitC 22 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), (sz.lift (by decide) (m.bitC 25 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), (sz.lift (by decide) (m.bitC 26 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), (sz.lift (by decide) (m.bitC 29 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 29 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), (sz.lift (by decide) (m.bitC 31 1 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), (sz.lift (by decide) (m.bitC 34 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 34 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), (sz.lift (by decide) (m.bitC 35 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), (sz.lift (by decide) (m.bitC 36 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), (sz.lift (by decide) (m.bitC 38 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), (sz.lift (by decide) (m.bitC 42 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), (sz.lift (by decide) (m.bitC 45 1 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), (sz.lift (by decide) (m.bitC 46 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 1 (by decide))), (sz.lift (by decide) (m.bitC 47 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 4 (by decide))), (sz.lift (by decide) (m.bitC 48 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 49 1 1 (by decide))), (sz.lift (by decide) (m.bitC 50 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), (sz.lift (by decide) (m.bitC 53 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), (sz.lift (by decide) (m.bitC 54 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 55 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 1 1 (by decide))), (sz.lift (by decide) (m.bitC 55 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 55 1 3 (by decide))), (sz.lift (by decide) (m.bitC 57 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 2 (by decide))), (sz.lift (by decide) (m.bitC 58 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), (sz.lift (by decide) (m.bitC 60 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), (sz.lift (by decide) (m.bitC 62 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 2 (by decide))), (sz.lift (by decide) (m.pairC 4 0 8 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 41 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 19 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 25 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 38 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 22 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 52 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 55 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 47 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 38 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 38 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 41 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 42 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 56 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 42 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 47 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 47 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 47 0 59 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 52 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 52 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 55 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 55 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 55 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), extraU0⟩⟩⟩⟩, ⟨⟨⟨extraU1, extraU2⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), ⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 9, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 11 1 [10, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [9, 27, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [3, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [14, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 17 0 [21, 25, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 27, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 19 1 [18, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 29, 17] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 17, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 18] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 1 [30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 36 1 [37, 38, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [36, 45, 5] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 46, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [43, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 43] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 43, 15] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 47 1 [45, 43, 15] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 55 1 [54, 51, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [58, 51, 43] (by decide))), (sz.lift (by decide) (m.upC 59 1 [57, 51, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 59 1 [57, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [52, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), (sz.lift (by decide) (m.bitC 2 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 3 1 0 (by decide))), (sz.lift (by decide) (m.bitC 3 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), (sz.lift (by decide) (m.bitC 14 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 3 (by decide))), (sz.lift (by decide) (m.bitC 22 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), (sz.lift (by decide) (m.bitC 29 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), (sz.lift (by decide) (m.bitC 33 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 33 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 3 (by decide))), (sz.lift (by decide) (m.bitC 38 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 2 (by decide))), (sz.lift (by decide) (m.bitC 58 1 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 58 1 2 (by decide))), (sz.lift (by decide) (m.bitC 61 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 3 (by decide))), (sz.lift (by decide) (m.pairC 4 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 42 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 35 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 38 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 0 59 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end Packed312Bank.Shared0


namespace Packed312Bank.L0Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed312Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x1338033a1e9d074e034e86a760a9c029d0e4e832701277044e004e87c741e380e3b0d8e058e80c743a381a3bc0a38123a011d0f0e070ec0c38343a0a1d010e0e0ee0c1c041d040e800707fb60fec07ed0df682fb00fb7c3bd81bda05ed0cf604f6c03d83dda0eed03760d76e0aec02ed0e76833b013b608ec00ed0fb683db01db786db02db406da1d6c0d6d815b025b402da1e6c0e6dc0cd834da0a6d01360e36c18d808da086d00360fd6fc1f580f5a1bad05d601d6c3b581b5a05ad0cd604d6e01ac1ead075681ab06ab60aac02ad0e56832b012b7822b002b43e5a0f2c072d86cb02cb4065a1d2c0d2dc0a58125a012d0f160716c0c58345a0a2d01160e16f830b010b4105a002c1fcd83f301f34379a0bcc03cdc3b981b9a05cd0ce604e6c03983d9a0ecd03660d66f05660166873341998099b0466006687d341e980e9b86d302d34069a1d4c0d4d815302534029a1e4c0e4dfc0c98349a0a4d01260e2683136044c084d002687e303e3703c60dc682e3407183b1b06c602c68263403183d1bc1d180d1a1a8d05460146c3918191a048d04460046e1f0c0f0d038686c302c36030c1d0d0686814302437c02183c1a0e0d03060d06c1418041a1c0d06060206e080c000d0ffa83fd01fd61bf40bf501fa877d037d7817d067d413ea01f41ef583bd01bd435ea0af402f5c39e819ea04f5047a007ac3ee81eea07750dba05bafc06e83aea0d7502ba04bac02e83cea0e75033a0d3ae0a7402750e3a831d011d6087400750fda83ed01ed786ed02ed4076a1db40db5816d066d4136a01b41eb5c1d680d6a1ab5055a015ac3968196a04b5045a005af87cd03cd40e6a1b340b3580cd074d41a6a05340935c02683c6a0e35031a0d1ac1468046a1c35061a021af041a001a87f541fa80fab0dea05ea80f543ba81bab81750675413aa01d41ed583b501b5435aa0ad402d5fe1cd40cd5026a8235003543eab07aa03aa86d5416a806ab8755035540aaa095401558795039540caa1a540a55e02541c55062a81150215600541f9507ca81e506e5705ca01ca876541b280b2b04ca00ca87a541d280d2be1a940a95014a87250325604940895004a87c503c57038a0d8a82c5406283a2b068a028a8245402283c2bc1c280c2a1a15050a010ac3828182a0415040a000ae1fe40fe503f286f902f9603e41de506f2817906797e09e401e50f7283b901b961ae40ae5017287390339702720472803943ec81ecb03b20db282d9406c83acbc1ac80aca096500b20f32c1cc80cca1a6505320132e1c640c6502328219001961fa40fa503d286e902e97c07483b4a0da502d20cd2c1348034a1ea507520352e1aa40aa5015287290329604a408a5005287c903c9781c906c94164a03241d25834901494124a01241e25c1c480c4a1a2505120112c3848184a042504120012fe1fc40fc503e286f102f14078b0ee206e2817143388138b807107b141d8a06c41ac582b100b14398a0cc404c5e08c400c50fa283d101d161b440b4501a287510351702a204a2805143c881c8b03220d22829140488388be0c4404450422801107e160f8407850dc282e100e170ec206c2816141308030b0f42074281a143508150bc0508390a0c8502420442c01083e0a0f0503820d82e0b0403050e82834101416090401050f02838101817e1a040a05010287010301604040805000287fe03fe703fc0dfc82fe407f03bf306fc02fc867e413f003f3c3df01df206f90d7c057cc05f039f20cf9027c047ce00f81f7907bc81de06de60b7803790ebc835e015e7c12f002f21e79073c033cc34f014f202790e3c063ce04780879003c87ee03ee607b81bb905dc80ee076e7836e016e4337209b801b987ae03ae40d721ab80ab9c057039720cb9025c045cc01703e720f39039c0d9cff82ce00ce43a720d380539049cc02703c720e39031c0d1ce0a3802390e1c830e010e6083800390fec83f601f6786f602f6407b21dd80dd981760676413b201d81ed9c1db00db21ad9056c016cc39b019b204d9046c006cf87d603d640eb21b580b5980d6075641ab205580959c02b03cb20e59032c0d2cc14b004b21c59062c022cf042c002c87e641f300f330dcc05cc80e643b301b3381660266403321e980e9981a606a64153202981c99f832601264113200981f1983c601c6436320b180319c3a301a320519048c008cc3c301c3206190d0c050cf010c0e0c8306408301033000c0ff483fa40fd037d382fa00fa43bd20de805e9867a027a403d21ee80ee9f03740d7482ba405d039d306740274823a401d03ed383da01da436d20b680369875a035a40ad209680169e1e680e690334869a029a602681c690634811a021a700340fd483ea40f50375305d401d4876a41b500b53f866a026a403521ea80ea90354c3550155202a90e540654e04a808a9005487ca03ca607281b29059480ca074a7834a014a4125201281e29838a018a434520a280229c38501852042904140014c3f901f9207c90de405e4f80f2077241b9205c819c98272007243d920ec806c9c3590159202c90e640664c0990119200c90fa407a4f03a40da482d2406903a9306a402a48252402903c9383920192434920a480249871203124089208480049f87e203e240f121b880b8980e2076241b1205880989c03103d120e8903440d44c151005121c8906440244f0444004487c241e100e130d84058480c243a101a1381420242402121e080e09818206824141202081c09f060402048202400103fe307f803f886fc417e007e3877c037c40be219f009f1807c07bc41de206f01af1e0af002f10e78833c013c608f000f10fb883dc01dc70db805b880dc43ae01ae302b804b8805c43ce01ce3fc0ce034e20a7101380e38831c604700871003887ec03ec703d80dd882ec407603b6306d802d8866c413600363c3d601d6206b10d580558c056039620cb102580458e00b01f31079881cc06cc60b3003310e98834c014c7c126002621e3107180318c3460146202310e180618e04300831001887f403f4607d01bd105e880f40774783740174433a209d001d187b403b440da21ad00ad1c05a039a20cd102680468c01a03ea20f5103a80da8fc16a006a21d5106a802a8c12a002a21e5107280328e1a500a51012887140314604500851002887e403e4781e406e44172203901d91836401644132201901e91c1d200d221a9105480148c39201922049104480048f87c403c440e221b100b1180c4074441a2205100911c02203c220e1103080d08c142004221c1106080208f0408000887f841fc00fc30df005f080f843bc01bc381780678413c201e01ee183b801b8435c20ae002e1fc39c019c204e104700070c3ec01ec207610db005b0e03601d6106b081580258601601e61073081980698782980098438c20c6004618218001843f420fa007a1c3740174203a10ed006d0c0b40134201a10f500750f81a806a84154202a01ca1832801284114200a01f21c1e400e421b2105900190c3a401a42052104900090f0f100710818843440144301100e108308408401043800807f041f8207c01bc182f000f043b820dc005c1f86700270403821ec00ec181b006b04158202c01cc1c1980098208c100600fa0c1e800e821b4105a001a0f0ea006a081504128002830f2007208190434801483809007104188204400841801007e041f0207801b81f05c001c0876041b000b0304c000c087a041d000d0386a002a0405021c800c8181200220401021f000f01e07001b01058080c0074060d00050104808040078070700030086804140004030e0006008100410000003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xae10b884f5c61baa1f1096b8c20046ae30db112b8c5cc472e30b3114b8c5e4462e31f9110b8c5b4479013e71854987d8a5ce30bb11b38c248c4ce30bff1d38c90c454e31f051938c221444e30cc71e38c279c58e30a6f1a38cd70448e330211c38ce08450e333c11838c301440e32cb11fd8ce6c45f6338c11bd8cd4c44f630c011dd8c7df4576316fb19d8c27ec476309ab1ed8c5eac5b631eab1ad8c226c4b6331a10f0c4e6c6180229b185668c6c67b2221b18ff48fac63efa2eb18b7d8dac6135626b18f558eac612d62ab1863d8cac6170222b193488f2c63e520dac9658c300469633d311258cf644716322311458c7df4616316fb1058c27ec7e6309ab1798c5eac6e631eab1398c226c766334d105c04acc63cf6333185c088cc618d6086a9e98ce3045a6326311a98ca2044a630c7b1c98c29ec526309ab1898c36ac426316fb1f18c35ac5c63177d1b18c26546a4126318fbe8e8c618322a3184fd8c8c62f56089a9118ca20478630c7b1618c26ac68630b5b1360490c61802383185668a0c617fe30319e90880c6154e3fd18f4b8bf46137e37d198b089f4679223bd19ec88af4654a233d198a888f464aa23dd185c08b7467aa235d19348897461b5a39d18f948a7462dca31d186028874617623ed192688bb4645a236d185f889b4669823ad18bdd8ab462f5632d1844d8d34245a30deb1e68c26ac59a3171b1a68c2e84123124d185d88e346159a28d186b68c3464ea220d185f88fd461bd62f5184d58dd461b7633c093a8cd30476a31ee115a8c2eec66a30a5511a8c36ac3c753d5185d88b54612d635519730835aa4aa30bb11ca8c7aac52a32e5105d54c54617622151863d8f9462cf62e5184d58d9462f56265186dd8e9462fd62cc09528c300464a30bb11128c2b3478a3088d1628c2fc468a30deb1228c2fac70a317eb1428c26ac60a30dab1028c5eac7f23171b17c8c35ac6f230bab13c8c59ec7723269115c8c2e0467230dad11c8c2d744b213d9186008b6462e4235918f10827524b230c011cc8c2b3453230d0118c8c9a4443230dad1f48c7ca45d230ba11b48c30141231269185668ea4616222a918b348ca46193a22918488827527923349115304b246180a1e189a48c300449230acd1c48cd8445123088d1848cd30441230dbb1f88c2eec5e2317bb1b88c26ac4e230dab1d88c5eac56231eab1988c31ec46231e3b1e88c226c5a230c051a88c84444a231f6d1c88c8d84522308191888c9a84170121119c7082b327c230bf31708c780c1671361185d88984617e23a1186f58a84617d632118bf58884610363c1184d58b0461b5634118bd58904618d638118b8d8a0461b76301186b588046150e3fe185d58bf862cf637e18f8389f86180a3be186008af86159a33e1849188f862e923de18ba68b7863e1a35e18fb18978679c239e185c08a7865dc231e186d6887863eda3ee185d0820625dc30acd1b70c2c444dc31e1d1d70c247455c30a931970c275445c316c504884f386159a2ce193508d386103224e18fb68e38614ba0dac9470c788c61c316531070c2d4c7ec31e5317b0c5d4c6ec30c2b13b0c5cac76c309c315b0c200c3d4533618f6882cc246c30c011eb0c2b345ac31f6d1ab0c35b44ac3176d1cb0c206452c31e41052a4c58617622161869d8f98616762e6184d58d9861b56266186dd8e98617d62cc09530c300464c30bb11130c301478c33ba11630cd30468c30bf11230c37ac70c30beb1430c5fac60c309ab1030c36ac7f4317ab17d0c5c6c6f430b3b13d0c2eac73413ba186008ae861b7633a18bdd88e8613563da18bd58b6863d5635a1869d89686113639a18f0c8a686183231a19350886861a820b809f50c30045d431ee11b50c23042e1126a186008ea8610422aa18b108275265430c011150c7e8456813ca185d88b2866e4234a185f889286698238a186dd8a2862f7630a184d5882862f563f218f558bc8611362f409b90c37ac4e4317eb1d90c26ac564317ab1990c5c6c46430bab17a04f48660422d2184fa8f7026a430c011290c2c4472430cd51490c7b546243092104884848618023e2185668b8862df636218f7d8988613563a2186d58a8863d563221863d888863c763c2185c08b0861b5a34218b1e890862dca0b949c10c34ec504339c1059d4c0861b7620218fdd8ff0613562fc18fd58df0618f627c18afd8fb0277831f3315e0c2b4c125533c18ba485d324783163d06d64f7062e921f4c96e0c331418c935c186cd89706173639c184d58a7061b5631c18b7d8870614f63ec1944087df25d8309231b60c78f4758126c18ba48319275831f631560c5c64658316c50bac48b0619aa3cc1842687d8a59830bf11a60c2d244983088d0ba64e306176228c184918c306110a20c1854285d627e8309930f514bd0618023741860c89d063c323b4186a08ad061b420b8099a0c794c101523418f1e87d8a7a831f0d0fb14b506175a082c9aa0c2ec44a831fff1ca0c2f1c5283081705f84c50619de214185de8263a7c8308dd1720c79dc6c830a5710204990610023a4185ff8a906196e32418f0f82402448320811e20cd60458832881047e4d106138a244185ff8e1061bd228418f748c1062df20d9c9020c2b347f031e5d17c0c7e741b59378185ff89e063ffe3b8185ec8ae0617ee3381863b88e0613323d81854c8b6061052083c9ac0c31ec4b03167b1cc0c26ac530317ab18c0c36ec430317eb1f40c2c1c66012e8184008da061b6226818bff8ea06126e2a8186d78ca062fde22818b9f8f2063ce22c8184808d206156624818ba982d4a71030d8304164a206159a3081842e8f002410316fb1f80c57ec5e0309ab1b80c7eac4e030deb1d80c241c56031fbb1980c2ec4460309231e80c7d345a0308cd1a80c7c344a03088d1c80c7d8c52030a4d05f84c406159a21018f558f80610d62e0184d58d80618d626018b7d8e8063cf62a01847e8c8062efa22018b0e8f00612ba0dac9600c200468030db11200c594c700308b31400c24046003092f1000c7bbc3ce1) (ReplayFast.packedGroup 6 0x3eb98f0c8bae67bd208fc9b5cc20044d730db11d5cc7ffc5573099f195cc7cbc457321991e5cc34ac59730b2b1a5cc5cac49731f2b1c5cc794c51730d53185cc5d4c41730ad31f9cc2fcc5e731fb31b9cc302c4e730b531d9cc57cc56731e4b199cc7acc467308611e9cc27d45a7337d91a9cc7f644a7322391c9cc2ce452730d91189cc294442730c511f1cc24045c731e711b1cc5b044c730be11d1cc274454733509191cc7a341511223986668f0e617922c3986368d0e61232243984168e0e6193628398ff68c0e63f562039843c8ff663dd62fd98ba887ac26fb31e3913ecc24e477b30bc915ecc364467b3091911ecc26c47bb30c9b16ecc7eac3dd535d985668976666b239d991948a76616b631d98fad8876611b63ed984d58bb662f5636d98fd589b663d563ad9863d8ab66113632d98afd88b6644523cd98f0c8b36647d208fc9a6cc292c49b3094b1c6cc794c51b308d3186cc2fcc41b31df31facc7f643c712f5985ff8dd663ffe275985378ed66137e2b59842f8cd661802235984308f56613ea2d59962c8d566135625598f558e5661bd6295984838c566660221598bdd8f9662f562e598b758d96617b626598f588e96613622a598f8a8c966112a225986608f16616420b80962cc300468b30bb1122cc2dac70b30aeb142cc276c60b30dbb102cc26c47f33089517ccc23346f330cc113ccc242416a13b9986668ae662c1633998f0588e663ca63d9986a98b66613e635998525896662fe639998fec8a666105a31998636878e2433309c51f4cca5243c452e998b8d8da6613560906934cc2ec475330deb154cc241c65333301114cc5eec793317ab164cc5bac69331eb1124cc26c471330831144cc254417e130999cb487d8a41330acd1f8ccd2a45e3309191b8cc78644e33086b1d8cc5ca456330969198cc31ac46331e7b06d64f466105a2d1984808d4661a96251985698334a72333be905664a46613ea3119843088466162a3e19980c8b86617b6361984d5898662f563a1986f58a866120e32198bdd8cc024433089b1e0cc2a6c583317ab1a0cc31ac483317bb1c0cc27ec50331fdb17f44c06613b6201986dd8ffa62df62fe9844a8dfa6119a27e986ca823f277d3208115f4c890467d3358111f4c7df47bd3163d16f4c5c741b5935e99bb482b324bd30acd1cf4c2ffc53d317ff18f4c7ffc43d30a651f74c7b1c5dd30be71b74c275c4dd30b2f1d74c5dbc55d309ef1974c5fbc45d30c1f1e74c787c59d30b1f1a74c59dc49d30bcf1c74c5d3c51d30a351874c294c41d30bd91fb4ca6a45ed334a91bb4c5c6c4ed3089b1db4cdea456d309ab19b4c5eac46d30c7b1eb4c27ec5ad308fd1ab4c7df44ad3163d1cb4c2af41b59296984fd87df262d308fd10b4c7df47cd31e3d1734c26f43ec536698fb1899a61b5a3a6985838a9a62f56167a9934c27842f29226986008f1a6159a2c6984918d1a62d9224698f648e1a62dae2869845b8c1a61b6e206997e48fea64c622fa98f898dea6124627a98b8d8eea611362ba984d58cea62f5623a984838f6a613f62da98fb18d6a63c7a08fc92d4c23f47353212905ca4a6a6159a31a98491886a63d563ea985d58baa610d636a9988089aa613563aa98bd58aaa618d632a98b1e88aa63c7a24289e54c2404595308e10f384d2a6445224a99d148300271532dc10fb14a2a64c5222289854c300441530acd1f94c5b245e530a671b94cc3245f91272984008eca61b622b2985308cca62cc217109194c2ec47a5309231694c7c146a5308850632494a63c7a39298f868a4a611fa3129842a884a646a21efa9f14c33145c530b431b14c2af41525262984d587aaa745309191514c786464530b2919e4488a618023c298f508b0a617420b809a14c2ca4170124298b7d8e0a6160e28298f3d8c0a61b5a20298fbe8ff26157a1f6297e4c30046f930acd13e4c7b2477930a5715e4c2f64183133c98f3482e0247930c011ee4c2b345b931fff1ae4c59944b9309651ce4c5e543edd29c984918c7261bd621c9840d8fb2613562ec986358db261b7626c98f838eb262e9a2ac98fc987d8a659309c51164c788c799316531664c2d4c69933b891264c794c719317531464c7a0c5a9130c985d8883262e363f49844d8bd26135637498bd589d261bd63b498bdd8b302569308290bf44cd263d46234984c98f5262f0a0d2496a4c30ac6a93172b12a4c7a8c7293099318244a5263d263f4098a4c5f847c9121498bf0824027c9309c51724c2ffc6c9317731324c7bcc74930bcb15844a9261b060a1c9924c200444930ccd1e24c2d4c589309731a24c792c489309011c24c5fa45093162904164c12610060bc29024c2c4c3ec53f898f2c8be262e8a1ea29bc4c20b44f1317530f254ee26551209c495c4c36c4671309c511c4c33347b130a4916c4c24946b131e7112c4c22cc73130ab314c4c794c6313175310c4c30ac7d131e4b1744c370c6d130bc31344c360c75130a0304164aa262ca63289947088a263ca63c898f498b22618560dc29a44c780c1271248999a0859ca71130ab11444c7fe416a130898b588822654121eb09f84c7c345e13093d1b84c5d344e130b951d84c8d4417752b0992788cc261a322309862c8f4262cb22d098ba2822f26a130c011284c27d472131f4d1484c36ec621317bb1084c26ac7c1317ab1704c7aac6c1316eb1304c2e04741317a104d84a8261802320984a08882611623c0985c08b0263e9a340993f887aaa481309231c04c241c50130c871f384c0263e9a20098f588ffc62f762ff18bd585baa6fe31f4d13f8c26ac1b753bf184008afc6199a33f18b2988fc613e63df184058b7c6149635f18480897c62fb239f184168a7c615a231f185c187ee243e309231f78c33d45de31f4d1b78c8bc44de30dbb1d78c290c55e309ab1978c241c3ec522f18fa68f3c614462cf18bdd8d3c62f560a069278c36c471e308331478c2acc66e130f18570879c241e30db11fb8c24cc5ee30b331bb8c794c4ee317531db8c22cc56e3083319b8c79c446e3)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17ab1d9ac241c566b17bb199ac27ec466b1f4d1e9ac23345a6b08fd1a9acdb943ef925359bd48e4d653523864949ac25143ce1313585ad884d63eb63e3584d58b8d62f5636358f55898d6113632349d1acd7a4546b29a9191ac88a41231223586008f0d617622c3585668d0d61246243585ff8e0d63ffe28358b648c0d63d923ad4901ac30047fab0bb117eac27146fab0acd13eac248c77ab0bff15eac7ffc67ab17c511eac30947bab0ac316eac230c6bab0cc312eaca85473ab2d1514eace45463ab08e910eacd5547dab3c55176ac5b246dab1ec9136ac7e1c75ab16d7156ac2f5c65ab1e37116ac22dc79ab0ab7166ac36dc69ab2fc9126ac2f6471ab1f1b146ac226c61ab37a9106ac89a47eab263117aac36ac6eab17ab13aac268c76ab089315aacc2a466ab095b11aac7d6c7aab097116aac291418c93555860089556159a395585ff8a5563ffe31558b32885563cca3e5584e38b9562e5e36558fb78995617de3a558b0f8a956123e32558f8f8895617b229189e2ac300458ab0bb11a2ac248c48ab0bff1c2ac7ffc50ab2be5182ac258440ab17611fcac7bc45f2b09f11bcac2f1c4f2b16271dcac229c572b0aa719cac369c472b21991ecac2f645b2b0d2b1acac2cac4b2b172b1ccacd7a4532b252918cac794c432b0d531f4ac5d4c5d2b0bf31b4ac302c4d2b15f31d4ac27d4552b0861194acdf64452b30191e4ac2464592b1e191a4ac7f64492b09ab1c4ac2f24512b0aa9184ac241c412b0b391f8ac21e45e2b1f631b8ac36444e2b17511d8ac26c4562b3009198ac5bac462b1f131e8ac5eac52d12d1584638d45615ae251586978af92722b2615148acb854622b2be5108ac311c7c2b16271af24b85614ae36158b1b8d7924c2b0def1d0acd7943ced2a1584008c8561b62221585388f0562ce22c158b008d0563c02241590cc8e0561a5628158b958c0563ca620158ba98ff961ba62fe58be98df963c9627e593948ef9675f216a095f2ca29467cb09df11f2c9b947bcb0b7716f2ca79475f135e590cc8979675f239e593c485caa53cb1e4b18f2c5d4c43cb172b1f72c32bc5dcb0cdf10cc4db962fc637a49372c7ffc75cb28e51572c2f6465cb3f651172c781479cb1f2f1672c7abc69cb166f1272c27d471cb086112524a39617fe30e584ff8bd6241cb17ab05ed4fd9617622f6584918dd9617b2276584fa8ed9610c22b6598328cd9617922365848c8f5962e362d65844d8d5961936256584d58e5962f5629658fd58c5961bd621658fad8f9962f762e658f758d9964652266584668e9963e9a2a6584d88c9963d62226585068f19612122c6584c482fc268cb29a91232cd7a470cb39191432c88a43c3130658fff8819613ea3fa584308be964f4a169e9bd2c7c4c3ec527a5980c8ee9613562ba586f58ce96120e23a58bef8f69617622da584918d696594a25a590cc8e6961a5629a58f298c69617e621a5859c8fa961b222ea584d88da962dd626a58bd58ea963eb62aa58bdd8ca96465222a599808f296141a08cc9652c2fd4694b09af1252cd7a4714b39190f0c4a296180230a585d888296159a3f2584918bc9617fe37259c1289c9613ba3b2586ee8ac962f5e3325865f88c963efe3d2584be8b496433235258f7d8949613f639258afd8a4962e56312586d5884962f563e258fd58b8962ea636258bb5898962dd63a2585ed8a8963f7632258f258889675f23c25857b8b09613ea3425843088162484b0cc105a84e0961b6228258f118c0965cf2202597228ff165b8a2fc585258df1645f227c58f298ef16160a2bc5863b8cf1617e623c58f1c8f7162f920bf696e2c33346b8b0acd12e2c2ffc738b1fff14e2cebe4638b16f710e2c29dc7d8b09771762c5ddc6d8b1f771362c27dc758b0c771562c8664658b09f51162c34ac798b0b2b1662c5cac698b35811262c8204718b1e531462c354c618b17531062c31cc7e8b0bf317a2c5bcc6e8b0b5313a2c57cc768b1fd915a2c78e4668b093911a2c31b47a8b0a5116a2c20b46a8b092912a2c37b4728b268514a2c36b4628b087710a2c58f47c8b0dd9047e4b9161002364586d88991617fe3a459c428a91645f2324596828891675f23c458b7b8b1162eee344586ec89116433238458fdb8a11610ee304586958811616563f858b958be163e5637858f2989e161aa63b858ba98ae1615a6338585f988e162de63d8586058b61616a635858f59896164d0a3985859c8a61614a2318586288861612023e858f388ba163f52368584e8821e24d0b08011d42c3334550b0c6d1942c78a4450b082d1e42c2404590b1fed1a42c2fb4490b17e104ac4e2161b6228858f118c216160a2085863b8fc1675f22f0585258dc162c9627058f298ec161aa62b0585f98cc16181623058f1c8f41619d20bb89682c20046a0b0ccd1282c2b34720b0bff1482c7ffc620b35791082c8be47c0b3af91702c5bdc6c0b0a771302c25dc740b17771502c7ddc640b21991102c27d4780b0d2b1602c2cac680b172b1202cd604700b20811402c794c600b0d531002c5d4c7ff308fd17fcc7df46ff30bf313fcc5bcc77f30b5315fcc58f467f30b3d11fcc36b47bf30ded16fcc7af46bf316bd12fcc20b473f3087714fcc35dc63f30c6d10fcc28447df30b39177cc25646df30a51137cc7ea412013af986668abe63d3a32f984ce820b245f308011e7cc36c459f31e231a7cc7ffc49f30a4b1c7cc792c51f31e53187cc5d4c41f30d0b1fbcc362c5ef3172b1bbcc86644ef317f51dbcc203456f3177719bcc5cd446f308b51ebcc26745af30c410fb24d5e6199a257985df8e5e613ee297990cc8c5e63d3a217984ce8f9e66f12172a973cc20046cf30db1133cc2ffc74f33479153cc59bc64f30bbf113cc27fc78f32199163cc2f647971347985d8891e6159a387984918a1e65eb2307985ec881e66d723fb99aec8bee6141a37b98b0689ee62e9a3bb986dd8aee62f7633b98fdd88ee660423db984d58b6e62f5635b98fd5896e63d5639b9863d8a6e6113631b98afd886e64452) (ReplayFast.packedGroup 6 0xd19121ec2044707b0c59141ec7964607b16e9101ec7cf47ae13fdd84e28bf7617fe37dd8fff89f761a4a3bdd9cee8af76107a33dd861e88f7618063ddd8be48b7764b6a35dd9a6c897763c8a1e469ceec200453bb0db118eecdb7443bb0a611f6ec79845dbb099905234db761b6226dd84e28eb763c462add90f68cb763bee22dd8f228f376168a2cdd8ba28d3763fb224dd8f388e3763d4628dd86018c3763dc620dd8404824e27ebb1fff17aec27d46ebb2e5d13aecb67476bb172f15aec7dbc66bb1e7711aec30047abb0acd16aecba746abb166512aec799472bb09c714aec587c62bb1f1f10aec34547cbb2e1904ed4b9761762365d84e28997612463a5d85068a9762ec6325d8bb8889762f463c5d8fbb8b176119a345d9d7c891761776385d843d8a1761496305d86d58817618d63f9d8f298be7612b6379d866d89e762c163b9d85228ae763c1e339d863288e763d0a3d9d8b22834925b3b1fff1acecba744b3b0af71ccec29dc533b097718cec27dc433b0c471f4ec295c60592e9d86d88da76138a269d8f118ea7675f22a9d85258ca763c96229d8f298f2762ea62c9d8fb98d27617e6249d8b058e2761596289d84558c2761566209d8bb98fc762e562f1d9d8e8dc76120a271d868283492763b0bb1158ec248c663b1fff118ecebb47a3b099f168ec7e7c6a3b0a5f128ec371c723b08af148ecafb4623b08fd108ec5bec7c3b15fb170ec26ac6c3b1fab130ec37ac743b0907150ec236c643b1fbb110ec7d34783b08cd160ec8074683b0c65120ec5e24703b0c93140ecd504603b0c8d0fb14807617623fed84918bfb6102637ed858489fb63ec63bed85268d50257db1fdd11f64cfb61b0a1ee291f6c27147bdb1fff16f6c97b46bdb1e850607497b6138a39ed8fff8a7b61a4a31ed8607887b61b623eed84e28bbb62f9236ed8b4c89bb6575a0d989d76cd3b455db34ad1976cd9b445db16271e76c58dc59db0bbf18164d3b6159a24ed8b6b8e3b610de28ed84b78c3b6465220ed85ad8fdb63eb62f6d846d8ddb619b6276d84d58edb62f562b6d8fd58cdb618d6236d863d8f5b617b62d6d8afd8d5b610f6256d847e8e5b63efa296d84668c5b62c7a216d86ca8f9b61b5a2e6d858e834526cdb0c011336cd2b474db226d1536c5a0464db0da71d16489b61b623c6d84e28b1b6675a346d85c3891b61b6e386d90408a1b611fa306d8fee881b63cae3fad8f428beb62f9237ad8b4c89eb61b323bad86928aeb66d9a0b1899d6cc0b4475b1ea71ed6cdab45b5b39ad1ad6c96d44b5b1e030bef4e6b6138a29ad8f428223a635b0deb10d6c7eec7d5b0bf11756c2234119936ad8be48223a4d5b09ab1d56c5eac555b1eab1956c2f6c455b0b811e56c5e84595b0ce5044a4d2b6176224ad85668e2b6124628ad84ee8c2b6114e20ad847e8fcb62df62f2d8f7d8dcb613f6272d8afd8ecb613562b2d86d58ccb62f56232d8fd58f4b61bd62d2d8bb58d4b62dd6252d8fdd8e4b63e9a292d84668c4b6111a212d85f88f8b613122e2d8f588d8b62d62262d8bd082d42745b09c51516cc0b4645b0c611116c7f1c785b1e031616ca0b4685b25b51216c7a142c8d382d84d585bea505b17c90b234c0b61802202d85668ff3612462fcd90408df366b0227cd847e8ef363efa2bcd8b1e8cf363c7a23cd86d68f736157a2dcd8fb18d736120e25cd85838e736135629cd8bd58c736603221cd85d58fb3613422ecd8bd082e026d9b0b45187849b3611d23acd86008ab36159a32cd85ff88b364a9a3ccd8b328b3363cca34cd84d6893362e5e38cd85f78a3362c3e30cd848f883363e3e3f4d8f808bd363c5a374d85ec89d3613ea3b4d905a8ad3610c2334d868a88d3612323d4d86ed8b5361952354d86d58246a4a9b0c011ca6c2ec4529b0bff18a6c7ffc429b3a8d1f26c5a045c9b09611b26c5d844c9b1ef11d26c27c4549b0bc71926c229c449b0aa71e26c369c589b0b011a26c35c4489b0bd91c26c94a4509b09f51826c8e34409b2b8d1fc6c5eac5f1b1f6b1bc6c5bac4f1b0b511dc6c218413612b8d8bdd8ce364dea1f4c91c6c2b347b1b092316c6c23346b1b0dbb12c6c2eec731b302114c6c26ac631b0dab10c6c31ec7d1b09071746c78ec6d1b1f631346c95a410a93a8d85ff8aa363ffe328d911a88a36611a3c8d84ff8b23614de348d84df892363efe2b589c46c2fc4511b1fd105c04c2361246208d8fff8fc3617b22f0d91868dc36601a270d86b18ec3616c62b0d85d18cc36521a1f9e9186c248c7a1b1fff1686c798c6a1b09631286c368c721b0a5f1486c27d4621b2e751086c7d347c1b08cd1706c22346c1b3c0d1306c5eac741b0bab1506c226c641b22291106ccbd412313c0d85d88b0362fd6340d86ad890363eb6380d85f88a0362f122d549806c3004401b0bb11ffac248c5feb1fff1bfac27d44feb2e751dfac7d3457eb08cd19fac583447eb38f51efac22bc5beb20b51afacfed44beb22291cfac786453eb091918fac9bd443eb17ab1f7ac5bac5deb09b11b7acc1d43d6126f584918ebd613f62af585838b4d265eb0c01117ac2ec479eb1f6b167ac5bac69eb09b1127ac242472e938f586008a3d6111a30f594ba883d646523f7585ad8bdd62eb637758fad89dd6626a3b7584d58add61b5633758bd588dd63d563d758bb58b5d62dd635759114895d613623975846082d4252eb092318bac94d442eb20811f3ac7c4c3ef92e7586008d9d61b7626758bdd8e9d613562a758bd58c9d63d5622758b758f1d611362c7591148d1d6136224758f588e1d63c322875848c8c1d611822075869082e027f6b092317dac7aac6f6b0bab13dacc404776b09ab15dac5eac676b0dbb11dac5bec7b6b0b0716dac7d346b6b35350466496d61b6239b584e28a6d6199a31b58f11886d617fe3eb58fff8bad61a4a36b5859c89ad669b23ab584a28aad63c8a32b586a288ad63ce23cb5858c8b2d63d4634b58404892d63fe238b58f718a2d6153230b58bd6830f2416b09231f9ac5c6c5e6b089b1b9ac26ac4e6b))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x15fb1ce9c26ac53a717ab18e9c7eac43a709071f69c281c5da708db1b69c7eec4da716231d69c319455a71f4d1969c233445a70c931e69c378c3ec52cd38f078d34e2c8e35529269c5bfc71a70a2d1469c2e8c61a721131069c7bec7ea709fb17a9c36ac6ea717ab13a9c2fec76a70a0715a9c320c2c45335384fd88d4e41023d538bd58b54e140e25129aa9c795c4aa7160f10a94e54e3f762953847e8c54e3f5615fa90a9c2ec47ca709231729ccf8c6ca708f11329c7c2474a709711529c9e4c64a71f4d1129c233478a70a4d1629c262468a71f0d1229cfe4c70a709ab1429c241c60a70b0f1029c223c3ec53f9385b58be4e15d637939b168b1624f270db11dc9c2b3457271e2319c9c248c47270bff1ec9c36ec5b270bbb1ac9c5eec4b271fbb1cc9ccff4532709ab18c9c36ac432717ab1f49c7eac5d270c7b1b49c241c4d27176b1d49c2f6c55270a071949c57ec452725131e49cd44c59270ca71a49c7dfc492715ff1c49c79c4512716231849c288c41271eb31f89c2b4c5e271f2b1b89c7a8c4e270a131d89c7d8c56270d031989c36b446270b511e89c7c745a270ce5068a4d44e422626129289c2b34722709231489c27f4622716230eff4844e159a3e1384918b84e13ba361386ee825f24c270db11d09c2b3454271e231909c248c44270c8f1e09c291c582716231a09c288c48271e711c09c7acc50270ad31809c7cac40271ea31ff1c284c5fc71f631bf1c278c4fc70d031df1c25f457c70d1d06d64cf8e2fee23e386008f78e17622de39a718d78e119a25e386dd8e78e2f7629e399fe8c78e135621e38bd58fb8e3d562ee386f58db8e2dd626e385ed8eb8e17e22ae38f288cb8e170222e384d08f38e3e2a2ce3859087ac269c70c011271c2ec471c7088d1471c2fc461c70deb1071c5fac7ec709ab17b1c5eac6ec721cd162c49d8e13423b6384728225256c709c519b1c2ffc46c71fff1eb1c33e45ac720351ab1c9b344ac729231cb1c329c52c70aa718b1c2adc42c70c6f1f31c247c5cc71ebf1b31c217c4cc716f71d31c267454c73af91931c292c44c71e4b1e31c252c58c70d4b1a31c27d448c71e531c31c5d4c50c708d31831c2b4c40c71f731fd1c2fcc5f47160b1bd1c2b2c4f4708ab1dd1c2acc5747177319d1c5cac47471df31ed1c334c5b4725a31ad1c7a142e1d25a386d88e68e138a29a38f118c68e17fe21a38fff8fa8e1a4a2ea391918da8e187a26a39c518ea8e3d462aa38fa28ca8e1a8a22a38f388f28e3fb22ca386ef8d28e3c0624a38628824e271470c011451c300c614725b51051c7b8c7e470c291791c24346e4726411391c2334764716c11591c36ec664726ad0bdd48c8e17fe3d238fff8b48e2f92352390f68948e4b6a39238601820f2524709c51891c7ffc42473f5d1f11c37645c47227d1b11c2bdc4c470a771d11c25dc544717771911c7ddc444709f71e11c79dc58470c471a11c295c48470c771c11c211c50471fb71811c21dc40471e851fe1c27d45f870db11be1c27144f871e231de1c820457872ac319e1c810c47871f731ee1c23cc5b871e531ae1c354c4b870d2b1ce1c782c53870d2518e1c5d1443871e451f61c2d145d871ea31b61c79c44d870ae11d61c9c0c79052ac384008cb0e138a22c386668f30e3c462cc385ff8d30e116624c386598e30e156628c38f598c30e3ca620c386a98fd0e2ea62f4385698dd0e17e627438b058ed0e3e962b4384558cd0e2de6234385a98f50e2be62d438f958d50e1a4a25438ba28e50e3c8a29438f518c50e3fb2214386018f90e12722e438f1c8d90e1b22264386368e90e3c522a4399fe8c90e173a224384808f10e119a2c438ff68d10e17da24438bf08e10e121a28438b2c8c10e3e321ee29021c36c47f0709c517c1cec0c6f07174513c1c791477070b4515c1c79c467070ae111c1c788c7b0717ff16c1c7ffc6b07270312c1cf20c73071ea314c1c34ac6307172b10c1c794c7d0717531741c26cc6d070bf31341c312c750715f31541c582465071fd91141cd22416193c8386018b20e710634838b048920e1a1a0b769c41c26cc51070bb31841c794c410717531f81c27cc5e071ff31b81c7f6412712703862882dda76070db11581c271466070ccd1181c34947a07160b1681c782c6a071e531281c354c720716531481c2bcc62070a4b1081c34ac7c0717f31701c5b2c6c070cab1301c9a14740731fd1501c300c64070b391101c3644780733fd1601c23346807090d1201c7b8c70070b771401c7f74600717ad1001c31447ffb097d17fec20b46ffb1e7113fec2cf477fb1fed15fec204412b133fd860088ff61b763dfd8bdd8b7f6135635fd8bd5897f63d5639fd8b758a7f67d9a09b098fec333443fb1e231f7ec2ffc5dfb1fff1b7ec7a8c4dfb0a131d7ec8bf455fb0d99197ec5eb4107922fd84008f3f618022cfd86d88d3f6124624fd8fb08e3f615c228fd86708c3f63ce220fd84808fdf63e122f7d8b608ddf642fa277d8fb18edf63e1a2b7d8f1e8cdf6119a237d86dd8f5f617762d7d84d58d5f61b56257d8f558e5f63c76297d85c08c5f619ca0a5490bec2ec47cfb0907173ec7c1c6cfb09ab133ec31ac74fb0dbb153ec206c7d59327d844682fc244fb0db11e3ec271458fb1e231a3ec7a7448fb099d1c3ecebe450fb0a4b183ec592c40fb1e4b1fdec252c5f7b0d4b1bdec794c4f7b0d531ddec5d4c577b08d319dec2b4c477b17d31edec59cc5b7b1f731adec2fcc4b7b160b1cdec322c537b1f4b18dec2b2c437b08ab1f5ec5bcc5d7b0ab31b5ec5dcc4d7b172b1d5ec77cc557b0cd3195ecf2f4457b371d129e4f2f610022cbd84e28d2f63c4624bd85ff8e2f63ffe28bd86138c2f6164620bd8bc78fcf62c1e2f3d841e8dcf63d0a273d8be48ecf62d322b3d86928ccf61b32233d8bcc8f4f619c22d3d9a208d4f611420900929ec36c4727b09c5149ec788c627b0bff109ec5ffc7c7b1fff171ecff746c7b0985131ec3614747b0dc5151ec7a14647b1ea3111ec291c787b1df7161ec79c4687b) (ReplayFast.packedGroup 6 0x202b05f84c36e180220db98458fd6e60362f5b85d38dd6e2f4e275b8bdb8ed6e10fe2b5b86478cd6e6b02235b8be48f56e46362d5b9dcd8d56e111a255b91f18e56e74b6295b8fa68c56e1776215b99fe8f96e68b62e5b86d58d96e1982265b8bb582d4274b70bb1152dc248c64b70a4d112dc262478b71f63162dcda647f25345b85dd8916e2f76385b99fe8a16e1b56305b8bd58816e2ed63f9b85ed8be6e16a2379b8bd0822524f370b190b4c4ee6e12462b9b84668ce6e1b76239b85dd8f66e2f762d9b84d58d66e1b56259b8bd58e66e1076299b84838c66e3c76219b85ed8fa6e6d361f62974dc36f43ef9369b856689a6e605a3a9b91f18aa6e67fa329b8f9288a6e149a3c9b9f8d8b26e18fa349b8b1e8926e4812389b86d68a26e3e3a309b8f8a8826e13422a089f8dc2b345e37097d1b8dc26f44e370abd1d8dc2a5456370dad198dc23941729231b84718f46e3e1a2d1b8f1e8d46e119a251b847e8e46e1776291b8b528c46e1b56211b84438f86e18262e1b8bfe8d86e67fa261b86c88e86e16722a1b85f98c86e3fe6221b8f298f06e2ea62c1b8b298d06e1166241b86958e06e19e6281b8f658c7f260370c01100dc2ec47fd70acd17f5c248c6fd72d2b13f5c268c77d708e315f5c7c3467d71e3d11f5c23347bd708fd16f5c25f46bd70dbb12f5c2eec73d717bb14f5c5a9463d70dd910f5c2cf47dd709ab1775c36ac6dd717ab1375c37ac75d708fb1575c7fec65d7176b1175c306c79d71e3b1675c221c69d716eb1275c2f6c71d70a071475c304c61d70a231075c5ff47ed70d0317b5c34746ed727d313b5c5ef476d70b8715b5c7e1c66d7163711b5c5c047ad71e5716b5c355c6ad7165512b5c5f2472d7366b14b5c2fc462d70b5110b5c5ac47cd708311735c30c42e85366b86d8899ae17623a6b85ff8a9ae2ffe326b8fff889ae2fe23c6b9ad58b1ae1b22346b8f04891ae1672386b842a8a1ae17e6306b8bf9881ae16aa3fab8f298beae1aa637ab8f8a89eae11663bab8fe98aeae151633ab8f9088eae3ce23dab86ea8b6ae10221f109ad5c36c44b5709c51cd5c788c535716b118d5c26c4435717091f55c5d445d571f211b55c7d844d57272b1d55c794c555708b31955c5ecc45570af31e55c34ac59571e711a55c7a8c49570b451c55c2044515709591855c2a24415709a91f95c5aa45e571e131b95cee641a49272b85ff8ecae2ffe2b2b8fff8ccae2fa6232b86458f4ae1baa08909695cb72c6a57312b1295c5eac725717eb1495c5eec7d01312b8600884ae17623e2b84918b8ae3ed6362b8b75898ae2ff63a2b85038a8ae2c46322b8511888ae4f963c2b8fb18b0ae120e342b90be890ae1356382b84b88a0ae1b76302b8fa6880ae13123fcb8b588bf2e3d6237cb84a082d424f9709231de5c2c4c5797097d19e5c58f4190523cb8bf98f72e1aa61e7296e5c30046b970bb112e5c248c7397168114e5c2c046397088110e5c35c47d971f711765ccccc6d971f251365ccd2c75970dbb1565c2eec659717bb1165c26ac79970dab1665c5eac699708eb1265c241c7197176b1465c5bac61970a071065c962c7e971f6317a5c2d446e970a2313a5c87c4769716b115a5c590c1261334b856688d2e12463d4b8fa68b52e119a354b92c58952e2f56394b85838a52e3ec6314b8b898852e3e263e4b8bc68b92e1446364b84be8992e100e3a4b86038a92e2c0e324b8f038892e1b2a3c4b8b1e8b12e1356344b86d58912e3f56384b86358a12e11d6304b8bcd8812e14b63f8b863d8be2e2ed6378b8bed89e2e13d63b8b841c8ae2e1b5a338b85a888e2e1a2a3d8b8b588b62e193a358b8b3c824c24b170acd1cc5c7dac531716eb18c5c7b6c43170bdb1f45c5fec5d170a071b45c2d444d1716231d45c288c551716b11945c320c451708751e45c30b459170aed1a45c23b449170d151c45c25f4511708d50b0a4c22e1246208b8b7d8fc2e13f62f0b8afd8dc2e4102270b84d58ec2e2f562b0b8fd58cc2e481617a69185c248c7a170bff1685c7ffc6a170d9f1285c7e7c7217085f1485c297c62170bc71085c2f5c7c1708af1705c597c6c1733331305c3764741727f31505c5bec641709fb1105c57ec781709ab1605c5eac68171fab1205c241c70170a071405c7eec601716231005c288c7fe71f4d17f9c23346fe717131e6949fce12463bf395798afce1b7633f38bdd88fce13563df38bd58b7ce120e35f38503897ce2c4639f385118a7ce5de631f384f1887ce1a063ef393e9825f25de709231b79c8bcc4de71f631d79c2c4c12f92af38fa68cbce61e608cc9179c2eec79e717bb1679c36ac69e717ab1279c5dec71e70a071479ceccc2c4530f38600883ce17623f7385668bdce1246377398d989dce2f563b738bf58adce3ef63373858388dce5f663d738fb18b5ce3e2635738426895ce2f1a39738b898a5ce149a317384be885ce14463e7385f88b9ce1a7a36738676899ce100e3a738b038a9ce3c0e32738484889ce185a3c7384d58b1ce3f5634738635891ce15b638738bed8a1ce13d63073868a881ce2d623fb38590858525f670bb11bd9c248c4f670de31dd9c32345767162319d9c2fc447670c071ed9c781c5b6709891ad9c36ac4b670c6b1cd9c5dac536709eb17164c6ce159a21b384918face17b62eb385038dace2c4626b385118eace1bc62ab38b898cace3ec622b384838f2ce1a0e2cb384d58d2ce1b5624b385bd8e2ce19f628b39d998c2ce12fa20b393e98fcce1a3a2f338bde8dcce15da2733846a8345276670acd1599c23b41a793333856688cce5fa63d338bd58b4ce140e35338b11894ce42663933847e8a4ce3efa3133847689f4a42670bb11f19c248c5c671efb1b19c57ec4c673dd31d19c36ac54671fab1919c2f8c4467095b1e19c7eec58670a451a19c2c241199243384e28e0ce3ffe283384c28c0ce1b0a20338f428ff4e59a60c0e97e9c5eec6fa72b8d046649f4e159a3bd38b3d8af4e140e33d386d688f4e1a3a0a229ee9c248c5ba716fb1ae9c27ec4ba7)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1eab172bc246c6caf16eb132bc226c74af0a07152bcb15c64af15ff112bc57dc78af0bd9129a4b15e1802345785668915e1246385785ff8a15e144630578b118815e13c63f9786818be5e1b5a379793e989e5e113a3b9784be8ae5e2dee3397911488e5e2c323d9784d88b65e11820ca89acbc30044b2f0acd1ccbc248c532f0bff18cbca05c432f0a6f1f4bc26fc5d2f16f71b4bc57fc4d2f35811d4bc9d9c552f0c2d194bca45c452f09ab1e4bc7aac592f0deb1a4bc346c492f09071c4bc88a4512f3301184bc7d8c412f17bb1f8bcb9d45e2f17ab1b8bc27644e2f16eb1d8bc226c562f0a07198bc7ac4462f0a231e8bc588c5a2f16431a8bc5bb44a2f16191c8bc34843ed1291785d88c45e1246211785758f85e1b762e1784038d85e3e9a261785118e85e2e262a178fb18c85e160e221790be8f05e2f562c1784c48d05e17562417911487ac2702f2235052b4a05e6cce301795f38805e4bce3fe7853b8bf9e17b237e7973a89f9e3e9a3be79c7a8233257cf0bb119f3c248c47cf0a0d1ef3c7ddc5bcf08cd1af3c2f645ce925e785668e79e124629e799a98c79e6b0221e799998fb9e1bb22ee793b38db9e185a26e78b1e8eb9e12fa2ae79fb38cb9e3ec622e784838f39e1a0e2ce790be8d39e135624e786d58e39e1b7628e7867d8c39e3e9a20e7862685ef27ecf092317b3c7c4c6ecf0b13117849d9e159a3b6784918ad9e1b5a33679f3388d9e13563d6786f58b59e120e356799808959e3ec639678bdd8a59e188631678bd58859e140e0a229f33c77ec5ccf080715a94d99e16de2667863f8e99e2bee2a6785ec8c43264cf0c011133c2b3478cf09231633c2ffc68cf1fff1233c2bd470cf15f51433c57fc60cf17a71033c5edc7f4f0b6f17d3c327c6f4f0c7f13d3c5bfc774f1dff15d3c597c674f15f711d3c2f647b4f29a916d3ce8d46b4f35e912d3c88a4734f1e1914d3c871c634f232710d3c7df47d4f08fd1753c5c746d4f163d1353c36b4754f0c7b1553c29ec654f167b1153c26ac794f0dab1653c5eac694f0aeb1253c786c714f0b1b1453c2c1c614f0ca91053c7d8c7e4f0d011793c23046e4f0dbd1393c7c4c764f1f691593c32c4664f083118a848c9e18023d2785d88b49e159a352784918949e2df639278f7d8a49e13f6312784d58849e1b563e278bd58b89e11d63627863d8989e120e3a278bb58a89e3c7632278b758889e3ec63c2793e38b09e1b5a34278f948909e2c7a38278f768a09e1702302786908809e19623fc785a88bf1e3c1237c78446829524f8f0c011de3c2b34578f089d19e3c5c74478f0d691ee3c25a45b8f0b811ae3c23044b8f0cb11ce3c24c4538f0a4d18e3c7b14481121c786008fb1e159a2ec78f868db1e3c7a26c7847e8eb1e2df62ac78f7d8cb1e135622c786d58f31e18f62cc78b358d31e3c7624c784438e31e6e8e28c786d68c31e1ad220c785c08fd1e3e822f478560829526e8f0acd13a3c2c44768f1f2915a3c5bb4668f1eed11a3c304c7a8f0a5516a3c311413c1354784e28951e11f2394784fa8a51e124631478fff8851e670e3e479d238b91e3cc6364784b18991e67b60a5e9d23c3004548f0acd1923c7ffc448f30471e23c5994588f1e651a23c271c488f172f1c23c7dbc508f0bef10ae4c11e4616204795c38fe1e3c0a2f8784638de1e15ae27878f578ee1e7a760d6e95c3c90cc4b0d3387856688e1e12463d8785ff8b61e115a3587926987dfa4b0f0bb11cc3c248c530f0bff18c3ca6ec430f373b1f43c22145d0f0c851b43c331c4d0f16d71d43c29bc550f096f1943c2dc4450f08f11e43c7e8c590f0a631a43c2dbc490f34ed1c43c3764510f22bb1843c7d34410f08cd1f83c9eec5e0f17ab1b83c79ac4e0f093b1d83c2bec560f09fb1983cb9ec460f34071e83cb81c5a0f3e071a83c301c4a0f16071c83c36ac520f1fab1883c5dac420f17db17cd4f81e73f60acc9703c33946c0f0d951303c2d44740f097d1503c5dac640f357b1103c36ac780f0c831603c301c2c45340786008901e6bf6380786728a01e1b2a300784be8801e6af63ffb86418bfee2c4637fb840389fee3c0e3bfb84d58afee18d633fb8f5588fee13d63dfb85c08b7ee134209b09afdc2b344bf722fb1cfdc588c53f70a2318fdc320c43f71dfb1f7dc2fec5df709ab1b7dc36ac4df70c7b1d7dc376c55f70dad197dc7c741a2922fb85668f3ee100e2cfb8b038d3ee3c0e24fb84d58e3ee3f5628fb86358c3ee11d620fb852d8fdee18f62f7b8bed8ddee13d6277b86d68edee1a2a2b7b8b588cdee193a237b860a8f5ee3e3a2d7b8ff28d62a6af70acd12bdc77ec72f70bfb14bdc26ac62f70dab10bdc31ec7cf70c0719e94b9ee1802367b8566899ee16223a7b86168a9ee2c7a327b8472889ee12fa3c7b8bde8b1ee2eaa347b846a891ee3f2a387b868a8a1ee13c2307b8bed881ee2f423fbb8ba08beee3f5637bb8f75826c24f770c011dddc2b3457770bab19ddc2f6c477717fb1eddc281c5b7716231addc320c4b770aed1cddcfb34112929bb85d88c6ee124621bb85068faee3c4e2ebb8f1b8daee3f7e26bb8bb88eaee2f462abb863f8caee119a22bb85dd8f2ee2f762cbb86d58d2ee2f5624bb85fd8e2ee140e28bb8b118c2ee4fb60c82905dc23f47e771f7d179dc58f44fa5373b85ff89cee67b63b3b986d8acee154e333b855b88cee2bfe3d3b9ac0884ea5a771f4d1a9dc23344a770c4d1c9dc213452771f0d189dc85f43ec5213b86008f8ee17622e3b85668d8ee47c6263b84b88e8ee77b62a3b84668c8ee1776223b8bdd8f0ee67fa2c3b86d58d0ee2f56243b8bb58e0ee17b6283b85038c0ee1446203b93ed8ff6e1b5a2fdb8f8e8df6e484a0d1493edc239468b53bdb86008af6e3e1a395a99edc300447b70bb11eedc2b345bb709231aedc57f44bb70da71cedc77fc53b7251318edc8bc443b708071f6dc301c5db70a071b6dc781c4db709ab1d6dc36ac55b717ab196dc31ac45b70deb1e6dc5dac59b717bb1a6dc27ac49b708cd1c6dc223451b7) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3b9f8ba98ae7e1aae339f869588e7e10663d9f84858b67e2d16359f90cc8967e435e399f85a283492533f0db118cfc2714433f0c491f4fc29243ce12e9f84598da7e1566269f8f298ea7e2ea62a9f8b398ca7e3c96229f9d7c85fa2793f1f21164fc81dc693f09b1124fc594c713f0d91144fc794c613f3e110feb4827e138a3f1f95178bc7e1446371f8b1189c7e3e4a3b1f8b528ac7e1bb2331f854188c7e2ffa3d1f86ab8b47e643e351f8f908947e40ee391f84d88a47e2ca6311f86c88847e3ca63e1f85f98b87e543e361f8f428987e11f23a1f8be482ce2543f20af05ab4c87e1b62221f84e28f07e7dde2c1f86248d07e1492241f85e28e07e104a281f8b128c07e3ce2201f84598ffbe15662fef8f298dfbe2ea627ef8b398efbe17e62bef8af98cfbe73de23ef85ab8f7be16062def96578d7be3eae25ef8b5488aba73df17c914f7c78e463df1ee910f7c5aa43fb13eef84e28bbbe72de36ef97db89bbe3d0a3aef847c8abbe2f9232ef8bf488bbe2ce63cef8f398b3be12e634ef8f29893be1aa638ef8ba98a3be116630ef84f9883be10163f6f8bf98bdbe1066376f8b4589dbe16723b6f8f1c8adbe435e336f86c888dbe3fb23d6f85a28b5be2d62356f8b54895be2ea208789cb7c2d5c52df0bb118b7c271442df09231f37c5bac5cdf0c5b1b37c796c4cdf1edb1d37c2f6c54df0a071937c22e444df1f391e37c288c58df0b031a37c254448df0a831c37c82bc50df2caf1837c7d5c40df0b791fd7c79145f5f16a91bd7c8abc4f5f17531dd7c20cc575f0ab319d7c5a2c475f21af1ed7c7c245b5f0bf11ad7c85f44b5f0deb1cd7c7d8c535f09ab18d7c5c4c4eed21af86d88fabe17fe2eaf8bff8dabe3ffe26af92788eabe3ce22aaf85088cabe15c23d2a9157c57cc795f0a0b18574b2be124634af8b21892be14f238af8fb18a2be1062217c9857c5f64177120af84e28fcbe3e422f2f903b8dcbe3e2a272f8f588ecbe12a62b2f8fa98ccbe2ea2232f863a8f4be1aa62d2f84698d4be2c2a252f86058e4be3be6292f9c7b8c4be2fb2212f86dd8f8be13562e2f934c8d8be3eae262f8f228e8be2d520c789517c248c645f2fd31117c23f4785f1f7d1617c5eac685f1e3d1217cfd9c705f1edb1417c2f6c605f1f631017c8c3c7f9f27f104834bf3e176237cf84e289f3e12463bcf8bdb8af3e2df233cf970788f3e619e3dcf97e98b73e11fa35cf8fbe8973e7b1e39cf8bd58a73e3c7a31cf8f908873e2dd63ecf8f6d8bb3e17b636cf84d889b3e3e2a3acf8f588ab3e603232cf84a888b3e13563ccf86f58b33e120e34cf85f88933e3ec638cf86188a33e137a16149867c7c94419f16a51fa7cf53c5e9f08cd1ba7c7c344e9f2b4f1da7c5eac43012b4f862d8cd3e2ff6234f8f81822e27a9f0bb116a7c2c446a9f0dbb12a7c2eec729f17bb14a7c26ac629f0dab10a7c5eac7c9f0deb1727c286c6c9f083b1327c59ac749f085b1527c78ec649f0bfb1127c2f6c789f08b91627c7ce4689f09511227c2fc4709f09e11427c7c0c609f1f0d1027c78f47f1f085517c7c25f46f1f0a9513c7c7d54771f0b5515c7c3134671f1f8911c7c7cc43e293d8f84e28b63e1246358f97e98963e11fa398f8fbe8a63e2f56318f8f1e8863e167a3e8f8f2d8ba3e3db6368f85ed89a3e461e3a8f86dd8aa3e1356328f848388a3e3ec63c8f85898b23e137a348f86de8923e1126388f8b3c8a23e2fae308f86ab8823e3eae3f0f85088bc3e3c8a370f8b5489c3e12b23b0f85f48ac3e15e6330f8f29859ca461f09231e87c7d345a1f08cd1a87ce3dc4a1f1f131c87c3654521f1f631887c3454421f217d1f07c7e342c292e0f84918d83e75f2260f970a8e83e14962a0f8b258c83e3c96220f86a58f03e3ca62c0f86a98d03e2ea6240f85698e03e2fa6280f8b058c03e1916200f8b798ffde15662ff78b958dfde19a627f7903b8efde75ee2bf786ab8cfde1bb223f7847e8f7de3efa2df78f1e8d7de1b7a25f78fb18e7de1a0e29f790be8c7de1b5621f78f848fbde158a2ef785cd8dbde49e226f786f082d6275ef0db1157bceddc138932f791718300245ef0b811e7bc2fc459ef09a11a7bc7f443d6124f785ec8d19271ef2d3b04914a3de137a30f78fb1883de120e3f7790be8bdde13563777862689dde1b761f4c9dbbcb5dc56ef0b4519bbc79c446ef24f11ebbc2b8450ed2d7786d88d5de138a25778f118e5de17fe29778bff8c5de3ffe217786928f9de2f0a2e7785c28d9de3d4626778f388e9de10222a778b888c9de3e222277844c8f1de1baa2c778f9e8796268ef16fb123bcf8d413f538778b888a1de1422272a983bcc3c41331207784008fede1942353c97dbc30046f6f0bb113dbc2ffc776f1fff15dbc28e4676f3e3711dbc7a447b6f099116dbc2bc46b6f16f112dbc7b9c736f081714dbc2a5c636f1e9710dbc5e5c7d6f09f5175bc27146d6f0923135bc5ac4756f0aeb155bc5bac656f09eb115bc26ac796f17ab165bc31ac696f0907125bc5eec716f2fd3145bc781c616f1f4d105bc23347e6f0bd9179bc37646e6f1f0d139bc799c766f0c17159bc7d8c666f08f9119bc5c4c7a6f178d169bc288c6a6f0a17129bc215c726f3af9149bc2dd4626f227d109bc780c45f13e3784918b8de3ffe363795b1898de6a8e3a3799338a8de670e32379723888de17fe3c378fff8b0de5fae343786cf890de10be383785eb8a0de115e30378fb7880de12ee3fd7986b8597a5faf0acd1bebc248c4faf0bff1debceb5c57af09c719ebc5cbc47af0bef1eebc247c5baf1e2d1aebc79dc4baf0c9f1cebccd4c53af0bd918ebc23f443af1f7d1f6bc78f45daf3f671b6bc7d8c4daf36991f334eb5e18022ad785d88cb5e17fe22d7906b8f35e2d022cd78f788d35e13e224d786238e35e154e28d78bd38c35e17b23332906bc248c7eaf0bff17abce05c6eaf359713abc268c76af17a315abc7e8c66af1f0d11abccd4c7aaf358116abc23346aaf0dbb12abc2eec72af17bb14abc26ac62af0dab10abc5eac7caf) (ReplayFast.packedGroup 6 0x75218463954863d8e65218b13914863e4e7921845396486154e692184d392486160271218440944861ae261218fe390486e4427e2186239788617b26e218430938865fa67621905a95886ea8266218f0c918862f567a2185ed968862cf66a218f8a92886193a0dacb910c2714a4430acd3110c23a484431ed93e10dae04b84317ab3610c7b6c98430bdb3a10c59eca8430a073210dc10488436f413c10c251cb04316473410d5f04904316f93810c23e4a0430b793010c5e9c80430d473fe0c2d1cbf830a2337e0c588c9f8317033be0c250c1b5957c184e299f06c48247c18bd39ef0661165bc185119af062c464bc185419cf062ffa53c1bb6098f062ea643c184b99f7062be65dc18ff99b70614164dc1aae09d7063d0a39eeaae0c2714cb830acd22e0c351cf38317d92ce0c5c0cd3830dad24e0c250ce3830b4728e0c7914c38316a905dc50706199a7ec18bf497b0617d26ec1841493b061352082cbb60c2714ad830acd3360c2ffc8d8317ff3d60c7ffcb58308333560c2acc958308733960c5a2ca583299f3160c86bc85830b453e60c2044b9831f113660c3754998316553a60dc304a9830dad3260c340c898308e53c60c5c0cb1830d153460c962c918321f10b0a5c3063c8650c184a198306104e40c185a39fd061b1a5f4186e882a22de830acd27a0c248cee830dd92ba0c94a4ce83754123a0c36b4f6831ebd2da0c7df4d68316fb25a0c57ece68309ab29a0c7eacc6830d9b21a0c241cfa831fbb2ea0c2364da831f6326a0c324c3e9975418b1e9550611ca6541847e9150642521f94bca0c2004b2830b5334a0c25cc92831e4b38a0cd2fca2833af930a0c5fa482830be93f20c7f24a4815e4184009b90611664e4185599d906417e5641974f999063ca646418ba99e9063d3a5a418fe49a9062ce64a4185a99c90617d252418bd482402c4836c412120c5d4cf8830ab32e20ca67c88816c4184b9931063c9674419a5f9510675f2644184d482fa2888308333c20c2accb083168b3420c86bc90830811103f5c106138a50418566981063e424041903b9fe06112a5f818f8a9be0619a64f8184729de0615a6578186d699e061a9647818ff29ee063e3a5b81ae408209ad70309c525c0c248ce70317bb29c0c27ecc7030b0721c0cbf4cfb031f4d2ec0c2334db031f2526c0c5a94eb030dd92ac0c7a34cb03090d22c0c7c34f30316472cc0c251cd3031f6324c0c284ce303171328c0c2134c3031f1320c0c5e34fd0317c72f40c25f4dd0308272740c2844ed031fdd2b40c58f4cd030d952340d9204f5031f212d40c81dcd50308952540c334ce50317db2940c2b4cc5031fab2140c352cf90316072e40c288cd90317a72640c5be4e9030b752a40cebe465916481840091206138a7881866696206159a68819fdf922061a2a7081844a942063dca6081a900902065bfe7f018b7c97c0611f26f0185bc93c062f4e770186a395c06168e6701851191c06100e7b01860396c0613566b0186d592c0614b67301856d94c0612366301842d90c062c2a7d018454974061bda6d01864e9340662fe750184bc954062ea665018ba8914063e62790185a9964062da6690184e992406109671018f25944061696610184159040615727e018416978063f066e018bfe938061052760185da958062f6a6601869a91806166a7a0184b69680615d26a018fe09280612027201867085902a40309c53100c333484031e233e00c7ffcb80309253600c20949803299f3a00c22cca8030cb33200c2acc880316b33c00c7accb0031e533400c354c900317533800c234ca0030ad33000c22ac8003088b1fffc792c5fff170b1bffc7cac4fff0c951dffc7a8c57ff095519ffc7b8c47ff173d1effc240c10592dff84008d7fe199a25ff85668e7fe64fe29ff8bd38c7fe144621ff84038fbfe13562eff852d8dbfe15b626ff8b0a8ebfe1bda2aff864e8cbfe62fe22ff8ba98f3fe16a62cff8b698d3fe12e624ff84258e3fe3c9628ff84158c3fe105a20ff84148fdfe2fd22f7f8f748ddfe10da277f8b548edfe3d522b7f85a38cdfe3f06237f84808f5fe12f22d7f86708d5fe2ea2257f8b208e5fe176a297f859a85ed262ff09c510bfc21cc7cff24f1173fc2d146cff0a89133fc5d4474ff0dd1153fc25e4168d327f963f889fe2ea63c7f8559881fa58ff1e4b1a3fc5d2c48ff34bf1c3fcebe450ff173d183fc26a45491207f9b5f827127f7f09c517dfc2b346f7f09db13dfc5f6c777f09ab15dfc7eac677f0c7b11dfc581c7b7f0dad16dfc288c6b7f0ded12dfc5e9c737f16f914dfc2dd4637f2b3f10dfc82fc7d7f34bf175fc5d4c6d7f0833135fc7bcc757f090b155fc5a2c657f172b115fc93c4797f2199165fc2d145aed34bf8666892fe12e638bf8f258a2fe75f230bf95a4820b2417f0ccd1f9fc2acc5e7f2e9f1b9fc5d4c4e7f08291d9fc792c10592b3f84e28ccfe1892233f94cf8f4fe57122d3f85598d4fe4f123af8929fc3004727f0acd149fcd8fc627f1665109fc79947c7f0bef171fc587c42b9363f8566898fe17fe3a3f9a1f8a8fe155a323f8fbf888fe42263c3f97ef8b0fe2f5609fa9a1fc2ec4487f09231c1fccf7c507f2fdf181fc5eac407f17bb1fefcf29472552fdf86008df7e175627df8b758ef7e17b62bdf997b88ab267bf0c0111efc27147bbf0acd16efc2ffc6bbf1f4912efc5b2473bf1ec914efc272463bf0dc910efc2e1c7dbf0867176fc2b5c6dbf09d7136fc58dc75bf1e37156fc7cdc65bf0ab7116fc26dc79bf1701166fc320469bf092d126fc7cb471bf2081146fc795c61bf16d9106fce4ac7ebf17ab17afc5bac6ebf089b13afc796c76bf1edb15afc2f6c66bf0a0711afcbf247abf08e916afc827c6abf17b712afc5be472bf225f14afc2d5c62bf2fcf10afcc33c7cbf299f172fc2acc6cbf1753132fc2d4c74bf1e4b152fc81dc64bf3af91ec74897e138a3c5f8f428b17e2f92345f9e4f8917e5d3e385f94cf8a17e5f6e305f8bf48817e7b1e3f9f8b398be7e12e6379f86ec89e7e3ca6))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5a318b6c8303ad4631fff2518d10c4e46309772918c303cc46317192118db0c4f8630d8f2e18d890480616c318600930c616227431846c950c62eb264318f108344288630c013c18c2b34b06332a13418c7c54906308953818c5854a0631eed3018c5c84143140318b028597affa316210b0a57f4615425ad0b7e8c7ffc9fa30dd93be8c363cafa36241060759f46124647d18f899ef46171a5bd18fb19af462f7a4bd186839cf461b560cfaa9e8c2004c7a30a4b21e8c792cfba30d4b2ee8c794cdba3175326e8c2b4ceba309332ae8c334ccba30b3122e8c2404f3a31ec12ce8c7d4449e169d18508927462eea61d0b8e8c3764a3a31ebd0fbe58746154241d190788b5c2fda334f104fd57b461a625ad0b768c2b349da309233b68c288cada316233368c590c8da30b033d68c5c0c6cd15ad184e29ab46159a4ad185ff9cb463ffe52d1b5f098b46133e42d186cf9f3462f3e5cd18fcf9b34610be4cd1862f9d3461b8e54d185e3993463fce44d186eb9e34617ae58d18f979a346115e48d18bb79c3463ede50d1a0c8983462f5640d18bf59fd462f765f518fbd9bd4615f64f5184fd9dd46160e575197e999d463e9a475184669ed4619b25b5185ec9ad461bb24b5184bb9cd461b1e5351860798d46c4a2435184ed9f5462fb65d5184d59b5463f564d51863d9d5463dd655518b0399546c2a245518b7c9e54611f259518b2f9a546119e49518b119c546812251518b81836b2c2a3092320a8d3944fca31f632f28d4144dca30ded3f4853946176276518491959463ffe66518b8991946149a7a518511969466a826a518b2f9294612127251b120949463e4209b0b128c2b3484a309233e28c7ffcb8a365913628d6e4498a34f913a28c597ca8a362413228c7c8488a308953c28d4144b0a31f633428c7c4c90a3097d3828c33b41a7950518491981461346405186469fe462fc65f919aa09be4641ce097ca7c8c248cef2327f32bc8d3444cf230a2323c8c588cf7231713368856e46138a6b91849192e463ffe73918b7c94e4611f2639185bc90e462cbe7d918467976463f9e6d91a68893646144675918b11956462c866d10b2c8c27148b231fff3cc8c37b4b3237e9134c8c5be4932308f938c8c597ca32308cf30c8d34448121419185ed90442fd230bb12f48c2714dd231fff2748c7b64ed235f112b48c276ccd230bdb2348c5f6cf52309ab2d48c5eacd5231fab2548c37ace52309072948c5eecc52309fb2148cbf4cf9231eeb2e48c581cd9231f4d2648c2334e9230dd92a48c363cc9230c0f2248d0244f123165f2c48d8904d1231f212448c26c4e1231eb12848c2424c12309891aa05024612467f11a18889fcabe2309233788c7ffc9e2341113b88c5eacae2309fb3388c2c1c8e232fd33d88c3764b6230d8f3588c303c962361113988c597ca62327f33188d344486230a233e88c588cba230c433688c2c0c3ec54d1186009d446100e55118f03994461356451186359e4463d56591184f59a44665ee491185c09c4462f42511186a8826c2c223461131205044618027e1185d5978462dd66e11997b93846170276118bd095846112a66118660826c28c230ccd3d08c788cb4231fff3508c7c84942320773908c7c54a42316533108c254c84230b533e08c334cb8230be53608c7f9498231e533a08c354ca82317533208c2b4c88230a9f3c08c7a7cb0230c2b3408c5aac9023172b3808c352ca02321993008c20b480233af93ff0d5f84bfc31ea337f0c7ff49fc30bc33bf0c2dd42d3d57e184e299f863d0647e18ba29ef86131a5be18f9e8344ad7c30bb125f0c2714e7c30ccd29f0c2b34c7c3092321f0c2ffcfbc357212ef0c37c4dbc31e0526f0c2214ebc30c852af0c7d1ccbc30cc722f0c5b9cf3c30cd72cf0c5b5cd3c30b2f24f0c5cbce3c309af28f0c7ebcc3c3086f20f0c29bcfdc31e6f2f70c2dc4ddc308f12770c7e8cedc30a632b70c5fdccdc334ed2370cbf7cf5c316d92d70c2f64d5c30dd92570c5eace5c30a772970c5a3cc5c31e6b2170c24ecf9c3173b2e70c26ecd9c317bb2670c2bece9c309fb2a70c7d34c9c308cd2270cb9ecf1c30aaf2c70daa84d1c30dad2470c37b4e1c356a12870d3184c1c31f212070c81dcfec316532fb0c254cdec30b5327b0c7d4ceec30cd32bb0c794ccec30d5323b0c5d4cf6c308d32db0c2b4cd6c3167325b0c30ace6c30c0b29b0c5cacc6c31df321b0c352cfac3082d2eb0c20a4dac3656126b0c7c54eac308952ab0c2c74ed41656184ed915862fb6796184d5965863f566961852d925863dd671618b03945863d6261618ba890586d4c27e6185b79798675f26e6190cc93986140676618b619598613d2666185419198615527a618b54969862cf20dceb530c271494c324873930db284a4c30a233130c28e484c30dcf3e30c2a0cb8c317d93630c79142f714c6184e29d186159a546185ff991862ffe44618fff9e186c482586185b79a186490e4861b6509c1861472506186e7981863c8a40618b549fe86cb425fa18bed9be863f564fa18b039de86144657a1854199e863e3a47a18f219ee861a3a5ba191579ae86129a4ba184be9ce862ea653a18b2a98e86132a43a184199f68615665da18b459b6861baa4da18b6a9d686533e55a186f087c42cb430c0122d0cf2b4f3437ea12cd0c288cd343080724d0c781ce34309ab28d0c31acc3431eab20d0c27ac65c57ea1856697a863e3a6ea1868e93a861a2a76a186ca825f2ad4309c53350c5be48d430b793d50c2dbcb5436ca106e75aa8618024aa1863d9ca863cf652a184d598a8618d642a185759f28613b65ca184358af7ad9430c012650c2b34e94309432a50c288cc94308072250c581cf1431e072c50c26acd1431fab2450c31ace1431eab2850c296cc14317db2050c27acfe4316792f90ccbdcde430c9d2790c2e04ee4317a10f8a55c861802672185d891c86159a7b2185ff96c864a7e6b218b4092c863d027321863094c8612c2632186b090c8616c27d218bb09748613e26d2184c3934862f0e) (ReplayFast.packedGroup 6 0x73c9854d94f26112a63c9863587f6a87931fab3ee4c7eec3e995dc98fa69b726119a4dc985849d72617e255c984c487ac2cb9317ff22e4c7ffcf39352c92ce4c349cd393171724e4c2e7ce3930c3528e4ca6a4959161c9856690726120e7ec9858397b2613566ec98bd593b262df676c98b3d95b265bd21f7cb364c5de466c146c986a882e02f5930b13051156b26186a6ac9988092b266bd272c9995082462a5931fff3164d332485930bc73e64c28d4b99320b53664c218412314cc986009d326176254c9a06499326146a44c9905a9e3265fa658c9860c9a3262f5648c9a7a48e462e1931f0d2864c78f4c19339530466503263ffe7f49840b97d262c6a5ed0b7a4c350c48114f498f489dd26132257498b7585ac2ce931eab23a4c226c50c97b49848396d26160e6b4984d592d262f56734985d59f522a693222931a4c2c1c869317ab05d55f52644527e48aea4c201cda93160726a4c781cea9309ab2aa4c7eacca930c6b22a4c7aacf2930c9b2ca4c27acd293222924a4c7ac4e293414904d8545261446614984a19bb428293387506005f92618025e4985759b9262e363474a724c5a0c3d45764985089c1c2ac9309c53324c86648c9316c33d24c7ae41a495a4985c2879c2d4932c770f51529262c6a4888b924c2714a49321993124c3494849309b90b615f12610025c4986669b12618524c4985149d126120254498bd4820b2c8931e6d04165112610027849866696126135268498f5492126105a70498b1482402a09316353024c27d49111404996b89fe2619a20b30afc4c234cdf130d7305f453e2643320dc2bbc4c3334af130c2b33c4c78ac8f131e533dc4c234cb7130a4b35c4c35cc617d4b8986669ce263c4653898b3998e261ae643898f299f62611a65d8985259b6261a564d898f159d626105a558990cc996263d4645898ffe82f0af3130bc32cc4c5cac433169898bd982a22931317e938c4c8f2c1671518990f683492c3130acd20c4c5974fd13179d06d657a2651026e8985ec93a2618f676898b3d95a26135666898bd591a2616b67a8986dd96a262fd66a89858392a269be272898fa694a26119a6289900e90a26bbe20c64be44c26ac1bd55c8986d89b226138a4c89af209d226f28254898f38992262ea644898bc89e226170a588985709a22617661608a444c2714e11309232844c7ffcc11355f12044c5a74fe1308dd2f84c8104de13175d2784c25dcee130c7b2b84c59ecce13165f2384c7b64f61309ab2d84c5eacd61316f92584c2d6ce6130dbb2984c5becc61317eb2184c2c1cfa136fd12e84d37c4da131f4d2684c2334ea131e8d2a84c8074ca13090d2284d77c4f2130c652c84d5024d2131f632484c284ce2131f132884c5e34c213177d2084c7a7cfc131fdd2f04c5a7cdc130b752704c2714ec131e232b04c7ffccc131ff92304c77e4f41308cf2d04c7f3cd4131e032504c5e0ce41309c32904c30acc4130a2b2104c794cf8130d532e04c34acd8130cab2604c7a8ce813219919f655026138a64098f1191026124678098fff9602611c668098bf192026191a70098bbe940266a8260098b4f90026167a7ff18fc697fc63d3e6ff185ba93fc63ff277f18efc95fc6119e67f18fe791fc63c067bf18bc196fc613866bf1861592fc63ca673f1869594fc6155663f18f5190fc643327df186a28344abbe30bb136f8c907412454df184a49d7c616923540aaf8de7c4cbe30d7922f8c5d24bda179f1b5b8967c6138a69f18fff927c6129271f185a4947c61b4a61f18bd2907c66a827ef186f597bc62fd66ef1840d93bc6135676f18bd595bc618d666f18b8d91bc613b67af18b7d96bc6100e6af185d592bc62cf672f18f8394bc63efa62f1847e90bc6b4627cf18566973c612466cf18fff933c6bee274f186d6953c619da64f1851e913c611da78f1844a963c6181e68f18fb1923c62c4670f19950943c61b7a60f18b2f903c612ee7f71b1208363abee30acd37b8c7ffc9ee30c2d3bb8dc744aee36c7133b8c9f4c8ee30d8f3db8c25dcb6e357d10b2f5adc6bda24b7184d29cdc62e4a537197e998dc6416a43718bd59f5c617565d718fb59b5c619d64d718b759d5c63db6557185ed995c62cf64571b4b8981c2f2e309ab2cb8c36ec119969718600925c6176271718566945c63bf26171a938905c6163a7e718ff2979c6182a6e718fbe939c6170276718afd959c62f4266718fd5919c6112a7a718fdd969c619826a718fa6929c61562727184c4824c2a4e30c013138c345484e31f153e38c2d04b8e309a105c05b1c618024c7185669d1c665425471844a991c63e2a4471864e9e1c6182a5871850c9a1c615820b80a438c3054170170718f29941c615e60958b038c2ec480e30acd3fd8c36b4bf630bad37d8d6ac49f6308e33bd8c28f4af6308fd33d8c5bec8f6315fb3dd8c26acb7631fab35d8c37ac97631fbb39d8c7d34a76308cd31d8c3234876335413ed8c2624bb63463136d8d16c49b631f213ad8d6cc4ab630ae51c44596c616a20ab0a2d8c7ffcf3630c052cd8c25dcd3631fff24d8c303ce36309c528d8c2ffcc3631fff20d8c5814fd631ff92f58c597cdd6308cf2758de504ed631e852b58c5f24cd6317532358d32c4f5631ecb041e56ac6138a6ab1856692ac63ffe72b1b59894ac611fa62b1860790ac63fba7cb18676972c62db26cb1ad989e2c2996379413a58d8904a96317533258c5dcc89630cf313cd5e2c63ffe58b186029a2c612ee48b18b029c2c63ff250b18b2f982c6119e40b1af209fcc6f2825f3194cf9bcc62ea64f318bb99dcc619e65731848599cc62e56473190cc88fb2f6632199069256cc63e420894b598c300496630bb13998c248ca66316fb3198c57ec866309ab3e98c7eacba63096b3698c37ac9a63169b3a98c366caa6309073298c7eec8a631f633c98c7d34b26308cd3498c7c4c9263178d3898c2134a2630a4d3098cd504826309093f18d18c4bc636a313718c7c849c631df93b18c2ac4ac631f153318c2c841261463184e29e8c63ffe)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd2d216cc2cb4f9b3172d2e6cc7cb4d9b30ded266cd6564e9b30bf52a6cc2834c9b3160d226cc289cf1b31e272c6cc785cd1b30d17246cc28dce1b31eaf286cc27bcc1b31f3f206cc2afcfeb317bf2facc367cdeb30a3527acc5d34eeb30dbb2bacc5eecceb31fbb23acc26acf6b317ab2dacc7eacd6b31eab25acc226ce6b30bdb29acc57ecc6b371d121acc7e3cfab376a92eacc783cdab309f526acc82eceab30c7f2aacde564cab34de922acd1ea43eed79598f90901a2b2b317ff34acc7ffc92b374e938acc35d4a2b309f530acc29fc82b3097f3f2cc249cbcb30d27372cc2c5c9cb317173b2cc24dcacb30daf332cc5fbc8cb3173f3d2cc2e7cb4b377a9352cde66494b35f99392cc77d4a4b317ff312cc2dfc84b309c53e2cc5ffcb8b30c35362ccd7a498b37c993a2cd57a4a8b308f7322cc5be488b37c693c2cc7df4b0b316fb342cc26ac90b3169b382cc366ca0b316f5302cc30fc80b316df3fcccacfcbad15f9984e29be662ffe4f998f1e9de66108a5799848799e66159e4799861a9ee666bd25b99847e9ae662df64b9984d59ce663d56539986f598e662d36439986cd9f666abd25d99847b9b66611f24d998efa9d66616fe5599be3499666bc82459994cf939a2f3330c352ccccd7a4d33317ff24ccc77d4e3330b7f28ccd0664c3334e99047b50666138a7e998b7c97a6619426e998450912629d3329a92af45da662e720cb0ab4cc5b642c1d66998b688b0028d3308013d4cc292cb5330d4b354cc794c95330ad3394cc24cca5330cd3314cc2cc4853316d104805f26612465c998f559b26617564c9984d59d2662f5654998b7d99266160e2028a24cc2004f13309012c4cc594cd1330b53244cc334ce1331e53284cc5d4cc1330ad3204cc582cfe330c2b2f8cc2accde33172b278cc352cee33299f2b8cc2714ce330ccd238cc788cf6333af92d8cc8664d633082d258cc2f0ce6330dc3298cc3494c6331ffd218cc244c3d457d198b3685fa2ba3315f505db5b466138a4d1984929d466533e551986e199466116645198f29830aaf2331ea92c8cc3384d2330901248ccb004e2330cd3288cc794cc2330ad3208cc59ccfc330d4b2f0ccebe483816e1985d893866159a7619849195866e3a266198f5e918662df67a1984d59686612d66a198b4d928661b367219848394866190e62198b8c908663ec67c19846c97066d8626c198bac9306617127419844e82a4aa8330b8b320cc354c1a6544198fb29e0662e1a1734ac0cc794cd0331753240cc594ce03308b3280cc2dccc0330af3200cc20ccffd30d19337457fa680926fe9b0e893fa6126677e9866895fa61b1a67e985a291fa63ca66988bdf4c7aa412015be984999afa63e664be98f299cfa615a653e9852598fa61a5643e984959f7a675f24f88aef4c5f2499616de98f8482fc29bd3746904e25d7a63f1a0bf0aaf4c3004cbd30acd22f4dc724f3d32f412cf4cca84d3d30d6924f4c5c74e3d30c9d28f4c2e04c3d31f7d20f4c2b04fdd309fb2f74c83942e296ee98f0c93ba62e3a1f7cbb74c7d0413c156e98bc69bd22cdd308012374c36c4f5d309c52d74c2844d5d316592574c5c44e5d31e592974c7aa4c5d30b451e5450ba6189a0bf0be74c248cb9d31f633674c213499d30c4312045d3a6eed27b68aa74d8904128d64e985509af8289d31e593c74c5d4c3de558e984919a3a62d7a48e98fbe9c3a62df650e98afd983a6135640e98fd59fda6120e5f698fdd9bda63ec64f69842687d32eed34da92fa455da6a3525028b3b4c28d48ed320810fbe5eda62ffe5b698fff9ada61a4e4b698b8b9cda6173e5369aa3498da613f643698bd59f5a6186a4190aeb4c2714dad317ff26b4c243cead317192ab4de504cad3624122b4c5d4cf2d3084f2cb4c242cd2d3172b24b4c2364e2d3175928b4c8664c2d30de120b4c2da4fcd30d252f34c93c4dcd309450617539a6176276698bff959a6188a66698487919a62e327a6985f8969a6f2826a69b120929a63e1272698ba9949a6109e62699278909a61bc208d8be34c5ffcb8d31ebd3634c213c98d3624104875d1a62df26240aa34c248cc8d30c352234d0644f0d308fd2c34c7df4d0d317ab2434c7f8ce0d30abd2834c2c1c3ec5606986d58301a80d30c353fd4c3004bf53089537d4c7c549f530ce524385dea6138a57a98bff99ea62db2090ea3d4cca84f75368a917a056ea63c8a0d24b5d4c248c975316bd39d4c7df4a753382131d4c7b54875316fb3ed4c213455e15da98bd39b6a6611620baa6d4c3004eb530bb12ad4c7ffccb531e9122d4c2644f35308172cd4c5e5cd3530a3524d4cbf4ce35317ab2ba4546a63ffe61a9af54906a614be5f48bf54d9b2413895ea9851a9baa6e1924ea9a354893daed5309c52b54c2b64cd5316d90efb51aa6159a7aa9849196aa6165a6aa9843192aa684525328b954cc064a55309ab3154c7aac85530deb3e54c23ecb95322193654c7864995368a93a54c2f6ca95317ab3254c5eec895309fb3c54c7df4b15340a9047e5a2a6180248a98f8a9c2a6112a50a98b90982a619ca0b80a054c3004fe530bb12f94c7d34de5308cd2794c2c24ee530d952b94c2fc4ce5308952394c3134f6530bdb2d94c5ef4d65317ab2594c29a4e65334291e0654ca6ec5263298fbe90ca618027d2985d8974a65cea6d299886934a63e9a75298fc2954a62e7265298594914a6136279298575964a63dd6692984d5924a63f5671298f55944a61bd66129847d904a619367e2985c0978a617e26e298f0c938a614d220e6bb14c2ec4ac5316fb3314c27ec8c5315fb3d14c26acb45317ab3514c7eac94530deb3914c5baca4531fbb2ee4588a62db2088ea114c2ec4f8532e752e14cc434d85322292614c7d34e8531f852a14c5ce4c8531eab2214c2eacf05309ab2c14c5eacd0530aeb2414c5face0532c650b58540a62ffe60298fff900a6cb927fc986d397f262f2e6fc986bf93f2614be77c9851a95f265cea67c99a3b91f2610c27bc9846696f2611fa6bc9848c92f261b2a) (ReplayFast.packedGroup 6 0x434597e99f5162f565d458b3d9b5161b5a4d458b1e9d516e1d208fcaaa2c30148be1654584ed9151617b6794584d5965162f56694586f592516ccf22fd2b8a2c3004a28b0acd30a2c5b24828b1f873f22d7a145f915e45859296b62dc8b1f212722da914ec8b0a652b22c7b1ccc8b0be72322c275cf48b5ef92d22c27d49df16a4586009291617627245b422949163d22624584c89091613ea5c44be22c5e0c3d855c458ba491112d88b0acd2622c3274e88b171d2a22c7c54c88b5bb90fbe511165fa678458bd5961162dd60ab0b422c3004908b0bb13822c2714a08b09f53022d0614808b0d793fc2de614bf0b168137c2c7a049f0b09613bc2c5d84af0b35e933c2c94a48f0b17493dc2cbf4cb70b64e935c2c5eac970b0c4739c2c5baca70b5da931c2c2464870b1e193ec2c8e34bb0b09b136c2c7de49b0b32f53ac2c5ce4ab0b0b4732c2c5ca48b0b096935dc5e616bd0a5985b6fc9a6162e924985a8c29c6161542363ea8c2d3be4c30b44f9052b50616dbf27e85a74293012bd0b171b3742d55e441694e8586009da16176256858b4099a1612c246858bb09ea16118e5a858b139aa16134e4a859af49ca16ea8252858fe398a16b10a428586239f216990a5c858bd59b2162e922fd2a642c2b34e90b0bdb2a42c59ecc90b1f152242c36b4f10b0c9d164856216138a68858f6c9221615427085903b942162ca6608585a99021619a67f058ba497c163ca66f058ba993c1615a67705ab9095c1617e667058b0591c1618567b05855996c162e566b0586a592c162c0a73058ffc94c163bf2630594cf90c162c8e7d058bd3974161a8e6d0585a39341675f275058f01954163d0a65058be491416ac921e38bc82db7e4b20b4c053482c231c920b16273882c269ca20b51f93082c7f1c820b0aa13f02c81dcbc0b16533702c2d4c9c0b0cd33b02c5d24ac0b1e533302c5d4c8c0b0ad33d02d5c84b40b0c2b3502c5cac940b0d4b3902c5814a40b1ff93102c5e9c840b0d473e02c8664b80b3af93602c780c17854c0584e29d016fdf25405856b990162c6e440584db9e016a3f258058f6c9a01615424805903b9c0162ca6500585a9980162e9240059b1f9ffe63ca65ff98ba99bfe641024ff98b029dfe63ff257f98fb999fe62c1647f985599efe62ee65bf98b959afe611fa4bf98bdb9cfe616ae53f994cf98fe63fba43f98f2b9f7e643325df98f4294622dbf30c0126fcc2b34ebf316652afcc271ccbf3089522fcc276cf3f30bdb2cfcc26acd3f317ab24fcc37ace3f366791c95547e6b5f261f98623907e614ae7ef9a77c97be63d4a6ef986d2965e29df370c93b7ccbf4cadf343d9337cc5eac8df37c993d7cc2f6cff515af986989abe62e924af9860295c82e5f30923297cc5becc5f30807217cdeb243ef97cf98566973e63c366cf9848d933e6135674f986d5953e618f664f98f7d95b2289f30c013c7cc2b34b1f316c9347cc7b24143148f98ba48c0b2e1f30bc3287cc3334c1f31e23207cc200cfef30a032fbcd392410596f7986d893de6199a77798f1195de617fe67798f6191de617867b798bf696de612266b7985ce92de63d467379863694de63dc66379ab3c90de6138a7d798692975e6128a6d798fec935e63c720d4ebabcc21441a71557984d5995e61bd66678a2bcc2584f2f317611294565e6ccf26979aa3c969e292f31e3d38bcc7c344b515179a0bc8248ac2f30d55054a505e62df67e798afd979e613566e798fd5939e6120e7679846d8e2a2acf30d0d0f38599e61762467984a49e9e616920bf0ad3cc2b34d4f30923253cc37ace4f3081b293cc26acc4f30c6b213cc5becf8f31f072e3cc7df4d8f308fd263cc58f4e8f31e3d184c551e612466479863d911e62cf6787984d5961e62f56687985ad921e62df670798583941e63efa6079847e901e63c7a7fb98fb197ee611266fb98f8993ee618ca77b984a48c542af73163d33dcd56e48f7308e53ddcdfba411f95bb99072827ead7730acd25dcc248ce77361c929dcc36b4c7731f6321dcc31ecfb7309ab2edcc2d6cdb7316fb26dcc3194eb7308930fbe556e6180265b997a0916e6b59279b98f94966e62e420b80b4dcc2b3493730aeb38dcc5baca37309ab30dcc5eac83730c7b3f5cc27ec8db15eb98fd585f6add7308e5068a53ae63ffe76b9a15c95ae6a57266b9a55c91ae6bda27ab9851a96ae6133e6ab9862f91f6295730cfd395cc2efca97152b986f798ae62e3e54b8a15cc7ffcf9730d2f2e5cc7cbcd97317af265cc59bce9730a3521ec552e6180264b98566912e63ffe78b9a79c962e62cca68b98f32922e63ede70b98b0f942e63e3e60b9851a902e65fa67f398bd597ce617b60d14b79cca3dc12454f398b1a9dce6bda25739856699ce6124647398fff9ece62bfa5b398b319ace614be4b39b5ec9cce6cc725339860098ce6176243398eff9f4e64a265d3999a99b4e645e24d3984039d4e6140e55398b03994e6bfb24539847e9e4e6135659398bd59a4e63f56493986f59c4e615b651398bdd984e62fb6413984669f8e616125e3986ca9b8e617e24e39868a9d8e6112a56398fc69ff42cc730db1231cc2ec4f47309c52d1cc5be4d4733c3f251cc23f4e4731fdd291cc223cc4735e41211cde504f8734de92e1cd32c4d8731753261cc5f24e87317732a1cc33ccc87309cf221cc2c64f0731f852c1cc2664d0730ae1241cc79c4e0731f09281cc2fc4c07317eb201cc5eac5fbd7fd98fba85f7abfb3080737ecc281c9fb309ab3becc5eacafb30deb33ecc5eec97b147d98fff9ef663f3e5bd9852f94122d7b3576904fb52f66176273d9846694f663e9a63d9858490ba287b30acd3eecc8204bbb33581236c5b76617624dd985669d766124655d98bff997663ffe45d985069e7662c1a59d98f1b9a76617de49d98f9f9c7662d7e51d98fdf987661b3e41d9851a9fb662e9a5ed986dd9bb663f764ed984d59db663f5656d9863d99b662bf646d986d69eb662c7a08fcad6cc2ec4d5b30acd256cc248ce5b317ff296cc7ffcc5b3))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3581262ac5eace8ab17eb333c55156199a645586c1911561b6a78558b68961563d6a6855960092156183a70558fc89415617d260558b98901561ae67f95846985ccabf2b080137cac33349f2b09333bcac59ccaf2b0b3133cac5cc48f2b0be93dcac7e44b72b081d35cac3074972b17a939cac2404a72b095331cac354c872b1e333ecac7e2cbb2b1eb50be85b65610024d9585259d6561a9655958f299965615a6459584999e6562ce6599586699a656166249958b989c6561b2251958fc8986568d32419584809fa56107e5e9586e09ba5615a24e9585f49da563dd25695841799a562d3a469585e49ea5613f25a95847a9aa568b4a4a958bd29ca562d4a52959c9598a56157242958bd58316af92b1fff2e4ada254d92b099d264acebe4e92b0a4b2a4ac794cc92b0933224ac342cf12b0d8b2c4ad5f942e616895a28a92256105e7095bf8a942561706609585d490256ff4a6b64bf8ada394be2b6b65378adec549e2b1e533b8ac24ccae2b1673338ac2cc48e2b0db905f45ec56199a5b158b299ac5614964b1584169cc5689ca53158f3998c561ae6431586a99f45611a65d1585c59b4562e664d15845a9d456166255158fc89945615a22c00a28ac5ae4f22b6a152c8ad7794d22b17e9248ac59cce22b1e73288ac35ccc22b1e53208ac354cfc2b08d32f0ac5f2cdc2b0b8b270ac5cccec2b1e2b2b0ac22d4cc2b0b31230adad94f42b1f912d0ad9a6410856a158666928562d9a7215ba0a948563ca662158bc590856b02a7c1586c1970563d6a6c15b5b293056183a7fa4ba0ac3334a82b1673320ac30ac882b0be93c0ac2074d6c9581586669a0563ffe48158b199c056f7ca5015b5b298056103a401585f49ff963ce65fe586a99bf9616164fe585c59df96116a57e58b9a99f963f221f64a3f2c27d48b497be58f1596f9612566be5846992f9615a673e586b994f963e6663e585f490f9616627de58bd485f42bbcb0ccd36f2ddb949bcb51e53af2c20b4abcb1e6d32f2c5cd48bcb0d8b3cf2c2e2cb3cb1e5334f2c354c93cb17cb38f2c28ac9dc951e58525987962c9641e58f299fb961aa65ee586159bb963f964ee584219ad92edcb0ccd2b72dcb94cdcb082d2372c292cf5cb46992d72c794cd5cb1f912572c24cc2e6172e5866694b963cda62e58b1490b962e6a7ce586c59739617166ce58f29933961aa674e59600953961a6664e58b6882cc289cb576504005e396199a58e58fd69f462d1cb08012472c3334e1cb0c2b2872c78acc1cb1e532072c234cfecb16532fb2c292cdecb0d7327b2c20b4eecb3af92bb2c2fa4cecb17e923b2c36a4e0917b658f0196d96a6ca6b658f6192d9613867365917c8ebe2a6cb0ccd31b2c30ac86cb1e2b3eb2c794cbacb08d336b2c292c9acb0d733ab2c20b4aacb3af931d2595962ffe45658fff9e5962f2259658fc891062d2cb093324b2c7ccce2cb5be928b2c794cc2cb0ad320b2c292cfccb0d2b2f32c24acdccb3af92732c8664e1f17665b8e895996118a6665ad32919962bf67a658b4294992b4cb71d13532c231494cb15fb3932d6b64a4cb1fab3132c236c18c94265bf549f1963da25c658bc198192d8cb09c52632c788ce8cb2d772a32c3494c8cb0d192232c3614d491786584f287f02b0cb70f906e15a19617d248658bf49c1963d5250658fe482402c0cb09332032ccd042f717fa5afc4878aabf4b1e033e225be961b7a4fa5863d9de96705a1f7cabd2c2acccf4b299f127851e96159a7ba5848396e96160e6ba584d592e962f5673a58b7d94e962cf646d8b1d2c28a42fd143a586009f6963dc25da5852a9b69619821708a6d2c3004eb4b0acd2ad2c5994cb4b096524bc51696958a79a5b8d2966962e9270c8b4d2c3004934b457905d85c696138a51a5bee2986961b4a41a58b929fa965fa65ea58bd59ba963db64ea585ed9da962cf656a58bfd99a96140e46a5a3129ea96de4a5aa58f6c9aa96e14a4aa5be529ca96ab8a52a584eb98a962c6e42a584db97492f94b0acd2e52c7cb4d94b58e92652da294e94b44a52a52c589cc94b09a73f9251296c64a78a5848b96296172e4224b452c7b1c914b0be731925c296118e50a58f739829615ae40a5b19290ae2fe4b5d252f92d63a4ce496f258f3393c96188e7725852b95c96c64a43d8b392c27148e4b0acd3d92c7b64b64b5d253592c7cb4964b53253992c581480495325a11298c96ced2432590409f496944a08fcae92c3004da4b0acd2692c248cea4b55c52a92c7e1cca4b0a672292c3204f24b092d2c92d9da4d24b20812492c23f4e24b230f2892c795cc24b0dbb2092c26acfc4b09072f12c7d8cdc4b0b132712c36f4ec4b0d572b12d37a4cc4b44250bdb5189618027a258566968962cca6a258f3283452944b0acd3912c248ca44b0b1d3112c2af49049422586009f0961b025c25b2e29b0961ace4c25b70c9d0962ece5425a6f4990962c0a0856a212c2014d04978258566960961a3a6825864187f0a904b0d153812c7d8ca04b0d953012de5c4120d402586009ff1617625fc584e29bf1612c24fc586b09df1616c257c58bb099f16118e47c58f639ef162c4e5bc584d39af16188e4bc58bd39cf16de8253c58b2398f163db243c58b7c953a2fb8b17493bb45771618026dc585d89371612c275c58bb087e52ab8b5c8532e2c30048b8b0acd3ce2c248cb38b1edb34e2c2f6c938b167b38e2c36b4a38b163d30e2c2394838b6eb93f62c23f4bd8b08953762c58849d8b16fb3b62c57ecad8b09ab3362c7eac8d8b09073d62c7eecb58b1f633562c5d24f1894ac586009cb16176252c5aaa298b163d2242c584c89f3162e925cc58602926a2d98b09232662c31ece98b167b2a62c26acc98b17ab2262dcbe4a0d178c5a9a2963163e9a68c58bc685852918b09233862d3d14a18b1f633062c241c818b0b073fa2c26acbe8b17ab37a2c5bec41754f45855e9dd1618865b44aba2c2b34ce8b0aed23a2dbae4f68b617905ca56d163efa6b45bf688288a968b09bd39a2c21347a415345856698d161246) (ReplayFast.packedGroup 6 0x9232fc6c5ffcdf1b09fb27c6c2c1cef1b1f632bc6c243ccf1b1e3d23c6d37a4f71b08fd2dc6c3764109d6b8d856692e3617fe738d865694e36155a638d845390e36152e7d8d8fbf9763642266d8d85179363613f6758d8ba49563613ea658d8efc916362f564190bcc6c36c4b31b09c534c6c3334931b1e2338c6c5ffca31b1fff30c6da834831b4c8d3f46c280cbd1b08033746c20b49d1b0a4b3b46c792cad1b1e533346c5d4c8d1b160b3d46c312cb51b0c2b3546c2acc951b172b3946c5c34a51b299f3146c8664851b1ea33e46c2824b91b0dc33646c244c1a494c8d84e29d236d11a548d86b9992369712448d84699e2363d26588d8f1582f0ad11b08012446c36c4e11b0ccd2846c2fa4c11b17e92046de434fe1b1e532f86c594cde1b08b32786c29ccee1b0a4b2b86c34acce1b6e352386ca67cf61b082d2d86d1124d61b7c492586c8664e61b1e6d2986c58a4c61b08692186c2f0cfa1b0dc12e86c28acda1b0b312686c354cea1b0a332a86c2e2cca1b0cb52286c20242ca1790d8400964361b62690d84e2924362ffe710d8fff944362fa6610d86259043618567e0d85e197836124a6e0d90cc938361326760d8b95958362e1a660d8ba99183618127a0d99249683613821710b506c2714941b0ccd3906d6034a41b59753106c8664841b1e933e06c34acb81b172b3606d2e24981b1e533a06c5d4ca81b17e93206c362c881b1e4b3c06d91242e69580d84009a036138a480d86669c0363c46500d8501980363c06400d84019ffd6105a5ff585259bfd63c964ff586a59dfd63ca657f58ba999fd615a647f58be99efd618e65bf58b399afd62c164bf586c59cfd6185653f5855998fd62e5643f586699f7d617d25df58bf49b7d6533e4df590cc9d7d63d4655f5a59a997d61b8645f584899e7d6140259f584e09a7d61a4a49f586949c7d619321710a8fac2004c3eb0db120fac2714fdeb0ccd2f7ac788cddeb0bff277ac5ffcedeb1fff2b7ac2fd4cdeb17f5237ac7fd4f5eb080d2d7ac3034d5eb0c27257ac589ce5eb0917297ac58dcc5eb09af217ac37bcf9eb173f2e7ac22fcd9eb0cbf267ac7afce9eb0dbf2a7ac2efcc9eb1fb1227ac31c4f1eb1f232c7ac267cd1eb0a53247ac28d4e1eb6cd5287ac5d24c1eb4675207ad80d4feeb4a752fbad0cd4deeb092527bad65d4eeeb0a032bbac20b4ceeb0a4b23bac592cf6eb0d4b2dbac794cd6eb0d5325bac2b4ce6eb167329bac362cc6eb0c2b21bac7e2cfaeb1fcb2ebac334cdaeb0be926bac5fa4eaeb0dc32abad2cd4caeb084322bac3704f2eb17c104da565d6199a697585e1925d6185671758515945d63c5661758f29905d61aa67e758469979d614966e7585c5939d61ae676758416959d62e6a66758f3685fa28ceb169d3d3ac27d4b4eb302d353ac26944a7d4a7584e29c9d6199a5275b01a989d6866a427584179f1d63bf25c75bdda9b1d62ce64c758f399d1d61ae654758f29991d61aa6447584699e1d613e6587585259a1d6146648758bf99c1d6171650758f15981d63fb2407584169fed614065fb58b9a9bed6116a4fb585e19ded63cda57b58bb299ed62ca247b58612878e2f76b08012ddac3334d76b0be925dac5fa4e76b61b529dac794cc76b165321dac29ccfb6b178b2edac292cdb6b17cb26dac20b4eb6b44492adac280ccb6b1e6d22dac21a4f36b17352cdac3704d36b17c124dac2e2ce36b09b528dac354ce3c961b58400906d63ffe7eb585e997ad62fa66eb5861993ad61b1676b5a95a95ad62e6a66b5845a91ad614827ab5b09a96ad62ca26ab584e092ad62f9272b58b7085c42a56b0801315ac3334856b0bff3e5ac280cb96b082d365ac592c996b0d4b3a5ac354ca96b0ad3325ac222c896b1f8b3c5ac372cb16b0cd3345ad2cd4916b16c1385ac7aa4a16b0dc1305ac5f04816b09c13f9ac32f4be6b09b5379ac25549e6b083f3b9ac27d4ae6b1e5f339ac78c48e6b392b3d9ac2e34b66b17ab359ac5bac61114b3584009ccd6c26a5335848098cd610821f34a19ac2004fa6b68e52e9ad98d4da6b0be9269ac5fa4ea6b0da92a9adb8d4ca6b1e53229ac30ccf26b0d8b2c9ad84d4d26b1735249ac7cd4e26b1e03289ac21042ca161358400904d6199a7e358520978d63cda3d18b71ac33349c6b16533b1ac292cac6b44e50416598d6199a463585669e8d62ce65a358f399a8d63ca64a3586a99c8d61496523585c5988d6105a423585d69f0d614065c358b9a9b0d6d6ca4c3585b29d0d62f065435841f990d613ea44359c959e0d66b0258358bd59a0d61b5a483590209c0d617b650358ff283452c06b7bd5201ac35ccffab08d32feac78acdfab67d527eac2e0cefab76d52beac780cd6c967d5841791f563bf243d4bdeac2fa4b7ab09a935eac5e3c97ab0dd939eac27d4a7ab358131eac81048b4943d584009f7562ce65dd58f299b7562c664dd58bc59d756d3aa55d5841f997561b0645d586da9e7563d6a59d585e082f42d3ab0c0124eac2bd4e3ab1e3128eace4acc3ab17ab20eac2eacfdab16eb2f6ac5ac4ddab1eb1276ac2504b8e176d584e295b56170666d585d491b5617d27ad58b3996b561ae66ad58f2992b5611a672d584f994b56101662d58f1590b562fb27cd586e1973562f8a0bb8b66ac271499ab0ccd3a6ac5924a9ab7c95326ac5ff489ab0a033c6ac780cb1ab0ccf346adb65491ab082d386acebe4a1ab4755306ac2ea481ab0be93faac59ccbeab0d7337aac794c9eab08d33baacefc4aeab173333aac7e442e61475584009ed56bf2a5b558f299ad562c664b558f859cd562f165355aa2a98d56107e4355acaa9f55617d25d558bf49b5562f524d5596009d5562fa255558fc8995561482455585989e556a8321f34acaac2004d2ab0bff24aac5ffce2ab1fff28aac25ccc2ab0d7320aac5d4cfcab08d32f2ac20ccdcab168b272ac5cccecab0b312b2ac5f44ccab1ec1232ac2f04f4ab1f112d2ac3754d4ab0955252ac23d4e4ab173d292ac5e3cc4ab0dd9212ad1694f8ab20412e2ac59ecd8ab)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x559d8400996761b62459d84e29e676e93a599d84d59a6762e36499d85ad9c6762df6519d86329867611fa419d8fbe9fa762d0a5e9d84479ba763fba4e9d86929da768882569d84a799a761632469d85de9ea762d325a9d84cc9aa763ebe4a9d85e49ca7615c2529d867098a761832429d8f389f27612025c9d85549b27619a24c9d86449e192e93b0db12a4ec2714c93b169b224ec366cf13b1ebb2c4ed7474d13b1e71244ec7c24e13b0cd1284ec223cc13b1719204ed1104fe3b094f2f8edac74de3b1f5f278ec2534ee3b0d8d2b8ec3044ce3b3ca1238ec2a24f63b0c692d8ec25143c5d6b1d85ff92c762ffe731d8fff94c762caa631d85de90c761baa7d1daad082362ba3b1791368ec223c9a3b09c53a8ec3334aa3b0bff328ec7ffc8a3b44413c8ec2b84b23b0b85348ec2c64923b0a99388ec5824a23b0999308ec3434823b0a6d041e5f87617625e1d84e29b876a9da4e1d8f7c9d876c03a561d84fb99876883a461d8fa69e876119a5a1d84469a876f83a4a1d85f89c8762f12521db9d69887616b6421dac0e87d6af83b0deb2e0ec5facd83b09ab260ec5eace83b171b2a0ec276cc83b0bab23d4510761b76781d8bdd960761356681d8bd5920763d56701d844d9407617b647a8b00ec23a48fd9401d85d89ffb62df65fed8afd9bfb613564fed8fd59dfb61bd657ed846d99fb63f7647aca3f6c2ec4f7db088f2df6d37a4d7db094f25f6ddbb4e7db08cd29f6c36ecc7db0bbb21f6c7eecfbdb087b2ef6c26acdbdb0dab26f6c7eacebdb0c6b2af6c37accbdb0c1b22f6c246cf3db085b2cf6c57ecd3db0cdb24f6c23f4e3db72ad28f6c273cc3db73ad20f6c2c94fddb0ac52f76c22e4dddb0bf12776cfa84115176ed85d895bb6121a66ed844691bb62fbe7aed8fba96bb6b9126aedb4b292bb63e1272ed859894bb617e262ed8ba890bb611a27ced85f5973b63c5e6ced86d5933b6118a74ed8b2d879e2a9db0bb13276c77fc89db53393c76c944cb1db22f13476c201c91db0a073876c26aca1db17ab3076c37ac81db1f5b3fb6c5eecbedb0c6537b6c23349edb1789193e5ddb61762576d84e299db62f4a476d84d29edb617b25b6d86ec9adb613ee4b6d84a79cdb6111e536d857c98db69bd2436d8eff9f5b63dea5d6d91789b5b610464d6d84039d5b6140e556d84d5995b62f56456d86f59e5b62f76596d84669a5b6111a496d8bef9c5b617e2516d8f84985b63f1a416d86269f9b61a7e5e6db4e887d7adcdb0acd2736c248cecdb0bff2b36c7ffcccdb42ad2336c5ab4f4db1ead2d36c798cd4db09632536c369ce4db17972936c59bcc4db0bbf2136c2cb4f8db09ff2e36c297cd8db17492636c27d4e8db7fad2a36c2694c8db0bd92236c3764f0db09f72c36c253cd0db088f2436d37a4e0db25132836ccf6cc0db16072036d7ae49a217fad85d897eb6c75a6fada0c893eb62f5677ad8bf595eb63eb667ad8bdd91eb63e9a7bad846696eb6111a6bad85f892eb62f1273ad863294eb62d0a4eb8b1d6c3004875b0d793ed6c3014bb5b160536d6c7fe49b5b09f73ad6c77fcab5b09cf32d6dcab48b5b08fd3cd6c5becb35b1efb34d6c27ec935b15fb38d6c26aca35b0dab30d6c5eac835b1fab3f56c7aacbd5b176b3756c5bac9d5b0bdb3b56c7eecad5b52713356cf2b48d5b08cd3d56c2e04b55b088d3556c2684955b0b2132d85cab6138a52ad8fee98ab6d65a088ea156c2714f95b0bff2e56c7ffcd95b692d2656c7814e95b0cc72a56c279cc95b16d72256c5cbcf15b08af2c56c26bcd15b0a6f2456c5d24e15b09f52856d6b44c15b1ff92056c35e4fe5b09a52f96c3014de5b16052796c2d3cee5b0a772b96c2dbcce5b4b2d2396c23f4f65b17f72d96c7f74d65b1e852ef452cb61802732d856694cb62df6632d84fd90cb613567d2d8bd5974b63d566d2d8475934b618f6752d8b75954b617b6652db4b8914b6795a792d86d6964b64ec60b80b496c2ffc925b1fff3896d68b4a25b08c73096c7b9c825b0ad73f16c34bcbc5b1f2f3716c7abc9c5b0c6f3b16c27d4ac5b48f93316c5d248899462d8bd297be2f45b0a9505ca568b618026a2d85d8928b61246722d85ff948b63ffe622d8ba4908b6b99a7c2da5e6970b63d226c2d84c8930b62de2742d840b950b63d2e642d84fa910b68b4a782d84d2960b617b2682d8b58920b63cce702d8575940b62dd6602d84f5900b6859a7fcd84d597f362f566fcd863593f3610ae77cd848395f362f7667cd8f0391f3614467bcd8fa696f36119a6bcd8b898f502979b0bff39e6c7ffca79b4dcd31e6c367c879b085f3ee6c2f1cbb9b0bd736e6c7dbcc0914dcd85d89d73617fe55cda2e69973613e2534ca2e6d0734f39b0bef2ce6c27d4d39b363f24e6c3014e39b160528e6c7ddcc39b42cd063f5073617fe7ecda36697b36a89a6ecd848f93b362dee76cd84fa95b36180a363eb366c2ffc959946cd85ff9eb36859a5acd84fa9ab36c89a4acd848f9cb362bfe52cd8b028d8fac59b1e3d10f950b36138a7ccd8b7c92332b99b0bff3666c7ffc999b0bf53a66c589ca99b09173266c37bc899b1ebf3c66c267cb19b784d3466c27d4c69948cd85d89c33617fe50cd8fff983368e9a40cd8b789fd36102e5f4d8f4b9bd3613ea4f4da2d29dd361bb2574d8bb399d36c4820d66a3a6c2ec4f69b0bff2da6c7ffcd69b434d25a6c27c4e69b0bc729a6d5134154d634d84d291692869b0bb13ea6c248cba9b0bff36a6d61349a9b6e4d3aa6c2834aa9b160d32a6c2fbc8a9b09bf3ca6c5d34b29b784d34a6c7eec929b09a538a6c783ca29b1fab30a6db764829b4de93f26c57ecbc9b71d10fc75b93618024e4d85669d93617fe564daa2699936156e464d848f9e93613ea5a4d9ac09a93672564a4d8bd59c9361756524d85ed98936a4e2424d9e569f13617025c4d84d09b136182a4c4d844a9d13611ca0dacaa26c27d4c89b45a52226c2694b5a1784d84fa8d0fab09b0bff3426c7ffc909b0d9f3826c217ca09b0bd73026c7dbca091404d867087a62ff1b) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd090fca56a0e2ffe6a838fb492a0e5e827283a634823daa5070c013141c248c85071f633e41c7934b9070a8d3641c2e54990743a53a41c2a54a9070b813241c9a84890717e50b8a5e20e1802588385d89a20e159a488384919c20e112650838fb19820e3c7a4083847e9fc0e2df65f038f7d9bc0e13f64f0384d59dc0e1b5657038bd599c0e3d56470386f59ec0e10765b03863d9ac0e18364b038f1d9cc0e17b6530385f898c0e1b5a430385469f40e874a5d0384729b40eed7a4d0385c09d40e152a550385aa9940e13421714a281d240cf2071e052c81c7abcd20717af23f25240edffa71038f379440e2f7e6103867f91f9282070acd3f01c2d6cbc074ed9046d5b80e3efa4e038afd9d80e3f565603846d9980e2e922328a301c2714f40716d90bfb5680e2d7a3520b501c240494071f510f385c80e2f221730a901c2b34c4070bbd2101c7df4f80716fb2e01c57ecd80709ab2601c7eace807169b2a01c366cc8070d3b2201c7eecf00717192c01dfff4d0070cd52401c5d34e00721212801c2294c0070c9d0bac5000e3dda0dacbffec2ef4bffb16110f6a5bff6cffa4ffd85fa9dff6135e57fd865f91f92cffb09c523fed0ff4f7fb16d92dfec2c3cd7fb0d3125fec5fdce7fb63fd29fec5d24eb7963fd85f791f9287fb75fd3efed27f4bbfb16d736fec78dc9bfb08b723f25d7f6138a55fd8b7c997f63df245fd8fbc9e7f619f259fdb5c69a7f64bd26e6ca4fec2714e3fb66fd28fec2124c3fb164920fed3bf4fdfb5dbd2f7ede134ddfb09f51a7653bf62e5e76fd85f795bf62c3e544cb37ec30048dfb0db13d7ec2714b5fb0acd357ec248c95fb4bbd397ec2994a5fb1665317ec259485fb172f3e7ec2fbcb9fb161f367ec7c0499fb4da53a7ed1694a9fb6e6d327ec35d489fb08f53c7ec5bbcb1fb0aef347ed012491fb0933387ec34cca1fb0b33307ec7ccc81fb1e533fbec354cbefb175337bec2b4c9efb08b33bbec2dccaefb09f333bec292c8efb0d2b3dbec23ccb6fb17f335bec32ac96fb083339bec24aca6fb219931beda9f486fb08fd3ebec7df4bafb080f36bec7f749afb44413abec2c64aafb098f32becc5048afb0dbd3cbec7d8cb2fb090734bec7c1c92fb09ab38bec31aca2fb163b30bec206c82fb4e7d3f3ec5c44bcfb0999373ec3044b4914e7d86d89d9f61762567d8fb0999f615c2467d91e49e9f63ce25a7d84469b7a2d4fb0ccd253ec788ce4fb0923293ec2c44c4fb16fb213ec7becf8fb09ab2e3ec36acd8fb0deb263ec241ce8fb166b2a3ec78ecc8fb6679223ec7d8cf0fb0a132c3ec7a8cd0fb0803243ec2f0ce0fb1ec3283ec5fb4c0fb1783203ec20b4ff7b1fd92fdec5f3cdf7b0c6d27dec5eb4ef7b51792bdedd5e4cf7b168523dec7d3cf77b1ee32ddec7e14d77b090d193452ef61a6273bdaede94ef6dcda63bd859790ef613de7dbdaf7c9e132bb7b092336dec2d8c9b7b61bd3adec27d46c7d55bd863d996f63cf645bd84d59e6f618d659bd8b8d9a6f613b649bd843591ea2e37b16fb28ded607413f561bd8491906f61ac67ebd85b197af642266ebdb33c93af6f91216fabb5ec58f4ad7b08e512d459af6138a46bd85669eaf612465abd85ff9aaf62d5a4abd8f569caf613fa52bd8afe98af617fa42bd8f319f2f612c65cbd86d39b2f62f2e4cbd8b379d2f6177e54bd8b16992f6165a44bd84319e2f613fe58bdbbb69a2f6d87a48bd8f529c2f61b4a50bdb33c982f61bd640bd8bf59fcf613565f3d8bd59bcf63c364f3d8b8d9dcf63f36573d8b7d99cf6100e473d85d59ecf611fa5b3d84119acf6111e4b3d8fee9ccf63bfe533d8f7c98cf6947a433d99509f4f66e425d3dbe0e9b4f612324d3d86ba9d4f611ea553d85e4994f61a7e453d8bef9e4f68092593d84999a4f61a66493d85999c4f63ca6513d86a9984f62ea6413d85b99f8f613e65e3d84799b8f688824e3d858c9d8f6129e563d8b4c998f618d2463d86e29e8f63d0a5a3d8f179a8f62fb24264a51ec3004e47b09f7291edcab4c47b09cf211ec32e4f87b08b92e1ec230411516c3d8600930f61762743db52e950f61af2643da1ee910f63bfe783d8f7a960f63f86683d8403920f6140e703d8b03940f61356603d8bd5900f63f567fdd86f597f7615b66fdd8bdd93f7613f677dd8bed95f763e9a67dd846691f7611fa7bdd844696f761b2a6bdd85f892f76112a73dd868a94f763f1a63dd86269ff4287bb08013eeec36c4bbbb795d36eec5f7c9bbb1f753aeed7b74abbb09f732eeda5948bbb17313ceec2cc4b3bb1f9134eec5e4493bb085138eec273ca3bb09f930eec78bc83bb08d13f6ec2b4479015edd84e29bb7611d24edd8bfc9db762bf256dd84e799b76eeba46dd847e9eb76111e5add8fee9ab763d0a4add84e29cb763eea52dd842898b763c0642dd8b989f37612665cdd86999b37616664cdd8b999d3763e6654dd8f29993761aa644dd8ba99e37611a658dd85699a376116648dd84f99c3761a5650dd8bf998376195640dd84859fd7619965f5d84959bd7643324f5db7bc83492eebb16fb2baec27eccebb15fb23aec26acf6bb17ab2daec7eacd6bb1eab25aec2f6ce6bb1fbb29aecca84c6bb08cd21aec2254fabb090d2eaec2d94dabb17df26aec7dd4eabb08512aaec780ccabb173122aed50641569795d86ba9657611ea695d869f925762fbe715da024945761266615d8f9990576d2ca7e5d8f299797615a66e5d84fb939761a56765d8495959762ff2665d8afc9197643327a5d84e796976bf4a1e2eb52ec271494bb7e1d392ec35d4a4bb08f5312ec7bd484bb0d3f3e2ec5f7cb8bb1dff362ec7be498bb40493a2ec24cca8bb0d33322ec2ccc88bb69653c2ec794cb0bb0d53342ec5d4c90bb09f7382ec594ca0bb1ed3302ec22cc80bb17b33fcec2dccbf3b09f337cec34ac9f3b0db33bcec23ccaf3b16cb33cec20cc8f3b090b3dcec5a2cb73b219935ced5674973b164539cec3494a73b088f31cec2714873b44413ecec7a14bb3b094f36cec5f649b3b08c53aced09943c5d) (ReplayFast.packedGroup 6 0x77138bf495c4e3dd26713841691c4e2f5a7b138f5496c4e12026b13867092c4e809a73138fcc85c42a62709c53189c3334862717ff3e89c2124ba270c493689c29249a2708253a89ca67caa2708b33289c2acc8a275e413c89c794cb22717533489c2dfc922716733889c7dcca2271e4b3089c214c822716053f09c77d4bc27082d3709cbf7c9c2708293b09c5eacac2717e93309c7ba48c2709fb3d09c5eb4b42771d13509c36649427084f3909c3384a4271ea917405884e1202421384e29f04e3c465c1385ff9b04e3d524c1398a49d04e2fc2541385a29904e2e22441384ac9e04e18b25813844c9a04e117a48138b0983492e02717932809c364c3ec56013928c8240280270acd3ff1c5ffcbfc70abd37f1c7af49fc70b1d3bf1c3474afc7084f33f1d7b8c8fc745e33df1c214cb7c76de335f1c269497c70a2339f1c201ca7c7160731f1c26ac87c71fab3ef1c7aacbbc717db29385b78e83c64de38b029d78e2f5655e3a4629978e13f635a8a2f1c248cf3c717ff2cf1c2dfcd3c741e324f1c5eace3c70b0728f1dfe34c3c717930fb15078e17567ee385ed949c2bdc717ff3771c77d49dc74c6905bf5db8e2ffe56e38fbe99b8e2df646e384fd9eb8e2bf65ae384d59ab8e2f564ae38fd59cb8e3d5652e386f598b8e17b642e3846d9f38ec6c65ce3ac719b38ea9c64ce385bf9d38e3bea5270aa71c7d0cc9c752712271d598cf1c76d632bb15638e180268e38bff9238e182a70e38ff29438e170260e3861f9038eacc67f639e5697d8e3bea6f638b6f93d8e16fe7763a3b195d8eecc667638f1e9cd8a8ec717ff3db1c77e4b6c71ff935b1c30bc96c7496305675cd8e2ffe5363a5318243ac6c70c0121b1c35d4fac752712eb1c305445596d638bff9358ea4e275638efc9558e3ff265638b7a9158e185e796385679658e2dbe6963861f9258e2f067b64b8b1d598c18c9516385f49858e109e416385548bb02fcc71e232f31c8664dcc71ea32731c260c2d857663be9183192acc70bb13331c35248cc71e4905f85e98e2d0a5a6385529a98e3d4a5e44a531c2714e4c709232931c5ffcc4c716f52131c77d4f8c716df2e31c30fcd8c70b7f2631c5be4e8c74de92a31de504c8c72b3f2231c213cf0c717532c31dc744d0c708332431c5a2ce0c716fb2831c26acc0c7169b2031c366cff4709072fd1c5c64df471f6327d1c5b14ef476b1d370c55e8e138a67a38bff91e8e3e427ba3903b96e8e19a66ba3856992e8eff5273a386a594e8e1aea63a38efa90e8e2dea7da3b4cc9768e16fe6da38b6f9368e187e75a38fe295202ab47092332d1c276c8b470bdb3cd1c26acb34717ab34d1c241c934709fb10145c68e2d7a51a3a9019868e3efa41a38b7d9fa8e13565ea384b59ba8e1a763520a751d240c16dd76a3856695a8e2ffe66a3a45191a8e175e7aa3b55196a8e2e3a6e02b551d0a8c95471e193951c5d24a54723293151ca2a416b542a3844d9f28e2f565ca38fad9980ad9471f212651d980ce9470acd2a51c7d6cc94708db2251c5eacf1471fab2c51c226cd14715fb37745228e176270a384919428e2ffe60a3b1919028e141a7f238b0697c8eae461f3eb791c2e049e470ce50b8a5dc8e92060c7eab91c5d24ce470acd2391c5d34f6470dbb2d91c5eecd64730212591c26ace64717ab2991c5c74ce916323be4c90c8e6bd255e8be91c23f4ba4716fb3691c7bec9a4709ab3a91c36acaa471eab3291c37ac8a47169b3c91c366cb247179b3491c20ec924709073891c306ca247091b3091c216c82471e3b3f11c2fecbc4708873711c2ec49c4709c53b11c248cac4717ff3311d3d0c8c4755e93d11c23dcb4471ed93511d7b0c94471f633911d888ca4474cc305f85888e1802422385469f08ee9865c2386099b08e17024c23afe19d08e3d7a5423bb329908e2ed24423861c9e08ee0465823854a9a08e2c2248238b8c87d62e0470bb12811c2154c04708a92011c7824ff871f39044157f0e2ffe6c68b7e1c2b349f8709233be1c5ffcaf8747a533e1da30c8f8708fd3de1c5becb7871efb35e1c27ec978709ab39e1c36aca78717ab31e1c7aac87870deb3ee1c5a6cbb870d9b36e1c20ec9b870c7b3ae1c306cab871e3b32e1c2f6c8b870dad3ce1ddea4b3874f4334e1c239493876f4338e1dfb0ca38708f730e1d7b0c83874ec30fb15fb0e654257b8af61c5ffcdd8716c5363453b0e180276c385d895b0e2ffe66c3b66191b0e17e27ac3854696b0ee9866ac385ca92b0e170272c3854a94b0e102a62c3848790b0e2e327cc38b8a9730e9bd254c2b661c5ffc99870ac536345d30e151a43a4aa61c213cc98708212261c2884f1870bbd0fac5630e18420b80b461c2b34918709233861c58f4a1871e3d3061c36b481871f633fa1c31ecbe8708933bd25bd0ea6864f4384e29dd0e2ffe57438b7c99d0e3ef24743867c9ed0e11ee5b4386179ad0e159e4b4394d49cd0e10c224a8a9a1c3004c6870bb121a1c2b34fa8709232ea1c5ffcda87578326a1c25c4ea870ac52aa1c5e24ca870d8922a1c7b14f287084f2ca1c7d8cd2871e3d24a1c23f4e28716fb28a1c7becc28709fb20a1c26acfc870dab2f21c5eacdc871eab2721c20ecec870d3b2b21c31eccc87166b2321c78ecf487097b2d21c2f6cd4870dad2521c2394e48750432921da10cc48764432121c2e54f8871f952e21c2b54d8870de32621c5f94e88709ed2a21c7d04170164438bff9110e16aa78438b8a9610e65427282b421c5ffc908709d53821d56e4e505504386009810e1246404385889fe0e152a5f8385ca9be0e3f2a4f8386f19de0eedd209ecabc1c2ec4cf070acd23c1c248cf70717ff2dc1de20cd7071f7d25c1c5bece7071efb29c1c27ecc70709ab21c1c36acfb0717ab2ec1c7aacdb070deb26c1c346ceb07083b2ac1c34eccb071ebb22c1c31ecf3070c1b2cc1c78ecd3070bdb24c1c2fc4e3070dad28c1c58f4c30708e520c1d4a0cfd0716c52f41c324cdd070cc52741c213ced075a832b41d920ccd070a952341c2e54f507)))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6d0b85089342e3f32750b84089542e1baa650b8f389142e1516790b85c29642e1aa6690b847982a62921709c53885c3334a2170acd3085d302c82171e533f05c22ccbc170af33705c292c9c17082d3b05c2eb4ac1708293305c36b48c171ee93d05c31ecb41709733505c26ac941717533905c5beca417168b3105c86bc8417097d3e05c2044b8170b453605c2cf412b14c0b85ff9d02e2ce6540b8fa59902e3dd2440b85f49e02e10520d9cac05c2b34d017163d2405c36b4e0171df535505402e159a600b84919002e2ffe7ff3acb997fce3fba6ff38b1e93fce3c7a77f3848795fce1b5a67f3863d91fce14f67bf38b3d96fce13566bf386d592fce2f5673f38b7d94fce100e63f385cd90fce3d367df38583977ceb9a66df38fb1937ce142675f3b6b9957ce3efa65f3859e917ce1b7a79f384de967ce162669f38427927ce12be71f3a6f4947ce142261f385bf907ce9de67ef3842497bce3bea6ef38b029aa829de709c53b79c3334ade71e233379d33cc8de717113d79c5f4cb5e71fd33579c794c95e70d533979c292ca5e70d2b3179c23cc85e7082d3e79c7a8cb9e708293679c5e141b314cf384009d3ce1b6254f384e2993ce19c244f385709e3cebee658f38f299a3ce2ca648f384599c3ce15e650f38480983ce3ce240f38f549fdce168a0958afb9c2ffcdee717ff27b9c59cceee71f4b2bb9d4dcccee70d9d23b9c20a4f6e71ee92db9c5aa4d6e70c2f25b9c2fe4e6e71df5051154dce10026373a0e090dce17d27d7386a5975ce3d526012b6b9c5ffc9ae7169d3ab9c7ef4aae7175d32b9c2dfc8ae762413cb9d2e24a2c559738f119a5ce124649738bff9c5ce121e5173b099985cee166417384279f9ce177a5e7386de9b9ce12be4e73b0399d9cecd6656738b4e999ce408246738bae9e9ceef125a738b3d9a9ce16fe4a738bd59c9cef28252738583989ce2ea642738fb19f1ce2e565c7384719b1ce43324c738f519d1ce2dbe547385e1991ce1b864473b4b29e1cef31a5873a87c9a1ce3d06487384a59c1ce3c6a507384698262ac0e708012039c2ec4ff670ccd2fd9c2b34df6717ff27d9c2c44ef6708532bd9d734ccf670b7f23d9c241cf7670b072dd9c5c1cd76720bf25d9de504e76709ab29d9c5eacc7671fab21d9ca67cfb6717532ed9c29acdb67163b26d9c59eceb670a3b2ad9c20cccb670dad22d9c2a54f3670bad2cd9c2394d3671f9524d9c2e54e367082d28d9c7d84c3670d0920d9c352cfd6717112f59c2784dd670ad32759c7f84ed6717812b59c334c120166b3860091ace17627ab3856696ace12466ab3858892ace8f4a72b3847e94ace3ec662b38b7d90ace3df67cb384d5972ce1b566cb3841d932ce18f674b38b35952ce12f664b3854a912ce1b5a78b3baa0962ceed7a68b38472922ce1a124f82b859c2004a1670ccd3059c2b3481670bff3f99c5ffcbe674de93799c2dfc9e6708533b99c5d74ae6708fd3399c5bec8e6709ab3d99c31ecb6670dad3599c2eb49667082d3999c292ca6671e4b3199c352c86671e533e99c5d4cba670ad33699c5f4c9a6716733a99c7d2caa670ab33299c334c8a670d9d3c99ca67cb2670be93499c5fa4926738773899c7aa4a2671f810480584ce1002413386669f8ce159a5e3385ff9b8ce2ffe4e33b5699d8ceb9a656338bbe998ce2df646338f7d9e8ce13f65a3384d59a8ce1b564a338bd59c8ce2d36523386cd988ce10764233863d9f0ce3c765c338b5d9b0ce12f64c33844d9d0ce2e32543386d6990ce4082443385d69e0ce11ca583384169a0ce149648338f259c0ce1a9650338f29980ce2ea6403385699ff4e2fa65fd38b399bf4e19164fd38fa59df4e156657d3866999f4e533e47d3b1e99ef4e109e5bd3a6f49af4e70ee4bd386ce9cf4e19c253d3bdf482fa2c7a70bff21e9da74cfba709ed2ee9c2f24dba717e926e9c7ba4eba70d9d2ae9c2aa4cba7175922e9c2c94f3a717252ce9c2294df8569d385d89274e124671d3b7699474e152a61d3baa09074eed7a7ed3868497b4e1bc6168cb769c248c9da716553b69dac74ada7272b3369c5b148da71f613d69c7d8cb5a70de3052a5ab4e120e4ad385839cb4e135652d38bd598b4e2df642d38b3d9f34e40820b7cae69dc04c12456cd38b108225299a70acd3a69c37b4a9a70c2d3269c7e74d1a544d386e19e34e178658d3a87c85b7ad1a717ff2469d004ce1a7090f2869c36c4c1a709c52069c248cfea717ff2fa9c2c44dea7531327a9dd94ceea7084f2ba9c3764cea76e5323a9c214cf6a70ca52da9c5e4cd6a70d9325a9c2dfce6a71f6329a9c82fcc6a7794121a9c341cfaa717072ea9c5d4cdaa70dab26a9c7eaceaa708332aa9c5a2ccaa70d6b22a9c2e6cf2a7099b2ca9d75a4d2a7171924a9c2e14e2a7175928a9c2364c2a76b1d20a9c79c4fca717692f29c7c241a216e539af49394ef4c676e2bb29c5ffcaca74de93329c2dfc8ca708533d29c77d4b4a70ccd3529c2ffc94a746933929dd14ca4a708293129c20b484a70a4b3e29c794cb8a716733629c7d2c98a70d9d05f45d14e1002545384e29914e3c46445385ff9e14e2ffe58538fff9a14eb12648538f749c14e2ce650538f399814e12e640538f299fe4e1aa65f938ba99be4e2ca64f938f699de4e15e6579384f999e4e1a5647938bf99ee4e10665b9384859ae4e2d164b9390d79ce4e168a5393840898e4e5aee43938b889f64e3e225d9384ac9b64e184a4d9386709d64e1baa55938f2a9964e3e7a459384809e64e3f8259938f519a64e13a2499384719c64e19c6519386179864e3fb241938f1c9fa4e12865e9385fc9ba4e159e4e9385119da4e918a56938b0399a4e2f4a406ca349c3004f52717ff2d49c2aa4d52716a92549c30bce52709432949c2fe4c5270a232149c201cf92716072e49c26acd9271fab2649c7aace9270d7b2a49c5f6cc9270a9d2249d01a4f1270c1517665624e1002689386669224e1166709385599424e3ca660938ba99024e2fa67f138b3997c4e3ee66f1385a993c4e3c96) (ReplayFast.packedGroup 6 0x1fab230dc37acf43717db2d0dd598c9a216a1b86009286e138a721b85669486e1246621b8bff9086ea7567c1b861a9706ec9d66c1b84d29306e2e4a741b85fc9506e100a641b85029106e185e781b85679606e11ee681b8f6c9206e83d6701b847e9406e2df6601b8f7d9006e13f67feb84d597fae1b566feb8bd593fae3d5677eb841d95fae18f667eb848391fae3c767beb84bd96fae17b66beba8f592fae185a73eb847294faeb4d663eb86ba90faedd727debb795977ae112a6deb85c0937ae1a8275eb8f20957ae13da65eb8fca917ae2f8679eb8681967ae152a69eb86aa927ae3ec671eb84de89022a3d70acd30f5d334c1b5941eb8bff9fbae2c7a5eeb84879bbae2f924eeba6699dbae138a56eb856699bae2ffe46eba3d29ebae1b5a5aeba6659abae18f64aeb84279cbae135652eb8f2298bae2d5242eb8b7d9f3ae3dd25ceb8fbe9b3aeaf564ceb8b399d3ae167a54ebbb248257ac9d709c52275c2b34f1d717ff2c75d51acd1d708f72475c7b64e1d7796b2875c5e94c1d74cd32075d69acfed70d752fb5d3dacded7163d335553dae159a776b849195dae8d56676b86d691dae11ca7b6ba0c896dae2f566b6b84fd92dae160e736b84be94daebad6636b851190dae2c467d6b8589981aabad70c0136b5c201c9ad716073ab5c26acaad71fab32b5c7aac8ad717db35655e5ae99a6596b85669a5ae8f4a496bb5359c5ae11fa516b8b7d985ae13f6416b84d59f9ae2f565e6b863d9b9ae140e4e6b86d69d9aeb4d6566b86ba999ae2c46466b86819e9ae2e0627baad35dfcac93156a6b8566929ae2ffe726b8b1e949ae3c7a626ba665909ae121e7c6b86d6971aed98a6c6b8427931ae1aea746bac659262aa8d70acd3235c2f6488d729a93c35cd7a4b0d77ec33435d57a490d70dad3835c77d4ab79506b853482e02c0d70d030fb1501ae1b627fab84e297eae3c466fab85ff93eae3ffe4caabbd5c7f24121d57ab98b48248acf57537323d5c7f242fd17bab863d96eaed98a6bab84d592eae3c7a73ab8b7d823f2a75709c531d5c3334875708493ed5c7894bb57299f36d5c2acc9b5716053ad5c5d4cab571e4b32d5d3aac8b57082d3cd5c2eb4b3570acd34d5c5ffc93570c3538d5d1aaca3570dad30d5c243c835753133f55c23dcbd570bd93755ca6a486454eab86f69daae159a56abbd5599aae1b5a46ab861a9c02af55717ff2d55c58f4d5570c352555c77d4e5572fdf2955c5eacc55709fb2155c23f4f957090f2e55c2f64d957444b047b532ae3f9274ab8670952ae2e2264ab8408912ae3ce278ab85c2962ae1b3268ab854c922ae107a70ab8571942ae10b20d24b055c2e443ce140ab8444879c2fe5717ff2f95ddcac121d6f2b860093caed9a66eb8bb95c2ec4ae570acd3395c5ffc8e57444b3d95d632cb657084f3595c37649657722b3995c214ca6570ca53195c5e4c86575cd33e95c2dfcba5709073695c341c9a570b073a95c5c1caa5779413295c26ac8a570dab3c95c5eacb2571fab3495c5d4c9257163b3895c2aeca2570b9b3095c59ec8257099b3f15c28ecbc5708333715c5a2c9c570dad3b15c5c64ac57163d3315c23948c576b1d3d15c2a54b4571f953515c2e5494570d090b465c8ae138a522b8566988ae3c46422b8bff9f0ae8f4a5c2ba6659b0ae11fa4c2b8b7d9d0ae3df6542b84fd990ae1356442b86d59e0ae2f56582b8f559a0ae2d36482b86cd9c0ae1076502b863d980ae3c76402b8b5d9ff2e12f65fcb85ed9bf2e2e324fcb86d69df2e11ca57cbb36599f2ebd9647cba9659ef2e3ca65bcb85b99af2e14964bcb86959cf2e163253cbbd6598f2e16fe43cbbca09f72e75f25dcb90cc9b72e2ea64dcb85f49d72e19e655cb86b99972e11a645cb8f159e72e1b8659cb85e19a72e2d0649cb8bfe9c72e3d4651cb84f69872e2f0a41cb8b719fb2e17921698af65c5ffcdd970aa92765c2ea4ed9717592b65c2314185d66cb86de91b2e177a66b2bd65c3004b5971df53565dbae4959708953965c5884455952cb8be998b2e2ce642cb86459f32ed3a65ccb8f749b32e179209eca665c2b34e99709232a65c58f4c9971e3d2265c36b4f1976fa50fb15632e159a68cb8bff9232e9bd270cb84d49432e16fe60cb84299032e96967f4b8f7497d2e2f926f4ba8a593d2e159e774b8b1e95d2e3c7a674b840291d2e1b5a7b4b8efa96d2ed98a6b4b8bd29c02a969709c539a5c2ffca69717ff31a5c7ffc869716733ea5c25ccba971e5336a5c5d4c9a9708b33aa5c2bccaa97083332a5c5a2c8a9721af3ca5c2044b2970b4534a5c7c449297095938a5c5cf41ba9514b8bff9852e1792414b8be49f92e159e5e4b84029b92e3bea4e4b85669d92e1246564bb6259992e1b5a464b863d9e92e2cf65a4b84d59a92e2f564a4b8b7d9c92e100e524b85839892e12fa424b8b119f12e14465c4b858188122d89708e52625c5c0ce89709ed2a25c588cc897606904bd5112e1002784b84e29612e159a684b8bff9212e1092704b85e29412e533e604b84599012e19667f8b855997e2ebc826f8b8f2993e2e1aa6778b8ba995e2e16fe678b8b3991e2e2de67b8b85a996e2e10a66b8b8efa92e2e2c0a738b97ef94e2ed542638b8bd590e2e1b5a7d8b84fd9762e2c7a6d8b847e9362e12fa758b86ec9562e167a658b84279162e1352798b8f749662e12b2698b8fe48852293170ccd38c5c2b34a31717ff30c5d402c831717a53f45c7e94bd1709a53745c37649d17084f3b45c243cad174de93345c2dfc8d17175d3d45d602cb5177c8b3545ca67c95170ab33945dc02ca51717533145c36b485171e4b16a05f22e199a5c8b85669b22e89164c8b8be99d22e3ca6548b85259922e9e16082ca245c2b34f1170bff2c45d242cd1171ea92445ddc2ce1171e532845c59ccc1171f4b2045ce1dcfe170ce12f85d4dccde170d9d2785c2eb49015770b840095c2e1b62670b84e291c2e17fe7b0b8bff96c2e3ffe6b0b8b2992c2e1166730b852594c2e1202630ba22490c2e19c27d0b8b889742e1122)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16733803c30aca00f16ab3003c5cac800f0d4b3ffdc8664bff73af937fddf9ec9ff72fdf3bfddaa84aff717ab33fdc5fac8ff709bb3dfdc27ecb7f70b0735fdc5a1c97f745fb39fdc7aaca7f709ab31fdc276c87f708953efdc7c54bbf708e536fdc36b49bf716df3afdc7f94abf70c3f32fdc2dd4659145fb86669e7ee159a59fb84919a7ee2ffe49fbb27d9c7ee1b5a51fb86f6987ee80d241fbadbd9fbee105a5efb84ed9bbee2fb64efb84be9dbee105256fb84d599bee3f5646fb8f1e9ebee13d25afb86bd9abee3dd64afb8fb19cbee155252fb8b5498bee3d6242fb86179f3ee7c525cfb85a19b3ee10624cfb8f189d3ee153a54fb85f285932c9f70c01227dc2ec4f1f70ccd2c7dc5ffcd1f70bad247dc2394e1f7082d287dc2254c1f709a9207dc5f6cfef709e92fbdc7eacdef717c927bdc7baceef70acf2bbdc26c4cef71eb123bdc3544f6f709511c4656dee199a6b7b8f1192dee1246737b8bff94dee1bda637b855e90dee80d27d7b8b5e975ee105a6d7b8fb1935ee2fb6757b84af955ee1052657b8471915ee3f56797b84f4965ee3d46697b8f75925ee2d52717babf0945ee3d62617b8617905ee3c620c3ebf3dc5ffcbcf70d7522695b9ee138a4e7b85669d9ee2ffe567bbbd4999eea476467b84279e9eeb0f65a7b86169a9eec8f64a7b847b9c9ee2df2527ba81d989ee2df6427b84fd9f1ee13565c7b8bd59b1ee3d564c7b85ed9d1ee186a547b847292f6ac8f77cdb223dc30d4f0f735e93f61561eedb76687ba9dd921ee1bda707bb03d941ee186a6eaab03dc271480f717ff3fddc23dcbf7716f937dddceec9f770c353bddcd7a4af7708fd33ddc5bec8f7709fb3dddc26acb77717ab35ddc7aac97770bdb2bd15ceee186a4cd2a9ddc2b34c7770dad21ddc31ecfb7709ab2eddc5becc0756dbb8566936ee2ffe75bb8f1e956ee121e65bb861a916ee6bd279bba7a1966ee997669bbb120926ee11ee71bb94d4946eee39261bb97a0906eeabd27ebb995097aeef9f26ebbb0e493aee1b5a76bba08195aeed37266bba16d91aee18f67abb853d96aee2cf66abbaade92aee135672bb86d594aee2f5662bb84ed90aee2df67cbb8b6d972ee2fd66cbbabd5978ea997717ff3a5dc7c84a97748bb325dc37b489777c993c5ddda8cb17755a3345dd5e8c11ed48bb85669c2ee2ffe50bb86d6982ee8f4a40bba0819fceed3725f3b863d9bcee14f64f3b8b3d9dcee3cf6573bb46199cee1356473b86d59ecee2f565b3b86359acee3c364b3b84ed9ccee2df6533b8b6d98cee2fd6433b84359f4eeaf565d3bb09d9b4ee11ee4d3b903b9d4ee19a6553bab31994ee15a6453bb5509e4ee1a96593b86ba9a4ee2dea493b9d7c9c4ee187e513b996485b7ac27771c9209dcbd04fc7747a92f1dc3004dc775663271dc5bd4ec770c652b1dd28eccc771715231dc2b04f4770b812d1dc32a4d4770d213b4c528ee1802723b8b9085852a47709c5311dc2b34847717ff3e1dd4b6cb87708f7361dc5be49877403b3a1dc7aaca877086b321dc26ac88770c6b3c1dc5becb0771e7b341dd40ec90770dad381dc30d4e3a1503b8b1e980ee186a08fca01dc2b34ffb717ff2fedc30d4dfb735e927edde76cefb70c2d2bedc58f4cfb708e523edc23f4f7b709fb2dedc5eacd7b70bdb25edd976ce7b75a6b29edc7c84c7b7207721edc2254fbb70cd32eedc2b4cdbb716f526edc5b7cebb70d4b2aedd5204187d65db86009176e1aea6acabcedc2b34b3b756db34edc23f493b716fb38edc27eca3b709ab30edc5eac83b70c7b3f6dc2f6cbdb70dad376dc37b49db77a633b6dc7af495b556db8f1e99b6ee5b646db86f69eb6ef4c65adb8f5e9ab6eab464adbabd19db8ae5b747a5266554b6eb9b662dbbe6d888a285b70b252ce95f36e186a29a8ae6dc2b34d9b70923266dc2c44e9b74d5b2a6dc7aacc9b70bab226dc21acf1b709ab2c6dc5eacd1b70c6b246dc29ace1b7171b286dc2d6cc1b7163b206dc5becfeb717eb2fadc30ecdeb70b0727adc79eceeb71e192badc2464ceb7166923adc36b4f6b756632dadc58f4d6b71f2925adc7bb4e6b70d7d29add2e6cc6b70dbd21adc3564fab709e12eadc7d8cdab70c4506325356e159a755baacd9556edcb6655b8b8d9156e1136795b84d59656e2f56695b8b4d9256e1b36715b863d9456e120e615b84fd9056e1b5a7e5b8f5e9796e2cd2669ab72dc30049cb70bb13b2dc2b34acb70923332dc78648cb709193d2dc59a4b4b70a69352dc36b494b70b81392dc31eca4b70a7b312dc59ec84b708c13e2dc2b04b8b71f41362dc26ac98b70dab3a2dc5eaca8b70aeb322dc2d6c88b7163b3c2dc5becb0b70d6b342dc2e6c90b717eb382dc7a6ca0b70c3b302dc2c1c80b717193fcdd2e6cbf371e3d37cdd332c9f37087d3bcdc7d8caf3717d533cdc5b148f3708d93dcddb0c4b7371e8935cdc5a2419614b9b84919ce6e11fa539b86be98e6e2faa439b86de9f66e1ab25d9b854a9b66e3ec64d9b862a9d66e10267162aacdc3004cb370acd22cdc30b4f337163d2ccddfa6cd3370d7d24cdc27ece33717ab28cdc226cc3371e1920cdd1a6c12317e9b86de97a6e177a6e9b861a99aca9d3708533b4ddf46cad371f213d4d59a6e5d82411aa34dc7ca4a0d57a9b856696a6e12466a9b861a92a6e2eba729b8b0294a6e3bea629bab8d90a6e2f4a7c9ba3559726e5fbe6c9b8bd59326e13f6749b85839526ede36649b86d69126ee136789b85119626e1a3a689b86219226e4682097cb84dc201ca1371607304dc26ac81371fab3f8dc7aacbe3717db3fd45bc6e12464f1b8b1e9dc6e11ca736aab8dc2b34ce377bab238dd69e4f63756632d8dcbf7cd63717ab258dc27ece63708fd298dc58f4c6371e3d218dd23141b597d1b8bae9746ed4366d1b86bc9346e8a36751b85ec9546e159a651b861a911aa8a3709c53c8dc5ffcb23708f7348dc2de4923708f9388dc30bca2370acf308dc30d4bc35411b86ec9f86e3d7a0d7caf0dc77d4dc375149270dc201cec3716072b0dc26accc37) (ReplayFast.packedGroup 6 0x75e785bf9579ee94e65e7b2339179e83ce79e7a4339679ee38e69e78b4e9279e80ce71e7847b9479e186a61e7afd385b7a83cf09c53f73c5ffcbdcf0d753773d839c9dcf7fa73b73c5ffcadcf64473373c5ffc8dcf1df93d73c7fe4b5cf0c2f3573c2b3c95cf5a673973c243ca5cf0db13173c271485cf79413e73d7904b9cf17c93673c7a1499cf17533a73ca67ca9cf17733273c33cc89cf090b3c73c5cacb1cf0b193473c866491cf0a993873c3494a1cf0ae1149a5839e138a40e78bff9fd9edc0e5f678b4e9bd9efd4e4f67847b9dd9e3db25767860099d9e1762476790209ed9e18f65b678b3d9ad9e3cf64b6784d59cd9e2f565367863598d9e15d643678bf59f59e10d65d67ab319b59efcce4d6786c89d59e8ace556786a89959e12a222f6a2b3c5ffcf2cf0acf2cb3c2714d2cf17ff24b3c5b7ce2cf1e0328b3c243cc2cf17c920b3c7a1493117e6794fe83002bccf09c53733c7a149ccf6a673b33c5f24accf0a953333d32c48ccf0bbd3d33c7f742ef95a678bff931a2d4cf09c52533de504e4cf17c92933c7a14c4cf17532133d32c4f8cf17732e33c33ccd8cf1fdd2633c2c64e8cf1f952a33c7d841531646784e29119e2ffe786786bc9619e2df26867bf53823da90cf09c53833c5ffca0cf1ed93033c23dc80cf0c053f535fe9e3db26446afd3c2004df4f0ccd27d3c5ffcef4f53a72bd3d334ccf4f0be923d3c5fa4f74f498b2dd3c5ea4d74f081d25d3cee24e74f77ab048054e9e2ce663a786b990e9e3ca67da784699769e14966da786959369e3c5641a6bad3c30acf31155a786d89969e8d3245a78668982aaf34f09332cd3c7cccd34f1e5324d3c2b4ce34f0a4b28d3c34acc34f092b20d3c8664b0c97ea7b55397a9e11ba7aa6b753c30049d4f0bb13b53c7ac4ad4f09b13353c28c48d4f083134e35ea9e138a5aa78bff91c9ad54f09c52553c5ffce54f1f792953c33e4c54f0c2f2153c2b3cf94f08dd2e53db81cd94f5f272653d4d24b9a574a784e29529e2ffe64a78f909129eee4e78a786bc9629e2df268a78fbc9229e19f270a7847b9429e185e60a785679029e17b27f27846e97c9edc0e6f27904c93c9e5d325cd2bb93c2714ae4f17ff3393dec9c8e4f67a938e35ec9e2ffe5b278b4e9ac9ec84e4b27b2239cc9e138a5327866698c9e3c4643278bff9f49e3db25d27903b9b49e2ca64d2785a99d49e19a655278f299949e2ea6452785699e49e3bf259278ffc9a49e2ce649278b059c49e1856512785599849e2e56412786a59f89e185e5e2785679b89e533e4e2790cc9d89ea44e56278b019989e1806462784169e89e3d465a2785d49a89e1a8a4a2784f49c89e2c720d24a913c2714c44f0ccd2113c5b0cf84f7e632e13c2e0cd84f0d852613c20b4e84f72492a13c28a413d1642786009109e176278278bff9609e11ba6827847b9209e40ee70278b299409e16a6602786699009e40827fc78f2997f1e2ea66fc7856993f1e18f677c78b3d95f1e3cf667c7861591f1e2e567bc786a596f1e13566bc78bd592f1e18d673c790cc94f1efcf663c7857590f1e2fd67dc784359771eacc66dc78f589371e136275c78b6f9571eb0ca65c785ba9171e187e79c78b189671e186269c785c09271e3ca20bf0b8e3dca1ca38f764730e3c7c84838f6d473f63c30d4bd8f17ff3763d331c9d8f6e073b63d151cad8f16933363c21948d8f5cd33d63c23dcb58f0b073563c81dc958f17ab3963c594ca58f0b533163c334c858f1e533e63c5d4cb98f0ad33663d041c83214cc784e29d31e2ffe54c785d29931ec50e44c786029e31e11ee58c7903b9a31e2ca648c785a99c31e19a650c78f299831e2ea640c785699fd1e3bf25f478ffc9bd1e2c164f4786159dd1e156657478b9599d1e1a96474786179ed1e159e5b4794cf9ad1e43324b47bf3d9cd1e2dbe53478f0198d1efcc64347bd239f51e1b0a5d47add48213ada8f17ff26a3c30d4ea8f7e472aa3c23dcca8f0c0522a3db81cf28f5cd32ca3c241cd28f0b0724a3c26ace28f17ab28a3c5c6cc28f0bab20a3c59ecdc8d7e479d7c9791e6a322076b723c30049c8f7e8705665d91e870e564785d29991e186a4647b1439091af48f5c472d23c5becd48f09fb2523c26ace48f17ab2923c7aacc48f0c7b2bc35091e988e7c47860299a1ab88f08fd3623dc744e5b54c478bff9d11e1aea5447a2239911e180a08f6a223d011cf08f0c7b2c23c59ecd08f09ab2423c5eace08f16fb2823dfe34c08f2e9b2fe15011ef70e7f878b7d97e1e13f66f8784d593e1e2f5677878f5595e1e18026787856691e1e849a41e2bdc3c2b34b70f17ff35c3d40ec970f090f39c3c36b4a70f4de931c3dc744109d4387b7039f61e10ca5d87ae699b61e120e4d8785839d61e135655878bd59961e2e36458784ed9e61e175659878b3d9a61ed50e4987861a9c61e1802518785669861ecd0e418799509fa1eb10e5e8797a09ba1e14d24e87848c9da1e2cd256879e5882e02cd0f17ff2343c23dcf50f4cd32d43dfcaca0156a8786ba92a1e186a4110b943c7e94a50f09a5370358a1e159a428784ed9f21e17b65c8784d59b21e2f564c87863d9d21e13f65487847e9921e2c7a44878f1e9e21eab460dacac43db81cd10f70872443d8d24b9a57087b7039421e1b266087ae699021e120e7f07868397c1e160e6f0784d593c1e1b5677078bd595c1e2e36670784ed91c1e19f67b078b3d92c1ab60f090b3583c5cacf6614b0786009cc1e159a5307995098c1e5e824307848c9f41eca0e5d07b5699b41e2c7a4d0786d69d41e1ad25507864e9bc8aca0f0c012283c2b34f20f171d2c83c36b4d20f17bd2483c2394e20f1f292883c5c54c20f17e505c05041e18567e078b959781e1a967e7ab703c27149c0f17ff3b03db9ecac0f0cd93303c5e948c0f0bd93d03c3764b40f08f73503c213c940f090f3903c5be4a40f4de93103c2b34840f17ff3e03c7c84b80f20773603c594c980f09533a03c2d4ca80f0cd33203c30d4880f1e533c03c354cb00f17533403c2b4c900f))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1dff2a7bc31fcc9ef0b6f227bc5e9cf1ef17b72c7bcd604d1ef20411a1f523de13ea70f7a1db943deed6e60f78629903de2e927f77a79b93ddabeef089537bbdfea4e8994f7785ff9ddde3ffe57778b0299dde96ee4777ab3b9edde10be5b77852f9adde2eba5fd0a5bbc3004e6ef0bb129bbc248cc6ef0bff21bbc7a44faef09912ebbc2bc4daef16f126bbc2a5ceaef1e972abbc5e5ccaef09b122bbcc024f2ef175d2cbbc2bacd2ef16eb24bbc27ace2ef09ab28bbc5eacc2ef0c6b20bbc241cfcef17bb2f3bc781cdcef08cd273bc288cecef37f30b11559de1802667785d8919de17fe7a77ad9b969ded0ee6a778b40929de3d02727784b0949de1ac2627785b0909de2ec27c778f78971de13e26c778453931de154e747784d3951de1b4e64778580911de1102787786b8961de2eba7220b43bc2b3490ef0923383bd3edca0ef175d303bd6b4480ef16ad3fdbc7ab4bf6f1e6337dbc258ce0d94fb785669dede17fe57b784ff99ede156e47b785379eede123e5bb784df9aede3efe4bb7b3669cede6b0253b7862e98ede1aba0daca1dbc3334fb6f1e232edbc2ffcdb6f1fff26dbd92dceb6f0cfd2adbc2bf4cb6f16fd22dbc269cf36f0b972cdbc79bcd36f171f24dbc5efce36f0cff28dbc7bfcc36f0c5f20dbc270cfd6f0a532f5bc28d4dd6f1749275bc5a74a96d76b785ff95ade3ffe66b78b7f91ade2bfe7ab7864f96ade10ae6ab78b2f92ade3bfe72b7863f94ade16de62b78bd390ade2f6e7cb78529972de146a6cb78ba4932de6b0274b79020952de926e7904b25bdf91c896f56172d9b5e2de17b658b78bd2894aad16f08cd245bc36ece16f17bb285bc26acc16f17ab205bc7aacfe6f0c7b2f9bc2f6cde6f20412bc353cde17fe77378fff95cde2c6a6737841a8217a8e6f0ccd3d9bd635c71015b3785ff9acde3ffe4b37860b9ccde15be5337855798cde2fbe433784ef9f4de1bbe5d378b4f9b4de3f8e4d3785779d4de3fae55378529994de146a45378ba49e4de6b02593790209a4dedc8a493784d29e132e26f0923289bc206cc26f29c9209bc31acfc6f1f0d2f1bc7c1c3ec56e378f11938de1b86763785e1958de3d062b60b31bc33348c6f52373d1bc2734b46f0bcd351bc2f7c946f093f391bd30dc80915237a6f4988de3fbe4237b5eb82cfaf86f66d72e1bdfb5cd86f175330eb530de100274378499950de1a6664378599910de3ca6783786a9960de2ea668378b29920de116670378579940de139660378479900de2d967fd7841997f5e121669d6b7ebc57d4e3ad4fd785989df5eab4e1730abebc2004cfaf0db123ebc594cf7af08b32debd82ac12016bd784e292f5e17fe73d78bff94f5e3ffe63d7857c90f5e80927dd784999775e16666dd78f299375e2ea675d784599575e106665d78b459175e7b5621aebcebc2e3cb3af4de905075a75e80d66212a4ebc5f8418b171d78f119475e2d4672d6b0ebc36c483af76d704e25fb5e138a5ed7b36b9bb5e168a4ed78408913a2edaf0ab32b6bd6924b5ad66d7840091b5e16a67ad784b99a192b5af0db1356bc2acc95af0cf3183b5cb5e138a52d7843f98b5e19be42d78b7c947d2f9af17e92e6bd105c17d16cd786cd9335e173674d784d59535e1b5664d786dd9135e17d678d7b33c8e3dab1af1e23346bc370c91af0bc3386bc7a0cf6ad50d784e29835e3c4640d784859fd5e2e563348afabd3af42ef96f5786029bff29eaf0bb13babc78dcaeaf0cf133abc7e3c8eaf0bbd17385ed5e3ffa1ea2adabc2f648fc96b57ae2a92d5e7c827357a2d294d5e2f4a635786989513286af0acd3eabc25f4baaf56e911e05b55e171a0a74a6abc5beceaaf557910405555e2c7665578f1d9155e1356795786d59655e1bd6695785dd9255eccf23300b8abc3004a2af09c530abc2b3482af50173f2bc5994bcaf1e65372bc25949caf0d653b2bc5cb4acaf0aef332bc33bc8caf62173d2bc79dcb4af1ed9352bd925c94af0d75392bc2dd4a4af45a5312bc5bbc84af17493e2bce4acb8af2081362bc5eac98af0cbb3a2bdbe5ca8af177d322bc2cf488af41173c2bd465cb0af098f342bc2f1490af299f382bc2844a0af6241302bd9a5c80af09593fcbc32ccbf2f0d530b795be5e138a4f978f119de5e124657978fee99e5e3c7a479784079ee5e3ec65b97a6f49ae5ef2824b97af209ce5e142653978bc698e5e2ea643978fa69f65e2ee65d9786799b65e2e564d9786dd9d65e17765597858c9965e3d46459784d59e65e1b5659978bc29a65e1bd649978f1d9c65e9cfa0998a8cbc2cf4c32f411720cbc263cfd2f0a112f4bd8904dd2f6697274bc2fa4ed2f16732b4bd606412e5669784e291a5e3c467a978b5496a5e13526a978f5492a5e2f9e7297992494a5e3c6262978ba990a5e2cea7c978bb99725e3de66c978b959325ecfa27497868c9525e11c63f88b24bde69c892f53a73c4bc2fa4b12f17e9344bd585c912f4317384bd025ca12f09f5304bdac5c8b49409784e29fc5e199a5f1786249bc5e533e4f17b68c9dc5e57125717855999c5e103a47178ba99ec5ef31a5b178f45878d2d62f4217258bc263ce62f1749298bc8204c62f41170bbe50c5e10027d178f119745e12466d178f1e9345e101e75178fb19545ef28265178fe49145e142679178ba99645e120269178b959245e2f52711790cc9445e3d466117bbc48c122822f09233f0bc7ef4bc2f0dbd370bc7d8c9c2f1f0d3b0bc9c24119956178b299985e16a6461786699e85e3ca65a178ba99a85e15a64a1786159c85e2e56521786a59069ac42f08dd31fe5085e10027c17a2249705e3d526c1785259305e120274178f299505e3f0264178be98e1da882f1e033c0bdf124b02f0a4b340bc792c902f1e53380bc5d4ceb4d5017a3f29805e408240178b3d9ff9e2f565fe78bf59bf9eccf24fe784fa8d602efcf08012bf3c5cc4cfcf0b3123f3c7e44f7cf0dc1048056f9e2ffe6be7853f92f9e12fe73e7849394f9e162e63e7849b90f9e1b5e7de78bf79779e3fde6de78b9f9379e9d36) (ReplayFast.packedGroup 6 0x476f85669edbe17fe5b6fa6b79adbe13fe4b6f85539cdbe156e536f8fbf98dbe2dee436fb33c9f5beb8aa5d6fbe0e9b5be16ba38e0a6b7d65bceadf516f2ab7c22dccadf0db722b7c295cf2df08dd38a2565be114e696f86d3925be188e716f846e9a112a2df667930b7c37ac82df17eb3f37c26acbcdf17ab3737c5bec9cdf167b3b37de9bcacdf726f3337c27dc8cdf08dd3e0e5e9be159a5a6f84919a9be13ba4a6f86ee85df2e4df20412f7c549be138a626f8f6c909be15427c6fa5fb971be40ee6c6f8b29931be16a6746f8669951be3ca6646f8ba9911be15a6786f8b39961be2c16686f8615921be1566706f8b95941be1a96606f84fa901be2e927faf860097ebe138a6faf849193ebe17fe77afa95795ebe2d2667af85d291ebe14a67baf8fc996ebe17266bafad7b92ebe3dfe73af84ff94ebe154e63af8f4b90ebe156e7daf8537976be123e6daf8f5f936be137e75af8fbf956be3ec665af8b7c916befc8e79afb25b966be533e69af8483926be160e71af8f83946be135661af8bd5906be18d67eaf857597abe17566eaf840d93abe136276af8f5895abedd4e66af8b1791abeb66e7aaf85ba96abe8a1e6aaf8f1f92abe3d9e72af8b1891b22a55f4f373157c3004855f09c53e57c2ffcb95f1fff3657d84bc995f1eff3a57c27fca95f0aa73257c7a5c895f0ab73c57c29bcb15f091f3457c7afc915f09bf3857c7dfca15f085f3057d47dc815f299f3f97d7154be5f392b3797c5eac9e5f0bab3b97c5bacae5f0bdb3397d5e1c8e5f169d3d97dc4bcb65f16f93597c8664965f452f3997df99ca65f1eb13197d6cdc865f0b753e97c78fcba5f16313697c78c49a5f0b813a97c58bcaa5f0d513297d143c3d9d452f85ff9e4be3bf2592f8ffc9a4be2c5e492fa08787b3ae25f0bff2897dfddc2bfd612f8fff904beb79e7e2f84cf978be1b3e6e2f8fcf938be18be762f852f958be102e662f85eb918be115e7a2f8fb7968bea3ee6a2f94cf928bea45e722fbfbb8597aa45f09c53117c5be4845f21993e17df91cb85f5b373617c7ffc985f0b753a17c7a7ca85f682f3217c77e4885f1ff93c17c7f3cb05f450f04675a0be1762482fad689c0be4082502f863d980be2cf6402f84d59ff3e2f565fcf85759bf3e1b764fcf8bf59df3e136257cf8f5899f3e119a47cf86189ef3e12123540ade7c3004d79f0bb125e7c248ce79f5acf29e7c2604c79f0d8121e7c7a44fb9f09912ee7c2bc4db9f16f126e7c2a5ceb9f17972ae7c2ac4cb9f0aeb22e7c5bacf39f1eeb2ce7c26acd39f17ab24e7c7eace39f0c7b28e7c241cc39f17bb20e7c27ecfd9f17db2f67c8104dd9f08cd2767c7d34ed9f08952b67c7c34cd9f0d952367c7d8cf59f1f1304be56b3e18026acf84e292b3e159a72cf849194b3e869e62cf8b5690b3e3d5a7ccf867e9733e3cc66ccf84b19333e1b4e74cf85df9533ea3ee64cf94cf9133eb66e78cfb1a79633e2df268cf90cc9233efc8e70cf85ba9433e1a7e60cfbcc79033e2f567f4f85d597d3e2dd66f4fb5a793d3efcce774f8f5895d3e2c62674f8f1891d3e17027b4f8f1796d3e1aa2534eb5a7c77e4969f1ff939a7c78bca69f450f04e758d3efeee1dfea1a7d613cfa9f7f8f2ea7c331cda9f16d726a7c5cbcea9f09af2aa7c21bcca9f1e6f22a7d47dcf29f299f2ca7d6cdcd29f714f24a7dfddc16dd714f86009453e138a614f8b7c9053e43327e4fbf239793e16ea6e4f8b579393ea89e764fad689593e4082664f863d9193e3cf67a4f84d59693e18d66a4f85759293e13b6724f86dd9493e10d6624f84d89093e3d627c4f8fa69713e2c626c4f8fda9313e1702744f866082c52a89f1df93227c7fe4889f0dcf3c27d143c169d584f85d89a13e1246484f85069c13e3c4e504f8f1b9813e17de404f8b5f9a2daff1f09c52fc7c2b34df1f440f27c7c7d0cef1f16f92bc7d6a3ccf1f0cad23c7c2ab4f71f08a72dc7c32fcd71f0cff25c7d47dce71f299f29c7c8664c71f7e4721c7d6cdcfb1f0b752ec7c58fcdb1f798f26c7c5eaceb1f618f2ac7c77e4cb1f1ff922c7dea3c145d798f85d89663e2fd6698f8bdd9263e119a718f8fa69463e111a75e8b0c7c3004831f0bab3f47c5bacbd1f7e673747c7ac49d1f16313b47c78c4ad1f0b813347c28bc8d1f0d513d47d143c2d9d5a8f86009aa3e159a4a8faf079ca3eb8aa528f9c9598a3e2f56428f8b759f23e18b65c8f85ed9b23e2ff64c8fbbfb9d23e1802548f85d89923e159a448f84919e23eb7ee588f8b4e9a23e3cba488f90209c23e2d92508f86e49823e2c6e408f84db9fc3ea3ee5f0f94cf9bc3e43324f0fa4879dc3e1362570f8f5899c3eb66e470f85ba9ec3e106e5b0f86189ac3e3c624b0f90be9cc3e3eae530fbc8798c3e8a1e430f85ab9f43e11725d0f84a89b43e108a4d0f85f89d43e3ec6550f86f59943e2f1a37f0a287c780ca44d790f8bfe9643e3e06690f84719f98a921f1df93887c7fe4a21f1f573087c2d5c821f52273f07c780cb66d5e0f86009b83e12464e0f8b409d83e3d02560f8b139983e134e460fa8fb9e83eb66e5a0f85ba9a83eb10a4a0f84139c83e4082520f863d9883e2cf6420f84d59f03e2f565c0f86dd9b03e160e4c0f84669d03e3e9a540f8f869903e2f1a1f62a207d203cf01f500f2c07c589cd01f7f770bd35203e197e700fbfbb85bfaa01f0c013007c2b34801f5c553ffbce4acbfef17ab37fbc2f6c9fef67f73bfbc5994afef1e65058a59fdeb7ee47f78bae9efde2f6e2040adfbde134d7ef09a5342252fde17fe73f78fff94fde18c263f78f4390fde170e7df78fa3977de2d8e6df786e3937de144e75f78b93957de194e65f78f53917de13ea79f7841a967de14a669f78ba4927de6b0271f79020969d2a3ef09c530fbc81dc83ef16533f7bc794cbdef0c2b377bd23dc9def0d793b7bc5be4adef09f5337bc5d248def5af73d7bd3cdce5ed5af785ff9abde18a64af78529857fae5ef0bff297bc7ffcc5ef7f77217bc5bfcf9ef15ff2e7bc327cd9ef0857267bc597ce9ef)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x617f8491905fe3cba7e7f8fce979fe80fe6e7f8b40939fe3d02767f86b0959fe16c2667f8fe3919fe40827a7fbcd3969feac2e6a7fa9d3929fe18f6727f853d949fe2cf6627f85f4909fe2fd27c7f84d5971fe1b566c7f8bd5931fe1552747fa04b951fe842e647f86dd911fe1736787f8583961fe128e687f8fa6921fe119a707f86ec941fe3eb2607f8f898f50280ff0c013fdfc2b34bf7f5c5537dfce4ac9f7f17ab3bdfc5bacaf7f0bdb33dfdeefc8f7f77f706d65eefe199a5bbf8feb9aefef34e4bbfab0b9cefea74e53bf85f498efe2fd243bfa20b9f6fe16ae5dbf8ffc9b6fe3d624dbfa4df9d6fe2d6a55bf8f18996fe3eae45bfa2729e6feedaa59bf84169a6fe90e6798ca4dfc20dce37f46bf0f2b546fe1a7e61bfa35f8223a837f1e673f5fc27dcbd7f0a77375fc311cd6ad4ebf8bef9dafe139e56bfab0b99afea74e7cd6a35fc2004f57f79412d5fc7f24d57f1753255fc2404e57f172b295fc5ea4c57f2199215fdde24dc6d7cbf85de85df2b97f09c5365fde2fc997f0cfd3a5fc7a9ca97f08ff325fc27dc897f1ed937365e2fe138a58bfa59f9a2fe3e8e48bf8fd79c2fe3cde50bf853b982fe3db242aca05fc2d3cfe7f0dcf2f9fc5fdcde7f09c5279fd7904ee7f79412b9fd4b9cce7f1e85239fca67cf67f17532d9fc7914b60d6b3fa6f485a3a967f0c01399fc2ec4a67f09c5319fda0fc867f1e913e9fc2644ba7f1e87369fc245c9a7f0c973a9fc2e5caa7f1e67329fc7b648a7f09f53c9fc248cb27f45a5349fc2ac4927f09a5389fc3764a27f0aeb309fc5bac827f09eb3f1fcc024bc7f0d67371fc5d9c9c7f09ab3b1fc5eacac7f0c6b331fc241c8c7f17bb3d1fc781cb47f08cd351fc7c34947f1f63391fc5c4ca47f0a23311fd37a410ad423f84919f0fe71ee5c3f86dd9b0fe17764c3f84d59d0fe1b56543f869d990fe120e443f8f1d9e0fefdbe583fb79c88b02d07f09f5241fd6b44e07f6df9281fc2694c07f6fdf201fd1694ffbf0c612fefc2e1c60596fdf8f9393f7e3e6e302cbbefc2ffcafbf1fff33efc7c848fbf71df3defc3374b7bf1f2735efc325c97bf1f3739efc7ebca7bf0a1f31efc2afc87bf177f3eefc23fcbbbf179f36efc294c9bbf0a353aefc5d24abbf09f532efd71548bbf392b3cefc8104b3bf17ab34efcbf7c93bf09a5247c5c77ea4de6adea8efc2f64c3bf0a3535225077e69320bb0bf6fc78f4bdbf1f0d05ca5bb7e18024edfa3bd82ec2edbf0cdf2b6fcfb94cdbf08df236fd1cdc1b857adf863d96b7e13560aeab56fd3cdc95bf09f5396fc2b34a5bf0923316fc2ffc85bf1fff3e6fd907cb9bf4b5f366fc2e9499bf1fa53a6fc294ca9bf1f93326fc2e4c89bf09ff3c6fc2a9cb1bf1e97346fc2adc91bf0a6f386fc247ca1bf09bf306fc7dfc81bf085f3fafc5bdcbebf1f6337afc241c9ebf0b073bafc26acaebf17ab33afc5c6c8ebf09db3dafc2eacb6bf167b35afdb5bc8f514b5f85669cd7e17fe535f8fff98d7eb43e435fbf2f9f57e13fe5d5f85539b57e156e4d5f85379d57e123e555f84df9957e3efe455f842f9e57e2dee595fae2a9a57e7256495f8bd59c57e1756515f85ed9857edade415fafbb82b32fcbf1fff2f2fdbe7cdcbf505f272fc267cecbf1f9f2b2fc317cccbf0a5f232fc371cf4bf0bc72d2fc2f5cd4bf08af252fc7dbce4bf0977292fc2f64c4bf08dd212fd9514f8bf5e852e2fd7b44d8bf3fb5262fcbf4ce8bf6c712a2fc35e4c8bf1725222fc5eacf0bf1f6b2c2fc33acd0bf16eb242fc7b6ce0bf167b30385417eeb3e605f8b979017e14ee7f9f85ec97e7e180a48eeb7cfc2ec49f3f0acd3bcfc248caf3f0a0d33cfc78dc8f3f0bef3dcfc5afcb73f1fbf35cfc7ddc973f08cd39cfc2f64a73f08dd31cfc5eec873f30213ecfdb764bb3f17ab36cfc2c749b3f0bdb0f8a5d67eb23e559fb4cf9967e2c3e459f8f8f9e67edbf2599fae2a8f902d33f0bb124cfc2b34e33f092328cfde27cc33f431f20cfc7ab4fd3f0b2d2f4fc368cdd3f0863274fc27dced3f0bd92b4fc2374cd3f2219234fcc064f53f09ab2d4fc7aacd53f0deb254fc3014e53f0919294fd1ea4c53f441d214fdcaa4f93f0bdb2e4fc7d34d93f08cd264fc5eace93f088d2a4fc7d6cc93f0bf1224fc5e2418c9789f85669627e155a689f85169227e15ee709f85ec9427e11ba609fbd379027e44327f1f980c97c7e3df66f1f84fd93c7ee37a771f84d595c7e1b56671f8bd591c7e2ff27b1f8f5596c7e12366b1f85ed92c7ed152731f844a94c7e1432631f8672832a2863f711f3e8fd7154ba3f392b368fc26949a3f17ab3a8fc2eacaa3f0bdb328fd187c8a3f0b873c8fcf904d489591f86309a47e188e491f85ec965bae23f0c01288fc2b34c23f5c55208fce4acfc3f17ab2f0fc2eacdc3f089b270fc2f6cec3f461f2b0fc5b24cc3f3e4117e45187e159a7a1f902097ddab43f0c01350fc2ec4943f0bff390fc7a44a43f0991310fc2bc4843f16f13e0fc2a5cb83f1e97360fc5e5c983f1e673a0fc2f64a83f08dd22225907e1762441f85ff9e07e3ffe581f84329a07e1b4a481f8bd29c07ecfde501f85789807e2de2401f8f439ffbe102e5fef854b9bfbe3d2e4fef8bcb9dfbe3cce57ef846e9a912cfdf0acd23f7c2ffcf7df1fff2df7d87bcd7df0d9f25f7c7e7ce7df085f29f7c297cc7df0bc721f7c2f5cfbdf08af2ef7c7dbcdbdf097726f7d37c4ebdf5e892af7c5faccbdf372122f7d9514f3df5e852cf7c5eacd3df6c4524f7c2254e3df091928f7c59ec800561ef85ff907be8dde7eef8b9797bbe17de6eef8b0f93bbe123e76ef8f8f95bbe3cee66ef846e9b7e28ddf0bff3d77d23bcb5df72ef3577c329c95df09bf23b75cbbe176252efbe7798bbe18c242ef84f8965baf9df0bb12e77c248cd9df58ef2677c2834e9df160d2a77c78dcc9df1f772277c3534f1df08dd220e563be9ade68ef85c3945ba91df0acd3877c2ffca1df0cc73077c5b5c81df086f3fb7c29bcbedf096f37b7c29dc9edf08dd3bb7dc6f4aedf55bd33b7db28c8db1) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa8c1848bb23062c6e88c185dfbc306cbbeb0c186ba9bf5ba183392b4860c5eadc1830bab2f9b683061802c0c185d8a0306138aff41e6a0afd061302df418f48a7d061322ef4185cbabd062f2ecf4184faa3d075682f741eda0add0610aed7418b7ca5d06aefee7418b58a9d063ff2c7418efca1d063ecefb418673aed06de7e0d66eda0c58153683618975a0deb7c2d61ab418491b2d068b4a8b4184d2bcd061bb2b3418b58b4d061ace93418bb3b8d0615d6a3418b75b0d0613d6834184d5bf5062f56bd418635b7506120e9d418bddbb5063c0ead41ad1f87d339a830acd46a0ed905ea831ead5aa0c33f5aa8309f554a0655061762e5418403a9506140ec54184d5a15062f56f94186f5ae5062f76d9418fa6a6506119ae94186268c9f352836e6d64a0c5a751283b14178a0c5d743bfdb1418600b4506138a91418b7cb85062f42a14184d0b0506170281418befbf9061756be418bd5b7906f31e9e41869fbb90616eaae419964b3906a74e8e4185f4bd906c37e17e8db20c3005ac830acd4b20c27d5cc834d575320d71558c83392b4320c5eadf4830bab5d20c796db4830bdb4d20dbcddd48316c95520c7b25948309c94520c3725e48309b75920c24b5a4839f814920e8905c483838122d268906138ac241848aa09062ebafc418bdbaf1062df2dc41a1ffa71061732ec4186ecab1063caecc41bca0a3106bc82f4418ba9ad106533ed4418bb9a51061632e441ce00a910673eec441cc20a11061246f8418fdeae1061b7ad8419ea0a6403308309c57420c248d5083177d6420c7f7510831e3d7820d875d60831f636820c284d208316c57020d435d408317596020c251500830d9b7fc0c7d5d7f0309ab6fc0cc6bc2cf19f8184e2bbe06d9aeaf819c7bb3e061b768f8185ddbde061356b78186d5b5e06107697818483b9e063c76a781e1c0b1e06122a87818baebee062f6ebb818b7cb6e063cae9b81a1ffbae06c482ab8186ecb2e06177a8b81af33bce062efab3818bacb4e0616ae93818f1eb8e06164aa3818b928ad3b870357ab41c0c26946c7dfd818566af6062c46dd81b166a7606de72ed8192f3ab606f9d25150e6c0c248d1b031f637ac0c21344811b5818f93b5606192e95818f9bb96063f5ea581850fb160611fe55dec2c0d72fdf303169d5cc0fc605b3031f274cc0c325dd3031f3754c0c7ebd93030a1f44c0c23fcc02df18184faac607fd02d181867ea4606134ee18185cba8606136ec1818f37a06062e3e7c54ff40e3a057d030c616f40c7a1d3d030b877740c7d1d5d0316c76740c7a9cf8a98e81c440bda07ad02b6818bae85e9bad03e6814b40c5d7416dde68185d8a9a06159ac6818491a1a073902fa8184feaea062bfada818bcba6a063bfeea818b02aaa061846ca818403a2a06140ef2818f03aca061356d2818bd5a4a0618d6e28186f5a8a062f76c28184f5a0a063e9afc818466af2063d62dc8184c48c9f339030c017640c2ec55903a4816640c260519030d817a40c7a45690309916a40c215d29030ab17240deb7cc311a4818baeb12063cba84818fcebe2062f6e67fedc40c2fc5b103217d3a87662061802e88185d8aa2061362c881bce387ac3110309c57840c7d0d610341bf6840c7b65210316f97040e7c05410316276040c245d010316377f80c26bd7e030def6f80c2efcf8a99f018600bbc061762af018566b3c0612468f01bf7fbdc06bbfeb701df00b5c062d5a97018f56b9c062bfaa7018efeb1c061b4e87018bcbbec062fbebb0185bab6c061a7e9b01bcc7bac062f56ab0185d5b2c062dd68b0185edbcc061976b301ff00b4c070202930184e7b8c06e55aa301e880b0c06162a8301840abf4061702bd01cc80b7406111a9d01dc80bb40617e2ad0186f5b34063fd68d0184d5bd4063f56b5018b1db54061b769501851db94063e9aa501854ab14063f6a85018fcabe4062e820ab0dc80c7e35b2030c310f3a66406119ae90186ddaa4061776c90184d5a24061b56f101841dac4063c767a2ce880c300522030ce57080c785542030b816080c58c412e981018ffc955fbfc030de536ab6f8061802de0185d8a7807ec02ee0184c0ab8061b02ce018f48a38061322777efb00c30056c030acd6b00c79752c031f9d7300f80054c03392b6300d9ffd0c0317ab7d00c5b2574030dc96d00c7f5d340316eb7500c2dd5540308376500c795d14035e417900de5056403299f6900c5d4d24030bb37100c5dcd44030cf36100c242d04031ecb7e00c5cad780321996e00e300538031ff97600c77e558030b576600dbcfc3ead8c0186d8bd0061762b40184e2b5006136294018f58b90061b22a4018f18b100618628401a68ebe0063eaeb8018f38b6006de7e980184a2ba00616aea8018692b200612a288018b42bc00617e2b00195a7b40061bd690018f869e5c3c0030c015000c248d800316814000c7a04ffff1fc72fffc8104dfff0b7527ffc31ecefff167b2bffd083c104d67ff860091ffe159a7bffae2a96ffe72566bff86d692ffe2f5673ff8b3294ffe3cca63ff85ed82c5287ff1e573effd37a41aad5dff85d89b7fe12464dff8f829d7fe110a55ff8b6b997fe2e5e45ff84b79e7fe408259ff863d9a7fe135649ff85ad9c7fed9fe51ff8632987fe3ff241ff8efc902fafdff0bb12f7fc248cddff70ff277fc7c14edff0c852b7fc25bccdff1fa3237fdb3fcf5ff0aaf2d7fd585cd5ff53a7257fc2fa4e5ff17e9297fc2f24c5ff4417217fc2d3cf9ff1ff92e7fdd3fc46516cff86ec933fed67e17f6ba7fc2b34a9ff175b327fc7d6c89ff0dab3c7fc5eacb1ff085b347fcad3c91ff0b6d045c5c3fe180250ff85d8983fef6fe40ff84c09fdfe1b025f7f8f489bdfe13224f7f8bcb9ddfe1562577f857599dfe1356477f863d88102f6ff0acd2dbfdc5fcd6ff16ad25bfc7ab4e6ff0da729bfc5f7cc6ff4ebf21bfd585cfaff53a72ebfc7fe4daff0be926bfc5fa4eaff51bf2abfc3004caff798f22bfc5eacf2ff0bab2cbfc5bacd2ff7e6724bfdcabc3d61717f8600945fe1762) (ReplayFast.packedGroup 6 0x8761d1b0bed861bbabb6185eeb6d863efe9b618b3fbad8614a6ab6186f2b2d8619aa8b61869dbcd8662c2b36184d5b4d8612922776c9b0c844dc6c361bd509068d8712c2c3618474a0d873ac2fd61eeb0af58611ba71c6eeb0c294cd6ad9d6185ffbb5862ffead618f3fb35878ac2f4a0c6b0c2005eac30db15ab0c5e45aac31f913501655861756e56185eda95866542415ee2b0c248d0ac30ba57cb0c7e9572c308656cb0c2e4d32c31f9374b0c7d8d52c37b4964b0c5a75c94189618566bc5861246b16185ffb45862ffe9161fcd0b85863cfea161ffd0b05861bca8161f930bf98610cabe6185c9b79863f269e618fb1bb986120eae618683b3986160e8e6184d5bd9861b56b6618bd5b598613b6966186ddb99861676a661845db19863e7686618b3dbe9861a2aba61b75cb6986169a9a618b4aba9861b5aaa61849ab298619aa8a61868ebf803e4c382615930ce4ada4c317ab4930c2eadc4c30bdb5130c7ced84c30cbb4a3060986ccf2fc6184a4af1861bd6dc6185f5a71862fd6ec6192a8ab1861356cc6186d5a31862f56f46184edad1861176d4618f9da5187a7421f14f230c36c548c30bff6230c5ffd08c31fff7c30c292d70c31e4b6c30c794d30c317537430c5f4d50c309336430c322d10c30ab37830c375560c3299f6830c7c4520c308917030d0ab540c317316030c2cc500c31ff120557fe86159abfa18b4eb7e8787429fa18bb6bbe87c942afa186f2b3e8737428fa1b33cbde861292b7a186f5b5e8617d697a18bf5b9e864aa2a7a184d5b1e861b5687a18bd5bee8613b6bba1845db6e863e76b3a0cdd0ce4add74317ab55d0c2ead97430bdb45d0c7cede7430cbb59d0c2c55a7430c0149d0c24d5c743167551d0c30845d99c3a1f250a0e86159afda1ae2aaf6861b5adda18f0ea76872b42eda1b33cab68617d6cda18bf5a36861b56f5a18bd5ad6861176d5a18f9da16832b43392b72d0c5ead4b431f3b62d0c32ed0b4309357f007e686159ab9a18bffb66878d4299a1d0d0ba687c342a9a1847bb268699a689a186d6bc6862cf6b1a18bd5b4686160e91a1ae69b2c83c3430a533e2a68686159ac1a18491a0686e38efea18529afa869aaedea1ae2aa7a868b4aeea186d6aba862f4acea18f92a3a862d7af6a19c7bada8612fad6a186dda5a863c7ae6a184d5a9a8686ae32f0e350fca850d430a537d50c7975754345a56d50c5e953543392b7550c5ead55430de56550c2f6cdd718aa186ec9f2fbe5431e5d38e36ca8617fed2a18bffa4a863ffee2a18f90a8a86e3bec2a18b3fa0a863cfefca186bfaf2861a4edca18b8ba72861a6eeca185d7ab2863fdecca18f9fa3286e94e0b9efa50c5d2569430c056a50ce3dd2943c3211c95792861246a4a185ffb1286174a84a18432be2861726b8a18fc9b6286e26e98a18fb1ba286120ea8a18683b2286160e88a184d5bc2861b56b0a18bd5b428615d690a186ddb82861176a0a185d5b02863e7680a186efbfc86ac2ebf21cf90b7c87da4216f6cf90c3005de430bb15790c2ffd9e430b4d4790c2235ee430ddf5b90c24d5ae430bf14b90d4e9dce4317e95390c2fa58e4344174390c30c5f6431ecf5d90c59d5b64316b14d90c28548d91eb218bffaac8611eecb21adf3a2c861bb2f3218487acc869bd2084ee990c58f526430b957190c2155464316e504f070c861b7683218bd5bf4861356bd2185d5b74862dd69d2186f5bb48644529880d690c58ed9a4336992aab6348687fe0a56fa90c33356a4316536a90c2d4d2a430cd37290c794d4a4317536290c2b4d0a4316737c90c30ad7243172b6c90c352d32430be97490c866552430dc36490c2f0d1243081d7890de3941059b121bd37b448615ea912185c6b84862e92a121a1e4857eb82430c0545106048617b24066ff10c2bdd7c431f776310778862ca69e2185a9bb88619a6ae218f29b38862ea68e218569bd8861856b6218b95b58861a96962190cc91b7bcc430dc15310c21041201c6218ba4a50830c430bb17d10c2ffd744317ff6d10c27c534430d277510c229d54430aa76510c5d2590418a218ba4bc887d6822880d910c2cc5a44317314910c3345c44316d12beb68886149ec2218517a0886118afc218566af0861246dc2186eea70862fbaec21bd37ab086149ecc218517a30862df6f4218634ad0861356d42186cd85d6328431fff7210f20854843099f6210c5e7d08430c5f7c10c297d70430dc76c10c2f1d304308177410c2f5d504308af302672086146a8821c2c0bc0876b02b021ffe0b408618c290218f43b8086170ea0218fa3b00862d8e80218f539577bff8309c55fe0e7f05bf831ed94c6067f061802efc185d8abf073382cfc18540a3f062d02f7c18f40adf061ac2d7c185b0a5f062ec2e7c18f78a9f062c4ec7c184d3a1f061b4efbc18623aef0613eadbc1b226a6f062d3aebc1db40aaf06138acbc18491a2f062df2f3c19020acf06122ad3c1f000a4f0618f6e3c1853da8f062cf6c3c18fe3a0f06a74efdc1b4b2af706ac2eddc184d5a77061b56edc18bd5ab70617d2cdc18bf4a37062c76f5c185cdad706160ed5c18554a5706812ee5c1a10ba9706bb8ac5c1bf6fa1706128ef9c18f3eae7063ec6d9c18b6282d6333830c0174e0c2b355383c2c164e0c599513831e6578e0c2595638309ad68e0c5f9d2383172f70e0c37bd4383171f60e0c7c7d03831f017f60c79dd7d83544d6f60c27153d83169d7760c27d55d83423f6760c5d751d830c9f7b60c5be56d83080f6b60c2ec52d830b117360d89054d8379416360c263d0d8317537d60c3765758317736d60dc55d35830b197560c241d5583217d6560c26ad15831f097960c25c565830a6b6960c58ed258361d77160c278545831fdd0fca70b07b18282c184f3bf3062daebcc184d7b73063cde9cc184b7bb30614eeacc184fab330729828cc18600bd3062f42b4c184d0b530656622040ca60c2715c983f8c15260c5be5898361ff4260db3fc8a05f8c185b7ae3062c0a5ad0ec60fa305318309f520df7a3074182))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe551b736a95461662c5518b98a15471ac20adefca8c271572a39e516ca8c29dd32a3c62174a8cebe552a3164964a8c292d12a31e4b78a8c352d62a31e5368a8c5d4d22a30ad370a8c24cd42a30ab360a8c334d02a30b317f28c5cc57ca38d610557779461bb28d20cf28e6305dca309c55728c7b659ca33af94728c292deca31e4b5b28c352daca31e534b28c5d4dcca30ad35328c24cd8ca30ab34328c334df4a3299f5d28db9b5b4a30b314d28c5cc5d4a34fd75528e358594a3b2514528d1695e4a30dd93ceb6c94611ea08dee928c271524a30b5f7128ef6441aeda2518600b09461762825184e2bf14617febc518bffb71463ffe9c518b2abb1477f22ac518b40b31463d028c5186b0bd1462ec2b4518f78b514613e2945185e3b91461a4ea4518453b1146154e845186d3be147bc22b8518529b6147a0a298518623ba1470c42a8518f6cb21462c928851d388bc147ea42b051dd8887f1ba0a30bd94828d2d15c0a308dd5028c248d80a369a54028c7d8dff236ba923d26fe4617fedf918bffa7e463ffeef91fdc8abe461b3ecf9185cfa3e463f3ef791842fade4614bed791840ba5e4617aee7918457a9e463edec7918feaa1e4614a66048fdc8c2ec577230bff6dc8c5ffd3723de1175c8f964557230af165c8c5bc51723171779c8c2a5d67231e9769c8c5e5d27230a5371c8c27154723dd9161c8c5a7507235b577ec8c799d7b231ed95388776475b229d9185ecbb64611ba47e4d6c8c27159b231e6746c8f1885eb231ed95ac8c5925ab23f5214ac8eec44182de59184e2a964617fec5918bffa16474322f9918b97ae6463fded9918b0fa6646123ee9918f8faa64614a6c991f0c8a26463ceef1918f6cac6474e22d191fa90a46477bc2080ef0c8c2f64c42da19185ffb06462ffe8191f148bfa462daebe918f1bb7a461a6e9e91845bbba46156eae9186dbb3a4614a68e91cd48bda46106eb69184e2b5a4611ea9691eeb0b9a4611d2a6918f6cb1a478c428691d388bea462c92ba91fa90b6a4776221fd6cd48f2a45d52308e95548c27d5bac1ca9184e2a2a4614aef2918f6caca474e22d291ef10a4a477bc21e56f148c2ffd4523a9116148f7245052309ff7e48c29bd792309bf5c887724617629c918491bb24614a6ac91df88b3246141a8c918b06bd2463c1ab4918bb1b52462d7e94918fdfb924619e2a491c848b12463c1e8491d448be2463eeeb89185ecb624611ba9891bb91ba246e346ff10d448ef78591234de94448fd485e1231f8f5848c5a75a1230dd9290164246138ae091866ca824615b2c0918f6ca02469eae1f76ff88c3694dbb1bf11c588b7c4610de9f1184b7bbc4613eacf10d788c30149d45cf11a301a3c46138af711f588adc46837ed711e310a5c462c92e711c388a9c462d3ac711f2308ebe30e23f5217d88c2abd762369656d88d4e9d362377e705f47ac4617b2ab11846eb2c46180a43fcc588c2715e6230acd5988c248da623b9114988c598dc6230b2d5188f3445862362294188fb445fa2308dd5e88c27ddba23f5214e88ef784111ded1184faa54435a2317493fd673446138a8d118b4ebd44613eab5118447b54462db29511c288b94478c42a5118ba4b144617b27facc288c2715f2231649335e6e44613eace10ec88c336532230bd97488c3765bdc1a91185ffb24462ffe89118b3fbc4463cfeb11186bfb4446175e91118f9fb8446f54ea111df08b044619b281118fd2bf84617b2eb20df08fa044b7cdde1185ffa78462ffeee1185eaab8462faa1e7ee708c248d1c230bff7b08e2b856c23a9e16b08e20452c230ba57308c7e954c2308656308fe0450c230a537d08c2e4d74231f936d08c78fd34231f637508c241d54230b076508c7c1d142309ab7908c5ead64230c6b6908c2bad242309db7108c2ead4423167b6108c206d042357877e08c271578230bff6e08c5a753823de217608eef85582316f76608c7b6518230bff7a08df99d6823e4116a08c7b3d282366bf06ef790461802a411b76fb10461aa28411ae3887ac3f0230bff5c08c5ffdb0231e7f4c08f0045d0230a7d5408c59f590236ad32e696204617fef0118bffac047bfc2d0118f3fa40478022e011adf3a804619b28f60e008c2715002371c77ff0c5b657fc31ed9607077f86138a9fe185ffbbf86b8aaafe1ccf0b3f863c7e8fe1edf0bdf8619b2b7e18f6cb5f862dee97e1ddf0a1f83cfc3956153f0c5ead8fc317eb38fc61f862e92fbe1f9f08e3db77c36d6f056676f8767c29be18ba4baf867256abe18bd5b2f8617568be185ed95e1be7c30c05173a6cf86159ad3e185ffa4f862d3ae3e1ef10a8f8707c2c3e1b6b785bdb07c30bff7ef0c5c3d7bc308016ef0c36c53bc30bff76f0c5ffd5bc31fff66f0de5051bc35e417af0c5d4d6bc3299f6af0c20cd2bc3168b72f0c37554bc31f1162f0c22450bc30ce17cf0c2b8573c309016cf0c2f843ce199e1a12aba7862f4ad0c0d4f0c2b3593c3092344f0c2ffde3c317ff58f0c2775a3c31f7f48f0c59fdc3c30a5350f0ebb8583c37a6f40f0e2a85fdc30cd95f70c2f65bdc30a4f4f70c2bddddc34de905876bb861762cee18b7da3b862bf6f6e1fd70adb861356d6e18fd5a5b86189ae6e186f5a9b863f76c6e185f8a1b86ccf22eacfd70c5bed75c315fb6d70c26ad35c31fab7570c37ad55c31fbb6570d99e43e998ae184e2bcb8617feb2e18bffb4b87fec292e1866cb8b8615b2a2e18b6cb0b863db282e1ce70bf3863efebce18b3fb738614a6b120ce70c2ec5d9c309235670c2ffd99c317ff4670f0385e9c31e7f5a70c5bdda9c3164f4a70c2e35c9c3f4a15270c329589c308654270c2e4df1c31f935c70dc4ddb1c31f634c70c241dd1c30d075470c26ad91c30dab4470c36ede1c3161b5870c2d35a1c3088d4870c2fc5c1c31e115070c30c43f11c0e18bffa0387bac2090effb0c2ffd7ec317ff6fb0e5d853ec30b8d77b0c59fd5ec31e7f67b0dc71d1ec317ff7bb0c23756ec320416bb0fc68411ed97618566b9d861246a76185ffb1d862ffe) (ReplayFast.packedGroup 6 0x1f750feb6b9c63ffece71e338a39c6178ef67186d3ad9c6146ad671d338a59c70c42e6718fba87f1b4ce308dd2aa2719c63ffe8671e938be9c6115eba7184b7b69c6146a9a71f938ba9c617b2aa71846eb29c68c068a718602927f3e4e3c6215938c7dd4155dd2718600a49c6138ae2718566a89c63ffec271fc38a09c62ccafc718f32af1c612cadc718fb7a71c63e3eec718f80ab1c6146acc71e238a31c63ceef4718f6cad1c62e92d4719c95a51c7bd82e4718bd5a91c617b64624e238c2f6508e308dd25627e1c63ffeb871cc38b61c614be4a48cc38c2b35d0e30a355438e81c590e308e94438c2f65e0e3dd615838c2cb5a0e309c54838c2375c0e362295688681c700e2c071bfecb188300e35c554cf07fec68072392adfd8c2715bf630bff4fd8c5ffddf631fff57d8c31859f631e8747d8c2e1def631f475bd8c5b1daf630dc74bd8c289dcf63092753d8c5c9d8f630ca743d8c7a9df7630a535dd8c28d5b7635c554dd8d355dd763fdb155d8c211d976389b145d8c7b65e763272959d8c20cda763175349d8c8105c7630a4751d8db10587631e4741d8c3764b88dfdb185ecaf6c65102ddb1af7ca76c6e192edb1a1ecab6c6180a6322e6d8c2ffd1b6317ff7ad8c7ffd6b63fab16ad8c31852b631e8772d8c2e1d4b631f4762d8c5b1d0b630dc77cd8c289d736309276cd8c5c9d33630ca774d8c7a9d536377df64d8c294de36189b1ff5882713e36309c558d8c27d5a363b63148d8c211dc3631ed950d8c291d8363deb140d8c9ca5fd6308495f58c59252841deb18666a7ac62fa6eeb18419abac63ca6ceb18ba9a3ac61496f6b18695adac612e6d6b18b15a5ac6697ee6b19d7ca9ac64332c6b185f4a1ac6103a0dc2fd58c271575630bff6d58c5ffd35631fff7558eca855563a2516558f52c51563167f7958c79fd65630d7f6958c349d256317177158c34dd45630baf6158c7fbd05631f3f7e58c2e7d7963ecb16e58dca1d396367a93b237b2c6138aacb18bffb32c611ba8cb1c7b0bd2c63db208f6da58e048411edd4b18491a52c617fee4b18fffa92c7b662c4b185d2a12c610caf8b18529ae2c61726d8b18fc9a62c613fee8b18553aa2c63d2ec8b1855ba22c614def0b1848fac2c6137ed0b18fbfa42c610bee0b18fb1a82c6120ec0b18583a02c63e0eff3184d5afcc62f56df318635a7cc615d6ef3185d5abcc62cf6cf31840da3cc69e6ef73184faadcc6138ad73185ffa5cc77662e7318b7ba9cc63db2c731fd98a1cc62d3a2fdefd98fd4851821bb31ddf0a5583b66309c54d98c2ffdd6631fff5598f98c5966309ff4598c2a9de6631e975998c2adda6630a6f4998c247dc66309bf5198c7dfd8663085f4198fd8c5fa6316f75e98c7b65ba6317494e98d3cddda6309f55698ce4ad9a63170f4698c5eadea635e415a98c2eadaa6316eb4a98ca67dca63c1315298c2ffd8a635a2d4298c5a75f263f5215c98c377db26308014c98c3005d2630bff5498d4e9d926366bf4498c5fa5e2631ecf5898c7f25a2631ff94898c2405c2637e675098c5b048d91c13185ffa04c6bc82fe3186efaf8c6d2cade318598a78c62e62ee318fc8ab8c71ac2ce31a9e8a38c675f2f520fb18c27d56c634f376b18d71552c63bbe173f0798c63ffea631dd18b18c61b3e86318fcfbe8c614bed820dd18c2b35b4630a354d18e5b45d463a4315518c2f65946392314518c22b5e46308a75918c2a5da46308dd37ab648c6138ae2318566a88c61246c231c618a08c62d5afc318f56af0c63cc6dc3184b1a70c61b4eec318bcbab0c6165acc31846ebd4431863e3d17a18f50c5686308dd4e68750c611ba9431a3f2b90c6198eaf10d218c2ec5886309c54218c2b35f06309235c18efb45b063abd14c18c3775d06317dd5418c358d90630b634418c229de0630a975818f6445a0637a6f4818c2bddc06316fb5018c57ed80631ed94018c26adffa31fab5fe8fd485bfa309f54fe8c37addfa30d9b57e8c7eed9fa3fae147e8d99e5efa308cd5be8c2235afa309df4be8c2fc5cfa3696553e8d4e9d8fa3178943e8c2e25f7a317e95de8c2fa5b7a308d94de8d025dd7a3421705276af47c7a2cbd1e9e8a2f478c42f3d18ba4acf4613ea584ee9e8c271527a3164941e878f461762a3d18578b0f462de2dd90c1e8e7745fba30c475ee8c29ddbba31f77554867746138aedd18f6cab747ea42cdd1dd88a3747a3a2f5d18f29ad7461496d5d18695a57463f8ee5d18557a9747d3a2c5d1856fa174615def9d1cce8ae747e3a2d9d1ef289169333a3f251212a7a74611eaa9d1d928b2746edbe89d19de0ac883e3a35c5558e8c7f5c4081d1d18400a47461266e1d18b39a87461662c1d18b98a07462fd2fed1f31082fa37da309c56f68c248d3da316637768c798d5da3c6216768c27dd1da316497b68c7b656da3f5216b68eec442fbd96d18566b9b461246a6d18b4eb1b47e5a286d18b56beb463d5abad18b31b6b463cc69ad184b1bab461b4eaad18bcbb2b46165a8ad1fa8882713e5a3ccd15968c2f65a5a3c2d14968c229dc5a30a975168c30149205c2d1ce68a0b47b9a2fcd18663af34613ceaf10ee68c27d495899cd18f13bb3461a2eacd186029dc8b99a30bb14668c2715e9a30acd5a68c248da9a3d2514a68e8d45c9a30ddd5268c5f7589a30d634268c2d8df1a308a75c68c2a5db1a3d9114c68c844dd1a361bd5468c2bdd91a349034468c5bede1a315fb5868c7b65a1a33af94868c5c95c1a309f55068c26ad81a31fab4068c292dfea3164b5fa8c792dbea393614fa8c37addea30d9b57a8c7eed9ea31e5347a8c354deea317535ba8c2335aea317d34ba8c582dcea30c8b53a8c5bcd8ea30ab343a8c5dcdf6a3172b5da8c2235b6a3299f4da8c8665d6a30bf155a8c2e2596a308d945a8c293de6a36b8d59a8c2845a6a31ff949a8c7915c6a36c650b6768d46138ac351fca8a0d463eeefd518f6caf54675f2dd518525a75463c96ed5186a5ab5463ca6cd518ba9a354615a6f5518499ad5461566d5518669a5546533e)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1ea96e24c2ccd389309017624c5d4d58930ce16624c20cc2e218c498499bd1261a16b44986c5b512618969449b2b285cc3c89309235224c25f588931e3d4224d0d5c3ec5f849a024ae126c3a2d8498499a61261b1ae849866891fa3509309c56424c5b643e1d884986d8bc1263c46b04985ffb41262ffe90498fffb8127b512a0498f02b0126120a80498682bfe262e0abf898ba3b7e26118e9f898573bbe263dceaf89856bb3e26125e8f898697bde263e5eb7898f57b5e261b5e97898bd7b9e2618dea7898b37b1e262f6287898438bee262e46bb898451b6e2614a69b89851abae276d12ab89b00bb2e27d3128b89d9c4bce2619b247e4d9c4d1f95a7130bd949c4c3765c713b18951c4c31dd87130a8f41c4c2fddfb1379415ec4c5d4dbb130cf34ec4c7bcddb131ecb56c4c2f2d9b13378146c4c3385eb13e5895ac4d9eadab1316734ac4c794d1d11e58985ffa96263ffec5898f4ea1626133af989845eae626107ad989852ca662619d21698f4c4c271553130d7964c4c5be51313450378c4c2f6418edb1898400b462617b2918986ecb862618eea1898547b062617ee81898508bfa26f282be898ba9b7a2619e69e898f79bba263d96ae89862cb3a26f2323780c744cb005ed131ea924eb6da263e42d689b00ba5a26c3bee689a8efa9a262f4ac68984d2a1a2618eefa8984faaea261542253eed44c2ffd351317ff7544c7ffd5513cc896544c299515131ec77944c2f9d651309d76944c2cbd2513176f7144c27bd451317ef6144c307d05131e1f7e44c2c7cdbbdbc898fa6b7226119a9c898fc6b2bc3d9130b8d5644c37942ce9cc8985ffa32262ffef4898fffad227fe12d4898648a5226130ee4898433a92262dcec48986f3a12263fcef8898f0bae226162ed889844ba62262d2ee88986cb9b77b51135c556444c8105111349df7844f4225611317a57fd874226e4de302cc844d7155c11328815044d7be5811370c94044d8c8c87b1ff0984e2afc277fe2df09eb84a7c261aeaef09e6d8abc262df2cf0984faa3c2617fef7098bffadc263ffecb08eb84c27152e130bff7384c5ffd4e131fff6384fa0250e130d797d84c2895761316f96d84c7be536130cf97584c7de55613bd096584c59fd16131e7f7984c35fd661309276984c349d261317177184c34dd46130baf6184c7fbd06131f3f7e84ed2c4173dbd0985ffb74263ffe9d09e604bb4270a12ad0986cfb34263f3e8d09842fbd42614beb50986e3b5426178e950985ebb9426115ea5098fb7b142614a64a48c284c2ffdf213c9095c84c2a9db2130da74c84c311dd2130a355484c294d4ce1c90985ffa24279012f109c084ac426170ed1098b6ba44263c6ee109845ba8426156ec10986dbb758302130bff7f04ea8257c1309ff6f04c29bd3c13091f7704c26fd5c131f7f6704c5bdd1c131ecf7b04c58bd6c1317496b04ed8c52c1390097304c241d4c130b076304c7c1d0c1309ab7d04c5ead74130c6b6d04c2bad34130bab7504c206da411aa098529b2827fc428a0985ecbc827c412b2098f53a4823a413222920ef6482611ba75fcf104ef02544131f476104c5b1d04130a277e04c5c9d6c61bc09846e9240bb8130bb14e04c248dd8130a0d5604c58341a99cc098600a30261762f40985ffad0261302d40986c0a50263d22e40984c8a902615e2c4098b78a1026152ef8098f4bae0262f2ed809e404a602614a6a808f404ebfc59b61a809e4b8b1883901317ff4404c7ffde013d0095804d3cdc173dd009a79bb0023201309237004c7e4d40130b930fb17002617fe80098bffbffc6186a1e7edff8c5ffdbfe31f214ff8dc77ddfe3092759506bfc61246cff185ffa3fc62ffef7f18fffadfc77f62d7f1f678a5fc613fee7f18553a9fc63d2ec7f1855ba1fc614defbf1848faefc6137edbf18fbfa6fc63cfeebf1842faafc793e2cbf185d2a2fc610caf3f18fc9acfc61726d3f18fb1a4fc6120ee3f18583a8fc63e0ec3f184d5a0fc62f56fdf18635af7c616d6ddf18575a77c61b76edf185d5ab7c61036cdf1daf8a37c63c7ef5f1841aa57c36be30bff6af8c2dd41bbd95f1fcf8b97c6111aa5f1bf33b17c7310285f1f208898b3f3e30c015cf8c2ec5b3e30b4d4cf8c7e35d3e30bf154f8fabc4fccdc9f1841aa27c6b8aaf1f18ba4ac7c6138ad1f185ffa47c67256e1f18bd5a87c61756c1f18b75a07c63e76fef1865dafbc77662def18b7ba7bc63db2eef18600abbc61762cef185ffa3bc6126af6f186efadbc616ead6f18f1fa5bc7c5e2e6f1bf33a9bc7e5e2c6f1e578a1bc6119afaf186ddaebc61356daf186f5a6bc617e2eaf1cc40aabc63ca25c70e578c7c3515e3088d6e787cbc61862b2f18fc6b4bc62cea92f1840a8c223c5e30bff5178c77e585e31ff94178c58bdf9e31ecf5e78dbcfc2e1ddcf185d8a73c771020922f678c5ffd59e31fff6678e7dc519e3167f7a78c35fd69e30d276a78c5c5d29e30d377278c2ebd49e31fef6278c7cfd09e30b9f7c78c30d571e388f16c78d734d31e30b077478c5ead51e3167b6478c8105802188f184e2bc3c62ffeb0f1f078b43c6e38e90f1bfd39b81bc1e309c55078c5ffd81e308dd4078c23ddfee31ed95fb8d6f9dbee30dd9363467dc61246ef718fffabdc614a6cf71ceb8a3dc61ac6f77185b1addc6114ed771854ba5dc63f3ee771851aa9dc7b6e2c771bd37a1dc619b2fb7185ecaedc766e20af6edb8c5bed36e309ab75b8c37ad56e3667965b8f8dc516e3163f79b8c2dd413bdb37186ecb4dc6161e9371b1208293bc6e30bb151b8c5bed86e315fb41b8feb85fae309ab5eb8c7eadbae31f8d18d6675c63ffeed71dab8ab5c61a2ecd718fdfa35c61b3ef571851abcf436ae30c016ab8c2ec52ae31fff72b8f45c54ae3098162b8c36050ae31e917cb8c264572e30af16cb8c205d32e3179774b8c28d552e3f17164b8c2f6512e3c12125627c5c78c42b1718fba8305ba2e31fff48b8eb9c5c2e31f8750b8c5b5d82e30bd740b8c36ddfce30a355f38f7585bce308e94f38f1885dce3) (ReplayFast.packedGroup 6 0x98698b81ba1a6a292a86986d6b21a6179e88698621bc1a63c8ab06985bcb41a62d5290698fb1b81a6455ea06990beb01a62ea680698f8495e93ff53efa95fd4c33ddbf531f774fd4c211c837defa9d194abea74f52cfa9863fa3ea6174ef7a9864fadea62f4ed7a9842ba5ea616dee7a9857fa01c34f538ba963d4c5b1d0f5309c77dd4c5f9d7753172f6dd4c2fbd37530a1f75d4c5d755753462565d4de2dc8b498ba986d8bcea72752b3a98538b4ea6144eb6a8c9d4c2715c7530ccd51d4c788d87530bff41d4c5ffdfb531fff5ed4e8ca5bb53dea94ed4c2b75db5316dd56d4c7b759b530aa346d4c7c9deb530c975ad4c7ebdab530abf4ad4c7b35cb530dcd52d4e7d258b53c62142d4d355df3530af95cd4c5d75b35383b14cd4c343dd3530c4f54d4df0dd93530d9d44d4c7d2de35308cb58d4c794da353175348d4c594dc35308b350d4c2bcd8353083340d4c5a2dfd5321af5f54d9ba47b55dea985d8a7aa79d52eea986f8abaa63c0ab6a8e754fdaa51d530d1779e87daa7ad52b6a98698b1883ad5308c74b54c7b9dde51e6a9d194a9aa7b552c6a9a6aba1aa6b8aafaa9b0c4aeaa7e95245a4ed54c2ec535530acd7554c248d55530a0d6554c583515531e0d7954c5dc565530cf16954f702525530dbb7154c2eed455309ab6154c36ad0553096b7e54c34ed79530c7b6e54c59ad39531e3b7654d86255953d0916654f62a519535a0306d67d2a62f4ab4a98f92b52a6134a94a99c95b92a671eea4a9caa0b12a62f5684a986ddbe2a61356b8a98483bf603b1530b116990662a63ffee8a9d194aa2a617eac8a98613a22a62c4ef0a98b0bac2a6122ed0a98b1ba42a6135ee0a986f7a82a6117ec0a9865fa02a6177eff2984cfafca610fedf29851aa7ca62beaef298566abca61246cf29d194a3ca6b8aaf729a6abadca6c312d729a2d2a5ca62f4ae72984d2a9ca67256c7298bd5a1ca617b6fb298503aeca62c46db298511a6ca6c59aeb2992f3aaca62e06cb2986d6a2ca61886f3298fb1acca6120ed32984d5a4ca61b76e329bf508233346531e236194c2ffd065317ff7e94c7ffd7a531f436e94eb8a53a530bf57694c5a8d5a530c276694c589d1a5316177a94c245d6a530c376a94c58dd2a5309af7294c7bbd4a530def6294c5cfd0a5308bf7c94c32fd72531ebf6c94c2efd3253099f7494ddf7d52530a536494c28d51253c1297894c3365625317a56894c2f65225317777094d977d42530d7538eb704a684aa812986babf8a68fcabe2984e2b78a6ad329e29846ebb8a6e3ae1776d714c20059c530ccd4714c2ffdec5317ff5b14c7ffdac5390294b14c7d25cc5308c95314c33258c530d874314c5e1df4531fa75d14c319db45308d74d14c335dd4531ed75514c375d94530a374514c24dde4530b375914c5cdda4530cb74914c5addc4531eb75114c294d84530a354114c27d5f8535c555e14d355db85394294e14c7c85d853cc295614c8104fdf1cc298bd2a30a67256f4298bd5ad0a61756d42985ed9187b285309c57214c8105485383b16214c255d085316577c14ddaa57053a0c96c14c2f6530530c577414c5be550531ee96414c59cd105309737814c794d605317536814c22ccb881902984e2b80a6199aa0298f11b00a617fe80298bffbff263ffebfc9fba4b7f262f9a9fc9866ebbf261546afc98593b3f263e4e8fc98f8bbdf26192eb7c98f9bb5f263f5e97c9850fb9f26157ea7c98bbfb1f2611fe87c9853fbef262f3ebbc9bbefb6f2614a69bc9851abaf27de92abc9c5e4b2f262db20d0ec5e4ff725e7930d7559e4d7155a7934d5749e4c8105c793a0c951e4c2f658793c62141e4c7dd43dbdfdc98566af7261246ddc984faa7726b8aaedc9d690ab7269aaecdc99020a37270762f5c98627ad7261a1ed5c9d064a57262f4ae5c98f92a97262d4ac5c985eca17267256f9c9867bae7273e92d9c9e310a67262f56e9c985d5aa72617b6c9c98f9da27261976f1c9a30fac7276592d1c99c7ba47261b76e1c985dda87261356c1c986d5a07261076fec9869dafb26120edec98443a7b278d92eec984beabb263c7acec98b1ea3b263ec6f6c9e6c0adb261b5ad6c98426a5b263e3ae6c9866aa9b263d2a0d14e364c2b350d930c7d7d64c5af575936f396d64c36b535931f0d7564c304d559308e56564dbae5159357457964c2d547e11b2c98600b4b26159a92c98491b8b261abea2c98508b0b263dbe82c9849abf327c192bcc9851fb732779129cc986ddbb3261356acc9841db332611f68cc98483bd327c892b4c9854ab532618fa94c9cc64b93262f7aa4c98fb1b13261a3a84c98ff2be326fdbeb8c984bab632619ca58c2cc64c248dd1930b135464c7c4d91933f1b4464c79d5e193caf15864c5d45a1931f094864c83c41661e0c9aff48271341935ef96064d8a1d019308fd7fa4c7df57e9370c96fa4d289487b19f498424ad603de9309c557a4c35e59e9316f947a4e552419edf74984e2add26199ad7498f11a5d2617fee7498bffa9d263ffec749c424a1d263f9afb49867eaed2615fadb498f7ea6d261946eb498b53aad26134ecb4984cba2d26172ef34984dbacd263cded3498b8fa4d262f7ee349867fa8d26139ac34985e6a0d261a46fd498f7faf52612fedd49862fa7526efbeed498529ab526146acd49d424a35274a92f54986bcad5262df2d5498f7ba552617b2e54984faa42234a9309c562a4d405d0a9317a57ca4c7c9572930bd96ca4c376532931ef774a4f188552931e4f64a4c7c3d1293164978a4c27d562935c5568a4d355d2293392b70a4c5ead42931f3b60a4c32ed0293be497f24c7dd417bdbe499020b79276c929e498bafbb926986eae498598b39262ea28e49849abd927d9126636db24c36c5ac9309c54b24c2845cc930bdf5324e31258c931e534324c594df49308b35d24c2bcdb49382494d24e2925d4930b455524c79c5949320f1390162927f092f24984acac926127ed249859ea49277912e24986dda89261356c2498483b9123049308017e24ddf9d7893))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8f99d88c87dfbef330bff5bcce8ca5af3393994bccc7d25cf33178753ccc319d8f330cd743ccc7b5df7330a375dccc32ddb7330bb74dccfca65d7330a3555ccd715597334d5745cce2465e733618959ccc588da73309a5506464e6617fee399d88ca8e675632c3998553a0e663d2efd99855baf66614dedd99848fa7666137eed99f94cab6669e6ecd99ae2aa36671232f5998b02ad66732321622eaccc2ffd2b33f99972ccc5a5d4b330cb762ccc31bd0b331e1f3bef7e666146ab999e74cb66673d329999ff4cba6674332a999e8ccb2667511289998f02bc6662dceb19985979df7ba3330c9148ccc7b9dc3330be73bef6866614cac19986f3a06661a5e77deff4cc261d7d3308c76f4cc7b1cefbd9e998433bba6615aeae9984eb9df7b9d33a329474cc7d25ed3317875b4cc319dad330cd74b4cc7b5dcd330bb7534cd71558d338919434cd8625f533cc295d4cd18b5b53370c94d4cd0f65d5332fd3554cd2315953317ab454cc5fed1cd1f2998400aca66138ad2998666a4a6617fee2998bffa8a674652c299cf8ca0a663e92fc998464af2661992dc998564a72662f0eec998633ab26619aecc998f6ba3266126ef499865bad266176ed499851aa52671232e499ae2aa92669aaec499b0c4a12670762f899a316ae26612aed899bb54a62667256e899d064aa2662f56c89984d2a226617b2f0998511ac266c59ad099862ba42661506e09992f3a8266a292c0998baba026616f2ff198f22afc663dd2df19924482ee33e3317ff778ceac655e33bb19678cec4651e330a7f7b8cc25fd6e3309276b8cc349d2e330b17738cc5c5d4e330d37638cc36bd0e330baf7d8cc5fbd5a31bb1985ffb6c663dfe9b198f0fbac662efed318d58cc2ffd963317ff458ce8ca5e63315ff598cec46416fdd31985ffa4c662ffee319c68ca8c663cfec3198493a0c661a4efd19858baf4662e2edd19869ba74661b5eed1985d7ab4663fdecd198b9f93a6b1a330bff7a8cec4656a330aa76a8cc7a5d2a330ab7728cc29bd4a33091f628cd3cdd0a335c557c8ce64657233ebe16c8cc3695d2319919a9db82b33d2334f37548cc7bd5923317497fd862466100ef119acfc8281b6233f5e9688cc2f6522331635708cc2ec54233a329608cc27d50233ce197f0ce98657c331ef16f0cc27c53c3308a7770cc369d5c33cbe90bd37386617628e19d194bd86615e2b6198b78b5866152e96198bcbb986797d20856d30ce8ca58c33ea19430ce2065f433172f5d0cc2fbdb4331f1f4d0cf2fa4193dea1984e2aa866159aca198491a28663ffef219d194ac866115ad2198556a486619bae21984eea88661bbac21986b1a086616c6fc198b93af066112edc19860fa70661a5aec198631ab0663f3ecc198b7fa3066f4def419d374ad067c6e2d4198502a50663ebae4198b7da906613f6c419a00ea10661356f8198bd5ae06615b2d8198ffda6066140ee819d110aa0661446c8198b5c85d0b1033a329780cf8fa56033efe9680cc5b5d2033096f700cc2dbd40330a05600cc7d75003317497ff4c8ca57fd30b5b6ff4d040d3fd328a93a517bfa6159aafe98491b3fa746528fe9edf4bdfa63d5ab7e98f31b5fa63bfe97e98502b9fa63ebaa7e99289b1fa6100e87e984d5befa61bd6bbe9b33c97523b7d3a3294df4e2fa5d7d31e3755f4c5edd97d31f5d256262fa74652f3e9aaa2acfa63ebad3e99440a4fa618fe5c54f1f4c7ffd47d3099f61f4c367d07d3179f7ef4c317d7bd30a5f6ef4c371d3bd31fe776f4c2f5d5bd31f2f66f4c22bd1bd3176f24447d7a6138ab5e9cc54b57a7f3d295e98f6cb97a62ccea5e98b3bb17a618ee85e98698bf883f3d30acd5cf4c248db3d31fff4cf4e8ca5d3d3b0e954f4c22b593d30aad44f4c3375e3d309dd58f4c3775a3d30d6348f4c2d8dc3d3172750f4c229d83d3089740f4c2a5dfdd317af5f74c307dbdd30a2d4f74c34b5ddd30ba35774c318d9dd31f9f4774c5bfdedd30af75b74c28d5add3a6e94b74c57d5cdd388e9437469ba62f4ac6e9afab999e30dd309c57d74ea3a575d316496d74c2be535d3175d7574c844d55d393616574c5bed15d31efb7974c27ed65d3e3716974c26ad25d30dab7174c5ead45d3163f6174c7aed05d31ffb7e74c2fed79d30a076e74c253539d31f097674c277d59d317756674d012519d309337a74c2ccd69d31e536a74c5d4d29d308b37274c20cd49d3168b6274ee3a509d30bf97c74c5d0c8849b8e9a00eb63a6161e98e986ecba3a6435e0a4ed474c581591d3a329343b623a75dc2f0e98bae8844b61d3c0e96874c219d21d30ad77074c275d41d31e375b54703a6124680e98fffbfda74652bf69e3b4b7da619fa9f698f31bbda63d4eaf6986cbb3da62cde8f69858fbdda611feb769852fb5da63bfe9769e310b9da6146aa7698baea14438ed31fff43b4f4da5f6d30d9f5db4c5e7db6d30c5f4db4c371dd6d30bc755b4c7f9d96d3081745b4c7cbde6d308af59b4c5dbcc099d3698400a4da61b62e36984e2a8da6159ac369d194a0da6146afd6984faaf5a78cd2dd698648a75a61522ed698b48ab5a6130ecd698b73a35a61bcef5698f0bad5a63f2ed5698b33a55a6b8aae569a6aba95a6c312c569c1d8a15a612cef96985b3ae5a68c5ad9699c95a65a62f56e9698bfdaa5a6140ec969c734a25a61446f1698b11ac5a61506d169b166a45a64bcee1698b81a85a6a292c16986d6a05a611cefe6986f6af9a63c8ade6985bca79a62d52ee698bdcab9a61016ce698f299302b1cd30acd7b34c26956cd308056b34d0f652cd367697334dc3254cd30c2d3c12719a6138a86698566be9a61246ba69d194b69a7ff529a698532ba9a6158eaa698f63b29a617ce8a698497bc9a6165eb26984f7b49a6103e9269868fb89a6113ea2698b3bb09a6b8aa8269a6abbf1a7cd52bc69b0c4b71a611de9c69a2d2bb1a70762ac698bd2b31a6134a8c698ffbbd1a63d1eb4699c95b51a6142294698bd5b91a6140ea4698511b11a62c4684698541be1a6c59ab86992f3b61a61472) (ReplayFast.packedGroup 3 0x1e7f732cc25fd4cb30d7f632cc249d0cb30d277d2cc2c5d74b317176d2cc24dd34b30d37752cc36bd54b317ef652cc7fbd14b3173f792cc2e7d64b34e9b05bf74967f0b29259c62cb8967f8b2a2598fffb09661bae8259e62cbbe63f8b30bff5e2cc7ffdb8b3b1194e2ceac65d8b3085f562cc57d5df31cc59d1949746318b31f217a2cf516568b309f5442c751663ffe94598bcfb91663fcea45986ebb11663e5e84598bb79c77bf0b30bff5c2cc365db0b31eb74c2cc59bdd0b30b1f542cc27fd90b377df588c62167df32f0598f90ac16700b2d059eacca41663c2ee059851ba81663d5ec05984f79df7b00b30cdd7fccc225d7f3317376fccc5ebd3f330c1f38ef7be6617feaf99fbccb3e662e6e)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xa55985d7b15662fde85598ff7be5662e7eb9598f9fbc963b2b30bff4cacc5ffdd2b3e15954acfb96592b31e0544acc5b9de2b30cd758acc2cbda2b30baf48acf216414dde15985ffa85662ffec1598f0ba0566146efe598f57af96613dede598f9fa796790b209bef72cc2ffd5cb317ff672cc7ffd1cb3a3297b2cf49656cb30a7f6b2cc59fd2cb3) (ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xa3598fffb0d6746528359ecacbf566b5eebd59853fb75662cfe9d598f3fbb56612fead5986bfb3566124e8d598693bd566162eb5598b8bb5566126e9559869bb95661b5e) (ReplayFast.packedGroup 0 0x935985ffb8d662ffe)))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 8 ||| pos 36 ||| neg 76 ||| pos 86 ||| neg 96 ||| neg 100 ||| pos 106 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| pos 36 ||| neg 76 ||| pos 86 ||| neg 96 ||| neg 100 ||| pos 106) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) (extraU2 : Valid (CertH5.Sinz.extAssign p w) (neg 38)) (extraU3 : Valid (CertH5.Sinz.extAssign p w) (pos 8)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed312Bank.Shared0.bankLink m sz extraU0 extraU1 extraU2 extraU3)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| pos 36 ||| neg 76 ||| pos 86 ||| neg 96 ||| neg 100 ||| pos 106)) (b8 : f 8 = true) (b36 : f 36 = false) (b76 : f 76 = true) (b86 : f 86 = false) (b96 : f 96 = true) (b100 : f 100 = true) (b106 : f 106 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 72, 153, 172, 193, 201, 212] := by
    by_contra hno
    have : (neg 8 ||| pos 36 ||| neg 76 ||| pos 86 ||| neg 96 ||| neg 100 ||| pos 106).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 17 : Nat) ||| 2 ^ 72 ||| 2 ^ 153 ||| 2 ^ 172 ||| 2 ^ 193 ||| 2 ^ 201 ||| 2 ^ 212).testBit k = false
      have h17 : (2 ^ 17 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h72 : (2 ^ 72 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h153 : (2 ^ 153 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h172 : (2 ^ 172 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h201 : (2 ^ 201 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h212 : (2 ^ 212 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h17, h72, h153, h172, h193, h201, h212]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 72/2=36 by decide, show 72%2=0 by decide] at ek; simp [b36] at ek
  · rw [show 153/2=76 by decide, show 153%2=1 by decide] at ek; simp [b76] at ek
  · rw [show 172/2=86 by decide, show 172%2=0 by decide] at ek; simp [b86] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 201/2=100 by decide, show 201%2=1 by decide] at ek; simp [b100] at ek
  · rw [show 212/2=106 by decide, show 212%2=0 by decide] at ek; simp [b106] at ek

end Packed312Bank.L0Data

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
theorem Packed312Bank.L0Proof : Packed312Bank.R0.H1 := by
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
  have sz : CertH5.Sinz.SinzModel p w := ⟨ph, CertH5.Sinz.badCols_bound sh5 (by simp [CertH5.ports])⟩
  have extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56) := by
    apply CertH5.negOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u0.mp ⟨i, (coord (q i) 55 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48) := by
    apply CertH5.negOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u1.mp ⟨i, (coord (q i) 47 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have extraU2 : Valid (CertH5.Sinz.extAssign p w) (neg 38) := by
    apply CertH5.negOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (38 : Nat) = CertH5.slot 37 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u2.mp ⟨i, (coord (q i) 37 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have extraU3 : Valid (CertH5.Sinz.extAssign p w) (pos 8) := by
    apply CertH5.posOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u3.mpr trivial
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have result := Packed312Bank.L0Data.last (CertH5.Sinz.extAssign p w) (Packed312Bank.L0Data.link m sz extraU0 extraU1 extraU2 extraU3)
  have b8 : CertH5.Sinz.extAssign p w 8 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b36 : CertH5.Sinz.extAssign p w 36 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (36 : Nat) = CertH5.slot 35 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (35, true, false) (by decide)).mp ⟨i, (coord (q i) 35 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b76 : CertH5.Sinz.extAssign p w 76 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (76 : Nat) = CertH5.slot 11 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (11, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 11 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b86 : CertH5.Sinz.extAssign p w 86 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (86 : Nat) = CertH5.slot 21 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (21, false, false) (by decide)).mp ⟨i, (coord (q i) 21 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b100 : CertH5.Sinz.extAssign p w 100 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (100 : Nat) = CertH5.slot 35 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (35, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 35 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b106 : CertH5.Sinz.extAssign p w 106 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (41, false, false) (by decide)).mp ⟨i, (coord (q i) 41 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact Packed312Bank.L0Data.block (CertH5.Sinz.extAssign p w) result b8 b36 b76 b86 b96 b100 b106


namespace Packed312Bank.L1Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed312Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x4ce00ce87a703a761ffc069d0d4e054ee029c1c9d044e0d8ec16383a3a0d1dc0a381c3a061c1a1d830703fb40fd813db86db02db43ad81ffb03fe0dfe82ff780ff077f41bf80bfb0cfe04fe807f07bf7077e0f36839b019b60a6c026d0e36e0c6c046d00360fd6c3758075a1dac06fdc35f8135a01ac1ead82bf00bf41d5be06ac1aad01560e7ec3958195a04ac00adc3658065a0cfc0d2d814b013f411fb824b004b43c581c5b0d16007e87df020b707be07e681df02f361b7c05cd05bef00e6076681b302b361ccc0ccd01be0266e08cc00cd0fa60da6c06983a9a094dc02983afa0e4c064d869302934049b062602268213001361f8c078d0ec6fc1af81b1a058c098d806307a341d180d1b86a302a343918091b0446004683c3701860686814307836057c0e0d030604bee017c1a0d01060e06c08181fea07f5e1bf40bf501fa0efac1be80bea19f409f5c03e83dea0ef406f586bd00bd439eb87dd079f41cf816eb01ba033e869f075d706ba02ba825d005d61e740e750d3af809d071d408e810eb003a0fda83ed01ed70dda05da80ed076d619b409b50f5ae1ab40a7d039a013ec38f8066a1d340d35c0a68126a1a340a35870d030d4086bc10683faa0fd407d586f5031f407a83bab811f0375410f80bab0cea04ea807570f6a076a81b506b5602d4007d0fdec39a819aa04d408d5803507d541eabf81d502d5406a81f7b03de04aa8055079570dde072a8195069560a5402550e2ae0c54045505de03cac1728077a1dbc1d95c1b281b7a0994019583a501a54092bc1128012a05bc19bd826f07c541e280e2b86c502c540378062b0e8a0f5e83457028a048a8045078560e140ebd035e030ae1abc0abd0d0a050ac0428382a0c15f040a000a83f901f961be402bd05f20e5ee1de40de502f2065ec33c813ca01e5c3dc81dca06e41ae582b900b94097819cb8139023943ec81ecb0db2045e802f787cf03cf406c83acb06b202b28259005970f32073283190219600641fa507d2e07a41ba506d204d2c0348354a1ca58129002943e481e4b0592019283497e05240125039e0112c1848084a08240025c1f880f8a1bc40bc580f1077140b8b86710271403883d8b03620d6282b100b170e62066280d1075160d4405450722f05220e22811106e160b8403850ec206c2e0584098500c20f42c1d080d0a1a85c0508190a0884008587c103c140e0b0d82058287410141601041e050702f8181068141408040b0e02000283fe01fe705fc01fc837e007e61ef806f9057ce02f80cf90d9e027cc167811f21f781b79c16f006f21d780d79815e025e4067bc3a781a7a053c1e79839e019e414f008f3824f004f43c7800f307dc0ddc80ee702dc0cdc826e006e61eb80eb9035cc3570157202b80e3d872e032e40973fc01701e721b380b39814e024e40c783c73838e068e414700473021c041c868f70dec05ec828f00f661dd80dd902ec0cece09d81ed9076c0d6cc39b019b200d9e1f5807590dac05acc06b03ab20d580559c047802b21a5802598116001641f3381e606e64173007330ecc06cc8166026670f4c0e1e83a601a661a981c99004cf87c603c640e303633061e018c874603467028c048c8786030660418001907f4e0be803e90ef406f4c0bd003d21ee80ee9c0878107a1ae80ae9873a013a411d3c01d03ed20f68076982da000f43fb81fbb80da015a412d002d30f340734819a701340634811a021a600681fa90dd4c175007521da80ea980aa002a43e53f0394059481f7038a60a281c2906140014e1fc807c90ee406e4c0b90339209c9c1d9037ba0ac81cc983320232401903e9383d201d243690169305ee0ea481527825200f743bb81bbb02ee0cee876206a27054401448277007761edc1c890644e088800890f840784c0e1036120b0980c2034240a10121300840f0483827c3410081208081ff183b703fc40fe037e382fc01b741be00be304f800f883bc703780d7882bc00bc61cf00cf104780078e1f700f7103b80db8c16e03ae20d71e0570097100b80f38c1ce00ce202701c71c10e03f620fb007b182ec00ec43b6386b7036c4336015bb016e0e6e833761eb00eb103580558c3960196204ddfc0960116200b01f318237003743eb81663874c034c40a60126300980f18838c70d180518808c070c60f5c0c3102180418e0fd007d10de805e8c07a03ba219d1e09d001d107680368c35a015a21cd00cd1c09a011a200d00f5181d406d440ebb86d702d4406a03aa306a802a88254019470d2805ae80d7075760d5c0a510e28f83140114410a000a30fc807c886e400e470ec806c881640264601901e9102aee0e9006910d480548c12b8192204900891c01203e220f10071182c400c443a23c02b80a2209101e11838406844382018238204000443fc01fc303f00df0817870cf004f0879707b860e5c0ee10d70c15c005c20ce004e1803807d841ec3f03b00db080d8019761d601a5d04b000b0e0a5c1a6101300e30c18c008c20861c04b800c21fa00fa18717031740f4008bb821706e8407401b4302d004d08068787a803a840d400e430d90059080c8074870690002e8288008861f9c1c210610e0420082100100fe0c1f800f821bc182f000f041f383b8302e004e087b07c1d800d820ac002c18330013041180018387d003d040e80368305a003ce815070f200d208290009061b9c1c4106200220e084000410fc007c0c0f0037020d81e05800b9d0f400740c0d00073a1a800a81c050039020c800481802003c040e0382c00767406003a0302800080836760600059d05000100c080010020001ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x147986c2861e60922107987a187ee61bea0a748bdcc280437730e9109dcc3ed43b7304750adcc3c84092119b984b8846e611461eb9881c85ae61a1a18188d5cc28042573042d0e5cc3fec297304070c5cc3d2c217308cb0f9cc2d2c2e73097b0d9cc34ec26730f810e9cc39b42a730a3d0c9cc335412691139879d878e63b1208ba8b1cc2eec34730a7b091cc3d2c38730ecb0a1cc25ec30730e070f44440e614021fd984b885f6611461bd98f4c84f661cba1dd985ae85766288219d987cc8476608b21ed984bd85b661af61ad985bd84b661e961cd9846585366159618d985558436617761f5987fd85d661a561b5984f584d661f361d5987ed8556611761959824384566198e1e59823585966148e1a5984be849661c7a1c598471851663742185984848416612a21f9986a885e661f621b998ed084e6614021d9984b8856661aa2199985a88466609021de88f4cc28042d3309710d4cc35f425330ffb0e4cc381c29330f4b0c4cc3b2c2133092b0f8cc3bac2e330b9b0d8cc2f6c26330f3b0e8cc3c1c2a330f870c8cc231c223317b10f0cc29ec2c330d510d0cc2d44243304810e0cc4da4283310190c0cc272413991019845187fa61d1a17e9847186fa631d21de889f4c28f41cd91de98216857a61d2219e98248847a614ea1ee9874e85ba61baa1ae9878c84ba61bea1ce98462853a61eca0b848c74c37a421d30ee90fb4c33942ed30a930db4c24342341136984e4837323ad30f65022a455a63f5219698500845a6085a1e6987aa859a611aa1a698467849a622221c6987da851a63f121869855d841a61b960f1a8fd4c28042f5309710dd4c228c27531a090ed4c27c42b530ac90cd4c5a24235311c90f54c3d2c2d530b4b0d54c2dac25530f3b0e54c25ec29530f870c54c510421530d7d0f94c281c2e530e070d94c2b2c26530ecb0e94c2fac2a530a7b0c94c273422530e8d0f14c238c2c530ae50d14c40a424530f810e14c344428530a750c14c32841e91102984e287f2608c20d588be4c10b43793047509e4c3ed43b930d110ae4c327433930df506ea4472612e21ec9845185b2617761ac987fd84b26139a1cc984be853261afa18c9874684326146a1f49872e85d2628821b4986bd84d2616f61d498465855261596194987ed8452611761e49866385926148e1a49823a849261f6a1c498471851261a22184984a48412626420dd48fc4c3c442f1308e5075c46e2612361389868d876261e9615898465866261ff6118986bd87a2628820d7c8b44c28043513042d0944c38a439130a370a44c3c44311308e50844c2ae43e13091b0b84c3c6c36130f4b0984c372c3a130bbb0a84c3fec32130abb0884c27343c13097d0b04c28d408e91a09850084826085a1c098f78850261f0e18098523840261e961ff1856585fc61ff61bf185bd84fc61afa1df18a20857c61c5219f18573847c621a20a368f78c53c42de30fe70d78c28dc25e317b10e78c3d2c30e114f18451863c6396210f18c3887dc61e961771820d86dc61236137184bd875c62882157186be865c61c0e11718765879c614f6167184e4869c6139a127187468744238e308a30a38c38f43a211871849d841c61ff61fb18c28835f22f6309710dd8c2eac2763097b0ed8c24242b6314410cd8c3b242363098d0f58c35f42d6309cd0d58c381c25630ecb053d472c6140214b184b8862c6085a10b1845187cc61c521731857386cc62fa2133187a5874c617561531848d864c612121131845c878c61d92163184c6868c619ca123184e6870c611c61431853d860c61c7a1031876587f461c0e097c8be8c25c437a308a309e8c2d6c3ba30bbb0ae8c3fec33a3097d08e8c38f43da308e30b68c339435a308b90968c346c39a308cb0a68c3eac31a31f2104844434612e21f5187c385d46088e1b5184a384d461e961d518465855461b96195185dd845461a361e5187358594611721a51848484946162a13a08e28c2b541269145184e48115230a309710828c228c3f2315e10bc8c44443723144109c8c25ec3b230d7b0ac8c2dec33230f4b08c8c232c3d230acb0b48c2d6c35230bbb0948c3fec39230d1b0a48c11ac31230a1b0848c7c843e23097d0b88c242436230e3d0988c3f9c3a2308e30a88c336432230ce5045c4444614021e1184b885846085a1a1187aa8484611aa1c11844b850461f6a181189b0840461e761fe1848485f861e961be1876484f86131a1de185dd827322bc30a010cf0c10b423c308a30f70c23342dc3094d0d70c238c25c30e3d0e70c25f429c30ffb0c70c3d2c21c3097b0fb0c51042ec30b550db0c2354126913618451875861756156187d5865861cd6116187a5879861196166186e5869861ff61261845d87186128e146184be861861f6a1061871e87e86129a08e28bd0c242437430ec909d0c263413991da187748568619ca19a18549846861c1a0f428f50c25c42d4308a30d50c349425430f25045c472861b260fa28a50c38f411c518a186e182d0a21430fe1065a47c861d92172184e686c86138a1e208990c37d415251d2185008548612e2192184708448615c204748f10c25c42c4308a30d10c3ffc2443098d0e10c2e2428430d8d0c10c2b3c204304550fe0c339411c517c1845186f06157a13c184de87706169e08e28ae0c28dc338309bd04db447061fee1ec1821685b061aba1ac1845b84b061c3e0e6c8e60c280429830e910c60c2ec421830a710fa0c3e242e8304310da0c250414c11341882087506328215418a2082df23283097b08a0c2dec3c830f4b0b20c2b2c34830bbb0920c11ac38830a470cc045106085a1841872e8780220830ffb0fc0c381c2f030f4b0dc0c3b2c27030bab0ec0c3e1c2b030a7b0cc0c25c4230308a30f40c37342d030bcd0d40c3a342503098d0e40c238c29030b4d048446206085a108185a587c061396170187a586c061b96130187fd8740611f6150185be8640612fa1101870e878061aba0e6c8b00c100434030e710900c394c38030e330a00c2404300309af0800c327c11e1) (ReplayFast.packedGroup 6 0xfff07af45b76373a0b7c8d6ec279425bb1b8d0791473761e960f868a6ec25c431bb0bab086ec3e1c3ebb19810baec11ec36bb0acb09aec3aac3abb04710aaec29c432bb0bd108aec334412111e5d85ba83d7a2cbb1f1d047146976115a125d8480871760916145d84e983b4a30bb042d082ec41043f3b13410bcec6504373b0d7d09cec28f43b3b089d073645676085a199d86f58467617d61e9d8e0e85a761e961a9d856584a7612f61c9d85038527616fa189d86be84276147a1f1d879e839b22e3b0a0706be46c7616fa131d86be874761c7a151d855e8238a323b08bd07364447611c61e1d873685876148e1a1d856582dea243b0ad50850470761146141d86f58607617d6101d87a587fb6159617ed87c386fb6140e13ed8471877b61c7a0b7c8af6c25c433db08a308f6c2eac3ddb0f870b76c242435db08e30976c263439db0e3d0a76c2df431db1ead049a443b6085a1f6d845185db616961b6d866584db613961d6d8c40855b61e96196d8565845b61b961e6d851e859b61c7a13cc8d36c75a411c5126d8e56852b238db04010a36c39c430db09610836c358413211fad84b885eb611461bad849284eb61a4a04548ed6c38f42b5b0e8d0cd6c2df4235b0f350f56c6794080d16ad87b286ab6128612ad879e82a4a395b0f4b05a5452b6140218ad87d0842b608c20f808f96c28042e5b132d0d96c36a41f01132d8451874b61696152d8c40864b62c5a112d87a5878b61bc61de08b16c10b4345b08a30916c2d2c385b0ccb0a16c272c305b18810816c3d2c3f9b0acb0be6c372c379b0eed09e6c3fec3b9b0a470ae6c23ec339b0e6d08e6c35f43d9b0f3d047145b3614021acd821684b3614521ccd86eb8533614f20e588c66c2fac219b0acb0fa6c11ec3031174d84818104a369b09e509a6c3c8c3a9b0e530aa6c3d4c329b17f508a6c254c3c9b08d30b26c3a0c30991a4d879483662249b0fa30e26c364c289b09a5050a461361716104d86a587e361f46178d86c984c32371b09930e5044e361422198c8ec6c3c442b1b150d0e864663613ca118d86ff87a361366168d853986a361b1618748946c1004391b0fcd0a46c3d4c311b0ab30846c3c2c3e1b09010b86c3664361b0aa9045644c361bfa09c28e86c6dd43f11150d8451864361e22110d86de878361e92160d85b5868361ed6120d87a5870361196140d85dd86036088e1a748806c22b43feb08d3078545fd62aea09e48dfac39c427eb09e50efac3f342beb0cc90cfac105423eb08f10f7ac38cc2deb0d330d7ac254c25eb08d30e7ac2e2c29eb0f0b0c7ac3b0c21eb09c30fbac360c2eeb0bfd045646dd61636137587a4875d61d9608ea8abac394c32eb15a508bac254c3ceb09930b3ac2e2c1d851a758a3a8238a24eb0bb10e3ac4ed408e1147587468273230eb1b35083ac3d643f6b0e390bdac34e4376b0d65059e44ed614021db586a0856d6196219b587c0846d61b9a1eb58e5a82d2a2d6b08a30d5ac3e1c256b08c70f1a472d61e960bba8a5ac3e1c11c518b586e6842d61a461f35823d85cd6159609868d9ac39c4266b0bd30e9ac34cc3269153586f0823c2326b08f1089ac378413211e3585498238a2c6b09710d1ac228c246b0dff0e1ac7f94286b09250c1ac3494206b0f270feac345c2fab0eef0deac6e2427ab16390eeac44e42bab18190ceac271423ab17950f6ac75542dab1ea10d6ac425425ab0a010e6ac35f429ab0ffb0c6ac281c21ab0f4b0faac2b2c2eab0b4b0daac2fac26ab112506ac47556140215558216865562cca115585cc879561afa165587fd869561e96125585a5871561256145584bd861561f0210558a3287e561f520e6c8bcac2804372b149509cac59943b2b1c150acac35f4332b0ffb08cac281c3d2b0f4b0b4ac2b2c352b0b4b094ac2fac392b17e507c0452563d4218958f0a8425628821f1584bd85c561af61b1587a584c5611961d1587fd854561a56191584be84456146a17b88f0ac35f42c2b0e590d0ac281c242b0acb05f5470562882141584bd860561e96101585ad851423fcb1c250ed245f9608c20b588df2c6e8427cb0be10ef2c3eec2bcb0cb50cf2c232c1a7511e5845187b96175616e5873586b961e9612e586e587396177614e586a386396128e10e584e687d9611c61765854a84e9236cb097109b2c25ec3acb0b7b0ab2c3d2c32cb0acb08b2c2eec3ccb046b0bd04599614021a6585508499616420a748e32c2de41bf114658216861961d22106586f487e961d3a17a58248829d2374b0ad5065a44e962a4a042c8ed2c37fc087d15a58791866961ca611a587a987a9612a616a5846986a96171612a586a587296158614a586fe83e8a314b09710852c3cec3e4b08bb0b92c3d2c364b08cb0992c2eec3a4b0fab0bd04549616da192587b68104a224b16250f12c2d041f011625850086896144212258690829d2384b1b890a12c58e4304b1ba10812c44e43f8b1d210be2c66e4378b1b0509e2c35f43b8b0ffb0ae2c101c338b0a0708e2c3d2c3d8b08cb0b62c2b2c358b092b0962c2eac398b0bdb0a62c3e1c318b08c70862c33ac3e8b099b0ba2c341c368b0beb09a2c4da43a8b0a010aa2c25c4328b042d08a2c228c3c8b0e910b22c2724348b09cd0922c3434388b0e8d0a22c2424308b15690822c238c3f0b09510bc2c2d44370b0b0109c2c12043b0b04390ac2c1244330b0a7508c2c38343d0b0dd50b42c32b4350b0c9d0942c2a4c390b0e150a42c2454310b0e590842c39a43e0b090d0b82c340c1ff11b05872e84c1616ba1d058a208541612f6190586bd8441616f61e0587a58581611961a058565848161ff61c058695850161f361805824384016198e1ff9823585fe614361bf9852384fe612fa1df9871e857e619b219f98b7c847e61d9a1ef98c7c827322df309710d7cc228c25f30d0d0e7cc28d429f31c710bdc463e6140210f984b887de611461779874886de6162a137984ca875e6117215798bdc865e617aa11798484879e611c6167986a8869e616a212798240871e61526)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x131b86998746e34d61a1a8a8dc2acc32370f0b088dc7bac3c371ddd0b0dc3da413311a1b85e98486e1a661c1b87f98506e2b56181b87088406e13ca1feb85e985fae14e61beb84f984fae1fe61deb86a5857ae366a19eb8d6e847ae12ca1d4a8f75c3f342dd70ab30d75c3c2c25d71ddd0e75c6934115914eb87e6863ae1a6610eb8c3587dae11a6176b879486dae1e1608ac89b5c27943ad708c90ab5c69ac32d71bf508b5c34cc3cd71ff50eee459ae12ca0a148d35c39c424d709e50e35c232428d70cc90478461ae1c66106b869987eae12a617ab846986eae116613ab8785876ae3bba0d988ad5c39c433570dff08d5c2ffc3d570fff0b55c6cd4355708f10955c244439570de10f31452ae12e618ab8579878aa215709e50f95c39142e570a650d95c35a4265709990e95c22cc2a5709530c95c39cc225708f30f15c39e41a09162b86cd868ae160e122b868182fe2385704730a15c254c1165182b8a79840ae14f2183c8fe5c37fc2f970fc50de5c2c9c279709370ee5c36bc2b970f6f0ce5c23bc23970aef0f65c3bdc2d97042f0d65c29e4399512cb8ef18228a399715bd0d854532e157a18cb84718432e1f0e1f4b8d2185d2e1e961b4b86a684d2e17760dcc8ea5c39c42a9709e50ca5c3c8c22970dff0f25c2ffc2c970fff0d25c2854249709a50e25c3a9428970fa30c25c23c420970e110fc5c26442f170d910dc5c2b6427170e750ec5c34f41671158b87fd8662e267a0a0688c5c422c3d17093f0b45c3b4c35171ddd0945c274c09151c8b84c88522e122213628c45c54d417b1108b820087c2e17421b828b85c29e41fed1b0b850084c2e085a1d0b84518542e21da190b889e8442e295a1e0b85d48582e1b521a0b86ac8482e1f021c0b8dc98502e0832180b84508402e1cda1ff384bd85fce16f61bf387a584fce15961df38555857ce16b619f387fd847ce148e1ef384d885bce1afa1af3847184bce13f21cf387898115229e709710c79c228c21e70d0d0fb9c283c2ee70bcd0db9c29e425f913738216875ce114615738861865ce328211738bd1879ce08f216738959869ce195a1273851e871ce1cfa14738f59861ce11c6107387c387ece088e17b38d2186ece1e9613b38465876ce177615b385fd866ce1b9a11b386a682ef23d6708a30b59c2c4c35670d130c5a44ace085a1cb38451852ce1cda18b38f19842ce1e961f3385d585cce1f0e1b338cc084cce11c61d33823d854ce088619338565844ce130e0d228f19c241c2c670e870c61468ce1402123384b8870ce085a14338451860ce1ff61033820387f4e140e17d387a586f4e119613d385658774e115615d384bd8674e1f0e11d3859587b4e1a7616d3875586b4e11c612d38ca98734e1cda14d387d48634e147a10d385f687d4e1f021753845086d4e1362135387688754e1512155384c6832d232a70a0108a9c10b43ca70a9d0b29c227434a704190929c3fa438a70f810a29c3b0430a709b10829c24c43f270b4d0bc9c2b942d691b93850084e4e085a1d9387468564e1c7a199385be8464e1ff61e93820385a4e1e961a93846584a4e12f61c9387158524e1a76189385a38424e2a261f13873685c4e08321b1387c084c4e19821d1386e0832d22a27042d0c89c3a4422270fa90f09c37b42c270bed0d09c104c24270cb50e09c3e941fc114138486824fa30270acb0809c3b2c3fc70e070bf1c2df437c70d7d09f1c28f43c451de386e68578e179a19e386a68478e129a1ee3874685b8e348608e28d71c280425c709710e71c263429c71be50c71c32d421c70f810fb1c2a242ec71625053846d8e11b20dd889b1c37fc3ac70bff0ab1c3ffc32c70dd308b1c2fcc3cc70e7505c84598e08d61a63823d8710224c70bb10e31c11c428c70d4107684618e16a60cb28831c100c3f471e23073e45e8e085a1ba38c9184e8e15961da384c38568e164619a38d518468e16fa1ea386be85a8e15da1e228d51c25c4254708a30e51c101c29470e070c51c508c214708cb0f91c3b2c2e4709e30d91c396c26470a7b0e91c11942a470b8905e64648e08f61123894182f323c47042d0b11c2dec344709870911c39b438470f1d06914508e1146182387fd8408e140e1fc3870385f0e1e961bc3856584f0e1d961dc387c38570e130e19c3866d8470e14f61ec3859185b0e08aa1ac386e684b0e179a1cc382498530e1dc608e28c61c3c0c164510c3850387d0e20821743856586d0e130e194289a1c29ec3a870b7d0aa1c3b2c1c0d194382168450e11461e43857e8590e164609fe8d21c25c424870f870e21c251c28870f4b0c21c372c20870bbb0fc1c39ac2b05178384c68242237070da1048044e0e17561d83853d8560e1212198384c682f3223070f870f41c3d2c1ff5168384658101a350708cb067544a0e08f61c838bfe83732290709090c41c37441f011083873587c0e1b9609468b81c4bf436070dcd0981c2f343a07098d0a81c480c32070acb0881c332c3c070beb0b01c52b434071dfd05ac4480e12e21c0382358500e12b61803846d8400e12121ffd85a4868f22ffb08a30dfec281c27fb0a47085e477f6140215fd84b8867f61e5611fd875587bf614e216fd84c486bf61d820ed0897ec280439fb0bbb0a7ec11ec31fb0f4b087ec2b2c3efb0b4b0bbec3aac36fb0beb09bec52b43afb0a710abec11c432fb0d5908bec2d643cfb0ec10b3ec22841f011a7d8451849f616961c7d8665851f63102187d87a5841f615961fbd85dd85ef61ff61bbd852384ef61b9a1dbd8f9e82f322b7b08a30cdec37ac237b0beb0f5ec3d2c2d7b0acb0d5ec3e1c257b047b0e5ec281c297b0dcd0c5ec2f34217b0b7d0f9ec70f41af9173d87fe8337a367b0e65047844cf61e961d3d8565854f61696193d85f5858f2227b159d0f1ec43b42c7b14ad05ac468f608ca0454891ec2b2c2e391c3d86f186f72287b0e490484460f621da103d8ace87f7630ba17dd8a568356237bb0b13047144f7614220f388eeec3f342bbb0b9d0ceec3e74115911dd88068352a3dbb) (ReplayFast.packedGroup 6 0x1e6f8feb859be318e1a6f8d87849be127a1c6f865e851be1fde186f86b7841be1a9e1faf87a285ebe151e1baf848884ebe2a361daf859c856be11a60a728cd7c25c4235f08a30f57c603c2d5f0b750d57c64dc255f18c70e57c3cf4295f08e30c57c3e1c215f1a430f97c3d2c2e5f0cf10d97c296c265f04650e97c3de42a5f162f0c97c7f2c225f1a8f0f17c40ac161d162f84eb868be36ae17a68917c1004385f09710a17c3f34305f042d0817c228c3f9f0fff0be7c3954379f095509e7c35543b9f0f170ae7c247c339f193708e7c2dd43d9f093d0b67c22f4359f0f3d0967c3c74399f089d0a67c32f4319f1fd70867c631c3e9f19230ba7c2c7c369f08e309a7c3d3c3a9f0d5f0aa7c2b2c329f0f8708a7c690c3c9f09110b27c116c349f0f4b0927c2eec389f0dcd0a27c3e34309f0e490827c39343f1f0eb50bc7c1114371f089f09c7c3c7c3b1f0df30ac7c22bc331f0a0d08c7c234c3d1f0f830b47c242c13e91a8f850084a3e12e21c8f87ff8523e3f6e188f8a078423e12a21f0f86a885c3e24ae09968d87c228c261f08bd0e87c35f42a1f0ffb0c87c381c221f0f4b0f07c3b2c2c1f0f870d07c29ec241f08e30e07c25341b99140f880787b72301f0fff0e9b4403e12e21ff7821685fde11461bf785ba84fde326e1df78b31857de3fae19f78c63847de1e7a1ef7878e85bde113a1af7865e84bde15961cf78471853de08b618f78d4b843de1f0e1f778d2185dde1e961b7785dd84dde1b9a1d778724855de088a19778f3b845de20560ff68f3bc27942cef0caf0d3bc333c24ef0ea70e3bc325c28ef093f0c3bc2e3c20ef0e450b8d47ede114617b784d086ede3aae13b7899b876de1e7a15b78f6e866de16ea11b78b3187ade318e16b7856586ade11c612b78755872de1f0e14b784a3862de1e9610b786e587cde17761737873586cde3c6e0dcc899bc64dc3db91d378207854de332e17a68c9bc2dd4226f104106be478de12e216378538868de08e212378744850f2386f0f450b8d450de17fe0dde8c1bc22742479103785a0835623faf042d0bebc228c37af1ed709ebc2c8c3baf0d230aebc278c33af0f1d08ebc110c30ad1ed7845185b5e1d0e1ad784c384b5e1e961cd785658535e1f0e18d785038435e16fa1f5786be85d5e17c61ecc8dabc755c26af09a70ccb4755e1402155784b88655e1ffe115784a88795e1aa2165784cb8695e19ae125785ba8715e32461457856584d1a30af08e3082bc460c1af91f97821685e5e1dda1b9785d484e5e08ca1d9785be8565e2d060e5a8ccbc7b74232f0b750f4bc631c2d2f1497081546a5e13ca129786dc8725e1772048e8a4bc10b4312f08a3084bc36b43e2f09630b8bc4d9c362f16e7098bc35f43a2f0a010a8bc25c4322f12fd088bc5c0c3c2f0dcd0b0bc3694342f09f9090bc36a4382f0a710a0bc2aac302f09ab080bc3d2c3fcf0ecb0bf3c2d2c37cf0bab09f3c37ec3bcf0feb0af3c3e0433cf090908f3c35643dcf09e908d945b9e12e21ae787fd84b9e140e1ce787038539e1e9618e785658439e1d961f6785d585d9e1d561b67853d86e9a26cf09710eb3c4bf42acf17030cb3c52b422cf0dcd0f33c36942ccf09f90d33c2d2c24cf0ccb0e33c3d2c28cf0acb0c33c2aac20cf046b0fd3c50f4176117a7871f8469a374f0dcd09d3c2f343b4f0b890ad3c2424334f0e4902384469e17fe1ea78ee38377a2d4f042d0d53c3e1c254f0a470e53c3d2c294f0acb0c53c3fec214f0b7b0f93c76741af917278ea38238a364f0ad107c044c9e14021d278c408549e2b3a192785be8449e1cb21e2785ac8589e1ff61a2782038489e12421c2787a58509e1196182787c08409e14761fc7869d85f1e12821bc787a084f1e1faa0b348ee3c269c2b8f0a010ce3c25c4238f1edd0f63c2dd42d8f15bd0d63c648c258f0e590e63c2b2c298f17470c2e4631e1d1a10c7871e87d1e26860bcc8ba3c2544368f0d5109a3c3aac17611d4787c38551e148e194787a58451e15961e4786658591e295a16868d23c3a1c248f0d870e23c2e1c288f0f4b0c23c3b2c208f0dcb0fc3c2d2c2f0f0feb0dc3c36ac270f14ad0ec3c11c42b0f1e8705384661e1a46118787218536a3d0f197d050045a1e14021a87855584a1e1bd61d7c8e43c2a0c1f4514878752823c2310f09e50843c6b743e0f0a150b83c241419851b07820084c1e1f9a1d0784548541e1952190784808441e19d208ac8f03c35b41159160782008681e1f9a120787b48701e16d2140784568601e155209008803c3f343ff7094b0bfdc352c37f7095309fdc234c3bf70b730afdc25cc33f70f0b08fdc25e43df708ad0b7dc3aa411f11afb87e684bee17161cfb8525853ee12a618fb8569843ee16161f7b8759873aa2ef708d107c446dee1f9a137b8791875ee1166157b8759865ee12a6117b8569879ee1616167b84a5869ee1496127b8456871ee35ba147b87d1861ee13fa09c2883dc270c3f770d4b0d6e45eee085a1bbb84ae84eee14ba0e6c8eddc10b42b77097d0cddc2a4c23770b6d0f5dc2474267516bb85dd86aee1e960baa895dc10f41fb11cbb8216852ee1c3a18bb868e83ed221770bcd0f9dc104c2e770fbb0d9dc232c168d133b8216874ee1eba153b8736864ee1df6113b87a5825ea3c77125b0b1dc5c6c347708d3091dc26cc38770fb30db1450ee35ba0a148c1dc280420770e910fedc2ae42fb708b90dedc2c84152113db823c8776e197a0d7c8aedc280433b70a7908edc648c3db715bd0b6dc69f435b70acb096dc52b439b70eab0ebe4536e085a18db84518436e1a461f5b859185d6e14861b5b850184d6e1c06111c8eadc380c1cd9155b86b48341232b70fcd08adc36643cb709990b2dc3ca434b70f6904564496e08021c5b87a98516e1566185b87858416e3dd61f9b8eee85e6e1b321b9b84cc84e6e16521f1a8ecdc10042b370e330ccdc34cc233714eb0f4dc61ac2d3709530d4dc234c25370b9d0e4dc2ca4293708b30c4dc3d4c213709990f8dc33a41201171b8a8d86c6e11a6))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x42d1b28c228c4ca316a71d28c39b454a308e31928c25ec44a30f4b1e28c2d6c58a30ffb1a28c115448a30f1306be4e146114a2851854a8c1461c2a20519c308fe46147e2f9184d38de46377e279185008ee46085a2b9184518ce466a22239186be8f64616fa2d91851e8d6461cda259184bd8e6461af6299185bd8c6461e96219184658fa4615962e91852d8da461776269187b58ea46148e2a9184718ca46162622918db28f24637422c9182328d2467e22249186ac8e24616b228918f968c24616422091845083d227e2314131788c230c6e2309e51388c337c76230ff71588c462c6623108b1188c3d147a231b4d1688c383415bd351184f289446085a391187fd8a446080e311187a58844611963e1184bd8b8461a763611873689846147a3a1198088a8461fee321196a08884621163c118a098b046173a341187a2890461c1a3811856f8a046369a0cde9808c25c44023042d1ff0c2d645fc31f971bf0c2fb44fc30b891df0c362419692be182168cf86155623e187558f7861e962de185658d78612f625e185038d18273c308a314f0c7e5c63c30fe30a8948786116e3ee185008bb8612e236e187ff89b8679c23ae184a88ab861aa232e184cb88b861cae1a569e70c269c59c30e1f12704d386299608a29270c3ffc71c31e5d1470c38fc61c31edd1070c3f7c6ec13f6184698bd863f760ec29bb0c10b44ec310411db0c650468c12b6184b88cd86085a236184518f58617fe2d6187ff8d5861a1a256185868e5861f6e2961874f8c5861d7e216184df8f9861f7e2e61869f8d98616ea266184e68e98617762a61853d8c9861e96226187658f18612f62c6187038d1861cda2461851e82df270c3042d1430c26b460c30dad1030c2eb47f430fad17d0c10746f430cad13d0c277c7743169f15d0c10346743143711d0c269c7d413da184518b686117a35a186be896861ff639a187a58a6861e7631a187c3886863f421d209f50c2a5c5d430edf15904da86140226a184b88ea86085a2aa184518ca86117a22a186be8f2861ff62ca182038d286140e24a187038e2861e9628a184658c286159620a187658fc8617562f21844d8dc861e76272187c38ec86118e35c09590c7b7466430b751190c56747a431ed71690c2f7c6a431bbf1290cc48472432a211490c22642c7d312184518848616963e2186658b8861e9636218565898861ff63a2185238473254430a011910c25c44443042d1e10c228c584337411a10c22f448430d7d1c10c3fec504304071810c281c40430e071fe0c3d2c5f8308cb1be0c2b2c4f830ecb1de0c2eac5783089b19e0c3cec47830f871ee0c231c5b831d9f1ae0c266c4b830e5b1ce0c341c53830eab18e0c29ec438308e31f60c25345d830a931b60c6e844d8316ad1d60c3274558309091960c2de445830a751e60c340c59830a491a60c344449830f811c60c280451833f411860c3b0441830b4104d84fd0608ca2f418568810126e833a8113a0c287c76830ff715a0c279466830fb911a0c325c7a830ff716a0c27946a830ba112a0c36847283046f14a0c504c62830f4510a0c28fc7c830ea71720c3cdc6c8304011320c240474830e531520c3d4c64830ed31120c254c788308d31620c274c68830ef31220c2e2c70830d331420c352c6083048b1020c69ac7f0309e517c0c3f346f030f2313c0c777477031add15c0c22b4670309c311c0c3b0c7b030a1516c0c27f46b03091307d149606121a0fee9cc0c243415ad2981848683dda630309e510c0c10547d031a6b1740c3b0c6d030e331340c254c17153a8184f28aa064502328187dc83fda450339010b1f4f20612e22c8182168d2061146248189ed8e206197a288187fd8c2061e96208184958fc0608362f01848d8dc061f0e270184638ec0619b22b0184718cc06157223018c1d8f40611722d0186a48d406153a0a929280c2da412013901850f8a406147e3101879b8840608de3e0187538b806192e2a009b00c4f6c4c030ccf1d00cd004171d2a0192008c80627b6220186678f006171e2c018a098d006386e09e49200c27947003042d1400c228c60030ffb1000c101c3fff0f4b0bffc232c37ff0bab09ffc106c3bff091b0affc28ec33ff0f8708ffc231c3dff0d3b0b7fc341c35ff0fd5097fc238c39ff0f3d0a7fc79fc31ff093f087fc3d143eff197f0bbfc2a4c36ff16ad09bfc2a743aff0cd90abfc22e43ced197f84b8845fe119a167e8f3fc4d7c12e1167f85a6869fe1212127f86c4871fe1b4a147f85c7861fe1e6a107f871787efe1a5217bf87ee878ea377f0a0109dfc228c3b7f0e910adfc38f4337f0fe308dfc3e943d7f0b7d0b5fc3fec357f0407095fc381c397f0f4b0a5fc232c317f0ecb085fc2eac3e7f0a3b0b9fc38ac367f0d3b099fc29ec3a7f185f0a9fc3f54327f1dad089fc24d43c7f0ac107f0458fe1fee1a3f8876848fe23be1c3f8def850fe085a183f8a56840fe2cbe1fdf86ac85f7e113a0d7c8defc280427bf0e3d0eefc4c9c2bbf1b930cefc40dc31bd11df845e87b7e1afa16df8b1c86b7e1ff612df87a58737e175614df8c2f8597a31bf0e3d086fc2e943ebf0b7d0bafc39a436bf1a83020344d7e08861d5f87118557e2d6a195f87818457e169a1e5f86d2824222cbf0e0d0d2fc6c2c24bf158b0e2fc52b428bf1a3306ac4617e12e2105f845187e7e1fc6179f87d286e7e139a139f86a6824223b3f08a30acfc238c333f094d08cfc110c2d691e9f848682dfa2d3f14370d4fc3b7c253f0bdf0e4fc269c293f122f0c4fc6c7c213f0ce70f8fc245c2e3f08d70d4746c7e3f6e131f82008747e13ca151f87e68647e1ffe111f8cd78787e1f72161f8e778687e1b92121f85e48707e1f92141f865b8607e16ea101f8c9b87fbe3fae17ef8c6386fbe361e13ef849e877be197a15ef87bb867be1d6e11ef821b87bbe1e8a16ef848886bbe1a7212ef8e158326239df18ef0a77c28fc351d18ef8738843be13ca1f6f879185dbe1ffe1b6f851284dbe1c4a1d6f8737855be13de196f85ba845be326e) (ReplayFast.packedGroup 6 0x3e9985f68ba66131a09349b4cc34cc4d331a6b0d9a4ea6612e22a9982168ca6636ca229995688f2661cda2c9984848d266147a249989a186e827133042d144cc3e1c61330a47104cc3d2c7e330acb178cc3fec6e330b7b1a3049c66198a0f429d8cc35f456331e830b5a4cc66085a231984518f46608c62d19871e8d4661d1a251997648e46616fa291987fd8c466080e211985038f8661c0e2e1987a58d8661196261985658e8661d962a1985a58c8661f96221985d58f0661dd62c19820d8d06612362419844d8e0661736281986ad8c0661476201984bd8ffa615f62fe987838dfa61c5627e986b58efa619d62be984cd8cfa613b623e9869d8f7a61a0e2de985a38d7a6145625e987558e7a619b629e9853d8c7a64b5221e990d48fba61f5a2ee986568dba6139226e984e68eba659d22ae9878a8cba6082622e982118f3a6158a0b029674c280469d309711274c83a471d30b011474c2bc461d30e91090e483a614023f6984b88bda6377e3769820989da608aa3b6985a48ada6121233699d3488da61f023d69856a8b5a67262356996e8895a61faa396985da8a5a61b6a31698226885a678d23e6986e18b9a6314236699034899a6295a38689d34c280454d30be11934c32d444d309c107c44f1a61daa2c6984ce8d1a614322469870c83b9270d30e191434c267460d30e850750481a614023fa985818bea619a237a987c489ea617c23ba985348aea61f0233a986fc88ea61daa3da985bc8b6a6150a35a98242826724b530a011cd4c10b453530b5518d4c2354726121a9845b8faa6085a2ea987368daa6139226a984e68eaa679522aa98a898caa6138a22a9854b8562a79530a011654c25c46953042d1254cff2471531bbf1454c104c615309ed1054c240c7e5304031794ce4c46e530cb51394cb74476530d791594c3f5466530bb51194c36d47a530d4d1694c11346a5309091294c350c72530a891494c2f8462530cd91094c3e047c5334291714c11546c5332291314c26c4745309211514c3e14585132298500888a611423c2982188b0a619720ee49a14c245448530eb11c14c22c450530cc51814c2ae44053091907504ff2614022fc984b88df26085a27c987488ef2612a22bc986a88cf26160223c982408f72615e22dc985308d726136225c9878a8e726082629c984f68428263933f0910e4c9b247d9309c90c634bb26140236c99998825c24d9334491d64c2654559319231964c2b2c45930a2b1e64c3aac59930b071a64c261c49930a011c64c25c451930e911864c269c41932b491fa4c25445e930d511ba4c2c044e9304811da4c29841b612b498c9b8cd262082234985be8f526147a2d49851f8d526143e254982378e5261dbe294984f28c5261c3e2149845b8f926171e2e4987fb8d9266ec2264985dc8e9266c022a49849f8c9261d8a224982168f1261e3a2c4987818288a68930e1f1224c22dc70933e091424c8224609308a31024cc6247f1308e317c4c3e1c6f130f4b13c4c2d6c77130bbb15c4c269c67130a9711c4c25c47b1309c916c4c690c6b130dcd12c4c2d247313045514c4c3b7c293d3189879e886261afa3e8985038ba2615963689875589a2645123a8999448aa26134e3db09944c269c2081228985008f22612e22c8987488d22612a2248986a88e2261602288982408c22614c20fb09044c272443c13f0985008bc2612e23709844c89c267a123b0984a88ac261aa2330984e488c26138a1c569e84c27145a1325091a84c387c6811250985008e426085a290982148c4261f8e21099e7885b327c13042d1704c228c6c13042b1304c28ac74130f4b1504c2b2c6413097b1104c3e1c78130a071604c527411c5340984e489026134e182a9c04c268450130a1f1ff84c02614b620098678811927fe30a0117f8c25c46fe322f113f8c260477e30d8115f8c254467e30d5111f8c245c7be3159d16f8c9bc46be3040d12f8ca2c473e309c514f8c272463e3042d10f8c35647de309b11778c3aac6de3183715f049bc613923af18c918abc6159632f18755836c245e32cb11a784f3c61bd62cf19f98856f269e30e1f1278c269c71e308b71478c39c461e309e51078c3f347ee308a317b8cd6c46ee33db113b8c631c76e3193715b8c410466e3376111b8c32f47ae30b7d16b8c10746ae30f3d12b8c11bc72e30a3f14b8c3b7c62e30ff710b8c2e3c7ce30fdd1738c6a5c6ce308e31338c422c74e31a431538c394c64e30f531138c3b4c78e304491638c254c68e308d31238c274c70e30db31438c34cc60e3048b1038c23c47f6308ad17d8c3a946f630de113d8c3ca41fb13bb187a58aec6159633b185d588ec66da216629ed8c2a545b6309951e984d6c6139225b184e28e6c62b7a29b190d88c6c6134e15da90d8c28047d63042d1758c10a46d630a2904ac49ac613863ab187e68aac61e4632b186fe88ac617fa3cb18e43822b25963040d1a58c82c4496309c51c58c11bc51630edf1858c28fc7e2120b182378dcc27e630f4b1798c2eac6da1373184f289cc61dbe3b319a988acc617720b8e9998c3d8446630ae10ed64f4c66da22d3197a88ab426a630e1f1298c22dc62613931871e8a4c61d1a14ec9898c56747c6121319ce88228a7c6338511718c28fc6c63042d1318c269c74632f511518cab44646336d11118cfc44786310ed1618c356468630b591218c6e4c706316dd1418c228c60630ffb1018c381c7fa30f4b17e8c3b2c6fa30f8713e8c336c77a308e315e8c115467a30ae511e8c3c4c7ba304930bd84b746126a35d184e689746136a0fd49ce8c3fec53a30e0718e8c3d2c43a30ecb1f68c3e1c5da30cdb0d364db4612e226d185648eb461d9209089568c10b465a308a31168c2eac79a30e6b1668c3d2c69a30dcb1268c3fec71a309471468c35f461a30b7d1068c28f47ea30e3d0b2e4bd461146375184bd89d4616f63b5187a58ad461596335185ad88d461ff63d5185238b5461afa355185be895461c7a395184718a5461e26315185898854608aa3e51856486d925ca3)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe95198ac11e4462b0e1f1e8ac22dc5a2b093f1a8ac333c4a2b0b8f1c8ac348c522b0b23188ac120c422b37e51f0ac4dcc5c2b0f791b0ac661c4c2b0e031d0ac32bc542b0e6d190ac3914442b0a651e0ac35a4582b04431a0ac52ac482b08e31c0ac234c502b1a43180ac2f4c402b0d331ff2c3fcc5fcb04490ad54df961c7a106293f2c279477cb0f4515f2c7b7467cb09df11f2c37fc7bcb043f16f2ca7946bcb040d12f2cf11473cb04791d6c4a796639231e5823c8980243cb0e711f72c27945dcb0fcd1b72c3c8c4dcb0bff1d72c3ffc55cb2f251972cd59445cb0bfd1e72c37f459cb08ad1a72c2c2c49cb0f0b1c72c254c51cb08d31872c3bcc41cb0d0b1fb2c2e2c5ecb0d331bb2c352c4ecb0a8d1db2c69ac56cb1add19b2c3e8c46cb04891eb2c3b0c5acb0913050a4d59613ca256597328e5961d6629658dbd8c59615a6216584c98f996149609c29732c10046ccb0e711332c3f3474cb09991532c366464cb21a51132c254c78cb0e531632c38cc68cb0f331232c2c2c70cb094b1432cd51460cb1a6b1032c22b47f4b160717d2c6c1c6f4b1add13d2c35b4774b0aa915d2c2ba4674b09c311d2c10847b4b0f8b16d2c34c46b4b0b5312d2c3f4c734b0e0b14d2c3bd4634b0b0907a84869608023ea587388ba9613ca36a585ff89a961ffe3aa586e98aa961a1632a585c588a9613863ca5820a8b29635ba34a586c9892961a9638a585468a29611a630a5878488296251a3f2587e0826425e4b09e51b92c3f344e4b3e251d92ceb14564b1add1992c264c464b094b1e92c352c5a4b1b7b1a92c254c4a4b08d31c92c3664524b0a0b1892c3c2c424b1e07067a4f89608022e2584f28d8961f9a262587918e89617fa2a2587fe8c8961bfa222584568f09616162c2587858d0960916242584a98e09611a6282584e98c0961ba6202585998ff1611662fc587798df16141627c585c58ef161a662bc586a58cf161da623c584cc8f7161b322dc58d358d71635ba25c587d18e7166e8a29c587618c716122621c587008fb161f822ec5850a8db16135226c5876c82642758b0fcd1562c270c658b0b8b1162c3e2c798b0a4b1662c254c698b0b531262c2b4c718b0b0b1462c382c618b0eb31062c22b47e8b0cf517a2c35b41b313745820089d16668a3b4584808ad1614820af499a2c1004468b0fcd1ea2c39045a8b0d6d0d2e4d5161f9a254587298e516161629459322822b2628b0b7b10a2c65047c8b0acb1722c11ac6da136459e228c7224c8b04011d22c2664548b0d991922c23a4300d224584a98252a788b09e51622c10b4688b33191222c2a5c708b39791422c2eb4608b0fad1022c32b47f0b312117c2c56746f0b0a1f13c2c8014770b09a715c2c11bc670b0edf11c2c28fc7b0b3db116c2cc6146b0b0db912c2c3ee4730b0ccf14c2c84141fed31859f4288616580a0ff69f42c228c5d0b32851b42c238c4d0b0f871d42c3d2c550b0ffb19004ca161e7a228586be8f2161ff62c8587038d2161e96248587658e2161256288585d58c21608362085848d8fc16118e2f05853d8dc162826270584b88ec1611862b0599ec8cc16374223058b568f41612122d0585728d416720a25059e408333a720b04390f3b4a41613ca310587a289602420b0cbd1f02c6e245c0b0a011b02c25c44c0b3c051d02c2384540b0ce11902c349c440b0de9065c4f0167b622c0584e2850fa680b26b10761490161332380586cc8a01616d23005859482402400b0a011ffcc25c45ff3042d1bfcc228c4ff33da11dfcc22f457f33db119fcc35f447f30ffb1efcc101c5bf30e071afcc3d2c4bf308cb1cfcc3b2c53f30bab18fcc2f6c43f30f3b1f7cc3e1c5df30bcb1b7cc33ac4df30cdb1d7cc29ec55f308e3197cc253445f309cd1e7cc6e8459f309091a7cc2b9449f31d9f1c7cca16451f30c9d187cc2a7441f317c91fbcc29d45ef30e351bbcc10d44ef30d111dbcc3e0456f3102919bccf5e446f336a1022a4f5e6158a2d7985588d5e61d622579823482f0272f30a1f14bcc387c62f3046f10bcc228c7cf3090d173cce9e46cf308e3133cc22dc71313a7984b88a9e65a723279855e889e6129a3c7986be8b1e61ff634798203891e6140e387987038a1e61e9630798465881e615963fb987658bee6169637b985d589ee616d63bb987758aee6113633b985cd88ee617b63db9879d8b6e612f635b98783896e619f639b985f58a6e614f631b98e90886e637423eb99b688bae6121236b984e689ae615ca3ab9942c8aae62f9232b9821a88ae6146a3cb9845b8b2e6085a34b98736892e61c1a38b987a18a2e64e3230b985e8882e642623f398b2f8bce61e923739878889ce61a223b39868c8ace61b0a333986bc88ce615f23d39867c83fb25a730edf1a9cc27944a7308b71c9cc269c52730a3f189cc24fc4273159d1f1ccf6c45c730cdf1b1cca8e44c730fb91d1ccd5641fed2a3984f28c8e66ab2223987fb8f0e61e8a2c39946c8d0e616fa243987fd8e0e61e96283984958c0e616d62039820d8ff6612362fd987838df6667b227d995ec8ef6626d62d1095ecc383463b133d9845188f6616263dd982498b766169a35d985c78976619b239d99a008a76630760cce98eccea6443b304491f6cc2b945db332d91b6ccec644db30ebd1d6cc333c55b3171b05c74cb661e8622d985e88f3661e922cd982088d366171e24d9892d8e36611a61b34946cc10b461b30a3d106cc2e3c7eb30e6d17accd0046eb3097b13acc333c76b30f4b15acc3af466b30ffb06be48d661d7a3d5984bd8b5663d060d7c9aacc25c44ab3042d1cacc228c52b310ed18acc52b442b309c51f2cc35645cb320591b2cc597c4cb31b0b1d2cc28f454b30d7d192cc39b444b32e511e2cc2c4c58b3097b1a2ccea6448b30f4b18044e1662f260908942cc2af460b3094d1d8c48166085a3f9985be8be661ff63799820389e661e963b9984658ae661476339984bd88e661c563d99869d8b666168e359987ea896661cda399982168a6665062319989938866673c2) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x166311f6c41047bdb0acb16f6c10ec6bdb0ebb12f6c26ec73db08f514f6cc3b463db08e310f6c3a347ddb0bcd1776c42ec6ddb0bbb1376c3eec75db0ba51576c3d2c65db08cb1176c2e3c79db0e2f1676c28ec69db0dfb1276c34ec71db34011476c8434177930ed8500883b611463f6d85268bdb61a26376d85fa89db61fea3b6d86508275256db042d19b6c228c46db286d1eb6c10345adb31c91ab6cc5144adb0cdf1cb6c283452db0adf18b6c272442db16631f36c41045cdb0acb1b36c25f44cdb0ebb1d36c26ec54db0a3d1936c38f444db08f51e36c39b458db08e31a36c247448db0d1d1c36c293417e9286d84518c1b66e9a206d851e8feb61c7a2fad84718deb6142627ad97ca8eeb619be2bad85c78ceb6699a23ad91968f6b628822dad872e8d6b6371225ad84bd8e6b61af629ad85bd8c6b611f621ad87a58fab611962ead85658dab61b9626ad85558eab61bd62aad852d8cab616b622ad876d8f2b612762cad86958d2b6195624ad87cd8e2b6090e28ad86638c2b608d620ad850d8fcb61c762f2d84e58dcb66da2272d866c8ecb61faa2b2d8ca08ccb65c5a3a2c9196c3c8c7a5b0ff71696c4cec6a5b125b1296c1074725b08d31496c6bec625b0d4b1096c6b747c5b130d07d14b8b613ca362d8464898b637ea2d109d16c25c4545b0e0d1916c2714445b14ad1e16c2b7c585b04551a16c2294485b37cd1c16c33c4505b0b4d1816c1194405b0a931fe6c3d0c5f9b0bd11fba4df36140227cd84b88ef3612122bcd8c1d8cf361b4a23cd86c48f7361d122dcd84c68d736199e25cd87178e7361a6a29cd84d88c736343621cd87fe8fb3615aa2ecd84698db361a0226cd82258eb3612622acd84e18cb36158622cd87028f33635ba2ccd86c18401a699b08a31266c3d94719b0ce51466c2b94619b04931066c79dc7e9b1b6517a6c51041fed374d850089d36085a3b4d84518ad3612fa334d87fd88d36080e3d4d87038b5361e96354d8465895361d96394d84958a5361756314d85b58853608363e4d848d8b9361476364d84bd899361e0e3a4d84638a93613b6324d869d8893614f63c4d9b688b1361faa344d8cc0891365f2a384d8a208a1361fee304d9cc68813626763f8d848e8be36471a378d847189e361d1a3b8d849a8ae361e6a338d856082b52471b09711ec6c228c5b1b04631ac6ccf644b1b1ba11c2c4e63612e2298d82168c6361146218d86568fa3611da2e8d849a8da361d1a268d84c68ea36119a2a8d84718ca361212228d82248f23615ca2c8d85498d2360906248d98c08e2361c1a32d89446c26f45a69308d87388823613ca3f0d892d8bc363b36370d869489c36194a3b0d84698ac3634d6330d84d988c361f663d0d84f98b4361a96350d846c8943635ba390d84ec8a436142a310d86f086cf2421b09e51f06c32945c1b220d1b06c34a44c1b0fd51d06c78ec541b09bd1906c3f7412f9220d84f28f03624b62c0d86948d036194a240d84698e0363c76280d84d98c0361f66200d87ee8ffd611b22ff5859a8dfd61dc209d893fac22cc77eb0eb315fac254c67eb0ad311fac2c2c7beb094b16fac292c6de935f585c5841ea4beb04331cfac28cc53eb095318fac274c43eb0b0b1f7ac252c5deb0e4b1b7ac6b74680926f585008ebd612e22af586808cbd61ba222f584848f3d613122cf58544881d269eb0a01127ac25c471eb0471147ac29c461eb0431107ac2f4474e93f7585008bdd612e2377584d889dd615a23b7586688add61f023375848488dd617d23d7585b28b5d614b23575877c836124aeb09e51cbac3f3452eb0cc318bacb0d442eb0b831f3ac2a945ceb08ad1b3ac621c4ceb0ca9054c4e9d61f022a7584688242264eb1ddd113ac717421153c7585be8b1d627b630749a3ac27cc48eb0d4b0a1d4e1d615a2287586688520a60eb3899115a481d615aa08b49fdac10045f6b0e531bdac11cc4f6b13dd04804eed61ce22bb584f28ced61e4623b586ff8f6d61ffe39b496dac6c74114535b5939a896d616520d989cdac2ca4536b09e118dac2644436b0e111f5ac23c45d6b0ea51b5ac3f644d6b09d91d5ac10f4556b0ae3195ac28e4142922b582168f2d611462cb5851e8d2d61c7a24b587368e2d646b208e2945ac37fc616b08b3105ac2a2c7e6b0c99179ac26646e6b0f29022e49cd608023b358cad8acd613323335824588cd616d23c349e9ac261416312d358e38825f26a6b0901129ac2794726b0f23149ac37fc626b0b69109ac4e347c6b0a11171ac25946c6b0991131ac3ce4746b0e39151ac2b64646b0b3d111ac384c14293c358a2e82402586b0f231a1ac6b74486b0fa31c1ac260c1985283585008c0d612e220358fc48ff5619722fd584848df56162227d59f6a83e0277ab09a115eaccd5467ab042d11eac236c7bab0cdb16eac2b2c6bab0ecb12eac2fac73ab0e070fef4a7562c7231d5844e88756319a0d589f6ac2e3474d12ed585388db56176226d5871083e0275ab0d4d156ac3ed465ab0475116ac34441ba93cd584b88b3561c1a34d5946a893561b9a38d585a48242251ab098d186ace9a438a120d584b88fd5637422f55823a8dd561292090893aac10b476ab0b5b15aacc98419b5335584e487eb246ab09e51eaac2ee41d1d2d55845e85ee26aab042d12aac26f472ab0d7d14aac3fec62ab0e0710aac3d2c7cab0ecb172ac106c6cab091b132ac3cec74ab0a7b152ac336464ab3855112ac3ed478ab09cd162ac6ae468ab0b15122ac3a741171385584de8a15616220474982ac277c40ab0fdf1fcac29bc5f2b36451bcac1034639127958d5d83fea772b0e3f15cac29bc672b046f12ca48e56172a3db09ecac3f5412692d9585d28d6561d1a174c92cac2724732b0edf14cac2a5c632b1edd10cac269c7d2b09df174ac37fc6d2b3c95134ac10fc752b2295154ac1034652b170b1e2248a562e1631c89e4ac37fc592b27e51a4ac504c492b16631c4ac6504512b1041184ac2b2c412b09871f8ac10fc5e2b09e51b8ac10b44e2b08a31d8acc724562b) (ReplayFast.packedGroup 6 0x1eea93b1ce0246c893b638a208ad8e12f6336385bd88d8e628a3d6387a58b58e15963563849d8958e148e15e09cb1c271452c714ad18b1c562c42c71b9306ac4f98e138a165e9731c10b46cc70ead1331c3eb41eb93a639b688a98e139a3263851a825f244c714411e31cbd0c62892c63871e8d18e1d1a24639d61825f270c708a31431c868c60c73ba31031c25f47f470ffb17d1ceb0c6f470f4b13d1c3a3429693ba384518ae8e147a33a3871e88e8e11c63da387c38b68e088e35a387a58968e119639a3877d8a68e117631a38e5d83d72434708a31f51c118c5d4738a31b51cc2f44d47097d1d51c28f4554730231951c3d2c45470bab1e51c3cec594736d11a51c72ec494726230b314e28e724628a3851e8c28e12fa20a387fd8fc8e1c0e2f239d618dc8e1e96272387658ec8e131a2b2385d58cc8e1e762323853d8f48e5b862d2387da8d48e41aa252386fa85ad2724730231491ca88c62470f4b1091c6e847c470f3b1711c11ec6c471cbb1311c2b2c744709fb07ae4a88e12e2322398118888e1e963c2385d58b08e17b63423879d8908e1212382385728a08e2f9216b49811c10b440470efb1fe1c3fec5f870f5d1be1c3eb44f871cbb1de1c32ec578718a519e1c3b2c47870ae51ee1c2b1c3b752dc384b88d70e175625c385ed8e70e1e7629c384848c70e39763ad490e1c3b6c7d87093b1761c3fec6d87231d1361c36d412f93ac387fd8ab0e1c0e32c387a588b0e1d963cc385d58b30e14f620c29a61c25c44987098d1c61c28d4518709091861c9e5412f920c39b68827327e8709c50fd64bd0e2c6a37438564847224e8709711da1c2794568708a319a1c36e446870bb91ea1c890c5a870b0d1aa1c363c4a870fd71ca1c8d5452873c4518a1c51044287097b1f21c2dec5c870f4b1b21c2b2c4c87093b1d21c291c548715e11921c26f4091d224386c78f10e14022c4384b88d10e6506244390218e10e1d02284386f88c10e69060d269021c8d547f07097117c1cf1146f07338313c1cd60c770709f115c1cd20c1fcd3383850088e0e085a3d8385148b60e2b8215689ac1c51044b07097b1cc1c2dec53071b6518c1c3d2c43070acb1f41c2b245d070bbb1b41c47244d070a471d41c273455070e8d0be04ca0e12e2228387db8f20e17e22c8384e78d20e137a16349241c25ec71070f4b1441c3b6c6107093b118e4820e1b4a04549f81c25c45e07098d1b81c23344e0709091d81c2b945607302d022a4cc0e12e2230384f28f40e11462d03853c8d40e2882250384bd8e40e1af6290385bd8c40e11f6210387a58f80e11962e0385658d80e1b96260385558e80e1bd62a0385ad8c80e1f36220386dd8f00e08d62c0385238d00e139624039b688e00e467a280385228c00e128a200385a28fff6195e2ffd87178dff61c1a27fd8a568eff67eea2bfd85e88cff636ca23fd84848f7f61e9a2dfd86d28d7f60926045492fecc51473fb20fd1d4a4a7f612e231fd8524887f61a2212749f7ec28045dfb042d1b7ec3a444dfb0e3d1d7ec104c55fb0e7d197ec22f445fb0e6d1e7ec27b459fb0cb51a7ec92f449fb0a011c7ec25c451fb3ed5187ec2a245da920fd82168fdf65e9a2f7d87d6847026efb097113bec228c76fb0d4d15bec253466fb090911bec238c7afb3ed516bec42ec6afb0a6912bec6e9472fb0b0314bec2a2462fb287d0e32485f611c63e7d84a68b9f62d6a367d8d71899f612123a7d85008a9f668fa327d85bc889f61e863c7d85fc8b1f61fa212629a3ecd3d448fb0bd11c3ec589424e9287d84b88c1f6085a207d85e68fef617762fbd87dd8def61e9627bd84658eef617562bbd8a6e8cef61c5623bd86b58f6f67d7a2dbd87ae8d6f6163a25bd848e8e6f6088a29bd85e88c6f6166221bd8e60824227d7b0a01175ec25c46d7b042d135ec3a44757b0ced155ec3db4657b08ed115ec2814797b0cb5165ec2304697b0a8907f0492f61fc238bd84608a2f612820a70985ec3fec417b3f3108204fcf612762f3d869d8dcf61e96273d84658ecf617562b3d87dd8ccf66da21980919ec387c70793d3d84f28b4f61f9a353d8464894f634d6393d98c08a4f637ea313d8699884f6143a3e3d84698b8f643ca363d820583dd24c7b0e531d1ec3d4c547b0ed3191ec254c447b08d31e1ec274c587b0b8b1a1ec352c487b048b1b7a4e0f613ca283d95988c0f656da203d910e8ff76085a2fdd84518df765f2a27dd866f8ef761f7a2bdd870e8cf764fea23dd9e8e8f7765c5a2ddd84e48d7761c1a25dd856f8e776369a29dd90ae8c776113221dd84cc8fb761b322edd899d8db7611da26dd96ae8eb761c5e2add97ae8cb76199e22dd875e8f37611c62cdd87468d3765b2a24dd86a38e3761e8e28dd87a58c3761d9620dd851d8fd7616763d9497aec10046ebb160713aec2da476bb0b0b15aec240466bb095311aec11047abb0dd30e454b5761ffa355d8d83895761616395d87858a57612a6315d84698d7d242bb09711f2ec228c5cbb0ff71b2ec47044cbb0d5d1d2ec271454bb1881192ec52b444bb097b1e2ec35ec58bb0b7b1a2ec3dec48bb0f4b1c2ec232c50bb0acb182ec3b2c40bb0aab1fcec37ac5f3b0e9b1bcec296c4f3b0b5b1dcec3b6c573b093b19cec241c473b0f6b1ecec27ac5b3b0f9b1acec11ac4b3b0e3b1ccec2a6c533b0fd518cec8c74433b0e8d1f4ec26345d3b08cd1b4ec238c4d3b0d031d4ec2424553b0ebd194ec3c4c453b04551e4ec1194593b0a011a4ec9c74493b0a591c4ecfc74513b3f75184ec3d24413b0b21078c4fc761e622f1d85e88dc7616f20404938ec2804763b09f9158ec36a4663b188304d848c76771a0a009e8ec10b45a3b31451a8ec39b44a3b11c11c8ec3db4523b0d99188ec228c423b09c91f0ecd8745c3b26d904714d8761d1a261d885d8e876174a2a1d85c78c8761a520e2e910ec10b4783b08a3160ec1034683b31c9120ecc514703b0fbd140ec3874603b0e6d100ec47047fdb0cdf17f6c3db46fdb08ed13f6c283477db0adf15f6c272467db))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8e31e35c3e1c58d70a471a35c251c48d738991c35c3d2c50d70acb1835c372c40d70d9d1fd5c3ef45f57093b1bd5c2eec4f570b7b1dd5c39ac57570e6d19d5c5104475736d11ed5c25b45b5708ed1ad5cb42c4b571a971cd5cbacc5357048d18d5c2634435709091f55c11245d572d2b1b55c34b44d570b2d1d55c337455570edd1955c368c45570ba31e55c3e9c595704571a55c293c49570e0f1c55c373c51570b7f1855c3d144157272b1f95c234c5e570d331b95c521c6655272b82008ecae1ea62b2b85598901266570e711195c34cc7a570fb30c454b4ae2382352b9495894ae143e392b99c589f2a525704011895c39c4425709e51f15c3f345c570dc91b15c2f244c570fc91d15c371c54570f671915c38dc44570db71e15c2f5c58570e991a15c22cc48570cb31c15c254c50570b531815c38cc40570bb31fe5c23c45f970de11be5c3a9413b127cb82008ef2e1ce22bcb84f28cf2e4d9623cb86b08f72e16c22dcb86b38d72e124e25cb87138e72e1e8a29cb8a8d8c72e11a621cb85e98fb2e14e62ecb8e368db2e1bca0b389365c39c475970f231565c37fc65970fff1165cc52c799704251665c289469970e251265c285c71970ca31465c2a3c619729051065c353c7e970fef17a5c496c6e9735b513a5c234c769708b315a5c3ecc66970a7311a5c262c7a97095316a5c24e46a97043d12a5c394c72970b0b14a5c581c1bb1314b82008852e1ce23e4b84f28b92e5716364b87288992e1ee23a4b856b8a92e17ce324b86f38892e1b2e3c4b87a28b12e2a36344b93fa8912e11a6384b84cc8a12e1a96304b87b48812e1c1a3f8b8d6e8be2e758a378b97b189e2e172e3b8b87418e38a57170edf1a994ce2e0802238b84f28f62e1f9a2d8b87918d62e1e5a258b87be8e62e11fa298b87518c62e1346218b87338fa2e16ae2e8b877f8da2e1f9e268b87a28ea2e15862a8b98c08ca2e1716228b87c58f22e08962c8b85258d22e12a6248b85a98e22e11a6288b85698c22e1ca6208b87198fc2e17662f0b87458dc2e17a6270b84f98ec2e1d662b0b84cc8cc2e16d2230b84808f42e776a094e9685c3a9c6a170bdf1285c11bc72170a1f1485c28fc43e5310b82168842e19c63e0b871e8b82e1d1a360b9ba98982e5ca63a0b86ce8a82e57a6320b9b688882e7da63c0b84e68b02e1776340b87dd8902e1e96380b84658a02e12f6300b869d8802e168e3ff387368bfce288237f3847689fce274a3bf396ca8afce196a33f3845288fce1dc23df38d4b8b7ce5f6635f39b79897ce1d4e39f385ef8a7ce08de31f3850f887ce1dbe3ef3879b8bbce192e3f109b79c10044de70fcd1d79cc3cc55e739731979c372445e70bc91e79c3f2459e709d71a79c2f5c49e709d91c79c3a6451e7186305d94c3ce13ca20f387e68fdce1e462f73866e8ddce1dba277385278edce1c1e2b7385bf8cdce1a5e237385ec8f5ce1a522d7387a28d5ce176625738c318366272e7042d14b9c367462e72bd310b9cdb447ce73ed31739c27346ce70bbb1339c3eec74e70f4b1539c232c64e7097b1139c2d1c78e70e6d1639c510468e713a51239cb65470e708a51439cbecc60e70a1f1039c325c7f670ea713594bece13ca37b387e689ece1e463bb387be8aece11fa33b3867e88ece1dfe3db385878b6ce1e5e35b384a7896ce1e8a39b386948a6ce11f231b38561886ce1ee63eb385a983e2a5d6709351b59c36d4139926b382168eace7da62ab398698cace139a22b385dd8f2ce1f762cb387a58d2ce119624b384bd8e2ce1a7628b385a38c2ce1cda20b38a208fcce12da2f3384768dcce274a273396ca8ecce196a2b3384528ccce1dc2233396198f4ce23822d3394998d4ce171e253386678e4ce6802093e9499c279462670dff1099c3ffc7c67044f1719c11fc6c67092f1319c34a474670f451519c496c646708d31119c3ecc7867098b095d4b0ce1ce234338791890ce1c4a3833877b8a0ce151e30339482880ce1fde3fd382178bf4e1a5237d3892d89f4e13b23bd3846983eca57a7042d19e9c2eac47a7046b1ee9c3d2c5ba70acb1ae9c24ec4ba70b7b1ce9c39b453a708ed18e9c479443a70db5049a4fb4e12e22ed382168db4e1a9a26d386da8eb4e12122ad387d28cb4e79a622d39241839b279a7042d1669c23b469a713a51269c24d471a70f471469c3b2c167530d384f28834e1b723f5387dc8bd4e4e860af69ba9c10b44ea70f871da9c291c56a7094719a9ce26446a70f4b1ea9c2b2c5aa70dcb1aa9c2eec4aa70d471ca9c2dec52a70e6b18a9c39b442a736d11f29c617c27492e5382168d94e5b6a26539ed88e94e377e2a5387fd8c94e080e22539d618f14e1e962c5384658d14e1a9a245386da8e14e13b62853869d8c14e168e20538af68fe4e45c6231c97c9c291c6f27389913c9c2b2c77270b7b0bdd4ae4e1146339384bd88e4e16f63d9398a28b64e1e96359385658964e1f86399385dd8a64e1a8e319382358864e148e3e939b688ba4e11c63693874689a4e30be04129d49c228c5527091b1949c346c45270f4b1e49c232c59270ffb1a49c111c4927097d1c49c38f4512708e31849c25344127331310d14fc4e19722f13845c8dc4e16222713870a8ec4e1f022b1385f085dea662708a31189c3fec7a2736131689c2c546a2736d11289c3eac72270e6b1489c232c62270dcb1089c331c7c2709471709c76ec11c5361385dd8984e1ff62a629d09c106c54270e1b1909c3d2c44270ecb1e09c2eec58270ffb1a09c29ac74c52413848d8e04e1a36281387a58c04e1196201385dd8ff8e1f562fe39b6884b2a6fc73be3045149f8e72c63e629df1c25ec57c70d7b19f1c2dec47c731451ef1c3d2c5bc708cb1af1c2b2c4bc70bc31cf1c3fec53c70cc718f1c291c43c7097d1f71c38f45dc708e31b71c25344dc71b651d71c2b9415252ae384bd8cb8e1e9622629171c27b408253ce384f28b38e1e4634e384f98938e1a96124c9c71c3f3451c70f231871c37f441c70bfd1fb1c47741f452f638d7d8dd8e7ec2) (ReplayFast.packedGroup 6 0x21a787fe895d27d4f173d12ba4ba9e13ca36a786ff89a9e1ffe3aa788458aa9e1aa632a7866988a9e16a63ca785698b29e19e634a786b98929e584e38a785228a29e1e8a30a787228829e1a8a3f278a098bc9e13923727991389c9e1c7e3b27821f8ac9e127e3327854b88c9e1fbe3d2785378b49e1c3e352787af8949e134e392784ef8a49e116e312786578849e1c5e3e2785ba8b89e328236278b318989e2f763a2785658a89e130e19869913c37fc444f04531e13c294c15fd2c2794588d09e4e8e2427849f8e09e08a6282784e48c09e1bfe202787ff8ff1e1c7e2fc7821f8df1e147e27c7854b8ef1e1fbe2bc785378cf1e1c3e23c787af8f71e134e2dc784ef8d71e116e25c785ba8e71e178a29c788208c71e328221c78b318fb1e2f762ec785658db1e701226c787558eb1e130e2ac7823c8cb1e08e222c786918f31e16462cc786678d31e13a224c782418e31e6fca28c789b98c31e1ef220c78cc38fd1e1cf22f4786578dd1e1ad20f0493a3c28fc768f327515a3c98f419bd33479ec388d1e13723d47853c8b51e08f221469aa3c251c11c5254787918e51e1d86294784e18c51e1d0614a490a3cb42c7c8f0bdf1723c3cdc6c8f046f1323c28fc748f0c971523c3b7c648f0ea71123c3fdc788f27871623c287c688f09e51223c504c708f0f451423cfe1c608f0ecf1023cd0041f1d3f8793fa8be1e171e37879ada8333a4f0f0d9d1dc3c287c570f141319c3c2794470f0f4516f24f61e4ed62d8792c38d61e450e2d0a92c3c3cdc730f09e514c3cea1c630f0bb910c3c3ee47d0f0cf71743c293c6d0f0c971343c3a9c410d3a879b838aa1e710e3287870788a1e7e0e3c8786be8b21e7b6234878ace8921e21da27e29c43c3a9c510f0c971843c3fdc410f27631f83ced8c5e0f2ae30a204dc1e11322707850f8ec1e192e2b0787538cc1e5a0e230786ce8f41e17be27629683cc2ec6a0f37fb1283cefec720f27631483cea4c620f09c91083ce81c7c0f08cd1703cccec6c0f38631303c3d2c6c253a0782168a81e41b6320786568881e163a3c078fc48b01e480e340784a68be6a480f38631c03cd84c500f3ac31803ce84c400f0f4b1ffdc25f45ff70f870e384dfee4ec627fb9bf185eea77f70edf15fdca1ec67f7040111fdc39c47bf70fcd16fdc3c8c6bf70dff12fdc9dec73f7042514fdc289463f70e2510fdc27bc7df70b71177dc2a8c6df70a8f137dc353c75f735b5157dc81ec65f7272b117dc22cc79f70a2d167dc3ca469f708d3127dc254c71f70fb3147dc362c61f70e53107dc27647ef70b3d17bdc27846ef725011fda49dee08023b7b87e68adee1e46337b9c5d88dee1efa3d7b847e8b5ee1c5a357b8496895ee1dfe397b87e78a5ee129e317b8561885ee63023e7b93958b9ee1716367b8469899ee12a63a7b85e98a9ee1a66327b87d9889ee14e63c7b84f98b1ee1316347b86c5891ee1ca6387b9dda8d4d250f709e5183dc3d14127d207b87388feee1e462fbb86ff8deee1ffe27bb9c5d8eeee084a2bbb85128ceee1c4a23bb86b88f6ee19462dbb85478d6ee1a9e25bb93958e6ee6b6a29bb84698c6ee116621bb87d98faee14e62ebb84c58daee12a626bb821e8eaee1ca62abb85858caee17b222bb86ec8f2ee13c22cbb8b038d2ee2c0224bb8508838e271770ccf145dcab64127d30bb87e6882ee1e463f3b866e8bcee15ba373b876e89cee1b463b3b85d18acee7876253a999dc3a34467708cd1e9dcd56c5a770f111a9dc23947275253b9a1d8293a72770a01149dc10b462770b6b109dc3bac7c77091b171dc3cec6c7716b5131dc3d2474771f89151dc29d464770ca1111dc2a747a693c3b84f28b0ee1e8a1e9e9a1dc100448771e9f1c1dc230c5077375b181dcbb6c407708d31fedc3d4c5fb70ab31bedc9cac4fb70d991dedc266457b70dcf19edc2ca447b709691eedc9b6c5bb709011aedc23344bb70acd1cedcd56c53b708e918edc239443b70aaf1f6dc2f443b192edb87388db6e5e5609e4936dc10b475b720db156dc32b465b730db116dceb0c79b7097d166dcf1d469b73a93126dc2c7471b73863146dc7e2470b530db86a68816a41b728eb1fadc25f45eb73c1b1d614dd6e0892275b9aad8ed6e66b62b5b972d8373a66b709e511adc9cac7ab7096516adc38443b5d355b84b88956e131a395b84668a56e6986315b84848856e36ca3e5b9c318ab425cb7042d1b2dc886c4cb70cad1d2dc816c54b73ac3192dc629444b7097d1e2dcf1d458b73a931a2dc2c7448b71cbb1c2dce84c50b70cd9182dc434438e1205b84a68fe6e199a2f9b84518de6e5b36279b85d58ee6e1cd62b9b87a58ce6e1b96239b90e18f66e128e14a096cdc28046b37097112cdc10b4733708a314cdc242463372f1b10cdc38f47d3708e3174dc3e1c6d370447134dc291c75370e47154dc3d2c653708cb114dc2b2c79370ecb164dc25ac69370ffb124dc346c71370ccb144dc386c61373c75104dc33647e370b1d1f894bc6e1402371b845189c6e12fa3b1b90e18ac6e080e331b870388c6e1e963d1b84658b46e1d96351b85a58946e0836391b848d8a46e1f0e311b86b58846e1a763e1b853d8b86e19b2361b84718986e30be3a1b941a8a86e74d2321b850c83e02443720eb1e0dc253458370ccd1a0dc10b4483708a31c0dca3ac5037097d180dc3fec403704071ff5c281c5fd70e071bf5c3d2c4fd708cb1df5c2b2c57d70ecb19f5c2d2c47d70fcb1ef5c2eac5bd70eeb1af5c106c4bd7091b1cf5c226c53d70b9b18f5c356c43d70a3b1f75c25ec5dd70f071b75c3e1c4dd70e2b1d75c34ec55d70b471975c28ac45d70eab1e75c336c59d70a7b1a75c39b449d708e31c75cf94c795128eb851e8c3ae267630749075c10b47ed73ac317b5c6d946ed713e904be49dae11463b6b849e8adae157a336b845e88dae137a3d6b90b58b5ae5f26356b8471895ae1c7a396b87468a5ae5ca6316b95c985eea42d70e711f35c25c45cd709e51b35c3f344cd7042d1d35c3c8c54d708a31935cc42c44d7)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2f2f853b8dcbe16ee22f09397c3984765f04671597c259c45e1332f97e788cbe081a3d2f87ef8b4be1c7e352f8451894be227a392f91788a4be2b3a312f8876884be70ee3e2f86ac8b8be156a362f8dc9898be287e3a2f9c4c8a8be6ab208e29917c37fc445f0fff1e17c329c585f0faf1a17c347c485f0b9f1c17c117c505f095f1817c2fdc405f0b751fe7c294c6b2d2fcf86ff8df3e1ffe27cf9f678ef3e1a6e2bcf84b78cf3e19de23cf87778f73e17de2dcf84fb8d73e16ea25cf85298e73e14f229cf84e28c73e7e8621cf9dea89d527d9f0dff1767c3ffc6d9f38cf1367c2f1c759f0ab71567c29dc659f09771167c2ddc799f0dd71667c2dd4699f0a531267c29e445e138cf87ff8a33e1ebe30cf84518833e1bfe3f4f91c78bd3e5a9e374f87ca89d3e14a63b4f87c98ad3e1726334f867f88d3e1afe3d4f8b938343a5a9f0dff1aa7c10fc4a9f0b751ca7c38fc529f042d18a7c228c429f0ff71f27c40ac5c9f0a791b27c27744c9f0bdd1d27c2ab4549f0a631927c965c449f12fd1e27cfa3c589f17031a27c3fec489f04071c27c281c509f3c0f1827c3d2c409f08cb1fc7c2b2c5f1f0b4b1bc7c22ac4f1f0d6b1dc7c276c571f0d3b19c7c3aac4fed238f86ff8f63e1d2a2d8f86ca8d63e138a258f87878e63e121e298f82138c63e1a1e218f85ba88bc27d1f0dff1747c2eac6d1f046b1347c3d2c751f0acb1547c332c651f0b7b1147c823c791f3b0f1647c3a54691f09c51247c3c3c711f090f1447c343c611f0b7515684823e1bfe3f0f86ca8bc3e1f2a370f852989c3e2d0e0d0e9d87c37fc561f0ff71987c5a1c461f0a79021f4f43e1b3a2d0f87fb8d43e1bfe250f821f8e43e1ffe290f85298c43e1cba210f86ae8f83e16ba2e0f853c8d83e3cba260f870f8e83e1fbe2a0f871f8a7da641f0a011107ce1d412e13c0f84b88b03e11b6340f856d8903e1596380f86e58a03e1d56300f873d8803e14e23ff782388bfde1b9a37f78668850f24fef09711dfbc373457ef0a7119fbc11c447ef34f51efbc78dc5bef0e491afbc9bd44bef09311cfbcf35408a929f784d38c7de1ffe21f787af8fbde116e2ef782168dbde1cda26f784bd8ebde1af62af785bd8cbde1ef622f7847d8f3de1e962cf784658d3de159624f787658e3de1b9628f785558c3de1bd620f7874d8fdde14b62f7785ad8ddde1db62777849d8edde17762b7787fd8cdde120e237786958f5de19562d7787b58d5de13d62577868d8e5de1f36297782438c5de198e217782358f9de14362e77871d8d9de148e2677854d8e9de13962a77943b8c9de139222779fa18f1de628a2c7782068d1de1d4e247784e28beda70ef334705d34a1de12e230778451881de1a1a3fb78586860625f6f08a31bdbc28fc4f6f0edf1ddbc29bc576f093f19dbcc514476f36d11edbc835c5b6f08e31adbc284c4b6f0a011cdbc25c4536f09e518dbc228c436f0e0d1f5bc2b7c5d6f0d031b5bc337c4d6f38371d5bc38bc556f0b45195bc3ff4456f2e2d1e5bcd0dc596f0fbd1a5bc2e3c496f3f031c5bc2ee4516f0ca5185bc2734416f0b4d1f9bc124c5e6f094d1b9bc24244e6f04551d9bc3f54566f0e89199bc3624466f09b11e9bc34d45a6f0ad51a9bc34044a6f09311c9bc3814526f2a37189bc2f94426f1add1f1bcf38c5c6f10071b1bc234c4c6f0d831d1bc112c15852a3787918c8de406e223784e18f0de1f462c37912282e2a686f097d121bc2af442b9383792ab8a0de56ae30379fe686d92406f09e51febc3de45faf0b451bebc2a944faf09c31debcb8b457af0b8b19ebc112c47af09531eebc234c5baf0e331aebc27cc4baf21d71cebc6e8453af1b6518ebc2b94347921d787388fb5e12e22ed784f28db5e114626d785a68eb5e09262ad785898cb5e129a22d784848f35e1a122cd7866c8d35e171e24d784788e35e307628d785dc8c35e2cd60cce906bc38f47eaf0e8d17abc8c746eaf097d13abc273476af0db507ea4ad5e4aae33578db288d5e15ca3d57822a8b55e15263557875e8b2724aaf09711cabc228c52af0b4d18abc124c42af208304844f95e14022e5784b88d95e1bfe265787ff8e95e13022a5786c08c95e12a2225786a88f15e1fe22c5782048d15e1d8e245784cb8e15e1cae285786ab8c15e19ae205784f38fe5e14a62f9785ba8de5e14f227979c048ee5e13922b9784e28ce5e2882239784d88f65e12f62d9787a582aaa6b2f0a791ff84965e085a399784518a65e13ba319786ee825f2432f09e51f4bc22645d2f0fb91b4bc3a9c4d2f108b1d4bc394c552f0d53194bc3d4c452f0cd31e4bc3b4c592f09531a4bc2d4c492f08d31c4bc2b4c512f09d3184bc22cc412f0ef31f8bc2e2c5e2f0cf31b8bc34cc4e2f0d4b1d8bc35cc562f048b198bca69c462f09c91e8bc28045a2f09e51a8bc228c4a2f0dff1c8bcab9c522f0e93188bc3654422f0a531f0bc3e4c5c2f0b931b0bcc89c4c2f08ff1d0bc33fc542f0a67190bc355c442f09771e0bc3bbc582f045f1a0bc36fc482f0bbf1c0bc35fc502f08e3180bc3d14402f32751ff3ced1c5fcf1a6b1bf3c3e1c4fcf0a471df3c251c57cf0f4b19f3c2b2c47cf0dcb1ef3c2aac5bcf0ccb1af3c39ac4bcf0a711cf3c11c453cf34f518f3c3abc43cf0cdf1f73c28345dcf21a71b73c2afc4dcf0b2f1d73c28c4364d2ae784f28cb9e1bfe22e787ff8f39e1c7e2ce7821f8d39e147e24e7876f8e39e152e28e787ef8c39e14de20e7870f8fd9e1ebe2f6784d38dd9e13be2767845b8ed9e16ea2b6797538cd9e34d6236798a28f59e617a2d678b318d59e1596256786658e59e1d56296784c38c59e78ce2167849f8f99e178a2e678bdd8d99e604e266785918e99e6fca2a6787228c99e26e622678cc3832ba78cf09e51633c3d1468cf1add1233cc9d470cf2fa71433c331460cf0ac51033c32bc7f4f3ea707174be9e14e237a7823889e9e19be3ba785008ae9e141a33a7856f88e9e14623da787188b69e1f0235a786578969e15a239a790d3838ba534f040d18d3c3b7c5d4d) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x37e53c20c4dccb0830f793420c661c90830a3f3820c333ca08310ab065758106147e404194f2824faff0309e52fc0c5eecdf035d8127c0c28fcef03093f2bc0c3d14cf0339e523c0c8cf4f7030f872dc0c690cd7030f4b25c0c2eece7030dcd29c0c3934c7030adf21c0c337cfb030a0d128f5760683026d81874a9360625967581ab00956061776658187dd916061e96798184659660612566981879d926061f0e71818715946061a76618185a39ac02830312cb3f40c2eecbd030fbb3740c3d2c9d0308cb3b40c24acad030bab3340c3cec8d030f873d40c38acb5030d6b3540c34ec95030b473940d8a04a50304792b0058a06d6024281868a9f206092a5c81823e9b20614fa4c8182169d2061d225481b78099206195a4481848e9e2061a3a5881a0409a2061d1a48819bbe9c2062c4a5081853a9820653fa0490a040c228cfe0308e32f80c25342d696f0184b893c06085a7701845195c062676670187b691c0619da7b01847696c0646fe217cb580c28049603042d3980c3a44a60379013180c25f486030e1d3e80cd384ba03133b3680c3a349a0313a53a80c23b4aa030fa53280c32d48a03094107f05e406085a590184519a4061d224901851e9c4061c7a510187de98406597e410187369f80611c65e0182499b8061a3a4e0185729d8062c4a17a4ab00c10b4cc0324132300c4b2cf40309bd2d00c2eecd403097d2500c3d2ce40328eb2900c106cc4030f872100c2c7438e17c018500970061d2233feb600c10349803090d3a00c3834563d540186ce99006d002440184869e006147e580199c3824fad0030a012400c3a44e00330bd2800cc514c00316632000cc7247fff0acb17ffc3a546fff047913ffc28ac77ff098715ffcf7fc67ff0f0111ffc2a0414c13dff84f28b7fe53fe35ff87f2897fe1e8a39ff851f8bc5253ff09e518ffc28fc43ff0ccf1f7fcb7945dff2f151b7fc24fc4dff0de51d7fc69ac55ff0d23197fc2c8c45ff09331e7fc34cc59ff04831a7fcdf9449ff0b531c7fc234c51ff1373187fc33cc41ff09731fbfc3de45eff19871bbfc39e44eff155b06574edfe683e2b7f86ce8cdfe17be3d7e91bfc3a3427493d7f944f8b5fe147e357f8753895fe4d7e397f84d38a5fe14de317f84b8885fe085a3e7f84518b9fe577e367f857e899fe1dfa3a7f866b8a9fe13fe327f85e2889fe12463c7f87438b1fe130e347f85c3891fe1e96387f85658a1fe1b96307f85d5881fe08f63fbf86d58befe1b9a37bf85e689efe08e23bbf872485e0a577f0a0119dfc25c4477f21bf1edfc26045b7f0d811adfc25444b7f0d511cdfc3b5c537f0db118dfcf65c2f7521bf98a28fafe1c3e2ebf845b8dafe2f76093e935fc2794757f08c3155fcf27c657f0fb9115fc3d14797f0edf1f9f4b2fe085a34bf8451892fe147a38bf871e8a2fe1cda30bf8471882fe129a3b3e9f9fcd77c5e7f0a6f1b9fc38fc4e7f0a971e9f4ecfe085a2b3f848e8ccfe117a233f963185ad27a7f09a7169fc598c6a7f0acb129fc332c727f0eab149fc27ec627f2e63109fc387c7c7f0cdf171fc28346c7f0adf131fcf0fc747f0e95151fc11e4647f0471111fc38c43ced3c3f981f8b0fe158a343f8662890fe1c5e383f86578a0fe703e0b8e981fc2804407f09711fefc29c45fbf04711befc3f444fbf0a311defc690c57bf0f8119efc8cf447bf08d11eefc4b2c5bbf16bb04844d77e12e225df84518e77e66be29df84928c77e164a21df85f78fb7e1cc62edf9c6f8db7e16de26df931e8eb7e4fea2adf84cc8cb7e1b3222df84948f37e5aba2cdf85178d37e158a24df986f87eb271bf0479146fcefbc1d1d30df82168837e1eb63f5f846d8bd7e1196375f856589d7e13363b5f8b158ad7e1eda0bf899afc2a5c46bf379f1eafc2ad45abf0e3f1aafc387c4abf09a71cafc22dc52bf0cdf18afc598c42bf25f51f2fc98f45cbf27f51b2fc2b2c4cbf09991d2fc366454bf0ccb192fc3aac44bf3d3d1e2fcb57458bf2f5d1a2fc38bc48bf0ccf1c2fc2b1450bf0479182fc11c440bf0a711fcfcc0f45f3f108319074de7e1c7e279f84d38ee7e116e2b9f866f8ce7e11be239f88208f67e25962d9f92098d67e4bea259f931e8e67e4fea299f85dd8c67e1332219f86cc8fa7e1e962e9f84b48da7e7a7a269f97ae8ea7e08362a9f87c38ca7e199e229f823c8a232793f09e7164fc3c3c693f0bf7124fc27dc713f0a2712fe4a27e13ca309f82068827e121a3f1f87068bc7e6502371f875389c7e1fee3b1f876f8ac7e13ca331f851f88c7e19be3d1f856f8b47e127e351f87a28947e4c7a391f93fa8a47e1332311f86cc8847e171e3e1f82008b87e24b6361f85948987e11a63a1f84808a87e1a96321f86748887e35ba3c1f8d7d8951a583f09bd04be4d07e1c7e241f85378afba703f09e5140fc766c603f125b100fcc2347fdf0ca517f7c69ac6fdf08d313f7c299468e93bef9a0082d3a57df0a9719f7ca5bc47df09b91ef7c3a545bdf04791af7c387c4bdf0bdf1cf7c269c53df0ea718f7c3fdc43df0b8f1f77c333c5ddf0a3f1b77c3b7c4ddf08b71d77cd00455df093f1977c504c45df30bd1e77cc51459df16631a77c2b2c49df0ccb1c77c3aac51df09871877c11c441df0a711fb7c10b45edf08a31bb7c230c4edf0d231db7c2c8c56df37e519b7c4dcc46df0e031eb7cc83c5adf0e6d1ab7c39ac4adf04431cb7c372c6a8d296f85ef8c5be1d4e2f9490b7c26847cdf0bdf1737c865c6cdf3e571337cf43c74df09711537c10b464df08a31137c37fc78df0fff1637c272468df35af1237c343470df0b0d1437c3edc60df0e9f1037c26fc7f5f0bbf17d7c3efc6f5f0d3f13d7c283c775f0a5315d7c2dd4675f09c511d7c29e47b5f09cd16d7ca75456c135af86ff896be645e39af98d78a6be14a6043e98d7c3ffc435f0f5f1f57c37fc5d5f3caf1b57c34dc4d5f0cef1d57c3bbc555f0bef1957c27dc455f0b751ce74f2be471e2caf87fb8d2be1bfe24af821f8e2be14f228af85ba8c2be4e5e20af99978fcbe178e) (ReplayFast.packedGroup 6 0xacb26c8c2c1ceb2309872ac8d9a44cb230d2322c8c2c8cf32304832cc8cdf94d323137324c8c380ce323198728c8c39b4c323041720c8c1074fd230a652f48c3914dd230d692748c2c14ed2308f32b48c254c51696691821691a461d2a7a91876296a466ec26a918c9b92a46318e7291865688922a52309e53148c10b4852308a33e48d6f84b92341113648c2954992308a73a48c2a9ca9230f173248c26bc89230baf3c48c2a7cb123099f3448c297c91230d5f3848c37dca12331453048cc2f481235e113f88c5eecbe230b1f3788cc7249e2373a13b88c2e54ae230e953388c263c8e230f4f3d88c598cb62309113588c2b2c962309873988c348ca6230b233188c120c862337e53e88c4dccba230f793688c380c9a2319873a88c39b4aa2308af3288c110c8a230a653c88c3914b2230d693488c238c922314ab3888c690ca22308d33088c11246d31411184ef9f84608de78c0af08d6f84dc2346112708cc2f4ec2331452b08c5eeccc23501118e45184612e27a1182169684611466a11868692846161a72118786948461de2621185f89084689c27c1185dd970461f766c1187a593046119674118495950461e76641184bd910461c567811869d960462f766811b050920468fc2701196aa839b2a0230b953008c345480230e953ff0c598cbfc312cb37f0dad049fc30acb3bf0c2eecafc30f4b33f0c3e1ce48147e1874890b02f7c314132df0c230cd7c30edf25f0c3cdce7c30bdf29f0c28fcc7c3046f21f0c287cfbc30c972ef0d4b04dbc375e126f0c1034a74175e184f29578696c265e18522917861e8a79e18a1b9678691c269e18f6e92786134e71e18500947861bfe61e1b9b0907868dc27ee185c097b86178e6ee1869b93b861f6e76e1853b95b8612ee66e185bb92b028dc31da53d70c294cb5c364c13570c29e495c30e3f3970c3a9ca5c330553170c3f7c85c30e1f3e70c5104b9c3097b3670c3d2c99c30b5b3a70c2eeca9c344e13270ccd54958144e184b89e386114658e186869a386161a0ecca470c2804e1c309712870c37fcc1c30fff2070c2604fec30d812fb0c2544dec30d5127b0c3fc4eec304092bb0c265ccec30e5723b0c355cf6c30cd72db0dcd84d6c30a532fd052d86bac253a0b9b0c3ffca6c30f5f31b0c37fc86c314373eb0c2dd4087d5d6187539b5863b4a4d618a1b9d5861146556187ff9958614a64561ba309e58616c6596187b19a58608ce4961872b9c5861e7e516185ba985869cc2416192cb9f98613725e61853c9b986d4c2090ea730c3fececc30f4b2b30c2eacccc336d12330d4984f4c30cbf2d30c2834117d6a61823c929861c9e72618b8d82f3aa4c309713130c3fec84c30e073e30ddb04b8c30f4b3630c3b2c98c30e4d09c15d18613be546185009918612e2446187ff9e186ef42586184c09a1861b02486184a89c1861aa2506187f898186132e4061866b9fe8616ea5fa1bc609be8614f24fa1aa608fc22ef4309a72bd0c29bccf430e1f23d0c7b74f7430b752dd0de304d743089925d0c38fc958173a1823c8f1d2a7430ea731d0d4b0487434ca13ed0c50dcbb43532136d0c76949b431edd3ad0c2dd4ab4356a132d0d3a848b4308993cd0c29e4b3430fdf34d0c38fc93430a9738d0c277ca34309a730d0c29bc834308b73f50c387cbd4327633750ccc0c95814ea187ef9da8613be78c0ab50c3674cd430e3f2350d6a84f5430a79182a56a8695426aa1a7908c15295430ff73950c2794a5430fb93150c777485430f0b3e50c234cb9430d333650c69ac77294ca1855a9d286134e54a18f6e99286ce4244a1854b9e2861c3e58a1845b9a286286e48a18ed29c28614a650a184ef90282c14304791aaa5028614de7f21871f97c86d6426f2187ef8cd1a9e4309b93b90c29e4ae43047932e059c861bfe472185ff9ec8612ea5b2186ba825fad6435bc12590d8c84e64314372990c294c3b4963218a1b90c86b3827d21a66097486628a6d218ed29348613ca75218451954864bfa6521844c914861f727921a7109648663ca692198e492486f78271219b6894486d042612185d59048608c67e21855e9788643466e2187a58cc4a9c4308a33b10c3534ac43094d3310de0848c4331c93d10c2e54b44304953510c3a54944316633910c4b2ca4431a433110c2b2c84430fbb3e10c238cb8430ccb3610c3aac984308cb3a10c3a34a8430e2b3210c35ac88430b471f7e5e08663ca5821bde09a086085a482184519c086152a50219b68980861756402187359ff061e965fc186e59bf061a8e4fc184a39df0611c657c1871e99f0646fe47c18c8e825f2f7835601130056f06085a6bc1845192f061bfe73c185ff94f0613ba63c186bf90f061cfe7dc1852997706b3826dc192cb93706e58275c184dc9570614f265c185e791706121e79c19a008393ab383097134e0c3fec93830e0738e0ddb04a3830f4b30e0c3b2c83830d4d3f60c2eacbd830a7b3760c24249d8336d10cc15db061ff656c1870399b061e9646c187659eb0617565ac1853d9ab066da20dcca560c294c4bf972c1823c8b07aa58309a13160cb9bc286d42c1851e9f306126a5cc1879a9b30619aa0fe0a660c24ece9831cdd1f9e55306138a58c0b260c243c89830a0f3c60c2724918158c184e49a306f6821440a460c7b74e1830b752860cedfcc1830bdf2060c3a9cfe8309e52fa0cca04de8309a727a0c387cee830a6f2ba0c3fdcce830edf23a0c2a5cb6817b419ecb82ec2b6830e3f3aa05ad0612e24b4187439cd06130e534187a598d061596434185d59f50608f65d4186e69b506179a4d4186a685e0aea8354012aa0db004ca8330bd22a0cc514f28316632ca0c2b2cd2830ccb24a0c28ace2830f2b28a0c3aacc2830aeb20a0c326cfc830d9b2f20c116cdc830ddb2720c27ecec830b072b20c2a1ccc8309872320df004f4837f812d20cc5bcd4830e952520c11e4d8817241821694906164662419bf29090669c27c4189b9971063b3e1d5ab620d8104988308c33a20c348ca8830b233220c120c8883)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x59d184b89a7461ffe49d1adf09c7461fe251d1820498746132e41d1872b9fb4619ae5ed1b2a883b5adda30fff2768d6f84eda34ad12b68d1344cda30faf2368c347cf5a30e9f2d68c257cd5a3655105af52b46085a72d1845194b46b7c262d1823690b4613ba7cd186ee9734616c66cd187b193346135a74d187bf9534694a264d185ae8b38289a35be13c68c7b74b1a377513468c34dc91a30bef3868c107ca1a30dc53068c2d7481a309c93fa8c7eb4bea30b5b37a8c9d549ea3126d19ea5dd46085a5751845199d46b7c24751b6a89ed4614da5b5186b19ad4613fe4b5186e29cd4616ba53518ca198d461d0e435187a59f54617565d519b688691adaa35be126a8d1544eaa30fb72aa8c23dccaa30b5d1f8451546b7c27951b8a89654616ba69518a209254614fe3144b8a8d6f84a2a33d0930a8c29fc82a344e13f28c3714bca3047b3728c604c14f54e5184f29d9461dbe5651b528999461f72465187739e9461bee5a51877b99302d4a30fdf292852946172a725198618db42a4a36c513128c239c84a309373e28c2cdcb8a30fb73c605b14611464c51bc289d1461ac6545187ab991461bde4451872f9e302f0a31edd2c28c1004d0a30e712428c2794e0a3042d2828d6f84c0a30b752028def84ff2352912fc8c3e44df23045127c8c2944ef2309c72bc8c385ccf230b1723c8c3e5cf7230ad72dc8c3b9cd723314525c8cc2f4e72317bb29c8dce84c7230de721c8c2f9cfb2323952ec8c598cdb23) (ReplayFast.packedGroup 3 0x216ea098c2dd4fc630f372f18da0c4dc6344312718d08c4ec635a312b18dc8c4cc630fc52318c385cf4630baf10b7568c61f226a31848b928c61e2e216eb918cc514a46330bd3118d9f44d8614231852a9f0c6162e5c3186d7885bad8635be12618c287ce86350312a18c2b5cc8630fef10b7510c6138e78318593960c6154e216eb418c239c906309373818c2cdc42dd50318bdd980c6472a40318b319ff4615965fd186659bf461d564fd185839df46cd2230eeabe8def443b4967d1874391f4677620986bde8c3ffcb7a34e5135e8c226497a30a7939e8c7974a7a3097131e8c3ffc87a35be13ee8def84bba359d136e8dbb449ba30a093ae8c3824aba30da732e8c119c8ba309673ce8d954416cd)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xcb73798c39bc9e63091f17375dcc61bfe573187ab99cc61aee473186f79ecc61cbe5b31867f9acc642de7bd0a598de4c4e66309a12998d34c4c66359312198c3e5cfa630bb72e98c3dbcda630a9f10b7534c611ba7531852b954c608ee65318477914c61b3e2e6ebc98c3cdcafa1593186ff9a4c68262493184ab9c4c61cee51318577984c61f3e) (ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x4cb1bb989d2c6f26254b1adf0992c6134244b1b0589e2c6966258b1a4589a2c6530270b0a458d6f84730170b1850f942c608de216eb058c3ffc81630b3f3f98c3a5cbe63) (ReplayFast.packedGroup 0 0x85635be13e58db2c4b96332270a1b5b2c6286e))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 8 ||| pos 36 ||| neg 76 ||| pos 86 ||| neg 96 ||| pos 100 ||| pos 106 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| pos 36 ||| neg 76 ||| pos 86 ||| neg 96 ||| pos 100 ||| pos 106) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) (extraU2 : Valid (CertH5.Sinz.extAssign p w) (neg 38)) (extraU3 : Valid (CertH5.Sinz.extAssign p w) (pos 8)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed312Bank.Shared0.bankLink m sz extraU0 extraU1 extraU2 extraU3)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| pos 36 ||| neg 76 ||| pos 86 ||| neg 96 ||| pos 100 ||| pos 106)) (b8 : f 8 = true) (b36 : f 36 = false) (b76 : f 76 = true) (b86 : f 86 = false) (b96 : f 96 = true) (b100 : f 100 = false) (b106 : f 106 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 72, 153, 172, 193, 200, 212] := by
    by_contra hno
    have : (neg 8 ||| pos 36 ||| neg 76 ||| pos 86 ||| neg 96 ||| pos 100 ||| pos 106).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 17 : Nat) ||| 2 ^ 72 ||| 2 ^ 153 ||| 2 ^ 172 ||| 2 ^ 193 ||| 2 ^ 200 ||| 2 ^ 212).testBit k = false
      have h17 : (2 ^ 17 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h72 : (2 ^ 72 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h153 : (2 ^ 153 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h172 : (2 ^ 172 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h200 : (2 ^ 200 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h212 : (2 ^ 212 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h17, h72, h153, h172, h193, h200, h212]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 72/2=36 by decide, show 72%2=0 by decide] at ek; simp [b36] at ek
  · rw [show 153/2=76 by decide, show 153%2=1 by decide] at ek; simp [b76] at ek
  · rw [show 172/2=86 by decide, show 172%2=0 by decide] at ek; simp [b86] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 200/2=100 by decide, show 200%2=0 by decide] at ek; simp [b100] at ek
  · rw [show 212/2=106 by decide, show 212%2=0 by decide] at ek; simp [b106] at ek

end Packed312Bank.L1Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed312Bank.L1Proof : Packed312Bank.R0.H2 := by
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
  have sz : CertH5.Sinz.SinzModel p w := ⟨ph, CertH5.Sinz.badCols_bound sh5 (by simp [CertH5.ports])⟩
  have extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56) := by
    apply CertH5.negOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u0.mp ⟨i, (coord (q i) 55 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48) := by
    apply CertH5.negOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u1.mp ⟨i, (coord (q i) 47 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have extraU2 : Valid (CertH5.Sinz.extAssign p w) (neg 38) := by
    apply CertH5.negOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (38 : Nat) = CertH5.slot 37 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u2.mp ⟨i, (coord (q i) 37 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have extraU3 : Valid (CertH5.Sinz.extAssign p w) (pos 8) := by
    apply CertH5.posOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u3.mpr trivial
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have result := Packed312Bank.L1Data.last (CertH5.Sinz.extAssign p w) (Packed312Bank.L1Data.link m sz extraU0 extraU1 extraU2 extraU3)
  have b8 : CertH5.Sinz.extAssign p w 8 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b36 : CertH5.Sinz.extAssign p w 36 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (36 : Nat) = CertH5.slot 35 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (35, true, false) (by decide)).mp ⟨i, (coord (q i) 35 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b76 : CertH5.Sinz.extAssign p w 76 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (76 : Nat) = CertH5.slot 11 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (11, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 11 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b86 : CertH5.Sinz.extAssign p w 86 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (86 : Nat) = CertH5.slot 21 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (21, false, false) (by decide)).mp ⟨i, (coord (q i) 21 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b100 : CertH5.Sinz.extAssign p w 100 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (100 : Nat) = CertH5.slot 35 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (35, false, false) (by decide)).mp ⟨i, (coord (q i) 35 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b106 : CertH5.Sinz.extAssign p w 106 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (41, false, false) (by decide)).mp ⟨i, (coord (q i) 41 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact Packed312Bank.L1Data.block (CertH5.Sinz.extAssign p w) result b8 b36 b76 b86 b96 b100 b106


theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 :=
  (Packed312Bank.R0.main Packed312Bank.L0Proof Packed312Bank.L1Proof)
