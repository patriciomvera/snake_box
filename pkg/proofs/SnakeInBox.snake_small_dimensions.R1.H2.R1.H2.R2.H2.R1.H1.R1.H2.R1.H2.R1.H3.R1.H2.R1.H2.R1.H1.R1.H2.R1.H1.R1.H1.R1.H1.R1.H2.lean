import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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


namespace Packed32Bank.R0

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
((∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) ↔ True) →
  (∀ z ∈ ([(31,false,true),(27,true,false),(35,true,true),(47,true,true),(38,true,true),(37,true,false),(7,true,true),(38,false,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
((∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) ↔ True) →
  (∀ z ∈ ([(31,false,false),(27,true,false),(35,true,true),(47,true,true),(38,true,true),(37,true,false),(7,true,true),(38,false,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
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

end Packed32Bank.R0


namespace Packed32Bank.R1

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
((∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) ↔ True) →
  (∀ z ∈ ([(19,true,true),(31,false,true),(27,true,false),(35,true,true),(47,true,true),(38,true,true),(37,true,false),(7,true,true),(38,false,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
((∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) ↔ True) →
  (∀ z ∈ ([(19,true,false),(31,false,true),(27,true,false),(35,true,true),(47,true,true),(38,true,true),(37,true,false),(7,true,true),(38,false,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → Packed32Bank.R0.H1 := by
  intro A B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
  by_cases en : ∃ i, q i = (fun h : Fin 6 => (19 : Nat).testBit h.val) ∧ (s i == s 0) = true
  · exact A s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun _ => rfl, fun _ => en⟩
      · exact jall z hmem)
  · exact B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun h => False.elim (en h), fun h => by cases h⟩
      · exact jall z hmem)

end Packed32Bank.R1

namespace Packed32Bank.Shared0
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def bank : Replay.Store :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (.fork (leaf 130) (leaf 469803011))) (.fork (leaf 738238467) (.fork (leaf 1275109379) (leaf 2348851203)))) (.fork (.fork (leaf 4496334851) (.fork (leaf 738254851) (leaf 2348867587))) (.fork (.fork (leaf 4496351235) (leaf 2348900355)) (.fork (leaf 4496384003) (leaf 2348965891))))) (.fork (.fork (.fork (leaf 4496449539) (.fork (leaf 638797008801739530532833755139) (leaf 9060786307))) (.fork (leaf 9329221763) (.fork (leaf 9866092675) (leaf 10939834499)))) (.fork (.fork (leaf 13087318147) (.fork (leaf 9329238147) (leaf 9866109059))) (.fork (.fork (leaf 10939850883) (leaf 13087334531)) (.fork (leaf 9866141827) (leaf 10939883651)))))) (.fork (.fork (.fork (.fork (leaf 13087563907) (.fork (leaf 955748349207967563039883952259) (leaf 1089541))) (.fork (leaf 11545744547843) (.fork (leaf 20341837570051) (leaf 37934023614467)))) (.fork (.fork (leaf 20342374440963) (.fork (leaf 37934560485379) (leaf 37935634227203))) (.fork (.fork (leaf 78582687194285503361908741) (leaf 77524764762243)) (.fork (leaf 81922811273347) (leaf 90718904295555))))) (.fork (.fork (.fork (leaf 108311090339971) (.fork (leaf 90719172731011) (leaf 108311358775427))) (.fork (leaf 90719709601923) (.fork (leaf 108311895646339) (leaf 108312969388163)))) (.fork (.fork (leaf 117273036364967636236304517) (.fork (leaf 1105927) (leaf 39033266823171))) (.fork (.fork (leaf 12645390409731) (leaf 21441483431939)) (.fork (leaf 39033669476355) (leaf 21442020302851))))))) (.fork (.fork (.fork (.fork (.fork (leaf 39034206347267) (.fork (leaf 39035280089091) (leaf 79187223900077411688054791))) (.fork (leaf 78624276406403) (.fork (leaf 83022322917507) (leaf 91818415939715)))) (.fork (.fork (leaf 109410601984131) (.fork (leaf 83022725570691) (leaf 91818818592899))) (.fork (.fork (leaf 109411004637315) (leaf 91819355463811)) (.fork (leaf 109412615250051) (leaf 117877573070759544562450567))))) (.fork (.fork (.fork (leaf 1122313) (.fork (leaf 13745036271623) (leaf 22541129293831))) (.fork (leaf 40133315338247) (.fork (leaf 22541666164743) (leaf 40133852209159)))) (.fork (.fork (leaf 40134925950983) (.fork (leaf 13745036271621) (leaf 22541129293829))) (.fork (.fork (leaf 40133315338245) (leaf 22541666164741)) (.fork (leaf 40133852209157) (leaf 40134925950981)))))) (.fork (.fork (.fork (.fork (leaf 22541666230281) (.fork (leaf 40133852274697) (leaf 40134926016521))) (.fork (leaf 40134926082057) (.fork (leaf 84122371432583) (leaf 92918464454791)))) (.fork (.fork (leaf 92919001325703) (.fork (leaf 110511187370119) (leaf 84122371432581))) (.fork (.fork (leaf 92918464454789) (leaf 92919001325701)) (.fork (leaf 110511187370117) (leaf 92919001391241))))) (.fork (.fork (.fork (leaf 118482109776547054372307076) (.fork (leaf 1138699) (leaf 14844279480323))) (.fork (.fork (leaf 14844413698051) (leaf 23641312026627)) (.fork (leaf 41233498071043) (leaf 85221614641283)))) (.fork (.fork (leaf 85221748859011) (.fork (leaf 94018647187587) (leaf 111610833232003))) (.fork (.fork (leaf 1155085) (leaf 15944059559941)) (.fork (leaf 24740152582149) (leaf 24740957921293)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 81000834017453136196747268) (.fork (leaf 112709673787525) (leaf 95118293082253))) (.fork (leaf 112710479126669) (.fork (leaf 112710479093893) (leaf 112711552835717)))) (.fork (.fork (leaf 112711552966797) (.fork (leaf 119690002524450360552145028) (leaf 119691183116071077963448452))) (.fork (.fork (leaf 119691183188135269272494218) (leaf 1171471)) (.fork (leaf 17043571204103) (leaf 25839664226311))))) (.fork (.fork (.fork (leaf 43431850270727) (.fork (leaf 25840603766799) (leaf 43432789811215))) (.fork (leaf 43433863553039) (.fork (leaf 43433863667727) (leaf 87420906365063)))) (.fork (.fork (leaf 96217938927759) (.fork (leaf 120295719821861886777966726) (leaf 1187857))) (.fork (.fork (leaf 44531361898509) (leaf 82208726765350394861289480)) (.fork (leaf 82209907356971112272592904) (leaf 82209907429028706310520840)))))) (.fork (.fork (.fork (.fork (leaf 82209907429036952849072140) (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752))) (.fork (leaf 114908697043081) (.fork (leaf 120899075936032527735685256) (leaf 120900256599719085723467916)))) (.fork (.fork (leaf 120900256599719085723467912) (.fork (leaf 120900256599719085723451528) (leaf 1204243))) (.fork (.fork (leaf 14844816416771) (leaf 14844950634499)) (.fork (leaf 28039358603267) (leaf 45631544647683))))) (.fork (.fork (.fork (leaf 85222151577731) (.fork (leaf 85222285795459) (leaf 116008879808643))) (.fork (.fork (leaf 1220629) (leaf 15944596496389)) (.fork (leaf 29139004497941) (leaf 46731190542357)))) (.fork (.fork (leaf 29138736029701) (.fork (leaf 46730922074117) (leaf 29139004465157))) (.fork (.fork (leaf 46732801187861) (leaf 83417800140907063963435012)) (.fork (leaf 83418980840616371454885892) (leaf 86321931657349))))))) (.fork (.fork (.fork (.fork (.fork (leaf 99516339658901) (.fork (leaf 117108525703317) (leaf 117108257235077))) (.fork (leaf 117110136316053) (.fork (leaf 117110136348821) (leaf 117110136283269)))) (.fork (.fork (leaf 122108149311589196837830788) (.fork (leaf 122109330011298504329281668) (leaf 1237015))) (.fork (.fork (leaf 17044108140551) (leaf 30238650343447)) (.fork (leaf 47830836387863) (leaf 30238247673863))))) (.fork (.fork (.fork (leaf 47830433718279) (.fork (leaf 84023517438318590189256710) (leaf 84023517546408279848181778))) (.fork (leaf 84023517546404981246148614) (.fork (leaf 84023517546408279781031942) (leaf 87421443301511)))) (.fork (.fork (leaf 100615985504407) (.fork (leaf 118208171548823) (leaf 100615582834823))) (.fork (.fork (leaf 118207768879239) (leaf 118209782161559)) (.fork (leaf 122713866717090412655427718) (leaf 1253401)))))) (.fork (.fork (.fork (.fork (leaf 84628054252200188107210760) (.fork (leaf 84628054252200188107194376) (leaf 88520954929301))) (.fork (leaf 84122774184073) (.fork (leaf 88520954929289) (leaf 88520954912905)))) (.fork (.fork (leaf 123318403422882320981606548) (.fork (leaf 123318403422878472489566344) (leaf 123318403422882320981606536))) (.fork (.fork (leaf 123318403422882320981590152) (leaf 26)) (.fork (leaf 154) (leaf 2080612379))))) (.fork (.fork (.fork (leaf 1946378259) (.fork (leaf 1946378251) (leaf 3959660571))) (.fork (.fork (leaf 2080595987) (leaf 3959676955)) (.fork (leaf 6107160603) (leaf 1812094987)))) (.fork (.fork (leaf 3959644179) (.fork (leaf 6107127827) (leaf 3959644171))) (.fork (.fork (leaf 6107127819) (leaf 6107389979)) (.fork (leaf 698225385127853240133640929290) (leaf 10671595675))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 10537361555) (.fork (leaf 10537361547) (leaf 12550643867))) (.fork (leaf 10671579275) (.fork (leaf 12550660251) (leaf 12550627475)))) (.fork (.fork (leaf 14698111123) (.fork (leaf 12550627467) (leaf 14698111115))) (.fork (.fork (leaf 1015176725534081272640691126410) (leaf 1286173)) (.fork (leaf 15944730714125) (leaf 33537051025429))))) (.fork (.fork (.fork (leaf 51129237069845) (.fork (leaf 33537051025421) (leaf 51129237069837))) (.fork (leaf 51131384569883) (.fork (leaf 85837127663781805736230924) (leaf 88521223397525)))) (.fork (.fork (leaf 88521223397517) (.fork (leaf 121506840682651) (leaf 86322065875085))) (.fork (.fork (leaf 103914386186389) (leaf 121506572230797)) (.fork (leaf 121508719730843) (leaf 124527476834463938610626700)))))) (.fork (.fork (.fork (.fork (leaf 1302559) (.fork (leaf 17044242358287) (leaf 52228882915351))) (.fork (leaf 34636696870927) (.fork (leaf 52228882915343) (leaf 52231030431771)))) (.fork (.fork (leaf 86441664369572614550765582) (.fork (leaf 88521357615247) (leaf 122606218076311))) (.fork (.fork (leaf 105014032031887) (leaf 122606218076303)) (.fork (leaf 122608365592731) (leaf 125132013540254747425161358))))) (.fork (.fork (.fork (leaf 1318945) (.fork (leaf 53330676293663) (leaf 53330676293661))) (.fork (leaf 53330676293657) (.fork (leaf 53330676293649) (leaf 106113677910169)))) (.fork (.fork (leaf 106113677910161) (.fork (leaf 106113677893785) (leaf 106113677893777))) (.fork (.fork (leaf 106113677861009) (leaf 1335331)) (.fork (leaf 54428308889603) (leaf 54428443107331))))))) (.fork (.fork (.fork (.fork (.fork (leaf 54428711542787) (.fork (leaf 124805644050563) (leaf 124805778268291))) (.fork (leaf 124806046703747) (.fork (leaf 124806583574659) (leaf 1351717)))) (.fork (.fork (leaf 29140078370853) (.fork (leaf 24741763391493) (leaf 55528357437477))) (.fork (.fork (leaf 29139809902597) (leaf 55528894308389)) (.fork (leaf 55528088969221) (leaf 29140078338053))))) (.fork (.fork (.fork (leaf 88255274414894044026257412) (.fork (leaf 95119098552453) (leaf 125905692598437))) (.fork (leaf 99517145063557) (.fork (leaf 125906229469349) (leaf 125905424130181)))) (.fork (.fork (leaf 99517413499013) (.fork (leaf 125906229502117) (leaf 126943852662114104741478532))) (.fork (.fork (leaf 126945623585576177102004386) (leaf 126945623549545180858433668)) (.fork (leaf 126945623585573977877397636) (leaf 126945623585576176900653188)))))) (.fork (.fork (.fork (.fork (leaf 1368103) (.fork (leaf 30239724216359) (leaf 25841275035655))) (.fork (leaf 56628003282983) (.fork (leaf 30239321546759) (leaf 56628540153895)))) (.fork (.fork (leaf 56627600613383) (.fork (leaf 88859811120685952352403462) (leaf 100617059377319))) (.fork (.fork (leaf 96218610196615) (leaf 127005338443943)) (.fork (leaf 127004935774343) (leaf 100617059360903))))) (.fork (.fork (.fork (leaf 127005338427527) (.fork (leaf 127548389367904913555996806) (leaf 127550160255335989672951942))) (.fork (.fork (leaf 127550160291364786691915910) (leaf 127550160291368085226799238)) (.fork (leaf 1384489) (leaf 57727112241189)))) (.fork (.fork (leaf 89462576903014139050622984) (.fork (leaf 89464347826477860678582308) (leaf 89464347790445215167578120))) (.fork (.fork (leaf 89464347826474012186542088) (leaf 89464347826477860678582280)) (.fork (leaf 89464347826477860678565896) (leaf 101716168335497)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128154696997159993552978084) (.fork (leaf 128154696997159993552978056) (leaf 128154696997159993552961672))) (.fork (leaf 90068884532266470469812234) (.fork (leaf 90068884532267569981440010) (leaf 128759233702948603344208010)))) (.fork (.fork (leaf 128759233702949702855835786) (.fork (leaf 1417261) (leaf 33538124898341))) (.fork (.fork (leaf 33538124849165) (leaf 90671650296583557193433100)) (.fork (leaf 90673421238059478307651620) (leaf 90673421184014633310388236))))) (.fork (.fork (.fork (leaf 90673421238059478307651596) (.fork (leaf 90673421238059478307602444) (leaf 103915460059301))) (.fork (leaf 103915460059277) (.fork (leaf 103915460010125) (leaf 130304812884133)))) (.fork (.fork (leaf 129361999467265690067828876) (.fork (leaf 129363770408741611182047396) (leaf 129363770354696766184784012))) (.fork (.fork (leaf 129363770408741611182047372) (leaf 129363770408741611181998220)) (.fork (leaf 1433647) (leaf 34637770743847)))))) (.fork (.fork (.fork (.fork (leaf 25841409253391) (.fork (leaf 34637770743823) (leaf 61026049777679))) (.fork (leaf 91276186993368266130636814) (.fork (leaf 91277957943850287122169894) (leaf 91277957880799342247591950)))) (.fork (.fork (leaf 91277957943850287122169870) (.fork (leaf 91277957943850287122137102) (leaf 105015105904783))) (.fork (.fork (leaf 131404458746027) (leaf 131404458746023)) (.fork (leaf 131404458745999) (leaf 129966536164050399005032590))))) (.fork (.fork (.fork (leaf 129968307114532419996565670) (.fork (leaf 129968307051481475121987726) (leaf 129968307114532419996565646))) (.fork (.fork (leaf 129968307114532419996532878) (leaf 1450033)) (.fork (leaf 35737416622121) (leaf 35737416622097)))) (.fork (.fork (leaf 35737416605737) (.fork (leaf 35737416605713) (leaf 35737416572945))) (.fork (.fork (leaf 132504104607919) (leaf 132504104607917)) (.fork (leaf 132504104607913) (leaf 132504104607889))))))) (.fork (.fork (.fork (.fork (.fork (leaf 92487031319405306755432466) (.fork (leaf 92487031319406406267060242) (leaf 131177380490087439629828242))) (.fork (leaf 131177380490088539141456018) (.fork (leaf 1482805) (leaf 33538661720085)))) (.fork (.fork (leaf 93089501971846011145191444) (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364))) (.fork (.fork (leaf 93091568025198314593222676) (leaf 103915996995733)) (.fork (leaf 131779851142528144019587220) (leaf 131781917195880447467733156))))) (.fork (.fork (.fork (leaf 131781917195880447467733140) (.fork (leaf 131781917177864399489368212) (leaf 131781917195878797998850196))) (.fork (leaf 131781917195880447467618452) (.fork (leaf 1499191) (leaf 65425170161703)))) (.fork (.fork (leaf 93694038668630720082395158) (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638))) (.fork (.fork (leaf 93696104730989123407757334) (leaf 105015642841239)) (.fork (leaf 135802505322675) (leaf 132384387839312852956790934)))))) (.fork (.fork (.fork (.fork (leaf 132386453901671256282251430) (.fork (leaf 132386453901671256282251414) (leaf 132386453874649108426571926))) (.fork (leaf 132386453901671256282153110) (.fork (leaf 132386453901670706190794902) (leaf 106115288719541)))) (.fork (.fork (leaf 106115288719513) (.fork (leaf 136902151184567) (leaf 106115288703129))) (.fork (.fork (leaf 136902151184565) (leaf 136902151184553)) (.fork (leaf 136902151184537) (leaf 1531963))))) (.fork (.fork (.fork (leaf 67624059232283) (.fork (leaf 67624193450011) (leaf 67623924949019))) (.fork (.fork (leaf 67623924883483) (leaf 138001394393243)) (.fork (leaf 138001528610971) (leaf 138001260109979)))) (.fork (.fork (leaf 138001260044443) (.fork (leaf 1548349) (leaf 35738221977645))) (.fork (.fork (leaf 35738221977629) (leaf 68723839311925)) (.fork (leaf 35738221912093) (leaf 68723839311917)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723839311901) (.fork (leaf 95509714816837451367415836) (leaf 106115557138605))) (.fork (leaf 106115557138589) (.fork (leaf 139101174472885) (leaf 106115557073053)))) (.fork (.fork (leaf 139101174472877) (.fork (leaf 139101174472861) (leaf 134200063987519584241811612))) (.fork (.fork (leaf 1564735) (leaf 35738356211759)) (.fork (leaf 35738356211743) (leaf 69823350956087))))) (.fork (.fork (.fork (leaf 35738356146207) (.fork (leaf 69823350956079) (leaf 69823350956063))) (.fork (leaf 96114251522628260181950494) (.fork (leaf 106115691372719) (leaf 106115691372703)))) (.fork (.fork (leaf 140200686117047) (.fork (leaf 106115691307167) (leaf 140200686117039))) (.fork (.fork (leaf 140200686117023) (leaf 134804600693310393056346270)) (.fork (leaf 64) (leaf 4362592317)))))) (.fork (.fork (.fork (.fork (leaf 8657575999) (.fork (leaf 8657575997) (leaf 4362477601))) (.fork (leaf 8657575985) (.fork (leaf 8657575969) (leaf 792320313167227029817276104736)))) (.fork (.fork (leaf 12953575613) (.fork (leaf 12953575601) (leaf 12953575585))) (.fork (.fork (leaf 17248559295) (leaf 12953559225)) (.fork (leaf 12953559217) (leaf 12953559201))))) (.fork (.fork (.fork (leaf 17248559293) (.fork (leaf 12953526449) (leaf 17248559289))) (.fork (leaf 12953460897) (.fork (leaf 17248559281) (leaf 17248559265)))) (.fork (.fork (leaf 1109271653573455062324326301856) (.fork (leaf 1597507) (leaf 54430456635395))) (.fork (.fork (leaf 54430590853123) (leaf 54430859288579)) (.fork (leaf 54431396159491) (leaf 124807791796355))))))) (.fork (.fork (.fork (.fork (.fork (leaf 124807926014083) (.fork (leaf 124808731320451) (leaf 1613893))) (.fork (leaf 55531042054213) (.fork (leaf 46734143692805) (leaf 55530236715013)))) (.fork (.fork (leaf 97926681115943859833552900) (.fork (leaf 125908377215173) (leaf 117111478853765))) (.fork (.fork (leaf 125908377247941) (leaf 117111747289221)) (.fork (leaf 125908377182341) (leaf 136617030250594996665729156))))) (.fork (.fork (.fork (leaf 136617030286623793684693124) (.fork (leaf 1630279) (leaf 47834058006599))) (.fork (leaf 56630151028807) (.fork (leaf 43435608825863) (leaf 56630687899719)))) (.fork (.fork (leaf 47833655336967) (.fork (leaf 56629748359175) (leaf 137221566956385805480247430))) (.fork (.fork (leaf 1646665) (leaf 48933166964805)) (.fork (leaf 57729259987013) (leaf 57730333745223)))))) (.fork (.fork (.fork (.fork (leaf 99135754527527676485877828) (.fork (leaf 99135164195684672269221896) (leaf 99135754491495030974873608))) (.fork (leaf 99135754527523827993837576) (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384)))) (.fork (.fork (leaf 137826103698209809360273604) (.fork (leaf 137826103698205960868233352) (leaf 99740291233316286277107722))) (.fork (.fork (leaf 138430640403999518663131274) (leaf 121510062301381)) (.fork (leaf 130306155323589) (leaf 114912724033677))))) (.fork (.fork (.fork (leaf 130306960662733) (.fork (leaf 121510062301325) (leaf 130306155323533))) (.fork (.fork (leaf 130306960629901) (leaf 139035177109791426989342916)) (.fork (leaf 139034586759936223286427788) (leaf 139035177055746581992079500)))) (.fork (.fork (leaf 139035177109789777520525452) (.fork (leaf 61029271330887) (leaf 52232104501263))) (.fork (.fork (leaf 100949364644900102929465414) (leaf 100948774286038799349235726)) (.fork (leaf 100949364581849158054887438) (leaf 100949364644900102929465358)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 100949364644900102929432590) (.fork (leaf 100949364644899552838074382) (leaf 1712209))) (.fork (leaf 53331750412361) (.fork (leaf 53331750412305) (leaf 53331750363153)))) (.fork (.fork (leaf 132505178579145) (.fork (leaf 132505178579089) (leaf 140243660158007591654981776))) (.fork (.fork (leaf 102158438020456222074355730) (leaf 140848787191137255437123730)) (.fork (leaf 140848787191138354948751506) (leaf 1744981))))) (.fork (.fork (.fork (leaf 51132995510293) (.fork (leaf 64327672045589) (leaf 102762974726248130400632900))) (.fork (leaf 102762089264516544363790356) (.fork (leaf 102762974726248130400632852) (leaf 102762974708232082422267924)))) (.fork (.fork (leaf 102762974726248130400518164) (.fork (leaf 121510330785941) (leaf 117112149942421))) (.fork (.fork (leaf 134704470319253) (leaf 134705007206597)) (.fork (leaf 121510330671253) (leaf 134705007206549)))))) (.fork (.fork (.fork (.fork (leaf 134704470204565) (.fork (leaf 141453323896930263275028676) (leaf 141452438435198677238186132))) (.fork (leaf 141453323896930263275028628) (.fork (leaf 141453323878914215296663700) (leaf 141453323896930263274913940)))) (.fork (.fork (leaf 1761367) (.fork (leaf 103367511432038939215151174) (leaf 103367511432038939215052822))) (.fork (.fork (leaf 122609976631447) (leaf 118211661586583)) (.fork (leaf 135804116164759) (leaf 122609976533143))))) (.fork (.fork (.fork (leaf 142057860602721072089546950) (.fork (leaf 142056975131983386175389846) (leaf 142057860602721072089546902))) (.fork (.fork (leaf 142057860575698924233867414) (leaf 142057860602721072089448598)) (.fork (leaf 1777753) (leaf 53332287348821)))) (.fork (.fork (leaf 53332287348809) (.fork (leaf 66526963769431) (leaf 53332287348761))) (.fork (.fork (leaf 53332287332425) (leaf 66526963769429)) (.fork (leaf 53332287332377) (leaf 66526963769417))))))) (.fork (.fork (.fork (.fork (.fork (leaf 53332287234073) (.fork (leaf 66526963769369) (leaf 136903762043093))) (.fork (leaf 119311441764505) (.fork (leaf 136903762043033) (leaf 136903762026697)))) (.fork (.fork (leaf 136903762026649) (.fork (leaf 136903761928345) (leaf 1794139))) (.fork (.fork (leaf 67626206978075) (leaf 67626341195803)) (.fork (leaf 67626072629275) (leaf 138003542139035))))) (.fork (.fork (.fork (leaf 138003676356763) (.fork (leaf 138003407855771) (leaf 1810525))) (.fork (leaf 68725987057749) (.fork (leaf 53332555767837) (leaf 68725987057693)))) (.fork (.fork (leaf 105181121517887267174711324) (.fork (leaf 139103053717709) (leaf 121510330736797))) (.fork (.fork (leaf 139103053717661) (leaf 139103053652125)) (.fork (leaf 143871470702081848601378972) (leaf 143871470702081848601313436)))))) (.fork (.fork (.fork (.fork (leaf 1826911) (.fork (leaf 53332690001999) (leaf 69825498701911))) (.fork (leaf 53332690001951) (.fork (leaf 69825498701903) (leaf 53332689936415)))) (.fork (.fork (leaf 69825498701855) (.fork (leaf 140202699579551) (leaf 144474900589715786290544798))) (.fork (.fork (leaf 144476007398866557538517150) (leaf 1843297)) (.fork (leaf 53332690051153) (leaf 70925010329693))))) (.fork (.fork (.fork (leaf 70925010329689) (.fork (leaf 70925010280529) (leaf 106389051217826615441096736))) (.fork (.fork (leaf 106390194929471084095537184) (leaf 106390194929471084095471648)) (.fork (leaf 106390194929471083827036192) (leaf 106390194929469984315408416)))) (.fork (.fork (leaf 98) (.fork (leaf 226) (leaf 6913040483))) (.fork (.fork (leaf 7181475939) (leaf 7718346851)) (.fork (leaf 6778806339) (leaf 6778806307))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 7181492323) (.fork (leaf 7718363235) (leaf 6913024067))) (.fork (leaf 7718396003) (.fork (leaf 7181459523) (leaf 7181459491)))) (.fork (.fork (leaf 7718330435) (.fork (leaf 7718330403) (leaf 876496006111077417330701516834))) (.fork (.fork (leaf 15504023779) (leaf 15772459235)) (.fork (leaf 15772475619) (leaf 16309346531))))) (.fork (.fork (.fork (leaf 15504007331) (.fork (leaf 16309379299) (leaf 1193447346517305449837751713954))) (.fork (leaf 1876069) (.fork (leaf 64328477483107) (leaf 57731139264581)))) (.fork (.fork (leaf 57731139264549) (.fork (leaf 59930162520133) (leaf 59930162520101))) (.fork (.fork (leaf 64328209031237) (leaf 64328209031205)) (.fork (leaf 55531981545509) (leaf 107598678076773038304034852)))))) (.fork (.fork (.fork (.fork (leaf 134705812644067) (.fork (leaf 128108474425509) (leaf 134706081079523))) (.fork (leaf 130307497681093) (.fork (leaf 130307497681061) (leaf 134705544192197)))) (.fork (.fork (leaf 134705544192165) (.fork (leaf 125909316706469) (leaf 146289027247455171178430628))) (.fork (.fork (leaf 1892455) (leaf 61029942616163)) (.fork (leaf 65427989127267) (leaf 57731273482279))))) (.fork (.fork (.fork (leaf 65428391780451) (.fork (leaf 61029808365639) (leaf 61029808365607))) (.fork (.fork (leaf 65427854876743) (leaf 65427854876711)) (.fork (leaf 56631493189671) (leaf 131407277777123)))) (.fork (.fork (leaf 128108608643271) (.fork (leaf 128108608643239) (leaf 135805726941411))) (.fork (.fork (leaf 131407143526599) (leaf 131407143526567)) (.fork (leaf 135805190037703) (leaf 135805190037671))))))) (.fork (.fork (.fork (.fork (.fork (leaf 127008828350631) (.fork (leaf 146893563953245979992965286) (leaf 1908841))) (.fork (leaf 66527500755017) (.fork (leaf 66527500754985) (leaf 57731273269289)))) (.fork (.fork (leaf 66527500738633) (.fork (leaf 66527500738601) (leaf 57731139051561))) (.fork (.fork (leaf 66527500509225) (leaf 136905372803303)) (.fork (leaf 136904835915977) (leaf 136904835915945))))) (.fork (.fork (.fork (leaf 136905372803301) (.fork (leaf 136904835899593) (leaf 136904835899561))) (.fork (leaf 136905372803273) (.fork (leaf 136905372803241) (leaf 147497805479605312215908520)))) (.fork (.fork (leaf 147498100627510491568734376) (.fork (leaf 1925227) (leaf 67627280851043))) (.fork (.fork (leaf 67627415068771) (leaf 67627146567755)) (.fork (leaf 67627146567723) (leaf 138004616012003)))))) (.fork (.fork (.fork (.fork (leaf 138004750229731) (.fork (leaf 138004481728683) (leaf 1941613))) (.fork (leaf 68726792429613) (.fork (leaf 110016824881924623630630988) (leaf 110016824881924623630434348)))) (.fork (.fork (leaf 139104396091621) (.fork (leaf 132507057823949) (leaf 132507057823917))) (.fork (.fork (leaf 139104396091597) (leaf 139104396091565)) (.fork (leaf 132507057627309) (leaf 148707174039094307952623788))))) (.fork (.fork (.fork (leaf 1957999) (.fork (leaf 110621361578709332567834670) (leaf 140203907735783))) (.fork (.fork (leaf 132507192058031) (leaf 140203907735727)) (.fork (leaf 149311710744885116767158446) (leaf 132507192107241)))) (.fork (.fork (leaf 141303419363565) (.fork (leaf 132507192107217) (leaf 132507192074449))) (.fork (.fork (leaf 149916247450678124873580752) (leaf 149916247450678124873580720)) (.fork (leaf 149916247450678124873384112) (leaf 149916247450678124604948656)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 149916247450677025093320880) (.fork (leaf 1990771) (leaf 67627817787491))) (.fork (leaf 67627952005219) (.fork (leaf 67627683438675) (leaf 67627683438643)))) (.fork (.fork (leaf 138005152948451) (.fork (leaf 138005287166179) (leaf 138005018599603))) (.fork (.fork (leaf 2007157) (leaf 68727597867109)) (.fork (leaf 68727597867093) (leaf 68727597867061))))) (.fork (.fork (.fork (leaf 66528306045013) (.fork (leaf 66528306044981) (leaf 66528305913909))) (.fork (leaf 112434676557187077582389332) (.fork (leaf 112434676557187077582258228) (leaf 112434676543674628493180980)))) (.fork (.fork (leaf 139104933028069) (.fork (leaf 139104933028053) (leaf 139104933028021))) (.fork (.fork (leaf 136905641205973) (leaf 136905641205941)) (.fork (leaf 136905641074869) (leaf 139104664461525)))))) (.fork (.fork (.fork (.fork (leaf 139104664330421) (.fork (leaf 134705544077493) (leaf 151125025714356761367576756))) (.fork (leaf 2023543) (.fork (leaf 69827109511271) (leaf 69827109511255)))) (.fork (.fork (leaf 69827109511223) (.fork (leaf 66528440279127) (leaf 66528440279095))) (.fork (.fork (leaf 66528440148023) (leaf 113039213253971786519593046)) (.fork (leaf 113039213249465437307715638) (leaf 140204444672231))))) (.fork (.fork (.fork (leaf 140204444672215) (.fork (leaf 140204444672183) (leaf 136905775440087))) (.fork (.fork (leaf 136905775440055) (leaf 136905775308983)) (.fork (leaf 140204310323415) (leaf 140204310192311)))) (.fork (.fork (leaf 135805189939383) (.fork (leaf 151729562424653919393988822) (leaf 151729562424653919393988790))) (.fork (.fork (leaf 151729562420147570182111414) (leaf 2039929)) (.fork (leaf 113643749955258445950812216) (leaf 113643749955258445145505848))))))) (.fork (.fork (.fork (.fork (.fork (leaf 113643749955257345633878072) (.fork (leaf 136905775554793) (leaf 152334099125940578825339064))) (.fork (leaf 152334099125940578825207992) (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848)))) (.fork (.fork (leaf 122) (.fork (leaf 250) (leaf 8523849851))) (.fork (.fork (leaf 8389615731) (leaf 8389615723)) (.fork (leaf 8389615707) (leaf 8389615675))))) (.fork (.fork (.fork (leaf 8523833459) (.fork (leaf 8523833451) (leaf 8523833435))) (.fork (leaf 8523833403) (.fork (leaf 8255332459) (leaf 8255332443)))) (.fork (.fork (leaf 8255332411) (.fork (leaf 8255266907) (leaf 8255266875))) (.fork (.fork (leaf 8255135803) (leaf 935920755438411884356153589818)) (.fork (leaf 17114833147) (leaf 16980598971)))))) (.fork (.fork (.fork (.fork (leaf 17114816747) (.fork (leaf 17114816699) (leaf 16846315739))) (.fork (leaf 16846250203) (.fork (leaf 16846250171) (leaf 1252872095844639916863203786938)))) (.fork (.fork (leaf 2072701) (.fork (leaf 68727732084845) (leaf 68727732084829))) (.fork (.fork (leaf 68727732019293) (leaf 68727731888189)) (.fork (leaf 114852675792886373586534460) (leaf 139105067245805))))) (.fork (.fork (.fork (leaf 139105067245789) (.fork (leaf 139105067245757) (leaf 139105067180253))) (.fork (.fork (leaf 139105067180221) (leaf 139105067049149)) (.fork (leaf 153543024963568506460930236) (leaf 2089087)))) (.fork (.fork (leaf 69827243729007) (.fork (leaf 69827243728991) (leaf 69827243728959))) (.fork (.fork (leaf 69827243532351) (leaf 115457138711701987074490430)) (.fork (leaf 140204578889967) (leaf 140204578889919))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 140204578824415) (.fork (leaf 140204578824383) (leaf 140204578693311))) (.fork (leaf 154147487882384119948886206) (.fork (leaf 2105473) (leaf 70927023611969)))) (.fork (.fork (leaf 70926889394241) (.fork (leaf 70926620958785) (leaf 141304358969537))) (.fork (.fork (leaf 141304358904001) (leaf 141304224751809)) (.fork (leaf 141304224686273) (leaf 141303956250817))))) (.fork (.fork (.fork (leaf 4210947) (.fork (leaf 4235779) (leaf 4243715))) (.fork (leaf 4268551) (.fork (leaf 4276483) (leaf 4301323)))) (.fork (.fork (leaf 4309251) (.fork (leaf 4334095) (leaf 4342019))) (.fork (.fork (leaf 4366867) (leaf 4243717)) (.fork (leaf 4210951) (leaf 4227341)))))) (.fork (.fork (.fork (.fork (leaf 4243725) (.fork (leaf 4292877) (leaf 4227345))) (.fork (leaf 4260113) (.fork (leaf 4292881) (leaf 4309265)))) (.fork (.fork (leaf 4227349) (.fork (leaf 4243733) (leaf 4210967))) (.fork (.fork (leaf 4260119) (leaf 4227353)) (.fork (leaf 4260121) (leaf 4276505))))) (.fork (.fork (.fork (leaf 4325657) (.fork (leaf 4342041) (leaf 4210971))) (.fork (leaf 4243739) (.fork (leaf 4292891) (leaf 4325659)))) (.fork (.fork (leaf 4342043) (.fork (leaf 4243741) (leaf 4210975))) (.fork (.fork (leaf 4260127) (leaf 4227365)) (.fork (leaf 4243749) (leaf 4276517))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210983) (.fork (leaf 4260135) (leaf 4227369))) (.fork (leaf 4260137) (.fork (leaf 4276521) (leaf 4309289)))) (.fork (.fork (leaf 4358441) (.fork (leaf 4210987) (leaf 4292907))) (.fork (.fork (leaf 4227373) (leaf 4243757)) (.fork (leaf 4292909) (leaf 4210991))))) (.fork (.fork (.fork (leaf 4260143) (.fork (leaf 4210995) (leaf 4276531))) (.fork (leaf 4325683) (.fork (leaf 4227381) (leaf 4243765)))) (.fork (.fork (leaf 4210999) (.fork (leaf 4260151) (leaf 4227389))) (.fork (.fork (leaf 4243773) (leaf 4292925)) (.fork (leaf 4211007) (leaf 4292927)))))) (.fork (.fork (.fork (.fork (leaf 4227393) (.fork (leaf 4260161) (leaf 4292929))) (.fork (leaf 4325697) (.fork (leaf 4358465) (leaf 4227397)))) (.fork (.fork (leaf 4243781) (.fork (leaf 4227401) (leaf 4260169))) (.fork (.fork (leaf 4276553) (leaf 4309321)) (.fork (leaf 4342089) (leaf 4211019))))) (.fork (.fork (.fork (leaf 4292939) (.fork (leaf 4309323) (leaf 4211023))) (.fork (.fork (leaf 4260175) (leaf 4292943)) (.fork (leaf 4211027) (leaf 4276563)))) (.fork (.fork (leaf 4325715) (.fork (leaf 4227413) (leaf 4243797))) (.fork (.fork (leaf 4211031) (leaf 4260183)) (.fork (leaf 4227421) (leaf 4243805)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4292957) (.fork (leaf 4227425) (leaf 4260193))) (.fork (leaf 4292961) (.fork (leaf 4325729) (leaf 4342113)))) (.fork (.fork (leaf 4211043) (.fork (leaf 4243811) (leaf 4276579))) (.fork (.fork (leaf 4309347) (leaf 4358499)) (.fork (leaf 4243813) (leaf 4227437))))) (.fork (.fork (.fork (leaf 4243821) (.fork (leaf 4211055) (leaf 4260207))) (.fork (leaf 4227445) (.fork (leaf 4243829) (leaf 4211063)))) (.fork (.fork (leaf 4260215) (.fork (leaf 4227449) (leaf 4260217))) (.fork (.fork (leaf 4276601) (leaf 4325753)) (.fork (leaf 4358521) (leaf 4211067)))))) (.fork (.fork (.fork (.fork (leaf 4243835) (.fork (leaf 4292987) (leaf 4325755))) (.fork (leaf 4358523) (.fork (leaf 4292989) (leaf 4211071)))) (.fork (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451))) (.fork (.fork (leaf 4465183) (leaf 4473219)) (.fork (leaf 4497955) (leaf 4530727))))) (.fork (.fork (.fork (leaf 4538755) (.fork (leaf 4563499) (leaf 4424069))) (.fork (.fork (leaf 4440453) (leaf 4473223)) (.fork (leaf 4424073) (leaf 4473225)))) (.fork (.fork (leaf 4505993) (.fork (leaf 4424077) (leaf 4440461))) (.fork (.fork (leaf 4407695) (leaf 4456847)) (.fork (leaf 4424081) (leaf 4456849))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (.fork (leaf 4538769) (leaf 4440469))) (.fork (leaf 4407703) (.fork (leaf 4456855) (leaf 4424089)))) (.fork (.fork (leaf 4456857) (.fork (leaf 4473241) (leaf 4522393))) (.fork (.fork (leaf 4538777) (leaf 4407707)) (.fork (leaf 4440475) (leaf 4489627))))) (.fork (.fork (.fork (leaf 4522395) (.fork (leaf 4538779) (leaf 4424093))) (.fork (leaf 4440477) (.fork (leaf 4489629) (leaf 4522397)))) (.fork (.fork (leaf 4407711) (.fork (leaf 4456863) (leaf 4489631))) (.fork (.fork (leaf 4424101) (leaf 4440485)) (.fork (leaf 4407719) (leaf 4456871)))))) (.fork (.fork (.fork (.fork (leaf 4424105) (.fork (leaf 4506025) (leaf 4407723))) (.fork (leaf 4440491) (.fork (leaf 4489643) (leaf 4506027)))) (.fork (.fork (leaf 4424109) (.fork (leaf 4440493) (leaf 4489645))) (.fork (.fork (leaf 4407727) (leaf 4456879)) (.fork (leaf 4489647) (leaf 4506031))))) (.fork (.fork (.fork (leaf 4407731) (.fork (leaf 4473267) (leaf 4522419))) (.fork (.fork (leaf 4424117) (leaf 4440501)) (.fork (leaf 4473269) (leaf 4555189)))) (.fork (.fork (leaf 4407735) (.fork (leaf 4456887) (leaf 4473271))) (.fork (.fork (leaf 4555191) (leaf 4440509)) (.fork (leaf 4407743) (leaf 4456895))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4424129) (.fork (leaf 4456897) (leaf 4489665))) (.fork (leaf 4522433) (.fork (leaf 4424133) (leaf 4440517)))) (.fork (.fork (leaf 4407751) (.fork (leaf 4424137) (leaf 4473289))) (.fork (.fork (leaf 4506057) (leaf 4407755)) (.fork (leaf 4489675) (leaf 4506059))))) (.fork (.fork (.fork (leaf 4424141) (.fork (leaf 4440525) (leaf 4506061))) (.fork (leaf 4424145) (.fork (leaf 4489681) (leaf 4407763)))) (.fork (.fork (leaf 4440531) (.fork (leaf 4473299) (leaf 4522451))) (.fork (.fork (leaf 4424149) (leaf 4440533)) (.fork (leaf 4538837) (leaf 4407767)))))) (.fork (.fork (.fork (.fork (leaf 4456919) (.fork (leaf 4473303) (leaf 4538839))) (.fork (leaf 4424157) (.fork (leaf 4440541) (leaf 4407775)))) (.fork (.fork (leaf 4407779) (.fork (leaf 4440547) (leaf 4473315))) (.fork (.fork (leaf 4506083) (leaf 4555235)) (.fork (leaf 4440549) (leaf 4407783))))) (.fork (.fork (.fork (leaf 4424169) (.fork (leaf 4424173) (leaf 4440557))) (.fork (.fork (leaf 4407791) (leaf 4456943)) (.fork (leaf 4424177) (leaf 4456945)))) (.fork (.fork (leaf 4489713) (.fork (leaf 4506097) (leaf 4555249))) (.fork (.fork (leaf 4424181) (leaf 4407799)) (.fork (leaf 4456951) (leaf 4424185))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4456953) (.fork (leaf 4473337) (leaf 4522489))) (.fork (leaf 4555257) (.fork (leaf 4407803) (leaf 4440571)))) (.fork (.fork (leaf 4489723) (.fork (leaf 4522491) (leaf 4555259))) (.fork (.fork (leaf 4424189) (leaf 4440573)) (.fork (leaf 4489725) (leaf 4407807))))) (.fork (.fork (.fork (leaf 4456959) (.fork (leaf 4522495) (leaf 1204235))) (.fork (leaf 1138707) (.fork (leaf 10200743947) (leaf 10201686040)))) (.fork (.fork (leaf 286731) (.fork (leaf 1335307) (leaf 1138723))) (.fork (.fork (leaf 1335435) (leaf 11543085067)) (.fork (leaf 11543863340) (leaf 11677319179)))))) (.fork (.fork (.fork (.fork (leaf 11678081070) (.fork (leaf 12080021515) (leaf 12080734260))) (.fork (leaf 12214255627) (.fork (leaf 12214951990) (leaf 483339)))) (.fork (.fork (leaf 1531915) (.fork (leaf 1138747) (leaf 548875))) (.fork (.fork (leaf 1597451) (leaf 1138755)) (.fork (leaf 1597579) (leaf 13690830859))))) (.fork (.fork (.fork (leaf 13691347020) (.fork (leaf 14227767307) (leaf 14228217940))) (.fork (.fork (leaf 14362001419) (leaf 14362435670)) (.fork (leaf 745483) (leaf 1794059)))) (.fork (.fork (leaf 1138779) (.fork (leaf 876555) (leaf 1925131))) (.fork (.fork (leaf 1138795) (leaf 1925259)) (.fork (leaf 16107044875) (leaf 16107266160)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 942091) (.fork (leaf 1990667) (leaf 1138803))) (.fork (leaf 1990795) (.fork (leaf 16643981323) (leaf 16644137080)))) (.fork (.fork (leaf 10200743955) (.fork (leaf 10201751576) (leaf 286739))) (.fork (.fork (leaf 1335315) (leaf 1204259)) (.fork (leaf 1335443) (leaf 11543085075))))) (.fork (.fork (.fork (leaf 11543928876) (.fork (leaf 11677319187) (leaf 12080021523))) (.fork (leaf 12214255635) (.fork (leaf 483347) (leaf 1531923)))) (.fork (.fork (leaf 1204283) (.fork (leaf 548883) (leaf 1597459))) (.fork (.fork (leaf 1204291) (leaf 1597587)) (.fork (leaf 13690830867) (leaf 14227767315)))))) (.fork (.fork (.fork (.fork (leaf 14228283476) (.fork (leaf 14362001427) (leaf 14362501206))) (.fork (leaf 745491) (.fork (leaf 1794067) (leaf 1204315)))) (.fork (.fork (leaf 876563) (.fork (leaf 1925139) (leaf 1204331))) (.fork (.fork (leaf 1925267) (leaf 16107044883)) (.fork (leaf 16107331696) (leaf 942099))))) (.fork (.fork (.fork (leaf 1990675) (.fork (leaf 1204339) (leaf 1990803))) (.fork (.fork (leaf 16643981331) (leaf 16644202616)) (.fork (leaf 10200834072) (leaf 10939990040)))) (.fork (.fork (leaf 94568200896536) (.fork (leaf 95667712540696) (leaf 98966247473176))) (.fork (.fork (leaf 100065759117336) (leaf 10201030680)) (.fork (leaf 12550602776) (leaf 10201096216))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13087473688) (.fork (leaf 112160387203096) (leaf 116558433779736))) (.fork (leaf 117657945423896) (.fork (leaf 10201292824) (leaf 14698086424)))) (.fork (.fork (leaf 10201423896) (.fork (leaf 15771828248) (leaf 131951596797976))) (.fork (.fork (leaf 10201489432) (leaf 16308699160)) (.fork (leaf 136349643374616) (leaf 11543085091))))) (.fork (.fork (.fork (leaf 11544059948) (.fork (leaf 11677319203) (leaf 11678277678))) (.fork (leaf 12080021539) (.fork (leaf 12080930868) (leaf 12214255651)))) (.fork (.fork (leaf 12215148598) (.fork (leaf 483363) (leaf 1531939))) (.fork (.fork (leaf 1335355) (leaf 1532067)) (.fork (leaf 1597475) (leaf 1335363)))))) (.fork (.fork (.fork (.fork (leaf 13690830883) (.fork (leaf 13691543628) (leaf 14227767331))) (.fork (leaf 14228414548) (.fork (leaf 14362001443) (leaf 14362632278)))) (.fork (.fork (leaf 745507) (.fork (leaf 1794083) (leaf 1335387))) (.fork (.fork (leaf 1794211) (leaf 876579)) (.fork (leaf 1925155) (leaf 1335403))))) (.fork (.fork (.fork (leaf 1925283) (.fork (leaf 16107044899) (leaf 16107462768))) (.fork (.fork (leaf 942115) (leaf 1990691)) (.fork (leaf 1335411) (leaf 1990819)))) (.fork (.fork (leaf 16643981347) (.fork (leaf 16644333688) (leaf 95669054717996))) (.fork (.fork (leaf 98967589650476) (leaf 100067101294636)) (.fork (leaf 11543207980) (leaf 12550766636)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 11543273516) (.fork (leaf 13087637548) (leaf 112161729380396))) (.fork (leaf 116559775957036) (.fork (leaf 117659287601196) (leaf 11543470124)))) (.fork (.fork (leaf 14698250284) (.fork (leaf 11543601196) (leaf 15771992108))) (.fork (.fork (leaf 131952938975276) (leaf 11543666732)) (.fork (leaf 16308863020) (leaf 136350985551916))))) (.fork (.fork (.fork (leaf 98967723868206) (.fork (leaf 100067235512366) (leaf 11677425710))) (.fork (leaf 12550783022) (.fork (leaf 11677491246) (leaf 112161863598126)))) (.fork (.fork (leaf 116559910174766) (.fork (leaf 117659421818926) (leaf 11677687854))) (.fork (.fork (leaf 11677818926) (leaf 15772008494)) (.fork (leaf 11677884462) (leaf 136351119769646)))))) (.fork (.fork (.fork (.fork (leaf 100067638165556) (.fork (leaf 12080078900) (leaf 12550832180))) (.fork (leaf 12080144436) (.fork (leaf 13087703092) (leaf 112162266251316)))) (.fork (.fork (leaf 116560312827956) (.fork (leaf 117659824472116) (leaf 12080341044))) (.fork (.fork (leaf 14698315828) (leaf 12080472116)) (.fork (leaf 15772057652) (leaf 131953475846196))))) (.fork (.fork (.fork (leaf 12080537652) (.fork (leaf 16308928564) (leaf 136351522422836))) (.fork (leaf 12214296630) (.fork (leaf 12550848566) (leaf 12214362166)))) (.fork (.fork (leaf 13087719478) (.fork (leaf 116560447045686) (leaf 117659958689846))) (.fork (.fork (leaf 12214558774) (leaf 14698332214)) (.fork (leaf 12214689846) (leaf 15772074038))))))) (.fork (.fork (.fork (.fork (.fork (leaf 131953610063926) (.fork (leaf 12214755382) (leaf 16308944950))) (.fork (leaf 136351656640566) (.fork (leaf 548923) (leaf 1597499)))) (.fork (.fork (leaf 1531971) (.fork (leaf 1597627) (leaf 13690830907))) (.fork (.fork (leaf 13691740236) (leaf 14227767355)) (.fork (leaf 14228611156) (leaf 14362001467))))) (.fork (.fork (.fork (leaf 14362828886) (.fork (leaf 1794107) (leaf 1531995))) (.fork (leaf 876603) (.fork (leaf 1925179) (leaf 1532011)))) (.fork (.fork (leaf 16107044923) (.fork (leaf 16107659376) (leaf 942139))) (.fork (.fork (leaf 1990715) (leaf 1532019)) (.fork (leaf 1990843) (leaf 16643981371)))))) (.fork (.fork (.fork (.fork (leaf 16644530296) (.fork (leaf 13690830915) (leaf 13691805772))) (.fork (leaf 14227767363) (.fork (leaf 14228676692) (leaf 14362001475)))) (.fork (.fork (leaf 14362894422) (.fork (leaf 745539) (leaf 1794115))) (.fork (.fork (leaf 1597531) (leaf 1794243)) (.fork (leaf 876611) (leaf 1925187))))) (.fork (.fork (.fork (leaf 1597547) (.fork (leaf 1925315) (leaf 16107044931))) (.fork (.fork (leaf 16107724912) (leaf 942147)) (.fork (leaf 1990723) (leaf 1597555)))) (.fork (.fork (leaf 1990851) (.fork (leaf 16643981379) (leaf 16644595832))) (.fork (.fork (leaf 116561923440716) (leaf 13690953804)) (.fork (leaf 14698512460) (leaf 13691084876)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 15772254284) (.fork (leaf 131955086458956) (leaf 13691150412))) (.fork (leaf 136353133035596) (.fork (leaf 117661971955796) (leaf 14227824724)))) (.fork (.fork (leaf 14698578004) (.fork (leaf 14227955796) (leaf 15772319828))) (.fork (.fork (leaf 131955623329876) (leaf 14228021332)) (.fork (leaf 16309190740) (leaf 136353669906516))))) (.fork (.fork (.fork (leaf 14362042454) (.fork (leaf 14698594390) (leaf 14362173526))) (.fork (leaf 15772336214) (.fork (leaf 131955757547606) (leaf 14362239062)))) (.fork (.fork (leaf 16309207126) (.fork (leaf 136353804124246) (leaf 876635))) (.fork (.fork (leaf 1925211) (leaf 1794155)) (.fork (leaf 16107044955) (leaf 16107921520)))))) (.fork (.fork (.fork (.fork (leaf 942171) (.fork (leaf 1990747) (leaf 1794163))) (.fork (leaf 16643981403) (.fork (leaf 16644792440) (leaf 16107044971)))) (.fork (.fork (leaf 16108052592) (.fork (leaf 1990763) (leaf 1925235))) (.fork (.fork (leaf 16643981419) (leaf 16644923512)) (.fork (leaf 16107069552) (leaf 16309420144))))) (.fork (.fork (.fork (leaf 136355548954736) (.fork (leaf 16643981427) (leaf 16644989048))) (.fork (.fork (leaf 113) (leaf 1275158531)) (.fork (leaf 10939949187) (leaf 13087432835)))) (.fork (.fork (leaf 11545476112387) (.fork (leaf 37933755179011) (leaf 81923079708803))) (.fork (.fork (leaf 8246941245443) (leaf 12644987756547)) (.fork (leaf 110512261111943) (leaf 110512261111941))))))) (.fork (.fork (.fork (.fork (.fork (leaf 110512261243017) (.fork (leaf 118482109704489460334379140) (leaf 86321394720901))) (.fork (leaf 112711552868493) (.fork (leaf 119691183188128672001376388) (leaf 96216999387271)))) (.fork (.fork (leaf 96217938911367) (.fork (leaf 120295719893919480815894662) (leaf 120295719893927177464438922))) (.fork (.fork (leaf 9346855575561) (leaf 26939175854089)) (.fork (leaf 114908697059465) (leaf 114909770817673))))) (.fork (.fork (.fork (leaf 98416693764227) (.fork (leaf 46732801155093) (leaf 46731190509573))) (.fork (leaf 46732801122309) (.fork (leaf 83418980732527781374738436) (leaf 99516071190661)))) (.fork (.fork (leaf 47832447000599) (.fork (leaf 84022336846697872777953286) (leaf 122713866609000723063652486))) (.fork (.fork (leaf 13745439023113) (leaf 84626873552489231146975240)) (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107210772)))))) (.fork (.fork (.fork (.fork (leaf 123317222723171364021371016) (.fork (leaf 123318403314792081432674440) (leaf 6107144219))) (.fork (leaf 14698127515) (.fork (leaf 10403078283) (leaf 14698373275)))) (.fork (.fork (leaf 88521357615255) (.fork (leaf 87421577519247) (leaf 105014032031895))) (.fork (.fork (leaf 54429248413699) (leaf 55528894275589)) (.fork (leaf 88255274378863047984037892) (leaf 88255274414891845003001860))))) (.fork (.fork (.fork (leaf 99517413531813) (.fork (leaf 88859811084653856798556166) (leaf 100616656707719))) (.fork (.fork (leaf 127005875314855) (leaf 92919941079177)) (.fork (leaf 128104447402149) (leaf 128104984289417)))) (.fork (.fork (leaf 128152926073696271925018760) (.fork (leaf 128154696997156145060937864) (leaf 130304812884139))) (.fork (.fork (leaf 61026184060943) (leaf 105015105904807)) (.fork (leaf 131403384971431) (leaf 131403384938639))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 35737416622125) (.fork (leaf 106114751783081) (leaf 106114751766697))) (.fork (leaf 106114751733905) (.fork (leaf 93091568007182266614972436) (leaf 93091568025196665124454420)))) (.fork (.fork (leaf 99517816152213) (.fork (leaf 65424633258007) (leaf 93696104703966975552176150))) (.fork (.fork (leaf 135801968320663) (leaf 106115288719529)) (.fork (leaf 106115288703145) (leaf 106115288604825))))) (.fork (.fork (.fork (leaf 4362592305) (.fork (leaf 4362575921) (leaf 12953575609))) (.fork (leaf 12953526433) (.fork (leaf 124808194449539) (leaf 117111747322053)))) (.fork (.fork (leaf 112713432342661) (.fork (leaf 125907840311429) (leaf 127008023060679))) (.fork (.fork (leaf 127007083520135) (leaf 48933166964745)) (.fork (leaf 57729259986953) (leaf 48933166948361)))))) (.fork (.fork (.fork (.fork (leaf 57730333745161) (.fork (leaf 137826103698209809360273544) (leaf 137826103698209809360257160))) (.fork (leaf 139035177109791426989293708) (.fork (leaf 52232104534031) (leaf 61029271330831)))) (.fork (.fork (leaf 102158438020455122562727954) (.fork (leaf 64327135158341) (leaf 46734814781461))) (.fork (.fork (leaf 64327672045637) (leaf 121510599237829)) (.fork (leaf 134704738771093) (leaf 141453323896928613806145684))))) (.fork (.fork (.fork (leaf 52232641470487) (.fork (leaf 47834326425623) (leaf 65427317907527))) (.fork (.fork (leaf 52232641372183) (leaf 103366625961301253300994070)) (.fork (leaf 103367511405016791359471638) (leaf 119311441748167)))) (.fork (.fork (leaf 135804250415315) (.fork (leaf 135804116164807) (leaf 119311441764553))) (.fork (.fork (leaf 136903762043081) (leaf 119311307448473)) (.fork (leaf 142662397308512430458568904) (leaf 67626072694811))))))) (.fork (.fork (.fork (.fork (.fork (leaf 138003407790235) (.fork (leaf 144476007398866557538582734) (leaf 53332690051161))) (.fork (leaf 6913024035) (.fork (leaf 6644326435) (leaf 15369789635)))) (.fork (.fork (leaf 15369789603) (.fork (leaf 15504007363) (leaf 15772442819))) (.fork (.fork (leaf 16309313731) (leaf 16309313699)) (.fork (leaf 15235309731) (leaf 59930430972003))))) (.fork (.fork (.fork (leaf 57731273482311) (.fork (leaf 108203214782563847118569510) (leaf 108807751488355205487820840))) (.fork (leaf 132506789404841) (.fork (leaf 132506789388457) (leaf 132506789159081)))) (.fork (.fork (leaf 110016382146554406048989228) (.fork (leaf 110016824881924623227781164) (leaf 69826438094895))) (.fork (.fork (leaf 132507192107185) (leaf 132507191877809)) (.fork (leaf 132507057660081) (leaf 141303419314385)))))) (.fork (.fork (.fork (.fork (leaf 149915694034844014924660912) (.fork (leaf 68727329300565) (leaf 64328208916533))) (.fork (leaf 151125025727869210456785076) (.fork (leaf 65427854778423) (leaf 113039213253971786519593014)))) (.fork (.fork (leaf 140204310323383) (.fork (leaf 66528440393833) (leaf 113643749955258445950943320))) (.fork (.fork (leaf 16980599019) (leaf 16980599003)) (.fork (leaf 17114816731) (leaf 16846315707))))) (.fork (.fork (.fork (leaf 16846119099) (.fork (leaf 68727732019261) (leaf 69827243663423))) (.fork (.fork (leaf 4276487) (leaf 4276503)) (.fork (leaf 4276519) (leaf 4276533)))) (.fork (.fork (leaf 4276535) (.fork (leaf 4276549) (leaf 4243787))) (.fork (.fork (leaf 4309327) (leaf 4276565)) (.fork (leaf 4276567) (leaf 4227429)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4260199) (.fork (leaf 4227433) (leaf 4260201))) (.fork (leaf 4276585) (.fork (leaf 4309353) (leaf 4292975)))) (.fork (.fork (leaf 4243837) (.fork (leaf 4260223) (leaf 4325759))) (.fork (.fork (leaf 4505987) (leaf 4407687)) (.fork (leaf 4456839) (leaf 4456841))))) (.fork (.fork (.fork (leaf 4506001) (.fork (leaf 4424085) (leaf 4456873))) (.fork (leaf 4473257) (.fork (leaf 4555177) (leaf 4522423)))) (.fork (.fork (leaf 4424125) (.fork (leaf 4456903) (leaf 4456905))) (.fork (.fork (leaf 4538825) (leaf 4473301)) (.fork (leaf 4522457) (leaf 4456927)))))) (.fork (.fork (.fork (.fork (leaf 4424165) (.fork (leaf 4506087) (leaf 4489711))) (.fork (leaf 4440565) (.fork (leaf 11274616843) (leaf 11275427880)))) (.fork (.fork (leaf 1532043) (.fork (leaf 1794187) (leaf 11274616851))) (.fork (.fork (leaf 11275493416) (leaf 12080799796)) (.fork (leaf 1532051) (leaf 13691412556))))) (.fork (.fork (.fork (leaf 1794195) (.fork (leaf 92369177608216) (leaf 11274616867))) (.fork (.fork (leaf 11275624488) (leaf 94569274638376)) (.fork (leaf 95668786282536) (leaf 98967321215016)))) (.fork (.fork (leaf 100066832859176) (.fork (leaf 11274772520) (leaf 12550733864))) (.fork (.fork (leaf 11274838056) (leaf 13087604776)) (.fork (leaf 112161460944936) (leaf 116559507521576))))))) (.fork (.fork (.fork (.fork (.fork (leaf 117659019165736) (.fork (leaf 11275034664) (leaf 14698217512))) (.fork (leaf 11275165736) (.fork (leaf 15771959336) (leaf 131952670539816)))) (.fork (.fork (leaf 11275231272) (.fork (leaf 16308830248) (leaf 136350717116456))) (.fork (.fork (leaf 13087653934) (leaf 14698266670)) (.fork (leaf 131953073193006) (leaf 112162400469046))))) (.fork (.fork (.fork (leaf 117661435084876) (.fork (leaf 16309125196) (leaf 1925339))) (.fork (leaf 1990875) (.fork (leaf 38119047188) (leaf 38521847846)))) (.fork (.fork (leaf 39058980934) (.fork (leaf 39193231434) (leaf 40133034092))) (.fork (.fork (leaf 40267268206) (leaf 40535769206)) (.fork (leaf 5210681) (leaf 5292669)))))) (.fork (.fork (.fork (.fork (leaf 5374599) (.fork (leaf 44834103871) (leaf 5554845))) (.fork (leaf 5636775) (.fork (leaf 5718705) (leaf 47653020231)))) (.fork (.fork (leaf 5898951) (.fork (leaf 48458424905) (leaf 5980881))) (.fork (.fork (leaf 5997267) (leaf 6062811)) (.fork (leaf 6079197) (leaf 6144741))))) (.fork (.fork (.fork (leaf 6161127) (.fork (leaf 6226671) (leaf 6243057))) (.fork (.fork (leaf 6308601) (leaf 6324987)) (.fork (leaf 6390531) (leaf 6406917)))) (.fork (.fork (leaf 53156618839) (.fork (leaf 53290852951) (leaf 53962023513))) (.fork (.fork (leaf 6587163) (leaf 6669093)) (.fork (leaf 6677085) (leaf 192))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem bankLink {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) bank :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 0 1 (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.sepC 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 3 (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 11, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), (sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 5 (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.sepC 6 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))), (sz.lift (by decide) (m.sepC 7 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 7 0 [6, 5, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 7 1 [5, 3, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.sepC 8 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 9 (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 1, 25] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.sepC 10 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.sepC 11 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 9, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [10, 15, 3] (by decide))), (sz.lift (by decide) (m.upC 11 1 [9, 15, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.pinC 12 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [14, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.sepC 13 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 15, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 15, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 15, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 14 (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 6] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 15 (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [7, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide))), (sz.lift (by decide) (m.sepC 16 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.sepC 17 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [21, 25, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 18 (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 19 (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 17, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 27, 3] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.sepC 21 (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 17, 29] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 0 [17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 17, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 21 1 [20, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [17, 29, 5] (by decide))), (sz.lift (by decide) (m.upC 21 1 [17, 29, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 22 (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 18, 30] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 6] (by decide))), (sz.lift (by decide) (m.upC 22 0 [18, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [18, 30, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.sepC 23 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [22, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 31, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 0 [21, 19, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 0 [19, 31, 7] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 31, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [31, 7, 55] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.sepC 25 (by decide))), (sz.lift (by decide) (m.upC 25 0 [29, 17, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 29, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.sepC 26 (by decide))), (sz.lift (by decide) (m.upC 26 0 [30, 18, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 30, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.sepC 28 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 30 (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 31 0 (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), (sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.sepC 33 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [41, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.sepC 34 (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 35 (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 33, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 51] (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 43, 51] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 33, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 53] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 33, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 37 1 [39, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [39, 45, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 53, 5] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 1 [45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [34, 46, 54] (by decide))), (sz.lift (by decide) (m.upC 38 0 [34, 46, 6] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.sepC 39 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [38, 35, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [38, 47, 7] (by decide))), (sz.lift (by decide) (m.upC 39 0 [35, 47, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 55, 7] (by decide))), (sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.sepC 41 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 41 0 [45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 33, 9] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 1 [40, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [45, 33, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [45, 33, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [45, 57, 9] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 41 1 [33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 42 (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 34, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [40, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 47, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 47, 11] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 47, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [47, 35, 59] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [47, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [47, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide))), (sz.lift (by decide) (m.sepC 44 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.sepC 45 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 13] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 61, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 46 (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 38] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 42, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 38, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [42, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.sepC 47 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 39] (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 45, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 47 0 [46, 43, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [43, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide))), (sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 50 (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.sepC 51 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 35, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 35, 19] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [59, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 55, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [55, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [55, 59, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.sepC 52 (by decide))), (sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.sepC 53 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [49, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))), (sz.lift (by decide) (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 37] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 49, 21] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 1 [55, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 61, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [55, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 54 (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 50, 62] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 62, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 55 1 [54, 53, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 55 1 [54, 53, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [54, 53, 39] (by decide))), (sz.lift (by decide) (m.upC 55 1 [54, 51, 39] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), (sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 57 (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.sepC 59 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 51] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [52, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [44, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [62, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 61 (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.sepC 63 (by decide))), (sz.lift (by decide) (m.upC 63 0 [62, 47, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 0 [61, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [59, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 1 [62, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [61, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [59, 55, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 0 (by decide))), (sz.lift (by decide) (m.bitC 0 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), (sz.lift (by decide) (m.conC 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 3 (by decide))), ⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 1 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 2 0 0 (by decide))), (sz.lift (by decide) (m.bitC 5 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 2 (by decide))), (sz.lift (by decide) (m.bitC 7 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), (sz.lift (by decide) (m.bitC 7 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), (sz.lift (by decide) (m.bitC 10 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), (sz.lift (by decide) (m.bitC 12 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), (sz.lift (by decide) (m.bitC 12 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), (sz.lift (by decide) (m.bitC 14 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), (sz.lift (by decide) (m.bitC 17 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), (sz.lift (by decide) (m.bitC 17 0 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), (sz.lift (by decide) (m.bitC 20 0 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), (sz.lift (by decide) (m.bitC 21 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 2 (by decide))), (sz.lift (by decide) (m.bitC 22 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), (sz.lift (by decide) (m.bitC 24 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), (sz.lift (by decide) (m.bitC 25 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), (sz.lift (by decide) (m.bitC 29 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 29 0 1 (by decide))), (sz.lift (by decide) (m.bitC 29 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), (sz.lift (by decide) (m.bitC 30 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 4 (by decide))), (sz.lift (by decide) (m.bitC 33 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), (sz.lift (by decide) (m.bitC 35 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 4 (by decide))), (sz.lift (by decide) (m.bitC 36 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 3 (by decide))), (sz.lift (by decide) (m.bitC 38 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), (sz.lift (by decide) (m.bitC 38 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), (sz.lift (by decide) (m.bitC 40 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 40 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), (sz.lift (by decide) (m.bitC 41 0 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), (sz.lift (by decide) (m.bitC 42 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), (sz.lift (by decide) (m.bitC 45 0 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 45 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 0 (by decide))), (sz.lift (by decide) (m.bitC 47 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 3 (by decide))), (sz.lift (by decide) (m.bitC 47 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), (sz.lift (by decide) (m.bitC 48 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), (sz.lift (by decide) (m.bitC 53 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), (sz.lift (by decide) (m.bitC 54 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), (sz.lift (by decide) (m.bitC 58 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), (sz.lift (by decide) (m.bitC 59 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), (sz.lift (by decide) (m.bitC 60 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), (sz.lift (by decide) (m.bitC 60 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 2 (by decide))), (sz.lift (by decide) (m.bitC 62 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 7 (by decide))), (sz.lift (by decide) (m.bitC 0 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 8 (by decide))), (sz.lift (by decide) (m.conC 9 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.bitC 1 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), (sz.lift (by decide) (m.bitC 2 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 3 1 0 (by decide))), (sz.lift (by decide) (m.bitC 3 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 3 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), (sz.lift (by decide) (m.bitC 5 1 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), (sz.lift (by decide) (m.bitC 6 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), (sz.lift (by decide) (m.bitC 7 1 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 4 (by decide))), (sz.lift (by decide) (m.bitC 9 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 3 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), (sz.lift (by decide) (m.bitC 12 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), (sz.lift (by decide) (m.bitC 13 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 2 (by decide))), (sz.lift (by decide) (m.bitC 13 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), (sz.lift (by decide) (m.bitC 14 1 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), (sz.lift (by decide) (m.bitC 17 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), (sz.lift (by decide) (m.bitC 18 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), (sz.lift (by decide) (m.bitC 20 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), (sz.lift (by decide) (m.bitC 21 1 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), (sz.lift (by decide) (m.bitC 22 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), (sz.lift (by decide) (m.bitC 22 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 3 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), (sz.lift (by decide) (m.bitC 25 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), (sz.lift (by decide) (m.bitC 25 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), (sz.lift (by decide) (m.bitC 26 1 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 1 4 (by decide))), (sz.lift (by decide) (m.bitC 29 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), (sz.lift (by decide) (m.bitC 30 1 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), (sz.lift (by decide) (m.bitC 33 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), (sz.lift (by decide) (m.bitC 36 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), (sz.lift (by decide) (m.bitC 36 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), (sz.lift (by decide) (m.bitC 37 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 39 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 39 1 2 (by decide))), (sz.lift (by decide) (m.bitC 40 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 40 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), (sz.lift (by decide) (m.bitC 40 1 3 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), (sz.lift (by decide) (m.bitC 41 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 4 (by decide))), (sz.lift (by decide) (m.bitC 42 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 2 (by decide))), (sz.lift (by decide) (m.bitC 42 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), (sz.lift (by decide) (m.bitC 46 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 3 (by decide))), (sz.lift (by decide) (m.bitC 48 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 49 1 1 (by decide))), (sz.lift (by decide) (m.bitC 50 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), (sz.lift (by decide) (m.bitC 53 1 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), (sz.lift (by decide) (m.bitC 54 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 1 0 (by decide))), (sz.lift (by decide) (m.bitC 55 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 1 3 (by decide))), (sz.lift (by decide) (m.bitC 55 1 4 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), (sz.lift (by decide) (m.bitC 58 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), (sz.lift (by decide) (m.bitC 60 1 4 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), (sz.lift (by decide) (m.bitC 61 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 2 (by decide))), (sz.lift (by decide) (m.bitC 62 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 3 (by decide))), (sz.lift (by decide) (m.pairC 4 0 8 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 11 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 22 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 41 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 55 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 21 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 41 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 25 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 55 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 21 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 32 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 55 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 22 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 59 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 55 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 42 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 37 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 42 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 59 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 55 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 59 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 41 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 52 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 41 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 42 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 42 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 52 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 55 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 44 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 52 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 52 1 56 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 55 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 55 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 55 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 1 59 0 (by decide)))⟩⟩, ⟨⟨extraU0, (sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 7 0 [6, 5, 3] (by decide))), (sz.lift (by decide) (m.upC 7 0 [6, 3, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 7 1 [6, 3, 39] (by decide))), (sz.lift (by decide) (m.upC 7 1 [3, 15, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 1, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 17 0 [25, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 17, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [23, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 29, 53] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 0 [23, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 18, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [20, 18, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [18, 6, 54] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 23 0 [22, 21, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 1 [24, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 43, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [34, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 0 [33, 43, 3] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 35 0 [43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [36, 46, 6] (by decide))), (sz.lift (by decide) (m.upC 38 0 [46, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [40, 33, 57] (by decide))), (sz.lift (by decide) (m.upC 41 0 [40, 33, 9] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 0 [45, 33, 57] (by decide))), (sz.lift (by decide) (m.upC 41 1 [43, 45, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [43, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 42 0 [40, 46, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [40, 34, 10] (by decide))), (sz.lift (by decide) (m.upC 42 0 [46, 34, 58] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 0 [46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [43, 40, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 1 [43, 40, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [40, 34, 58] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 35] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 44 0 [40, 60, 12] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 45, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide))), ⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [55, 35, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 54 0 [62, 38, 22] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 55 1 [54, 53, 23] (by decide))), (sz.lift (by decide) (m.upC 55 1 [54, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 1 [53, 39, 23] (by decide))), (sz.lift (by decide) (m.upC 55 1 [51, 63, 39] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 51] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [62, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 2 0 2 (by decide))), (sz.lift (by decide) (m.bitC 10 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 2 (by decide))), (sz.lift (by decide) (m.bitC 25 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 2 (by decide))), (sz.lift (by decide) (m.bitC 36 0 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 0 3 (by decide))), (sz.lift (by decide) (m.bitC 41 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 0 2 (by decide))), (sz.lift (by decide) (m.bitC 49 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 50 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 0 0 (by decide))), (sz.lift (by decide) (m.bitC 51 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 51 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 0 3 (by decide))), (sz.lift (by decide) (m.bitC 54 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), (sz.lift (by decide) (m.bitC 62 0 3 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), (sz.lift (by decide) (m.bitC 2 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 2 1 1 (by decide))), (sz.lift (by decide) (m.bitC 3 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 7 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), (sz.lift (by decide) (m.bitC 19 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 4 (by decide))), (sz.lift (by decide) (m.bitC 26 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 29 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 1 (by decide))), (sz.lift (by decide) (m.bitC 35 1 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 1 4 (by decide))), (sz.lift (by decide) (m.bitC 41 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 43 1 3 (by decide))), (sz.lift (by decide) (m.bitC 46 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 49 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 1 3 (by decide))), (sz.lift (by decide) (m.bitC 54 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 19 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 19 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 19 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 28 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 41 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 59 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), ⟨(sz.holeEC 3 (by decide)), (sz.holeEC 6 (by decide))⟩⟩⟩, ⟨⟨(sz.holeEC 10 (by decide)), ⟨(sz.holeEC 11 (by decide)), (sz.holeEC 18 (by decide))⟩⟩, ⟨⟨(sz.holeEC 19 (by decide)), (sz.holeEC 21 (by decide))⟩, ⟨(sz.scStep1C 3 (by decide)), (sz.scPropC 4 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.scPropC 5 0 (by decide)), ⟨(sz.scIncC 6 1 (by decide)), (sz.scPropC 7 1 (by decide))⟩⟩, ⟨(sz.scPropC 8 1 (by decide)), ⟨(sz.scPropC 9 1 (by decide)), (sz.scIncC 10 2 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 11 2 (by decide)), ⟨(sz.scIncC 11 3 (by decide)), (sz.scPropC 12 2 (by decide))⟩⟩, ⟨⟨(sz.scPropC 12 3 (by decide)), (sz.scPropC 13 2 (by decide))⟩, ⟨(sz.scPropC 13 3 (by decide)), (sz.scPropC 14 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scPropC 14 3 (by decide)), ⟨(sz.scPropC 15 2 (by decide)), (sz.scPropC 15 3 (by decide))⟩⟩, ⟨⟨(sz.scPropC 16 2 (by decide)), (sz.scPropC 16 3 (by decide))⟩, ⟨(sz.scPropC 17 2 (by decide)), (sz.scPropC 17 3 (by decide))⟩⟩⟩, ⟨⟨(sz.scIncC 18 3 (by decide)), ⟨(sz.scIncC 18 4 (by decide)), (sz.scIncC 19 4 (by decide))⟩⟩, ⟨⟨(sz.scPropC 19 4 (by decide)), (sz.scPropC 20 4 (by decide))⟩, ⟨(sz.scCapC 21 (by decide)), (sz.lift (by decide) (m.pinC 31 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end Packed32Bank.Shared0


namespace Packed32Bank.L0Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed32Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x16b066b4135a01ac1ead0756c2d580d5a1aad05560156872b706560256862b41158015a1f2d83cb05cb40e5a1b2c0b2de032c1d2d0696814b064b4125b00960f16838b42c580c5b868b028b4045a1c2c0c2d0216c3058105a002d0fe607e6f85f301f34379a0bcc03cd0ee6c1b982b9a05cd0ce604e6e01cc1ecd076685b301b34359b05660166873341998099bc3198119a00cd0fa607a685d36074c1b4d05a680d30753706a602a6865341298029a1e4d8393059340c9a1a4c0a4df809307134189a044c184d0426c00983f1a0f8d0bc603c6e1b8c0b8d01c68763036340b1b0cc604c6806343d181d1bc2d180d1a1a8d05460146872360c8c048d0c468223002370f86078685c340e18361a0b0d80c3074341a1a050c190df04860086878341c182c1a060d868302834041a1c0c0c0dc0818301a080d00060ffa83fd617f407f50dfa82fd00fd7877d037d42bea05f419f504fac03e83dea0ef50b7a037ae1af40af5017a873d033d409eb0c7a047a803d43ee81eebf85dd01dd436ea0b7403750ebac1ae80aea197504ba00ba879d7073a0b3a819d434e814ea0275871d031d408ea18740875e00741fb507da85ed01ed4376b05da01da876d41b682b6b816d066d4136a01b41eb5075ac2d680d6a1ab5055a015af872d032d4096a18b408b5005ac3e681e6a1735039a0d9ae0b3403350e9a834d014d4326b049a009a878d41c682c6bc0c68346a0a35011a0e1a830d604341835041a800d07f5707ea0bea81f5437a817aa03d58775037542baa05d419d5f8275007543daa0ed416d5036ac35a815aa02d50e6a066ae04d418d5046a803507d541eab0baa03aa86d5416a806abc3aa81aaa05550caa04aa805561e540e550b2a819506957052a012a8715418a808aa18558215001543f2a0f941795f03ca0dca82e5407283b2a0d95856501654332a09940195c3d281d2a1695034a0d4a82a5602941c95064a8125062578225002543e2a0f141715038ac3628162a03150e8a068ae05141915048a8045078541c2b0b0a030a868541428042bfc3828182a04150c0a040a800561fe40fe50bf281f906f9417cb80f9077941bca15e405e50cf2c13c803ca1ee507720b72f03720d7282b9405c839ca0ce581390639411ca00e41f65c1ec82eca07650db205b280d961d640d6502b2865902597c02c83cca0e650b320332869960a6402650e328319011970c320432801943f481f4a17a581e906e94174a03a41da5e0da415a502d2866902694034b0f52075285a940d48354b82a900a94394a0ca404a50c52c1148014a1f2507920b92fc0e48364a0b2501920e928349605241925049280490789707120b12818943448144a0225870903094084a18240825e00241fc507e285f101f14378b05e201e2877141b882b8b817106714138a01c41ec50762c2d880d8a1ac505620162f873103314098a18c408c50062c3e881e8a174503a20da2e0b4403450ea2835101514328b04a200a2879141c882c8bc0c88348a0a4501220e2283116044418450422801107e1707c20bc281e143708170a03858761036140b0a19840985fc03083d0a0e850b42034286a160a8402850e42832101214310b8221002143e0a0f0417050382c3608160a03050e820682f02820c828241402083c0a0e05858101814340a0a040205c3808180a04050c020402800161ff80ff90bfc81fe06fe7c17f007f21df906fc0afc817e619f809f900fc87be03be70b7c037c86be415f005f21cf9833e013e431f208f800f9e1f780f790bbc81de06de416f301bc0ebc835e40af032f3825e005e43cf20e781679033cc34f014f202790e3c063cfc08f030f20879003c0fdc83ee617b807b90ddc82ee00ee70edc06dc856e40b70337209b9806e07ae41d7216b806b9e1ab80ab9015c872e032e409730c5c045c802e43e701e7385ce01ce436720b3803390e9cc1a700a721939049c009cf878e038e42c7206381a39051cc047038720c39021c0c1ce083800390fec83f605f640fb30dec05ec80f643bb01bb3c2bb00bb219d904ec00ec87b660ed816d9036c86b602b67016c0e6c8336409b031b208d9803607d641eb217580759ff0dac05ac80d643ab01ab2055986560256402b21e580e590b2ce06581a59052c80960716418b3022c0c2c8216400b03f33c1f302f3207990dcc05cc80e661d980d990acc81660666704cc00cc87a641d302d32069986a602a6405321c980c99f024c0c4c8226401303e320f1985c601c6436320b180319c3a301a3205190c8c048c804661e180e190b0c81860686782860086438320c1804190c0cc103000321fe907f40bf4e07e81be905f480fa077a41bd30af402f4867a413d003d3f0f74077485ba40dd035d20ae980ba073a419d204e818e9c11d001d21f6907b40bb481da61b680b6901b4875a035a7815a065a412d201681e690734c2cd00cd21a6905340134e1c680c690234861a021a400d30fd407d485ea40f503753e0ba803a90ed4836a056a40b530cd404d4806a43d501d5385aa01aa435520aa802a90e54c1950095218a904540054f0f94079485ca40e5036520b2980ca074a41a5205281929c125002521e2907140b14818a61a280a290114870a030a7f02140c14820a400503f920fc985f201f2437920bc803c90ee4e0dc815c902e486720272403930f64076485b240d903593c159005921cc9066402648632608c800c90fa483d205d2703a40da482d2406903a920d49815206524129201481e49f07240b2481924349014920249871203124089218480849c00903f120f890bc403c486e260b8803890ec483620162786620262403121e880e890b44c0d1035120a8901440e44e0c8804890c448222002243e1307840b8481c2436101613f01840e84834240a10321209098042078241c1216080609c3410141202090e0406048102618080809000487fc03fc785fc01fc437e20bf003f10ef8c1be02be205f10cf804f8e01f01ef1077885bc01bc435e305780178873c419e009e3e18f008f1007887dc03dc42ee303b80db882dc406e03ae3835c015c432e2097001710f38c1ce02ce206710d380538f01380e38831c408e030e20871801c07ec41f6217b007b1c3760176203b10ed806d8856c605b019b104d8806c07ac7f83ac05ac40d621ab00ab10158c3960196204b10c580458802c70f98079885cc40e6036620b3180cc074c41a6205301931e093001310f18838c058c40c630d180518808c438601863810c060c4106200301fd107e8c2fa00fa21bd105e801e8f8774037442ba205d019d104e8c03a03da20ed10b680368e1ad00ad1016887340334409a30c680468803443ea01ea3c2ea00ea21b5105a801a8875460d5005510ca88254005470f280728859440ca034a20a5180940714418a204501851f8214001443f220f90179103c8c3720172203910ec806c8e0590199104c8806407a441d230b48034886a4415200523c3920192204910c480448802461f100f110b8881c406c4705880188874441a200a2219118244004443c220e101611f03080d0882844042038220c11810406044102200101fe1c1fc02fc207e10df005f080f861de00de10af08178067878278007843dc20ee016e10370c35c015c202e10e700670e04e018e10470803807d841ec30bb003b086d8416c006c3f8758035840ac21960096100b0c3cc01cc2166103300d308298701300e308318408c030c20861801807e841f4217a007a1e1ba00ba101d08768036842b4302d00cd08268403403d4383a805a840d421aa00aa10150c3940194204a10c500450f802807c841e42172007210d90c164006421d2106900290e1920092100908788038842c4303100d108288404403843c1840084218210410001087f060fc017c103e086f002f0701e00ee0837042b800b8219c18270007043d820ec016c1f81b006b04158202c01cc10660c0980318208c100600fa0e0f40174103a086d002d0406830ea006a08150432801283c02803c820e410b200320869060a4002410e208310011070c200420801043f001f02178181e006e04170203801d81f06c002c086604130003021e8183a005a040d021a800a81c050039020c8102400c408220600801f01078085c001c0786c002c0406021d000d010280c3200120201010f000700e160006010d008280008043803060002008600410000003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1dc70f8d85a6c3c8e1d270f13882427dd31f6d0b7a4bba62e360a9b04cd87c6c2d36159b051385c9c168e20909a74c562414260c2b0b1582ecc18e60c0b050d829ac6ad2151d048e8cda610da1fad1eb4c7d243dda0b929ab4c56243c2a0b690bb487d2262d30aed05c9485a618121fc89f34c2ecc14352e698b39878aa6cd316130b19824cc3d992a698fbe85ad43bc63c698f158b1a62ce6081a9a34c2ecc185524698b4d85f6a70d30b1d12a48584a60d30c010ec48289c2a4e1f1b0acd85c6c3bb615db0f448262412820c091dc8496a63b9a29091c54892a45d5223709f54c7c6c3a4d2ea997208584c486222a90f168e0443bbd22a98a93882c45953159b0b048c60249531fa114544e2a610aa25089454c30043c2a16131aa482f8413c208a1055085a84194217cd0f16830b411d20a5f0eef8217c5a1232290f238551c3e36169b051385c9c702132298ec48584c66920a270b138789c2a4e1f1b064d85a6c2b361ddb049d87d1c3a4e0aa704438576c151209710fe48f32412a632c90ac1894245082088505174db262ad216cd064a826343ba532c9858e8d48469913cc9850a827b42ad134c98b0982fb412861543054a856542ad209ed0f068254c2cda2b498e918774a66930b1d06098204c2e463a209aa4cb92446e1254986098204c3cc6156304a98548c3ab92e49928485654789232491aa04a9262baa1d5c9924caa24411231889e24c30043b120a270b138549c3e360c9b0acd85c6c3bb60a3b0aed825042d821571054485f3414be0c090fe487aa43cda179e98c4c2c742c260c1304098748c2e46214104a94aa26163a1d270b9387c6c2d360a270aa38304c1026172316c8482262c261e470f8d8289c182608130e918254c3cc62e409e84cc9c42a852d0999088584a6a130be11884494264b2221091484c56cc6a8131098608825024213161311048791c2a8e1f1b0b4d8289c2e4e27f09104c584c42622d710fd08b7c42a8609c70ee387c6c2d361d270f1389fc62f9a1e2d06168297c3bbe3811042f4b7c618021e15058e8584c2b062b710f8d85c6c3a4e094104e0857043c5a0c2d04748a1043bbe085f0517882443f0617830b138254c3aba0c9b065185d1c3c792b7185138f5c446e30c2d042f4f5c664e2354096b8cd1c42a863bb1052f87f34179a1ddf042f8c9c4144e20b11d38c7c6c3bb63f909938c2c74182608130b9189d0268e30c0104e38771c3e36169b0b8d8776c3db609411fc888942776321b11fc88776c10761f1b0acd8289c114e30909cd8c29343c9a0ad305b6486c618023d31042f828b43bbe20b110488749c2e4e08a70f8d85a6c2b360adb054d820ec466120b186008289c2a4e1f1b0acd85c6c3bb615db1198c894412813d3192188f8c42bb6159b0a938c242526308951898c7b943e9121319de88d5027c630c010ec487a2413120c0904b8855c43f9209410bed85a6c153524318e9389f043e360c091018c2b6c3d113fd18ac189a0450820a2e93e8c30542ca93bd18600876243c2a161305f68968457220a270b138789c2a4e1f1b064d85a6c2b36171b0eed8749c3d4e0a3b0ac38221c2bb6094113c88254c7f2222510fd085f84182216c10f6085704151208e90be6830b414be085f0f31830247f421fc905a18783412ea1ea90526832542e9a0b329128c76243d1209890b38855c43f92085f060482f3414bd3f918ec4833a42dd21fc893c8c2a0c2f3d3b918b3887f2257230b1d06098204c2fba2d918eae8558c5c8125918600876242c261e811f88833a42dd20a550fe48776c2fb6083b0f8d85a6c2b3609c705138551c114e3cc09848cd504412338c10b094fc463c2a08e906008584c6f821fa104f082f84154216a1065085f343c5a0c2d052f8777c10be15b317308ad84402215431908c271c3b8e1f1b0b4d8749c3c4e381186098204c60231d23179048046163a161305f68560c50820a2f0fc185e0c3aba172306098289c2c4e1e270a9387c6c1936169b0acd8781c3a4e165b058382a9c110e1dc70aed831d412a6174305448783412e2166d05ea8774c29ea0b6505284ad862c261e470aa387c6c2d3609c7051385c9c2a860c1304098748c61812e618b098968440c215831fd08a1043c8e1547051787c6c2d361f83051385c9c4d4120619d5082d0a7f430b1d0ac18a104145e17831340875743a4e17230f8d8289c182525a18b098271c3b8e1f1b0b4d8791c3a4e1e2711a049a865a820c129d50c584c17da37210f238551c3e36169b0f838289c2e4e1e0d040982a0c5e431e6304a94dc86163a161315108a4843e361f470e938254c6a431f030eae8558c14f92921858e82fb43e0e0a270f068204c11063a218ab18757254430b1d05f68798c4a820a270f1387c6c2d361f470443829f43c1a08830eae4df067c8225c093e0c76243a4e08a70f8d8566c15b6083b1b204d70612e21fc892e0c584c3d120adb0f6d8576c3e36169b0acd8791c3a4e1dc70a938b80479833b410aa1878b43bbe38c18409883046183163304a948306163a0c1304098548c4e831dbd0eae4ed062c261e2d0eef88d061826254116a0c334c12a535418f168777a4a830b1d06098204c2fba21418b31875727c8316091720c5f3414bd36418fe4825c413113a418509856ac14361d4d1e20c23b417252c4185d9823cc2dc208309c20c2ecc10d528418f0a823443a0a083104fa8a60411e5278185d9823ca77031fb30a794ae062fba1d4499c0c2c742c26088305418cc026b031ff504fa4960610121fc89cc0c21ac53030bb30b954c6062bb61e8890c0c2d8c10253e818f0a833942cb215f89340c2c742c2617830fc1875743e0609529640c7854174a1e190fdc4e2062f061d5c9440c2e443f9130818f0a854147a013f01858e8584c2e860b43064185a0c66031d5d05c18254a7a031e1506728596415f12501860082c7419320a991c00484062b360b469f00c31cc2c152e018b0985acc136609529d00c3004163a1739059c83264153208d9066c8e0063aba094105a38566c1335) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16131e1a8254a516b1e0d0ba14c2d63e8a1d851b1285d9c486a3d3504b34ecd63ace1605040285e0c3bb13d358b0985b84786a0953109a8759c3f061604909ac78542cb20ce5101a4d8d6163a154305c1875742e460bd50f1e4f0d63a4617e705418b312486b0b1d0f3c875e4107a0858901ac7854174a1e19041c89f562d16098b05d9831cc14361dcb16eacb5e4112935d5858e82fb411061fdd11b24c7563c2a0b1d06098204c669220e518c48770c1146172304738749c164e36650bb3875743e360c9b0b44821f47aca087b0b7087ac4100a09670eb382e943c3216590522820e462ab0b4b0fd987a2a7cab0b1d0b09898547f4a3f910eed85f6c10761f1b0b4d8566c138e154704538c6242c061e030aa14be563ffe15ff044b82a7c29fe3fa51aca8bc54592a3f909acac30042c260a55055987acc12a61d270b938229c3e36169b0acd82b6c1536083b15c24b2562fb6083b0b4d8566c2a8e20a4984ac791c78321f1b13f44bc56763227049b8ac76243d12098905048202412e23b590fe44b4565c0217429a8ac5a6c2a8d25158afb82d8c3a1d291598728789a622b15e104a0484563b1216130b52826945c492615858e8584c3d8617771fd28304a782b15770f7f85bbc7f4a21809c0ac5bb410d1281585c58292c534920158400859842ec216809bf2c295448622e009df2c78246bc92be58f0a8596419ca0cc49ef2c5a0c16ca1d789af2c7d8c3fca17c50b2a879942b0921e58471875727dcb16130f238551c56c21f1b0b4d8289c2e4e081306098798c5a8124e585be8f09271cb0c9b0b6d4a3963db630e58b4d8771a41cb0b1d04098e194182537658600826243d12167105048250246cb0b6d06264f59616761dbb042c879e24acb0b1d0eae821643cf21579064a8590c63493665858e8749c164e1f1b064d8289c19b6081306098242470cb17230eb18757260cb095305b2859527f4b0c0105138549c3e36159b0b8d8776c2bb63f9115c24b69618021d89065882ac42d1129a58f9c82be2634b16130aa185a0c12a61663059949a96138e1dc70f8d85a6c3a4e1e2718c44b2963bb6083b0f8d8566c144e08a71c3448296114e31889f92c210c2a852f258eed8ed643e36160910184ac962ae233990b4448c963b1216130ed682eb4159925258ec482f242f9217e705068bde27c4b1e9b04934b896155e36258451875c4182615451912c589c19361d7a9e12c25f410b92c258a7c82252684b15890f0a8284c10ca0c6514ac4809615461dd29fe2c219411292fc58a798df163f66084a93e2c56243c2a0a130f928229411293dc5844a8319414d935c58400876cc3a16152b0b9585a0410d20875059087bd24d8b1519042e4eb162a4e2ca918344cb163aba22c584a98328c598b166d0ee94d31612da1dd29262c31cc2fe538c58432826442f7130c58e8e8284c10060c030afa4dd1610021e1b1222831cc3d2208730b404f5162b121e150e8e87ffc3ac209190f488c91414da08650b1487ee415820cdd05814c91614261f530ba987ee2588b0af30b39859aa488b0801050d8786c17660c730479821cc3fa20c310ea88dc12570b3f1912ac4ce16180e16070f8d87a6c3a4e092718c44e61610020c0b0b0582ecc18e608f30439820c4750b0c611b824aa161002086b0b3582ecc2ce61db30a9585cac15e60875041887bd42c4237058eb085a024e0b32d91a2c8c4141801330585098584c2eda0aed05c98554c12a629058f3182cca620b365912ac4841611e61cf305d9831cc181617f3139c4a8166a120c009902c562414261da90f768742417263e690ef94a0167f2230059f8c8f8c2400b15870523896625ff30a3d0eae4dfe62b1238f905094efe67bd222790b9c4cfe610021e150b4082d446bf30bd1041885c142b2129f98bb182e0c166521f985328234a7df308010e8e82d54121926f98fd6856241426086d0fa48242c15da09730a8d82e4a71f31fad04368a56261f309730485483e613e216809fbcc5c1410612f798ba18ce04168527798f0a85c144db12b798f7485e442a6123798eae8266412812d798f0a8284c3e6608b305c94a5e63b120cbb055d87c6c3d361ddb04ed8fe443f920c090f44489e618020b1d054c8326448f31d5d056c8250250f308f3057982ecc2ce60a1b0b358f4e42a393bb98f968bb62577308010618820c43a821e210b404d6e611e61df3121c4e6e62ce61e2b0eda4c6e611e61df3115c4fae618561e2b05d9859cc18161ff3139c4cae63c320844915cc78543e0a2438965cc30ac2c561e2b05d9831cc2ce60c0b053587fcc2a3a27398ac482c243a121629119cc76a43e913d398ac48284c2dda0aed1c9cc7d2418da0b92989cc785414261f33045985c5417263a39850d8546c176609730479877cc12162439858487424507315890418830c42b520c290fa44df6615fa08fd0eae4ef662ea22bd984c887d2267b316ed0fa448f66186608949eecc30ac2c5635d985d9831cc181629d98e79829ac43b3151d1f6cc9b6412392ed984cd8840465b126d98ac4820c471b20c30996cc5c6c15361f1b0b4d8289c2e4e31889c6cc5ea451b309290fa44c3662a8e3b190b4d85f6c7f2137598f8d8289c10253b5986008776c2fb61f1b0b4d82b6c1536255984c48e5662ae2094094acc7d241726090b04b98546a5cb308e90f0a4d96668b21e891f8c87fc43bb627c11e2cc7c6c144e31889a2cc2b6c2bb61f1b0acd8749c2a4e31889fccc3004163a3de905d082b6454921fb499ccc28343baa1fb512cc87d343a1925998b0982fb4736129998b7087ad41856162b0f1582ecc18e61673050d829ac1036151d048e8d26614262a690fbe8578c61330b53104cc7f4c17253f198ec487a2413121ff11ae04ec6618021d890f238551c168e1f1b0b4d8566c15b617db04cd87a24131209710ab887f243fe20940950ccd3a42dc21eb4910cc274c3ec93c1986008791c168e1f1b0acd82b6c1976099b04c485ce42f82094093f4c300415b60cbb0f44876847bd30a85059c4b7a6138e) (ReplayFast.packedGroup 6 0xc2f0543858141936087a9209c30041282171b044d8266c3e360c9b0acd82b6c144e0cdb05a38c48a47c70c010f0a82c743d0215410ab88cc8c4d463ba30a818f18c7ac635630b5c82e9441c61f1b0f238757456c60b430bfa8af746ec60c2e9071c766c16760cc715c14dd8e3cb61fbb0f688581256c7178306178203457b93d6385488e58c6ac7154f0f418287a72c708010f0c8b2043f16084b05d987ecc3b661e8b0b40831842ab208389e31c2c742e461fd50441820f419060c130b138326c1736165b0f288308277470b1d0aa188a8c18ba172306098289c3e361e5b0f9d87eec2d8e1dd90f6882014108526a3844283214185e2dad0aa748a8e180215431d918553c61461d790ee0825e261471dbb05dd8fc8e3e360c9b0f238589c64e13b238f0a82e947c45332384e38771c3e36169b046d8791c3db61e271891ccd24121216889f11c2c742a8617430bfa8af74185e17830eae8251c1936095b045d821ec3da21dd904024808e163a1f451f7e821545506157116a188394144e16270f138549c3e360c9b0b4d8566c3ef60c8705cd85cec17761587052382b1c3b8e15db0b44878243a1a218315a18550c4e861d5d0eb185ef4178927438b9187f5479692b439ea18ae0c2e4635d49ea1cde0c18012d4386008791c3a8e1f1b0f4d8766c15b60b3b0edd8301c3e0e098706238331c138e0a270f4385a2418261e090b918743443063d8315c18de0e3cf21e830410896625707179904c185f5418413d8385f685d0c3af22b250bcc830842faa1e0c90c1c300417820a4d12cc855d416ea17429541c300454061e4704a382d1c3e360c9b0acd8296c16761dbb0513823ec13360c1304a08770c2e460a09042c8771414b216e117018553c7aca09790f41859425c071e1505d287864607a08389501c3004163a20e505138589c3c4e1f1b064d85a6c2e361f7b064385b1c2b0e0a470ee382504141217c50ee2821f416c616d90eae874342e4635d51f924fbf618022cfd10728289c2a4e1f1b0acd85c6c2bb63f7c967ec30043c8e0b470f8d8566c15b6099b1fbec7a2413120a091cac49df6611a337d0f4b8985266fb1e15058e8584c5dba17fd0b018780c3a2e1717061b82a3c3e3e175f053f82bfc14ba165d04298fe941826081304748770c1146086f1cde8550c12860905044283214150a0a950aca82cbc3d9e0ba50f0c8aaf2737b09c70ee387c6c2d361ddb041387b6c500a37150b714aaf618021d890bfa8af742dde3c151b8a82b6c2db61f1b064d85c6c3bb61f3b0b3d87dec190e0b9b051d85cec2b0e15850e8685e64607a343d04a0857642ae21dc5040487f24787a0bc1055482932787b0c2105c687aa2687b0a090ee2829642dc20838981ec5a2c3d160bb30fd98792c16963bdd84c28211257bb08010f0a83394426a0c610eb08dd142d022d790ed988776112a3edd85d98272a5dbb0c010ec4878545e2a17110f8882244192216e7048b82c5c2d2e09810bc082b243d9228ad04738c6b4670a3459135287a2413121d710bb38d6b463120a270b138789c124e1f1b064d85a6c3d3608db0f9d87eec170e1f470f5385cec17760b070ac38291c2e8e0aa705ad877ec110e0abb0484880743a462e9d0f82823a4575a16130aa18274c78693e9d85d9876ca5d3b0b1d0b0982fb42b063d1d054285ce47bd216311ef285ef417b20c59134085fe42c7a17430b2a8574c29ea0c4d0f0687d343f693d1d8f0a82c743e0a08e91d0e875742f061d670406823447d022c4105254e8763e06241d06428565417321dd30bc6878f2483b3de505cc878f417aa17e6900ec78541426161304a982f4c3cc622ed0ac187e0c3ace0ce50f82823a411a23e8105258592c17661fb304e58586c5af20b930fd28225245db0b1d0b0982fb472da0a850b9c8f7a42c62154305a1820f43aba0c59063e87a0c2cf216550e9982b343c1a158d0fda4e5b63c2a0b1d0f828274411d22bad0aa182d0c60da0c5d16368276478db0c150b024b1b6140a0a7d0eb3833344aca3dac9836c2c743aba1dd90b918d7544a4a1f4d1b904aeb6110a0c850eb38f6b612ce2dad8b70884d26b5b1d271b3287c6c144e334898d6c584c3c8e09470aa387c6c1936169b056d8289c19b617270f448304c1026301104844a2b62c26284d11968791c3e360a2706098204c3a46096304a948cb63c2a3459107287a2413120a270b138789c3c121d710f8d8326c2d3617670f9d859ec3ef616470f5385cec17760afb0ba382a9c3bf615851ea682414110a0c85054282a542b2a1d6704b382e643c3208e9116682f1414b2080d046885b844d9b0831041c8ab3639e632cd86398262a459b0b1d0b098258c3ac609530eae87c0c163a16130eae857642e460bc50f1e8258c2f1a234d8ee98254a7a9b254d0bf34b5363f060b830aec49536163a161305f689e3412a61fe504b1857b42caa0bc5059987d942f7a33810fc1875742bb20a990abc4a1363a4e17270f8d85a6c144e1547107249e36163a1d230541859b418262b6105138589c68b226a50f8d8326c131215430b3d87dec160e0aa70eb8853d43ba6158505ea832543aba17bd0ede82f12611b0c010ec4875a42d2a1d95042a833a42dd23e550b8887c44112216e7048b82c5c2e2e16970f4b826042f022df49b06c2c741826081318c485c8c3a4e1d5d0f8d821f419763de89c06c5a24131a1ecc9806c95047a11200d85c98f9a410d52ff58f0a829143a960b4b05d987ecc143615cb16ea4b7d63c2a16130bec87c1476ea1e4704a38551c3e360c9b0b4d82cec3b760a270653821ec2e4e0c1304098228c3a461767121a8254c12ce09631e9a8239a76eb161305f68d1644d4a31d505138589c3e360c9b0f9d87eec2cf61f7b06438591c3a4e1ea70b9d82eec3ff61587052382a9c616a08e7125a85e4c12c629b50f0485c243a1a35b505b6880142c9a17231292820d26b6b0bed1f5a857b4166529b58b4485f143ae215849f5ac2c743f060b830eae857642e460bd504128f2d63c1217090e8687932496b))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f489cfdc74745a36093898fdc755c17de1db713e28272c3b960bcb05d9831cc2ce61db30bf982bcc16122bb90e844a3ee3b120b1d065c895ec2c0a0c050f68831a419b215390464875742caa1f030fb2495ee163a1613060a8205412a61ed10f818d26c1409267b9fcd8254a74f70be5040a8b1ea64f70b450ba2828943b092c7b8fe48761416e215449c3dc2d442d01287b85a8820c260f708010e8e82fa447752fbb8e8e878e4107208dd044c4aeee2d021d19041c48eee10021d1d0ef4820e26b771d890492875c42caa0a8904b2885a27d77087b175dc326c164d36bb9a8a85c9a4d7716c1054483284128132bb8fc1830542a86165505e387a6c17f538bb8600876242c260995064a8d76c5fb609410ab885b044276166d0f368254c3f921f8306048550c51ca0a88909dc584c787609530fc18550c2b8e0c9b0583888ee18ea14f49e1dc76242c2617650b6987f24129a0c090ac38e39415112fdb86008584c154208a11d55820143f060cb905b28254a6bb70c01058e8570417aa09410eae85e0c75552edb84a08db6e154208a104024eb6e14da1e1c956dc300415421609045085a843b8a0a89040282b8c197209cd063c8bd6e131a14f49badc77841281275b8b4d877ec2ca92b5b8acd8229a66b71e9b0b8348d6e42b638809eadc5ecc10e61fb3063987cac3a56315b843a85bd242b7161304418550c3f0622c4932dc79b43d513a5b8b12878242d11325b8ec482c74180a1605043e87b443cd20c090ae64c16e3c2a0ba5150d4fe6e3f922f9b84538566c1075279b8b418254a773709890f44825c442d1239b8b098791c128e15470f8d8326c2d361dbb043d85c9c7bca09530fc18f1b27537171b054d87c6c2d360adb0bed8a01269370cd90eae4926e19760abb14bc87c6c3d3616e90b8d8776c13b6326a9d8dc59ec3ef6331b8ac28771246371f1b0fbd4f46e17660c0a968dceeac6235351b9f4e8bfaa4a370c311566824e2523732cd0f1c4c46e16fa085c908dc20042b121731052b8255c3c3239ea950dc200411e62bab05d987c647455341b860087f0410421744940dc584c1826081305918bc825fd73a8504004dfae3b0a154493f5c293c3c3217ce95f5c5abc3c321d4e91f5c20042b1215110ab38fa043ecd39eb8400856243c2a0b310f988795c14ae09570aab8af94174a2b8b0fc24f3ae1002158916b582ecc11e6168b04358787456d616810439831cc2c1633d895b5c200418c208391eb5c248410612d6b8400856243a3a1db30605825ac2d021f49042e831842aa20b5913664a9ae3f0609529935c30043b121e8904c4830242c121fc90b388250260d7161306098204c2a462f209bd5c289c74e23ac49dd5ce6ac3a392bab8479853cc17661fb305c58212c117215b89cd5c24e4167a083898d5c786c5af121ab8e9285ce441223e25055d49aae3ec609529d55c300411420aa10f0248aae10b20b789e55c7c6c3c8d2cab8ed9821cc49570bb30639821ac2c1620ab8f0d8fcae5af22f2b9f15854726e573a3916bc49cae100215890435859ac176616730ed98302c15e616810fa485a441861212b9262829aa7c573d39048e4b8ae7d520a269b15c2ecc14362d789d15c76cc2d012a2b8579884142ce6166b048e4b0ae3a4616830ee9490ae3e0a1e149c15c78643f5d282b93c08292a605738410a8e480ae163a16130b918748c660127cb8ec487ca42d52165499e5c584c1826081319388748c2c66154704a985a6c2e4d21cb8f0a85c143a0a0a4e9b65c584c126616330ae64ab2e13a2254b18658f32e144e09270f8d87a6c2e361e471cc54c32e163a161304098c9c42c661dbd0f238251c3e360c9b065d87b1c7402084292a5ce92c3c8e1f1b059d832ec144e173906098228c69153a4b858e82fb464e21e27049385a6c3d3608870ee382aec2c0e17391ef48fe642f7a1d5d041e8a2d25717174b05d98752a4717166b0a8e4f62e3b1216130ad682eb41899398b855d8efe25317158906058742c702a1f489745c260c107a17389345c78543b66087305d9831cc13962c8b8f0d8b75269171723062c4922e4046156f11f189a8c3c2a36330f588f1cc143e21730aa782e943c323e0b0f238f9cc3e360c2f04e38af742fea0b429f05c3004163a33f304a085c6c11361f1b064d8271c144e095b043d8309c1686081319a485fd42dc62bdd0f68821f4100a0c2e99f9c7854163a2d730aa182d0c110617f505068757457ba0c2f1d8987b643f760c7b0f8d85a6c13f60a27149085e6c2caa0c1304098547c2e121dc30fde87db42f9a17a117fa825442a2a2a85048e4b5ce138e1f1b0fdd8ec4c185e0c0d15ee485ce752635929f39c3004128e0b47064d8566c10f6099b1d898250278e730a3050f87854163a30b319388589c1936173b0ba3830342dc229b30aa782e64174a2b630eae85c8c17aa08830f1e4a6ce3a3a24350f4182a4412f20c310b0c8216411e61cf305ae82ecc18e6096b04c5821743ab208389859c791c2a8e1f1b0b4d8296c16761d0705138241c182617230fc68213410b231331499c7a0c12f131338528831d429ea16430fba4d8ce18022413051089d4c614622d319388289c2c4e1e270a9387c6c1936169b0acd87eec190e173b0ac38771c2bb616890f50876842c1208050e86830bc143e16e1109a8553c486a1e830ba1879d42aea0a4c9169c2c743c8e09470f8d8326c15b60a27061385a24102616090ede85b8a4ea708010f0a8747467261e4704a387c6c19360adb0513821ec184e168904098ec4c29e2160904d1830bc2dc60ce50b2c824f43d8a174b0fa582ecc3f66168b0bd9855ac2d02085d0eb085c64107133939c498553c75260a1f1ac9c7a0c2a8615c7064d85cec1776085904bc4ba4e2cb6173b05dd8924a7527172306418304c522a15429e49c296c16761dbb1249c5944486938938f0a82e94143e23130f8d87eec76262dad06174ec4e1802160504d08301246270c01056d8261c138e0a270b448550c168633490f50859d42fea097505268af743a1a) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x322692d7c30342dc21e150fbe87c144a353eaf86288996a5d5f3dd90eda8b1dc17693aaf9f54876ea555f097905fc85952455f08090be24f2be11e60af305d9859cc1816166b143c82472415f166d10124fcbe792e3d2e9797c7a0c141a17429397c326c160d3b2f8ac485bb44fce0b089197c5a443e913d2f9b3b8823c3d6a31cf1de78c21c7c5e342f05e84f8be100215890ea085a4416121f490bf9831cc14d62c2f8b7682472685f202f0bf9831cc14d60af5048e480be2b120b090e84826c42b521f489de7c200418160bb30479877cc10d6091d05848750415ea0bd098e7cbb3c1816324f18154bb3e499e151d0535859ac18e616730bf982bcc45712ccf8ac4830a42b2124cf8ac48c21c4d2e26171ac782ecc191e1d8f050d8de3c529e0bd10494856442ee61fb305f9831ac6e4d294f8ac48d93c2c520b091e9c8b85a6c9f15891b0787d242f52091c9927c302c17660b730479877cc10d6091d0ac48785416121629057a8d7e26f1f15890f0a85c144ef208310618824741252360e9ac7c20043c2a16811747854847ef1218f8e79829ac7db12e8f840085624711e168105f9854843f660bd10bb9824a42b21248f8a9085a02711f0801134b8a15c3a11208f8e8e87d74610e1e151ebb8903c2e0a08310618826446c1e151d048e89b6418160bb30ef987f2c7b6e09d49b07c562410d60a6b05d9831cc181617f30fa4856a43a11240f840089a5c7dee0bb306058bbdc2d020c8f0ec78c7dc17e617f30fd9831cc10560a6b04ea8e7de2a3a3e77048e4c7de16122f370e844fbde3be63bb6977bc20042b1234f705848742439e21e210fa4830a417a134f78ac482fcc2fe61fb3063985dcc10560a6b04ea8547410da1f490ac88554417a13d778400878542e821f0506184e5de3a3a0a1304618330c13c53e77843687eb47a4d36778eda82ed450ee3276953bc58a414e13277984389a5c60ae28d6963bc2004424e08311beb830c250ef08010e8e8323c3b1e0901054e8aadc536d3bb78fe5821ac13aa151d1edbc5c3416112db78fa887d226b6f09d50a7987ecc105529b7984382c243a1238b70f0a85c14712e3d1b141c4aade3be617f305d9831cc18160a1b05358bcaa716f0b090e848e25c17660c0b179bcecdc3f660c6b150b4ecde2b1217730415827543b621f490ac8856a417a139378f0a8d95c2e2a213786068c8dc5c6f1db3043982ecc18e6160b1adc4c8de100227d70bf987fcc18e616730e79878ac10620c310eda82ed46faf152119cb49f5e16121d0915dc873cc18e6162b186b4b75e138e15c70ee387c6c1936169b0b3d875ec3c4e15450bf18758c3b092ad78ec48584c192a0815060a87f2412a61e6d15a44a35e7eae30d78eda8b15c17693f578615858ac17660c730605829ac542d33578f238551c3e36169b04e385c9c5c021d4294abc59ec3ef608250612828942b09365786068f25c610e26970eda82ed460ae2c57840082c243a1208c1142bc2c842d0130578bf9831cc14d6091d040082bd4126a0bd119cbc5d042d0123978494854727b2f0b1d04e38571c3e360c9b0b3d8791c3af61d5d0ecc85a8c64f526978ed9821cc552f0bb306398582c4c2d3c978b158b2e418e60a6b048e4e25e3be61fcb0615821ac16120bb50a8e85c3468cd3b17858e8584c190616830eae8791c2a8e1f1b0b4d827ec2e4e2e0113e88254a5c2f212b048e4d85e6a2a1d5c930bc77cc10d62a179b9385472642f16bb0fdd832e42c092c178ec482ba43dd21fc89c0bc776c3fb61f1b0f4d876ec2b7637e7855c875e24fcf09b10fa44ef9e2b121e150f1c8262c2b160c730b398772c3fe60895051482c2243cf09c10f3c4fb9e774e0c009773c29a4166536e7858e82ff43aba2ae79e558231a65cf09b11173c7bc42d013ce78ec4875943f9216d104028781410f20c790f218ad9a5ecf1fc904a98798c13da0b3295b3c76243c6216d10fe4875942caa1df90f3c4e59e100225a70f0a4c59e13820b7890b3c2ecc12d53e6784c287e125ccf0beb060d82ecc12e61db306058202c78cf0b0919fd8742268cf080104608275270cf1ff50f1a876d260cf1d8b04b9824aa7f4f0c010be287f1417ca3ba7855085762574f08010f0a877cc2e16168b05848969e3c7216390fa08bc9a634f08010f0a8286c3c36151b05d9831cc12e61df30b8585a2c10e6090b0584874243c7216390fa08cfec5e4f0b05044c4dc9e4e72091c9393c5f0c17253b278f448dd944b013327860087f8462293d278ac48284c18160a1b1eb44e49e2bc629278ed982ecc17d521278ed9821cc5c4f0bb30639823cc10d6160b10ec4c89e10021d1d04aa85554533134278f238551c3e36169b04fd85f6c7f8f3f910b2a4bf1e3a4e08a70f8d8566c15b6083b11e3cfe4415113dc7860082c7413821ec10e9c833643eb21d5d0ec28ae025d8f22070fbd4db1e680e1e149363c582c3e913ac79b6d83002558f0c010f608570412993cc78e8e8286c428e1e1a9263c30043b123b4704a087b042b820a8912cc823246b593b4786008762419423aab0544820546b8135478600820446eb539478600827842fc2094090a3c2ecc18e6168b0eb58811c10b93a4785f689684168634470f1385a6c4f0d344785f68be1c3c8e1f1b0f8387832408f177d17fd4fe1e164a0c1297c3c584c164a234093c3c221c3c193b8784858ae1e100215890584874243b6217b11afd4961e144608989cc3c5f743ab929878a8e824742dda26f89f43c20c43ea20b511395854744df2091c9943c30042c260aa104508eaac140a0c1513cd832e2610f0af31515859cc47152f078fa487d442dda30c49d83c20042b12096b0eb585dac17660c7304b9823cc2c161e73041887d242aa216809b03cb11417a126078ac48302c4bf6298a9903c2e1c440f1f1b05134f01e13da1f8314824d01e174a1db89203c7d24172616651803c57941129200784ee824e27ff73d1b0b454bfee163209389bfdc7474163208450bae824e267f708010ac482ec42b6235fb8b40897ee39e2) (ReplayFast.packedGroup 6 0x86d0f8695784172637f9050d82ecc10d616ed3af0c2034123955e18ac48284ccec215e30fe9820cc3b4617d305d197b843e924ce1060557b86cdc21e390ec5825cc125615b4b370db3841272168b0ac582ecc2ce609f30e858322c16361ff33fb085d62d9c354e12670c2ecc185615b4aa70c785413e61d0b064582c6c2eb27761044a8772c18e617f33fb0c2c2417e25a61047c821a2eec31eb9192f55d8615061dd2b3b0c56243c2a0beb0ff58206c18360bb30639859cc12e609f306058742c19161e4b0ba582c6c7cee1cf30ee58562c10161f490f42824e43c720b090af2822543d7209b92d3082e8c2d8a15a90ee85698614261759293085f4c64bd52619bcf828cc17e21cf90434571862b121e1505098778c17d617eb0ff58206c18360bb30fd9831cc2ce6097306058286c3de609ab0e798772c2b16080b0446824e410da1fad0f0c87d24172622bf0af287424112a15a904dc87742eb4308010ac487474ed423bff0f1c8b7fc157a09110a88947042bc541a18f0a8284c17261de5063282252ed4308010ac487474142634bf042e878e412d6156b0eb582ecc3f660c7305f582a2c2c961e1b0af18778c2f860b93041985f4c174620ff0a88874443a0209f90bac57c863a3a179d0fce8325c2a6e1e9d107f51c8610021d1d0509931049442179d046182b0c192e1537044e87a7472ee34bf05f585fac3fd609390f1c82ecc3f660c730ed98302c2ee61f0b04d5873cc3b960a6b2a809b40410da16810ac8824843ba14a218400856243c2a1d1d05099970415020b310f98822c43c027ec105f585fac10360bb30fd9859cc12d60a1b058d87c2c169609ab0ac5878ac12721e3920e085a34151a09dd0fd68217411320b930b5e82af4117a0c450eda824542fda0a32b2e0c20042b126ec10488854442c027ec128e0c7fac18e62adea0e0c208c4b0d7ec18ef18208cb5016ec18e8e9ee0495820bb30b4582fac3c7215e3055e9780295830a130ed98302c1956096b050d99504a9821de32e2089c9aa98308010e8e85fac3fd6081b0fd9831cc2ce6177304d5873cc14d6158b0b0e824e43c7263410b4082d641242085d0411827743d1a2ccf0ee858d0610020a130fa083304191a1e8d048685f0c788165418400856243c2a1d1d0509821b43f5a1f4905c985794b88217eb0ff58206c3f660c730b398332c3b96158b044a824e43c721665058c909063a322c3f042e571062bc615a32f00531063c2a0a130ec78c1ec2d161e8b04c58562c17661fb30639859cc14360ccb0ee5829ac103615e30ef185f0c14467b00bdc0c20042b121e150e8e8284c12aa0b550b6f85404193a5a8105f585fac3fd6081b05d987ecc18e6167306058286c3e1609ab0ee58562c12720899051185a34111a16290bc287eb4e8015a818f0a8284c2bc61de30be18288ce1020899049c85a2c3d16098b05d987ecc18e60a1b06658772c14d67b00b840c78541426170b0f858222c17661fb306398286c2b960c6b05659ec06172608330fe9822542c3a086d0b3258c0613ba17190ada974062e421680b680c20043e820cc10b4655406100215890f0a85874151a088d04608226410e217850fa487ea411295e018ac4878543a3a0a130ef199004104617c30511821b410ba096b0eb582ecc18e608cb04e58582c3c362406ba00c7d24600e0b92b200c7474142615e30ef18208c2f86085d04b5875ac17660c7304358786c4132161c9dffc562c53fe16730be18206c3bc52dff8e8e878e4667e0abd1c934a7fe1426168b0ac582ecc2ce60a1b040d82e4c2b4615e2997fc24d43b6922ff8ec882b4412812cff8b908a46a69ff37c50f45493fe181a2eae9c7fc229c5ef128ff8ba887d2261ff0c0d1093483fe100215890f0a87474142634bf049c878e4123233bf05d98272c10d60beb1cbb8578c3bc6085d0be1855ac3ad6176b0fd9831cc12e60b0b0b058786c3ce60b930b40820cc3fa61d210490822542c3a08690a9487d22677f08010e8e8284c3ffe1db30a9585cac12d60aeb0b40821742e4209210f2c85c4c3b0608751ac048afe111a168d0436831c2697f1d1d0b458562c1766167304b58206c72ee085c9b9fc208c2a321de31bb7824e2667f323f040048cfe10021d1d0ef985a2c574e23df0e8482c241272085d0e9087d044c7f176b0b40825cc3ce5323f849c878e412322c3f85ac85a02687f1d1d0b8f85a7c4f8a09cb0ee58ff7e17660c7304b58262c3fd6085d1aef878e247bf1d1d05f58ae9c6bbf0abd0af14977e2b121d1d050985ab43d5a0c7f0abf8587410ba3adf90b3821aa55bf1cf30ee84cb7e10021d1d0ef482fa43bee0b0f06478763c196e084f0f07858e42d16098b0ac582ecc18e61673053587fcc10360b090ef1876c42f861f0d1e93858725cbf1e5f05af85b7c6b5e1dde952fcf7647a5d325f8ac48785418160a4b0fa487b942ea209f8942fc31cc10e5305f8ac48284c154a1db904a74de7e10021d1d0aaa82d5417de1e5f1d204f67e3c0e15070f8d87a6c138e1f27168a4c67e62d2161c90cfc55ec46361fc4974fc77cc3fe60bb30b39825ac2b1639fa914fc31443d513c9f8b09831442ada37ef04a94e27e3b121613040a830543f9209530f38831442ada1ea8958fcf8043ad5331f8eae876642d461e3c968fc25ac552e1d6a928fc2c742c263f911a138776c3fb6083b0f8d87a6c2b361dbb04e38329c2b7608a70aa1882bc12a61f8305c182ae43aba1d9904bc4dfbe657628ef064d87aec177637e691f7c234410613def8f0a877dc3e0a16e118fd4e7be11c2168094f7c5d142af61d7b05bd87c6c1936169b0b5d857ec2b8e17bb0b2a8550c12f20bf9055c4e3be2fca1fc89477c584c2bf615c70b2a854cc2a85376f96348562a4edf17c70acd85d6a56df1f7d0f0a87c14181a16e10400874747bb21db505da8555454de1de90660827746b6e2c769537c20043a3a25af049c881bc2e821e8b054e87ecc105609d49037c78543e0a0c0d0b70824e47bb2098b0eda82ed418e61cf3163b4d6be181a)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16350631857c42d897d2984009d72490e270290b0f950a43b6e1ff519fc9d0a4129e1e830ba18271c2b8e0bc70f8d8326c3d361ddb0b5d8749c14760bbb05fd8fe4418620a910ea082d043f0a0caf0f32859543af2389f055c5d0a612321db8aa14c20043a120b090bd885a043c420c0d04185c0a610027dc90456874b43b6e091f0e8482c2413e21eb10b4087d041762305f065787a0c3cca08a30ba18b75c7b2d7dc9a598959c41686677117bc5d7263b9a092d0be6830b43b6e091f0b0f82c949662567119a48b8ac5ef17ec98f0a832ccdbe208951f6e825aaad937d8923a459b261336210128b85eb263c2a0cb3044a8272c3b960bb30639825ac13161feb26f88e7ea999308010e8e824e43c726f490615858ac17660c7304b5873cc10ba0b590b4082d0418616f498400876d4176a17210b6a85a028e931ff536a45ed263a120b090e9087d042d0173498ac58762c2ce609730ff9824ac61ad6d49840090924d4920bb30ed99b92413161d8b0639825cc39e6092b041882ed43b6a1ed512475b92610021d1d049c878e413ba171923b88f5ac2d016a498e8e85a2c18565249849c82774176942498e8e9e1243b661e7305d9825cc1856176b2224d03c410b97849840097e24176608f30b459a3c41862093905a085a02bf1308010e8e825ac10ba5389049c878e416b2168105a0833048ee20c30a9c4c762c12e6092b1c335f6263b9a60090496876dc3c5a0c2d0ecf856cc164a1d1d058e8587c4efa2ed90be68247c181a3ee516848b29466923f9105138589c3e360c9b0b5d87eec2cf61e070e9382a9cc2127b092f8482ecc2a56096b043a82174127a1e350eae8220c2a8615831420820bc7176215aaf84c200416e608f30b45830c467f20b41049c5ec263c2a1d1d0ed985ecc10e61e7305d987ecc18e609730b458272c3e561d2b0bb5878e4112a0875042e822f4103a1e350b7a58426dc1209392d048fa742d156e09858c85464195e094f2578879943b0a3624ad04c20043ffe0939128d87a2c13161fb3063985dcc16961f6b0675827ac39e633f90f6a875043d221f850b818788c2bb9600986429bfc4129e0c1d30985bfc6100208850642820bc129e57d13818831cc2d161cf3062582ecc10625d710ed9977c63aa21680b6f8c93943a394df18e8e8d0fc3dba1de2b2f8d0dc43a3945f18ef9830ac61ad59f18ec482d8c3c12172d04098289c3c4e15270f8d85a6c2b361ddb0efd8576c7f220a890b2a879c471dd4af18ee685f34185a091f0b0f82d8c3c121d7104098289c2a4e1f1b0acd8776c2bb623c6b478c200411e6168b0418824843c7140f18abe8e19afee31e391833876d2dee35671259882d0c7e02677197158cf2a8ee31d1d0479873cc17660c7304b5858ac176a43718bbe855f410b95d71848c87a442b714d718f2c85a02eae31fc9050a8254acae30c010ec48b05c56f21531049888bfc3f9151718b8d82a6c3e36169b04e385c9c5ef14e719ef499cc42e715671a1388584acce3232f0b40519c62dda0a1cbd38c323c3b1e75d1183d529c6163a0b430ba1876f4730d42718f238551c3e36169b04e38289c2e4e647185a185d0c1826081306698c30290e31d1d0592878942a4a1db704b7832bc8b624db10ef982fcc3fe60bb30fd9859cc2e96096b05a58562c6ff646b1042e874f4167a0ac4a6d8c200416121d0905d888b9a8b631d1d0ed985ecc3ce60bb30fd9825cc2d161d4b0fa585dac6ff6085d0eac878e43a7a0ac4a358c20043c7209390aac874642d0172b18400821842ac21680a158c584c17da4b3105a185d0c67960a270b1387c6c19361e470e938561c148e2f791015859343da60b6caf98c2ddc164a308d178a5dcc677722a04ab98c5bc43a116731860082c742d321e99123c5acc62cb216f8a598c96844d4a2de919ab58cc6100215890488874442f716d318e8e8286c3c360bb3063985a2c3ad657d10f1c824e42ace09591362584c619ce27c52be8831cc3b956e31abe89c0c418e61ecb0ee58786c83417a3184008562417d60c1b05d9825cc3b660c0b040587d2416121d093a18c26c441f15431850982e4c14360bb30f7582fac12461de2b818c24e42a3208010e8e824e43c72091904ac87964dba157d184398262c3ad609390a8c95742d7a308010e8e824e43c7209190a8c875642ab26dd1931f821729ba31f8306025d7464faa1e14aae8c7474667e085ca2e8c20042b121e150e8e8284c3ffe0b0d23908dcfcbe424b510ef485fa410ce179705808cb7c60f615090b4587a2c1316158b05d987ecc18e6167304f98302c3a160a1b0425833ac3b960a6b040d8578c3bc617c305c98768c174608330fe982fc4112a091d043287d24160608690ae882ee296a308010ac487474cb220a81062493644f0a2665105d985b2c12d60a1b058d8217477fe1e39055e87564117a09590af187fac18e61dcb20d082bb4146566518f0a874741426168b04e582fac3c7208950af183194157a085d0eb5831cc3c360b930fe987fd4123978518e8e8284cf7220bb30b4582fac3c7215e30ef182af4106617c33bc8c217417261d6b06398786af7231d1d050985b2c12d6085d1dff878e43ab209590ef2830ccebc14d918e8e821ac7fbe0a6ab2c8c20043a3a0a133ad0825542aaa0b550f73854042e02099d2e3085f0c14466be12c8890244b922161d0435829ac17660c73050d87fac172608330af15724614260c3305c98286c2c360bb30fd985a2c17d61deb0f1c8578c118a1f6d0531502463c2a0a133e8885874b62215e30fe982e4c684a21dd050d56c463c2a0beb0ff582ecc18e63d270ee58ff12fa2315890f0a821ac3cd60bb304b98302c2f9679119fe287d22b22315890f0a8284c171277e1300882ecc19160a4b050d8f49c1726161d0635829ac3cd61fb30639825cc3de609ab0bf98262c3fd617cb0646824e43c7215e3044a831c42fa60ba30f5c874242eb215a904fc580462de61eab0435832342c3a320506385df862b121e15050987ea42bca200d0b0e5af861426) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1d1d0515824ac3f66097304158762cc08b200704ea501163a3a65f13524878e43b6a77858b5e82172af0b08010ac48785414260c0b04b58286ccbe22d790a8e82474cb0a1f490636854a417260c3330c259616100215890f0a8284c17121fa91e9387d4cc30b08953ae88772c9fb20938b742c200410d60a6b05d9831cc3b66096b04c5858accbe20bb53c82824e4850b0cc10b405f2161002711920429dba4ae72086b0535859ac17660c730b39876cc2c560af3263485a02810b51f904005fc1661fe7138af82c78646d8d6f058400823cc18560c310ba087ad28e0b0b1d0b1e830d2b60b0c850b67824643d220c3117e282ee2860b15890ed9821cc17660c7304798582c18623bd904185e4161002098b0b1599be2920b09c70ee387c6c2d361d270f13978162e5a3868b702d71e410014e0584008302c2c160bb3063985a2c185608730f1c974043b695205840087df4176a0cc1049c570162b120b0904d885ec43e920a6d2338510163c2a0ce53598560162b120c31041885a445b6d50058400878543a3a0a132f7c9e1e4110a0c853c7c87ff410060c0305018264c2d9e1d2f04688a104106209350479853cc17661fb30ed98c97c109616810b48821942f7149f984009c464a3f37be90b40821ccddf230feaf7cc5ff4f1f16ef986398c6aa9df3158919b48284aadf30801337cc76d42e421e38bd7cc20043a3a0c0b0b0582ecc18e6168b0615821cc3ad6168132f882ed43b6a0b350b909dda2f1f308012f3c95ce4d6f27f791f958302c9ef2160abfbcc200414361e1b27bcc2ecc18e60c2b0439875ac2d0265f1197f5ade6caf23f2b050d8786c17660c730615875accbe255793abcc7b5417695579a22487472caf31d1d06058582c17660c730615875accbe20bb51c3387b5410b95e7984008747410d60a6b05d9831cc3b66096b0b15997c4176a1db51c33824d484f3085d0f6a85a02b8f309350eda9fdc41856092105d985cac13e978798400878543a3a0a132d9c876cc2f660873053982ecc3f660c730b39823cc3f960c2b0f55821ac3e56160b0f0d85aac10620c3104a895ce461fe31b906598b5e410060c03058b828dc113e167f0f8e85bfc12ee7f39275c87ad42e8276b8a75cdbce42b1176b9865a856243b121f51046885bd47dd21f490e97827542eda1fed1f7c856fc10520c290b9682a343b863f87051387c6c3bb6093b1fc887f24181208150ab45fce62b121db5379cc2bd43ea228d9050e55ce62b120a130b5687ab414395b398400856243c2a0a132d1c9c4e4e23216813df485ab43d5a177f3b748287419660a6b26c8831cc13166e48b89cc20043c2a0a1304c985bfc19661f7d127f8f764c0721cf30eda8b3fc2d015a3984008747414261ee333f4828042a8271190ffe8200c18060a0304c982c5c146e089f0b3f85a742a261f1325ec980e6100267d906188946c39e64fd98660831cc2c560bb4b3ecc200416821741049c8c19c17694bd98400830042b121d890f0a82fb4dcb20831061882d042e8216910ea087a44187e16cf0f4187d4411a21f4913958302c1416160b05d987ecc18e61df30b45830ac3d560bab2734857cc15161f4b0ef58252c15560b09041c87ad42a2a0af504bb85d64146a1635050e82c9496523ef90adf829b43d0a172d058685a34170a1dc31fc38289c2c4e1e270a9387c6c1936169b0acd85c6c3bb60c8705c38591c3eb61dc70aed825047f22150d0aa185824151236690b66823c411921decb72cc56243c2a08f30a79873cc15e60bb30fd9831cc2ce609f306058322c14961e4b0ba585cac2bd615730a858212c2fe6098b0b1582f2c2cd60c3f344c854543a2a74290b6787a0cab32097705929ee642d222f06bdccc20042b125d990460832d42dea1fed0b76874a43e915d998f5a858d42b7e0c6322cc55666405e3b2f186251666100215890a8485cb4f5320a1d0b7682bd43e9215f104fc874a43f621f410f4299a66107216c50bac5ea662b121fed186287d443e921629043682b042e7e16190e8c8fb943f5e2ca50451875c43cca3f9114f75a266610e151d048e825dc2eda0b250600856243b121e150b7687db43e9215bf0414854a410da172d044a85cfc5db208e513be8fb9412822ca519a4822842c121fc91fc88289c2ad21f1b049d5c466f43276e932f8825ac3ad60bb30639821ac2c161e1b330ccb5e4431e151cbd0cc20042b120a13220c85ab43d5a0a1d0535859ac18e616730b1582bcc176a17410618510661002701923b885d041982251ab80cc20043c2a0c31127f82d042a2a1d1527f4dd744127177e984798d8ac795d67e9840094fa42d017be9bcf49f1a41766096b050d9e3a2a7d31d1d050992ba4edd279e904018300c50f608f305d985cacc9d179e98ac4997c412d61d6b1d8382ecc18e608f304358786c18622d7911cb5dba62b120a130b5687ab418fe0a1d1d6f997c295d37c6905d985cac12d60a1b0e8e8284cced278e904018300cc9d30b51049a827d2f1d308010e8e8b5e449fe3dd90e7991dc43b6a0c730b9082cd413167769842e82774147167698ac48284c3d5a09ad05a8824d43de973698ac48284c2e9217250f9282294194a0aa50b738755c2eae1df705f78747c2e3e1f1f0b4f87a7c10920a4905898324cb0d20c1ea734c200416e608f30615821ac67f208310618824742e825269857a87ad2c4d317730e798cfe2f8d308010479830ac98d308310a90876d2a8d308850642820bcdf52094eac34d5b24fd921d9f0ad9966a4110a0c85041794ea4129d6fa9840096ea42d025d710f488212c77020c30add4c79643aa20831141582be2a753080132f88303412d6176b05d9825cc11e61f8b0f39820c4bae25df0acd4c20043c2a1fff32f8855f42efa096b0ab5875ac2ed60bb30fd9831cc12e60b730479877cc2d161f8b0ea58272c185608eb0af982a2c3e961f2b0b75877ac3a561e73044a82c0c10ea7d290bfa820c4186233f905a8823443a820b410ba08760c10721759259482ad4103a16f4a594c2c243d6a) (ReplayFast.packedGroup 6 0x7af58f0a833942cb208953ae8878e4139642f590b3997c2f9eb096b0eb585dac17660c7304b9877cc2c161e731e33563d6e0620ba53ae8523d619ca16593ae8878e2c1eb160b18989d742feeb15890f0a8284cafa26d31063982e4c2c161dcb04f29e442d6eb08010e8e8562c3c561e39049c85af4198215b4b6bac562416123c6715c38a9dacaeb21f90f0a515d62b121e15050982e4c14da08330a9482252c2eb7b490400505d63a3a0a133bda85ccc2b6672750bce87e7411860a930a9b822743d3a5c14b93ac747414264c750ece82e74132608373f82531d65cbe787505eb82c3cdd0a5738bc3ac20043a3a5075048082a74e62950758400856243a3a49f90f0085e24a3694fb5855e878e2ef6b08010ac49165419020a810e9882cc42e621f310aa482e9c16ae17d7041b830dc2a6e1d370f0085e2418927b950ecb9f5143a3a5b3528dac7cdc3efa45d1305a936442a3a091d365a830ac3c56092b222282ecc2ce6097304b58286c10361d8b042e942d469316cb58e8e82ed43b6a09d50fe5820ac17661fb304b587a2c10ba50b58b5e878e2c16b1d1d3b6a831cc14d6151d29aa8778c103616730ac5878aca4915b358f7182c94ba6a4dd4b99ac5cb416c61e090ae69f4d6640e0812ae9ac7474cfaa49350a8e821ac14d60bb30639825ac2c564448a49ac284c3f5a663532f8825ac3ad60bb30639821ac3c363169048e598d63a3a7435042e9b0d4176616cb050d9a154123a0a6b0639858ac81e16c358b45830ac808974358f0a8284c12d61d6b05d9831cc16e608f30b458272c10d61e1b0618824e4123a0b930ac8826e447b167d58bbe82b54edaa477105da831cc1862092b0fb98564412e615190ec5824e29bab1d1d0f6b822b4aaaa171d05ae85df4d4920bb30ba5857ac143676d50639829ac2a3a46d5048e5db563a3a098b0b15949228dab0b1d05098584c2eda73550f098554c3ea640d50fb68575c18c63ee519a487574144e1f1b0e9387a9c12a629f9047287f942d8a1556a06ac2214190a1e57052b8af942a321557049c9ea543d1609570fd982d2c3f09735598b48284aa6ab1d1d050985b7416a60bb50536828ac3f6617aaaaaad1554bcaa151ca2aac21ac18d60a6b05d987ecc18e6096b0415858accbe27914af2ac7474a4aa085d04b582ecc11e61fcb0615821ac106209d5293482472a4ab1d1d0abe878d470ce7f710615822f4176616cb0a9585cac1436315b342ac7854142638670f1a82bb42c567f7105c9831cc12b21d590fa98772c3bca0894bdcac747416121df30ff982ecc2ce6096b0ac5878accbe209390f1c82ed43b6a09dd3bc25165610021d1d3b4a825542aaa1e5f05af85b7c832b1eb5061582ecc14362d791eec5da56b22a0b0f06478763cee297a95860087624115a08a30eb88bb6418260a270b138549c3e360c9b0acd8776c190e1d7b0ac38576c7f220a8904048782414121fc90e868250412ca341b0f265dc5660f6168b04c582ecc18e60c0b050d829accc3173158f0a8213c19661f7d22e88c1ec3d161d8b0fd9825cc1056092b3c8ac275417695915a88a87d0c3afe1cff24fc544563a3a0a1328028230c19860ac30b6182a4c2d261697059b8267c16fe0aff044e87a741226171325d28a97c98295c1585ff97594c8294c1585bb9cb949dca5fe4b20ac20043efa1de31a5f82fac10360bb30b39876cc3c5652050b4057f96100230ff0b4085624fbca1f4913958302c2a3a0bb3047987aac17560c313262829b2fbcb08010ac48b0bc10d60a6b0b3582ecc18e61673064585d2c13160af30618820c416820ba90ba8856a4cd314ee5ad728554410620af30b39859ac585d5ae58ac487d2416a23984b972c56241712796504008562461fe16811eec983942a3a086d0494830c429e61fb3041582754126a1eb4b072c562418d60a6b0b3587ecc18e616730f8582d2c131679050579830c456d61e290614826443fb20c4517dd5759610021f7d0ef18d2fc3c72081b0b908e6e2f2cb08010500855043c7e4e6505ff87df43bc634bf040d8b9a4a4094e658600856243c2a0b250b4889cac1862151d0a7982bcc10da16290a9487ecc2ce60cbf0ab98212c169617ab067582f2c115a0c451ea2822545db25f3105378573c11ca09410650879943ae20c850f418d09c4a3e3459054452e963c2a0cb30a8a82ffc2b1257c505bb82c94b64a44a505c493a94176608f30fe5830ac3d56086b0418830c412526cc5050e82754a4d14ea5840087ffc3b661d7304f985d2c2a56172b0ad582bac2d02087527e282d44126a35810ec187964158a1df10f9051296100215892f9282ecc3b660c0b0b4087d2416a216ed1ae257c962b120b7304798cfe4106208730fa8831cc4d8d5b258400828042a82592505d9823cc3d560bab04359bc1410620c31057a85a44c98a0a6d050e564962b121fff04f98302c3a16174b0a9585cac2b560aeb043a93f142f7e172d3e1287d242dda1f510afa821a43b060bf10b2c82b12f84b0c010ac487624171208290af885b1413de0b630f048204c144e37ab0f8d85c6c3bb609410fe482a84ef894fc58b1a95312ef8b17e5252255f165c6e75c5336282ecc181658050a79873cc15e61fb30639859cc2f5617f30b3597012eb8b08010b4094b1416a2093505d9820c44c0e14f30e7987ecc18e6082b04d5858ac958a09d50f5a55b162c520a6cb362c200411e61df306188750416114ac58436876c4151952c58400823cc3be608310f1087422d98b15890494830a4151954c58fb687532c98b08010b6a875042d1958c5b7429f114fa8a151d048e8fae4ae8a578505d985a2c808a2b1f130b55d1610027af90b408985c4e720bb30ff9825ac2ce665f10ac595be2fa8b1e150a8a874545af275d1050d8786c17660c730615875ac808949458ed9821cc17660c7304358786c2a3a4ef9048e5391614360a6b2b22c5474123a15890509823b419da3938a522cdd6452ad72458609859342c4e0c9b0ac35f1163b661e7305d9825cc2d160c2b0bb590112888b))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f66aeeec57d4660a08e5156b94c32abbb15030f418799c2a320bb8aceec284c2c26158304fa857d4146a0aed05c98554c12a61f831b658782447d566dd8f0a87474163a0be70f8287f4411e614f30e7982ecc3f660c73052585cac12d6084b04158262c2c5665f1372e824b42f9a17a7060b96eb47dca3349051387c6c3e8e795d04da828d43c6a085d05ae875742ac64d5d0ac185e0c2bea23eb0bb69ccd29abb1543053e87a0c14b2758d0f335e5763a3a09d5045a8277419ba09f505dc8560c3cce1e830aa15b976edaa5578a72eccc9cb8ba0c0115b089a946c1a15430513952b43e361d2710d58266455960940ae2ec3004163a161335ce906743e361e471b068589c124e0c9b0f4d85cec2b0e0ac7055d85ce49ce2083d04c1831643a461ed30be08208412996b9d8b0982fb47996168304098d8343c8e15470f8d85a6c197609fb0f8385f6c2e4e173904a9859e43c661655160b87832833b0a272ad68748c18256e9d84e885f64ed3b1e15047487c142dc26eed3d8e82ab43c2e17d70b878747c12be167f05bf96274181a41750be6826fcb75a7bad0ba156276159e0c0d20ba85f34137e5bad0ba182d0c2a06506d0f8d8289c182608a3250e85ebaf63b79ad0ec48584c181a581d0b9285a94134a15a5057382fdc3fde0b1f044f8267c2d92417534d685f34422a36250a8f96eb42e860b430a818c28c943a154f0f41968745d263f231e4956876180216c110f3528763c2a608d05d28786418e61cf30bc58312c3b961e1b04188db1c5af22c25045c56076100215890f0a9bdc4ace27dc9259885d0c168615030ac18c9c4144e1f1b0e9389a04f95a0a0f34f6824442a221d110f338559c2fa208f30a7982ecc3f660a4b0425827e4122a6330b4f6c30fc3c7e174f0b17987b611a208313f76c73cc18e6608cb776d25b4181a79ad337655bb62a12277cb376c20042b124f6d0f80822041222151105738545c192e16010fc485f44dee24b310a798799c2e860b430fd98540c67961ef304258fe94590217a70538824b4f7294f6db9b4905d4125a5b6d05db9f72410ed5b6d8ec48584c4efa16a50f52826942b4a0bf70ff782c7c113e099f0b64827243f260c53108a8d8944915496d85568785c2fae170f0e8f8257c2cfe0b7f06069f2142f9a09bf2dd685d0c168615033dd682b3ca0da1f1b05138304c102608a305b185ebc19de1e19109a9823418e6178b0625822e46d8d506d858e82e1c3c8e33490b138326c2b0e4bad058e85f743fba3d8abdd6c7a0c107d5bad84e3902b43b8d4bad8eae876f4177a2324b1d6c23cc39e60bb30639876cc12d6098b2796556b6163a0cbb06638ba2af35b0b573ee485b5ad35b5ead0ff782c7c176e0c0d04969fab662723f2eaf56dbdc4ace27dc9259885d0c168633cb051387c6c3a4e268104068872cf95a1fdf3a565f2b610021d1d0aaa875547fa174adb856821daa95b0b1d193887574124e17bd0f4d82aec167170ad84968dcac54bd60ad849682eda815b1f1b0b4d8791c3c4e3348a796c20043a3a65f11023824e484821e38ad96c88642c256b2d86069f212965b1d890b09856b4175a17af04519c912ba5b0c0d2c625b4b6644a0944a696c228c182632250ea2594b610020b09197387422b25b159b0e7d5a4b63ad61feb36f88778aa25b462d05f58206c18360bb30b39825cc3b66158b04059bc328c5b1d1d0ef18578c3b861edd06118268c12722e9f0f7b9d53416121d090afb87ac429e20a2510cf87512b05b231b0abd5a0b612c239eea416c74741426096b050d9fd32805b0b9517008eabc12f16fcd8f4a8b8047d760c04abe6c25ac1766233ea3e6c3004178a17c50ed085762979b09710f545cf362b120b0915c395b12879b51711993917343e36155b04e3995c45f362f78a2e6c776c3a4e657113b78bde2939b09c10fcc5c7363a3a0a130b8e8568c17265431050d8786c2a360bb30639825cc3be608731dc35ab363a3a0a1306058582c12160bb30639825cc17d61d6b0a8d8578c3bc644cd8fe190332f19b0a833f46563362aca0b230aa252336183660cd04b98202ac19b57313d185033618467f4d85c98568c10b96f4d8e8e875f43cfa085caba6c76242c261d3304b485852b69b1e470aa382d1c3e36169b0acd8556c2fb6099b1993995c29a9b1fbb0b025d5361426168b0ac582ecc2ce60a1b040d8778c2bc60ba30fd182e4c178634beaf26ddc342c256e4d8e8e8284c3bc615e3061187f0c17461fa33bc85a93610021d1d0af48319c3f2e17f7060787c3c2d1e178f27c65d13610021589059887cc414ae09570f0c824e462aa1f84a826c747414261ffd05019c6342d9d6f8d855e821729f1b356906058582c3c160bb30639859cc2d160c2b0439875accbe209390f1c91a3410ba6b75161f5d6362a320a38aac6c27042e89658d9c77859528b1b08010ed98292c2d021e590f7c5c6363f5e382b2f828d3fc12717e8d8ab2882babd1b1d1d2be896a348d1a085d35ba822628d1b0801318087472b51b08011e6387464587d728d8f0a82e943c32089505099923414da77f50ba9822e4be09648d8ac48785414260c6d049482e4c2b7209e5045c582363ad665f12be85fc363be6168b3786c78e4c2ea0938bb86c7acc15660952b386c59542a8a15c50ec256c36163a1d5d1573877f2e61b161905bc54c3613f21566b186ccd6c3c75430d84b182ccafa1b15890f0a8284c3ffe1e1905d2884d4efea0b89330685df4cbe2096b05b582ecc2ce61d4b0475940342a960b030ea98ef72cc1b1589050995f44e0627f75063985a2c3d16303d062582ecc3f661d530fdc8792c16960c291f33510363b121ddb0b3d87dec3f9215851157540363c2a168b0fc58272c10725f050fbc82252efeb15890f0a92fd4cbe257d13818831ccc1e94bf58ac48785412d61d6b05d9831cc1396160b1498537d63c2a0a13063282e4c3c366d312cfac31cc3ad665f0a4fac3144453e223b05bc859c48e097ef58ec48584c17da16a90ae9875b2adeb08bb047d8fb9c3b89) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa3b0b9d82eec3af60afb05838561c2e8e0aa70efd8221c2bb60ab9063a9544ce2861e0f0a86878bc3e0a08d10418823cc39e60bb30639825ac131665f13989967c42ede16590f1c5cc4e3b121613064a825942aca78230fe48254c18123668aa89c7624163a161305f696b8cdd3a1e0d29f19ff8c192a4c130aa1880acb826363504a98210c2cda17650ab182ef4558e1fc905288302429ea09cd0ac682a22b8270c0104e082e6298270b1d0b0996cb413a609750441859d412e209530eae82a24149a174d14fc5ff8e3b1216130b2a92f8c12a61533050a8550c3f9209750eba92f3297c7166d0e9195d82a7c70b1d0b0987a0c2a8679e30b2a825e4b43a1533042c83174108579e38ec482c742c260b650eb28254c3f921e63049982e0c6c6a0c090eae829e42c7a1ecd17ad82a22b5c71e150f07878bc2b5e1f05046898eb410617ce38e9382c9c3e360c9b056d8289c3d8e326b06098204c728e4a710ab18798c52423f24a071c30043c2a0b1d05f69298c3a4e0b270f9387c6c19361e9b056d876ec13f61d070f838311c144e087b0a838c9ac1826081319a48e51cf2864a710ab18783c3c1a29210eae87c142a860a3d0f91830f4ab462aaf064a9fbd444760c790b608bb6a94c71d890f0a82fb470d20a270b138789c758a1f1b064d85a6c728e79430f2d85aec3f76167b0f0387a9c1476173b05dd875ec3ff60b070ba382a9c3bf6088734518783c3e0a65a32ad18fc04b4461e0d064a820543d061fc91e4f927d2ab474ea30fa75968e2c2659a3064a9d08ab3471d890b0985954b3e20c1530d1c20543b0a09530fe49ba8e3ce258cca751c2c742b5e1e19250e982342a060c730aa1873cc2c16178b06258772c3f561e1b0bc1830c4b00a2d790eae9ca3413220b5d1e755a28e17da6e9d209187834197257c2a051c785418ee0cb70bdb9ba74b75a334905138589c3c4e1f1b064d85a6c3cb616bb0fdd8781c3a4e1ea70fad85cec17760b070ac385d1c154e1dfb044387c14a04571238ec4828543fca2c7aa091c76242c265a23064a83054102a09530fe48748c2d0634c4ad11c76242c2616550eb282d943f923c0704a95f08e2c2608a3321185954e84778230ab28a9aac8471d89064a8e9eaf0471d890b098595412ca156517b35408e17da09d10f0696b0c197216b72be1987b43d6d57c3860082c742c2665c30b21880acbe8617830fc18757412a60bd50ab2859b43c7a223b0ee082e62cb870b1d0b098550c11060a830eae8254c2ac60c1505998c85c762609ed0f6853b0e3a3a0b1d0ac182e0c50826d7d0eae56b0e18021d89058e8584c2d721e830aa18560c40566f430eca97d0c157209790ebc855d43cea1dc10b948774c129a09530fb882e0c663d5f4391ad82c72de87161323a187adc55ae1f83183251d0e11a208310479873cc17660c730ed982e2c1496096b04c587ce49e5a09f904db823943cca1654bca1c20043a3a15550eaa8a2a2e28708a31add875c4f52a0c951bf55790e3b661e7305d9825cc2d16176b32f8878e2f487152b0e9582ecc18e6168b04399890e3ad64f2ca121c5c6c15362ed90f8d85a6c2a7e0a270b938e1a2888715fd35fe830042c260bed2201831dc196e17b7374e8bb64b75a3ee519a48b294144e16270f138249c3e360c9b0b4d87a6c3cb616bb0fdd859ec3c0e1d270f53875ec15f60b070ba382a9c3bf60887055d831d4c8061e0d3381823443d6e62833a41875d42aea16c10aa18ab5c1282202b0fc18bf6c46996283860082c7416721739066c8236446f1748386009220c2a8632870f418a3ec7b8e0940a441c584c2c861f83156b8254c6bb6166d111d5bc0e100215890ed98302ccce167038400856243b120a130b0998ff415226a030418823cc17661db30605854ac2e560a1b043a9d5f42eda16ed057687d24172608290b48826442aa61fc90b4085adc12a60a210f41828546c6a29f912805a80e3c2a16130b82874142d6e1eb70f418efe455ae35db0aa1962f429e96403ae3e9397288070b1d3bfe9d7f413d20a111d628926c16721739184a8304c1026087d17fc5dff6ace22ca524828fe4416862ee92b7e5aff62a7e0a77176c8d51c4ef963fdbafe831dc196e0bd1357e8f9a411e575fda8fe8551c168e169b0acd85f6c13363f911aa38c252a3fb2ca524828fe44adfa171b177487c6c52421542ab7ecd51c64d63ac5056d8faa4bc096afd8ac4876243a3a0b1d05098584cb75a2ed91f728b29466920a270f8d8749c3d4e0bd1047982ecc3b660c0b0a9585cac12d608753abe85db42dda0aed0fa482e4c105215530fe48254c142a330514fc8560c3aba09f536bec2d743c6a085cbabec200418020b1d0afa87bd42b060a35049a8550c40c2168104418550448f15e7d9aa38fe4466f94e7d8400856243e0208810f08824442a221d11058882d2413ce1517213ec58043f124c7cae3ec5834b69a43cca63ec7854977a0c2d323ec7c1488fb607d05e85e1f6176a0ad52abc5a1f61426151d048e87eb462d1607d8e8e823cc39e6477105d9831cc15aa096b04c5858ac10ba65f1285a876d2977b1fe724de877343a5a0c1712159f5143eda1635048e8e6043de965bd850d8786c17660c730eb59b0d2937b0b1d336e859f415fa08fd0eae8791c128e15470ea387c6c1936169b0f4d827ec3a0e0ca7047d85e1c134e17db048385c9c12f674bca65ece51c61b174bd85f38785418ea713d0f829a2f2b17b166d15355a2f6c17a0a1b05d9823cc17a160bd96bc92cf43c860c433d9e854742f5a1775066a91dc417a17b3d85359155418e676d4a59ecd81c142616130a8e824743eda0aed060b82e4c660a15530fa98254c182a1fe50ab39ebd43ecd713d8f0a87474125a17cd0bd38305c7f221f050fe8823cc29e61cf3057982ecc3f660c730b398292c2e56096b05758286c1096082b0bd58262c2c56166b16bc96774e07a604504da5c0f63a3a0a130b0987ffc3c6a085d2aee9777439ea1e1d053685d4c3ea61e130aa998cc43b0609530f338c20477ca) (ReplayFast.packedGroup 6 0x74eb3675c23bc19ca426aba75c2d8c3c124b6b05138589c3c4e15271bd587c6c1936169b0acd85c6c3bb6167b0fbd8321c2b0e1dfb0aed8fe442f8a638b0ac252dae163a1fe3040985c8c11fa1d5d04a38c364193608bb047d8fb9c1049456b858e823942d2a426b047785f9416c61e093335964ac3fc608130b9385c8c11fa3616b335c7624144e15270f8d8566c3bb615db0fe4825c41511426b8b2c878e4bc86168b04c58762c17660c7304b9827cc17160a4b0ba5857ac39e6092b040087474186208310ea885a042be21e910ba087b143e7209b5063187cf4d66153ab858e9110ce566167d057e823f43aba1e4704a38551c3a8e0b470f8d8326c2d361e9b0acd8296c15b60c3b059d876ec2af609fb0e8387c1c130e0c4706638271c3f8e0a270653854ec1176087b047d87bec2f0e09a70bed826ec120e172704bd87a1c133665732425829dc196e17b7121598f2c15721eb7351582394b25615b70b2c878e42d1675d105d98792c2e96652b04db87a1411460ac504d187f8aca571e150fd285e94c255592b8b0987f9416c609530e9187f8ac25715890509856dc8e96168b05d98302c14361f4905c9826a417a61614b515dc0ac2b0a09b73e15856dc426a5c2abe15c2d8c8f995c2b8ac48785419ca165923a59442c2d1617a505d98302c51fe2814b815c76242c2608a30ff18798c16c609530ec29e3342aca58cd04a28595416521771160b859447bca1f98b1e5c5de418021d890b099eb2c11467c230ff1876543cc60b6304a987614b19a0945059485dc42c321fc904a0824e44a3609a9051085a2c17666f02bd65c7854142616130ac2826dcb49641230b4a876548a9615b723a585a2c13160bb306398286c14d62d792ba59d7443f4a17a505c98f49c17a61e1d04a985eb45855574b8f0a82b948695474b8e8e91ac43c72204725a5c79cc3ab209730bb5821728697168b04c582ecc18e61cf30418830c416a26f02a2a5c200418020b6305e285f1414b216d90a78878e4bc8609410b4585504176616810eb9824d416a21f20ad25c56243c2a16b705d295f443c320c73049c873cc2c16178b06259d744117215b93c25c264410620ba90fa45212e7f2230d9265e90bcc15724e0b0ed283254c7161585121587854a716150f0e7b9e9c4a8e60ce504fb54e2ece16458ab1c5c300411461d711add82a243a1a0ca10f26857041281458b8ac29062c3a9e0a2f052f85abca8e621350eb75062e3c2a7a8b0ed785f3c2c9e54733818822bc19ca75d0bd45c78541426708b13f5824bc149e0939128d951ccda624a1d0b459d7443d2209910fe782ecc5ad616e50e8182e4ae1171e1528858545419ca1ee53b858233ca8e61e4ebb85c7864cc1a77f4b385c76243c2a16130f3282d943aca158504a987f248a160a5f0497876bca2160ce50fb782024ade9450b8f31827b418121fe30544876343d99510b840089a2ceba209390f1c874649ae14e0b8b2a8239483e666f312159082ce3e55a0b847982bcc17661673050d82f2c5ba9420b8f0a9902c90161d4f15f585abc174a4fe8b205c20043a3a0be9047b880d42ded480b8ec48584c17da6bf30fe4825c4151246b30f04825b43cda161504c1854cc3c1a1d42b5f9c30043b121613050a8302412d2166904a982a243a464be30ab8825042d4236c90a81826bc943a174eb8f9c543c14be6ef30497507ce11461d71338687f8adde71e150ed799bccb1ea08ceb379c3004b43a0941042c8328412f20a890f41825c4792542f38ec48584cb1e61655060a8205412a61fc904b69e3ce12e246b2ac79c30043b121613064a8bf6c12821ec10ae082a24e6e61d0d0f268293417c60ad313e58254c3f921f8317735cdce3b1216132091830243c120cb90fe4877642eca5573a6e88254acae70c010f0a8217c3c1e0c770a9f854347f22326b0f82991cc3b4a0c9539899fbd42b0a15af2e399688c5fb61f4f04a0928742d8215c10a81888ec2fbd5c738f0a878bca8e648f50bb7551ce3c1256f4b239c30042c261655047298eccf76609410f608270415120c090f04858543b0a17930f31879143d461fe2bdd9c30042c1216a10b668273416c6574cb1d9c76242c260c15040a82f9412a61fc90ec285dbcdd460c010ec4856bcb5661f4f1d8b9dacc151246b3065082aa462ce0940bb59c76242ce208a9115551ace180226bb0f5456ace3c2a0ba53ae89af42e56708010ec4878542c260bed38198791c128e154705a3959c43e360c9b0b4d8566c15b60c3b0edd827ec2ff61d070f838271c3f8e0a270f6385f6c120e172704cd8304c10265233042f8783c18ee153f1fc88c1ac2ac61e6319358a06c3d4639470ad785b4c19a60ad30b2a8550c3e0a08e5042185de4102a1fc90f06820a493ea44a50fa7828043d22305b0618548ce3c2a3ee515b08cf2c1146150f053b8297c2a061daf265e87c14943a08cf0f418e91ae0671e1521219f64c2a7e150f053b8297cdd3a3459135289df4728e1f0521e98fe44191208890eed8bf1c78b143d385f69314c3b4a0c953ea98c624144e16270f1387c6c1936169b0b5d87eec190e0afb0ac38291c3bf608870e869cb4c11461d7104b2855942c9a1e4d053a82db2e5a70c0105f6876bcf48650d317ed825043d8215c10f268293440561d2313e582db42a861e830fb25434e125e775304679823418e61e1b16bc9f432eea7161305f682d9412a61e0d046887a0c106208750aa1823cc42ce4ec2bea9c749c164e172704538a1343e360c9b0b4d8566c3ede098706238289c10f60c270b43820ec1826081319388c0343a1a08a30aa185b8c3b5e1503049e92874798e08cf16bc87a0cf5ea24c704975314e17da6f930e9387c6c3e0e0a2706098c9c4114615430ed78540c943a08cf0f4187832df270bed18c48289c2c4e1e270f8d8326c2d361ddb051d82a9c3bf6088721c9dff8c3c197d938f0a8b29481463f9124829038cf9c6386905138589c3c4e15271d6287c6c1936169b0acd8e51cf28616bb0b3d8781c190e0b870b6387a9c2cb6))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5ec7062d5671e19ce7368b4e3c573c860a172eb8e3d431ccdf652c73963831cc8a755ec78f8d87a6c3c8e092719a455b1e110a0c852363c747414261ffd04018280cea8d72c78b058a762a58f0beb1aec87faa858f6df122e85f31e7d0e08f3057982ecc2ce6166b1cfb5931e3a3a1d9d20635e31e10021d1d0b4082174de9a7578a863c25ac5c4e1d6aa063c747414261fff0ace82e742ffa080306018280c162e0a370b478227c3ebe167f047f873fca5f6660704bb85f64f48d75478b679051c3a5d65478ac4830c4d28e2bd8aca3d601470f569478400820c4186215510f4885a02828f1e152182908ec11e614f305d987ecc64be084b1c625e91e3c2a1f0520ba859f49c0e5c9b047e856cc164a1e4704a38551c3a8e1f1b064d85a6c3d361dbb0abd827ec1176087b04d385f6c1376172704bd8fe44e70e30ff127f873cc18e65b878400980e4f20a1680b9c3c76243c2a16130a8a87454c0724e052a4383254ad0e16cf065c94134dc0e156504b2874bc12a61fc90fc18581476264dd10f3490c343bb15687840090a1c3a5e5a230adf9b8142c6a16810eda8d1a43b654287840096ea42d021db305d9823cc47dd548784008d09cd20e57070e9782ae4b75216810ed982ecc11e6168b0618824e4152216190f3c55c1e100215890ec482054762e1fc9041487d24ca0e16810ed982ecc11e6168b0618824e41522730cb283de4142aa20c730e79820c2d20f1d890b0985b3ca09a6e070e978305417ca61a2b703d0c14df514e078f0a85bfc19667f04b303c20043a3a0a130fff8241418aa7ffb0ece82e743ffa080305018264c2b2608ff0442832143a5e16cf218296c14847616810479875441766458cbffdddfec2bd217f706079f212eff77afb35fd8284c3b260b0f0f2f9f212d7f715890509937ec3e4a08a50552877dc17de7c452a34537eef3f675fb84008747412aa155520ca5e7ee3c2a6ebb30fd854543a2a7a713ea2587ee10021d1d3e42877a417d276950b3e828e4cdf7168b1aec8262af5f71fff04c78327c19be7c84b97dcbb646a8d52fb8fff85424c9f60c9f066f879fc11fe7eacba7dc302c14363f2ab27dd83ec2bd217f7060787c3c2d1e727ab87dc584c3a5a3810b07dda5ec161e1e5f2b9c821ac14d60bb30639876cc2fe6162b3b748c35ad6f708010e8e9e5ecaaf60bb50eda831cc2a6a1d350439875ac84f1557b8b05829ac3c365644bcbdc30ac9c76162ab4bdc20043a3a5c7b04aa8555417de0b5f0f5a830acd176162abb3dc25ac3ad60bb30639821ac3c36687cb53dc21cc7c024944b93ddceec3c2a58c50b8a8b47ccbe15c7b8f0a9aeec3bee17ef0b8f8f7bc2e2a7c4539b4859f4cd75487b84009beec176a096b0b6a82eccf8d21680b7ddc20043a3a0bb50eda85b5415aa1681059a82172d77769bb0b998fcbae7775dbb134b8a35c8be268bb0bf9576ee3c2a15150f0a87ccc11661d150b8a972eaf37749cd0600566ee2da21fc8b4ddd86ec3c2a6ebb0f829ded2c377167d1c9b8323c48567714b75dc7854101e1f5f0f829f212cd77080139a4824e43c7261750ff9859cc3c561db505da85c8485095cbb850982e4c4d160a1b05d9917c2c9771d270f5382a9c3bf64122b45dc2ecc18e60c0b050d984eac1771f610f3085a02fe7715890ea4939f2de771e7b0a7d8cc6aee77090b2b9dc742482760b08a39dcb2ace5617b3b8ed9821cc17660c7304358582c3c36663aa19dc2dc43d517d3b85f687832ba770b47186c8566c13363546aa9dc2d8414c21680a29dc7474dbe239fb34968578c3c72513b8f6e9be32c2770a6b1f95504ee100215892b989d0c43e914e3b85d9831cc18164e44b31dcb5e4ac89463b8e8e824e43c7246b1058c92d2ae4773ee519a4548ee7a4e3adab11dd682c3c29423b8400830c410621e912ef8530ee684e703b18c48749c114e1f1b0acd827ec10763fc6b81dc289c3c4e1f1b0b4d8776c3bf63fc6b7edc5a547f223427165255f6e15b615db0f8d8566c3c8e1d270a938e1a2e7b708010b2c87544577543db860087b0413820a890f22878243b0955db8eb882594fdb65c9b0f238551c3e36169b056d827ec2fb635babf6dc76247dca34591652885a4151156db9a139726c66922ca50f138fe444eb54adb860087624185a092d0be69a26c2e221f1104488299c2bce091704c085e04102e1fa7050b9da6c2fb2725b057e9726c3c8e09470aa38751c3e360c9b0b4d87a6c3f360adb059d876ec2af609fb05138329c1176087b047d85c9c12f67a5b36cd8765413d216113f2d8228c3ae215451d2d87612fcb717670ac28f59412ce3d3504739996e16c61e090be25e96e11ca0c950b4a907ccd735725b9f728cd244efa345905138589c3c4e09270f8d8326c2d361e9b0f9d87eec2cf61f7b0b9d82eec3bf60c5b0b08827a4db3608e5064a9ae6c3ae236250544827143b096b9b8f0a85d9c486a0967304682e9418e61dcb16455b66e2caa1da522cd8239ce3363b34a2cdc2d8c3c1217c50544859142b09719b8f0a83394f5ea16593ae88b5e43c7259f50f0d5da6e3c2a150505828759c12ce239b2e4d8cd24144e6c9b0f8d830543f064d4cae4dcdf6416396c9b8b098289c2c4e1f1b064d8749c17763de504a95a26e2b121e15050994eac2d5a1ead05878797c2c921d130449859dc3a7e1ebf0f8294c6ab63715fd1f728bb64594a5e7ca98dc5f6413a25d1b33f55f46e2fca666aae8dc2c7484360afd047e875743c8e09470aa38751c168e30d90f8d8326c2d361e9b0acd82b6c187609fb04c38329c1176087b04d385f6c137617270f438266c7f2242f2a10dcfb946692490516528289c2c4e1e271fc887c6c1936169b0f2d85aec3f761e070e9387a9c2e760b070ba382a9c3bf60887345159fae10021e150a9790bac2cfa177d32f88fb946692096b0bb58d164594a0a270b138789c176609731fc887c6c1936169b04798752c10d61eeb0f39859ec3af61dfb0618820c43c3a162338a1875443a2a0baf0b40874643a820a44a175c78548ad6) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1ddb05ed85f6c3fb6083b0f8d8326c2d361e9b0acd855ec194e095b043d82a6c3cf615470add8229cf19a1ed104a08761412a615412f87879143a8a1da5064a879942d467af5065c875743e5e0b830b0257c3e2c321599049c8946c179e574b04c891292f61f0b1d0b099b7dc2d2a1d951fc88d09c3bb60bdb0bed820ec3e360c9b0b4d8566c3f360adb059d855ec194e087b047d82a6c3cf608a73907879bc2b0a6ba7371b82f3c3bde1e830be28238c3ec632c4b907c30042b1216130eb89e3342d12095327fb876143ec60825052c82a84bc861e3904a087a2c1316434b0aa087ecc18e60b89313453fde18020b1d0f22855142c3209c1051e8946c3f3216110eae82a443d060b831d558e05adbef1d890b09973dc3ae20a8917e382b6c2db61edb0f8d8326c2d361ddb0b3d82e1c14760aa70efd8771c9ece78cd04a982f4cf2ce1655050a854cc3f9215430f36875d43d515cf7860082c742c261e6f35d382f3c3d066e370ef79e5dc3bb60bdb0bed820ec5e4a1f1b064d85a6c2b361f9b056d827ec194e08fb0f3d8551c114e0a891af2856142ae209530b0882d942cda0aa10ee987f14194621e4bcbbc30043b1216132c3b832543aca0b650fe49b1dc2ae242770f8d87e6c15b628050b088228415426f3b0b4d874ec2e4e3cc904a9509de2c261d27135591032d8ef161305448bf1c15b609530f8d87d8c881958778ec493edc151216db0f6d8326c2d360a3b0efd8fabccb194fb786008762412e215710fe485f942caa09fb0efd87c6c2d36171b1d8d87b6c12820aa11402536de124a162532d39a6dacb6f65a724db824942c4a69b7af1b879ba936f0c010ec48584ceb2e1e6f35d39295c179e3f910f41924dc2e863d9f33648271c2b8e1dc7063a98cdc3e360c9b0b4d824ec3a4e0b07055387b6c500a0a8904b8855c43f92094104508f32412a60b650b368774c109a1774a79bc200412d61d6b0bb582ecc18e6097304798582c3ce65337aca3820c2c66f0c010ec48582418121e0904a087f243bde154104149c19c760e65f1231d524de2cfa6ba705e787a0c9c6e1e092f1bc77bcdc6f706723a5538de18021d89058e8584cd6ae09710ab887f24d3ae1f1b0fcd82b6c3b7609fb0e838271c500a1d430b0887af42d4208a11b7382f7417aa55d7064a82d94dbae0953059385c9c3e4e0c9b0b4d87a6c10f608fb0bc387b1c184e1e7b0add8541c10861585063a8ab6adbaf36cb1e6496e9c3f0d55d78b2a8aabc2fca1f2f2e15877bad3af0c010b0985c6c12761fbb0b3d87dec3c0e0b870f238749c12821585063a9a35c500a08a105508f32412a60b650b369535c3e5e5c2b0ef785f943b8954d7840a8d76c2caa17751397857ead1af0b1d0b0985b6c3db60c9b0b4d82c1c3b8e1d430f5e8db9c17aa17750b36826346cd20952b5abc30043b120b1d0b0982a245f8e0adb0b6d87b6c3e360c9b0b4d85c6c12761e0705c382c1c3b8e0c750ea187af46dce0bd5047a85dd418a208510b3687f24128209531e64856846d954a57860082c742c261ddb05ed85f6c3fb6083b3e0b87c6c1936169b0f4d8566c2cfa0adb0e838271c2f0e0a9b0a838229cd74e0c7505e787a0c3a861ebd1b7382f5411ea17750428859b4128209530b048db2c2c6609330b508e032eb2f0b1d0b09875c4ea2e16950eca8fe443bb60bdb0bed87f6c10767c170f8d8326c2d361e9b0acd859f415b60b3b0abd8271c194e095b043d85e1c15361e7b0add8229cf19a095305e99fc5cbcce16890ec28791417ba36e73cdd87af43d061d42bf8bc3004163a16090f04825043bde1d850f228586417ba1599049c8db9c179e0cb92ba59d7443d7a09bd192d937d2ea2f1d893c0b99b24f82e66170f8d8791c3a4e2f790ae38771c178e0c9b0b4d87a6c14761edb05fd9a85acc2f1d89056d830ec13f66a1785448a0146b760c09064a9a29c3f917c178eed85f6c10761f1b0b4d8566c138e15471c7f5e05e1802167d3f738776c17b617db0fed8bc943e360c9b0b4d87a6c15b6157b0e838256c10f60a9b0f3d856ec2a0e0a89063a8582418121e0904a087b443bde16c10bea90f6c11ea1da5064a879941886719b065c858143e5d7ee78ec49f39c3e361f9b056d827ec151228051add8582418121611047287f242a82082922525f39e18021d890b8d859ec3c0e0b870e93831d49ece16090604825043f921f910bea879b412ca433b318687dd29ecf0b1d0b0982a242db61edb064d85a6c3af60aa70efd9e33412a60bd33cb3859543c6671230e99857343bba09bd1b735e59e3b121e6504b282f3c3f9209a921a59af44dc617e678b9a85732bccf0c01058e8584c2d2a1d951fc88d09c3bb60bdb0f8d8326c15b609c70653822ec11f6168917bc9e33412a61f630412856f415422d4d1b738220c3a8570678f0a85a2c3d16098b2ba582ecc3f660c733ae885eac14d617a50fd2948eab74f169b0e9d5ae9e2b121e1505d295f443c320c73049c8946c39e6160b3c259d742ab4f574b3ae85969e10021e150e8e854543a2a2d793ae889a2c14361e1b048d82ecc18e616730b85830ac3ad6608d2796997c412721e392f4683074d94e0cc10b8c9de1413696ca78400874742d0208990b9082774136978a78a9282c94136d68a78f369e3ca914f5e2724669d49c12d61de305d985a2c864d6f27841695cea9e4f6df13a935dc9e2b120beb060d82ecc12e61db306058202c3a120af1329687d22864f1d1d049c878e43dba57cd2fe35d49e3a3a0a1317339f3d42bc61de3061187f0c10ba0abd0ad18c69c17257e27afe3878e2bc4f1d1d0509923343bc615e30bd18768c10ba0bc305c98286c3c36151b05d9831cc12e61df304399dcea984f0c2b0b159509e17660c73053595f1af04f38670eda824d4f18d482784008747417d266fb11dd5009e12d624ab0eb557f1e3a3a1de3289d8578aef8f16df33e355f1e3fea74fab3e3c3034ebf547c78e8e8284c3b6608730f3982ecc18e6097305f58786c2ed66df10ef18578c104617c33fa65171e3f36) (ReplayFast.packedGroup 6 0x51bf9215830b4bd7e1ff5229f57afe10021d1d255f9cafc3bd20be90b70828e42d16542704c552afe2dc267c6b95fc5b84ec3d52bf8ffa9e3e2c57f413f048285624185a44bf3c5f87924181a64bf8b70905d2897f16e12ce35e2fed17e0c973b9f5a2fe100215893b9f87c04110209110a888545cde7f0c0d0b70911f2ee7f0c0d0b7091652ce7f0aad0f0b85f5c2e1e1d1f04af859fc16fe0acf219fc5b84ce3d7d3f8ffa9dd7cdebe725ea69fd4cdc1001753fb05d82002aa7f775f27af9be7a8a7f0bd705878797c2afe523f2b9c5c4fe5af2557aa89fdeb7c3c29613fbbaf9bd7a827f15890509990fc2d5a1ead0b0b82f5c161e1e5f063f855fc185a1ff5050e948fe10d60a6b05d9831cc3b66096b0b159dba49ebe6fbab21fc20341426483f0f498325cd3bd483f840085624cbbe15090b169ef7c19020a810598820dc3c2a1ee10f829ee52f7bf08010ac487854abbe1f010440824442a2215170f70991f2dbbf15890ea482b9c9cf955df8570993eacbbf158928ef87924129269df8616890ac2dc277b4a8efd1b7c164a17b70616832dc2f4e09770edb95b7eeebe4f5f3c7c51b7e2fb25f5ebd6fca61c7e561f330b0d8246c3f6616730f95876ac2dd60b2b0ac4874743ffe16350fb68287410ea37f91f7487bd42b520cd105a685cf43b055f5f8b7099d7adebf553b040053d7ed05a0800bbafc21ccddf26a7ab3afc30b4a6be1e170b878747c12be167f3c7c54d7e3a3a0a1333cf9257c173a080306018280c2b261517058b828dc113e7a4704bb5257e82be1725057382fdcdf3d415f840085624d4be1f010f08824442a221d110588875243b4e427cb52fd83bc48564174b92fc20043c2a1d1d20139309cefd216350fb687ad43b6a0ad50b6a821742a7a3d5b0b4082d4410621df50b8a85cac70822986b7cfc78543e0a6b2cbbcfd55ecb3ea6b7ab3cfc20043c2a1d1d04aa855543dce0bef05af8a8642e2a4174becfc787ca53d5d9f849694beadb3f16130bda8301c140e16070f8d85a6c3d361d270ee38249cc8e1519fa0cf947bc156d419f8f9a830b4125a0c0d0be687e9c3f6e689b044287adc860a7eed211d52a7eb3760804b94fc75c49a59529f8ee69633ac53f17cd2c3750a7e3b1216130b5282694155e6b2d3b0f877343c3e1d710451884542a8a5c9b1e55855eac13f1d71045185d12fe3f17af359687734bc3d4f1f85b187824fa6a1eccb38fd969cc11a0c730e798582c3b961fab05359547ac63f1fff0ac7856cc189d5d1fa0f983254c7154d1f8451875c4e6dd551f8ac487854d65a0c0d0616830c4106209910fa485ea417523dc50f0e5787ecc3e6b2d061682cfaec3f0c2d35965587e10121dc4b30fc75c49659461f85b19887af43f159b04cd8a812d43f773117ca5287e163a14fd0b7e87572c43f69ef332d5087e2c261e092a0f5707e7f22326b240f85b8c1025541f9df282a2412a60b6527db5607e3c2a0ba5195c5207e3b1216251d935407e3c2a1e2d0be6830b43bbe085f05929726c11fa09470ea38c36419361e9b04bd83034d1360a950642822148b160ba50ea7537be101a25a8baf7c2c9c93de09ccb2f7ccd246d7670fabcf7c24b4ba5959ef85e29a7be5d8e0812a4f7c326c2f0d71ef8496971eaa3df0c0d3856587be2a5a68eea0f7c76242c261dbb04e3879e416860b910fc1899ea8ddf16130fdd8749caae56aef845185494182572ef8f0d94bbe101a3f2ab177c2e4c1786085cbe77d229cdbe21d6b0bb5831cc12e6160b0f399bc9af1df1d1d22668284ad1df7cf52793523be1426151d184c82472c1df1e150f829cda2fedf1df30ff98202c5d3e0bb30b39825cc12d6158b060d9b7c4fc4d4b6f8fff858fae6df0c010544826242c12556f0f8d87e6c2af6558d0b08555be1802171b0b3d825042b8243db0ebd85dec1936159b0b138761c3fc608cd0f26539be2d2a3f91381d8776c2fb61f1b0b4d855ec3cf668aeb937c30042e760bbb0ebc825e43b820858b637c5614ccb54c6f8544825c4881a1f1b0fcd8289cbd5d586f858e8584cf59e16030f018240c2e2e1637052e859743dfe15770f9f876fc147e15b3059298cbc3e361f9b056d830ec16761dbb0abd8271c144e15430b3e90abc3b4a1d95064a97abc2dde65a7371b821bc3cca402f0f6757abe18021e0905b18dc5415121fe30ab8876342c2216a1055082734104a592d042350abe815e17db0b4d879ecd15e086f35d387b3c3af22933042882162d15f1d71045187f8c2a8a0b630ec2502be18021d891fc88c014d65e1609060487c242c221fc90b608996ad65f0a890eb8821bccb4e43ceb197c5c6c3bb61f3b0fdd859ec3ef63f913fe7875c41146722f3717855143b0a1e0905b182a243fc615db0acd8549adc5f1d890ebd82dec1936169b0b6d858ec600a0a893453885a2e45f1d890ed28799412ca1ecf0fe48302415121edb0aed85a6c2b361dc70a938550c3fc6167d05b185bbc805f55a735e85ff3e10de158532d390f3c3b4a0c95332d85bbcdc6e7af50b3e82cbc4efa3ac70eec83012879f55cf35d39b8dc3d9e16ef0f04961daab9f167d32f88550c12d61d6b0bb58571c17660c7304b98326c11e6160b0f3982eec186265470548875e43d9d7acfba6782e5c3eee1fa70ad994eacf14e1e2532d3856dcd99f6e372667d3cdccbe174cf86009a33c148215970ad99633e164a4adab467c30043b12434f0ad982c94a7560cb10558856043f021dd704eb92d3c2d1216112da7c7e6ca69e45c6a5a7c2b6cafb6534f8f8d8791cb935434f860087624127e08b70b5f821fc9e6e65f126db9d13c2e661e9505ca829545c0237e50e9385c9c114e1f1b0b4d8566c15b60c3b054d820ecd14e1fc906048bf1c3ae215710f3782504dc6e0aa1379d877bae89f65b7060087624cb4e7b0f0b04830243c121def371b879bc3ae2598f1fc887f241052096521c78595411ca44a50aa0825042e363a9b0f8d87e6c2c21438f84fd857ec3bf61f1b064d85a6c2e360a3b0f6d9a29c5009598f860082c742c26))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x168b0bd9a8b03cb4308010ac48785417da0c810540874c41292154905d382d5c2fae08370a9b874dc3dae17cd04968575c3b2e0b252d8d92d3dfe4209d12e8d85b843e0a1e576f90a7284cbde5bad3b4e8fb94144e16270f138b2943e360c9b0b4d859ec3ef61d27051d875ec154e1dfb04439c50c843e155738cd8769487259ca1857e9726c3c8e15470ea382d1c61b21f1b0b4d87a6c2b360b3b0edd855ec13f60987051385f6c1376172704bd87a1c1336bc012e8f82ae42aae66f30ed29c66bfe4316950eca95b6bbe43f3212e4d8791c2a8e1d4705a38c3643e36169b0f4d8566c2af609fb04c38289c2fb6172704bd87a1c1336bc012e8f8846be64365ef1f728289c2c4e1e27165287c6c1936169b0b3d875ec3bf67143108d9d3ac3c127d1afa90c20042b121e15048282154152a15950bca83214150a08850b42a188419020a810e9882cc43e620ba705ab85f5c106e15370e9b87b5c14ae17cd049685b842bae1d9725a79347c12ae0ba50f0c87e14e89a42f50ea5618863a3a0a13421085e743f3a1f43046185b0c2d261e93064b85a5c166e099f05bf832fc2b9e172f0be6824b42dc20c0d0bdf82ddc860a4b4f211d9347c29e60a6f0fd982d2cb03d8421d660aef04155a1617048b87f5c161e0b1f0f2f831fc3afe1d3f0667854bc2f9a092d0b70830343d7e167732f792d3c144e4d1f0f8d859ec2b0a608d230f831cc11de1cf30b2c9790c8475bbc18400856243c2a17cd049699cfc897edcc161a0b17043c2209110a888744415ce1fe70bd38305c3cce16e125a7877449a3e14f305b387ecc174a1e190425856e38b8316e155a0a0b05a88281c177608299c3c1e150f32f792d3c144e4d1f0f8d859ec3ef6158561206070610021d1d0aaa875542bce4deef760d9c7c3e9e096705278233c181a65ef25a78289c3e36167b0fbd9347c2b0a164f61609187ccbe21e4f04b58596417665e43047985a2d458373db041870b062b0aec40c160c2fdc3fde671f0aa7773063b4e0857066ba93035983167d057ea13043b4e08570bab8335c3faea4c1851b90cfc2cad84c18ac487854142617cd049699cfd4e821d930b0b8245c161e0b1f0f2f831fc3afe16490449874fc2cee1ebf0a9785b84b9360c0d25a78791c3e361f9b051397abcd9d5a741e1a0b6d05768216e175a06ed062dce9b40eda0c784536830c0d76a07ad076682ab418e8e87674173a0c0d2b636cd06181aed4105338579cce3e0966e1a0c2a5c171e1e9f0f6f873fc867e1dcef6a0c5624b9361e4704a38751c3e360c9b0f4d87e6c15b60b3b0abd8289c11f6097b5f208752415ce15170ff385e9c182e1e670ab385b84d15e5eaf05b3884d43ecdbe41c72085c9417ee1fef044f90cfc2a9d8e418ac48284c2dc2d4415d2087c94154a1df705f785c7cdfe1ba41e5208217c3c1e173f338f87d3b94833b193cdd9827c2b0a504d6120bb104a03e16aee120c543c39ee16f7047b9996c426a09f6f620d9c7c149e08cf0b27970acccb61e4eea20c5edc12ee0cb70edb9467c2d6d84418639be1063c36713edc20c284c2fb2f04104c98564c2a2e083724df7c1062b120a1374c085c94114a0aa5067385b9c3aae17570efb82fbc3a3e169f0f4f8587c2dc208010f0a830343e0a60ef2ecf859f411fa5c9b0edb9981c3c8e09470aa38751c168e0b25045687c6c1936169b0f4d8566c61b20adb061d827ec130e0ca7045d821ec134e17db04dd85c9c3d0e099b1fc890bcc105e5ba9301c9f1142d01e981e0c082ab43c2e17d70b878257c16fe9181a95f93d7c3fea2caae0c0e3a0410ce179705878763c2dc21e15060687c14ee298e818406bea0415ce0b570ff782c7c133e52bf165593d7bf50346ff6d406ea06e5fe56eced40c20042b12c7010482821542b2a17950642822142dc29881054082cc43c920ba70a9b874dc3dae7b953bda8765c2cfa0afd2e4d822b43c8e3b190f8d82cec2af679bb304fb480412ad9881d44087b9da601a8818509a02042d260c970b978573cd38e77b5211d859f497fd808184008562495fe09110a888580417a208f30e7982ecc18e6096b0b15997c4edaa6cb4e380c785413a21f050b7093bfde60293010fa182a5c3a6e4afef980c7b9c3eaed3018f2f9df1b260308010ac487625b8020b310f24855242a6e1ed73bda9f514f72a167d047e82bf4b9361d970f238251c2a8e1d4705a382c94115a1f1b064d85a6c3d36159b186c82b6c18760b3b0edd855ec13f6098705138329c1176087b047d8269c2fb609bb0b93825ec3d0e099b1fc890bccba3e0ab91f738795c2b0a09575100b4804cde60c950eb29587c3f91d2018f0a8295c174a744cd100c555c42367af50ed299bcb7803592b3a757700614265dff0b498325c197e59150b3e823f4b9361e4704a38551c3a8e0b470f8d8326c2d361e9b0acd82b6c187609fb04c38329c1176087b04d385f6c137617270f438266cfbfe0b770592822b47f223b19217985cbc47de4bff8479873cc17660c730ed996e1afbff2e37335d577fe10021589257f824442a2216013f9d82f442a4a14f30e7991dc416ce1fb30639820ac1316204704ea53bfe3c220ba70af385a5c95fd46ff8e988769c19ae0b37257fc5b84df3d72ff986c9726aa5ff0b25186c58bfed1fe1f43054b874dc171e1e9f0f6f875fc39fe0c2d37cf87fd4c27d68ff8ac487854c57e167d21bf8339c3aae1df705f785c7c2d3e0849061685b843e0a0c0d301c9f114cfaa487b18339332286ff1d1d0509911fc2f3a1f9d04618330c158616c3054985a4c192e15370f4e85c4c185a16e10606878543e0a6a7f109399bec7bb26f490f1c5e9fe16c61e090f665a9fe3c2a1515109b980e42b1244a505c493a94176608f30f559b3141861647f8b8a9969a88ff08010ac49cefc19020a810aa4820dc185a16e10606878543e0a7d453b3d9e1f41856162b05d9831cc14360a6b343e5cefe1002158922df87c04110209110a888545c185a1e150f829bcfa8b7f0a1328df8264c185a49bf860685b84c98d) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6f3ada18c90c4b2561e150fffac0c4164ae5e1056d830343e0a16e10f8d9b8dc2cf61f7b363787bbb60631fff0496875db20631d8958308584b4063dc510f0a700c6ba76bfd1397d8be537fa3e7d1058e77f46d43e4a1f05a39e87c61b1cfd1d6c887fd48e75f7d18fffa5f44117dd7d1ba9f9767b2fa3242b395f79f4639fa1efd0eae71f463fea56dec3e8ddd7db7a1fbd1a7af9f514ef3ddbd197f5b0b44f98debd1860082c742b669c510f2a85d543eaa08d504f38779c11ae0ad7040785fbc103e155f0eaf87d7c11be09df0aef82e041882080d7ce882414190a433f05a77e7463c2ad0d17f68859f413fa15fd6ec887edc164a1f9f0b06b354323a33b9b0ec4787463e361e9b0e938249ce1f5fed18fcf828342c1ae3510b2fb5b4418be1d2d606882c952da1d6d18616954fb2da32d097468bf345b5a209270f4d8316d95a1dad1b87d8749c3e361f9b6568c5f642c218ad185138589c3c4e1f1b064d85a6c3bb664bae168c78542e2ac690fe68c7624486270fb05138589c3c4e15270f8d8326c2d36159b0eed828ec154e1dfb0aed9ff8c13121e890654885a3d1a316950eca8fe44e076083b15ad9c3eba1a317d951a8a0344164ac0d1eec887edb01a31e156ec887edd26a2e3510b2f85cb5b6a216950eca8fe44e076083b0f8285b84ec3e159b062f8229ce1f5db518f0a827443e0a16e13b0f99c7c18be0b4f2667a054326a30cad36cf78d462f9a4afed1a8c59f413fadd510a8487b84e3dddd518f0a87edc164a09d166a8c5b8495fe1f053b0f877342f9a671f062f8597c169e81510b4a876547f224e6f05ed85f6c3d5e0c9b0b4d823ec3cf6b3110ac29b8dd54a18151cd2887abd66226e3705b78782416c609cd05c387c6c3f360adb0b0887a23cca31d890ead857ec2caa1ff9040a8a2043c619a5184518799594a1aa51b32d82dbb94a31d710f268261c2b0e1d870f8d8326c2b36167b0afd8589c2ef641f2ee28c2c14ce3d9c518f0a82c742c26d6910aae85ff42c061e0304818594c3ca61d170b8b830dc2c6e0a8f0f8f85d7c14fe0aff052e8597410a6b7910bca826543a4a0b250a92855ddbb2217f50ea18571c1936726f0f6782c152d21b7918f0aace4413fa15fd0606b764413a24aff0b7087c143b9a0c2d0be699c7c3d9e0c852c376ce473b221dcd5ec8855dc115a172d0f9f9f4fc3b7dbd918406b764615c25d9ecec8ed6459b221576d6c8c2034bb3dcd91849682b84181a64fadac8c54256322277d0f9fbc6442a8609c70ee387c6c2d36171b0eed8209c3db61e272e0f7c646120a72bed8c8c7e8583220905064299c7c3d9dc1918f0a8550c138e1f1b0b8d8a814728e3547060692bfc3e0a0c2d314f75a463e6aca90cb48c3384ce3de69186428bcbb4d23086b105571a463c2a15150e8a8b5e44d16623b0a8d8c3e49a7dca918600876242c2662ff5c2087735ea42e5a14b88832c4156216b10ae4877242e6e15810fc08332413ae17cd04968775c172e0b2525a7a47845b4a0a8904e887654b69e16110afe9c8ecb75a42b105138589c3c4e1f1b064d85a6c170e158705538221cfa764be304a98d9a42a86167504ba829332e238d110e9282c95adc2cd115688a74442a9a8b116588982b5e621cb11849685ddb1623092d0f3b7cc4613a2d310d988d91fc3c29d3118496859dc12ee0cb70edb878543e0a0c0d0b70961bb3a2317cd0496829db5a23092d0bd373446125a17b6c688c76242c26f6110b9287a94134a0ae705fb87fbc163e089f04cf8567c2f9a092d0a8f82edc2dc20c0d0f0a87c14853e65a76708859f4b9366e3704a3855bc193608fb332d738468c3e6ccf0ab77d8463c2a0b1d0b09a60443e861ec304e18570c14a60a970f4b82e3c3d3e1edf0ebf873fc3cba0abf0ff185f34125a0a270b1387efc2eee1f1b064d8deac2e361f3b0fbd875ec3f423547060687c158682a3e10b379969db0226ccf0af7760463c123fa6cc08c76243c2a16135cf082ab43b5a0bad0f0b85c3c3a3e095f0b3f82dfc167e17cd0496826fc3cee1ff541f0859f4b9361e4704a38751c3e360c9b0f4d855ec2f0e097b0b7087c14ce7e7a7f06779969c3e8a1d85371b85ebc1146a3e18f32875c42a8983e1a78f833bc2dc21e150f829fc7ccb4e6ccee6f0c2b6c2bb61f1b0acd8791c2a4e3348f2f0c300413121e890ab8858241281b9e18becac7843c2216e7058b85a5c181a16e1256d6c7872dc2d6e16f70647863a4e17270f8d85a6c144e15472e4d997bbbdc317cd049685e9c2cee09770edb830342dc253aaeb70c24b416ed96e18f0a874741426fb610bce87e7411860cc30b6185a4c3d260c97065f85f3413a2ba816d3085efc2dc24b4f2e8d87c14181a172f62708573cd38e423b0a7987ecc1696581f05379347c192a55dae270c78551ec23ee516529c8ec144e16270f1387c6c1936169b0b3d87dec3a4e1d7b0efd9c50c843e0a6f04f7833942cb20ac50ba5a36843e958f618ec48584c15fa5c9b0f238251c2a8e1d47763082d1bf6c317cd6d30827442b120a130b70a8184969ec6612e8dbc9844856ee610f9282294154a0ce70efb82fbc2e3e44bf04a7820bca7525c9b06068791c2a8e1d4705a38c364df521f1b0b4d87a6c2b361db30abd827ec130e0a270bed85c9c12f61e8704cd82eccba3ebc010b45832bc8c76096ef730c74741426e6610ece82e7413261517060691b1bccc30c0d36ef9633b8cc31fe70b9f8587c181a7d9eed30c5a543b2a34272e4d9bf6c9876153ef930c76242c26bfa12e8d82bf4b9361e4704a38551c3a8e0b47186cbb1863e360c9b0b4d87a6c2b360b3b0edd855ec13f60987051385e1c2fb609bb0b93825ec3d0e099b2e8f82ae4cde6b06185b28759520c30953228587f2340c3091f060b856fc181a58cedfd0c78543a3a0a13374e85fd4dbbe60ef256d87674173a08030501856fc3e0a4b4f2e8d997bc7dca1d2f05138589c3c4e2ca50f8d8326c2d36167b0fbd8749c3af61dfb38a19087c3f5e0aef22028292c2c968da185d987ecc11e6) (ReplayFast.packedGroup 6 0x2015229d6b5261426096b0eb582ecc18e60bab04358582c3c36898918cf6152614261e134ca482d4d391199498e8eac92417661db30605825ac2bd60a1b100a9b7c4c3de5e270f7bbd9243bc6081b3b93859cc14c6158b121593ed3ec9315890e8e8770c1786a089042e857dc157a242b3fb79364594921d09119c8587394937f6f1df3a49241611b2498435820342a399249847287ac548920bc4e124c5624dbe2097d0ab5875ac2ed61fb30639825cc3bd6160b0f398298c3e922015329669126b05a1d44e224c20043a3a1db304f9825ac402a6df130f78578c2fd6081b060d9dc9c3f66167304b987c2c2b16080b0584874242fe21d210b1c8e59c17860add32ba6de2610021d1d050985fb416a6175304f182fac2fd6081b060d82ecc3f66167304b9876cc12d61ef30fb58562c1016201536f89b5d416121f411017823042bba1639042e822f42d7a0bf4eac4c284c17260aed0b0ea2624dbe215e305f58306c176609730ed98202d4311898984b585dac176609730ef9879cd4313201539e6706279e12ee894f44831cc2c1652eecf44c75ad2e11ee89850d8786c17660c7305f5875adce11d6899215bb0232d13ca897344c7bdc101a40275f849b7c43b660873356682ecc18e6a690e544c78543e0a52bf63e887fd43f42090f5c848743c165adc88fe44c7e84101a71c6ee44e32253913692d06398582c14d672eec644c770dfa121d710ea2855ec3af61f1b064d8776c2db63f9148e876226a57ec7d10ffa93d7c121e08734220ae82361131e150a8a8745553e265a6d044c7475de120a12c044c7ffd8e121f16df84c78543e0a2feb38e37bc263f460ba3317773c2610d60a6b05d9831cc12d697098ff5b9c26dbe215e2d384e1c243c29c709f5e88265b0e131f050fe8823cc39e60af305d9831cc2ce6096b050d87facd25a166b36f8a8c2691de15e2e184c7b8d9212bd08fe84fb024121dbd09e504ad0242bd20c670fcb85fdc181e1f0f0b4785e3d74121e156d04be4242e2a9908fc84c7fd57213779f5504be10332131ff53d9dbef4352130c0d6b687242618021e15058e823a5d7a21e410af487fa410320c19050c8319c2cce1f97062b85fdc181e1f0f0b4785e3c3b02084104ae85f34185a1d0f7ff88243b7413cc090e87768266ad2dc090b05aa82650be4f5ee504ed0242bd20c670fcb85fdc181e168f0bc78243c185a16e1257fb70263c2a0b1535267b026101a87d0d604c23a5d7a1cc098586874b5a812b409972cbaf43a8130c010f0a82c743c8215e90ff48206418320a1906338599c3f2e0c570bfb8303c3e1e168f0bc7876041082095d0474bffc7dae2167d04fe857f53ae214f750d882addb1e2ebf10eca827a47f2216e90eed87c6c14b61dbb1499859443cf1ebf18ec48584dc5e21da50eb282d94485681f104a98798d9be21f1b0eed8201c170e1fc90604827b4fccdcdf18f0a82b6c13f60a270653a6bc415eec9f105ed8326c11f6665b0afb9c66c19caa9f1934593d7b93e391d1481887e84108eb3113d7a8566c2bee1cfb332d607c63a4e0b270453890c43e360c9b0acd87e843f36155b0edd827ec10f608fb041d85844ccb63ce70afb9c66c15ed9af18b098254c9ba2087b053d8326c3d360bdb0ad39048bc5e31d890b0985954e07609fb0afd877ed26e21f1b064d85a6c3bb60b870e9382eec10b61edb04bc879e42c22168305c8a4183b1e31e15064a85a543e0aef710f7b830342dc2b311371b894542bee1e090bf287f14ccd608fb175d964abdee308a30eb89827c2af61d7b05bd87c6c1936169b0eed85bec3a4e1ea70b6d857ec2c4e16a705449048c3fc6592b06048798c2c29937184fd877ec3e36169b0eed87b6d23a1bd718642853dd3ae316e150187b5c63c2a2d0952d8a09c5e2e20905054a83214110a8db10a7b82bdd40620ce54b488bfac156e268b394f82e943dedf1718ec4878543a72e5b15ad887bddbb62a1b1055bba34533621fa10b08acc4544e21505057ba2b44e1f60c130e9382c9c114e1d230f8d8326c2b361dbb043d820ed64e20c950eb292a7b64e39db10f3c82054146241eed138f1ec578e29db0c138c7e6dc3a20c5ade38c76242c2684710f8d8776c3a4e70fb0b138326c17761e7904bc82e442d067570c238c56243b121e150edd8289c3cf270fb040982e4414620b2704538945416860c9b0acd820ec3f92e65104d482bdce33616590bd29790c3e920c0b0b0582ecc18e6168b312171ec63b121da5064a8759416ca8db13d7a82bdd15a246ef387d87c6c164e08a70fcd8326c2b361611043d820ec953dddb1f3488583b3b63703b0b2a9c3ec7d5209fac6d8c9454b3de15f6dad8c228cd5de1e653696796c70b6214f6d2d8c32edc3a20abac2d8e80c43f4299b1067082adb3363e8d112189c3ec144e15270f8d8566c3bb615db48e8786c6156ea1b1849692bfb83631fff75e887c5c3c6e098f066f82b7d230217cd05dfb1ac4164a1d770f0ab9ac63e0a0ce13cf771ac63c2a1fff04e8ae2c4cbdecde105138789c3e36169b0eed859ec3ef61d270efdac0c5bfa2c03117ca8fe443f420c0d0f82a80c4139eb3116a58879949a3dd4b18fff831bc2b0a84b1366787bbb0963665b054a9087b71631e150fff859f42fb21f05649887e85406209cf581882c743ffedfd10606acc45fa620c6f371b87bbc16c61e0943988289c3e361f3b0b3d87ded466215850adeb60430e630b1d0ff185c8cb61a09bd0adea8cc43e360adb661882a2498de1d8d3af7964ab4663167b0fbd856143f89fd31858e8228c3cca85310ff18558cb61a0bdd304f855ec3af61f1b064d8776c2db6a930c298c289c2a4e1f1b0acd8776c2bb6a9319fc89347b92631fff4318831bc2a4a08a3581882c743ffedfd11fd287f8c2dc21563501896c34139e0bdd0f329827c2af61d7b0f8d8326c3bb616db1402618c6170ada310592ac0c3b463b0311d4d8fe94a5fe1e15058e87ffc3e0a16e106069969cdc6e1eef05b1878243fc617230eae856f56862cc318b4a8fe4448d2)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0xc0b0535820342a3a091d04368cf639353f1a90433af2a3e3531fff4b54bc4a5ad5281a9066f823fd521181a9fb548315c3fee0c0f044785a3c3d1e88a90482bb023ed5381297c94b5a23ad530c67404465aa63ffefaa90a8b85a3dca5208fefd54c20042b128aa90440824442a22080d538462aa610021d1d0fffbf2a412aa1555066f82035d952aca8fe54c7fd5ba51bca98606890ac2dc24826f654c59f59951aca99a7485ad39953080d7f94632a62b120a130f928229419ce1df74294b12a63c2a1f0513e29fb24f592351b04e57a2a68aaa6cb51e34b54a311530c01058e87fa410320c19050c87e3c12ba9a28c054c7fd5a651ff29cd94b3ca42bd21f97060787c3da651cf29cb948795411ae080f0aafb4ca32e531e150f82992fb4e531db505da8578c3bc60cbd0b6e8977b365308010ac487c04110209110a8882d254e11d329a013a8ca326536f4d37af9beeb46536f4d20138b2ac984e6f5f3c13774a6804eb62914c39bd3410d61de30af182ecd2a51d529d1848778b2a5308237b14794a702521e2d24df714a7d7a21f36c294c7ffd5251f929f5e88777b72531fff0af48263dd7a2084ed494c5fdc193eebd10ecf7c4a618021fff0b20be8a4112de1298456a58a34253ebd10bbf704a7d7a20bfec094faf442dfdfe298fff831bc2b0a665b371b87bbb5c53ac090fbf738a7efa20b0d60d87d8a62f86482cdb14c2faca84e1feacb14c7ffc3bfe0b251acab06c30c53ebd10f7f7e8a7d7a21596dd14d2bfc181a586ecd14f28a43c2a17155844728a73b921e9505ca87e5414aa631f0ad98b8042d661d27059387c6c1936157b047d8309d67921d1d5de482adde05209a305e2857dc17461fa35364a3b256992085d05e1944b43bc62927100a7c0a62b12cf097744a7a2418e6160b0e95822ac3f561d1b1f95b562410eab7890b0e87db42dda1f49622482ecc17d609e30ee187f0c128a1ef6dde4ff7243a1e0ce30fb682f142bee086367849d78367931e1505828541429ee0af720168290cdf99fdc9fe44bf424165a2430cee4e3724189ee1b10592b62231b930a135064a8b243c26c18942e482adc124ae688c2e4c78543e0aa6c94764bfb24402a1db3043982ecc18e60beb0f0d8778cf1dea0890f7b828942bedfec98e8e987bca25a1ef7042e828943f4615f6c764c25ac2ed60bb304b9879cc402a7f0cd364db7c412fa096b0ab585dac17661fb304b9877cc3bd61e73100a9f3bc3a120a630578b092345930a134e64b3c25dd120b9305769d78339931e154a6482add5a926df10f82ad3275692e749586465326142609250b1287bdc2bee0ba305c98286c3c360bb3063982fac3ad66df137266c3263a3aad49100a9b7c56e91a0c98e8ea5a24156ec18904d1a15255a926df175a4890adce9220155ba4d87bce39a512d042e79d263b66087323e382ecc18e609cb05d58786c8ae9eb499215aad27a6920bb30ed9920b4402a512ce9a4c284c2d16086b05f5858743fa60b930f0d831cc10e6) (ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0xe1290b9987a54172a0a552f2687e843a4e0b270b938229c3e360c9b0b4d8566c15b60c3b047d82a6c3cf6083b060692bfc3e0a17cd05df92dbcd14e1fc9060482a243ae24ccf7f146e3a63e6ae7690ecf85ffc3efe177f05ff87cdc2dfe1ddf05cf82f7c189e084f0bec878553ad209d1047492bfc2dc21f055018877342f9a0bcf0642ae8a3ced31e154eb4856cd7ad2b4090af487e5c2fee1ff7060787c3c2d1e1e8f0bc787e3c121e0ab70592822b5861208e95eb86f5a63c2a088f5714675a6185acd68f6b4c319c11d28088e6b4c78543ffe9c690b99832cc2a2a1d150b8a87c55e252b9296b54a14a5fcd21f97062b87fdc181e1f0f044785a3c3d1e158f0bc789a2d0f5288a8ff34c7ffd78d2ee694094823fbdcd3080d6b34b14a54252c1297c94ac223acd31fff04ff857fc3c6e0937054f8337c3cfe097f0eff9dd7c5af2ce29050d8546c1766097304358242dafa21d770b96944fc177dbc698fffa18a429fd9c698ac48785414261fff543487c94114a0ce70eab877dc2fee0bef0b8f8327c2d3ee8690474b12a3d0d3b4090ecf6a1a62b120a130fffb6ea42d5a1ead0b0b82f5c161e1f0f0f2f831fc3cfe157f0f0a823a54252161d0435829ac17660c730ed9825ac2c56080d499461ea6190a14f717f5a80c3b7531e150474820043ffeeda9064082a043f2e08370f1b854dd8a521ee30406878543e0a16e13b3d90b1bdb5315890fffb26a4192e178f04ffb04a472ee0beb0ff582ecc18e6) (ReplayFast.packedGroup 3 0xa13500c85ab43d5a161705eb8785411d21e150e8eb4fa41966161d0435829add9520bb30639876cc2c561feb06069bd7d4e51a019972c820042b12cfe977f4858043f12d7e8f7f4f4fa43c5a80a8e7f4c20042b121e010bc4a9fa3afd3080d69f487df577d1a7e9e9f4acfa43efa1ff55df4c78553ad2d3e9065987c142dc260b532deba2a367d31e2d69f4c785533d21f694294ae4a5ad521fff46f4827fc3c6e0cdf0f3f823fdb3d18de9f2f487e5c181e168f0bc7a86c3cbd31e156294a84a58252f9294094b9ac3b3d3092d67e8667a63c2aed690ec4878543ffe9d695c74827fc2bfe08970f1b824dc131e158f064f82a7c19be0adf0f3f825fc11fe14ff045f877fc3aee0b2504568b9659c52))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xd3e9065985ad41856162b0f1582ecc18e6167306058286c14d6081b1ab4b54a382338e190eab85c7c2d3e1e15047487855a7d20cb34654638663ffee61904ff879fc11fea018f30cc284dd43209930a8b820dc2d1e1e150474b94a3d4330a13560c85a4c192e15370f0ab4fa41966397705f582ecc181635690f0aa75a5a7d20cb315b76b0662b12) (ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x17970efb82c3da7d21f7d518c87855a7d20cb35e5468c663c2a0b151ab48ffec1871bd19840087475823209550aaa87b9c3eae0bef0f2f82d7c2dbed3e90fbe87fd43c2a) (ReplayFast.packedGroup 0 0xd3e90f16820043a3abd190ef482fa410ce))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 8 ||| neg 20 ||| pos 28 ||| neg 36 ||| pos 38 ||| neg 39 ||| neg 48 ||| neg 96 ||| pos 103 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| neg 20 ||| pos 28 ||| neg 36 ||| pos 38 ||| neg 39 ||| neg 48 ||| neg 96 ||| pos 103) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed32Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| neg 20 ||| pos 28 ||| neg 36 ||| pos 38 ||| neg 39 ||| neg 48 ||| neg 96 ||| pos 103)) (b8 : f 8 = true) (b20 : f 20 = true) (b28 : f 28 = false) (b36 : f 36 = true) (b38 : f 38 = false) (b39 : f 39 = true) (b48 : f 48 = true) (b96 : f 96 = true) (b103 : f 103 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 41, 56, 73, 76, 79, 97, 193, 206] := by
    by_contra hno
    have : (neg 8 ||| neg 20 ||| pos 28 ||| neg 36 ||| pos 38 ||| neg 39 ||| neg 48 ||| neg 96 ||| pos 103).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 17 : Nat) ||| 2 ^ 41 ||| 2 ^ 56 ||| 2 ^ 73 ||| 2 ^ 76 ||| 2 ^ 79 ||| 2 ^ 97 ||| 2 ^ 193 ||| 2 ^ 206).testBit k = false
      have h17 : (2 ^ 17 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h41 : (2 ^ 41 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h56 : (2 ^ 56 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h73 : (2 ^ 73 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h76 : (2 ^ 76 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h79 : (2 ^ 79 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h97 : (2 ^ 97 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h206 : (2 ^ 206 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h17, h41, h56, h73, h76, h79, h97, h193, h206]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 41/2=20 by decide, show 41%2=1 by decide] at ek; simp [b20] at ek
  · rw [show 56/2=28 by decide, show 56%2=0 by decide] at ek; simp [b28] at ek
  · rw [show 73/2=36 by decide, show 73%2=1 by decide] at ek; simp [b36] at ek
  · rw [show 76/2=38 by decide, show 76%2=0 by decide] at ek; simp [b38] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 206/2=103 by decide, show 206%2=0 by decide] at ek; simp [b103] at ek

end Packed32Bank.L0Data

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
theorem Packed32Bank.L0Proof : Packed32Bank.R1.H1 := by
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
  have extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56) := by
    apply CertH5.negOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u0.mp ⟨i, (coord (q i) 55 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48) := by
    apply CertH5.posOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u1.mpr trivial
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have result := Packed32Bank.L0Data.last (CertH5.Sinz.extAssign p w) (Packed32Bank.L0Data.link m sz extraU0 extraU1)
  have b8 : CertH5.Sinz.extAssign p w 8 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b20 : CertH5.Sinz.extAssign p w 20 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (20 : Nat) = CertH5.slot 19 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b28 : CertH5.Sinz.extAssign p w 28 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (28 : Nat) = CertH5.slot 27 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (27, true, false) (by decide)).mp ⟨i, (coord (q i) 27 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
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
  have b39 : CertH5.Sinz.extAssign p w 39 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b48 : CertH5.Sinz.extAssign p w 48 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (47, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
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
  exact Packed32Bank.L0Data.block (CertH5.Sinz.extAssign p w) result b8 b20 b28 b36 b38 b39 b48 b96 b103


namespace Packed32Bank.L1Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed32Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0xb581ffa17fd03fe0dfe82ff603fc1dfd06fe857f017f433fb827f007f43dfa0efc16fd037ec35f815fa02fd0e7e067e813f7863f023f401fa1f7c0f7d0bbec0ef836fa0b7d01be0ebe835f70cd604d6806b43d581d5a16ad81ab06ab4155a02ac1cadf06560256815f43158115a00ad87cb03cb432fa172c072d0d96e0b2c032d0e96834b014b4325b04960096878b41c582c5bc0c58345a0a2d01160e16830b6042c097d0c16820b000b43f9b83f305f3402fa07cc1bcd05e6c07983b9a0dcd0ae602e6fc3398139a01cd0f66076685b3606cc1acd056680b307334199b813306334119a00cc1f4d07a6c2e980e9a1b4d05a601a687537835301534329a094c014d0f26c1c982c9a064d0d260526809370e260626811341098009a1f8d85e301e34371a1e7c038df0ec606c6816343318131a018d87a303a342d1a068c1a8d0546e028c1c8d0646812306234111b00460f8683c341cf80e1bc2cf8361a0b0d0e86033e83436050c190d00868783058340c1b828300834381a180c080d0006c3fe81fea1bf50d3e053efe027c1c7d063e811f061f410fb003e0fde83ef42f780f7a1bbdc1778077a1dbd06de0ade82fd603f41df506fa857d017d433ebc13e803ea1ef5077a0b7a81bd61af40af5017a873d033d409eb863d023d401ea1f740f750bbac0ee836ea0b7501ba0ebaf835d015d432ea097401750f3ac0b78337a0e750b3a033a869d7053a013a871d418e808ea1875821d001d43f6a0fb417b5e07b41bb505da80ed026f43b6b06da0ada816d43368136a01b5c3d681d6a16b5035a0d5a82ad602b401bd0e5a832d012d7e18b408b5005a87cd07af41e6b0b9a039a86cd416681d7a0335c3a681a6a05350b5e0c9a824d601341e35035e86af038d42c6bc0c68346a0a35011a0e1a830d604341835041a800d07f541fab85f501f5437aa0bd40abd01eac3ba81baa15d502ea0ceaf8275007543daa0ed416d5036ac35a8057a0ad5016a0e6a83357026a0c6a8235401a83eaa0f5585d5072f4197a07541b55e0b5403550eaa83550155432ab00aa0f2a839542ca80caa1a55c14a804aa1c55062a022a86156085400550fca83e505e57f812f01e54372a0b9403950ecac1b28317a159502ca0cca82657045e0f4a83a5401782d2a069586a502a54052a1f3c1c95064af024a079e802543e281e2a173d85c501c54362a0b141d15068ae05140915008a8385058540e7b030a0d0a86cf41428167be02141c15020a860502054002b0ff207f285f9406783a7a0be5c07c83bca0de50af202f28679609e401e50b7281b906b9782b900b9439ca0ce404e50c72c1a7811ca053d0c9e007287d9707b20bb281d9416c806ca05658659025943cca0e641665f81990699414ca02641c650632c08c8127a0865009e003283e970bd203d286e941748074a1da5878f036941c7a163c05a504d2f00d20f52818f41d482d4a06a586a902a94054a1a3c0a3d0e52e023c04a50c528229002943e4b07920b9281c943648164be03241d250692870f06494124b00920f12830f40878307a083dc00783fba16250d120512808961c240c25021286090209787f103f141fba17c407c50beec3788178a1dc506e203ee8571702e20ce282714038837ba1ec585b101b14358a0ac40bddfc0588398a0cc502620c628231600c403dd05a280d1077743a8b835102514028a1e4416450322c3488148a0ddd0422002287e1783e105e140f0a03840d8502c2c3308130a01850f42074285a170aee034286a141508050a1c85832101214310a00841f05f02ee038286c1416083a0a0d05814106414120a01041e050702e160406050d02828100814380b06020202860141008000bc3ff01ff217f903fc0cee86fe60bf803f90efc837e057e40bf3867e027e403f21ef80ef90b7cc13b80df21af9057c017cfc39f003ba0cf9027c0f6e863e608f80edd007c85b701b741ef385de02de406f21d780d7902bcc32f002f21e790b3c0d3c829e7809e071e418f204781879043cc00f03f720fb90d6e056e85ee703dc0ddc80ee43b7005ba0db9856e016e4337209b801b9f0f5c075c873742d7019ba06b986ae02ae405721cb80cb9025ce18b804dd045c802e07ce41e730b9c039c86ce416700673c3a7031ba08dd0c9c049c804e61e380e390b1c818e068e41473808e070e4187204381839041cc00703fb20fd9006e0becff81f607d741eba175c075d05ecc07b01bb215d902ec0cec827670dae00ec87b641db02db206d986b602b6405b20b5c035d066cf026c0c6c8236401b03eb20f5985d601d6436b20b581d5d06ace0558195906ae8056079640abb0b2c0cae8096408b030b3e085800590fcc83e605e640f330dcc04ae8166403303d32015dc1d302d3206990d4c054c80a661c980c99024c862607c6783c601c6436320b1803190e8cc1a303cba05190c8c072e85977032e0d2e82464023014ba1e1983860097438ba16180619f868603174143202181c19060cc083008ba1819040c000c87fa707f40bf481fa417d007d21de9837a057a40bd219e81ee90c2ef0b74037486ba410b815d202e9873a033a409d218e808e90074e1f68176903b486da02da406d30eb406b4815a432d000bbe096801690f34839a07e742cd303340d3483e7414d004d2179dc38d018d2079d02340c3486e76086800690fd483ea05ea781ea06ea4175203a81da906d4c2b500b5219a904d400d483aa70b5405ce81aa407383b3a1aa98367056741552059c199dfc1338033a02a90e540f4e832a604a818a9045483a705a740e5386ca02ca43a520d2805290c94c12500252069d0d4e054e878a7838a058a40c52029c1a290514c045038520c2902140c14800a70fe407e485f240f90393a1bc983270127407921dc80dc9f0ae40ce48272403901d9206c986b206274113a0ac802c90e64e0cc808c90064802707c741e3b0b8e07a481d2436900e3bc3638169203490ea406a4815261948094900a4839202c742c938192069241492031c1d1d0124c3890189204490c240424fc1a3800921f8907c40bc481e261b880b8901c48762036240b13866201474131201881e890744c2d100d121a8905440c8e80a2787220322409120888091d0044c02381e12170903840d8482c2701840e848342402103c120e0985820182434120a080209f0e04060481024301000121ff183fc05fc437e20bf003f10ef8e0df015f102f8867c027c403e30f78077885bc43c380de3c35e01c3a0af101780b0e873c60cf004f10c78823c003c43ee3818703dc40ee21a1c1b7105b8c06e0143a0d7102b80cb8ff04b800b8879c41ce0043a1671819c07074183a1a700a710138e0c7004710c38821c001c43f6307d8020e85ec430380f62081de0bb01db1000e856c016c4336304d800d887ac41d603fda16b1c0d6035620fed0bf6055880ac61cb004b103f683cc05cc7c0e6036620b3101980e98834c61bec19310498804c078c41c63858c028c404621c300c310c18c106017da003101f60ef6f0fe806f6857b42ba00ba219d1827403b440bda19ec16d10368e1ad009ed006887d403d442ea30da805a8875441aa00aa3f0ca804a8807b43dd81dda16ed87140314408a2185008510376e00501f9107c885e401e44372305c801c8876441b200b221991e099001910f4883a401a4435230d76057682a4405d805221c91c19203122089100480f8883c4607101b110588874401447c32201222011107080b08818461cec1a11050880840704419db83040104409da081000110ff0c1fc02fc207e10df005f0f01f00ef08578431d833c209e1807807b841dc216e006e10d70e0ae002e10476803b0138431c30470007087db41ed82edbf81db07d841ec21b6c176103b0c36c016c203610eb006b08258705b601b6805843cc01cc2066186980298404c21c600c610230f0c300eb68218400c03f420fa1835b015b432da096c0ba101d0e1da00da10ad081680668402db04d000d087a841d402d43e06a01aa1055080a8032843cdb0250073686284114001420f21c2cd80cda1b210d36053682c86026c03210e36874803487814806484124201201e210710c2c400c420c6d0d100510808870e100610811b4084030420821861b000843f820fc017c1f81f006f04178203c01dc106e0c2b800b8219c104e000e0821b700360f6087eb42d800d821ac183eb00b0439820cc008c1e0f40074105a0875001504128300a00f20839042c8034820a41c048038820c4102200c20801060f8007810bd681eb02e07c07003b020d8102c00cc0826061bac01810f4083a005a04350382a007204190204800bad01d6c3100110200810ed606d6f0f800b8086c04160006021d018340014043202090001010f00e0e0016010ad681800680404030e0006008600410000003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3419843187f8c63921d6d16f4821942f8a21e905bc85a343dba17230b7e822143e3214f696f4c2a243f5a0ae510f4872343b5217ac90f4c75b413ba0c549774c2a2410c615f10b7887f3c2ef209c90ae4856c47d521fe30612889a474d229a91db44fda612ea096d1bb4c7a2c4ed31ed306254eda6391216a50bfc8724c3a9e0c2d0ec1825d42d161e8b056987b4c3d660c4b0f2487ea412d93a698afe8c304154a0ae49134ce6a42ff21d4f0ec18fbc42d4a08030e49876e428f20a7906168263c121e09750f1282b1438d21e8b0fd287b4c13e539a984318a6a6162615290b8882dba7d531d6d11548cf2451521c9d0a7e8c7242c0522a98eb68218c124617930e4e8c584539128a98eb68cf24393a14fd18e48a7242d4a1fad05a8871a4525216530432856d42e2239298eea854a252531c890b528218c3f5a08ad0529879b412a215b505728212c3c961d7d0e6282b4c2fa6090f0eac87acc17e61fb904dc879243f4a1d2504c74cf263ada0863040e8c58453920853062a852325393080318e4c79e429ed21c98b5282224291215f10b78874c43f9e3f490ea78760c16ea3b490f45828b43da60c4b0e34825b27e930c01054485ec43b622ff09da4c7e8c16ea168b0f4582b4c3da6092b061587d8c15860aa298a4c75b4511208629f24c300415121d070b838221c2d561dab0435857ac2b56161b10c44912618020a8905038541c2d56086b05558206c3fd621889dc4c300415120a7b0f3d855ec2d561dab0435857ac14361fab10c4c2224291216410b788bbc24d1316ab0e834ea2610d609f114604ca26394a15ad05d44f22618861c929644c75b42f460ba30b218bac2511317a305d18208c14462f098ff18210c39392709858a87272761315d30f194ac263ada08630bd182e8c188616431284c88c43fc5390993048200a52130863062187c4c3be93e0993788218a5c1316ab040d8a7c24c131d6d0bd182e8c2c8621309104c5bd413ea0b130f964d02618020a890444852242de20bb10fd88bfc613921641050d8efc63b5615aa95f8c741c7e6216ab0b788b7c62bd608889af8c5df461823b6104c74a7c615120a690f34827227de3097d05b74bbc62b6209c89b78cf4c410c526f18f7d857ec2d561dab0e838781c59e317a305d1893c6188630709c78c218c14f61e7b0b55876ac3df60a070b838200c2f460ba306218d4c27ae32e710b014b5c610c61efb0afd85aac3b560a7b0e838781c7c612e71843187eb440e20a7b0f3d85aac3b561f3b050385c1c2b6a0ba304be8c1c610461fe29038c75b410c636b11ad885aac2ef61d070ff1829f4393a0a230fee4d6c63ada1fad0f9d8281c2b6a0ba30b3e8bac614461c9c9b58c75b43f5a082313188281c3c0e16ab0ed585dec11761fdd0ada859f4393920b18f5a82dba7e630a890e838221c2d56086b0af58586c5861233185d8827227a630ba312988d4c62f261fe29298c75b42f460ba30421884c63dba1c9c9f18c5e8c5c6326311b18c744c3fc526318eb685e8c17460c5d1118c7f0c39393c319fd082dba586309c905d88522248631fa30ac5824ac141a1cad0fb14ff463fba1c9c97e8c741c160e17070f838221c2d5609ab0ed585eac10d615eb0a4d8276c3df61d1b052d8236c3db61c7b057d8796c3cf60b9b0b0d895443c060c030f2985d4c29a616650bbe8247c156a0c0105448e94411121d091f08826343a62339092a8cef842c061e530ba98534c2cca091f055a8814474a31e710f78827c43f9e14ef04e1852b4171a1e0d1428c79b460a321110ac54814618020a89044487424131a1d311a488ce4613921d2912c882ea429422e6092c8c72243f5a08ad0ed6879b43a9a084b062587dbc15a61ed30f5987a2c3c92162d0aba4d24639121fa30ae4876c417621d4f0fb78760c16ea168b0f4582b4c3da61eb304958312c3c921e6d04b6826b462230a2d0fb14844615a6084a9f08c22243a12098d0e988a84274231e7d0e4e4a846391215c90ed882ec43a9e1f6f0ec182dd42d160ad30f5985c2c3c9217350f94874d277c31d6d0bbe87bf442c21d09055a895843a523ae104c78ed043ca208a50eac82ae4113214f69d70c72242d4a17b90fc885cd42e161f0b056987b4c146609b30a68879241422090f0ebe82dba76c316a50fc885ee439a217351560828ca6ac30ad30519495864cc21cfd0e4e8c5862cfa0b6e90b0c300439422e618f2c853da6cc30c5d0ffc4998615121d6d0431827243c521db1057282de418a616fd055287b742bba0a849fd0c75b410c6167d04be8850277430c0105448741c110e16ab0435823ac2c361dd105e882284744121a1860082fec7782086b045082bac3ba12aa1860082a243df615fb05fd85aac3b56086b05558206c17d60aeb14904bc8618020a890e8385c1c110e16ab0ed5821ac11d615eb0ad58586c52431dd105e8859043d821e110e8485aa413913a218628874242c5209c89110c72d42e693c218e4482a243ce20af10af88272429de15c90b0682ab43c9137c18f018c3042c053bc1854487bec2bf60bfb0b55876ac10d6081b05f582bac3a121dd105e8858a418a209c89360c2bc413913ac184258ab0615a6170a9960c30043d8215c10a4485b542fd617ab0f1d4a3063fd608889860c75b410c61cfd057e8727414fa1fe29da0c75b43c0616030f3e8f50639fa1c9c96a0c75b410c61e030b01879f42afa21418e4e8f90629fa1fe29720c2004391214f704fb8b60254830c010eb685fa43fd238009620c21ac2af5344186008741c2e0e16ab0ed58526c2b5609590f2c85fa43932164095c0c2004391208af05d78b60639021e4904e98e6062ba615b294c0c5b3429be3d0090c0c2a2410c6149b0e4d82a6c2d5609ab0ed58206c18b61d070fcd853ac3bb625011e8082b94114a14a504e487f8c2a22157d0ae885ce43fb13d01843185d4c11a61fe29280c2a2410c61fc504128219413921fe30b2882bf42b713a018600875b412b21e590bf487fa4113214991c00c7274500316410abd821ac3f55) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x15fb0b4d859043f6209d5182687ab4295a16ad0a778d53415a6084b04b6830b4639228cc9666c79243ec61db30be985caa519b0c010fd6829542b6a14f7044a825643bea081904e082864146a3ef10ba14d53639120a890fd18218c3ffe1eb30b858272c12561e490fb185724102609c90ff18ca243d2215510b9a830e411f9304d843187ffc3cda084b056985c2c13961d35059a85df43f22098f047e851e4152608031f7887f8a431b15c91fec4fa36111234090f38853bc295a1e6d182885832451b1c690b524f2362d4a1c690e4485a943ada1fff0a7b879e4534a16ab040d8c85417d617eb0ed585eac2bf6169b1b5282564163208990e4c85a643dd2098f0fe7872742f721e250b2e830643fd208030ea78243c2efa0ac50fd287bcc13e615f305f982b4c3da615d30be987acc3ae615730f658582c3c9615390baa825b43cda1f290ba88792415b21e2d043e4cbd661ea0889190a873c410363f310b558281c561130f58af587fac2d56086b0e838541c56113b75860085ea411ca29f1040d8286c2c3616ab0ed5821ac2bd6149b0f7d8281c2b56088715848247c6c6a30750b204f1d618021d6d1b5282a842d3227090e6a4c1d618021c890b52875b429ee36a504ac82c64394208990e4c85a643dd21f0904c787f3c393a1d31043885ee43c4a1fe90b2e8753c121e0803056285df43f4a1ef304f9857cc17e60ad30f698574c2fa60b330eb9873cc11e6160b0f25854e43df20b550f3687ca43d0614a312188b8d611e20b049b1ac72242d4a1d6d0fd887c243ce214f71b528256416321ee90bf4820641432090f0ea7872743f720ac50a4c857741532098f040187f3c3c4a17bd0fd287bcc13e615f305f982b4c3da615d30be9873cc3a66157304798582c3c960b05056c82d5412da1fc90a518dd563d621ef893aac7ad42e2a1cd51eaa87c343f693d55843187eb444113555932a8239453e2081b050d85aac3b561e7b1f72853da4cab0c01054485a943f461c691a0a8c394512a16ab0af58281c111214891a04879c417621fb10a77859042b561dab050d85c1c13922b0905788247c3f9e09c30f068562c3b160ad30f698212c1056152b04b6879b415461cad050987d8a512b0c010555859043f62148905f585fac3b5617ab0afd85a6c29ee2d158eb6879e46d4a09590b018286468c92115850987a4c3ec52e158eb682b542daa085513844a8561426092c990ac2a24111214890e7888cc2682b0c010544829ec3cf6157b0b55876ac10d615eb050d87eac1112148905d887ec45bcb09c90e78859024bcb08751ffc85d543d4230a490f2c224c14493ee58eb68526c3df62a649372c300414f6157b0b55821ac2bd6149b0fd58522412b228e58ee08590261cb3365053d879ec2d561dab050d8a7c4534a14f699b2c75b44d4a14f70f3c8bf44534a16ab040d8919417d617eb0ed585eac2bf6169b1532c780c2c0636a504ac8597468cb15dd0e4e4919618020a8904448522439e21ca10e98827246d4a3491054d85a6c123e1dab0bd5857ec120e36f10b014a696180215eb0a4d82224394236a58f3c879624d4b1d6d04728a7c4103616ab0a7b8526c3df609590f2c8d9e43c0530a58600875b4418a14ef1d7c85ea43cd208e514f88206c18360a1b0b0d85aac13561dab0435853dc2dd615eb0a4d8281c177615ab0e5d879ec110e09590f2c85ed46292091f15e28590474a216990f84872741832167095e2c30042d4a1d6d0ee085fa4143208190f848243c393a1d4f0af887ee4293217dd05ee82b143f9e098f0a46878943f2208ad0fd282cd455821ef29062c5a9438d21c890b5287e8c3ffe14ad19c2879b410961e4b056985f4c16661eb30b858562c1396092b05f982cd42c1a0a0d059485a4c3ee21e490fb1823f43c4a15c5051c87e92408b0ad50b6a8580c3c0609dd052e87272570b16ab0f7d4ce16295a3e051d60879b25b0b16a50fd18254c2aa61d530fb18247c1256152b056987b4c1816168b0ec589c142a0e086b0ff58a2143d4217549442c222429121e710e988583428da15749382c5e8c17461c830461825d428da0a0c9682c7bec2bf616ab0ed5829ec3a0e1e071b784f816295a1d349702c2aac2b561fab0b55876ac10d60a070b83855ec6de1340584a98554c3ec6092b05698302c2ea93ff98e4487e8c1816160b05698574c3d66092b05258fbe412da1e6d1cfcc58b4145a31f98f24826b43ec53ef98e4485a943f5208690f244ebe62d4a1d6d1adc827c4111215eb05f585fac3fd616ab0ed585eac10d614bb0edd829ec3a0e15fb0b4d8541c2f6a3149048f8754c74f229c918e4853dc12b21e591b3cc59742d321c9c9d3cc218c2efa22190ff18204c63920c010b528aee415a6084b0a7b871a43cb21e6d0550822b439192bb98fd185c2c12561d3516dcc5ab43ec535b98b528ee2448923e4918a48247c3aa63b9918ec8e7642efa3c311e5c882c43c053cb9860082a242d4a08630a3c877f4131e0b6f0e348bf643fc63e390b2082aac2b5616ab0ed5857ac143608890a4485bc43a62349104e44f8e6151232c10e8a85b5418760a3b0f1d85aac135617ab040d85cec2fd61635044485cb47fb316f104e44bf663f460a930fc885cd42e161f0b056987b4c1096152b1888825b273b33759116c82dba63b30c01054487bec2bf616ab0ed582aac10360beb10c448b6618021eb50ffe87bec2bf616ab0ed582aac2c7616410e8a85b526eb31d6d04318d16428f21e7905fe82dbc12fa167d0ff18727412461f95056a830ec3c7616ab0bd587c6c2ef617eb0fee822242be21e989a2cc75b416de1eb50b3e8580c393a15fb0fca876ac2c760ad49dccc30043ada086310e4857ac3bd60beb0bf585aac13561dab0bd582aac2ed6081b04cd8316c2cb61f5b0b6d87f6c29761dbb0a3d873ec100e1687048d8756c390e1ddb045d857ec2d3616410bda8bba464322a190ff18c72429ee09590f2c82864393a09230bee85a3274330ad304954a8667de229c8990ccd064443308630bc98214c1519) (ReplayFast.packedGroup 6 0x1dbd04014f64e3ffe1d3f0a53871bc187e3da317498e44c7e2629f09749c300410c61ce505a987d4c3fc61d070b838221c2d561dab0435857ac2b56161b1d614fc4e1436161b0ed5821ac3cf62f229589c29ec4dca16ab14d24f44e2d561dab053d8781c6cc539139a0a8930a52271fff0fcf822f42ded3e138fff8299c117a17169309c2a24111214890f7882bc41762352d04e44d04e18021d6d0af585fac2d5617ab055585a6c6d4a09591df1c7264153229fc99f1c76ac3cf523e38530859027bc70a89043185d14118a3e229cf1c75b410c61f030e6b8f68c2f452ee384a185e8a6dc7149b0fd58d5f275c71d5b06024ab8e39ca2bf11e8048b8e2be234e29e71c55f4104a1fd89a71c748c3e4a1c8505728771416f120e38b048d8f439a12f638431829ec3cf638f10b55876ac140e170705d185e8c104636309cb1c57c42d0929638eb68207442c708630471829f4664536638eb682e8c674617a29531ce84410053263860085224111215b11a31c7bc42c81246393048580a70c71d6d0e8382c1c2d5609ab0503827ac174617a305f88ce8e2c8623a38b11872727b470c0105038541c2d56086b05558206c3fd629f11d614ba8e18020a890b18878c43e112aa38f7d857ec2d561dab0e838781c561124a3840d8586c2d56086b05038221c62912f2384438ac226e471d6d0b6a82b54162a22829991c5bf4100523238b55827c45be12d238fd889d543e11252392618b22453e2262d05034848e2f5609069f11c553c5c470943043885e8c2ff22a238b03826ac3ab522238e4485a943f461ec504e28b332704716ab0b434a08e3a861c929811c7b143f4920238e438724a7f871c890b5287e8c128a15450fd24af0e2a0e3a89122448f0e3fc6154316e1c54b4392535c385968724a4b8715d30e594e70e1522152894e1c7b1414221cd890e1c55b43f4616bd0f5e87cd24d871eb51cfe4eb0e642a2e2c9561c30ec3c7616ab0bd58741c120e2b089261ce5b461ea334306004c30e3f460863045685ab43ec608130ff18ad0e1046165299a1ccbd45c5923438af987e927a870a330f1982b4c2ba61eb30e598a0f262871c890fd1828b42c5a38430f248960c3d661e930569822cc10561e090f3a82a8a70871c890fd185ca4135a16090fb18e8641165278394f88ee0e642a340895c1c75b479062b0291c1c741c2bf62d4096c1c7fa43939358384ae872724b071c89170187e8a530709ab0fcd4c60e6d4a2183947e825627d0708010b52872043b223a838468873443f7216109141c7e5439393c838b1d824ec3b56086b0afd87a6c54c930839dfe857ea410709230a7e8594a5e0708010ab68779417693b0385168b40a5607094d0b6a83004129a2c029681c72243f46162d0f24876cc2d5a17d30b9587d8a5c070a2d0b168b3324c0717d30ed94e80e2d561dab0e83857ec67f93c038b6a8b00e5c2a34038b8a8590248070ad304594e00e2c12280385b88720260071dab0b1d4800e39a20ad10ac88284418222e409dfec76ac15352bfd8fdc8734267fb1e031fd08580a7bfb16a50fdc8b5b26bfb09690e8882f4273fb15150b6a4a7f6393a31fd850c8590243fb16a50fd18254c2aa61f62937ec2a242936169b0b5585eac103617eb14f8827242de20888947ec30043ada1fe90bf48bdf6393a16990b2049df61466093305698774c1256164b1bee825b26afb0c011b5282564393208190b20485f618020b610f30859026cfb08630bd18b8145c620802993ec7d3446d9227d840082b4439a21d410b108720270fb0a3304598ab7260fb156d0fff8582c39961f550baa826742c792bbd8ab687e8c29da1ced0fb14b6f6100216a50ab687ffc2dca1ee50af2877942fda1ec70ae38739c2dce1d37045785bbc2bde1def0ff78307c143e09010e8087db415da38dd052b851a4567b3ddd1c9e4ccf618161e0b05698774c3d660ab3141e4e4f65c7a1e6d05258574c2c161754971ec98f42ea9363d9d84872ca4c7b0c0b0b058782c15a615d30ee987acc14960ab304b68a0f639121e090b0482f242e521e489beec72243f461ead0b568cf763c921e2d0fb14f7762d4a1fa304a98554c174a1f6318eec24ac2e560ad30be9828cc11661db3156ec78242c1222dd8e448734415a20b290ee48792271bb16a50fd185fc4451a34051b368ad7442b9275d8e9e878f439392b5d8600875b451da16410fd5853dc10d6093d059e855ec3939215d86008d67451da16410555856ac2d561dab0f7d85c1c7a023b9d18264917639121fa30f59824ac3c921f630b1685a0c7ed1279d9bb4825d2773b17551ffc87dbc4b3a1d4d0a56853ba6b3b0c450a7b4967610ea0c0114768590415561eab0ad585aac13561dab0af58746c143629f11e8e4b2761722349d850887922493b1ead0f244e2762d4a1fa316b6878b41466093305698774c12561df30fb18764c3f493d1d8e4482a242d4a175506058282c2c160ad30f698574c3d6614730bb9873cc2b16092b0e9987ecc11e61e330525825b43cda08ad16b685ee43f721ea50ad28263c2e3215e91b7685c24176209c90e94822943c920ba90fe487a4411a136ed8fd1879c478421fcf0f0282c142af21e930fb1878b4142637549476c758429ed30ed86058582c15a615d30f59878cc14962b6d84b68b5b43cd9236d8fd58b10472d92d6d8e44873444cda0ad09cb6c2aac2b5616ab0ed58281c2e0e2b089b36c598429ed266d8f948e9b63f921e489536cd55448da226d8f3d8d05458db1dab050d8a7c248db3b751e4688a3416a23a2d1a968c72418021c8905448fa342bd61deb05f585fac61ea16ab04d5876ac2f560aab0a9d8741c2e761ebb0ffd822ec2bf6169b0b2082754609a1fb10f56852b429de16f104e4857243c921eb305698212c12da0c2d14664f4b62d562d2d850382e8a6a5b0c01040d8286c2d561dab0af5856ac5c5b14890fd8859024c5b16ab040d4e8b6180208890af5877ac17d617eb187a85aac13561dab0bd582aac2ed6081b0a8d854ec3a0e173b0f5d87fec1176))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17a305d18290c60e12d478bbc85fe26a8f0c3b0f1d85aac2f560aab040d85fac53e22a469b23c30943925264795c38218a748f0afd0ff14a91e18020a890444852242de209f104e4856c42c812847843185e8c1746084318384be1e140e2e0915e149e1e3ab20ab89dc3c2cb413912b878bc98214c291923878e95887f27b0f0a4504ac8dbc44b0f21230b4d4e61e18021d210b90856e2430f16ab053d4fa1e4d123d009743c72046d0f1cd304e98ea1e15a615d30425856cc3a562c8790fe8d21e620e096c9243c584429a1388798ee887f2510f08010e448212c2c960ad30ee98734c3d6609330e408792410220ad09683c58d46a0f1e030b9d826ac13f5290792e18292a620f37dd0f364841e4d120a069f03c2b4c125621fc9b03c24cc7a861dd30b25879b2640f16a50fdc855da780f0a890e5487aa415c924079ab0875ca700f211104b64a01e3ada08630b218310c42812ffb85448cfec3bea1e29061482b9267f70a890514824a415c92dfb843185e8c17462609062185e4c3cf61fe3177dc76ac2e0d36fb8b5287ee42f720a0e957dc5e8c4c1209430b21829ec2d560b1b0a4d8746412b130fb85a88e9ec7ef7237b17bdc281c120e16ab0bd582aac14f62b3a91bdc75b410c60ba3130485e4c72f71edd053d859ec2d5609ab0a4d82bec4cf73a010b7e4e9ee50f60a7b0b5582c6c29360a0704ac85e8c1286309a943dc75b43f5a26090f038241c3b5617ab045d857ec2d361e3b04ac8da9478ea15dd0e4e8597451a531bb8b52855b43f4615030e8185c0c149e1d2f04e78523c3c4a0ac50482853e439e60ad30fb94c2ee2c96096c905dc9824140e09070b5585eac15562b3b8b4d8c60a6677383b055748cee3ada2e3b0b038241c135617ab0a7d85a6c42770b7d0b2e825625c7717a305d18d98c591216430f9182df42d3214fb1b52890ee13561c9a9c1dc30042d4a1d6d0b5a8fe6c3c1e2d9b056282a043c821fb1044a8a16c100616030b3e8775449b61c9d053d825ec2d5617ab0af585aec140e0abb0f8485bd41746088d0fda4936e3ada375b0b558526c140e36a505ee82e8a6eb708010b5287d6c75d61e8f0fc88916c2f9e1e251d2d872042b421cd110adc24cc46a61dd30aa98996e3be61fa49d2dc5a9439a609d305698574c3de61d2b19294916e153216230a424a16e3df615fb1e8989daa7f371d7d040187bec2bf616ab0ed582aac14f60a9b18c14b66e18022c1b0b5582aac38d6176b062d852ec14f6164117758826c13f615fb04d5876ac2e360a9b0f03825642f46309b8b218746241371d6d04018580c2cfa15d50eea872743aa216991b528726c1536169b04d5876ac2f561ebb0eed8241c15ca0ba31644877743f6a16a1048485bd258371d6d058d8526c3df6095904018806e2cba1d189ff5c30042cf6157b04d5821ac14b61fab1775859027bd71fad0f0187574162a15b49cf5c75ac1636179b0e488d94a7dd730030afd4bbae180209b90a5085ae275d7176b062d82544137122eb8eb68590c392a167d0b2e879f42f46160704d5851ac16d616910fe049dae3df615fb0b55876ac3dd60a7b05f58781c59120bf10f844a5ae45e63e6b0f538e78a7cd71d6d043188eac2b7a1dbd0f938787415c63da305d18a1ac1006386b8f3c82fda50d71efb0afd85aac3b56081b040382fac4f0626130f914ceae15a61ef291d5c3004151208631c89857843bc20be10bf085a043b021d490ba48be2c6c962ac3187a8aa8c1112148904388c52c56120a070b038781c120e16ab04d5876ac2f561eeb0f8d876ec2e361f9b0b9d87aec29d61ddb045d85a6c17e236cb04718310c70563c2b0b234c8ae3902222b85698734a785708630f3c8200c112628b29c15c75b410c61fad0b23879e412b236a50ae88f38c2bba1d990e8c8c3041172155d0f0182b9429260a35057a856d43e1a1cd49b65c218c3fc608231e658c0cc6d4a16469e65c75b410c61fad0b23879e412b236a50ae88200c2c06165d0e4e874642fba1d7d0aec82b9414a6148d0ada87dd439a9294b8a52826e262971d071c3185aac140e2c889b25c218c14f6167b0f3d85aac13561dab0af58281c13d61707044485e8c174624f105f84be2e10c6320b12c5829ec2d560a0711c5c5e8c17460c43061187f8a4b1730f51b318222429120a070b038781c2be208710b55826ac3b561f1b0b2d87d6c28f616870fcd82b6c3bb60b791385879e42c8d370b8e4987f8a4e1717c70eb68218c3f5a380b0ff187c9418460bad0572852142ca60a250aee8fe8415fa1c9d04cc87fa42fb1320b8e8385c1c2d561dab0503879ec6cc5380b8eb68310c12fa152d0bd18e3c4140e1607187a8aa8c2d5609ab0a448200c2cb61f5b0b9d8721c10e20a350e4982de43e2a08650e4e857743dba14849179c300415121d6d05328559411ca22530af08778417c21f270f5385a043b02164713e98aa8c4d660a070b038241c2d5609ab0bd587c6c2cb61f5b0a5d8741c2e361ebb0e4385a6c12b236a51dd982a64393a16430aae8306416f22cd30e428308c42653bb38eb685de45c4629b318198200c2cba1d190ebe85f1a53670863145987f8c18861c930a9685f1a4d671d6d0bd182e8c561216430e83872742d560bdd0a4d8da925167086305038581c120e16ab04d585eac2cb61d070b8d87e6c2d3617790ff1825645c463ce3053e8746242671d6d04318d98c140e09070b5585eac39f61d070b4d87f8c6d4a1f19054c8858c39393033857e853f43b313fd38f3687d8c7432084a93e9c75b410c60a7b0b3d879ec2d5609ab0ed58526c140e089b052d85c1c6d4a17a305d182f7418861fe3061185e4c13721d989669c57c412121fb504fa4e34e76a61fe29469c56d43c0530d38eb68200c29fa1c9d0b2187c543ab93b53862185f1c12fa2dc291a9c5a943f460a33049982b4c3ba6092b0ef9887f43ec615250fd24d94e3ada1dd90fec859742a31325390fe87e9244a71d6d04318e78c7b4629f1040d8286c2c3616ab0ed5821ac3df61e7b04438ac242b7a) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x30cf1ee78ecba6ddf0801157b87344555e0ad09977c20042ada15b70a3b8780411da256f13b74a3be2fe6084b048a825b45edf16750f044ddbe2f221e4893b7cc35c3c1216091b3785a943f72234f106388b724adf08b30e5982b4c2ba61eb304958292c690d366f8f0485824469e0ad30f59889be68de1ed306258e93a68df1c89061987fcc122a1f310f2485844165208d09bd7c5ad45b5e3baf8e698274c15a615d30ad98e1f25b5f08011957872cc156615d30ee9878cc3c161cd1056887d5411aa2aaf8f108fb3a655f1e090b04889f43c6615d30b058acba715f0a89043182194114a14a504e487f8c3a5a3c889d97c8cbc565f1f5513e782352465f0c0b0b0582b4c2ba61eb305258e93a525f0a7b0f3d85aac3b561efb0b838f40414053a2f8b2d87d6c2d0a1e8504c282de2585f30cf0faa823547b9e27ce9417c55b417de161f0ff64ff3e2ada0903051f87fb24f9f08010f04858243e8223cf8490872027b9f1cb30ae98292c3cda0801049a8565411a23ecf8ba0872025d9f08e10b90829624d9f1d6d0f7d827ec2d5609ab0b2d829ec3ab61c9d0b0c82d0c742d30cf8e698274c7e9f0ad30ae9856cc6c9d274f8b05898f42ba60a4b0f3648d3e116617f306058212c3c1208d504b6859d45e1d214f9483879b27c9f0b110ebe820e26c9f08b304258e93e7a1e096c9527c30041556099b062d859043ab22eea9227c266c18b61d5904dc4c13e1512166904b4827225f1f08eb0e7585aac2f561d0705ed8ca3a471f0ac10eec4f63e561e0c0096c7c26a42ca5358f8eb8872024b1f22b70adc4e63e13360c5b13c34c63e2cb61f5b05bc852125d1f0b250a424da3e13921fe30411856b42ca5328f9e8082b92451f0ad304a54f23e10561e2b056985f4c39a61eb30b598823e3c1230570b044bc3e10021f41048a49c3e396a09950faa4ac3e2e4209989987c2f1428e20c049e87ca0f43cd92d0f8b5187a8c298616830fb14a43e1112326313604843e2bd60a1b0b83874247a021fe3057887c9413920bc51c7b4b03e14f6157b0b55821ac6dc5280f8eb68218c2b7a1dbd06014bfde43422aa09bfbc30042ac223e29dfbc2aac2b561fab0b55876ac10d61efb0b83855ec5a8129f78e4487e8c3d66092b18fc4bbde2ab62177137bc2d0c18093af78a8987d8a55ef1cd304e988bde15a615d305198212c2b662b6c9c7bc29ec3cf616ab0ed58276c1436377794f882b924eef084b05698242a56ef156d04258292c15a615d304a5828ac3fda0c3d0f6185a8a42ef1d6d0a4d8556c14b21df90a4c87c64393a177904bd8b1de2f56095a9a3bc30043ada0ac10e608296429321f190e4e85de46cc127b78b268293415ad2bb79d2d87202676f2b570fad48ede52ae16a49edbc56cc3c912db790b3830026b6f0c010e6085b043be929b786008758464cd21b786008318412c216409b5bc5aac3e7615b49d5bc59142f452ab78431859147c6122b7986387bea796f16a50ea982e9415ae156f0b9f878fc710d20b78eb68741c2e0e16ab0ed587bec3cf63d410b0148cde2b563d37977d8f4025a6f09a50ed282e9443fa3a5b049585cac15a617d30459876cc606d3a3784258b0dc14953237850385c1c2af63bd6961bc2b4c2ba61cd30f59872cc606f08010e44878242c121f310a588de5a77af0a451b3e4af5e14f61e7b0b55876ac140e170715a34975e18ba1c9c9cebcd8f43c1129d784b6879b43d5a3b029f6bc73442f221d911443825b476061e6c996bc300410c617210e908e61c3d7214a511938756261af09331b038774c61752f578f248dd5e2f221ead10e14ed5e3b762b578b558281a66af39570a7c48d5e2b5a0afd15a14b55e12960ad304654955e296639578f69823ca52af0ac5046c4c55e175209c890abc291464fa217c972bc200439121fa30fb18e96c1256172b0e4082b4c2fa60a330ed98e31c39a13057840087224116217311bcbc720412e21e489dcbc5d9c2e5e08571fe187bcc2be61df305698574c3ba61cd30e59824cc5d2f1e09113e858224d2f0a330b1982b4c3da616730ab98556411b134978544875b43ab23d1704dc85ae412a20aa90a4c87e6412921c9d0572829f414493d178eb68218c294a08a50ff18254414fa3bc70f5c4f85e11a21dc904d84d85e164a08a5160b4e85e100a0c0504c285de2442f17970f268773a582f09c90bbc851c42ff138178ec887202502f1d910e684c05e13621e08900bc218c3e261d13057a4df9e3f4a27e78f2585f4c17e52be7854487e1410e20ae50b8482f147fb125e7857e873f43fc61c9d10f3ccf8c2e0d3ee79a83830d25dcf16ab05554db9e150e1df50ed5826ea55cf14c10b8482c842c813ce7857e8529410060ae50efd85eac17b530e784ea828d241cf0c01043185c843a423987055c82bf43ab22367841287f8a7acf0c010eb685b043e2a16410e4e873f4730d21678b908748415712e678bba828d26ccf152d0aa183094104a22669933c59842c8122678efa828d43f6214909a33c218c3afa167d044985754144a174317fd4be9e10d608869bd3c75b4155615ab0b55876ac3df614870b838200c4b4f3aa71ea04e69e124a1e4894d3c5b4c13a61ed30ae987c2c3a161ed50e9a4ea9e10c6167d040182bf447853ca78e96854a2594f1f090bb282c22494f16f10f464e29e188a35469453c27c4391930a784d58721a414f0c0111368f1d4504d37278443821ac2c353b27840182ce417b13327840188c9e2afa1fe29e93c2bf410052d278a448222417623fd89c93c75b46d4a09590a4c8b60a7c4f0863053d859ec3cf616ab04d5876ac2f360a5b0b838f38c3fc63827857e8a52a504f16411813c2aac2b5616ab0ed5857ac143627829de3c526439392bc78a4d85a6c4dfa16ab0bd5879a41556081b0bf58a91a638f1d6d0555856ac3f5616ab0ed5821ac3df617070abd8f40454c52cc78b2d87d6c16f208849c63c26443c9128c7856187d8a618f16ab062d4831e15a61eb29fa3c79dc3c9a1e969ba3c3004178217c106024ad1e10c6) (ReplayFast.packedGroup 6 0xa7b0e83827ec10b60a870e4e82f64754e0b58ba48c75b410c61f030a4187a9c2b9e1dc505f482fe42ab61d5b05ad85aac13561dab04cd8726c13f6085b052c82f64764e0b58b588c5a943ada78e128f0984443fd20be90e4e8753c168e15670bcb8253c299e22172c88c29ec28d254e10b5587bec3c0561118b529b0443a9e0b470ab385e5c2e8e094f0a678885c28d254e10f018efdc2bf67c110ed582a6c12b17c118f508dfdcef816c11860082a243b8a6fe133f0857843b0208390fcd826ac3cd61c9b04fd825643c0609b504705bf863ada1f110e3896e84107167e1860090f842d56166b0a4d85e6c14b209591f278dfba87c30c010eb682aac14f616410e4e87c5416861d5d05bd826ac39360a590b9082562a3c30a890b52875b410c616cd05e6820b43c4e0c170ed785bbc16ae14690f26953843c061efb04fd85aac13560a7b0b9d872743e2a1fd4aa70c52d4136a44e1843095f02f1c30a890eb68218cfac20bcd0fe68549c3cbe1ccf0ea68771417d208712cd08a6dc12b2149b0e4d85aac13560a7b0f5d872743e2a16f4beb0c75b4d2c21fe905f4872742e8e08cf1520875342cc2226cb4b0c75b410c640610ba38233c3a9a7f2114db8598415561eab0ad582eac3f5631c70b55826ac3b5617ab04358526c13b61d7b044d8236c1436170704ad855ec14b229f10e4e87c543aba15430ff188b8c60654061860082a243ada1dc5043889b3cfb4215e105f087f64b743179b042d85aac3b560a7b05ad89bdc39397da1acd08a6dc12b21c9b3f10826accf821c873cd0c54b4504559a18555856ac2d561dab285054686178e171f04f382cdc113e0b1f054f82abc2ede169f0be387c7c2e6e15e70ba782dbc395e1dc505f482934be421d4d04389fc84536e0aab0ad58efdc638e16ab0ed5827f4a143179b177b8766ccc417f2195e382562be4316a50eb68795c28d24fc1381099084393a0a9d0f3e82d0c180a1d3138908256429361c9b054d9f8842d5609ab0ed58206c3f3615fb18278ec9c430171218f508dfdc8c4214b51dfb5f88629361c9b0b55826ac13361f9b3310c2d6417b146218ab68782411660ab30b5982b4c3ba617d304a58782c3c561fed061e87d5415ba16a2b210c29ec2af616ab04358526c3f566fc0b810c556c3ab616ab04d582aac39366fc19bfb825629f8308613be0c5ad4af83274f236059f063ada0863177b85aac14f61d070e4e87f8c3cfa3d26a1e0c75f43d6a1e02aee0c7ad42a2a1d7d16835d7062ada1fa3058182ed28b831d6d0f3e875f42ede0b1f0f4f8747c393a14d3052297b062a9a2f62b760c20443c914ec1840087824de821d41046851b062ada0a551cf7820f48e021755046e975048e8230d726609430411a14cc18400872243a8208110f0487924396615d305259c3063d5a1e6ca860dbd04396615d30525824d43cd96f418e44878242c120b310594879228e8308010f5982b4c146608b30425879b43c121d41049a82342ba8375410f5997a04700d7541b3c0825b410960c4b05258592c15a61ed30ae98774c16661cf30495830cc3d961f2b0e598732c126608010e4485a942ada1fa30fff9dc043c1216090bb4823a42b6e14770a80823b445ba163d0f52856943f72147d3bc08234416521e950a788241429460ac31d7b5de0639121dc90b0859e06391230d718678d93ca9020ad30adb851dc125652813cc0823443f921611061987b4c29660c4b1e875e6063912518105e4878246fba214ea8c0c7224dc021e490f94879b2bd031eb30569820cc146608b30425879b4391216a50f0482f24e50309351d4154a06391216a50fdc8f7f439a20ad10f3687f24dc015481840085a94390268810f108aff2d10308010e449dc04390214b30f1087b4c11a20c330fe485842ee030801186788f3c2c1147018ab683054133a1655186b9b402e60308010e44878242c12208f0b108f85ada0316a51fbf930043f721cd1056882844dc02096d0f368b5b43d660ad3045985fcc5ede0914b700c722410960a4b05698574c3d661cb30f2482ca42c114a018e44825b43cda1fc916b6858443d660ad3041953006100230cf1eff82b4c3d662dff0e40856dc28ee33ff0a59872cc3da615d30ff98292c122a3bff84b68d7bc3cd933ff8f04889bc2c113dff84598a3ba5bff08010e448dbfc3c12160904b8858843c921dc904684dbfe391214b30e5987b4c2ba60c330ff98292c122a096d0b16879242c22099104684fdfe10021c89054485a943ffe0a010f00879043e8217410b0a8230415a208d10edc87a942b4a1fb90bdc87a443c1208b30a59872cc156616b3056987b4c2ba61dd30be987acc28e617730e798252c125608f30f658292c15961e2b04b6879b4185a08ad0f94879242b921e2d0b56852b43c6a15350e3e8aef47f9e282f0b1e85c6467de37dd0e5e85c9c2a2e0bb704378737c107e1df7044f8213c3e1e095f05cf875f42d7e331f0567823e43df21d790e418528c160a1e7110ef85d943eca14650f328cf7c7fbe16ab040d8546c62ad3fdf8eb68218c3af61efb0a438757453bd33df8eb68218c3fd23b9f0b5587bec290e29df84018724c4bcd21df8eb68867c3fd23b9f0b5585bac293616bb05388e8043bea08bf0afa82e643a1a150d0adf852fc137e1cbf0edf85ffc177e0bff0bdf877fc3f7e09ff043f85bfc28fe1cff0e3f823fc14fe177f0f3f875fc2afe097f05bf859fc3efe0abf0a7f8275415fe1d3b0f7f876ac2bfe1e7b1ea087afa773f0a890eb682aac10360c5b053d8272451fa1c9d0452873f42b71219f860082a2410c6301f0b5582aac1036151b062d8741c2c8209c91e8082264114a0ba9052c856e42aca1c9b057e826ac40461fe2998fc3004151208630bc28771417d2301f0b5582aac10360c5b0e838590413923d01044c8229414b215b90e4d82bf413561fe30e438a08a603f0c010b358526c5d9e3a009bf7c5c8411c127ef8a4d85e6c764e0a5899f7c55b43f4615030e8182a8a6bdf162d05168a7da73df1f55046a8cbbc61ae)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7e2104d5876ac3f3615fb041c8300c3e221cfd21f05a3a61802166b0a4d85e6cb75160e9843182f1c2e3e09e7055785dbc2d3e17c70f8f8579c2e9e0b6f0e5787f8c17d20a4d0e8385c1c2d561dab0a4d856ac12b229b71bfb88a3488e179698eb68218c82d215bd0ebe82934acd21d1ea0b4da9a4149a66692b348747c3d5e6c68ab34d92a4f0e166698eb68547411de64a93fa85a9a63ada08630ede82ef42d9e08030ee282fa48b216c69ba4882934c0521f4f041382f9c17d20c01301485abc3ede159f0ef387f1c3e9e1d9f0ee290ea42d56166b0a4d85e6c99125ba9852c825647c9e083929d4c5c843e2208e0a1d4c5a941556081b3f548255c28d245a93e08825628b531c9b054d826ac3b561f9b0afd8f93c3c0614b522705faa653e229b71fcd8256439360a9b3f10826ac3b561f9b0eed82f643e720ae4a954c30043ada14e90e7482ba42e6e1fd7052c875f4d6a164a985448218cae5217450a6285b1c29ce14af04b78553c155e0be90ebe82f64b5a27950ab94c3004ab925dc90ebe980a42dca09c70ee387b9c3dde09ef05f7856042f020b4f0ee282fa4cc521efb04fd857ec2d5609ab0ed58206c13361f9b04b582a6cd4523e4f04ac8a7c411c166298b528780c296a1c6922145a8a613f615fb0efd826ac3b5617ab0fcd82a6c17b60bd9052c82b943a720b58a214c200c2efa1e950a568ce143cda27770f6a580a618020a890eb69af242c6209310464873243ace1dc505f496b44ed216bc985449d7242d92174705f496b4480c26c10aee4c5dbc2f8e15e73ae4df8248b9155c98b4f875f4e92145c98eb69f3243cfa1d7d0e4e82f1c2e3e09e7059b8227c153e1f1f0ba782dbc395e0a7b0abd8771417d216ab043597c8429361fab2164ca6dc12b17cc9ac648733c3e3e51e10ee282fa4dfc24c890b5590f82b19316a50eb69b5248e921fe905f4872743a9e0b470ab385d3c129e14cf2c8885e5a8e93611105e385c7c13ce0b37044f82a7c2e9e0b6f0e5787714be416d498eb69b9242e9e1dc505f4821c4b3424c8914db85aac12b20a7b0e4d8727413560b431d715b92615120863284490184168e156705678273c129e14cf274482194104a1fc52dc48a6dc2cc20aab0f55856ac175631c70b55826ac3b5617ab0a4d8226c11b60a1b0b838256c14b209c90ff182de42f263033057887212b71316a504318fe6c12b2149b0e4d82a6c2d5609ab0ed58266c3a0e1f9b0afd87f8c3c060afd0a5a82a3c16b217d90fc8871a42f721fe12518853429d131d6d264485aac15560a7b0e838a6dc393a31830e4d82a6cfc4209ab0ed58721c2bf63aa6a644c526c2f361efb04ac82f644fde29b705ac856ac3b561d9aa844c30043ada08630ff48a904393a1661053d859ec3cf6097b1fcd85aac13561dab0bd5857ac293609db0e8d8236c3db60afb050d8256c6d4a3a0114f88528439421d090b7e8998418a6085305d45f8262d4a1d6d048e9b3c42fd20be90ea782d1c2ace0acf0e678273c2e9e094f0a67875f4d06241f10412854b4efe216ab0a4d87bec10061e030e7e85774296a0a8f0f2c87a8438d217b90fc8928c439a177f1860082a241556081b04cd829ec2c8229b714f88c60c7f361c9b0b4d873f4135617ab05ac87e6c390e17eb1e718724c642a08910e7a8272439e21d08a0f8c300410c66af10b208a6dc2d323f9b1b52853f429365af1934487f8ad5e308630555856ac2d561dab0f7d85c1c7c820802b678c218c96e25ad124688753c168e15670e6785d3c129e14cf04d587aac1836159b0fcd82c1c93a208250ff1853f47f367b7194db88a34f8221796a5b8c5a9410c61d7d0abe82f1c2e3e09e70f8f85d3c16de1caf0ee2936c438d244710438989c42d560aab040d8596c3a0e29b714f887f8c12b21c9b054d826ac3b561d5b0eed877e415ca1f250bbc589c62936155b052c825643bf20a9914db85de458ee0baaa238d3f043cad78718b52875b4fea2091d0a8e87474ce620bc70b8f8279c163e0aaf0be387c7c2bce174f05b7872bc3b8a0be92d68829342afa78b10f2b851a49f824db1b810916c42d561efb3558516c61512086305558206c2cb61d071bfb8c13c3fc60959054d876ac3bb60ae50f92872942ef209c90a38877e2d5631d6d0a4d85e6c14b209590a4c857746fee16030ad587b443b561dd90ecd82d62f1631d4d04389fc84536e0aab05d585aac2f56149b0aad8256c14b21df9054c85de2ce631d7d2d688753c168e1567056785d1c3ace1ccf0aa78273c119e094f0a67829348fa217e9341887534e2621efb17049b0c2e26316a50eb68200c3c061cfd0aee852d4151e17b90fc8871a494621cd10f508af1c6d494a318519824cc15a61dd30f598592c4efa1e6cb618c7bec2bf616ab0ed582aac10360beb14db8ee0ad0630c010b5285e5c28d254e10f018efdc2bf616413e08876ac2d320a9b1b5251f46151208632468826ac3d560c1b0acd87e6c160e49d10432820943f8a1fe304e4853f42b5a080310418e08c3df549d1860082a2410720bd90f888224416b2164104e4873f429321e5104528963c10055ad1860082a2410c61dc505f4923441356159b0fcd820e417b215e10a6282d6439fa149904018c20c14b148d18eb68726c13f60a590aee8200afea30c010eb6946843afa73510a74873a415d21fd7052c9ad463b8a79910e4d5cd461512086324a885d14298a16c70a73852bc12de154f05f482f64f2a36fe121f09a5462d56179aa4a8dd24482a20b4f0eb39ac4282a30c010b52875b43b8a0be938c885b9417ca17e50ff282054138e1dc7057387b9c3e5e1eef04f7856042f021cef052697e442cae14692a708780c7dce15fb0588876ac12d60a9b047082562bf2308710ea696644e72216ab0bcd85aec3df608390b7a82f543c05739184318206c13361dbb0e838a7c43fc626471e738200c16b2459184fd9e64653060bd8acc8c54b43a8636e714115c64618020a890eb69ac442c620931046487324ed231df90aad8756c16b616ab04d5876ac1336) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1ed30ee987a2c12665784a522c24542b2a1754a922cb2243b561e06a122c722410660a331f418734413a617910ae98f6da888b1e952dc25e11685f21e08ac22c200439a6158b0e4082dc4172a1e0ca022ce75c15a17f858400828cc11660ad10ea087822af0b6b85056859e1639a216210b045ee163da616d2adc2c52b414196b858400858543a820b74a9c2c28543fd963858e698274c15a615d30425874ac12da6f050f365961612560a4b3cc2c25b43cda1c890fd1872b4155a33dcb0c2cf4b4745d41858bd187bd42c0e09ab0f5d53a162d563a2ebb42c200414660c0b056885d042ea95a858eb68557415294a85920387342e50b1c890e698274c15a615d30519856cc15a22c9d0e68552163df615fb0b55876ac3a0e1e072442c5d34629170858e4482b4439a208111bb75fc16181608d4af82c574c470d6f058e448e7e43f4577058f0a82352ae0b1fed0f0a872028e0b1c890faa824d42f223a6d0e365cc1639121fa30f668273438d97d058f4a8257aba0b0a331f03928c29a0b1d910aca85cd2aa0b1cdd05e1594161002083305198302c10963e830e6882b443cda1741049a85d52bc0b156910db90ce45fee33fd053d879ec2d561dab04758286c8bf172058619878cc7d0562058400828cc18161cd10f1087d52980b6cb93d7c8580caff233fca202cceac129578058fd58b104c3f168058ac887202900b270f0ff65c01611660c0b1597580162d4a1fa513f3825b2bff37af9365c8580c5a8257f990838b7eacff3169d046c51fe610021e090b04852c450054bf98bb885412e7f31efb0afd85aac3b560a7b054d997e2dbf308cb056582b4c3ba67138b2fcc85f4edf145f9860082a24609e35fd05e887744a67209c8b0fcc2aac2b5616ab0ed587bec2e0e33fcbb7ccda94c5720958b37cc300477c61d6cbd7cd23e410c55af984be8d4c2d5f30ab5397c52be6dd821c80b97cc2b4418220a11172b50be64aae1cf8be7cc75b42c061e030f6e8975ae9f30c011b528256410320aa10b20563e610c64779247cc29ec3cf616ab0ed587bec140e170737bcc580c3c0617a305d199de63a263530a3bcc75b4c2f216ab0e839b5e43c0e09070ed585eac2bf61e3b10225b5e62f460ba31b78915e47dd61602a2bcc75b42daa5679056a5a5e63ada08630bd1919e4174561798eb6830ec140e16d5056a85e8c174656798f2e87774393946798f218290c4a115a798eb68218c184616231784549e6d972160316fd8281c2d560a7b0e838cff4395d54798400878242c1208b11ac7561e615a61d72b43cc200413426bb8b83cc300429360c3b0f2c85b5415aa0aa11a0153ee615561fab0b55821ac2af63ee4bddcc7bec5dce66b8b5dcc2e8439014bb9843187eb4d97216030f018b7ec140e16070b55826ac14f61d070f5d821ec67fa28070f7a87c4c3e5951b9b65c8580c5bf60a070b55829ec3a0e33fd054f55ae6416e1fe2b35cc7bec2bf616ab0ed5829ec2c7652b8b95cc55c42c1152b99e0183002c5730c010eb68206418322f7cb65ccb5c455462d051497552e63e9a320ab25cc200439120ae10f7087362d1730b311401522e615fa16b8b85cc5ab4172550b9a19c8f402c1731fed0fb18752c2ba61d2ab79cc72242d4a084b0f2582b4c2fa61eb305f98c08c3c914b3984be8724ae673162b0f5154ce612220c510b2050ce63a0e17070b55876ac2bd615ab10db8ee845e4145398b5a97562f27316b5157b564e61512081b13608e8bae2731eb305598c0dac27341d90525504e63912156d0fd187b34139a08df04ef829b43fda228f0425568e6391216a50b698274c3da615d305b9856cc3c920b910e92854e2e87329f70536550e661da46c0b21cc72242d4a1eb30eb9879243a4a0b91049c540e63f46092b045582e4c3ec55fd98ae98274adfb31c890fd182d1411b2160eb3ecc7c943fc547d98600875b43fca1e1f216c8fb9c7d0e0b3ab1ecc90ec3ab543d98e9887822fbb3217d18c15776611221528b6ecc2a2410c608a50a52827243fc61db1044885cb42a5149d99201873cae3b3094b1fa78752ac3b31f910e68507662ba60a2b0f5157b6639121fa30b248562414c64cd8b36cc218c2bb609fb05728314c10054ad985fd821ac15d552d9855a928c415a142d98600875b417ca1fe5061a533667f8609f305f987b4c2fa61f8b0f259a366125a096ca46cc5e743d4570d9986794366765e14b30e5982acc2d661ed30ae98774c2fa60bcb05258782c3c56096d046a87a8c1426179d0fc150d6611223ca6beacd28c4bab330ed0faa8dbbc11a975598eb68218ca55279690eb28739411a61753342c85c742b7a0bbd059387c9c122e1d170fd7877bc29be16cf052682fa417b2179b0fcd85aac13560aab0e4d827ec12b2280f0f508a6dc6fee14b5114695f043ead6859b074875f4c0b20a4d2ccc581663b8e1ee70a57827bc3c3e08ef05a78f40417d21d070b8387c1c2d561dab0bd58526c2f36155b34748796c17360a5905ec821c416b21df90f8c85de2b3336e990fa78767c3d5e0827062f82f9c17d24fe91e805ba6618020a8904319fc64118a14c50b638539c12de154f05f482f642f361f9b042d85aac13561dab0555829ec3cd61c9b05ad8c60c14b21df914db8dfdc2e421c7104705fc66aa32751905f48753c168e15670ae78759c399e094f0a678f4043a0e17070b55876ac293615ab0f3d9edc463057519b08c96862aa330c0105448578417c216c90f5387f647a0226890bcd5846618020a890b18824c439921c970eb38f4043bf21d070b558556ab4330c010eb68218c9fd25fe90f818520c2b9e0bf90aad8756c16b670210b55826ac3b560aab0f358726c10b60a5904ac820e4536e53a8aff4dafa4399e3d00a7f4c741c2e0e16ab0ed58526cd1d215ab21645afa6180241e9043896684536e09590a4d8726c2d3616ab04d585eac2cb61f9b0ead85fac10721df90e8487c4468c61778a0f4c5a94d1d216ab05558741c7a0229810f138305c3b5e16ef05ab851a4a9c27c1104ac8726c1536) (ReplayFast.packedGroup 6 0x1f35059a85df42d2a159504018f5c43902167d0f208bdf2f4eb29b714f88f9aad4eb08010e4485c043e021ce1057085b8413c20a4904e38749c13120a47045e93ed4131a1f8d0b26876343f8e1d87061388db45ec629b7129153ed6996a0bc70468828cc2c660933056987b4c3ba6170b04a5824ac2ae61f8b0b25887f412da45350ab6875b43f4608630fe3824b4102609130b09992e43c8e1d7d249a8309c2a9a3e0917b18200c5912177d050385cd42d5609950e8387fb43fc60a9d0a7e87272d96b21fd229a532d62d4a0ba50b528218c178e08d10fdc85ee41466163304998791c2a8e0ad30f698774c3afa092b0fc58592c12da4935229a8309c3f8e092d0aa68f824102638f116448200c140e0afd2d78554d6136a442524d2514d63f46096d0f36828b45b7149358a5687a543cda3ac1059a504d6436e226cbf1ac54b4748d5e359bfb908d4180238f1155189acc10060a073a7285aac3a0e3d87050c8c3ec2c8142358600875b410c67bd527aa85aac14f626b30b038241c135617ab0b8d87aec29f6169b04ac9dbe42cba0b7d0e8c8310c3e261dc10be0877d2f7ab08630fd68bdec2afa0ba31359829ec3cf616ab0ed58526c13b61f3b050d85c1c12b21fe30aec87e4c15ca304f0ada5475618021d6d27aa85aac14f62ac313598581c120e09ab0bd587aec29f6169b04ac8f1d42cba164105be877042e2a2908b66ac300471e22ac3155189acc1006160704839d394135617ab058a8590c16f6169b0eae8f1d463f94f55850394e54188617a2b3aadb99416a25354bdaac30042982238eb5aac5fc452d54b558f7d909942bf55355860082a242d4a086336ca85b34179a082d0f138305c3b5e16ef0e6f8777c16921ce30b71857dc38d242550f5098d94c1ca70550f018580ca72a16ab053d8201c10c274e5119d92e5416ad4255b22a98d94536e0b570b2685ad47bba7c10b22ac5a942e1e1fb90f8f9c1542d6a7d94b82ac3004c1ca1e030b01859f4e9ca0a7b0b558526c16760a0704ac8abec13820895041a52e562c821fb1117554e563ada149b047d884eafb2b29b7247282d5adb2b5f150f5090254536e228d28ca92654832a1e45293c526563ece4c0504f354656398e4c0505e3506569d2a7695043793014113d4e958f37946e2ed2b4a95045782ebc18ae16b50b269aa567bba57c0a54ad7fe4f5f24c05365c8780c2c062dfb050385aac3a0e30c1055a8dbecd12a171f304a5a2561002156d04f2857946be16095a4728795a812b08f7260282bdabe2b7e152ffc9ebe4d9721e030b018b7ec140e160704838f68c2d5609ab0bd588a343a0e171b0b4d82ad4822a1df70a7b8719c3eee09f70ffb8291c2b2e3207043092392822b76f926325f856100216a5043187914398e1f670b1b822bc175e086f0f3787b8c11ee1c693bb285ad4c6ca1e0f056287ee4c1ca1e030b0185ef42efa6de50bd08568439021cd304e982b4c2ba609730f399af942936169b0b5585eac14f6090713045af963cb20959058c87ba415b208d90508968e42ab16de58600875b4155e167d24728315ce9ca0a7b0b3d85aac135615eb0a4d8281c11361e5904ac82e8c55f615dd0f748770415021e41165387c143b320c39134b82b4439a20a110bc887644570174e58eb689824393a09070aee85eacd1cb169b0f2c523962fe2164d1c43950e2c1cb1efb0afd9fd962d561dab053d8201cf2c97765adb28553c128676f912c385e8ab6cb0a7b3d7c85aac2a9e0a07177158d965ef617a305d19f99414f616ab0f7d8fdec2c0565658be0877042de979658eb682a6c3c0e1e5905d18b2246cc60bdd0f915f996f9f2308318c15b99615561fab0b55821ac3df60a070abd8918ab4cb0aab0fd585aac10d60a070abd8b22284cb16ab0ed5829ec3c0e2c88a632c75b47b0e2d15100d59196109646a505255e19643ca0862ac32c5a94134a1da510fe8e96c1256172b056985f4c11661db310475de961512086305e687f34399e094320c25ae962c063e090e779b2e2a74b1e9d0ff658e96128617a3151187fe2bb4b15ab1e9b8efda9b4b0c0117f882a22ab4b156d0fd18252c12564124acd2c2ec42a5169a5bb1285a92934b61f91bfb93a942d5608eb0f7d917e46e4e33fca752c206c3a0e45f9256c8cff28d4b0ad30ae987acc3966208ea552c5a9417726d24a952c2b04123162a58b52827143d8a092d3a1c5b2963f4665251e47830f42d461ea337928530c3d061f630495874ac15a615d304598274c411d6f258ab687e8c3d6615b30ed982b4c2ba617d304158752c2e5616a30f5187a0cc2497d2584be9c712ba4b152d28625b4962d4a1e2521125d4962f8a0a430bfc594962ada4cc51e47978943fda15830f515c49629a608bd0ad1584962b0641258fb18530c3fd95e258ab6828f4187a1fecbb12c78949f8a4bc505158fbe42ba62342b512ccfec6c8d4a2585448218c14a61da90552508963f4a3a5b0af98970ca8f14c258eb6824f4c8495425851e93f12c84b0b3d0e4e5109614f61e7b0abd85aac3b56086b04758286c3f567fc59bfb917e2bf8b6951053d5bf16fd8a0862a7e2c55b43f461ea30b518560c3d060ac30f61982e2978b156d0f59856cc15a615d304158752c3d4616a30ac187b0c3fd965c5852182fe28b8b0ac106025e71639121fa30e5682ab4599971c58be29e682a38b08130ae482892838b0ac50fd25fb163ea60b530ff15bb1615ca17f90b8285de2ad8b153304598c05a8d8b08912eec8c39c107215b12d425cb162e5a1c92a962ca7c43a1162c58ed58766c3ab17cc5844d8236c7b1e0884a662c252c3a960b4b05698574c2fa608b30ad982f4c411d70c585c1825d2a18b1f150afa58316f00a5e04a062c20a43f497f459dab82e8abe8b1755060582b4c125621fd187659d1610fa08d8a3a2c3004151214cd04a1821c446da17a305038581c2a0e16ab04d5821ac103614bb0ead87aec3fd629f10b8482bc42be21ef104e487ed42c820bc51ba3827d29c8b77010baa5d9162a9a4c04ab22c312c2c96))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2f63164450f762e9a2a46beeec7eb4f89a15b4b6eed7db42d494ddd8eb68218c3f5a17c529a687f8c13fa14fd0e4e856d4183230d2b0eec200415a21cd106089a012ddbb0c230a4253b76140e1e070b55876ac10361ddb1bbb56b7614ca29f11c7b8928ae5bb1d6d0bd182e8c3c862eb0be6ec57ac3fd616ab0435829ec3a0e150718a451376536e0aab0ad587eac2d561dab043587bec646d40dd95e18222413e23b891f248c522eebb0c010e6082b042e121df90af885de2d6bb0c01054487e342c9a1d8d218e857843bc20be1049385d24104e0b8705139e576b13a7e5cacaec788c2be21c84a4aec788c2be21c850b84827e416f17e5d8b5287e8c2c8e08bd17b18b22452d65485187a8281c2c0e1e070bb085aac13561dab062d8596c3eb616db0e838756c16f61c87045d92a743a8e799d31ce8231c2ef21e2539ce85d1cc3b20a332db682b4c158a16c504958251c3ec60a93238e5ce765c461cc53a7658e763c4615f10e429861416f20b9904a1821c4180a15650b845e6762c4a08650431946743e4a38d2a8cec218c3f5a08c7055285de418a62e2304018580c2e8e67ad0b528251c158a74eca54ec218c853a08650a528e34a853b1d6d04dc82ae4500e1cfd186082e64393a449d8eae87c547bd5589d8b528591c117a2f6316448281c2d561fb90bdc8316c128e1d471c1391c72ce3b275d0eb651c7610c60a070b0385aac13561d070fcd8f38c3fc5431da10e8755c2b3e165f04fb9d476117a2f6311b68928cf4e9791d97b18b224a90a24a305038581c3c0e29f10b55826ac3b56176b04cd8316c2a761d070b4385c6c2e760b7b0e438776c117654cca10ec75b4c09a5fad0e9e878f4393a0a7b0b3d879ec12f6157b0b55826ac3b5617ab0435857ac3c360b1b0bcd8556c13b616bb05038521c11360a5b05dd87a1c14361d9b0b838256c15761fab0b7b957b42b2d75ed85a587fb2abdb0a8904318a7c444da413532b682d64a9da1cc504329cbb4640e08250fe287f8c13921ef70411856b42de21da30b84823d4151972ed8b52875dc3dee2be705bc941b42eee1e253a76d6db4c3b154ed8b5282b942c4a6b6d29b68c81c2dae1d770abb82ddc158a476d2fb6c28cc12660ad30ee9824ac3be63252a3b6c734417222002adb6c856c2d496b6d84a1821c4dd8a1da2a9b6c3004f6aa16410a8c82c8417b217090ebe82ec473d5656d85448218cfcda0ae50a52822943fc609c9059682ec4c0d97e6d860082a2410c60865107385904398216c10b84931b43f6a09f50b7a8268c162633fb0ff18272415fa2d8ea636c2a2410c668cd0b78857c43ab209c90acc8309491721fe2a836c57c4f989606d86008ab9c2a517fad8b9691b12bf5b77ad0b7b8bd8c3ded77adb22691eb43ded67ad8ebe856d28f5b24a30acb8a7c4a90a49cd39e68c524140e16070f038541c578616ab04d5876ac10d621b704cd8596c2a761dbb0e7d85a1c16d6091b0b8d87e6c3ab60adb0b9d87aec16f61c870eed822ec3fd60b5904ea9e2b4b89a16f6a156c2a2410c6086505e285f14a69a09c90ff185bc4443178ad8544875b410c61fad0b7b99d542b6a7c2d271682194ca5a080314039d4b461a61fe30b7e854b4184a0a2304ee8d6dc139214910b78828d42d1a1f750b845d4b618020ac10f0c594b63ada08633c328224c3baa167d0aea82ec43fc61c9d0b8485bd4161a2082a716c2a2410c60ae5311687f8c18a61ca50401827243baa17d52cd2588b62a5a0c43259c5f0b63ada08630ebe8200c905a0ae505ec9ed5418a61519040e85bf2905b0a890eb68218c104a1fc50ff182724104608530a7e8c34c2de21c9d04ec85574151a2e670b845cf363a0e0b070b55826ac2bd60a07057d8a91c2f460ba310db9f3e4144608231ad88cc8a939b7ecd0e8385aac140e2c890b7b5fb3662920a070b038781c578616ab04d5876ac436e176b04cd8316c2a7616870b8d85cec16f61c870eed822ec2dee54cd8fd699d54d19a15b50eac9b532d19b0a8904319dd3410ca14a5045287f8c13920c430abe8d70aee9b0a89043182b943f8a082504e488d5c3fc54b4d8544821946c2d534d85448218c15ca0bc50be28da3ada9b0c010eb68218c9c9a09fd14039f13439fa0afd0e4e87f8c3e2a17c50a968757461ce09c10f0c539363ada08630401859f412fa1c9d0ff18288c294a165312278bbac2b5a0950be26c969c3ad95c4d84a18af9c10e2474504328b51ac89b0aab0ad588db42d561dab04cf8281c2e0e3148b026c22f4bbea7f8d86008218c3f5a600d04ab87a5c14ae675511b692d545ec62c8912518281c2c0e1e07048385aac13561dab0bd585dac13360c5b0b2d854ec3a0e16870ead82b6c2e760b7b0e438776c1176169b04ea940342b6a530d0fc882e5ca91a488d0bea82f54298208031c5785904500e0afd10738dc2aa91b0c010eb68796412b21499044c8a7f2911b0c0137868200c65ae1d7d1a4b8d1dc2c816f0d8431827f415fa38af0ff18f59c2a5a30e6ad86c200439121cd30f5992be2a61b08010e4482a243f4608632afa87f84b81a1cd1051982b4c39a61eb3048585c2c12561ed524ba822b43d5a16ad0f2487d8c2b92081105088204c13921c810ecb87f8c10421d7d0e528c34c41062a40ae06c5a9410c61fb90bdc8765c172e1d7d18c18e2bc7ace08033f1a828d2a01b55352f1a580363ada4bf524fa855a42ec22bc315e38796412b22b133dfac5e8c17460bdd1ac152fd6f5f224a32a428a7c42c062e05397a577d6133e155711b68a6dc52d555f5a4fa8255c3d2e08d12e7a8e864146549f5bb7a879ec2af61dab04358286c3f5629f114db8ac4aedeb24a32a428a7c4e5ea0aab170285aac6b620802b97aca6dc548e2bc30af589a2491095cf58e4482a242ada1d6d0fd18218c96aa236d17b18928c59120a070b558741c2d0e08d1051982b4c39a61eb3048585c2c12961ed524ba822b43d5a16ad0f2487d8c2b92081304e487f8c394a30c3104185df4393a1735054e826543fd949758400830043ada) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x15f90ff1988b413920be905968e70aae270c010eb68218c1636149b0f9d87bec140e1487052c8568c158216230611872743fc6167b0f3d825ec2af609ab0ed585eac10d60a5b046d82bec14361d9b04ad87eac6fee164105909e98c17d27d250eac9304cf82572138400855b413ca0aef16de5f04e3f5a15b50b7e8580a98270b2516db5d04e1802086304a18310c2c861fe3061187c94631e16ab0b3582c6c293609db05038796414b20ba310ab82b04299a1d1936f18590411c22a412ed282744d5e215d905725b78e18021d6d0f9082c842d0a08db0a6d826ac2f56167b0fbd8a01c7fa161e38400872243f46086304a287514298e1767051b85cbceec61c8304a18310c129e1fe3061187c94631e16ab0a4d8281c14b20ba30f7485534299a09af042b9e114f04608b10fb9823cc15a61ed30e69852cc700577638544875b410c646630f2c8526c39360a9b0b4d85aac13561dab0bd58206c14f61cfb0e438776c2bf6090735e18568c2c460c230e4e87f8c14fa296305928b31cd44a09c91e0385aa4104a398ea331d448cf8c57a63854482de43a3208850abe820942e4a3b870e495f18e3ada08633dd18296429361c9b054d85a6c2d5609ab0ed585eac15560a7b05bd822ec2bf609071bfb872742b460c230ff1829f489397ba38600875b4158260a30b2e830642aba1fe92ed15f68e164a0ab8aed1c300410c60b510e5791a8c2d560aab0b2d87d6c39f6164105bc82c84150a0885061182194164a1fe310b1988b4614e09faa351c218c3ad616eb059d85aec140e14870ad185e8c18461e230a6687f8c2a5a622d0612829c429225d25187387ed43a761dab0e5d5828e18021d6d04318727414f6167b04bd855ec2d5609ab0bd5821ac16361efb05038521c11b60afb04ad87eac2b461641061182c843fc6442305bc87464110a157d05928cc8aa2470c0104318588ce24a0a070b038241c2d5609ab0bd582aac2cb61f5b0bbd8721c2d360a590560859043e420b210fee82a1429fa0b790ff19108efa4a1caebc11c720c128614f904a75208e2ada1d950faa87d74141940238ab6872d43d2a7305042582b4c2e16158b0be5874d4aa0a0a0cb5e1c75b410c617a335618568c14b20c230b118726c3fc61c9d04d585f1414fa0b7b0e438757429ea2822b8e1c2004619e232f0b0487824b6860b710f598720415a61f41042585d54181a1e6cb561c75b412860c192961c8e8c2b4562c38ab6852b43d2a1e6d04258292c15a615d30e458562c2c16307d0eda911143eba1f54a861c5a94134a1da505d2887f474b6092b0b9582b4c2fa608b30ed996d0e2c127fdd0f0452d0e12821c80b9a1cda1cd0f153438f8c82c942d714343856292a92fa871cd304e982b4c2ba6084b0ad9874acb7b945438519824cc15a61dd30f59824ac2c967984b0a1c5dc42c11414384319990cd4861d6d0401856e43cfa3bc6b321c218c10ca14a53eee8cc9ad487493d3eee5290e17ea5ec116448241c2f56169b26219d10c5ef54c43aa219d10e3d426b5caa21c25643cb276f92a4699be46df608010b52859342f2e1f970ecb87a5c14ae421d05cb856842f420ac50f128aedab707164d04ab5ae0e3ada149b0503825642f460ba304ae8bac2bb072f7b0bd182e8c1446082334c18c60c629226890a4d5a60e10c60a7b0b3d879ec2d5609ab0ed58526c3df60afb0b838e8043fc61d1319915ea0e2fe21f8d0ec6829349c0671fd250190a0e2d4a513d0faf9a20c578e226d1813984f4a91a1c8f05dc8593ad10716a50bb08a6dc2cc21d61055587aac2b561fab0fdc85ee42d5609ab0ed5821ac391e164f0eb5857ac3c361cdb04ed82cec3e7616bb0f7d85fec290e0a1b0e9d85c1c2af65da514f89b80cba7a1d7d1bd38275410ca6cbcb701c7eb42b694e038a698f4043ebe0a5f0b838ab8c3b5615ab14db5280e133e0a5f2901d1374f9ba40dd0ab296b72b807157b11369300e10d674038fd58a6daa8071d6d0e62927f42ec229b70555856ac17561fab0b55876ac2f56086b0af58556c3e7608fb050d8256c2af629f132fe821c42e1215f10bbc877e42ff20be9060c8750c393a0b7d3578597f62d4a1fad0ee782b14e27a1c8ea4fed2bf42d4971fdbf7e944f43cee091f377e5fbf6133e600d052f5bbf6a27a1e9f2a9a9e9f4398a16a50faf87a7cd9fa4afd91368c09c578e613d3b7c8723c158a1dceb67ec5a943ada29b70b308758415561eab0ad582eac3f5678050b55826ac3b5617ab0435875ac2bd61e1b0e6d8276c167616bb0f7d85fec290e08db0f6d820ec17760afb050d874ec2e0e095b0abd8275453e25d3d05728773c16f249bd05628723c3afa08031bd399b6443d216fd0552928943dba24a6bd3ec5a94e17a1ea114db913742cc21d61055587aac2b560bab0fd587d7c3d3e16ab04d5876ac2f56086b3c02875ac2bd61e1b0e6d8276c167616bb0f7d85fec290e08db057d8286c3a76170704ad855ec53e209d52e9e82de4cd7a09330ee9877cc937a0b2f0fd2858943c4a6cbd0b27526f62be2170905d8936942e4a0ae5365e8721468ce1d2305918cc8acd7b16a50568873443b2217910fc896c342c9e0ad30f799b2f42c4a1fa4b65ec75b410c60ae51a338200c15fa1cfd0ff1872743e2a3666b85ec20042d4a226d14b587d7c604e7f2115e3984f4a91a1e590e478593ccdf20b2f0f129b77474b661dd219ec5e842b421c80ae9ec218cfa4a087115f387f8c10ca1ca5336c936942faa3928a49ec2094748d713d8ada97692a27b44dd35aa584f644da2bc718138c60abc7b7cdd206e5b8f6536e3bf10b835d8f6299a6b54ab1ec5d34c019663d8aa699d5446da500cad1ec72241466093336ee82b4c3ba61eb30b25879241152166ca61ec3044702d743d8e44828cc12666ddd05698774c3d66164b0f24822a43cd9603d84da98312807b0a4b16435ff7610021c89395c9a2e43c9177dd8459872cccfbb0ad30ae987acccb095bdd90fe9e612d7bb5d0530ec52f762a9a6754b9eec57ec100553dd8b8987f8ac7bb) (ReplayFast.packedGroup 6 0x79ab84da9ff12b35716a52be59b2acfd561e770ea982d44af817eab8b5296aac2e4e0bef0f1f8754caf821df72a9a8227ab557782b1e5b9c764bc4a151f0ad38303c811655350f4f5b2ae2d4a156d0fd1820f49156572b042385c9cbe5615a6a455c5a942ada1fa30a9b82fbc2a3e5f2b8ea98c33cd94a45cb286c55cae2d4a652b2595879dc3aa6542b2be052caef05616a50f1f82b3c3aa67f4b186b8c33cc8ca1e6d199e8b0baca5716a50ab687e8c3ef25f0b2615857b416da1c630f1f8754c619e3b2f0a59872cc156616b30f698574c3ba617d305e58292c3c161e2b04b6823543d460a750fc1530aea856782aba15c26d4c055542b859b826d4c05616d6bc15d40acb05730cf3415cecbce00a404b0e59540ae805616a4b015d10949849402b84d29ff2e2d4a09530aa987694174a544aabe5c228cae960b5125e59aa52b7970a990e4e5af2e2eba2220a5e5c5a942ada1fff0af682db429da0b9f36e5d5f04174a3baf1bd79b7e42c7945cbaf659672af39727690f365672e746e774b0f048ffe412da14b10b3a93912fd9752a5060057b2e11661cb305698574c12560a4b10fe8effaf5971eb30ed982b4c2fa6084b0b95887f43cd942cb85038241c2d5617ab055585a6cdf8154cb8e8385c1c2d561dab0a4d856acdf8148cb84318529411721fe3053e8200afe97096d186799192de97149b1d0182a6aee972d370b5255d2e10ea474ab3a5c26d4ec89474b85a89aa542ada0b6d29e952d2ea186608ab9a5c30041512086304a19dbe4fa4a1fe304119792ca2961c710a388590413921f210590856b43d19514b860285fe4c57263b30bbc5792e2aca086526ee5392e3b8a0be905ec5592e2d4a448b05d295f02f4970bf50aa68f824d74a17a30f018281c12fa16ab2e25c218c3b761d07132387f8aa8971fa30fb18e96c12560ad338025a12e3d2a3384a425c741c2d0e1c870eed9a33280970ad30ae987acc1256403ca7c5c52dc3d2a307cabc5c7e843b421c80a3c5c722418926a74adc5c20042ada1ee504f285cbc7279638b8400855b43902584505ca87d7460f9758b845e82914cc79658b852292f728b17149b0f2c5e62e3f461f630b56940e2931714a5057e9322aa31715830f419569283171f630ac98aee2bd170801040b82adc15de7305042587e843b42322aad45c21843b0d6a8b84308769a95170861042b5ca2e18021d6d0560828643cb21c9d10c38526a99172a4f15c28200aa91708a50f2882ae289171ff70efb827dc29ee1c6724725c22e3cf662c51ff55822eefba71c2a045c2a5c15ae5f0b9e5b95f02de170c010544875b410c6149b054d85aac3b56176b062d87d6c14f61ddb0afd8727439fa080329a1856e42afa1ed90ff182b942a460aa90b428228412a1510b843187fa43cfa76330aa1829643fc60a9b057e876ace7b9460b8600875b411466d5338799bfcce7261d07058385c1c2d5609ab0ed58526c3df60a07046d82bec2b561e5b0f3d8796414b20ac135618590416f26b52b7f9c72242d4a156d0fd19f3cce82650533ec998ecc153a763304e6857342c4e0817055b82bbc11be09df398282c3c10960a4b0b2587ee415a615d30ee98734c2b16094b0b05824cc3fda61dd0e689208c2f1e1e910b2f82c94731e5ec10aa69d94c2d566b82be79c72243f46320b04c685534c76609cd0ae68773413be1e6320118597ae1e777730e8385c1c2d561dab0a4d856ac6fee1e58bbb9c75b4e8267d93040e92dccb266663d20b952dce3fd21e7d052c8526c1536169b0b55876ac2f560aab040d873ec2bf609071bfb8c13c100615a310c08308c2df9417384319e1cc2d560aab0f75829ec39f637f70f2c82a6c2d361dab0bd5857ec120e15a335e18308c3fc6296305928e63c598e0a510b28877c2f0e71d6d0a4d87bec140e1e59052c8568c6fee165d061187aac2b5608030f01826ac3b5616d1052d82bec3b3616fd0eac9f68ac76708010e449eccc110214810fe8820c418621e170f8b858043b4e0c090459852cc39660ab3056987b4c2ba61dd304a5824ac11e61ff305258782c43fa1e6d04b69fccc3f461d070b838c82c2d561dab0aa68526c140e1e7b0bf382964395a1ee9356187d8c2ace0913050985be2fe67156d3a099f64c153a1fed048a85d5411ba08d4bd99c20042ada4cd33a099f64c153a76332c99914cc3dca09e50f63857bc183e2b3d052b514cef3a66a752099564ce3e9a2157193e963e43d6a51d5366a504cedfa616ab29e985d5c3d2e6232bb19c7fa43cfa0a590e4d82a6c13561dab05bd822ec2bf6449cb119c5a943b2e1fb92a19920cc986715570aa69fe32a86716a504a98554c134a1da536ee9cbe290672af722a19877439a20b970f4882c94731d6fd38600875b429361e59052c82b041832165d0aae87fa48d464d52a9e9c20042d4a156d0fff95f04174a3ddd1dd7857b429da76d31bd75e74e100216a50ab687ffc17da1ca70e768535caf820ba51bd78eebceda7163d04658532c39960acb056987b4c2ba61dd30f59874cc3c660ab327609cc0439014cd38600875b43a0e0b070b83952e42d5609ab0ed5859ac29361efb05038236c15f61e5b0f3d8796414b26ac305bc82b0411c26b53859082a14110a1623061182c94393a165d19915b54e299a513ca6a9c218c3f5a6e530f2c82a6c2d361dab0bd5822ec2bf609070ad18308c3fc60a7d14695b94ee426645322295d94e1802154d14238788c46da0a07048385aac2f56165b0fad85a6c14b20ac1060c8590416f20b2105425914e299a44dca229c279c3cae0a9f353a95f04113e3ddca829c2634a27a17a3048385eac2d361e5910ab859343b1a17570a6b8761c3b4e1d5730265ce4ec3c6098d289e8593410ad7d938eb69664c3cb2149b0b4d85aac2f560a7b048394b0ab327215738c985aacae257193860082a243ada086305558206c2cb61f5b053d85dec6fee1c9d0b119c4942c0e090704d585eac16d6091b0e4385a6c14b20ac10b2087c8416421fdd1d1782a1429fa0865053285c9416f2))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x54cb0b55876ac293615ab0f3d8dfdc3cb2548d337c98ae451fa0c4f0a9787b3c8686088eaba3c5a943ffe45cb25a587e7c3abe154d11b68dfdc9a8e1ecf36a382e94b0c96d4798679651a9a8f2bd7396e8241c859617ab315c9a392b28f7f4b3232879b4667a7f070569822cc2fe670050f049336c11624e44ab23dd81cfc0e6c4721239491ca88e1def050f9c81aa48f1cbd051f9c81a848f1e450fd7859bcc80d6c47849b85edc2cee6406aa23daa54d08e16370edb871dc95f568478eb68218cd80e610732c39c81c3e3a1f0304418278c2bc61ea70e4b87cfc29a608bd05228568c140e1e070b55876ac1556081b0a758dfdc2d3e558784da917e2cb0f1d6d043185c742b7a1dbd0f938745c127e14d3045e8291410061efb0afd85aac3b560aab054d8781c6fee09590f2c87ba416326f0722e592d2c2f3e155f0aa685e8c174609430f1185b3c125e5865186799194a8f208b32043c2b4cfe0f1eb304958b21ade0f16a505d287a942b4a30cf22e592d2c2f3e155f0aa685e8c17461c8304a18230c3c4616cf0497951e4116614b3056987b4c3d661cf3047982c1460ae1ef8b083c203c17ee7206bf03c7adc175e14df0aef92beaec0f1e7904bc827dc940e172f0af78f774b7154a078fbb9592ae40f64070f22822bc175e086f05a89aa52d80f16a50ea9988ec8b9645bab203c30043ada4afb0eb4853a439d216e90f1b874dc3d6e09b705db9172c2d4a08b72cfd8794c3aa609a505d2887f4a18658653fe5825dc12561cb70feb820f43dae0ad30aa685e14116643d931d2567eeb056083d311d87b5c12ee0a45052c8534c2936169b0b5585eac3a0e09072d7d98b0c396d5afb84318553459e14afb8e4487e8caf7616cd04e6857343b9a0927050b82adc15de1eef046f87624e60a084b06258292c2c960ad30f698574c3ba61cd30b858562c12960c330e598582c12666fbb3fdd8567c565e083d2f12827dc2fbe0a450a699d1ec2cbe77bb0aa68f824bd82236d33aa8b224140e16070f0385aac13561dab062d8741c390e08bb040085a942e3e49751f4187e443c121e910bc78750482860ad10fdc82c3ae8f70c010eb69850cc71648230b179182c3c8241390e4c82a64153a3800bfddcfa0c29621e08b7ddc5a94174a2e96bbdddd62c2b3d57bbb59d8549c2c2e16b70ed785bbc13de1cdf354a9eaec8b961d9f28159c2eca3761e5f22dd9a6ec2bed45bb8ab687e8cd94a70d8b4ddc7f7c29a608bd32c5546ee1002156d3d9d972ec11aa1f550ae987654172a09d30ea595c12f577083d311d87f7c29a645cb3a5d54aee12da1e6d0516858b4f3895cbb8ad98292c3a567984ba5dc767c2bee0a45285d98b0c3cbe154d33aa9c2ee136a1f1ea85dc5a94174a21fd28619619412561e5f056985534116643d93bd25ecee181667dd0b055acee1002156d3a9d87b9413ca172f0af785d541816404b0b055d4ee18026c3b06208219c11ce1517271d9aa529277094b0ea582b4c2ba6084b0e95914d2bc7709d31cc098e129c7745cb25a582f9c3fce782b041e988ec2d2e14d3053382914b875623b8b528754ce3b25e24ae1dd9d2c2bcd6c3b8e4485a943f467c6b04a2855143a8a0b450563828dc3e5e17af0ac482e2414c60963298d8794c3aa60ba50ab787ddc117a0a45392d85abc83b6156d16d78734c15a608330519822cc12e617f306059fe1415a21e09046a82454ef021f9d0ece8236283b7156d2a6d8734c17a60ad30be9822cc3ee617f3060582d2c3c127f852b629336c2eaa08dd0ff687a742b3a14f8a66dc55b4133a2f0eaa6dc20042ada1caf2e4d99d6c2eaa099d27ad87204122a1ff30f69858cc29666784a7adc20042e821f41202259d6e1002156d224d8237439021e413fc282b4c12961fed0f4e856742d3a415b0a5987b4c2ae608f337ec853e43afa094f2d6882fa43b8a67e0a0adc58243c12227d0458858cc129e1ed30ab99bf6417d21dc50ebe96b44cfc1725bbdcd8734c17a60ad30be9820cc146608b30bd9825cc181616cb05a58782429621cb10fff82b44ef026f9b046a82854e6356f9b8ab69de048e3608dd0ff685674cff17b9b8400855b45b5e5c9b3b4d822cc29661cb3056987b4c2ba61c8b04a5830cc3d161e330e6882b449d361755046e878843fda1c810f4e9ae143d2a75c0a74dc58547d05769b8400858243c12227d0a58828cc3c661c8105698574c1216170b0f6a9226ab937160b0f058574c3ba61e3305598ba5a893708010f108248441c5689b856999412913708010ab6824842c426bcb183e5fc6e1002736b046a8252c2c2a0ad33102872028e371fff0baa9da14142a1611398dc77a4ce89531b840085a942ada1caf260d8734c2da60bd3056987b4c2fa608b30f798302c2f16084b0b99871cc15e61fcb05a5858243c123fc304b6879b4125a1675046a85d54bc4a08dd04908303429e21dc3048285ee42e314c1ba175858243c121e710fbb9d5ac8fd62b2f05058582cbfd61ed30ae9852c4e4095feb85058582c3da615d30fc58292cd1b147eb841e85a94772e17b90fdc85a3c2c1e1d7d24f5855bcbc4a094b0569820cc1466178b0425825b4125a14b11f41527ae29a67eeb0b579c9ac140a656abf75c20048ff214b10e58826bc3902094f0eb88771417d20bcf347482c943e321e23274250bae2ada08b30a59872cc15660ad30f698574c3ba61c8b04a5830cc3d161f8b0f198292c3c16096d0f36824b4e6d63e830a56852c42c2a0bb50baa82dd411ba53a4b9b5c20042ada08d50faa85854142a1c810bca87fb2ead715850bc2989aacad70bcf0400830042c121e092a3c875c43a62094f0e408771417d21e41177b85aac1556165b0b2085de411321df931ec82962e4d70bcf0f8c9182ac4d70bcf2a3c8253af8d759ab0f29859943aca1f650e728534c7a022f8f0b838221c3b56086b0ad58586c8f56172705f795f04113e09b522fc8dfdc3bed47ab98679c764bb5608470a9b95f04166e09b522fc8dfdc2dad5dabb415978942a3e15a7204587a7c181e) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1c9b18c15203eefee16c70a73824dc295e1e6f04b79bbdc99ee08f6bbfbdafdc3d6a4bf7383b829dc2c3e71f6b5fbdcfdc97ef0903383b5cfdec7ee0a77383b58fde18021d6d34fb82f9413de161f2e8294b64bdee1fe10a87875f48fb169f7852a9c1dce3ef16a70a4b933dc3fed41f784b6858b43c915ef7bd1b82002ddef6cf70f5782004ba0a52d90557873443fc21d910bc887204510e0c1104b68783c185a5dc0b67bdeddc7dad4cf7aabb98ddc81ee1f652bdb943dce1ee47770f379c6dae1ef163738db543de2d6e1ddf23bb503deaeee53770b5b8777ce0ed4f778ecf85334cea957778b1b879bce0ed4777bdab9db5af6ef0a33049982b4c3ba6164b1dff54dde8aee4376b1bbc307c954d43778ab6945dc17da71b7363b95f0429ad55778ab6827b4df2d45778ab69a5dc3bda56d6b4bbd2a9cadad4977856287894b6d951778400855b4e0ee0b690fb49d9dc9cef71b73ddb5d9dee66e0b3704eb87ad4f00a5a77a1e087bec2bf616ab0ed5829ec15367dd8be3bc7a7cdaa61d1eb63bc55b43f4670770e8182c0c2e7e563d05af91114295a2850b83bc2004ba0a52d90e68876442f221c812d8682044d13557b7852283114811547b78ba69480af76f08010ab682da43ed214770f0085bb43cee7d270522822f4ab6e1e96badbdb54c3e6d55b7ae8282b44e66e4a010525958f42ba64f8ab8dbc20042d4a156d04518754cf27230ed3fcb9b8dc16d21f690474851dc3c027d270f4b83114166e5d05056887f84966e17590ebe922dc2fae0be90ee295cdc10725fc52612522de39120ad125008312c3da60c33047985844ef0217c9047c55cde17d21dc5264485aac1556081b3f5452cde13ae73378e4497414a5b21cd105088ddbc39121fa30f59876ccf5960ad30be987ca412e6084b0b95825b42d5a1f6311118584c11b16e3784009ed5cedae6a370a4797b5cf46f1cd1261e82b42d46f156d0fd1960dccfae083d229c823543c6615d30515910dc2a061d030e51510de2ada48d90ff6560de2ada0c450ac285e14af821f970bcb8535cbc4a1fed2a12914e476120a2ab3ebc55b43f4676d70a818740c160617032f6b8734415a21d910400872042e8208110ea082d04a3ae7559057c82a8c93af08f30f69830aaa3af0b752b2285a2c418e5166af6bc78cc2ba60a2b19f75db5eecae156cab6bc794c3eca14d31e809e4e461da1d070b8385aac3b56149b0ad5879ec984a7f97386b8c60c536e408b2be08535c3d2e5e253eac5c35e2ada7d570e7685bb4f6ae408b14db9523412b276f91b5299be4d4ad7b578ab6830f48a721f550f1982b742ba60a2b0b515f55e2ada455714db9022caf8214d70f4b9d95a8aaf08010ab69523412b276f91b5287ba4163266f918dd9a95c98ae15013b2bc7fb4bc4a4539046a878cc2f3a41d8b52bc5a94165e1dcf0f3b8723c2c9e1e2505629b15eb6da61dca62bc5a9490ae09d70eeb820dc2fae1e25056296e9a90af08010ab6872043fda5e253b825fe5e129622f70ea55be5e2ada1fa30fff87bb42bda1cbd055e85af43d7a09bd0b938545c176e086f05f78737c107e0a3f05b6853b4fa4e41a70bab877dc188a5f67254b8f4043a0e17070b55876ac293615ab0f3d8a6dc984a31832a4687c3ccb4e084ea54bc2004391255e7220b828cc2c661e33049982b4c3da615d30ee98734c3d66170b0ab98582c1456164b0e4087904113e2f570b528572495ce1f0f2ab38228c3aa6096d0f36858b4115a0b9f328b820f4984a1f552e018753412be080d0b515945eeb921f7934258257c3a9a613d2e018a6dc2cc20aab0f55856acbb4a4da50b55826ac3b560a690b78875ac39b609db059d85aec3df617fb0fb58746c3a76170705d482754d97a1550a20bc72242d4a1fff0e6882b4497ce16890408828443f9228872d869280438da0ad30ea98302c1196163d049a87d5297cf1c891bb785a943d6615b305698574c13a652670ea999412abcf08010b5282804c3ce1d53140b878cc2ba61595183e5879ef27230ed3e7387c3c85ce0ad30f5985c2ce5ce16330f69855ccbace4ae794e185a92e5cf1c8905689de9c693942e785198a05af9cf1759227387acc15a60a3304259280415a144e7940b828cc2c660933056987b4c3ba6170b0ff98592cc6cd5f678b1285994e8ce41670519878cc12660ad30ae98774c3d661df30b259b59ac6cf096d2eb3858b494895d6797ab87222dacf16a52cb38754caacf1e3f183e822f4ac7a7d04acb3c72242d4a096d20629459e391270c10f245059e391216a50e6882b4494ce1eb305698212ca4ce1d5304b687f24ca094a6784009c99ee10a3816a933c20043ffe0c0b0465858f411aa62051f675d19e2d4a1fff0e698274c55ee0ad30ae98754c14660c0b04258232c2b661cd10568858f48e0977a784008734415a20991060887202b74f16a50fd2980143de61df305f982b4c3ba617d30f59824cc3c963dfd0f365969e2d4a728530ee828cc2c660ad30f69990e42ae629c2a0d3c7ffc3b7256a7041f879e43bed76a78f3c87b5aad4f4ca70f3c851e414f209f70fbb90a9a954f08010ab687b9413ca5f44a153c5b5c2aee1d772e8291db2994f1fff0fdb851bc3fde16df0bfb821e438f20c4f04479ca14c3ba54330519858cc12660ad30f698774c3d661f8b0b25825b43cda35ef315298c9aa64f236d14db58c9e713a743ca193c5d34bc797d278fff85fc4ac8e1d3f0a5385c5c3f6e08770a37871bc3fde081f0b6f87b7c107e0c3f360382cfcd52a56270b3c85fdaac4f1fff0bfb875b43ffe0a453163820f42e7a153d22e5872743f3e0a7b0b3d879ec12f6157b0b55826ac3b5617ab0435823ac2ab609db0b5d8281c290e0a6b0f6d8286c2e0e095b0fd58c13cdf8a37f7281583004151208630fff946ec3abe154d256387b3c12861da30f118208c2ef21fe30be29d49415ca0bf90ee092d34154a17990b208727c3d5215a90b50917e4f342170d0aea8805a958f30cf32329021ce00962c78b5287ffcae8e1e5337e28741c2e0e) (ReplayFast.packedGroup 6 0x544726f795e2af7bf7ddf0e4490f7c18921cc72d459a9d2c7bf4a8b212350f7e10c27206beefc200439121fd1041887e243c2e6a8b22efc302411661cb305698574c12560a4b365a5877ecdbe17d10ac387d9c182e1da70b2290b7c38cd66dfa2d79afbcd5be1f8d3e6f5ab7e39c209870e638789c3b0e42dfa26e95c7af9bf419f29af9ed7ce1be58df206f85adc3b5e16ef24f75637e108e0ac70ae3927bae1bf0867047385b9c93dd40dfb3af9dd7c89ba1e450457927baeebf0a572bafc215c93dd675f8b1b913743d2d7b5f8b938545c10de1cdf226e85d5aa6bf5c9f30cf92a7ce2be16ef0e6f927ba9abf08010b5297414c89e618f38f793dbc174a50ef10fe5c57e82be172704379aa7a82bf0c01054485a94843e585f0af08778417c20ac905c39193cba0a644f30c79c7bc9ede09530aa9826943b4a0ba530ec9abe43a8e09471f138e49ab0bf0a8904319367c2e8a14c527cf5817e2d4a1fb90bdc8783c74021e8ea7cfd7414c89e618f055785a94e3de4f6f04a98554c134a1da505d29abe415a21e0f0ff09b03a9b3f16a52b8f97414c89e618f38f793dbc2aae0ba53e07969bcbb05619fa74f82a22833f0a890f509727cad3e4e9f8a6487324f63d569fa54f94a7c2e4e086f0e6f9aa7eae3e1756a54fc2b1c3b5e429ea94fd37bc843e6deea14fc7914ae3e0856ae4fc211c10ce16370b5b95c7c3d2d649f854d8781c6d4a7e1f04ac5a27e53ae2c8704a9854ac16561ed30ee987c2c3b1615cb05859787aae3f464f1b529347c12b17b1f85d38ba8c8c9e15eb0ff58da9412b216ab0435829ec2a0e7e1ea68fc3004ac9e7e1f05038541c2d56086b05558206c3fd629f10a449eebc11117e1fbdfa875b2bc3f1c890ab687ffc3d2a14ad0e3687b544b063e05059a82ca410a2090d0e6e823f2843f08010ab687b9413ca15e50ef28571c2dce08af0b778740415da0a5712f291edc43fa14ef0495854ac5b0a0ad30f69829942aca168b0ec593b744e096befaaf787e34148e14f70fbb877dc9bde16d736f7d0cf410014def84e997c14bc7555ef8fc6853dc3bee0a470fbb85b5c93df6cef38f7c20042d4a156d30c79913cba0a1e950a5685d543eaa0a150b0a87fb42eba29a70e408764439a208b505d285c2c422229d6b677c20042d4a618f3227974149ede09a50ed282e9443fa3a5b2877c73442e561d910be9872043b667084a7b7c20043912156d2f1d8a75cfd1e084b06258292c15a61ed30ae987acc1216170b0e4587a2c3daa2f032f3785954132a15950ff6872043d3a6b8505ba823441562376eaf37c20042ada1755183e858542eba1c810ec888882b4df0aab17028c71c815e16ab0fe18b4b284df4c6f0aab82e1c18ae758aa637c55a42ec20a8904318a5ac2e8a1f450b63856bc15ca2b1329228776a80df14ad0f4a9208c60f96faf8b269f49a9f5f0819044c85902af5f1e251d2d9b15a8f5f226d3ba75eebe394228e4add7c25643cb24baf860c96f2ae75f08630a6a830ec2c761e3b0b55876ac2f561d070afd8241cdef145af8b22829142b2d59af8a5a950cc8d9d49af8b5a9ad72e35f087104a183012c35f1e230af89fd1415195eaf8fff821dc29a60976bb57c250c10e2502eb357c7ad4f00946af8f11912baf55f0c010544829ec3cf6157b0b55876ac10d615eb050d87eac111214890ed885ec45bc944afa19796572f15f08630bd185c4c144a1f4305d88cfec2de940af843182aac2b5616ab0ed587bec2e0e3326b397ca7c4548e6b2f0f9182e8ad65f0a890ec28a43ae65f2c8910f396beac65f238b043150cbe676e0ba2be97c2e1417465a790bd1534be128608450bd1554be2b0a0b250f8c8d104a216512eb497d850c138649d925fc544be68826f0b1b52504bebb4a217d3ddc8580c3c061e7d0abe9e83acc5f156d0fd18730c2d866a2f8fb182a0c3fd9722f85728218c180a1df90ea199f642ef16c2f8fd1825b4422a1e6caa17cf4043a0e17070b55876ac29361e7b3b7c5c0be3ffe1c9ea817c30042e12148904f899f3c2d56166b0aad9171429c167cf860082aac2cb616410b609dd743ab6175b04d5821ac2c0e15bb0ed18223413e975cf8b359e73cd41d65cf8af59f374f39f16ab053d99c72d39f080104a58752c16960ad30ae985f4c146615b305e99db3ee4ce1cd0ab67c88643fc566cf855a9aa528d9f14b53fcb9d53ab59f0c010eb694d3c12b21e591e3a9633c2d560aab0f8d95234cdf216410ecc85f042fba1cd4ac67c57ac2d761fbb0a448a7c43cd20a69050d936943b561cbb16915dd3e10e2534f3b7c82aac2b5616ab0ed5857ac14364d4ea9a7c526c2d3616ab0bd58206c2fd64d4f94f885222ea9f654f2aa7c54dcff1d654fbca79243c929d794f859b87ad4136a5f8ea4a7c2954fa4e41a7262782b5c2b2e1e570a69822f4136a604eab27c79ec58da2b12a327c526c1536169b0b55876ac2f560a7b0e83857ec120e36f1155b8200a989f578f04da97e3cff1d644f86058582cf09f0ad30ae98292ca21d484f938787d542b2a4856b027cc3b455ee480ebfc7cabdce0ed5f8f8eb49069c2dae56d7273b55e3e834e0b370ab685cdc15ee788f062293a3cfab2518f0f4f9f1dc8f6e0b1f2e5d94aec2ba6084b05698242c3daa1e95342585d7460f9518faf129863e12963a870ea55fa3e7ff25e3b249d9cdaa9d1f083d2612946ec14f61e7b0abd82c7c2d561dab0435857ac14361fab14f88a6dc548e1d4d0e8f8ffe4bc767f1aa247c78948389788f8fd687d9429ca14d31e8085ff43a0e17070b55876ac29361f3b0ad5879ec2b6a21b70f4f85a94166e0af72a658c60c6d4a76f92a468743ccdf2174f0ec782b14185e1e2534d287e94d21f44052f125243e61da4776b887c7d94a171510f8e5a9fc1ac21f1fa30f5185a8c2d0628c6b707c2ad453ad4e0f851685a0c4f3a0a6cb307c260c3fd9460f855a9af72f41f0863057e95ae2d41f166b0ab585aac2f560a7b04838b222f81f1d970a6b950cad81f1d7d0fec85e6c3f3616ab04d582aac14f6))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc0105448218c2c621e310a988532410ce151705d3853342bcef2c10f33974154f821d7d0ff38e3c47c122c8932e78200c140e16070b8485aac135615650edd8741c390e622d2b6779087f042d82104379b54c2eadf8218b1b9d6dc3d2dd821d5e0b808590426d530f2b720863f5a0c570a668a6dcceaa36b7055578087e582d7c1062b8783c299a29b70ebe82aac3f5616ab043587bec140e157b1c8475f06daa65d052619a9f062d4a62c30a56826943b4a0ba53d658e96deb01abc18b52b5704299a154d0aab8795dfb821d970fdcbbd04a8667f96fee0c5a947f36177d2e8298b0c295a1e9505d29eb2c534ef580eae0d9d55338285c105579ad543cad85c1c7a0b6704d6aa8ac0ece0fcb043c1d99c18544875b410c60a7b0b3d855ec2d5609ab04358526c140e0afb0fd58da9417464d2f05eeacb05d58217450fa282314298a1f490f718553c18ae605f199d85bf4c31e3a0177a08783bd58338f12e01875f515831d977960d863dde81b2c18557908d471e192c1843185b342a4e16170b5b8737c17be16e30ecf857dc16ae08bd27bb853343f5a618f68608a6dc15561fab0b55821ac3e761efb0503855ec2b6a260977a08200c3afa170ee860c75b43f5af7410adabbd042e1e3f9b17bda3d0472f60ba2f7a0c5a943f725433302763d0641763f9afba0c7cecfeca08baeba0db54cd97d97418a669867bce836b55113699c738e8314cd11d58d054ce39bb418eb68218d128209030f818220c13c615e3055387a9c112e1c970e3b859bc143e15df051f87e355a821cb522df6b506101e08bd05228568c2d6a0a070a839bebc2d56086b0e6b82aac10361feb14db8a7c487ba71ef0baf625075482083d045e87ddc3fee1c677f20685062ba6092b0525914d3fc830a470efb85a95cc820ba504fb87e3429ee16d74b2085ad4fd1d96418b5a916fbcc8314f704fb85b5d0c831f8d7d20c5ad49bde45ff4d20db7bcfe35ea418b5a95a9b5483ec410edc879e43f1a1f770e3387fdc148e09f70efb85ad49bde16d70a7b9b7bcad4dec41aa5f826356b0216cd0f138305c2d6e1daf0b778737c3bbea8410ba68797db0831cb526f79b7bce3dda84185ab872d4807d88418ba887d63e083081b050d85aac3b56149b0ad5879ec630580419d00a76047402149b0e4d82a6c2d5609ab0ed58206c2a761d07048d87e6c2fb6173b0eed822ed370229f159c066e0610c61fad041287f8c15fa3f9b0ada6ce06151208630fd682b94294a08a50ff1827242afa7fad0ada6760629360a9b0b55876ac14f62382fac0ddb3c1001b5818b5aa66043c8a1cc70fb3858dc115e0baf0437879bd0d019981d0c085f44130e0867047385b9c142e15170a4ba1a03c303578b0400686079d021ce10ac38211c158e15c7049385c9c2d4e8680e740eea04148e1df704fb853dc38ce16d70ffb87ddd0d034def7d40db7bc9abdba818e4487e8c148a53bf23dbb32042b9a1627040b82adc15de73050b2f8212c14960ad30ae98734c2b16160b36f7901bb9903156d0fd1b5c043bda1d0305818558c16c61ca70f8b873b42cc60b5f0e4487ffc295a1e9522228562c3b160b8b056987b4c2ba6084b04d98542c11161dcb0e3687b542c5a3e05059a8792410a208fceb80c55b43f46507f7e80827b42bda16bd0f5e8749c29da095f0a5687a543a6a1f0b044587b4c2ba616d336f78c1f386030ad30e699b7bbfa031c890fd195ffc128a0b450a63828dc2e5e158905318258d720209aef280c55b43ffe169d0ff68b55c2c79b9018a5687a542d4a1fff0e57ad0050c020c0b0b0582b4c2ba61cd3048585c2c13961e33052587b543a6a1e6d059a85df4174a1f912f7b823f42c1e0b5d1fcd8c71c536d8601840085a942eaa1f55050a85855d8021c810ec8a88047d061cd1061982e94f395a2018519878cc15a615d3048585c2c3daa5e6ef600c55b417a629a70be985d74ebd9b4018b52855b43ffe1ea136f78734c2da609d314d382b4c3da615d30bbe825cc109616cb0f858742c7f361e6d0f6a8583c174a0b350ba8873643eb20b9d043e55ffe10021c890b529b7fc15c216e104f08309c926a09a50ed282e94dbba14d0b6ffd37bcd5fe69febaffc87f4b97555ff8400987fc2ad945ff86058f81c7ff159ff91b39faa2d3ff08010ab69913cfdfe61ff8f72827942ea97eff8ab69357c2dda14b70f4a852b460fa7acb0ae98292cc5fd6aff8f5090bfc16de0b3736f758bfed13e16a4a17fc20042ada17a1207f87b9413ca54ff8fb682bb4b1fd44ff8b528df9ca57558ff8fff9913c16aa163d04659e13c399540ff840085a942ada1fff36f782da43ed208ed0b76852dc3d2a14ad2e82945fc15a6083304b98212c2d966e0f0e368254c2aa61da505d2858b44b06087d0bc882364490d517f8fd187ffc1216170b04e5824aca21e1ed510fe8312c926a1d350f6987d442ea21f910bbe823f42ae61ecb1fcd8518c13ae087d0a6c551fe3f461fff04b987dcc2d9623b70a7c8304c10f9507f84008722410620a310fc48785c2fce1e950a56858342b161d8b056987b4c1096152b365a54efed97e69bf3b5f96a2cd5160861052b87a5c2eae085722dfd37bcdbdd79bf8e458ea1c151569bf8ab687e8c3bda0bed05b18729c3e2e176d0e769a4fc29ad76bfb55f8295c3d2e1d870ed385d5caebd6abf840087224b97e1fd1041887e243c2e45deae5fd1e2caf756cbf8b138205c13be6f3eaa5fddcfc2d9a162704938205c142e0baf04ef87e34396a09f7052290b7cde7f1d572f459c81aee7f0ab50ab687e8c827e1ded05f682d8c394e16a70f8b8525c3cde1ddf0bb6873b43f1a793f0a6b8591485be1ff6bc9fc5fc43fee693f8430944fcaa6a0a9ea89fc5a943ffe6dcaa09fd877c2fe20c4d201f998fc38ce0a45361f598feb87e0a470efb9c81c3eee4def040087e843b4216d70a7b87202b87f0a45261f5b0fefbbe4c3f84009ef7c130e0867047385b9c2a2e4def2bc59bebae07f1c8906248731cd4e9403f84008789c182e16b70ed785bbc39be) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16ab05558a6dc17ed8cd1852abdd43e9a309593f0f87963a9a3222b343c653463e620a08f268c200414421ff10bfa872042a821574ec68c526c430e6f4af468c200438da25830ab8852a414120c2125a1643462d4a09a50ed2887f474b66ddd0b958980deb019f518b4587a2c15a61ed306259fc1beea30c0105448218d768292e104c6a20452822a1510b18878c42a6214c90e648725c3d020b810aa482f9c3b1a164d0ff382e9c2c8a65cf4e088ba8c2e120b510ab29d73c29c208bd31ee92d5497720a070b038781c2d5609ab0ed5876ec3d761c87045d9b80cc45a1fe3110c8200c2baa1dd50b7a68547fca2de50e0a8c75b44bce0862ff28c59348b5dbe518b268295bbca30a890431b6a443d921e450ba287d14118a14c50e6385b1c2c6e08af05d7821bc3cde096f0fa487b8c3d5e1d8d0b26856bc18aecb910f50875543caa15550b52855b43ada1fa305a89b7bc11ee1cd30b698274c17a608bd056987b4c2ba617d32d328b88c7bc646af0ba587d2c3a560b4b0be7aae446676177d6ac8829ec2cf616ab04d58526c140e0afb1b5282564756e0ba3058c857743dd21c83046185b744cf61fed0f0782174158a1fbd1d2d854943ec5ab91fec885a93972316a5047b822f484de16b52d328b88c7bc629b746c8bf6463f72605f0f078526c5ef616ab053d8b2231b23333b0bbeaa645ab231d6d16449927ce9ca09070ed5820742f5616fb0b4d952342df9a9918400875b414f6167b0b55826ac1636149b050382bec6d4a09591d5b857742c86267b0e8c8783c3c82869105698734c1216170b0e4087b549a09869185199091414220ad0ed48c75b410c69c910f818220c13c61ea70ed1876342c9a0a070baf8735c2d562f8705558a6dc101d9c9185448218d522216cd05e685f343f9a1e270a9385adc3b5e16ef0e6f8777c3b3e1d8d0b268797c16ae1cb54048857dbe1231dc5043885fe3a1230c010a44822243f6209f10b20602462d4a08bd30d7878bcb4ca29b769888b225ea22090717bd9b7bc2f56170f0e698274c2d361fb905698574cedf2548d0f79874ac399e1f8f10fe9123ba6230c01053d859ec2d5609ab0a4d85aec177609591b52a34442c820aa1145363446caca0c00fa88c5a945912090717bd85eac2e1e169b0fdc9dbe4a91a1ccf0fc782b14af5da911e308bf8443fee0a470fbb877dc2dee164d0acbb9d043d4249aeff08c22f485be5b836a0888db4ceaa14b50ec6859343b0e1d570bab8555c10ae4a42e308c3004151215e10ef082f84158e09270b9385a9c2e9208270b23876342c9a08bd051382e1c52d6589d0b5a87a84fcb99c118e8385c1c2d561dab0503879ecce3a732eea08c593429ad94118be88561c3ece0c17044b8779c3b1a164d0bf38769c2c8a751d0e33620463b7208e50e328259416ca0a790f3c851e412f21c670ffbb578413ee1d8d0b26857dc3eee0a6704078291c2d4a14f70efb823dc2c8e16d70b7b855dc3aee1ef70acb85ad47226732f32e787a84140e76af2a1991db42d560b7704998596c158a1dd305bc877cc8d5e17770f1287e93abc31d3d1f09876342c9a15f704fb8203c2c8e16b5338e829ec2cf6097b0b55826ac2f560b1b0aad8236c12b60a47047bbcb842b2e1f770b7b85a94682a7ecb38d782de429ee1df70b6b855dc3aee1ef705bb950cc8eda595d0562824cc2eee1dd30f128996be5c31ea10b7b889b42b2d92e1ce3087a8569c208e505b2879e4101e15f7047b8591c14ce16f70430b1d042b2db4e18431ae38413c60c5f0407822f4148a086152906e387a1c217d10fb38305c3bce1c67045e82914ec7a6a8ae870e7d85cec216cd0f1385adc3b5e16ef0e6f8777daec19f618f228731c2c6e08af05d7821bc3cded7618e5aa5d866d0e6deef3b0f4d84117a671d14898f84c2c8e1e7b0ed58286c10c245af0acb8533453e23414e9b0f95857ac20a456eb08261c2dce0a177ab06f58613ee9560eeb0c29156ac2763d0fb787f1c2b3ef5618b5aa79836ac395610e5a9b2fb2ac30ab54cb0795862d4e1497042f87fdc148a6d5304308535b32c3e26148b087384130e1fc7052382914daa65a8ac8b0e858410c245aed0b0e79843eee1df7053385bdcec7a8a60cf30fa9842fe2ba615b309d8f4104ed660db30e5d0417cdd661badb9b54c8f6e0b9f04cf9f50cdbddfa618e959d7fb74c30ac704739b54c2d5dea61a545a298410c21756c530c200410c217a10ad087a5c5d0de2618400855b43dca09e50f6385cbc2bde54fece30fa1843d8e15c70e7385b9c115e16ef060f8287c3ede14f7045e829143cf26d530b5a9c81c14ade8618400872243f46a1a10be887f4410620c310fc4821242b0e1f67060b8785c3e2e08970f448779c38ce08bd0522879e42d6a6d530ed383024116614b30e5982b4c3da615d3049587e2c149621fd04b6879b5c34214ad0bf3855347c122f6339978928cceaa644d05038581c3c0e09070b55826ac3b5617ab0b2d876ec3a0e16870ead82dec390e1ddb045d85a6c13ce734b04968559c142609133c2278686aa6a09e6d0d0c55b43f46faa104818758c16c616a70a4b879bc3bbe176d042f87fdc117a0a450f3c85ad4daa60b513ce97ea870542cca10f2282b1c11ce1daf0b3785abc3eee08bd0522879e42d6a6d5337d78215b054309870f1382a9c148e0a450f3c85ad4e07dcca185a885ad4df5e41a722d7a4b05614209570b7b87cdc173e159f05f38209c3d5e0c5f148991eddac42099ed850c5a951a42080f0efb823dc2c8e0a6704fb85b5c2b2e14cd5e90878f4ce3a0a7b0b3d879ec12f6157b113685aac13561dab0bd5821ac2bd61e1b04ed85aec290e089b052d87a1c14361d9b0b8382aec3f5629f132b6ab4837a4316a56b1087bdcf23aad218ebb85ee48c1d8d21845ea948522420927050b82ebdae81a5218eb68218c3e0608830af187a9c392e1cd70ad185334140e3da30b5582aac536d9121860082a252c42e4210af08778417c20ac9042385c9c2e920b870a669e574144ed621ae82a9f032c43) (ReplayFast.packedGroup 6 0x3ab70ac8851d52f11ef898a4d8281de9a1cf898600829ec4dca16ab0e509162b2f130c0105448218c3ffe0c4f2a468726c153609ab0ed587fec3bb6ad890b2082fc43c823c07045285aa4398a1713122787be43e861759054e857a35b130c01041082284394215b90b1285294160a1f2305ae85c630b13f4d10bfb7e6263b7208e5634487ffc3abe158d055a937bd4d11f189c0c4857ac3fd616ab04358741c2a0e7d2ec0c4c75b4111296890b558526c140e0ba31d5b8588c3e0a1c9d04ae859632d130aab040d9acbb4d136def752071a26396aba890fc69329b75131ea12193820f50c81ea89853d88c8c7711ca898600875b429a6bbd10b7282f942fca1fe5040a8271c3b8e0ae70f73854dc3e5e14af0f77827bc17de17ef0b0f8787c2b021781050e85474156a98896c44c79e439ed9889ec58a4224117a1cf6e444cb49c151188898b5585eac3a0e09072d7d642262ede1eb504daa92c439de8f090477855355e12a9d10b2b6bc262fe216457b8463c263f1a8680fb84c5a947c128cb14d5887a857562afb14304ba42547e20a070b038781c120e15070b55826ac3b5617ab04358206c2cb61f5b0edd8741c2d0e091b056d8721c3bb6156b0ff5938b429c21cc5043290ab492ba082f58049a73d17e217b96b588563bd2130c2d5b04875f4100686712d7d8741c2d56166b0a70bb3c42a961d4b0f698574c3e1614ab0ad98742c3a561ed576046d8262d4a150f707887ee43d6635612f7b618262d4a1cd30b698274c15a61ed30ae9828cc10961f0b0a55856cc3a161d2b0f6ab30242cdaec090a8787ee4e10a8690f604c5a9571e21fa2e604c7e8c10c608ad0b5687d8c102698092d7d87f8c140e08230b55876ec2919980985838221c1356086b05dd8586db9e1b009f678a8fc4140e16070f038541c2d5609ab0ed5821ac1036165b0fad876ec3a0e1687048d82b6c390e1ddb0ff5938b4398a0865215692574105e8bf10ebea19c410058bf18b528543c3f725ef72d1e9471446a5a3f18b5282e8c9a5e5afb04618208c3c460b4f0e8382c1c110e082f0b55826ac10d61e1b0e6d8276c2d7617fb05dd82bec2c3691f10a8787ee4158a5ef736ee85895ba6191f18544875f41006177d0b7e830e5cde21eb305698212c2cda08ad0e4685bc42a1209c90fe290d63cde316a56e78859b41096164b05698774c166614730e798242c2e1609330f6a874d5eb021f3504ca856543d4a17910b8c8b8d3b9e31c89479882a23d9e316a50fd1830b410daad71056987acc1216170b0495822ac3daae0f15c78c75f41006177d4338a46c417461f6304618788ce17215250417783c6151216a50a8787ee5eb0209330ee9877cda6e20a070b038781c2d5609ab0ed58206c3b761d070b438246c15b61ebb0e438776c9c5a16f5057a878a4855a0c43051274dc6391216a505d1934bc3c460b4f041782b1446a61fa50f168e69b5ae316a5051987dcdb26216a50ebeb7f4410060b4f0bbea19c417465afb75388230c10461e230583854ac1656172b0417826ac3da61dd30be982bec38e61f0b0585876cc2dfa1ed57ac0830e43a6a1f350f52826542b2a17910b8ca7ec30ce30a076b5885aac3b761cfb7de87a9c610021c890b52855b43f460ba30bd196bec11861e230e418741c105e16ab0a4d82cec2d760a350b7a87f843a620ad1046887a942b4a17910ec887be439021ee904f4829643fda0b1904caa7ec43da609b30a85879243daa1e2d0e9a87d8c291670b90ee9872ab3f63173305798b8d35f6316a530c79913de582554f0a8787a942b4a17b90ebeb7f442b1e080305a785df5ad620ba30bd196bec11861c830e8382c1c2d5609ab0b5d82eed6b620ad30425879b412da08ad0616872342a1216f4dad8c55b43ffe1eb3048585c2c12567f073cc587b5418961ed3047987b2c3e5681b148d88544c3b3a147cc8d8c72246fba1e2d1bb787cd30363156d0baa8235411ba282f7280856742a261ef90616874c42de9d6b185038581c3c0e16ab04d5876ac1036484add58c5a94174a90d0cd58c2a2457e25afb05038581c3c0e15070b55826ac3b56086b040d8246c390e1ddb0ff5938b4291208890f148ff6319630a650ab28a7c49dba161b17d396beb49631d8d7d308574c13a66def5898762c639ee08bd0522ab0c52162098d541885335f50208eec858f28c416a2d131749882fd53a621f8d04778f824d74a1e0322e0a5cc31e6308ad0f5687234431a1e48cb98c5dbcf496097d04a19712c2d560b1b0a4d8736c13b616bb0bfd8281c3a320ba32d7d829643c460b0704d58226c3b3208b96e98de2bc15c99d31ca98937bc2ede08ef79608f8242a1e1d7d0f01654c69abe08ef1f048780c2d4a5d0522e0b64c62a1e1fb92f7b7a4c639de1d8d7d308574c13a6b131a6afb5883a2631ea136f78734c13a60ad30ae98212c2b661d2b10fea38c439de1d8d2e5d638c617ea2c870fc6823bc57e23e0935d296bec3c060a070b0385aac13565c4b0f5d8805b9463086305328559453e24edd040d8586c174617a30b55821ac3df608870f0199de42c05ac318b2ba50c4e75e6faf0b26b50c66d0ee180ca18c26355062e8315fe887d3439de08ef2f659a1e48ff1e831f0c09d4eb50631cd304e9937bc15a615d304778212c2b661d2b0aa6887f4f30a1ceedfe8c2d34e75ddfd184a18771410e209f50b5d87aec2b7616ab04d5821ac2cb615db0b0385d6cd6d9fbd1932385bf377a31d6d0431a3344163a1cbd0ade876f43bc60be3059387c9c122e1d170edb87ebc3bde14df0b1f830743c3a14e30571ad744148a0bf6dae8e5744117a0bf6cae8f2744131a99d10fab853342e9a179f6c208557b33a30ab5052aaa74610c26faee4e8eab443eae386b040187bec13f615fb0b55826ac3b560aab0ffd82a6c2c761e070bd1a5b443d420ab537d7885f417ed96d1c3688593410c216b52b2361b46293e1eb5136182b543e8674f905fb6ab4779a2386b040187bec2bf616ab0ed582aac1036080705f58781cce5dbcd19c358200c3df6)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6fc4d10ce97a5a3d21ce505328559471ee4c24ce0cd7894909dec198ea6a9064c279cc19e1808212b1833ca890bef7d0679512173eda0cf2a243c7dd4198fc69ea0dc8330a5f520cd700c9849c419d85487f7b083309b70f6fae06795121fdeec0cf2a243cf20c0ef40ce3ca5fa51a819cdf48526c153616ab0ed582aac3a0e15fb2a178df0380330be970746006618021d6d0fff853a439d209370bdb821dc2cee161d0e5b825dcbd5e1ed70522a25a38fd317071df8950bbf7d32d0f0fd16efa62d0655a4edf4c753591119be98eb6825643cb20c191de362fa7c7d21ce527dc9c1e4430e2b82f1f4cac4c6e460c3b0f1d85aac2f560aab0bf5b4243dbd30c01053d855ec2d56086b0a4d87eac3cb24faf04ac697a610e2d9e92612b47a43a9adce8ecf4c2a2410c60a7b0f3db53a42d561dab0ea18843ba3d30c01054487eb4581e87691a098526c39360a9b0b4d85aac13561dab0bd582aac1036165b0e838756c3bb617bb2a178a7c4d65e0acd04388742415e21ef104e485904178a0819391764ba6119a47aef174c30043cb209595a748726410322800ee74deabd69d2149b0b4d85aac2f5617eb4b446d3a6b75e1d6cea74c300415120a7b0f3d855ec2d561dab0435857ac2ab60a1b0fd58742415e21ef104e4859041032330ef074d769412b2542f4ec0603a618020a8916078d04c3a121db10bd8a1da4293616ab05558206c2c8209c90e4c85c94b27187698eb68da94975e0958edb4c829c3f625acef5b4c5a8ca3161ea2e5b4c20acf09e0a2af9b4c760cc27229d6e9b4d61e43de593698fff82cfc2c8a2e93479460da79512093efeb4f2a242b4dbd69e54487cfbbad3ca890f4f675a629f249d70f516b5a6294a48b8e6b4c560c3d06156d0fd185b0c398660b8f2b4c55b5f2d21fa2e2b4c7ffdb2d208a6fcb4c7b0c15866a2eecb4f2a24134d9969b61785a8bd2d31d730f1c6a5a61146ac6960b4625a7a152caa9045b6c5a610c615fb0b838580cb5f21e02e0b4fc9a418021d6d0431a42a429d21ce90e8ea11a417ea1ed7052c8526c1536169b0b55876ac2f5608070e83857ec120e632f0b0182e8c2f261f22f934c5a9521521d690fc387e9c3c6e1d370f5b82edc14ee08b70e34bb1a62d6a8f08d634c5a94296ab0697c34871a5951209977234c31342f1a08b74234f42a4396df8698b52871a595121f870fd3829dc132eaaa904309b11b60d38fa90b52ac2a42d4a1d690fc387e9c3c6e1d370f5b82edc14ee1cb70e34a92c31f530c010eb6b42a5915290a90520875a429d21ce9057487e1c188e1fa70f1b874dc3d6e0bb7053b826042c3a1d1d045baaaa43f1a0a890b528218c3dae0a590a4d8726c1536169b0b55826ac3b5617ab040d854ec39f61d070fcd85f6c2e761ffb0a758776c117615fb04838a7c4152a17a305d18ad1c3e8608230b898744c16260ae505ec8200c2bae16fd0e5c82294139286a90f50871a43f7259aec354c2a243f5a534f0b148c39c2ba215b4d554c7ad42e6dcaa98b528265c28d20c4d545487cf4169aef2904318526c39360a9b0b4d85aac13561dab0bd58741c3ff615fb048385e8c568e1fd70fa18744c3c0614b526f797b2cd0f2cd28d454c72d51a51c8a9860085a941082b0a98e34b2a23a153e0a94854c8a359511e0a98600875b429d21ce96f94afca6117a1ed6ef94ebca4ed4eef29852c87b5b5e53149b444485a6b1e531fff65448229c162e1fb70ff78207d7652ab28c394c71e5d651fb29843c952337653f3290fff8593411adeb2990c18796356531fff61948235de65316450bfb9700d465253271ec968ca751921d6ce194f54a4396a7342fe94c7ffc3f3ee529046b8313410c2b528e694c72c43c118d29a6f7bd4a7c3026faeda94c72d48b95d529852a872d4df5de5298fff85915f312be2905328559453e24edd1c7b8206c143616ab0ed58526c2b56812960948a6dc2fedc1298fffa162302531d6d0fffba3237c5316a50fff87e3579921d5f7fe4b00a4174a17f70fdc85ee4111e0c4f4d14820f42d6a4def36f7946eb34531fff54148e804291208890a4d85a6c3a621e7167c485aac2f56f189055587bac18b608070e838241c2a5e697905d18eadc6de21ecf04618720d705215d30b5abe983705308730539853cc2de69788d414c57ac2fd61feb0b5585eac10d60a7b0b4d8541de9a1c029e9a4820f51191ffc98f5082a2410c61fff0bfb8a6dc2cc21d61055587aac2b561fab0b5a85aac13561dab0435937bc8bfefa610b75857ac39b609db0503827ac3db60c070b83855ec2ba608730539853cc2de6098b05c58752c3996736b041e82e8c756e7d2f34bc8230c3906152f0f67beb25c392170905f882524780e1cc50b89828943df21759596478726151208630fff859c412921e290572858943f260aa50f91830e416ba163d183e82854172a0b750b8c87fd41609fac98400874c42d6217090e40879c4172a17550e3a87833659308010ab687ffc2b3a163d0af48765411821754de64c7ffdf19217f70eb68a6dc155615ab0fd585aac3b56086b050385c1c2af6a8c918a47e3263ada1fff2193baa25d19317f75464c54f42e7a1c9cc464c75b43ffe17f70a9e85cf43f1a1c9d053d879ec2af6ea890b55876ac10d61d5f0af58286c3f5608893597879c42a5e1cb50ab6917fdf4c215d305c58752c3d2af34905aa8570ca709f3498a5687a541219d3498fff90c9c3abe158d7aa4857ac2fd61feb0b5585eac10d60a7b0b4d8541d0b11f5498a44822243a621e71055a937bc8bfefa610ae987f4c10e60a730a7985bcc17161d4b0400830041512156d043187ffdf4826def0bfbb3e25e312152f77c485aac15561eeb040d8316c2db608070e83a51242c8208210e50873c439021e5904e4858541536169b0f14876c42eaa1dab0bd587b3c3b2a1ddb048387fb415ca0ba31d5b8dbc42f061f930461a5e2418720aa4ca24c20041802156d0fff879042f621dc10e4087b3c12b23d8705ca85a6c2eaa307d0bd5853743eba09070a90878341746) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb6790f9b6b5e7683294790f2682e34109a175704afad9e4173da5798526b2a242e7ea179052ab5ee5f772164d0ec687e34188a1f5f052f9380c85065403385e685e7fcf2217d533cb75a3fcf3d7b97ddc87a7bbcf31d070b8385aac3b56149b0ad5879edf651b6798622a9c63acf35e3b2f65a19e3ccf3217d533cc8cdccd5dc679f6f4aa0630cf36879181b8e8dcf596314304b67a9e614aa0b51563c729e66d0ef528c53cdd0acaa6a16650eb287d9439ca3d0117c785c1c110e1dab0435856ac2c3679aad63cc5a95b0f29479723cb5ee43aa6d078ca3cfe164113de4798b52beee5f0f21d536eb47e1e7bad20b37703c761e62d4a1fa30ab1bd0643aa6b0797ddc82a7b60f344e10a6b741e7c0f244e10f4b781e700f26def30c7a176300f31cd304e982f4c15a615d30be98212c10561d2b05a5adee6bc4ac1d8ebdce24659512173f13db82b5da8625646fddcc5a94188a91594aacb3565527215a566dca24659512173f0bdc87ee42c9e1c8f0ebea92c51e121f5f052fbea643a9aa418e6dcc228c149a8b39675c9863d4b72e5b9af12a32e34b7316a50bdc87ee43bae09d70ebea6a65f53229b70a5b9e6fd00825cbb0a5687a5410ea552f0ae9876d4106e0b8b04e1828333d73618f1b439913c909dceb9841e93094167a0a7b0b3d879ec12f6157b0b55826ac3b5617ab0435857ac2936179b0aad8521c11b60a1b0ecd8256c3f5629f114db85a942f721fb96c5ca32e413ae94b90ebebed631973618f1b439913cdbde484eca5cc20042ada0b69047485f5c3e6e1d834eb4762e61002156d043ab6fa596d21ea30b518720c1186e73905bcb7ce43c0208ed04ebbfd642faddf39c79cb3ce4171eeed9054773ce63e322e8ec79cf5ce5ddb24fc5051775ce6119e09c30f2779ce6fa4aa5e9043885de43ff217f978488206410ca36fb60a89c22b16731c890b52855b43f461d0305818cfbc2f721fb90415828ac149e148f05698574c3afa1eb30ac58292c3cda096d222287ab416be1e497d4c858b4984a085f749cc7534b805a9398ab6b9565bdb2e13905f6bd0650db271b6f09cc20042adad5d905b487da411d208ed0b76a246413ae70f7045187a85c872083d2612829ec3cf616ab0ed5857ac143629f10b5287e8dd87217d70562951fc15a6092b4eb48760c3d061f3740ec87d8db7d216a30e61852dbd873cc395bec87cdb9873dbe952f4a0764296e083704e185a8bc87379bf5bec87cdc3b6a90390bebbc764106e47af0ea6852dcb97609c30ae982e2c888990398b5287ffc158a547f05699443c18961ed30ab9823cc3d9623b70a7c87a0c10f9b7d98e4487e8d96d229d704258312c15a61ed30f598242c2e1617cb0495855cc3d961ed556ec85d44142249350f2487ab4166a1f3504aa85a8cc21e16930be16b7663f461fff0a6c87d643c26087ceaecf476595121c8f69aca5d85e58185d9b227a7063f3b3618f65b48a75cbc4a084b0f5185a8c15a6bed8f8eccb03d43b29118e8ece5d84e36d91d9d2f4b6fa4145da1d98ea69dd3b83b399690f51607661056404b05156fb661306bbe8ef6cc75f56db2cb58f76cd72ec2ba60a2b0b51b35a43d45b6d98ab69c6dc3d4217a14d6c82fb50db36def0e6982b4c105633eecd6cfe364ae6e3f9b0bbea5d841002156d05b485da43ed208ed0b7685f5d69b21f377facbb06412aa14b70a56879b44222517eda6cc21d453ae804104258775c15a61f9174b47e3662ada083d2612829ec3cf616ab0ed58526c2f361d9b1b439b7bc11dafb590bebbcda5feb31fa30f9bbb064296e5cbb3d9d8574c10160a2b048a85a8c3d460b5504068730c3d063fd2fdacc2fa49c961dc5062c82d643a7238f6e5ace24659512173f76acb4d66107a4c257d208297cb8061d4d0faf946ecb9765fd936f77b5672ec27f973027735662d4a1d5304d287694174ad958caacdd0acc079e5598b528263512b21d5304d287695b2b38919654485cfc74b66def486862566149aca890b9fb5063a2b31f8d720c645663ca616650eb2873947a022f8f0e8385c1c110e16ab0ed5821ac293615ab0f3d8586c536e4c253b7ca1ca5f65255870f2c8256416321ee9337c8c6ec6df6d25904c69ea0ba4b356d7040085a942ada97610fb4823a411da17d7041b8775c13ae1e25056287e94a8fe09f3056987b4c3ae615734420858e3f0b316a50ab687e8c3dda15ed055e85af43d7a09bd5a0c8754c149a1df70f3cb4265f93217b90fdc8213c3e1e1d7d634c83115b7323d010e8385c1c2d561dab0a4d856ac3cf629b726128c60bb7331c8905449a12c12befa99041e9309414f61e7b0abd85aac3b56086b0af58286c3f5629b7760c82e7d3d32a199056987acc2e161c8b1bab8bc0c3c9215c90b168272412da16f104528312ca58a38f70f69874c43b8a1e8b05678760c3ae9a19986058212c105608d504b6829d43d459e998e449b7bc3ea21cd304e9a6c6415a615d30f568212c2b6641f6e34cc5d5d0d3308612b237ea67353229b7760ca0103353308630555856ac2d561dab0f7d85c1c10060afd0e7e87f8ca112082526447f266391255770f509b7bc10c21cd30b698274c2eae0ad30f698574c188a0973042587c2c2b66096d34258dd5c12be1e492573858b43e1eec1905cf74266136a742b2a9a859943aca1f650e728f4045f1e710f0b838221c2eae56470ed5821ac3d4215ab0b0d9561b4e3314bd0fb08e29cb8068be915e3b6da336331e6d1d608870b56330c010eb68218d951214e90e7485ba4126e09b70bdb859dc186e1fd70f6b879e4117a0a590a4d8726c2d5609ab0fad8741c3ab6f9190ff187c94ddb9f9198be2997137233ca890eb77646795120a96cc8cc7ffdf431e9198400828843ee1c919e5448247b12331fff0eb487edd95121e76c88ce8864297a92e8d08cc5a94188a1d4d760c8c09c578e226d0f23930943f727f211b529dbe5f65214d1337c82d1c2a8e49770fa37e8663c6e146f6544855bb34330c010fff87e05fad214a6c50cc7ffc3f3e14cd740ca4da4dc7a) (ReplayFast.packedGroup 6 0x8a84cd52c5a95294af7057c5285344168e1fb90bdc8791c2a8e1d7d0ee2b42947a0257372612829ec3cf638f70b55876ac14ca1e1b050d9b763294b49352f128309c9276a1190fe37e296926a0c27508c87f1c92761d837e1287a8c15a6a1410515742962e0ede790ed5879ec9849c0a58400872243ffe08810a4085f443fa208310618828c42f121f89042487d9c182e1e17048b82c5c112e16010f44a29e54f8a1ea1354583115bc4a083d0a5e9309414f61e7b0b55876ac2bd60a1b14f8a549410960a4b4c9282b4c2ba615670515bada32a4b1e6d0a5685f9db7d21de7249d914d47432fc24cc92c55b410960a4b05698574c1296092b051587a8c2d46e5693317a47643bcefbe9330777897204a5e257e1282b4c1256f22505258574c14561ea30b51b95a41186662f28c582d9c2fce15670af8b8ba501d22e090a4d7c8963cdac425229a852b43dd21de70bf387534fe41fc258ab687e8c1816178b0425820ac12da1ea30509824b413060a750ff68265416a9c4258fd1879b412dac1d9229a852b5ba8a1de70bf38284c12261d4d4eb4b9f13204b1fa304a5924ec15a61de70fb985e2c10961e6d04b6852b4125a17e705098244c3a9a1cf973e2d1ebc2acda7c5e9e28769c101208b30e5985acc15a615d30be98252c12560a4b0f15adee3a78b0c455c62820f4984a0a7b0b3d879ec2af616ab04d5876ac10d615eb0a4d8276c14b608db050d8766c2e0e1fab14f88f404536eeac5062c85a95358a0ad304a5824adbd8a09670bdc87e4439a21e3304998574c3ba68704ef62c218d2d8add45040987f8c294aad69057285b643ab196c58f5185a8c1186e569331782d9c2fce0b251cb166b17c58a1fa2f562c7e8c1632cd8504b387c6416cedcc50569b8b162f16084b0415a866412da2a150f51773162ada1fa30e798252c12561d0504e187b0c158617e70ff687d8db7d21de7050aa17e3718ba845052aad6142d4aa9451b528526c39360a9b0b55826ac3b560aab040d8266c18b60a7b0e8382dec390e08bb0afd8f405b1a2b18573a2875650e89e745c020a6e04f89a3f9ac3a2c75b410c6ad690ff18204c12fa08030e7e87274153ae5456ea287a8c2d461c832ad28757415a60c153f827751610560c2b051582b4c3da615d3049587e2c14964535346c7951618020a890eb69ca2c12ba16412a4582724184a72c4d4a2c5a95788ade45053d85aac293609590f74b361412ceede90f8c8e8050889de45f722b361412cdee458600875b410c608997d94b79e4293216410a4d8726c15363d010e4e852542d5609ab0ed5828642cfa081b05bd8776c2bf61d5d04018a7c491960afd29ee82b93788b16a5055587eac2d56086b0a4d855ec12b21ee966c28259c74021f194df4a11162cce0b670ab382b149f8a49d7047c6a11615121d6d043187584536e0aab0f55856ac3f5616ab04d5876ac10d6149b04ed87bec3a360a5b050d8766c2e0e157b14f88f4056b0a8d8566c28259d950a1f190a4c82d9c393a0a9d0b3e9232c56ee080324c582b943cda14b90ff183094115a14ad04e482ea42de217e6e6c2f46142d498d85852c87ba51309b5858b5297894147a094b249d82b4c10660a330bf98302c109609150f369ca042ea989858b52a8615630b096768c2c5ee43f22f7050e68686162d4a156d0eb68218d950a1d590b33ab5a43fc6081304be8200c39fa1c9d054e830642ace0ac5047ca75a43ee61d83056997fac12964804e542c75f535318a858fd187ffd390a09030eb182d8c394e16a70a4b858fc2a7e1e7971fc672163ffebd05041e82164149aa8850a6382b1c11ce1faf0a37859bc297a4c250abd9bebc10d67403042b6a2163ffe721368428229c3f6ec604e842c52f5fe0a1ce104238249c2e4ed5f8ff82c20043912bb05057085b8414921d270468bdc1614661e33049982b4c2ba61dd30495a1c161456164b60ec6ec17560a0867050b8545dabf1ab05d982871dc2bbe0a3f6afc6cc17860a14df26129b2fc9806157ae182f8fe4397a1db76efc6f417ca0a17c70af3b34142d3e8d04e682c79e4e05d8d058e5782f1ce05e149f0b8fb8fe3ca0bc5050526ba4138a0b1e450e63858dc115e0baf0437ad7e3d20b08010e44ad8142e021f01057085b8418920a490e93b041611a20a330f19824cc15a615d30ee98252c12560a2b0b25adee36c0b1fff7d0287edc28de1fef6302c5b7c107ed5f8fd02c79e517f282053909a9fe4156e08df39828212c14960ad30ae98734c1296160b4e0c60816391216a50fd1825142a8a0b4505638239c146e172f0ed7859bdccf26faf042b83114536e0aab0ad585aac3b561efb0b838f405a00a1d7d4ffc8583ba00b16a5040185df5bff2160f4d4c85a3c2f7297f8effcc5a953ff31fb90fd287bcc3be60ad30ee98734c12665ef6cbfcc7e44950a0938d3fcdc84db7f217270a8b828fdc7f1dbf9f5fc8211dabf1ebf9eafc8219c38eee3f8c5fcc72f43b6e1faf0ef78537dabf1e3f9cefc858dc115e086f0f37ad7e57231ddf98526b57e33bf3d9f90b5b85bbc39be1ddf5c0cad7e6149ae5f8eafcd863cbc4a9eb8f2fcd863dcb71a5f9af12b17e6dbde736ac2fcc28b412da37693862767e61002156d63bc87b9413ca15e50ef2857bc183e09010e8087db415dac919052aafbe7cef217f1062285a943aa60a4d4d7cbebe4107a4c2505aa917fcf6761f6f749c853bbf5f30b6f6e7cbabe43edd9af98f508b6f3d5f3d7790a77be984f67615d32aff87ccc171644450a56924d41386160d0bc8ba463b9f33ff92aff87a843f46cb694fa88a75c10960ad30b85824ad3ef2a8f915dc87d8d61f21f7d1e80b79e4131da8f98fd18518c9c1e1ead122e6c3e63f462bb90fb185df42d5a3f9b059a8243c2f221f51379c67de63f46cf790b419062b9ef31fa30551825d413263110ebbcc753455c62a6cf3bcef9450d320a56e3bcfa9e4131aad7971bcaade5af7208a313db6ade62d4a0c4544ac8754d1232ca8968aca95e3c6f314bd52bca246411460b8d04268fd1c296e))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1d6d0fff85274138e0ae70f9787bbc17de17ef040f8587c3c3e228d6c4485a95b3aa08a30ea9829353fc9b7d58e4487ffc2fa217890ac387e9c3ece0ae7060b8245c162e08970e33b67543cf20a4d0b52b675411461d53055aafd9387ab16a5043185b342fc61e27060b826dc3b5e1cdf056f8777c17be1c6952ea879e42beda5d58b52b675411461d530526a1f93b3ab16a50fffbb3542fe214694c8ca68651232ae15420c87ffdfdaaaad54f7285c5bfdab1fff65aa87e9c126e1d370f5b82edc2f6e0877053b859dc12ee08b72f5787b5c117a1e790522aa5a5c8d21f4d77726ab563ffebf957e6a854fc162e1fef0b6f820fc16a2164d043099b3bf9abca895772b64651832be14f66ac5a95e6aa1fff65aab83542a7e1d3f0a5382c5c2e2e1fb7043b851bc38de1fef040f85b7c3dbe083f061f82cfc11ae228d450c85fdbc1ab8f550ab787cfc2fbe0a97049f8547c2d2e09770ad388a35bc298f55e5aa8534dd6aa90a9049b85edc2cee08b704cb85914299a76a75f94aa5a3d6ab16a504dbb106396ab08750fc6b4d53e6ab1f870e34b15a3a6ab16a50fffa7e543ca609530aa98754c134a1da505d285e9534328919570aa64654caa1fa7049b874dc3d6e09b705db85edc10ee0a770b3b825dc74b621fd0495854ac2e560ad30f6985f4c1166168b042582ecc3b6676a70e5a87b5c148a08bd54b4a59542e9a62ff0e5b65956132ee055400c699563ffebf955d2aad064107dba55855aac9555dcad9196544a30653dca151f4f0a6c9563ffe153f0e9f82c5c2e2e1c6f0ff78207c2dbe1edf059f937bc43fa5ecb740c824ac2a56172b056987b4c2fa6168b042582ecc3b6688557a948235c2e9a62ff0eaf621563ffe0b4d0e668757c11aee055a861ba34428dae4d14a689e7137f2b1fff41b4830fb3f2b1c890b5287e8c3ffe85950b2487914128a1d450a6382b1c2ece08e7051b878dc2e5e1f2f0ed785ebc3f5e146f0537859bd8b2a08a305a8871a4156a1f776d52879e4395ef66551b28215c2b0a178505e78253c3b061cb145b2b5344f089c595c854855bb0b2b1c890fd187ffd6d2a1ecd04e68589c102e0ab70f5b82bbc11be16df04ef85a9438d28c1905368212c14960ad30ae98734c1296160b055aa97e36d2b16a50e3487ffde52a15870fd382b9c162e1f176c8c8228c156a09e70e33879e58149f2958e4487ffddfca94950e53829dc2a7ef41919f7820ac14560ad30ae987acc14960ab504b6879b42c5a249cca4ac7ffd112a1d690bc38211c10ce16370a9b876dc3f6e16d70f3ca6f93112b1fff670aa68655c2ac0950ff7820fdd8d1c0958600875b5822a14e90e748519c126e1d3704db82edc2f6e161d04bb97abc2e6e87150a5aa3c230e2b16a5043187b5c3cf208bd0522aa5a414b2149b0e4d82a6c2d3616ab04d5876ac2f56081b0e8387fec3bb615fb58b48241c2c061e030ad1875f412fa1f430aeb87f8c3ef20afd0629aac6417ae0bb90f1282955515209970e5a85d3453e21cb705728731489fdc115c1b4b2a253dcabe158a8fb7856156a9e15ec0cb8fe4181dae158fc3b15a39c2b156d0fff8228d942a09ed0e5e8749c2e4e151705db821bc17de1cdf041f82955542b1cb54a3c72857e82a0ab50400855b43ffe821504f2877bd7fca1feec10ac7ffdacf21f8704e382c9c114e0a476d52879e55ec9f4158fffac05439c209870fc38731c138e1e2705938229c3b0e0ab505e3aa056148e1e796d52a29e5ecc9b0158400855b43ffec7e504f2877bc3fde0ab55ff2e6be4639293e4cff2c52bd0fc9efe58eb687ffc113a09030553871dc143e0a3f0e9fbdb957ad1c7e58e5abe7630fcbabe504238219c2a6e9be58b5aa77e42dadabe5fb7285b942b8e16e70e5ab7393a7cb0ab571fc64f96156ab6e4f1f2c72243f4615450ea28531c11ce0a370f1b87cbc3f5e166f4c8c85abc11461caf0b5287ddc156a5ed97b32b35942f721fb9042b98f7c3eca15850b478583c297a0bcf209782534135e09c325fc9a4bc15e67b85343c67b9795121696f772c72d594f1aee58eb6822757ad18ee58b5ab6a93edcb1cb572fc6db975eca86e50eb487e9c3a6e1eb772fc61b97d5ca16e50573854dc3ddee5f8f572ecb942b0e08470ae38249dcbf1b2e5e17285f4410ce16e7050bb81e385cbdce50fb382ebdc7f208f6ee72f33942d9a0c174efc857db99cb94e504fb853dc38ce16d772fc653973ecabf65040b82adce60a084b052582b4c2ba61cd304a58582c1456156d36f7978943eaa08d50b5187a8c15ba179d209c6fd97b3f2c0a504f367d9639ce0aef4efc6bd9610021c89058085c043e021ce1057085b84149209870fc38731c138e1e2705e38291d14f2f66556b262d9611661f7304158282439f21605055168d9610021c8966b2b8fe42e021f01057085b855acb5a8b608273596391216a50fd1825142a8a1d4505a28531c146e172f042b98f7c297a1eb5533cb7994129e542f600cb19e5b1a2168f1b7d879643f221fa5058cb4da42c71de658b52bce954f4a3d010fdc969dc2c1df6658e4485a943f460c455b52825142a8a1d4505a28531c146e172f0ac48298d20ca083d2612829ec3cf6fea50b55876ac3f72149b0bcd8766c2e0e160f1e80875f5f6b2094f4432ae1942d5eec1904d7852b43d2a1e6d660c87d5370cb1d830f51820ac15a61cd304a5b17e310cb1e0b2ff58774c3b067338c832c5a9410c6ada504a7bce947a02a7a50fdc85ee42c1e168f0ebe8fe6de0821cfd654282bf4a11259fed3d2c5a943f4a5ed90f79857cc3b060ad30ae98252c14565e250f517ce962d4a1d076f3c85aac2d1e149b0bdc825643f4a5ed90f74827cc3b063356d6d2c7de5eb4ac7e91e807d6962d4ac9a50f5aa99e4e7f25a77633c8580c2d1e36fb0bbe87e443f4ad369049c726962d4ad1a50fd29a43dfd49d1a58b5287ee42f72160f0b479d7250081fea5af6c85a943f4a1ef30af982b4c2ba61cd30b05a69036d4b08010e44b8fe42e021f01057085b8413c209894d5276a963d42) (ReplayFast.packedGroup 3 0x8ee505a8b8f94296a63defd9ac5a9438d216a565aab675411461d53641aa3b9416a21caf71f2852d5ecc9a3358fffb74d42a7e16df041fbc8d3ba6b1fa361eab64d4397a17630e9385c9c3c2e151705db821bc147e0a550b52b20d438d2aa14ec9ac7e8dec6a09030eb18729c2d4e1f170a4b829dc2c7e16a56cea8754c67de082b056987acc7df2ce350f3c87fdb9c6bc83569f287fdbec6bf235040b87adc29be15df431a879e413ed86358b52827dc38d216a56cea8228c3aa6c8354772a4f93e46b228d0400872243ffeb7d5741a8738415c216e104c387e1c398e1e2705938229c154e0bc7621a85a95b3aa1d530b5aab593886b16a56cea8228c3aa6c8350b5aaa053d06bd9d50526bdb93906b)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x86b5840085a942ada1fff6ceab20d5716a1ee504f2857943bca1ec70ae38739c2dce1d370b97822bc15de16ef0af7877bc3fde0c1f050f824043a021f6d05768295429ee1e790b5a871a57df1b8b58e4487ffd466a16490f228531c158e17670473878dc3b5e17af0fd7851bc14de166f052a85a9596aad9d50ea9b20d43eee1e797d9a8215c28d2) (ReplayFast.packedGroup 1 0xd9d5052687ffd0d6a1d690bc38211c2f4e0867051b858dc156e1db70fdb871dc2daec8350f3c88a3537c9))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 8 ||| pos 20 ||| pos 28 ||| neg 36 ||| pos 38 ||| neg 39 ||| neg 48 ||| neg 96 ||| pos 103 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| pos 20 ||| pos 28 ||| neg 36 ||| pos 38 ||| neg 39 ||| neg 48 ||| neg 96 ||| pos 103) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed32Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| pos 20 ||| pos 28 ||| neg 36 ||| pos 38 ||| neg 39 ||| neg 48 ||| neg 96 ||| pos 103)) (b8 : f 8 = true) (b20 : f 20 = false) (b28 : f 28 = false) (b36 : f 36 = true) (b38 : f 38 = false) (b39 : f 39 = true) (b48 : f 48 = true) (b96 : f 96 = true) (b103 : f 103 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 40, 56, 73, 76, 79, 97, 193, 206] := by
    by_contra hno
    have : (neg 8 ||| pos 20 ||| pos 28 ||| neg 36 ||| pos 38 ||| neg 39 ||| neg 48 ||| neg 96 ||| pos 103).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 17 : Nat) ||| 2 ^ 40 ||| 2 ^ 56 ||| 2 ^ 73 ||| 2 ^ 76 ||| 2 ^ 79 ||| 2 ^ 97 ||| 2 ^ 193 ||| 2 ^ 206).testBit k = false
      have h17 : (2 ^ 17 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h40 : (2 ^ 40 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h56 : (2 ^ 56 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h73 : (2 ^ 73 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h76 : (2 ^ 76 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h79 : (2 ^ 79 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h97 : (2 ^ 97 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h206 : (2 ^ 206 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h17, h40, h56, h73, h76, h79, h97, h193, h206]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 40/2=20 by decide, show 40%2=0 by decide] at ek; simp [b20] at ek
  · rw [show 56/2=28 by decide, show 56%2=0 by decide] at ek; simp [b28] at ek
  · rw [show 73/2=36 by decide, show 73%2=1 by decide] at ek; simp [b36] at ek
  · rw [show 76/2=38 by decide, show 76%2=0 by decide] at ek; simp [b38] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 206/2=103 by decide, show 206%2=0 by decide] at ek; simp [b103] at ek

end Packed32Bank.L1Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed32Bank.L1Proof : Packed32Bank.R1.H2 := by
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
  have extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56) := by
    apply CertH5.negOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u0.mp ⟨i, (coord (q i) 55 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48) := by
    apply CertH5.posOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u1.mpr trivial
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have result := Packed32Bank.L1Data.last (CertH5.Sinz.extAssign p w) (Packed32Bank.L1Data.link m sz extraU0 extraU1)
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
  have b28 : CertH5.Sinz.extAssign p w 28 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (28 : Nat) = CertH5.slot 27 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (27, true, false) (by decide)).mp ⟨i, (coord (q i) 27 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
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
  have b39 : CertH5.Sinz.extAssign p w 39 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b48 : CertH5.Sinz.extAssign p w 48 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (47, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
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
  exact Packed32Bank.L1Data.block (CertH5.Sinz.extAssign p w) result b8 b20 b28 b36 b38 b39 b48 b96 b103


namespace Packed32Bank.L2Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed32Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0xffe).1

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
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed32Bank.Shared0.bankLink m sz extraU0 extraU1)) _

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

end Packed32Bank.L2Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed32Bank.L2Proof : Packed32Bank.R0.H2 := by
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
  have extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56) := by
    apply CertH5.negOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u0.mp ⟨i, (coord (q i) 55 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48) := by
    apply CertH5.posOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u1.mpr trivial
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have result := Packed32Bank.L2Data.last (CertH5.Sinz.extAssign p w) (Packed32Bank.L2Data.link m sz extraU0 extraU1)
  have b96 : CertH5.Sinz.extAssign p w 96 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (31, false, false) (by decide)).mp ⟨i, (coord (q i) 31 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact Packed32Bank.L2Data.block (CertH5.Sinz.extAssign p w) result b96


theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 :=
  (Packed32Bank.R0.main (Packed32Bank.R1.main Packed32Bank.L0Proof Packed32Bank.L1Proof) Packed32Bank.L2Proof)
