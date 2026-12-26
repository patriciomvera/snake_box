import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
section
namespace Wedge.Glued
open Wedge
set_option maxHeartbeats 5000000 in
def Valid (f : Nat → Bool) (c : Nat) : Prop :=
  ∃ k, c.testBit k ∧ f (k / 2) = (k % 2 == 0)

set_option maxHeartbeats 5000000 in
def pos (i : Nat) := 2^(2*i)
set_option maxHeartbeats 5000000 in
def neg (i : Nat) := 2^(2*i+1)

set_option maxHeartbeats 5000000 in
abbrev Assignment := Nat → Bool
set_option maxHeartbeats 5000000 in
def slot (x s : Nat) := 1+x+64*s
set_option maxHeartbeats 5000000 in
def project (x : Nat) := (x-1)%64
set_option maxHeartbeats 5000000 in
def sheet (x : Nat) := (x-1)/64
set_option maxHeartbeats 5000000 in
def near (x y : Nat) : Bool :=
  if sheet x = sheet y then adjacent (project x) (project y) else project x == project y
set_option maxHeartbeats 5000000 in
def cycleOK (xs : List Nat) := xs ≠ [] ∧ xs.Nodup ∧
    ∀ x ∈ xs, 1 ≤ x ∧ x ≤ 128 ∧ 2 ≤ (xs.filter (near x)).length
set_option maxHeartbeats 5000000 in
instance (xs) : Decidable (cycleOK xs) := by unfold cycleOK; infer_instance

set_option maxHeartbeats 5000000 in
def lits (g : Nat → Nat) : List Nat → Nat
  | [] => 0
  | x::xs => g x ||| lits g xs

set_option maxHeartbeats 5000000 in
theorem left {f : Assignment} {a b} (h : Valid f a) : Valid f (a ||| b) := by
  obtain ⟨k,t,e⟩ := h
  exact ⟨k,by simp [Nat.testBit_or,t],e⟩
set_option maxHeartbeats 5000000 in
theorem right {f : Assignment} {a b} (h : Valid f b) : Valid f (a ||| b) := by
  rw [Nat.or_comm]; exact left h
set_option maxHeartbeats 5000000 in
theorem posOk {f : Assignment} {i} (h : f i = true) : Valid f (pos i) :=
  ⟨2*i,by simp [pos],by rw [show 2*i/2=i by omega,show 2*i%2=0 by omega];exact h⟩
set_option maxHeartbeats 5000000 in
theorem negOk {f : Assignment} {i} (h : f i ≠ true) : Valid f (neg i) :=
  ⟨2*i+1,by simp [neg],by rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega];exact Bool.eq_false_iff.mpr h⟩
set_option maxHeartbeats 5000000 in
theorem anyOk {f : Assignment} {g xs x} (mem : x ∈ xs) (h : Valid f (g x)) : Valid f (lits g xs) := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rw [lits]
    rcases List.mem_cons.mp mem with rfl|m
    · exact left h
    · exact right (ih m)

set_option maxHeartbeats 5000000 in
def layer (p : Path) (i : Fin 52) : Nat := if (p i).1 = (p 0).1 then 0 else 1
set_option maxHeartbeats 5000000 in
def Seen (p : Path) (x s : Nat) := ∃ i, col p i = x ∧ layer p i = s
set_option maxHeartbeats 5000000 in
def EndAt (p : Path) (x : Nat) := col p 0 = x ∨ col p 51 = x

variable {p : Path}
set_option maxHeartbeats 5000000 in
theorem layer_eq (p : Path) (i j : Fin 52) : layer p i = layer p j ↔ (p i).1 = (p j).1 := by
  unfold layer
  cases (p i).1 <;> cases (p j).1 <;> cases (p 0).1 <;> decide

set_option maxHeartbeats 5000000 in
theorem layer_lt (p : Path) (i : Fin 52) : layer p i < 2 := by unfold layer; split <;> decide

set_option maxHeartbeats 5000000 in
theorem col_lt (p : Path) (i : Fin 52) : col p i < 64 := pack_lt (p i).2
open scoped Classical
set_option maxHeartbeats 5000000 in
noncomputable def assign (p : Path) (n : Nat) : Bool := decide (Seen p ((n-1)%64) ((n-1)/64))
set_option maxHeartbeats 5000000 in
theorem cell {x s : Nat} (hx : x < 64) (hs : s < 2) :
    assign p (slot x s) = true ↔ Seen p x s := by
  unfold assign slot
  rw [decide_eq_true_eq,show (1+x+64*s-1)%64 = x by omega,
    show (1+x+64*s-1)/64 = s by omega]


set_option maxHeartbeats 5000000 in
theorem forest (h : Good p) (xs : List Nat) (ok : cycleOK xs)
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
          apply (h.2 i j).mp
          unfold Wedge.Glued.near at edge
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
set_option maxHeartbeats 5000000 in
theorem cycleC (m : Good p) (xs : List Nat) (h : cycleOK xs) : Valid (assign p) (lits neg xs) := by
  apply Classical.byContradiction
  intro no
  apply forest m xs h
  intro x hx
  exact Classical.byContradiction (fun ne => no (anyOk (g:=neg) hx (negOk ne)))

end Wedge.Glued

end
section
namespace Wedge.Glued
open  Wedge
variable {p : Path} {x : Nat}
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
def idAt (p : Path) (i : Fin 52) := slot (col p i) (layer p i)
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
def inside (x : Nat) : Prop := 1 ≤ x ∧ x ≤ 128
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
instance (x) : Decidable (inside x) := by unfold inside; infer_instance
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem inv (h : inside x) : slot (project x) (sheet x) = x := by
  unfold inside at h; unfold slot project sheet; omega
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem proj (p : Path) (i) : project (idAt p i) = col p i := by
  have := col_lt p i
  unfold project idAt slot; omega
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem side (p : Path) (i) : sheet (idAt p i) = layer p i := by
  have := col_lt p i
  unfold sheet idAt slot; omega
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem bounds (p : Path) (i) : inside (idAt p i) := by
  have := col_lt p i
  have := layer_lt p i
  unfold inside idAt slot; omega
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem hit {x} (b : inside x) : assign p x = true ↔ ∃ i, idAt p i = x := by
  have eq := inv b
  have h := cell (p:=p) (x:=project x) (s:=sheet x) (by unfold project; omega)
    (by unfold inside at b; unfold sheet; omega)
  rw [eq] at h
  rw [h]
  constructor
  · rintro ⟨i,ci,li⟩
    exact ⟨i,by rw [idAt,ci,li,eq]⟩
  · rintro ⟨i,rfl⟩
    exact ⟨i,(proj p i).symm,(side p i).symm⟩
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem edge (h : Good p) (i j) :
    near (idAt p i) (idAt p j) = true ↔ i.val+1=j.val ∨ j.val+1=i.val := by
  rw [←h.2,near,proj,proj,side,side]
  by_cases e : (p i).1 = (p j).1
  · rw [if_pos ((layer_eq p i j).mpr e)]
    simp [e,col,adj_pack]
  rw [if_neg (mt (layer_eq p i j).mp e)]
  simp [e,col,pack_injective.eq_iff]
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem inj (h : Good p) : Function.Injective (idAt p) := by
  intro i j e
  have a := congrArg project e
  have b := congrArg sheet e
  rw [proj,proj] at a
  rw [side,side] at b
  exact h.1 (Prod.ext ((layer_eq _ _ _).mp b) (pack_injective a))


open scoped Classical
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
noncomputable def rank (p : Path) (x : Nat) : Nat :=
  if h : ∃ i, idAt p i = x then (Classical.choose h).val else 0
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem rankAt (g : Good p) (i : Fin 52) : rank p (idAt p i) = i.val := by
  unfold rank
  have h : ∃ j, idAt p j = idAt p i := ⟨i,rfl⟩
  rw [dif_pos h]
  exact congrArg Fin.val (inj g (Classical.choose_spec h))

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
def turn (x y z : Nat) := inside x ∧ inside y ∧ inside z ∧ near y x ∧ near y z ∧ x ≠ z
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
instance (x y z) : Decidable (turn x y z) := by unfold turn; infer_instance

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem twoSteps (g : Good p) {x y z : Nat} (t : turn x y z)
    (a : assign p x) (b : assign p y) (c : assign p z) :
    rank p x + 2 = rank p z ∨ rank p z + 2 = rank p x := by
  obtain ⟨bx,byy,bz,xy,yz,ne⟩ := t
  obtain ⟨i,rfl⟩ := (hit bx).mp a
  obtain ⟨j,rfl⟩ := (hit byy).mp b
  obtain ⟨k,rfl⟩ := (hit bz).mp c
  rw [rankAt g,rankAt g]
  have sep : i ≠ k := fun e => ne (congrArg _ e)
  have u := (edge g j i).mp xy
  have v := (edge g j k).mp yz
  omega

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
noncomputable def phase (p : Path) (x : Nat) := decide (rank p x / 2 % 2 = 1)
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem opposite (g : Good p) {x y z : Nat} (t : turn x y z)
    (a : assign p x) (b : assign p y) (c : assign p z) :
    phase p x ≠ phase p z := by
  have := twoSteps g t a b c
  unfold phase
  simp only [ne_eq,decide_eq_decide]
  omega

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
noncomputable def extended (p : Path) (start n : Nat) :=
  if n ≤ start then assign p n else phase p (n-start)
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem phaseC (g : Good p) (start : Nat) (bound : 128 ≤ start) (x y z : Nat)
    (t : turn x y z) (sign : Bool) :
    Valid (extended p start)
      (lits neg [x,y,z] ||| lits (if sign then pos else neg) [start+x,start+z]) := by
  let f := extended p start
  have same (v : Nat) (bv : inside v) : f v = assign p v := by
    unfold f extended; rw [if_pos (Nat.le_trans bv.2 bound)]
  have ext (v : Nat) (bv : inside v) : f (start+v) = phase p v := by
    unfold inside at bv; unfold f extended
    rw [if_neg (by omega),Nat.add_sub_cancel_left]
  by_cases a : assign p x
  · by_cases b : assign p y
    · by_cases c : assign p z
      · apply right
        have ne := opposite g t a b c
        rw [←ext x t.1,←ext z t.2.2.1] at ne
        cases sign <;> simp only [Bool.false_eq_true,↓reduceIte]
        · by_cases h : f (start+x)
          · exact anyOk (x:=start+z) (by simp) (negOk (fun hz => ne (h.trans hz.symm)))
          · exact anyOk (x:=start+x) (by simp) (negOk h)
        · by_cases h : f (start+x)
          · exact anyOk (x:=start+x) (by simp) (posOk h)
          · exact anyOk (x:=start+z) (by simp) (posOk (by apply Classical.byContradiction; intro hz; exact ne ((Bool.eq_false_iff.mpr h).trans (Bool.eq_false_iff.mpr hz).symm)))
      · apply left; exact anyOk (x:=z) (by simp) (negOk (by change f z ≠ true; rw [same z t.2.2.1]; exact c))
    · apply left; exact anyOk (x:=y) (by simp) (negOk (by change f y ≠ true; rw [same y t.2.1]; exact b))
  · apply left; exact anyOk (x:=x) (by simp) (negOk (by change f x ≠ true; rw [same x t.1]; exact a))

end Wedge.Glued

end
section
namespace Wedge.Glued
open Wedge
variable {p : Path} {x y z m i j : Nat}
def touches (x y : Nat) := inside x ∧ inside y ∧ near x y
theorem oneStep (g : Good p) (t : touches x y) (a : assign p x) (b : assign p y) :
    rank p x + 1 = rank p y ∨ rank p y + 1 = rank p x := by
  obtain ⟨bx,byy,xy⟩ := t
  obtain ⟨i,rfl⟩ := (hit bx).mp a
  obtain ⟨j,rfl⟩ := (hit byy).mp b
  rw [rankAt g,rankAt g]
  exact (edge g i j).mp xy
def consecutive (m i j : Nat) := (i+1)%m=j ∨ (j+1)%m=i
def label (p : Path) (m x i : Nat) := assign p x = true ∧ rank p x % m = i
theorem neighborLabel (g : Good p) (t : touches x y)
    (a : label p m x i) (b : label p m y j) : consecutive m i j := by
  obtain ⟨a,rfl⟩ := a
  obtain ⟨b,rfl⟩ := b
  rcases oneStep g t a b with e|e
  · left; rw [Nat.mod_add_mod,e]
  · right; rw [Nat.mod_add_mod,e]
theorem different (g : Good p) (t : turn x y z) (hm : m=3 ∨ m=5)
    (a : label p m x i) (b : assign p y) (c : label p m z i) : False := by
  have := twoSteps g t a.1 b c.1
  have u := a.2
  have v := c.2
  rcases hm with rfl|rfl <;> omega
variable (f : Assignment) (idx : Nat → Nat → Nat)
structure Labels (p : Path) (m : Nat) : Prop where
  phys : ∀ v, inside v → f v = assign p v
  spec : ∀ v, inside v → ∀ i, i < m → (f (idx v i) = true ↔ label p m v i)
theorem chooseC (h : Labels f idx p m) (hm : 0 < m) (hx : inside x) :
    Valid f (neg x ||| lits pos ((List.range m).map (idx x))) := by
  by_cases e : f x
  · rw [h.phys x hx] at e
    have l := Nat.mod_lt (rank p x) hm
    exact right (anyOk (List.mem_map.mpr ⟨_, List.mem_range.mpr l,rfl⟩)
      (posOk ((h.spec x hx _ l).mpr ⟨e,rfl⟩)))
  exact left (negOk e)
theorem adjacentC (h : Labels f idx p m) (g : Good p) (t : touches x y)
    (hi : i < m) (hj : j < m) (no : ¬consecutive m i j) :
    Valid f (neg (idx x i) ||| neg (idx y j)) := by
  by_cases e : f (idx x i)
  · exact right (negOk (fun b => no (neighborLabel g t ((h.spec x t.1 i hi).mp e)
      ((h.spec y t.2.1 j hj).mp b))))
  exact left (negOk e)
theorem differentC (h : Labels f idx p m) (g : Good p) (t : turn x y z)
    (hm : m=3 ∨ m=5) (hi : i < m) :
    Valid f (neg (idx x i) ||| (neg y ||| neg (idx z i))) := by
  by_cases a : f (idx x i)
  · apply right
    by_cases b : f y
    · rw [h.phys y t.2.1] at b
      exact right (negOk (fun c => different g t hm ((h.spec x t.1 i hi).mp a) b
        ((h.spec z t.2.2.1 i hi).mp c)))
    exact left (negOk b)
  exact left (negOk a)

end Wedge.Glued

end
section
namespace Wedge.Glued
open Wedge
open scoped Classical
variable {p : Path} {f : Assignment} {n : Nat}
def ind (n x i : Nat) := n + 128*i + x
noncomputable def fill (p : Path) (m n : Nat) (u : Nat) : Bool :=
  decide (label p m ((u-n-1)%128+1) ((u-n-1)/128))
noncomputable def extend (p : Path) (f : Assignment) (n u : Nat) :=
  if u ≤ n then f u else if u ≤ n+384 then fill p 3 n u else fill p 5 (n+384) u
theorem atInd (p : Path) (m n x i : Nat) (h : inside x) :
    fill p m n (ind n x i) = true ↔ label p m x i := by
  unfold inside at h
  unfold fill ind
  rw [decide_eq_true_eq,show (n+128*i+x-n-1)%128+1=x by omega,
      show (n+128*i+x-n-1)/128=i by omega]
theorem extendLabels (b : 128 ≤ n) (a : ∀ x, inside x → f x = assign p x) :
    (∀ u, u ≤ n → extend p f n u = f u) ∧
    Labels (extend p f n) (ind n) p 3 ∧ Labels (extend p f n) (ind (n+384)) p 5 := by
  have unchanged (u) (h : u ≤ n) : extend p f n u = f u := by simp [extend,h]
  have phys (v) (h : inside v) := (unchanged v (Nat.le_trans h.2 b)).trans (a v h)
  refine ⟨unchanged,⟨phys,?_⟩,⟨phys,?_⟩⟩
  · intro v hv i hi
    unfold extend
    rw [if_neg (by unfold inside at hv; unfold ind; omega),if_pos (by unfold inside at hv; unfold ind; omega)]
    exact atInd _ _ _ _ _ hv
  · intro v hv i hi
    unfold extend
    rw [if_neg (by unfold inside at hv; unfold ind; omega),if_neg (by unfold inside at hv; unfold ind; omega)]
    exact atInd _ _ _ _ _ hv

end Wedge.Glued

end
section
namespace Wedge
open Wedge

set_option maxHeartbeats 2000000 in
theorem oddBudget {p k w d} (h : Sheet p k w d) (hk : k%2=1) :
    odd6 (col p 0) = odd6 (col p 51) ∧
    (emptyCols w).countP odd6 + bit (col p 0) = cap k := by
  have a := h.split odd6
  rw [show cube.countP odd6 = 32 by decide] at a
  have b := h.balance
  have c := h.area
  unfold cap
  unfold bit at *
  cases x : odd6 (col p 0) <;> cases y : odd6 (col p 51) <;>
    simp only [x,y,Bool.false_eq_true,↓reduceIte] at b ⊢ <;> first | omega | exact ⟨True.intro,by omega⟩

set_option maxHeartbeats 2000000 in
theorem tight {p k w d} (h : Sheet p k w d) (hk : k%2=1)
    (s : List Nat) (sub : s ⊆ d) (mono : ∀ x ∈ s, odd6 x = false) :
    cube.countP (near s) + bit (col p 0) ≤ 2*s.length + cap k := by
  have m : (emptyCols w).countP (near s) ≤ (emptyCols w).countP odd6 := by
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
    exact List.mem_filter.mpr ⟨hx,by simpa using f⟩
  have := h.union s sub
  have a := h.split (near s)
  have b := (oddBudget h hk).2
  omega

end Wedge

end
section
namespace Wedge.Slack
open Wedge
set_option maxHeartbeats 3000000 in
def mult (s : List Nat) (x : Nat) := s.countP (fun y => adjacent y x)
set_option maxHeartbeats 3000000 in
def demand (s l : List Nat) := ((l.map (mult s)).sum)
set_option maxHeartbeats 3000000 in
def outside (s : List Nat) (x : Nat) := decide (mult s x = 0)
set_option maxHeartbeats 3000000 in
def extra (s l : List Nat) := (l.map fun x => mult s x - 1).sum
set_option maxHeartbeats 3000000 in
def pool (s l : List Nat) := l.countP fun x => decide (0 < mult s x)
set_option maxHeartbeats 3000000 in
def side (b : Bool) := cube.filter (shade b)
set_option maxHeartbeats 3000000 in
def losses (s w : List Nat) (b : Bool) :=
  ((side b).filter fun x => !w.contains x).countP (outside s) +
  extra s ((side b).filter w.contains)
set_option maxHeartbeats 3000000 in
theorem debit (s w l : List Nat) :
    pool s l + ((l.filter fun x => !w.contains x).countP (outside s) + extra s (l.filter w.contains)) =
    (l.filter fun x => !w.contains x).length + demand s (l.filter w.contains) := by
  induction l with
  | nil => simp [pool,extra,demand]
  | cons x l ih =>
    cases hx : w.contains x <;> by_cases hz : mult s x = 0 <;>
      simp only [pool,extra,demand,List.countP_cons,List.filter_cons,List.map_cons,List.sum_cons,
        hx,Bool.not_true,Bool.not_false,if_true,Bool.false_eq_true,if_false,List.length_cons,
        outside,decide_eq_true_eq] at * <;> (repeat' split) <;> omega
set_option maxHeartbeats 3000000 in
theorem countMore (x : Nat) (s l : List Nat) :
    demand (x::s) l = l.countP (adjacent x) + demand s l := by
  induction l with
  | nil => simp [demand]
  | cons z l ih =>
    simp only [demand,List.map_cons,List.sum_cons,List.countP_cons,mult] at *
    split <;> omega
variable {p : Path} {k : Nat} {w d : List Nat}
set_option maxHeartbeats 3000000 in
theorem paid (h : Sheet p k w d) (s : List Nat) (sub : s ⊆ d) (b : Bool) :
    demand s ((side b).filter w.contains) ≤ 2*s.length := by
  induction s with
  | nil =>
    have zero (l : List Nat) : demand [] l = 0 := by
      induction l <;> simp_all only [demand,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
        mult,List.countP_nil,Nat.zero_add]
    rw [zero]; simp
  | cons x s ih =>
    have nd : (side b).Nodup := List.nodup_range.sublist List.filter_sublist
    have one : ((side b).filter w.contains).countP (adjacent x) ≤ w.countP (adjacent x) := by
      simp only [List.countP_eq_length_filter]
      apply List.Nodup.length_le_of_subset ((nd.sublist List.filter_sublist).sublist List.filter_sublist)
      intro z hz
      simp only [List.mem_filter,List.contains_iff_mem] at hz ⊢
      exact ⟨hz.1.2,hz.2⟩
    have := h.degree x (sub (by simp))
    have := ih (fun _ hz => sub (List.mem_cons_of_mem _ hz))
    rw [countMore,List.length_cons]
    omega
set_option maxHeartbeats 3000000 in
theorem cut (h : Sheet p k w d) (s : List Nat) (sub : s ⊆ d) (b : Bool) :
    pool s (side b) + losses s w b ≤ cap k + 2*s.length := by
  have a := (h.capacity.2 b).2
  rw [List.countP_eq_length_filter] at a
  have bound : ((side b).filter fun x => !w.contains x).length ≤ cap k := by
    simpa only [side,emptyCols,List.filter_filter,Bool.and_comm] using a
  unfold losses
  rw [debit]
  exact Nat.add_le_add bound (paid h s sub b)
set_option maxHeartbeats 3000000 in
theorem oddCut (h : Sheet p k w d) (hk : k%2=1) (s : List Nat) (sub : s ⊆ d) :
    pool s (side true) + losses s w true + bit (col p 0) ≤ cap k + 2*s.length := by
  have a := (oddBudget h hk).2
  rw [List.countP_eq_length_filter] at a
  have bound : ((side true).filter fun x => !w.contains x).length + bit (col p 0) = cap k := by
    simpa [side,emptyCols,shade,List.filter_filter,Bool.and_comm] using a
  unfold losses
  rw [debit]
  have := paid h s sub true
  omega

end Wedge.Slack

end
section
namespace Wedge.Slack
open Wedge
set_option maxHeartbeats 3000000 in
theorem charge5_0 {p : Path} {w d} (h : Sheet p 5 w d) (sub : [0, 40, 48] ⊆ d) :
    losses [0, 40, 48] w true + bit (col p 0) ≤ 2 := by
  have t := oddCut h (by decide) _ sub
  rw [show pool [0, 40, 48] (side true) = 13 by decide +kernel] at t
  simp only [cap,List.length_cons,List.length_nil] at t; omega
set_option maxHeartbeats 3000000 in
theorem charge5_1 {p : Path} {w d} (h : Sheet p 5 w d) (sub : [0, 12, 48] ⊆ d) :
    losses [0, 12, 48] w true + bit (col p 0) ≤ 1 := by
  have t := oddCut h (by decide) _ sub
  rw [show pool [0, 12, 48] (side true) = 14 by decide +kernel] at t
  simp only [cap,List.length_cons,List.length_nil] at t; omega
set_option maxHeartbeats 3000000 in
theorem charge6_0 {p : Path} {w d} (h : Sheet p 6 w d) (sub : [0, 40, 48] ⊆ d) :
    losses [0, 40, 48] w true ≤ 2 := by
  have t := cut h _ sub true
  rw [show pool [0, 40, 48] (side true) = 13 by decide +kernel] at t
  simp only [cap,List.length_cons,List.length_nil] at t; omega
set_option maxHeartbeats 3000000 in
theorem charge6_1 {p : Path} {w d} (h : Sheet p 6 w d) (sub : [0, 12, 48] ⊆ d) :
    losses [0, 12, 48] w true ≤ 1 := by
  have t := cut h _ sub true
  rw [show pool [0, 12, 48] (side true) = 14 by decide +kernel] at t
  simp only [cap,List.length_cons,List.length_nil] at t; omega
set_option maxHeartbeats 3000000 in
theorem charge7_0 {p : Path} {w d} (h : Sheet p 7 w d) (sub : [0, 24, 40, 48] ⊆ d) :
    losses [0, 24, 40, 48] w true + bit (col p 0) ≤ 2 := by
  have t := oddCut h (by decide) _ sub
  rw [show pool [0, 24, 40, 48] (side true) = 16 by decide +kernel] at t
  simp only [cap,List.length_cons,List.length_nil] at t; omega
set_option maxHeartbeats 3000000 in
theorem charge7_1 {p : Path} {w d} (h : Sheet p 7 w d) (sub : [0, 36, 40, 48] ⊆ d) :
    losses [0, 36, 40, 48] w true + bit (col p 0) ≤ 3 := by
  have t := oddCut h (by decide) _ sub
  rw [show pool [0, 36, 40, 48] (side true) = 15 by decide +kernel] at t
  simp only [cap,List.length_cons,List.length_nil] at t; omega
set_option maxHeartbeats 3000000 in
theorem charge7_2 {p : Path} {w d} (h : Sheet p 7 w d) (sub : [0, 20, 40, 48] ⊆ d) :
    losses [0, 20, 40, 48] w true + bit (col p 0) ≤ 2 := by
  have t := oddCut h (by decide) _ sub
  rw [show pool [0, 20, 40, 48] (side true) = 16 by decide +kernel] at t
  simp only [cap,List.length_cons,List.length_nil] at t; omega
set_option maxHeartbeats 3000000 in
theorem charge7_3 {p : Path} {w d} (h : Sheet p 7 w d) (sub : [0, 60, 12, 48] ⊆ d) :
    losses [0, 60, 12, 48] w true + bit (col p 0) ≤ 2 := by
  have t := oddCut h (by decide) _ sub
  rw [show pool [0, 60, 12, 48] (side true) = 16 by decide +kernel] at t
  simp only [cap,List.length_cons,List.length_nil] at t; omega

end Wedge.Slack

end
section
namespace Wedge.Slack
open Wedge
def penalty (s w : List Nat) (x : Nat) :=
  if w.contains x then mult s x - 1 else if mult s x = 0 then 1 else 0
theorem sumLoss (s w l : List Nat) :
    ((l.filter fun x => !w.contains x).countP (outside s) + extra s (l.filter w.contains)) =
    (l.map (penalty s w)).sum := by
  induction l with
  | nil => simp [extra]
  | cons x l ih =>
    cases a : w.contains x <;>
      simp only [List.filter_cons,a,penalty,extra,List.map_cons,List.sum_cons,Bool.not_true,
         Bool.not_false,Bool.false_eq_true,if_true,if_false,List.countP_cons,outside,decide_eq_true_eq] at *
    all_goals omega
theorem point (s w l : List Nat) (x : Nat) (hx : x ∈ l) :
    penalty s w x ≤ (l.map (penalty s w)).sum := by
  induction l with
  | nil => simp at hx
  | cons a l ih =>
    rw [List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp hx with rfl|h
    · omega
    have := ih h
    omega
theorem pair (s w l : List Nat) (x y : Nat) (hx : x ∈ l) (hy : y ∈ l) (ne : x ≠ y) :
    penalty s w x + penalty s w y ≤ (l.map (penalty s w)).sum := by
  induction l with
  | nil => simp at hx
  | cons a l ih =>
    rw [List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp hx with rfl|h <;> rcases List.mem_cons.mp hy with rfl|k
    · contradiction
    · have := point s w l y k; omega
    · have := point s w l x h; omega
    · have := ih h k; omega
def regular (s w : List Nat) (x : Nat) := penalty s w x = 0
variable {p : Path} {k : Nat} {w d : List Nat}
theorem pairCut (h : Sheet p k w d) (hk : k=5 ∨ k=6) (sub : [0,12,48] ⊆ d)
    (x y : Nat) (hx : x ∈ side true) (hy : y ∈ side true) (ne : x ≠ y) :
    regular [0,12,48] w x ∨ regular [0,12,48] w y := by
  have a : losses [0,12,48] w true ≤ 1 := by
    rcases hk with rfl|rfl
    · have := charge5_1 h sub; omega
    exact charge6_1 h sub
  unfold losses at a
  rw [sumLoss] at a
  have := pair [0,12,48] w _ x y hx hy ne
  unfold regular; omega
theorem endCut (h : Sheet p 5 w d) (sub : [0,12,48] ⊆ d)
    (x : Nat) (hx : x ∈ side true) (odd : odd6 (col p 0)) :
    regular [0,12,48] w x := by
  have a := charge5_1 h sub
  unfold losses bit at a
  rw [sumLoss,if_pos odd] at a
  have := point [0,12,48] w _ x hx
  unfold regular; omega

end Wedge.Slack

end
section
namespace Wedge.Glued
open Wedge
set_option maxHeartbeats 2000000 in
def miss (w : List Nat) (x : Nat) := ((List.range x).filter fun y => !w.contains y).length
set_option maxHeartbeats 2000000 in
def hole (x : Nat) := 345+x
set_option maxHeartbeats 2000000 in
def threshold (x j : Nat) := 408+18*x+j
set_option maxHeartbeats 2000000 in
noncomputable def counter (w : List Nat) (f : Assignment) (n : Nat) : Bool :=
  if n ≤ 344 then f n else if n ≤ 408 then !(w.contains (n-345))
  else decide ((n-409)%18+1 ≤ miss w ((n-409)/18))
set_option maxHeartbeats 2000000 in
theorem step (w : List Nat) (x : Nat) :
    miss w (x+1) = miss w x + if x ∈ w then 0 else 1 := by
  unfold miss
  rw [List.range_succ,List.filter_append,List.length_append]
  by_cases hx : x ∈ w <;> simp [hx]
variable {f : Assignment} {w : List Nat}
set_option maxHeartbeats 2000000 in
structure Counts (f : Assignment) (w : List Nat) : Prop where
  empty : ∀ x, x<64 → (f (hole x) = true ↔ x ∉ w)
  value : ∀ x j, x≤64 → 1≤j → j≤18 → (f (threshold x j) = true ↔ j ≤ miss w x)
set_option maxHeartbeats 2000000 in
theorem counterOK (w : List Nat) (f : Assignment) : Counts (counter w f) w := by
  constructor
  · intro x hx
    rw [counter,if_neg (by unfold hole;omega),if_pos (by unfold hole;omega)]
    simp [hole]
  intro x j _ h l
  unfold counter threshold
  rw [if_neg (by omega),if_neg (by omega),decide_eq_true_eq,
      show (408+18*x+j-409)%18+1=j by omega,show (408+18*x+j-409)/18=x by omega]
set_option maxHeartbeats 2000000 in
theorem stayC (h : Counts f w) (x j : Nat) (hx : x < 64) (ok : 1≤j ∧ j≤18) :
    Valid f (neg (threshold x j) ||| pos (threshold (x+1) j)) := by
  by_cases b : f (threshold x j)
  · apply right; apply posOk
    rw [h.value _ _ (by omega) ok.1 ok.2] at b
    rw [h.value _ _ (by omega) ok.1 ok.2]
    rw [step];omega
  exact left (negOk b)
set_option maxHeartbeats 2000000 in
theorem firstC (h : Counts f w) (x : Nat) (hx : x<64) :
    Valid f (neg (hole x) ||| pos (threshold (x+1) 1)) := by
  by_cases a : f (hole x)
  · apply right; apply posOk
    rw [h.value _ _ (by omega) (by decide) (by decide),step,if_neg ((h.empty _ hx).mp a)]
    omega
  exact left (negOk a)
set_option maxHeartbeats 2000000 in
theorem incC (h : Counts f w) (x j : Nat) (ok : x<64 ∧ 2≤j ∧ j≤18) :
    Valid f (neg (hole x) ||| (neg (threshold x (j-1)) ||| pos (threshold (x+1) j))) := by
  by_cases a : f (hole x)
  · apply right
    by_cases b : f (threshold x (j-1))
    · apply right; apply posOk
      obtain ⟨hx,l,u⟩ := ok
      rw [h.value _ _ (by omega) (by omega) (by omega)] at b
      rw [h.value _ _ (by omega) (by omega) u,step,if_neg ((h.empty _ hx).mp a)]
      omega
    exact left (negOk b)
  exact left (negOk a)
set_option maxHeartbeats 2000000 in
theorem capC {p : Path} {d} (s : Sheet p 5 w d) (h : Counts f w) :
    Valid f (neg (threshold 64 18)) := by
  apply negOk
  rw [ne_eq,h.value _ _ (by decide) (by decide) (by decide)]
  have b : miss w 64 = 12+5 := s.capacity.1
  omega

end Wedge.Glued

end
section
namespace CertFive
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
end CertFive

namespace CertFive
open Wedge
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x s : Nat) := 129+x+64*s
def digit (x s i : Nat) := 257+12*s + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,12,48]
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

abbrev columns := Wedge.Slack.side
abbrev mult := Wedge.Slack.mult ports
def eligible (x s : Nat) := x ∈ columns true ∧ s<2 ∧ mult x ≠ 1
instance (x s) : Decidable (eligible x s) := by unfold eligible; infer_instance
def satisfied (f : Assignment) (x s : Nat) :=
  if mult x = 0 then present f x else f (slot x s) ≠ true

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

end CertFive

open Wedge
namespace Q7.FiveReach
open  CertFive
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
structure Physical (d t : List Nat) (p : Path) : Prop where
  ord : Good p
  sh : Wedge.Sheet p 5 t d
  num : (p 0).1 ≠ (p 51).1
  dbl : ∀ x ∈ ports, Double p x

variable {p : Path} {d : List Nat} {t : List Nat}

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
theorem Physical.both (h : Physical d t p) (x s : Nat) (hx : x ∈ ports) (hs : s < 2) :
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
theorem Physical.endLayer (h : Physical d t p) : layer p 51 = 1 := by
  have a := h.num
  exact if_neg (Ne.symm a)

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
theorem Physical.conflict (h : Physical d t p) (k : Nat) (_ : k < 12)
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
theorem Physical.present_iff (h : Physical d t p) {x : Nat} (hx : x<64) :
    present (assign p) x ↔ x ∈ t := by
  rw [present, cell hx (by decide),cell hx (by decide), h.sh.seen]
  constructor
  · rintro (⟨i,e,_⟩ | ⟨i,e,_⟩) <;> exact ⟨i,e⟩
  · rintro ⟨i,e⟩
    have := layer_lt p i
    by_cases a : layer p i = 0
    · exact Or.inl ⟨i,e,a⟩
    · exact Or.inr ⟨i,e,by omega⟩
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem Physical.forest (h : Physical d t p) (xs : List Nat) (ok : cycleOK xs)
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
          unfold CertFive.near at edge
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

end Q7.FiveReach

end
section
namespace Q7.FiveReach
open  CertFive Wedge
variable {p : Path} {d t : List Nat}
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
def idAt (p : Path) (i : Fin 52) := slot (col p i) (layer p i)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
def inside (x : Nat) : Prop := 1 ≤ x ∧ x ≤ 128
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
instance (x) : Decidable (inside x) := by unfold inside; infer_instance
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
theorem inv (h : inside x) : slot (project x) (sheet x) = x := by
  unfold inside at h; unfold slot project sheet; omega
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
theorem proj (p : Path) (i) : project (idAt p i) = col p i := by
  have := col_lt p i
  unfold project idAt slot; omega
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
theorem side (p : Path) (i) : sheet (idAt p i) = layer p i := by
  have := col_lt p i
  unfold sheet idAt slot; omega
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
theorem bounds (p : Path) (i) : inside (idAt p i) := by
  have := col_lt p i
  have := layer_lt p i
  unfold inside idAt slot; omega
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
theorem hit {x} (b : inside x) : assign p x = true ↔ ∃ i, idAt p i = x := by
  have eq := inv b
  have h := cell (p:=p) (x:=project x) (s:=sheet x) (by unfold project; omega)
    (by unfold inside at b; unfold sheet; omega)
  rw [eq] at h
  rw [h]
  constructor
  · rintro ⟨i,ci,li⟩
    exact ⟨i,by rw [idAt,ci,li,eq]⟩
  · rintro ⟨i,rfl⟩
    exact ⟨i,(proj p i).symm,(side p i).symm⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
theorem edge (h : Physical d t p) (i j) :
    near (idAt p i) (idAt p j) = true ↔ i.val+1=j.val ∨ j.val+1=i.val := by
  rw [←h.ord.2,CertFive.near,proj,proj,side,side]
  by_cases e : (p i).1 = (p j).1
  · rw [if_pos ((layer_eq p i j).mpr e)]
    simp [e,col,adj_pack]
  rw [if_neg (mt (layer_eq p i j).mp e)]
  simp [e,col,pack_injective.eq_iff]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
theorem inj (h : Physical d t p) : Function.Injective (idAt p) := by
  intro i j e
  have a := congrArg project e
  have b := congrArg sheet e
  rw [proj,proj] at a
  rw [side,side] at b
  exact h.ord.1 (Prod.ext ((layer_eq _ _ _).mp b) (pack_injective a))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
def triple (x : Nat) (ns : List Nat) := inside x ∧ ns.Nodup ∧ ns.length=3 ∧
  ∀ y ∈ ns, inside y ∧ near x y = true
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
instance (x ns) : Decidable (triple x ns) := by unfold triple; infer_instance
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
theorem upper (h : Physical d t p) (x ns) (ok : triple x ns)
    (a : assign p x) (all : ∀ y ∈ ns, assign p y = true) : False := by
  obtain ⟨i,rfl⟩ := (hit ok.1).mp a
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(i.val+1)%52,by omega⟩
  have sub : ns ⊆ [idAt p l,idAt p r] := by
    intro y hy
    obtain ⟨b,e⟩ := ok.2.2.2 y hy
    obtain ⟨j,rfl⟩ := (hit b).mp (all y hy)
    rcases (edge h i j).mp e with f|f
    · have : j=r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show i.val+1<52 by omega)];omega)
      simp [this]
    · have : j=l := Fin.ext (by simp [l];omega)
      simp [this]
  have a := ok.2.1.length_le_of_subset sub
  rw [ok.2.2.1] at a
  contradiction

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
def six (x : Nat) (ns : List Nat) := inside x ∧ ns.Nodup ∧ ns.length=6 ∧
  ∀ y ∈ ns, inside y ∧ near x y = true
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
instance (x ns) : Decidable (six x ns) := by unfold six; infer_instance
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
theorem sixCap {x : Nat} {ys : List Nat} (nd : ys.Nodup) (ad : ∀ y ∈ ys, adjacent x y) :
    ys.length ≤ 6 := by
  apply List.Nodup.length_le_of_subset nd (l₂:=[1,2,4,8,16,32].map (fun z => x ^^^ z))
  intro y hy
  exact List.mem_map.mpr ⟨x ^^^ y,List.contains_iff_mem.mp (ad y hy),
    by rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
theorem cap7 (x : Nat) (bx : inside x) (ys : List Nat) (nd : ys.Nodup)
    (ad : ∀ y ∈ ys, inside y ∧ near x y = true) : ys.length ≤ 7 := by
  let l := slot (project x) (1-sheet x) ::
    [1,2,4,8,16,32].map (fun z => slot (project x ^^^ z) (sheet x))
  apply List.Nodup.length_le_of_subset nd (l₂:=l)
  intro y hy
  obtain ⟨b,e⟩ := ad y hy
  unfold CertFive.near at e
  split at e
  · rename_i a
    exact List.mem_cons.mpr (.inr (List.mem_map.mpr ⟨_,List.contains_iff_mem.mp e,by
      rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor,a,inv b]⟩))
  · rename_i a
    have eq : 1-sheet x = sheet y := by
      unfold inside at b bx
      unfold sheet at *
      omega
    exact List.mem_cons.mpr (.inl (by rw [beq_iff_eq.mp e,eq,inv b]))

end Q7.FiveReach

end
section
namespace Q7.FiveReach
open  CertFive Wedge
variable {p : Path} {d t : List Nat}
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 16000 in
theorem Physical.sub (h : Physical d t p) : ports ⊆ d :=
  fun x hx => (h.sh.ports x).mpr (h.dbl x hx)
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 16000 in
theorem lower (h : Physical d t p) (x ns) (ok : six x ns) (a : assign p x) :
    assign p (endpoint (project x) (sheet x)) = true ∨
    ∃ y ∈ ns, assign p y = true := by
  obtain ⟨i,rfl⟩ := (hit ok.1).mp a
  rw [proj,side]
  by_cases l : i=0
  · subst i
    left
    rw [show layer p 0 = 0 by simp [layer]]
    exact (atEnd (col_lt _ _) (by decide)).mpr rfl
  by_cases r : i=51
  · subst i
    left
    rw [h.endLayer]
    exact (atEnd (col_lt _ _) (by decide)).mpr rfl
  right
  let u : Fin 52 := ⟨i.val-1,by omega⟩
  let v : Fin 52 := ⟨i.val+1,by omega⟩
  have ui : u.val+1=i.val := by simp [u];omega
  have iv : i.val+1=v.val := rfl
  apply Classical.byContradiction
  intro no
  have miss (j) : idAt p j ∉ ns := fun m => no ⟨_,m,(hit (bounds p j)).mpr ⟨j,rfl⟩⟩
  have ne : idAt p u ≠ idAt p v := fun e => by have := inj h e; omega
  have nd : (idAt p u :: idAt p v :: ns).Nodup := List.nodup_cons.mpr
    ⟨by simp [ne,miss],List.nodup_cons.mpr ⟨miss v,ok.2.1⟩⟩
  have z := cap7 _ ok.1 _ nd (by
    intro y hy
    rcases List.mem_cons.mp hy with rfl|m
    · exact ⟨bounds _ _,(edge h _ _).mpr (.inr ui)⟩
    rcases List.mem_cons.mp m with rfl|m
    · exact ⟨bounds _ _,(edge h _ _).mpr (.inl iv)⟩
    exact ok.2.2.2 _ m)
  simp [ok.2.2.1] at z


end Q7.FiveReach

end
section
namespace Q7.FiveReach
open Wedge CertFive
open scoped Classical
noncomputable def start (p : Path) (d : List Nat) (n : Nat) : Bool :=
  if n ≤ 280 then assign p n else decide (n-281 ∈ d)
noncomputable def middle (p : Path) (d t : List Nat) (n : Nat) : Bool :=
  if n ≤ 1578 then Wedge.Glued.counter t (start p d) n else Wedge.Glued.phase p (n-1578)
noncomputable def total (t : List Nat) (p : Path) (d : List Nat) :=
  Wedge.Glued.extend p (middle p d t) 1706
variable {p : Path} {d t : List Nat}
theorem small (n : Nat) (b : n ≤ 1578) :
    total t p d n = Wedge.Glued.counter t (start p d) n := by
  unfold total Wedge.Glued.extend
  rw [if_pos (by omega),middle,if_pos b]
theorem beforeF {x : Nat} (b : x ≤ 280) : total t p d x = assign p x := by
  rw [small _ (by omega),Wedge.Glued.counter,if_pos (by omega),start,if_pos b]
theorem counters : Wedge.Glued.Counts (total t p d) t := by
  constructor
  · intro x hx
    rw [small _ (by unfold Wedge.Glued.hole;omega)]
    exact (Wedge.Glued.counterOK _ _).empty _ hx
  intro x j hx hj jl
  rw [small _ (by unfold Wedge.Glued.threshold;omega)]
  exact (Wedge.Glued.counterOK _ _).value _ _ hx hj jl
theorem basePhysical (x : Nat) (b : Wedge.Glued.inside x) : middle p d t x = Wedge.Glued.assign p x := by
  unfold Wedge.Glued.inside at b
  rw [middle,if_pos (by omega),Wedge.Glued.counter,if_pos (by omega),start,if_pos (by omega)]
  unfold assign Wedge.Glued.assign
  simp only [decide_eq_decide,if_pos b.2] <;> rfl
theorem labels : Wedge.Glued.Labels (total t p d) (Wedge.Glued.ind 1706) p 3 ∧
    Wedge.Glued.Labels (total t p d) (Wedge.Glued.ind 2090) p 5 :=
  (Wedge.Glued.extendLabels (n:=1706) (by decide) (basePhysical (p:=p) (d:=d) (t:=t))).2

end Q7.FiveReach

end
section
namespace Q7.FiveReach
open Wedge CertFive
variable {p : Path} {d t : List Nat} (h : Physical d t p)
set_option maxHeartbeats 3000000 in
def D (x : Nat) := 281+x
set_option maxHeartbeats 3000000 in
theorem delta (x : Nat) (b : x<64) : total t p d (D x) = true ↔ x ∈ d := by
  rw [small _ (by unfold D;omega),Wedge.Glued.counter,if_pos (by unfold D;omega),start,
      if_neg (by unfold D;omega),decide_eq_true_eq]
  simp [D]
include h
set_option maxHeartbeats 3000000 in
theorem portPin (x s : Nat) (a : x ∈ d) (u : s<2) : Valid (total t p d) (pos (slot x s)) := by
  obtain ⟨i,_,_,l,_⟩ := (h.sh.ports x).mp a
  have b : x < 64 := l ▸ col_lt p i
  apply posOk
  rw [beforeF (by unfold slot;omega),cell b u]
  obtain ⟨i,j,_,l,r,dif⟩ := (h.sh.ports x).mp a
  have ne := mt (layer_eq p i j).mp dif
  have := layer_lt p i
  have := layer_lt p j
  by_cases e : layer p i = s
  · exact ⟨i,l,e⟩
  exact ⟨j,r,by omega⟩
set_option maxHeartbeats 3000000 in
theorem dblC (x s : Nat) (ok : x<64 ∧ s<2) :
    Valid (total t p d) (neg (D x) ||| pos (slot x s)) := by
  by_cases a : total t p d (D x)
  · exact right (portPin h x s ((delta _ ok.1).mp a) ok.2)
  exact left (negOk a)
set_option maxHeartbeats 3000000 in
theorem absent (x : Nat) (b : x<64) (no : x ∉ d) :
    Valid (total t p d) (neg (slot x 0) ||| neg (slot x 1)) := by
  by_cases a : total t p d (slot x 0)
  · apply right;apply negOk;intro u
    rw [beforeF (by unfold slot;omega),cell b (by decide)] at a
    rw [beforeF (by unfold slot;omega),cell b (by decide)] at u
    obtain ⟨i,l,v⟩ := a
    obtain ⟨j,r,w⟩ := u
    have dif : (p i).1 ≠ (p j).1 := fun e => by have := (layer_eq _ _ _).mpr e; omega
    apply no
    apply (h.sh.ports x).mpr
    rcases Wedge.close h.ord (l.trans r.symm) with e|e|e
    · exact False.elim (dif (congrArg (fun a => (p a).1) e))
    · exact ⟨i,j,e,l,r,dif⟩
    exact ⟨j,i,e,r,l,Ne.symm dif⟩
  exact left (negOk a)
variable {r : List Nat} (sub : r ⊆ d)
include sub
set_option maxHeartbeats 3000000 in
theorem uniqueC (size : r.length=4) (nd : r.Nodup) (x y : Nat)
    (ok : x<64 ∧ y<64 ∧ x ∉ r ∧ y ∉ r ∧ x≠y) :
    Valid (total t p d) ((neg (slot x 0) ||| neg (slot x 1)) ||| (neg (slot y 0) ||| neg (slot y 1))) := by
  by_cases a : x ∈ d
  · apply right;apply absent h y ok.2.1;intro b
    have nd2 : (x::y::r).Nodup := by simp [ok.2.2.2.2,ok.2.2.1,ok.2.2.2.1,nd]
    have s : x::y::r ⊆ d := by
      intro z hz
      rcases List.mem_cons.mp hz with rfl|u
      · exact a
      rcases List.mem_cons.mp u with rfl|v
      · exact b
      exact sub v
    have := List.Nodup.length_le_of_subset nd2 s
    simp [size,h.sh.size] at this
  exact left (absent h x ok.1 a)

end Q7.FiveReach

end
section
namespace Q7.FiveReach
open CertFive Wedge
variable {p : Path} {d t : List Nat} (h : Physical d t p)
set_option maxHeartbeats 3000000 in
def regularClause (x s : Nat) :=
  if mult x = 0 then pos (slot x 0) ||| pos (slot x 1) else neg (slot x s)
include h
set_option maxHeartbeats 3000000 in
theorem reg (x s : Nat) (e : eligible x s) (r : Wedge.Slack.regular ports t x) :
    Valid (total t p d) (regularClause x s) := by
  have b : x<64 := List.mem_range.mp (List.mem_filter.mp e.1).1
  change (if t.contains x then mult x - 1 else if mult x = 0 then 1 else 0) = 0 at r
  unfold regularClause
  split
  · rename_i z
    have hx : x ∈ t := by
      apply Classical.byContradiction; intro m
      simp [m,z] at r
    rcases (h.present_iff b).mpr hx with a|a
    · apply left; apply posOk; rw [beforeF (by unfold slot;omega)]; exact a
    apply right; apply posOk; rw [beforeF (by unfold slot;omega)]; exact a
  · rename_i z
    have m : x ∉ t := by
      intro hx
      have := e.2.2
      simp [hx] at r; omega
    have u := e.2.1
    apply negOk
    rw [beforeF (by unfold slot;omega)]
    intro a
    apply m; apply (h.present_iff b).mp
    rcases (show s=0 ∨ s=1 by omega) with rfl|rfl
    · exact Or.inl a
    exact Or.inr a
set_option maxHeartbeats 3000000 in
theorem jointC (x s y a : Nat) (ok : eligible x s ∧ eligible y a ∧ x ≠ y) :
    Valid (total t p d) (regularClause x s ||| regularClause y a) := by
  rcases Wedge.Slack.pairCut h.sh (Or.inl rfl) h.sub x y ok.1.1 ok.2.1.1 ok.2.2 with r|r
  · exact left (reg h _ _ ok.1 r)
  exact right (reg h _ _ ok.2.1 r)
set_option maxHeartbeats 3000000 in
theorem endpointC (x s y a : Nat) (ok : eligible x s ∧ y<64 ∧ a<2 ∧ odd6 y) :
    Valid (total t p d) (regularClause x s ||| neg (endpoint y a)) := by
  obtain ⟨e,b,u,o⟩ := ok
  by_cases m : total t p d (endpoint y a)
  · rw [beforeF (by unfold endpoint;omega),atEnd b u] at m
    apply left; apply reg h _ _ e
    apply Wedge.Slack.endCut h.sh h.sub _ e.1
    have q := (Wedge.oddBudget h.sh (by decide)).1
    unfold endCol at m
    split at m
    · rw [m];exact o
    rw [q,m];exact o
  exact right (negOk m)
set_option maxHeartbeats 3000000 in
theorem missingC (x : Nat) (b : x<64) :
    Valid (total t p d) ((pos (slot x 0) ||| pos (slot x 1)) ||| pos (Wedge.Glued.hole x)) := by
  by_cases hx : x ∈ t
  · apply left
    rcases (h.present_iff b).mpr hx with a|a
    · apply left; apply posOk; rw [beforeF (by unfold slot;omega)]; exact a
    apply right; apply posOk; rw [beforeF (by unfold slot;omega)]; exact a
  exact right (posOk ((counters.empty _ b).mpr hx))

end Q7.FiveReach

end
section
namespace Q7.FiveReach
open CertFive Wedge
variable {p : Path} {d t : List Nat} (h : Physical d t p)

variable (ext : Path → List Nat → Nat → Bool) (before : ∀ {d : List Nat} {x : Nat}, x ≤ 280 → ext p d x = assign p x)
include before
include h
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem up (x ns) (ok : triple x ns) :
    Valid (ext p d) (neg x ||| lits neg ns) := by
  by_cases a : ext p d x
  · apply right
    apply Classical.byContradiction
    intro no
    rw [before (by have := ok.1; unfold inside at *;omega)] at a
    apply upper h x ns ok a
    intro y hy
    have b := (ok.2.2.2 y hy).1
    rw [←before (d:=d) (by unfold inside at b; omega)]
    exact Classical.byContradiction (fun ne => no (anyOk (g:=neg) hy (negOk ne)))
  exact left (negOk a)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem low (x ns) (ok : six x ns) :
    Valid (ext p d) (neg x ||| lits pos ns |||
      pos (endpoint (project x) (sheet x))) := by
  have b := ok.1
  unfold inside at b
  by_cases a : ext p d x
  · rw [before (by omega)] at a
    rcases lower h x ns ok a with z|⟨y,hy,r⟩
    · apply right
      apply posOk
      rw [before (by unfold endpoint project sheet; omega)]
      exact z
    · apply left; apply right
      apply anyOk (g:=pos) hy
      apply posOk
      have byy := (ok.2.2.2 y hy).1
      rw [before (by unfold inside at byy;omega)]
      exact r
  exact left (left (negOk a))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem cycle (xs) (ok : cycleOK xs) : Valid (ext p d) (lits neg xs) := by
  apply Classical.byContradiction
  intro no
  apply h.forest xs ok
  intro x hx
  have b := ok.2.2 x hx
  rw [←before (d:=d) (by omega)]
  exact Classical.byContradiction (fun ne => no (anyOk (g:=neg) hx (negOk ne)))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem pinC (x s : Nat) (ok : x ∈ ports ∧ s < 2) :
    Valid (ext p d) (pos (slot x s)) := by
  have b : x<64 := by have := ok.1; simp [ports] at this;omega
  apply posOk
  rw [before (by unfold slot;omega)]
  exact (cell b ok.2).mpr (h.both x s ok.1 ok.2)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem bitC (x s i : Nat) (ok : x < 64 ∧ s < 2 ∧ i < 6) :
    Valid (ext p d) (neg (endpoint x s) ||| pos (digit x s i)) := by
  by_cases a : ext p d (endpoint x s)
  · apply right; apply posOk
    rw [before (by unfold endpoint;omega)] at a
    rw [before (by unfold digit;cases x.testBit i <;> simp <;> omega)]
    exact bits ok.1 ok.2.1 ok.2.2 a
  exact left (negOk a)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem conC (k : Nat) (ok : k < 12) :
    Valid (ext p d) (neg (257+2*k) ||| neg (258+2*k)) := by
  by_cases a : ext p d (257+2*k)
  · apply right; apply negOk
    rw [before (by omega)] at a
    rw [before (by omega)]
    exact h.conflict k ok a
  exact left (negOk a)



end Q7.FiveReach

end
section
namespace Wedge.Glued
open Wedge
open Q7.FiveReach (middle basePhysical)
variable {p : Path}
theorem phaseTotal (g : Good p) (t0 d : List Nat) (x y z : Nat)
    (t : turn x y z) (sign : Bool) :
    Valid (Q7.FiveReach.total t0 p d)
      (lits neg [x,y,z] ||| lits (if sign then pos else neg) [1578+x,1578+z]) := by
  let f := Q7.FiveReach.total t0 p d
  have same (v : Nat) (bv : inside v) : f v = assign p v := by
    unfold f Q7.FiveReach.total extend
    rw [if_pos (by unfold inside at bv;omega)]
    exact basePhysical _ bv
  have ext (v : Nat) (bv : inside v) : f (1578+v) = phase p v := by
    unfold inside at bv
    unfold f Q7.FiveReach.total extend
    rw [if_pos (by omega),middle,if_neg (by omega),Nat.add_sub_cancel_left]
  by_cases a : assign p x
  · by_cases b : assign p y
    · by_cases c : assign p z
      · apply right
        have ne := opposite g t a b c
        rw [←ext x t.1,←ext z t.2.2.1] at ne
        cases sign <;> simp only [Bool.false_eq_true,↓reduceIte]
        · by_cases h : f (1578+x)
          · exact anyOk (x:=1578+z) (by simp) (negOk (fun hz => ne (h.trans hz.symm)))
          · exact anyOk (x:=1578+x) (by simp) (negOk h)
        · by_cases h : f (1578+x)
          · exact anyOk (x:=1578+x) (by simp) (posOk h)
          · exact anyOk (x:=1578+z) (by simp) (posOk (by apply Classical.byContradiction; intro hz; exact ne ((Bool.eq_false_iff.mpr h).trans (Bool.eq_false_iff.mpr hz).symm)))
      · apply left; exact anyOk (x:=z) (by simp) (negOk (by change f z ≠ true; rw [same z t.2.2.1]; exact c))
    · apply left; exact anyOk (x:=y) (by simp) (negOk (by change f y ≠ true; rw [same y t.2.1]; exact b))
  · apply left; exact anyOk (x:=x) (by simp) (negOk (by change f x ≠ true; rw [same x t.1]; exact a))

end Wedge.Glued

end
section
namespace Wedge.Fifth
open Wedge CertFive Q7.FiveReach
def Fits (r xs d : List Nat) := ∃ x ∈ xs, x ∈ d ∧ d ⊆ r ++ [x]
variable {r xs d t : List Nat} {p : Path}
theorem pick (fit : Fits r xs d) (ok : ∀ x ∈ xs, x<64) :
    CertFive.Valid (Q7.FiveReach.total t p d) (lits (fun x => pos (D x)) xs) := by
  obtain ⟨x,a,b,_⟩ := fit
  exact anyOk (g:=fun x => pos (D x)) a (posOk ((delta _ (ok _ a)).mpr b))
theorem gone (h : Physical d t p) (fit : Fits r xs d) (y : Nat)
    (ok : y<64 ∧ y ∉ r ∧ y ∉ xs) :
    CertFive.Valid (Q7.FiveReach.total t p d) (neg (slot y 0) ||| neg (slot y 1)) := by
  apply absent h _ ok.1
  obtain ⟨x,a,_,b⟩ := fit
  intro m
  have z := (List.mem_append.mp (b m)).resolve_left ok.2.1
  exact ok.2.2 ((List.mem_singleton.mp z).symm ▸ a)

end Wedge.Fifth

end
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
def pivot (x y : Nat) := ((x &&& (y >>> 1)) &&& ((2^7130-1)/3)).log2 / 2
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
namespace Q7.FiveReach.Reuse27
open CertFive Wedge Replay
def leaf (v : Nat) : Replay.Store := .tip (Replay.readBits 40 v)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 72022507970563) (leaf 638797008801739530532833755139)) (.fork (leaf 4210947) (leaf 4235779))) (.fork (.fork (leaf 4243715) (leaf 4276483)) (.fork (leaf 4301323) (.fork (leaf 4309251) (leaf 4334095))))) (.fork (.fork (.fork (leaf 4342019) (leaf 4366867)) (.fork (leaf 4374787) (leaf 4399639))) (.fork (.fork (leaf 11545476112387) (leaf 643768717489364360317315907589)) (.fork (leaf 4243717) (.fork (leaf 8246941245443) (leaf 12644987756547)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [3, 33, 65] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 11] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 21441080778755) (leaf 12645390409731)) (.fork (leaf 21441483431939) (leaf 21442020302851))) (.fork (.fork (leaf 22541666164743) (leaf 22541666164741)) (.fork (leaf 25840603750407) (.fork (leaf 668530540958528860065840054278) (leaf 4210959))))) (.fork (.fork (.fork (leaf 4260111) (leaf 4292879)) (.fork (leaf 4309263) (leaf 29139004497941))) (.fork (.fork (leaf 46731190542357) (leaf 29138736029701)) (.fork (leaf 46730922074117) (.fork (leaf 46732801155093) (leaf 46732801187861)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 11] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 19] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [3, 15, 23] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 3, 15, 39, 71] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 42] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 683387635040142859982180859908) (leaf 31339638366229)) (.fork (leaf 48933971894293) (leaf 64327134912533))) (.fork (.fork (leaf 4227349) (leaf 30238650343447)) (.fork (leaf 47830836387863) (.fork (leaf 30238247673863) (leaf 47830433718279))))) (.fork (.fork (.fork (leaf 47832447000599) (leaf 688339999733990172990103502854)) (.fork (leaf 31339772583959) (leaf 48934106112023))) (.fork (.fork (leaf 4210967) (leaf 4325655)) (.fork (leaf 13745439023113) (.fork (leaf 693292364427837485998026162184) (leaf 693292364427837485998026178568)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 14, 2, 26, 42, 74] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [10, 12, 26, 28] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [10, 12, 42, 44] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 42, 58] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 27, 28] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 3 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 693292364427837485998026178580) (leaf 693292364427729395758477246472)) (.fork (leaf 693292363247137775041065943048) (leaf 4227353))) (.fork (.fork (leaf 4260121) (leaf 4325657)) (.fork (leaf 4342041) (.fork (leaf 4374809) (leaf 698225385127853240133640929290))))) (.fork (.fork (.fork (leaf 4292891) (leaf 4325659)) (.fork (leaf 4342043) (leaf 51129237069845))) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 4243741)) (.fork (leaf 4292893) (.fork (leaf 17044242358287) (leaf 34636696870935)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 10, 46] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 13 0 2 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 31] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 52228882915351) (leaf 708149458509379421723259224078)) (.fork (leaf 4292895) (leaf 54428443107331))) (.fork (.fork (leaf 29140078370853) (leaf 24741763391493)) (.fork (leaf 55528357437477) (.fork (leaf 29140078338053) (leaf 30239724216359))))) (.fork (.fork (.fork (leaf 25841275035655) (leaf 56628003282983)) (.fork (leaf 30239321546759) (leaf 56628540153895))) (.fork (.fork (leaf 727958917284696619459446849542) (leaf 31339772715047)) (.fork (leaf 34638307647527) (.fork (leaf 4210983) (leaf 4260135)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 47] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 14 0 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [19, 1, 49] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 2] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 50] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 51] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 51] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 19 [17, 23, 27, 3, 51, 83] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [19, 20, 27, 28] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [19, 23, 27, 31] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 57727112241189) (leaf 57728185999399)) (.fork (leaf 57727112241161) (leaf 57728185999369))) (.fork (.fork (leaf 732911281978543932467369508872) (leaf 732911281978543932467369525256)) (.fork (leaf 732911281978543928618877485064) (.fork (leaf 732911281978507899821858521096) (leaf 732911281978543932467369525284))))) (.fork (.fork (.fork (leaf 732911280207620468745741565960) (leaf 4227369)) (.fork (leaf 4276521) (leaf 4309289))) (.fork (.fork (leaf 4358441) (leaf 4374825)) (.fork (leaf 32438747504683) (.fork (leaf 95111044505643) (leaf 95110776053797)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 52] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 20 [19, 28, 52] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 20 [19, 4, 52] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 20 [28, 4, 52] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 24, 28, 4, 52, 84] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 29] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 18, 86] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 95111849812011) (leaf 95115071037483)) (.fork (leaf 95111044505637) (leaf 95111849844781))) (.fork (.fork (leaf 95115071070253) (leaf 95111849812005)) (.fork (leaf 95115071037477) (.fork (leaf 95111849811981) (leaf 95115071168557))))) (.fork (.fork (.fork (leaf 95115071037453) (leaf 61027123585063)) (.fork (leaf 96214716899367) (leaf 747768376060085867642511212558))) (.fork (.fork (leaf 747768376060085868192602570766) (leaf 747768376060085868192602603534)) (.fork (leaf 747768376060022817247728025614) (.fork (leaf 747768376060085868192602603558) (leaf 747768374289135386171611070478)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 30, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 55] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31, 7, 55, 87] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 7, 55, 87] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 69826437963823) (leaf 4210991)) (.fork (leaf 4260143) (leaf 4358447))) (.fork (.fork (leaf 26941189365801) (leaf 35737416622125)) (.fork (leaf 62125695688749) (.fork (leaf 35737416605737) (leaf 62125695672361))))) (.fork (.fork (.fork (leaf 62126769446957) (leaf 32439284441139)) (.fork (leaf 63225610018867) (leaf 63225878454323))) (.fork (.fork (leaf 98414008655923) (leaf 757673105447744466510940487698)) (.fork (leaf 31339772813363) (.fork (leaf 4325683) (leaf 99509359501333)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [23, 31, 55, 63] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 4 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 29] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 57] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 29, 57] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 25 [27, 57, 89] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 27, 28] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 24 0 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 26 [25, 10, 90] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 762625470141591779518863147028) (leaf 762625470141591777869394378772)) (.fork (leaf 762625470141573763470884896788) (leaf 762625470141591779518863261716))) (.fork (.fork (leaf 762625470141591779518863261732) (leaf 762625468075538427215415115796)) (.fork (leaf 4243765) (.fork (leaf 4358453) (leaf 34638307680279))))) (.fork (.fork (.fork (leaf 30239992635415) (leaf 65424633258007)) (.fork (leaf 34638307581975) (leaf 767577834835439091427274178582))) (.fork (.fork (leaf 767577834835439091427274276886) (leaf 767577834835439091427274276902)) (.fork (leaf 35738356228151) (.fork (leaf 31339772813353) (leaf 31339772813337)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 18, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 30, 18, 10, 58, 90] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 18, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 10, 58, 90] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 90] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 19, 11] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 11, 59] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [31, 19, 11] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 11, 59, 91] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [27, 28, 31, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 35737953558569) (leaf 35737953558553)) (.fork (leaf 31339772715033) (leaf 35737953542185))) (.fork (.fork (leaf 35737953542169) (leaf 31339638497305)) (.fork (leaf 35737953443865) (.fork (leaf 67623924949019) (leaf 35738222026797))))) (.fork (.fork (.fork (leaf 33539064504365) (leaf 35738221977645)) (.fork (leaf 35738221912093) (leaf 33538661785629))) (.fork (.fork (leaf 69823350956091) (leaf 35738356211759)) (.fork (leaf 69823350956087) (.fork (leaf 35738356146207) (leaf 69823350956079)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 20, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 20, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [25, 13, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 32, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 26, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 14] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 69823350956063) (leaf 69823216705583)) (.fork (leaf 69823216672815) (leaf 69823216607263))) (.fork (.fork (leaf 70927023349823) (leaf 792339658304644127970357018656)) (.fork (leaf 792339658304644129069868646432) (.fork (leaf 792339658304644129070137081888) (leaf 792339658304644129070137147424))))) (.fork (.fork (.fork (leaf 792339658304644129070137147440) (leaf 792339655980340863884071403552)) (.fork (leaf 4227393) (leaf 4260161))) (.fork (.fork (leaf 4292929) (leaf 4325697)) (.fork (leaf 4358465) (.fork (leaf 4374849) (leaf 4399639)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [29, 23, 63] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [23, 15, 63] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 24, 16, 64, 96] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 54430456635395) (leaf 54431396159491)) (.fork (leaf 55531042021381) (leaf 802244386511778662864833232900))) (.fork (.fork (leaf 4227397) (leaf 4391237)) (.fork (leaf 831958574674831012416107118608) (.fork (leaf 70926084087889) (leaf 4227409))))) (.fork (.fork (.fork (leaf 4292945) (leaf 836910939368709853920291733522)) (.fork (leaf 4325715) (leaf 117104230178837))) (.fork (.fork (leaf 841863304062557166928214392852) (leaf 841863304062539150880236142612)) (.fork (leaf 841863303177095435342177665044) (.fork (leaf 841863304062557166928214507588) (leaf 53332555800661)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [42, 50, 2] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 38, 50, 2, 98] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 5 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36, 56, 8, 104] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [40, 48, 56, 64] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 39 0 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 39 0 2 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 42 [46, 10, 106] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 34, 58, 10, 106] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 46, 48] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 65426781003799) (leaf 846815668756404478836625522710)) (.fork (leaf 53332287348821) (leaf 48934106603545))) (.fork (.fork (leaf 53332287348761) (leaf 53332287332377)) (.fork (leaf 52233044189211) (.fork (leaf 67626206978075) (leaf 53332555817045))))) (.fork (.fork (.fork (leaf 53332555767837) (leaf 861672762837914890463374573596)) (.fork (leaf 4325725) (leaf 53332690034775))) (.fork (.fork (leaf 69825498701915) (leaf 69825498701911)) (.fork (leaf 69825498701855) (.fork (leaf 70927023611999) (leaf 53332555800657)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 43 [41, 59, 11] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 59, 11, 107] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 47, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 46 [45, 42, 38, 62, 14, 110] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 0 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 43] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [47, 48, 63, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 871577492225609515379708264480) (leaf 871577492225609516479219892256)) (.fork (leaf 871577492225609516479488327712) (leaf 871577492225609516479488393248))) (.fork (.fork (leaf 871577491081897872010833952800) (leaf 871577492225609516479488393296)) (.fork (leaf 4227425) (.fork (leaf 4342113) (leaf 4366867))))) (.fork (.fork (.fork (leaf 4391265) (leaf 124801348558915)) (.fork (leaf 124801482776643) (leaf 124802288083011))) (.fork (.fork (leaf 876496006111077417330701516834) (leaf 4211043)) (.fork (leaf 4276579) (.fork (leaf 4358499) (leaf 57731139264581)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 49 [50, 33, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [51, 33, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 49 [57, 33, 113] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 64328209031237) (leaf 57731273482279)) (.fork (leaf 65427854876711) (leaf 62129454243881))) (.fork (.fork (leaf 62129454227497) (leaf 891386950410734484999266664520)) (.fork (leaf 4309353) (.fork (leaf 62129722712109) (leaf 62129722662957))))) (.fork (.fork (.fork (leaf 69826572574827) (leaf 69826572574823)) (.fork (leaf 69826572574767) (leaf 70927023743087))) (.fork (.fork (leaf 62129856913489) (leaf 911196409186092209084383756336)) (.fork (leaf 911196409186092210183895384112) (.fork (leaf 911196409186092210184163819568) (leaf 911196408632676376074215096368)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 58, 34] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 20] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 52 [51, 50, 56, 60, 36, 116] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 0 3 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 63] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [55, 56, 63, 64] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 40] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 911196409186092210184164016176) (leaf 911196409186092210184164016208)) (.fork (leaf 4227441) (leaf 4292977))) (.fork (.fork (leaf 4334095) (leaf 4358513)) (.fork (leaf 4391281) (.fork (leaf 67627817787491) (leaf 64329148555347))))) (.fork (.fork (.fork (leaf 64329148555315) (leaf 67627952005219)) (.fork (leaf 64329148440629) (.fork (leaf 921101138278652443468940214324) (leaf 4227445)))) (.fork (.fork (leaf 69826975162455) (leaf 69826975031351)) (.fork (leaf 4301323) (.fork (leaf 137997233119347) (leaf 137997233119339)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 49, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 49, 25] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [59, 61, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 42, 26] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 62, 50, 26, 122] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 57 0 0 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [63, 51, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [63, 43, 27] (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 137997233119323) (leaf 137997233119291)) (.fork (leaf 4268551) (leaf 69826438225983))) (.fork (.fork (leaf 945862961526514563876414799934) (leaf 4211071)) (.fork (leaf 4235779) (.fork (leaf 70927023743073) (leaf 70927023743041))))) (.fork (.fork (.fork (leaf 70927023611969) (leaf 70926084087873)) (.fork (leaf 74225961426947) (leaf 955748349207967563039883952259))) (.fork (.fork (leaf 4407683) (leaf 4432411)) (.fork (leaf 4440451) (.fork (leaf 4473219) (leaf 4497955)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 29, 125] (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 63 [55, 47, 31] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 1] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4505987) (leaf 4538755)) (.fork (leaf 4571523) (leaf 4596271))) (.fork (.fork (leaf 77524764762243) (leaf 81922811273347)) (.fork (leaf 108311090339971) (.fork (leaf 108311895646339) (leaf 960700713901814876047806603268))))) (.fork (.fork (.fork (leaf 4473221) (leaf 4538757)) (.fork (leaf 83022725570691) (leaf 109411004637315))) (.fork (.fork (leaf 109412615250051) (leaf 965653078595662189055595044870)) (.fork (leaf 4571527) (.fork (leaf 92918464454791) (leaf 110510650499207)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 70] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 74] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 98] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 74, 98] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 66 [68, 70, 74, 82, 98, 2] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 2 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 92918464454789) (leaf 110510650499205)) (.fork (leaf 110512261177481) (leaf 970605443289509498214958530568))) (.fork (.fork (leaf 114912455172233) (leaf 4424073)) (.fork (leaf 85221614641283) (.fork (leaf 85221748859011) (leaf 94018647187587))))) (.fork (.fork (.fork (leaf 111610833232003) (leaf 95117487743109)) (.fork (leaf 112711552868493) (leaf 112711552835717))) (.fork (.fork (leaf 112711552966797) (leaf 96216999387271)) (.fork (leaf 113809185431687) (.fork (leaf 113810124972175) (leaf 113811198713999)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 76, 84, 100, 4] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 100, 104] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 3 1 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [66, 86, 102] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 985462537371051437238592258062) (leaf 131405532487823)) (.fork (leaf 4456847) (leaf 4505999))) (.fork (.fork (leaf 88520417992841) (leaf 88520417976457)) (.fork (leaf 990414902064831194602836918288) (.fork (leaf 4424081) (leaf 4506001))))) (.fork (.fork (.fork (leaf 4538769) (leaf 4571537)) (.fork (leaf 85222151577731) (leaf 85222285795459))) (.fork (.fork (leaf 98416693764227) (leaf 116008879808643)) (.fork (leaf 117110136283269) (.fork (leaf 1000319631452557349114944307220) (leaf 1000319630567095617528907464724)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [71, 87, 103, 119] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 3 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [66, 90, 106] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 90, 106, 10] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1000309959160538700495509815316) (leaf 134704470073493)) (.fork (leaf 4424085) (leaf 4473237))) (.fork (.fork (leaf 4522389) (leaf 1005271995260933923337441165334)) (.fork (leaf 4522391) (.fork (leaf 102814874558491) (leaf 120409073868827))))) (.fork (.fork (.fork (leaf 1015176725534081272640691126410) (leaf 4407707)) (.fork (leaf 4489627) (leaf 4522395))) (.fork (.fork (leaf 4538779) (leaf 4571547)) (.fork (leaf 88521223397525) (.fork (leaf 121506840682651) (leaf 88521357615255)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 90, 10] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [74, 90, 106, 122] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 3 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 107, 11] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 3 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 77 [78, 93, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 77 [93, 109, 13] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 74] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 75] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 88521357615247) (leaf 105014166282395)) (.fork (leaf 122606352326811) (leaf 87421577519247))) (.fork (.fork (leaf 106113677910161) (leaf 106113677893777)) (.fork (leaf 1030033819615609698666218192928) (.fork (leaf 4424097) (leaf 4489633))))) (.fork (.fork (.fork (leaf 4538785) (leaf 124805644050563)) (.fork (leaf 124805778268291) (leaf 124806046703747))) (.fork (.fork (leaf 124806583574659) (leaf 99517413499013)) (.fork (leaf 125906229502117) (.fork (leaf 1039938548413022026771641434148) (leaf 4424101)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 111] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 71] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 96] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 96, 112, 16] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 66] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 82 [81, 84, 90, 66, 114, 18] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 17 1 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4440485) (leaf 4555173)) (.fork (leaf 100617059360903) (leaf 127005875364007))) (.fork (.fork (leaf 127005875298439) (leaf 1044890913106860332580175134758)) (.fork (leaf 1044890912811712427400822308902) (.fork (leaf 105015642808487) (leaf 4407719))))) (.fork (.fork (.fork (leaf 4456871) (leaf 102816082665643)) (.fork (leaf 129204361732267) (leaf 1054795642494563965795006758954))) (.fork (.fork (leaf 4407723) (leaf 4506027)) (.fork (leaf 4555179) (.fork (leaf 4571563) (leaf 97318390292525)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 17 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 17 1 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 115] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [91, 67, 115] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 83 [84, 81, 91, 67, 115, 19] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 83 [84, 81, 87, 67, 115, 19] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [83, 87, 91, 95] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 93] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 117] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 85 [87, 81, 93, 69, 117, 21] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 20 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 95119232770093) (leaf 103915460059181)) (.fork (leaf 95119232573485) (leaf 130303739125805))) (.fork (.fork (leaf 97318390243373) (leaf 103915728511021)) (.fork (leaf 130304007577645) (.fork (leaf 103915460010029) (leaf 95118829920301))))) (.fork (.fork (.fork (leaf 130303739076653) (leaf 130304812884013)) (.fork (leaf 130303738880045) (.fork (leaf 1059748007188411278803332268172) (leaf 4424109)))) (.fork (.fork (leaf 4440493) (leaf 4489645)) (.fork (leaf 4555181) (.fork (leaf 4571565) (leaf 131404458745999)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 119] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1064700371882245078263190896686) (leaf 1064700371882249584611597336622)) (.fork (leaf 1064700371882249584611865772078) (leaf 1064700371365736244199323451438))) (.fork (.fork (leaf 1064700371882249584611865968686) (leaf 1064685864255900868649226977326)) (.fork (leaf 4407727) (.fork (leaf 4489647) (leaf 4555183))))) (.fork (.fork (.fork (leaf 106114751783085) (leaf 97318524526737)) (.fork (leaf 132503030849709) (leaf 106114751766673))) (.fork (.fork (leaf 132504104607917) (leaf 132503030833297)) (.fork (leaf 102816619602099) (.fork (leaf 133602945179827) (leaf 1074605100974805312646807699506)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 93] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 121] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 101717107974323) (leaf 4407731)) (.fork (leaf 1079557465668652625654730358836) (leaf 1079557465668639113206580805684))) (.fork (.fork (leaf 1079557465521065160616904392756) (leaf 1079557465668652625655669882932)) (.fork (leaf 1079557465668652625655670014004) (.fork (leaf 1079540540559590555808458506292) (leaf 1079557465668652625655670014100))))) (.fork (.fork (.fork (leaf 136905640845493) (leaf 4424117)) (.fork (leaf 4440501) (leaf 4473269))) (.fork (.fork (leaf 4522421) (leaf 135802505322675)) (.fork (leaf 135801968418871) (.fork (leaf 135802505322551) (leaf 1084509830362486425114991837238)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [89, 90, 91, 92] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 24 1 0 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 122, 26] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [90, 92, 122, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 123] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 123, 27] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [95, 123, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1084509830362490931463398277174) (leaf 1084509830362490931464203583542)) (.fork (leaf 1084509830362490931464203714614) (leaf 4407735))) (.fork (.fork (leaf 106115288719541) (leaf 136901614297269)) (.fork (leaf 136902151184567) (.fork (leaf 136902151184565) (leaf 141303955857593))))) (.fork (.fork (.fork (leaf 105015911211163) (leaf 138001528610971)) (.fork (leaf 138001260044443) (leaf 106115557187757))) (.fork (.fork (leaf 103916399665325) (leaf 106115557138605)) (.fork (leaf 139101174472877) (.fork (leaf 103915996946589) (leaf 139100905971885)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [92, 96, 124, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [95, 85, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [85, 77, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 90, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 126] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 139100905906333) (leaf 106115691405495)) (.fork (leaf 106115691405487) (leaf 106115691372719))) (.fork (.fork (leaf 106115691372703) (leaf 106115691307167)) (.fork (leaf 1104319288879598739917588643902) (.fork (leaf 1104319288916514748262167855166) (leaf 4555199))))) (.fork (.fork (.fork (leaf 106115691389089) (leaf 141300197744801)) (.fork (leaf 1109271653573455062324326301760) (leaf 4424129))) (.fork (.fork (leaf 4456897) (leaf 4489665)) (.fork (leaf 4522433) (.fork (leaf 4555201) (leaf 4571585)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [86, 78, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 95 [93, 91, 87, 79, 127, 31] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 87, 79, 127, 31] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 30 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 80] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 80, 128] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4596271) (leaf 124807791796355)) (.fork (leaf 124808194449539) (leaf 124808731320451))) (.fork (.fork (leaf 117111747322053) (leaf 125907840344261)) (.fork (leaf 112713432342661) (.fork (leaf 125908377215173) (leaf 117111478853765))))) (.fork (.fork (.fork (leaf 114912724066501) (leaf 121510330736837)) (.fork (leaf 118211393167559) (leaf 127007486189767))) (.fork (.fork (leaf 113812943986823) (leaf 118210990497927)) (.fork (leaf 127007083520135) (.fork (leaf 114912858284231) (leaf 119311441666247)))))) :=
  ⟨⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 66] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 66] (by decide))⟩⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 103, 104] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 107, 108] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 114912455614661) (leaf 110514274869385)) (.fork (leaf 128107132035271) (leaf 128106595147913))) (.fork (.fork (leaf 119310502109321) (leaf 128106595131529)) (.fork (leaf 128107132035209) (.fork (leaf 1129071441495734758279226654792) (leaf 1129071441495734758279360872520))))) (.fork (.fork (.fork (leaf 1129071441495703231432567619656) (leaf 1129071441200555326253214793800)) (.fork (leaf 1129066605497276867736515969096) (leaf 1129071441495734758279361364040))) (.fork (.fork (leaf 136904835801289) (leaf 4424137)) (.fork (leaf 4473289) (.fork (leaf 4506057) (leaf 4587977)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 68] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 116] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [98, 108, 68] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 100 [98, 116, 68] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [104, 116, 68] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 120410416455883) (leaf 129206509478091)) (.fork (leaf 1134023806189564056888371396682) (leaf 114912858317003))) (.fork (.fork (leaf 4407755) (leaf 4489675)) (.fork (leaf 4538827) (.fork (leaf 4587979) (leaf 121509793849541))))) (.fork (.fork (.fork (leaf 130305886871749) (leaf 1138976170883411369896294056012)) (.fork (leaf 1138976170883397857448144502860) (leaf 1138976170883411369896696709196))) (.fork (.fork (leaf 1138976170440675999679115264076) (leaf 1138971334737397541162416439372)) (.fork (leaf 1138976170883411369896697167948) (.fork (leaf 4424141) (leaf 4440525)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 109] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 117] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 118] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4489677) (leaf 4506061)) (.fork (leaf 4538829) (leaf 4587981))) (.fork (.fork (leaf 113813078204559) (leaf 122609439694991)) (.fork (leaf 1143928535577249675704961974350) (.fork (leaf 1143928535577249675705230409806) (leaf 1143928535060736335292688089166))))) (.fork (.fork (.fork (leaf 1143923699357457876775989264462) (leaf 1143928535577249675705230868558)) (.fork (leaf 132507191877839) (.fork (leaf 4407759) (leaf 4489679)))) (.fork (.fork (leaf 114912858317001) (leaf 132505178595533)) (.fork (leaf 114912858316945) (.fork (leaf 114912858284177) (leaf 132505178595473)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 111, 71] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 119, 120] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 2 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 132505178579145) (leaf 114912724066449)) (.fork (leaf 132505178579089) (leaf 132505178546321))) (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 1153833264669796396540917596242)) (.fork (leaf 4407763) (.fork (leaf 4473299) (leaf 4522451))))) (.fork (.fork (.fork (leaf 4587987) (leaf 121510599237781)) (.fork (leaf 121510330277973) (leaf 1158785629363652716748094996564))) (.fork (.fork (leaf 1158785629216065251710269030484) (leaf 1158785629363652716749034520660)) (.fork (leaf 1158778375661147563935220793428) (.fork (leaf 1158785629363652716749034913876) (leaf 4473301)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 105 [106, 109, 97, 121, 73, 41] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 74] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 106 [110, 74, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1163737994057491022556762914902) (leaf 1163737993836125587323841855574)) (.fork (leaf 1163737994057491022557568221270) (leaf 1163730740281207899548793618518))) (.fork (.fork (leaf 136905775325399) (leaf 4407767)) (.fork (leaf 4473303) (.fork (leaf 119311441764553) (leaf 136903762043093))))) (.fork (.fork (.fork (leaf 136903762043081) (leaf 136903762026697)) (.fork (leaf 122610379350171) (leaf 121510733373595))) (.fork (.fork (leaf 138003542139035) (leaf 138003676356763)) (.fork (leaf 138003407855771) (.fork (leaf 138003407790235) (leaf 121510733455565)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99, 123, 75, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 123, 75, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 42 1 2 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 111, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 101, 77] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 139103053766861) (leaf 139103053717709)) (.fork (leaf 139103053717661) (leaf 139103053652125))) (.fork (.fork (leaf 1178595087991454503742496538716) (leaf 4424157)) (.fork (leaf 4489693) (.fork (leaf 122610245099727) (leaf 1183547452611514839355532492894))))) (.fork (.fork (.fork (leaf 4587999) (leaf 4563499)) (.fork (leaf 129207986053219) (leaf 133606166782051))) (.fork (.fork (leaf 1193447346517305449837751713954) (leaf 4407779)) (.fork (leaf 4473315) (.fork (leaf 4506083) (leaf 4555235)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 102, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [106, 126, 78] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 126, 78, 46] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 2 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 103, 127, 79, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 46 1 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 121, 49] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4588003) (leaf 1198399711211152762293703704676)) (.fork (leaf 4473317) (leaf 4588005))) (.fork (.fork (leaf 128108608643239) (leaf 135805726941411)) (.fork (leaf 131407143526567) (.fork (leaf 127008828350631) (leaf 1203352075904991068102371623014))))) (.fork (.fork (.fork (leaf 4456935) (leaf 136905372803303)) (.fork (leaf 136904835915977) (leaf 136905372803301))) (.fork (.fork (leaf 136904835899593) (leaf 136905372803273)) (.fork (leaf 141303956250857) (.fork (leaf 138004750229731) (leaf 131407411962059)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 83] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 99, 83] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 50 1 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [116, 120, 124, 128] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 101] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 138004481728715) (leaf 138004481728683)) (.fork (leaf 132507057873069) (leaf 139104127639725))) (.fork (.fork (leaf 130307900154029) (leaf 132507057823917)) (.fork (leaf 139104396091565) (.fork (leaf 132507057627309) (leaf 139104127590573))))) (.fork (.fork (.fork (leaf 130307497500845) (leaf 139104127393965)) (.fork (leaf 132507192090831) (leaf 132507192090799))) (.fork (.fork (leaf 132507192058063) (leaf 132507191861423)) (.fork (leaf 131407411798191) (.fork (leaf 131407143362735) (leaf 1223161534422098876556561989742)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 126, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 102, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 87] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [117, 103, 87] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [115, 103, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 119 [117, 115, 127, 103, 87, 55] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1223161534459014884902751813742) (leaf 4489711)) (.fork (leaf 4506095) (leaf 1228113899115946189564484649072))) (.fork (.fork (leaf 1228113899115955198962762645616) (leaf 1228109365533442170262822191216)) (.fork (leaf 1228113899115955198964373258352) (.fork (leaf 4424177) (leaf 4456945))))) (.fork (.fork (.fork (leaf 4489713) (leaf 4506097)) (.fork (leaf 4530727) (leaf 4555249))) (.fork (.fork (leaf 4588017) (leaf 134706483716307)) (.fork (leaf 138005287166179) (.fork (leaf 135805995344051) (leaf 138005018599635)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 87, 55] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 3 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 113, 105] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [123, 113, 89] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 138005018599603) (leaf 139104933028083)) (.fork (leaf 136905641320661) (leaf 136905641320629))) (.fork (.fork (leaf 139104933028069) (leaf 139104933028053)) (.fork (leaf 139104933028021) (.fork (leaf 136905641205941) (leaf 136905641074869))))) (.fork (.fork (.fork (leaf 139104664330421) (leaf 141304224751861)) (.fork (leaf 136905775538391) (leaf 136905775538359))) (.fork (.fork (leaf 136905775440087) (leaf 136905775440055)) (.fork (leaf 136905775308983) (.fork (leaf 141303956300021) (leaf 141303956300009)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 90] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 114] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 106] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [122, 124, 126, 128] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 91] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 136905641238713) (leaf 136905641107641)) (.fork (leaf 1247920940039696207939779362936) (leaf 1247920940039705215139034103928))) (.fork (.fork (leaf 1247918824308831417896466317432) (leaf 1247920940039705221736103870584)) (.fork (leaf 1247920940039705221737177612408) (.fork (leaf 1247920940039705221737177874552) (leaf 4424185))))) (.fork (.fork (.fork (leaf 4456953) (leaf 4473337)) (.fork (leaf 4497955) (leaf 4522489))) (.fork (.fork (leaf 4588025) (leaf 139105067229403)) (.fork (leaf 139105067229371) (.fork (leaf 139105067229307) (leaf 139105067163867)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [122, 116, 92] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 124 [122, 108, 92] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 109] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 93] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 109] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 139105067163835) (leaf 139105067163771)) (.fork (leaf 139105067032699) (leaf 139105066770555))) (.fork (.fork (leaf 139105067245789) (leaf 1257824460501553204927940493436)) (.fork (leaf 4424189) (.fork (leaf 4440573) (leaf 4465183))))) (.fork (.fork (.fork (leaf 4522493) (leaf 4432411)) (.fork (leaf 141304224751857) (leaf 141304224751809))) (.fork (.fork (leaf 141304224686273) (leaf 141303956250817)) (.fork (leaf 1267728283084220669928156954752) (.fork (leaf 4588033) (leaf 1089541)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 93] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 126 [125, 122, 110] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 120, 112, 96, 64] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 63 1 5 (by decide)),(Wedge.Fifth.gone h fit 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1105927) (leaf 1122313)) (.fork (leaf 1171471) (leaf 1220629))) (.fork (.fork (leaf 1237015) (leaf 1286173)) (.fork (leaf 1302559) (.fork (leaf 1351717) (leaf 1368103))))) (.fork (.fork (.fork (leaf 1384489) (leaf 1400875)) (.fork (leaf 1450033) (leaf 1515577))) (.fork (.fork (leaf 1531963) (leaf 1548349)) (.fork (leaf 1564735) (.fork (leaf 1581121) (leaf 1597507)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 2 (by decide)),(Wedge.Fifth.gone h fit 3 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 6 (by decide)),(Wedge.Fifth.gone h fit 9 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 10 (by decide)),(Wedge.Fifth.gone h fit 13 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 14 (by decide)),⟨(Wedge.Fifth.gone h fit 17 (by decide)),(Wedge.Fifth.gone h fit 18 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 19 (by decide)),(Wedge.Fifth.gone h fit 20 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 23 (by decide)),(Wedge.Fifth.gone h fit 27 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 28 (by decide)),(Wedge.Fifth.gone h fit 29 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 30 (by decide)),⟨(Wedge.Fifth.gone h fit 31 (by decide)),(Wedge.Fifth.gone h fit 32 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1613893) (leaf 1663051)) (.fork (leaf 1712209) (leaf 1728595))) (.fork (.fork (leaf 1777753) (leaf 1810525)) (.fork (leaf 1826911) (.fork (leaf 1876069) (leaf 1892455))))) (.fork (.fork (.fork (leaf 1908841) (leaf 1941613)) (.fork (leaf 1957999) (leaf 1974385))) (.fork (.fork (leaf 2007157) (leaf 2023543)) (.fork (leaf 2105473) (.fork (leaf 98418035154991) (leaf 99517546799151)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 33 (by decide)),(Wedge.Fifth.gone h fit 36 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 39 (by decide)),(Wedge.Fifth.gone h fit 40 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 43 (by decide)),(Wedge.Fifth.gone h fit 45 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 46 (by decide)),⟨(Wedge.Fifth.gone h fit 49 (by decide)),(Wedge.Fifth.gone h fit 50 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 51 (by decide)),(Wedge.Fifth.gone h fit 53 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 54 (by decide)),(Wedge.Fifth.gone h fit 55 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 57 (by decide)),(Wedge.Fifth.gone h fit 58 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 63 (by decide)),⟨(uniqueC h sub rfl (by decide) 22 24 (by decide)),(uniqueC h sub rfl (by decide) 22 25 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 100617461096501) (leaf 117110135758901)) (.fork (leaf 138000856997941) (leaf 138000991215671))) (.fork (.fork (leaf 10201686040) (leaf 11678081070)) (.fork (leaf 12080734260) (.fork (leaf 12214951990) (leaf 12886040640))))) (.fork (.fork (.fork (leaf 1138755) (leaf 13422911560)) (.fork (leaf 13691347020) (leaf 13825564750))) (.fork (.fork (leaf 14228217940) (leaf 14362435670)) (.fork (leaf 16107266160) (.fork (leaf 16912572540) (leaf 10201751576)))))) :=
  ⟨⟨⟨⟨(uniqueC h sub rfl (by decide) 25 26 (by decide)),(uniqueC h sub rfl (by decide) 25 41 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 25 60 (by decide)),(uniqueC h sub rfl (by decide) 26 60 (by decide))⟩⟩,⟨⟨(jointC h 4 1 11 0 (by decide)),(jointC h 4 1 22 0 (by decide))⟩,⟨(jointC h 4 1 25 0 (by decide)),⟨(jointC h 4 1 26 0 (by decide)),(jointC h 4 1 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 4 1 32 0 (by decide)),(jointC h 4 1 35 0 (by decide))⟩,⟨(jointC h 4 1 37 0 (by decide)),(jointC h 4 1 38 0 (by decide))⟩⟩,⟨⟨(jointC h 4 1 41 0 (by decide)),(jointC h 4 1 42 0 (by decide))⟩,⟨(jointC h 4 1 55 0 (by decide)),⟨(jointC h 4 1 61 0 (by decide)),(jointC h 8 1 11 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1204259) (leaf 11678146606)) (.fork (leaf 12080799796) (leaf 12215017526))) (.fork (.fork (leaf 12886106176) (leaf 1204291)) (.fork (leaf 13422977096) (.fork (leaf 13691412556) (leaf 13825630286))))) (.fork (.fork (.fork (leaf 14228283476) (leaf 14362501206)) (.fork (leaf 16107331696) (leaf 16912638076))) (.fork (.fork (leaf 10200834072) (leaf 10939990040)) (.fork (leaf 95667712540696) (.fork (leaf 98966247473176) (leaf 100065759117336)))))) :=
  ⟨⟨⟨⟨(jointC h 8 1 16 0 (by decide)),(jointC h 8 1 22 0 (by decide))⟩,⟨(jointC h 8 1 25 0 (by decide)),(jointC h 8 1 26 0 (by decide))⟩⟩,⟨⟨(jointC h 8 1 31 0 (by decide)),(jointC h 8 1 32 0 (by decide))⟩,⟨(jointC h 8 1 35 0 (by decide)),⟨(jointC h 8 1 37 0 (by decide)),(jointC h 8 1 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 8 1 41 0 (by decide)),(jointC h 8 1 42 0 (by decide))⟩,⟨(jointC h 8 1 55 0 (by decide)),(jointC h 8 1 61 0 (by decide))⟩⟩,⟨⟨(jointC h 11 0 16 0 (by decide)),(jointC h 11 0 16 1 (by decide))⟩,⟨(jointC h 11 0 22 0 (by decide)),⟨(jointC h 11 0 25 0 (by decide)),(jointC h 11 0 26 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 105563317338136) (leaf 10201096216)) (.fork (leaf 13087473688) (leaf 109961363914776))) (.fork (.fork (leaf 112160387203096) (leaf 113259898847256)) (.fork (leaf 116558433779736) (.fork (leaf 117657945423896) (leaf 131951596797976))))) (.fork (.fork (.fork (leaf 138548666662936) (leaf 11677319203)) (.fork (leaf 11678277678) (leaf 12080021539))) (.fork (.fork (leaf 12080930868) (leaf 12214255651)) (.fork (leaf 12215148598) (.fork (leaf 12885426211) (leaf 12886237248)))))) :=
  ⟨⟨⟨⟨(jointC h 11 0 31 0 (by decide)),(jointC h 11 0 32 0 (by decide))⟩,⟨(jointC h 11 0 32 1 (by decide)),(jointC h 11 0 35 0 (by decide))⟩⟩,⟨⟨(jointC h 11 0 37 0 (by decide)),(jointC h 11 0 38 0 (by decide))⟩,⟨(jointC h 11 0 41 0 (by decide)),⟨(jointC h 11 0 42 0 (by decide)),(jointC h 11 0 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 11 0 61 0 (by decide)),(jointC h 16 0 22 0 (by decide))⟩,⟨(jointC h 16 1 22 0 (by decide)),(jointC h 16 0 25 0 (by decide))⟩⟩,⟨⟨(jointC h 16 1 25 0 (by decide)),(jointC h 16 0 26 0 (by decide))⟩,⟨(jointC h 16 1 26 0 (by decide)),⟨(jointC h 16 0 31 0 (by decide)),(jointC h 16 1 31 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1335363) (leaf 13422362659)) (.fork (leaf 13423108168) (leaf 13690830883))) (.fork (.fork (leaf 13691543628) (leaf 13825064995)) (.fork (leaf 13825761358) (.fork (leaf 14228414548) (leaf 16107462768))))) (.fork (.fork (.fork (leaf 16912449571) (leaf 16912769148)) (.fork (leaf 98967723868206) (leaf 100067235512366))) (.fork (.fork (leaf 105564793733166) (leaf 11677491246)) (.fork (leaf 13087653934) (.fork (leaf 109962840309806) (leaf 112161863598126)))))) :=
  ⟨⟨⟨⟨(jointC h 16 1 32 0 (by decide)),(jointC h 16 0 35 0 (by decide))⟩,⟨(jointC h 16 1 35 0 (by decide)),(jointC h 16 0 37 0 (by decide))⟩⟩,⟨⟨(jointC h 16 1 37 0 (by decide)),(jointC h 16 0 38 0 (by decide))⟩,⟨(jointC h 16 1 38 0 (by decide)),⟨(jointC h 16 1 41 0 (by decide)),(jointC h 16 1 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 16 0 61 0 (by decide)),(jointC h 16 1 61 0 (by decide))⟩,⟨(jointC h 22 0 25 0 (by decide)),(jointC h 22 0 26 0 (by decide))⟩⟩,⟨⟨(jointC h 22 0 31 0 (by decide)),(jointC h 22 0 32 0 (by decide))⟩,⟨(jointC h 22 0 32 1 (by decide)),⟨(jointC h 22 0 35 0 (by decide)),(jointC h 22 0 37 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 113261375242286) (leaf 116559910174766)) (.fork (leaf 117659421818926) (leaf 131953073193006))) (.fork (.fork (leaf 138550143057966) (leaf 100067638165556)) (.fork (leaf 105565196386356) (.fork (leaf 12080144436) (leaf 13087703092))))) (.fork (.fork (.fork (leaf 109963242962996) (leaf 112162266251316)) (.fork (leaf 113261777895476) (.fork (leaf 116560312827956) (leaf 117659824472116)))) (.fork (.fork (leaf 131953475846196) (leaf 138550545711156)) (.fork (leaf 105565330604086) (.fork (leaf 12214362166) (leaf 109963377180726)))))) :=
  ⟨⟨⟨⟨(jointC h 22 0 38 0 (by decide)),(jointC h 22 0 41 0 (by decide))⟩,⟨(jointC h 22 0 42 0 (by decide)),(jointC h 22 0 55 0 (by decide))⟩⟩,⟨⟨(jointC h 22 0 61 0 (by decide)),(jointC h 25 0 26 0 (by decide))⟩,⟨(jointC h 25 0 31 0 (by decide)),⟨(jointC h 25 0 32 0 (by decide)),(jointC h 25 0 32 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 25 0 35 0 (by decide)),(jointC h 25 0 37 0 (by decide))⟩,⟨(jointC h 25 0 38 0 (by decide)),⟨(jointC h 25 0 41 0 (by decide)),(jointC h 25 0 42 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 25 0 55 0 (by decide)),(jointC h 25 0 61 0 (by decide))⟩,⟨(jointC h 26 0 31 0 (by decide)),⟨(jointC h 26 0 32 0 (by decide)),(jointC h 26 0 35 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 112162400469046) (leaf 113261912113206)) (.fork (leaf 116560447045686) (leaf 131953610063926))) (.fork (.fork (leaf 138550679928886) (leaf 12885450816)) (.fork (leaf 109964048269376) (.fork (leaf 112163071557696) (leaf 113262583201856))))) (.fork (.fork (.fork (leaf 116561118134336) (leaf 117660629778496)) (.fork (leaf 131954281152576) (leaf 138551351017536))) (.fork (.fork (leaf 13422362691) (leaf 13423370312)) (.fork (leaf 13690830915) (.fork (leaf 13691805772) (leaf 13825065027)))))) :=
  ⟨⟨⟨⟨(jointC h 26 0 37 0 (by decide)),(jointC h 26 0 38 0 (by decide))⟩,⟨(jointC h 26 0 41 0 (by decide)),(jointC h 26 0 55 0 (by decide))⟩⟩,⟨⟨(jointC h 26 0 61 0 (by decide)),(jointC h 31 0 32 0 (by decide))⟩,⟨(jointC h 31 0 35 0 (by decide)),⟨(jointC h 31 0 37 0 (by decide)),(jointC h 31 0 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 31 0 41 0 (by decide)),(jointC h 31 0 42 0 (by decide))⟩,⟨(jointC h 31 0 55 0 (by decide)),(jointC h 31 0 61 0 (by decide))⟩⟩,⟨⟨(jointC h 32 0 35 0 (by decide)),(jointC h 32 1 35 0 (by decide))⟩,⟨(jointC h 32 0 37 0 (by decide)),⟨(jointC h 32 1 37 0 (by decide)),(jointC h 32 0 38 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 13826023502) (leaf 14227767363)) (.fork (leaf 14362001475) (leaf 16107044931))) (.fork (.fork (leaf 16912449603) (leaf 16913031292)) (.fork (leaf 112163608428616) (.fork (leaf 113263120072776) (leaf 116561655005256))))) (.fork (.fork (.fork (leaf 117661166649416) (leaf 131954818023496)) (.fork (leaf 138551887888456) (leaf 113263388508236))) (.fork (.fork (leaf 116561923440716) (leaf 117661435084876)) (.fork (leaf 131955086458956) (.fork (leaf 138552156323916) (leaf 116562057658446)))))) :=
  ⟨⟨⟨⟨(jointC h 32 1 38 0 (by decide)),(jointC h 32 0 41 0 (by decide))⟩,⟨(jointC h 32 0 42 0 (by decide)),(jointC h 32 0 55 0 (by decide))⟩⟩,⟨⟨(jointC h 32 0 61 0 (by decide)),(jointC h 32 1 61 0 (by decide))⟩,⟨(jointC h 35 0 37 0 (by decide)),⟨(jointC h 35 0 38 0 (by decide)),(jointC h 35 0 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 35 0 42 0 (by decide)),(jointC h 35 0 55 0 (by decide))⟩,⟨(jointC h 35 0 61 0 (by decide)),(jointC h 37 0 38 0 (by decide))⟩⟩,⟨⟨(jointC h 37 0 41 0 (by decide)),(jointC h 37 0 42 0 (by decide))⟩,⟨(jointC h 37 0 55 0 (by decide)),⟨(jointC h 37 0 61 0 (by decide)),(jointC h 38 0 41 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 117661569302606) (leaf 131955220676686)) (.fork (leaf 138552290541646) (leaf 117661971955796))) (.fork (.fork (leaf 131955623329876) (leaf 138552693194836)) (.fork (leaf 131955757547606) (.fork (leaf 138552827412566) (leaf 138554572243056))))) (.fork (.fork (.fork (leaf 2302091) (leaf 2433163)) (.fork (leaf 2629771) (leaf 2891915))) (.fork (.fork (leaf 3285131) (leaf 3530891)) (.fork (leaf 3580043) (.fork (leaf 3678347) (leaf 3776651)))))) :=
  ⟨⟨⟨⟨(jointC h 38 0 42 0 (by decide)),(jointC h 38 0 55 0 (by decide))⟩,⟨(jointC h 38 0 61 0 (by decide)),(jointC h 41 0 42 0 (by decide))⟩⟩,⟨⟨(jointC h 41 0 55 0 (by decide)),(jointC h 41 0 61 0 (by decide))⟩,⟨(jointC h 42 0 55 0 (by decide)),⟨(jointC h 42 0 61 0 (by decide)),(jointC h 55 0 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 4 1 11 0 (by decide)),(endpointC h 4 1 19 0 (by decide))⟩,⟨(endpointC h 4 1 31 0 (by decide)),(endpointC h 4 1 47 0 (by decide))⟩⟩,⟨⟨(endpointC h 4 1 7 1 (by decide)),(endpointC h 4 1 22 1 (by decide))⟩,⟨(endpointC h 4 1 25 1 (by decide)),⟨(endpointC h 4 1 31 1 (by decide)),(endpointC h 4 1 37 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4071563) (leaf 4137099)) (.fork (leaf 2302099) (leaf 2433171))) (.fork (.fork (leaf 2531475) (leaf 2629779)) (.fork (leaf 2891923) (.fork (leaf 3022995) (leaf 3137683))))) (.fork (.fork (.fork (leaf 3285139) (leaf 3580051)) (.fork (leaf 3678355) (leaf 3776659))) (.fork (.fork (leaf 3842195) (leaf 3858579)) (.fork (leaf 4071571) (.fork (leaf 4137107) (leaf 4169875)))))) :=
  ⟨⟨⟨⟨(endpointC h 4 1 55 1 (by decide)),(endpointC h 4 1 59 1 (by decide))⟩,⟨(endpointC h 8 1 11 0 (by decide)),(endpointC h 8 1 19 0 (by decide))⟩⟩,⟨⟨(endpointC h 8 1 25 0 (by decide)),(endpointC h 8 1 31 0 (by decide))⟩,⟨(endpointC h 8 1 47 0 (by decide)),⟨(endpointC h 8 1 55 0 (by decide)),(endpointC h 8 1 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 8 1 7 1 (by decide)),(endpointC h 8 1 25 1 (by decide))⟩,⟨(endpointC h 8 1 31 1 (by decide)),(endpointC h 8 1 37 1 (by decide))⟩⟩,⟨⟨(endpointC h 8 1 41 1 (by decide)),(endpointC h 8 1 42 1 (by decide))⟩,⟨(endpointC h 8 1 55 1 (by decide)),⟨(endpointC h 8 1 59 1 (by decide)),(endpointC h 8 1 61 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 19932577816) (leaf 20335231000)) (.fork (leaf 20737884184) (leaf 21543190552))) (.fork (.fork (leaf 23690674200) (leaf 24764416024)) (.fork (leaf 25703940120) (.fork (leaf 26911899672) (leaf 28790947864))))) (.fork (.fork (.fork (leaf 28925165592) (leaf 29327818776)) (.fork (leaf 30133125144) (leaf 30669996056))) (.fork (.fork (leaf 30938431512) (leaf 31072649240)) (.fork (leaf 33354350616) (.fork (leaf 33891221528) (leaf 34159656984)))))) :=
  ⟨⟨⟨⟨(endpointC h 11 0 19 0 (by decide)),(endpointC h 11 0 22 0 (by decide))⟩,⟨(endpointC h 11 0 25 0 (by decide)),(endpointC h 11 0 31 0 (by decide))⟩⟩,⟨⟨(endpointC h 11 0 47 0 (by decide)),(endpointC h 11 0 55 0 (by decide))⟩,⟨(endpointC h 11 0 62 0 (by decide)),⟨(endpointC h 11 0 7 1 (by decide)),(endpointC h 11 0 21 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 11 0 22 1 (by decide)),(endpointC h 11 0 25 1 (by decide))⟩,⟨(endpointC h 11 0 31 1 (by decide)),(endpointC h 11 0 35 1 (by decide))⟩⟩,⟨⟨(endpointC h 11 0 37 1 (by decide)),(endpointC h 11 0 38 1 (by decide))⟩,⟨(endpointC h 11 0 55 1 (by decide)),⟨(endpointC h 11 0 59 1 (by decide)),(endpointC h 11 0 61 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2301987) (leaf 2433059)) (.fork (leaf 2433187) (leaf 2482211))) (.fork (.fork (leaf 2629667) (leaf 2629795)) (.fork (leaf 2891811) (.fork (leaf 3022883) (leaf 3285027))))) (.fork (.fork (.fork (leaf 3285155) (leaf 3514531)) (.fork (leaf 3530915) (leaf 3580067))) (.fork (.fork (leaf 3678243) (leaf 3678371)) (.fork (leaf 3776547) (.fork (leaf 3776675) (leaf 4071587)))))) :=
  ⟨⟨⟨⟨(endpointC h 16 0 11 0 (by decide)),(endpointC h 16 0 19 0 (by decide))⟩,⟨(endpointC h 16 1 19 0 (by decide)),(endpointC h 16 0 22 0 (by decide))⟩⟩,⟨⟨(endpointC h 16 0 31 0 (by decide)),(endpointC h 16 1 31 0 (by decide))⟩,⟨(endpointC h 16 0 47 0 (by decide)),⟨(endpointC h 16 0 55 0 (by decide)),(endpointC h 16 0 7 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 16 1 7 1 (by decide)),(endpointC h 16 1 21 1 (by decide))⟩,⟨(endpointC h 16 1 22 1 (by decide)),(endpointC h 16 1 25 1 (by decide))⟩⟩,⟨⟨(endpointC h 16 0 31 1 (by decide)),(endpointC h 16 1 31 1 (by decide))⟩,⟨(endpointC h 16 0 37 1 (by decide)),⟨(endpointC h 16 1 37 1 (by decide)),(endpointC h 16 1 55 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4137123) (leaf 4169891)) (.fork (leaf 18859016238) (leaf 19932758062))) (.fork (.fork (leaf 20738064430) (leaf 20872282158)) (.fork (leaf 21543370798) (.fork (leaf 23690854446) (leaf 25704120366))))) (.fork (.fork (.fork (leaf 26912079918) (leaf 28791128110)) (.fork (leaf 30133305390) (leaf 30670176302))) (.fork (.fork (leaf 30938611758) (leaf 31072829486)) (.fork (leaf 33354530862) (.fork (leaf 33891401774) (leaf 34159837230)))))) :=
  ⟨⟨⟨⟨(endpointC h 16 1 59 1 (by decide)),(endpointC h 16 1 61 1 (by decide))⟩,⟨(endpointC h 22 0 11 0 (by decide)),(endpointC h 22 0 19 0 (by decide))⟩⟩,⟨⟨(endpointC h 22 0 25 0 (by decide)),(endpointC h 22 0 26 0 (by decide))⟩,⟨(endpointC h 22 0 31 0 (by decide)),⟨(endpointC h 22 0 47 0 (by decide)),(endpointC h 22 0 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 22 0 7 1 (by decide)),(endpointC h 22 0 21 1 (by decide))⟩,⟨(endpointC h 22 0 31 1 (by decide)),(endpointC h 22 0 35 1 (by decide))⟩⟩,⟨⟨(endpointC h 22 0 37 1 (by decide)),(endpointC h 22 0 38 1 (by decide))⟩,⟨(endpointC h 22 0 55 1 (by decide)),⟨(endpointC h 22 0 59 1 (by decide)),(endpointC h 22 0 61 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 18859065396) (leaf 19932807220)) (.fork (leaf 20335460404) (leaf 21543419956))) (.fork (.fork (leaf 23690903604) (leaf 24764645428)) (.fork (leaf 25704169524) (.fork (leaf 28925394996) (leaf 30133354548))))) (.fork (.fork (.fork (leaf 30670225460) (leaf 30938660916)) (.fork (leaf 31072878644) (.fork (leaf 31475531828) (leaf 33354580020)))) (.fork (.fork (leaf 33891450932) (leaf 18859081782)) (.fork (leaf 19932823606) (.fork (leaf 20335476790) (leaf 21543436342)))))) :=
  ⟨⟨⟨⟨(endpointC h 25 0 11 0 (by decide)),(endpointC h 25 0 19 0 (by decide))⟩,⟨(endpointC h 25 0 22 0 (by decide)),(endpointC h 25 0 31 0 (by decide))⟩⟩,⟨⟨(endpointC h 25 0 47 0 (by decide)),(endpointC h 25 0 55 0 (by decide))⟩,⟨(endpointC h 25 0 62 0 (by decide)),⟨(endpointC h 25 0 22 1 (by decide)),(endpointC h 25 0 31 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 25 0 35 1 (by decide)),(endpointC h 25 0 37 1 (by decide))⟩,⟨(endpointC h 25 0 38 1 (by decide)),⟨(endpointC h 25 0 41 1 (by decide)),(endpointC h 25 0 55 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 25 0 59 1 (by decide)),(endpointC h 26 0 11 0 (by decide))⟩,⟨(endpointC h 26 0 19 0 (by decide)),⟨(endpointC h 26 0 22 0 (by decide)),(endpointC h 26 0 31 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 23690919990) (leaf 24764661814)) (.fork (leaf 30133370934) (leaf 30938677302))) (.fork (.fork (leaf 33354596406) (leaf 33891467318)) (.fork (leaf 18859163712) (.fork (leaf 19932905536) (leaf 20335558720))))) (.fork (.fork (.fork (leaf 20872429632) (leaf 21543518272)) (.fork (leaf 23691001920) (leaf 24764743744))) (.fork (.fork (leaf 26912227392) (leaf 29328146496)) (.fork (leaf 29462364224) (.fork (leaf 30133452864) (leaf 30670323776)))))) :=
  ⟨⟨⟨⟨(endpointC h 26 0 47 0 (by decide)),(endpointC h 26 0 55 0 (by decide))⟩,⟨(endpointC h 26 0 31 1 (by decide)),(endpointC h 26 0 37 1 (by decide))⟩⟩,⟨⟨(endpointC h 26 0 55 1 (by decide)),(endpointC h 26 0 59 1 (by decide))⟩,⟨(endpointC h 31 0 11 0 (by decide)),⟨(endpointC h 31 0 19 0 (by decide)),(endpointC h 31 0 22 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 31 0 26 0 (by decide)),(endpointC h 31 0 31 0 (by decide))⟩,⟨(endpointC h 31 0 47 0 (by decide)),(endpointC h 31 0 55 0 (by decide))⟩⟩,⟨⟨(endpointC h 31 0 7 1 (by decide)),(endpointC h 31 0 25 1 (by decide))⟩,⟨(endpointC h 31 0 26 1 (by decide)),⟨(endpointC h 31 0 31 1 (by decide)),(endpointC h 31 0 35 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 30938759232) (leaf 31072976960)) (.fork (leaf 31609847872) (leaf 33354678336))) (.fork (.fork (leaf 33891549248) (leaf 2302019)) (.fork (leaf 2433091) (.fork (leaf 2433219) (leaf 2482243))))) (.fork (.fork (.fork (leaf 2629699) (leaf 2629827)) (.fork (leaf 2793539) (leaf 2891843))) (.fork (.fork (leaf 3022915) (leaf 3285059)) (.fork (leaf 3285187) (.fork (leaf 3530819) (leaf 3530947)))))) :=
  ⟨⟨⟨⟨(endpointC h 31 0 37 1 (by decide)),(endpointC h 31 0 38 1 (by decide))⟩,⟨(endpointC h 31 0 42 1 (by decide)),(endpointC h 31 0 55 1 (by decide))⟩⟩,⟨⟨(endpointC h 31 0 59 1 (by decide)),(endpointC h 32 0 11 0 (by decide))⟩,⟨(endpointC h 32 0 19 0 (by decide)),⟨(endpointC h 32 1 19 0 (by decide)),(endpointC h 32 0 22 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 32 0 31 0 (by decide)),(endpointC h 32 1 31 0 (by decide))⟩,⟨(endpointC h 32 0 41 0 (by decide)),(endpointC h 32 0 47 0 (by decide))⟩⟩,⟨⟨(endpointC h 32 0 55 0 (by decide)),(endpointC h 32 0 7 1 (by decide))⟩,⟨(endpointC h 32 1 7 1 (by decide)),⟨(endpointC h 32 0 22 1 (by decide)),(endpointC h 32 1 22 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3580099) (leaf 3678275)) (.fork (leaf 3678403) (leaf 3776579))) (.fork (.fork (leaf 3776707) (leaf 4071491)) (.fork (leaf 4071619) (.fork (leaf 4137027) (leaf 4137155))))) (.fork (.fork (.fork (leaf 4169795) (leaf 4169923)) (.fork (leaf 18859229256) (leaf 19932971080))) (.fork (.fork (leaf 20335624264) (leaf 20872495176)) (.fork (leaf 21543583816) (.fork (leaf 23691067464) (leaf 24764809288)))))) :=
  ⟨⟨⟨⟨(endpointC h 32 1 25 1 (by decide)),(endpointC h 32 0 31 1 (by decide))⟩,⟨(endpointC h 32 1 31 1 (by decide)),(endpointC h 32 0 37 1 (by decide))⟩⟩,⟨⟨(endpointC h 32 1 37 1 (by decide)),(endpointC h 32 0 55 1 (by decide))⟩,⟨(endpointC h 32 1 55 1 (by decide)),⟨(endpointC h 32 0 59 1 (by decide)),(endpointC h 32 1 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 32 0 61 1 (by decide)),(endpointC h 32 1 61 1 (by decide))⟩,⟨(endpointC h 35 0 11 0 (by decide)),(endpointC h 35 0 19 0 (by decide))⟩⟩,⟨⟨(endpointC h 35 0 22 0 (by decide)),(endpointC h 35 0 26 0 (by decide))⟩,⟨(endpointC h 35 0 31 0 (by decide)),⟨(endpointC h 35 0 47 0 (by decide)),(endpointC h 35 0 55 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 25704333384) (leaf 26912292936)) (.fork (leaf 28925558856) (leaf 29328212040))) (.fork (.fork (leaf 30133518408) (leaf 30938824776)) (.fork (leaf 33354743880) (.fork (leaf 33891614792) (leaf 34160050248))))) (.fork (.fork (.fork (leaf 18859262028) (leaf 19933003852)) (.fork (leaf 20738310220) (leaf 20872527948))) (.fork (.fork (leaf 21543616588) (leaf 22885793868)) (.fork (leaf 23020011596) (.fork (leaf 23691100236) (leaf 24764842060)))))) :=
  ⟨⟨⟨⟨(endpointC h 35 0 62 0 (by decide)),(endpointC h 35 0 7 1 (by decide))⟩,⟨(endpointC h 35 0 22 1 (by decide)),(endpointC h 35 0 25 1 (by decide))⟩⟩,⟨⟨(endpointC h 35 0 31 1 (by decide)),(endpointC h 35 0 37 1 (by decide))⟩,⟨(endpointC h 35 0 55 1 (by decide)),⟨(endpointC h 35 0 59 1 (by decide)),(endpointC h 35 0 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 37 0 11 0 (by decide)),(endpointC h 37 0 19 0 (by decide))⟩,⟨(endpointC h 37 0 25 0 (by decide)),(endpointC h 37 0 26 0 (by decide))⟩⟩,⟨⟨(endpointC h 37 0 31 0 (by decide)),(endpointC h 37 0 41 0 (by decide))⟩,⟨(endpointC h 37 0 42 0 (by decide)),⟨(endpointC h 37 0 47 0 (by decide)),(endpointC h 37 0 55 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 25704366156) (leaf 26912325708)) (.fork (leaf 28925591628) (leaf 29328244812))) (.fork (.fork (leaf 30133551180) (leaf 30670422092)) (.fork (leaf 31073075276) (.fork (leaf 31475728460) (leaf 33354776652))))) (.fork (.fork (.fork (leaf 33891647564) (leaf 34160083020)) (.fork (leaf 18859278414) (leaf 19933020238))) (.fork (.fork (leaf 20738326606) (leaf 21543632974)) (.fork (leaf 22885810254) (.fork (leaf 23691116622) (leaf 24764858446)))))) :=
  ⟨⟨⟨⟨(endpointC h 37 0 62 0 (by decide)),(endpointC h 37 0 7 1 (by decide))⟩,⟨(endpointC h 37 0 22 1 (by decide)),(endpointC h 37 0 25 1 (by decide))⟩⟩,⟨⟨(endpointC h 37 0 31 1 (by decide)),(endpointC h 37 0 35 1 (by decide))⟩,⟨(endpointC h 37 0 38 1 (by decide)),⟨(endpointC h 37 0 41 1 (by decide)),(endpointC h 37 0 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 37 0 59 1 (by decide)),(endpointC h 37 0 61 1 (by decide))⟩,⟨(endpointC h 38 0 11 0 (by decide)),(endpointC h 38 0 19 0 (by decide))⟩⟩,⟨⟨(endpointC h 38 0 25 0 (by decide)),(endpointC h 38 0 31 0 (by decide))⟩,⟨(endpointC h 38 0 41 0 (by decide)),⟨(endpointC h 38 0 47 0 (by decide)),(endpointC h 38 0 55 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 30133567566) (leaf 30670438478)) (.fork (leaf 30938873934) (leaf 31609962574))) (.fork (.fork (leaf 33354793038) (leaf 33891663950)) (.fork (leaf 34160099406) (.fork (leaf 18859327572) (leaf 19933069396))))) (.fork (.fork (.fork (leaf 20335722580) (leaf 21543682132)) (.fork (leaf 28791439444) (leaf 30133616724))) (.fork (.fork (leaf 30670487636) (leaf 30938923092)) (.fork (leaf 33354842196) (.fork (leaf 33891713108) (leaf 19933085782)))))) :=
  ⟨⟨⟨⟨(endpointC h 38 0 31 1 (by decide)),(endpointC h 38 0 35 1 (by decide))⟩,⟨(endpointC h 38 0 37 1 (by decide)),(endpointC h 38 0 42 1 (by decide))⟩⟩,⟨⟨(endpointC h 38 0 55 1 (by decide)),(endpointC h 38 0 59 1 (by decide))⟩,⟨(endpointC h 38 0 61 1 (by decide)),⟨(endpointC h 41 0 11 0 (by decide)),(endpointC h 41 0 19 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 41 0 22 0 (by decide)),(endpointC h 41 0 31 0 (by decide))⟩,⟨(endpointC h 41 0 21 1 (by decide)),(endpointC h 41 0 31 1 (by decide))⟩⟩,⟨⟨(endpointC h 41 0 35 1 (by decide)),(endpointC h 41 0 37 1 (by decide))⟩,⟨(endpointC h 41 0 55 1 (by decide)),⟨(endpointC h 41 0 59 1 (by decide)),(endpointC h 42 0 19 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 21543698518) (leaf 30133633110)) (.fork (leaf 30938939478) (leaf 18859556976))) (.fork (.fork (leaf 19933298800) (leaf 20872822896)) (.fork (leaf 21543911536) (.fork (leaf 26912620656) (leaf 30133846128))))) (.fork (.fork (.fork (leaf 30670717040) (leaf 30939152496)) (.fork (leaf 33355071600) (leaf 33891942512))) (.fork (.fork (leaf 17517478012) (leaf 18859655292)) (.fork (leaf 19933397116) (.fork (leaf 20336050300) (leaf 20738703484)))))) :=
  ⟨⟨⟨⟨(endpointC h 42 0 31 0 (by decide)),(endpointC h 42 0 31 1 (by decide))⟩,⟨(endpointC h 42 0 37 1 (by decide)),(endpointC h 55 0 11 0 (by decide))⟩⟩,⟨⟨(endpointC h 55 0 19 0 (by decide)),(endpointC h 55 0 26 0 (by decide))⟩,⟨(endpointC h 55 0 31 0 (by decide)),⟨(endpointC h 55 0 7 1 (by decide)),(endpointC h 55 0 31 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 55 0 35 1 (by decide)),(endpointC h 55 0 37 1 (by decide))⟩,⟨(endpointC h 55 0 55 1 (by decide)),(endpointC h 55 0 59 1 (by decide))⟩⟩,⟨⟨(endpointC h 61 0 1 0 (by decide)),(endpointC h 61 0 11 0 (by decide))⟩,⟨(endpointC h 61 0 19 0 (by decide)),⟨(endpointC h 61 0 22 0 (by decide)),(endpointC h 61 0 25 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 20872921212) (leaf 21544009852)) (.fork (leaf 22886187132) (leaf 23691493500))) (.fork (.fork (leaf 24765235324) (leaf 25704759420)) (.fork (leaf 26912718972) (.fork (leaf 28925984892) (leaf 29328638076))))) (.fork (.fork (.fork (leaf 29462855804) (leaf 30133944444)) (.fork (leaf 30670815356) (.fork (leaf 30939250812) (leaf 31073468540)))) (.fork (.fork (leaf 31476121724) (leaf 31610339452)) (.fork (leaf 32684081276) (.fork (leaf 33355169916) (leaf 33892040828)))))) :=
  ⟨⟨⟨⟨(endpointC h 61 0 26 0 (by decide)),(endpointC h 61 0 31 0 (by decide))⟩,⟨(endpointC h 61 0 41 0 (by decide)),(endpointC h 61 0 47 0 (by decide))⟩⟩,⟨⟨(endpointC h 61 0 55 0 (by decide)),(endpointC h 61 0 62 0 (by decide))⟩,⟨(endpointC h 61 0 7 1 (by decide)),⟨(endpointC h 61 0 22 1 (by decide)),(endpointC h 61 0 25 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 61 0 26 1 (by decide)),(endpointC h 61 0 31 1 (by decide))⟩,⟨(endpointC h 61 0 35 1 (by decide)),⟨(endpointC h 61 0 37 1 (by decide)),(endpointC h 61 0 38 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 61 0 41 1 (by decide)),(endpointC h 61 0 42 1 (by decide))⟩,⟨(endpointC h 61 0 50 1 (by decide)),⟨(endpointC h 61 0 55 1 (by decide)),(endpointC h 61 0 59 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 72022507970563) (leaf 638797008801739530532833755139)) (.fork (leaf 4210947) (leaf 4235779))) (.fork (.fork (leaf 4243715) (leaf 4276483)) (.fork (leaf 4301323) (.fork (leaf 4309251) (leaf 4334095))))) (.fork (.fork (.fork (leaf 4342019) (leaf 4366867)) (.fork (leaf 4374787) (leaf 4399639))) (.fork (.fork (leaf 11545476112387) (leaf 643768717489364360317315907589)) (.fork (leaf 4243717) (.fork (leaf 8246941245443) (leaf 12644987756547)))))) (.fork (.fork (.fork (.fork (leaf 21441080778755) (leaf 12645390409731)) (.fork (leaf 21441483431939) (leaf 21442020302851))) (.fork (.fork (leaf 22541666164743) (leaf 22541666164741)) (.fork (leaf 25840603750407) (.fork (leaf 668530540958528860065840054278) (leaf 4210959))))) (.fork (.fork (.fork (leaf 4260111) (leaf 4292879)) (.fork (leaf 4309263) (leaf 29139004497941))) (.fork (.fork (leaf 46731190542357) (leaf 29138736029701)) (.fork (leaf 46730922074117) (.fork (leaf 46732801155093) (leaf 46732801187861))))))) (.fork (.fork (.fork (.fork (.fork (leaf 683387635040142859982180859908) (leaf 31339638366229)) (.fork (leaf 48933971894293) (leaf 64327134912533))) (.fork (.fork (leaf 4227349) (leaf 30238650343447)) (.fork (leaf 47830836387863) (.fork (leaf 30238247673863) (leaf 47830433718279))))) (.fork (.fork (.fork (leaf 47832447000599) (leaf 688339999733990172990103502854)) (.fork (leaf 31339772583959) (leaf 48934106112023))) (.fork (.fork (leaf 4210967) (leaf 4325655)) (.fork (leaf 13745439023113) (.fork (leaf 693292364427837485998026162184) (leaf 693292364427837485998026178568)))))) (.fork (.fork (.fork (.fork (leaf 693292364427837485998026178580) (leaf 693292364427729395758477246472)) (.fork (leaf 693292363247137775041065943048) (leaf 4227353))) (.fork (.fork (leaf 4260121) (leaf 4325657)) (.fork (leaf 4342041) (.fork (leaf 4374809) (leaf 698225385127853240133640929290))))) (.fork (.fork (.fork (leaf 4292891) (leaf 4325659)) (.fork (leaf 4342043) (leaf 51129237069845))) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 4243741)) (.fork (leaf 4292893) (.fork (leaf 17044242358287) (leaf 34636696870935)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 52228882915351) (leaf 708149458509379421723259224078)) (.fork (leaf 4292895) (leaf 54428443107331))) (.fork (.fork (leaf 29140078370853) (leaf 24741763391493)) (.fork (leaf 55528357437477) (.fork (leaf 29140078338053) (leaf 30239724216359))))) (.fork (.fork (.fork (leaf 25841275035655) (leaf 56628003282983)) (.fork (leaf 30239321546759) (leaf 56628540153895))) (.fork (.fork (leaf 727958917284696619459446849542) (leaf 31339772715047)) (.fork (leaf 34638307647527) (.fork (leaf 4210983) (leaf 4260135)))))) (.fork (.fork (.fork (.fork (leaf 57727112241189) (leaf 57728185999399)) (.fork (leaf 57727112241161) (leaf 57728185999369))) (.fork (.fork (leaf 732911281978543932467369508872) (leaf 732911281978543932467369525256)) (.fork (leaf 732911281978543928618877485064) (.fork (leaf 732911281978507899821858521096) (leaf 732911281978543932467369525284))))) (.fork (.fork (.fork (leaf 732911280207620468745741565960) (leaf 4227369)) (.fork (leaf 4276521) (leaf 4309289))) (.fork (.fork (leaf 4358441) (leaf 4374825)) (.fork (leaf 32438747504683) (.fork (leaf 95111044505643) (leaf 95110776053797))))))) (.fork (.fork (.fork (.fork (.fork (leaf 95111849812011) (leaf 95115071037483)) (.fork (leaf 95111044505637) (leaf 95111849844781))) (.fork (.fork (leaf 95115071070253) (leaf 95111849812005)) (.fork (leaf 95115071037477) (.fork (leaf 95111849811981) (leaf 95115071168557))))) (.fork (.fork (.fork (leaf 95115071037453) (leaf 61027123585063)) (.fork (leaf 96214716899367) (leaf 747768376060085867642511212558))) (.fork (.fork (leaf 747768376060085868192602570766) (leaf 747768376060085868192602603534)) (.fork (leaf 747768376060022817247728025614) (.fork (leaf 747768376060085868192602603558) (leaf 747768374289135386171611070478)))))) (.fork (.fork (.fork (.fork (leaf 69826437963823) (leaf 4210991)) (.fork (leaf 4260143) (leaf 4358447))) (.fork (.fork (leaf 26941189365801) (leaf 35737416622125)) (.fork (leaf 62125695688749) (.fork (leaf 35737416605737) (leaf 62125695672361))))) (.fork (.fork (.fork (leaf 62126769446957) (leaf 32439284441139)) (.fork (leaf 63225610018867) (leaf 63225878454323))) (.fork (.fork (leaf 98414008655923) (leaf 757673105447744466510940487698)) (.fork (leaf 31339772813363) (.fork (leaf 4325683) (leaf 99509359501333))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 762625470141591779518863147028) (leaf 762625470141591777869394378772)) (.fork (leaf 762625470141573763470884896788) (leaf 762625470141591779518863261716))) (.fork (.fork (leaf 762625470141591779518863261732) (leaf 762625468075538427215415115796)) (.fork (leaf 4243765) (.fork (leaf 4358453) (leaf 34638307680279))))) (.fork (.fork (.fork (leaf 30239992635415) (leaf 65424633258007)) (.fork (leaf 34638307581975) (leaf 767577834835439091427274178582))) (.fork (.fork (leaf 767577834835439091427274276886) (leaf 767577834835439091427274276902)) (.fork (leaf 35738356228151) (.fork (leaf 31339772813353) (leaf 31339772813337)))))) (.fork (.fork (.fork (.fork (leaf 35737953558569) (leaf 35737953558553)) (.fork (leaf 31339772715033) (leaf 35737953542185))) (.fork (.fork (leaf 35737953542169) (leaf 31339638497305)) (.fork (leaf 35737953443865) (.fork (leaf 67623924949019) (leaf 35738222026797))))) (.fork (.fork (.fork (leaf 33539064504365) (leaf 35738221977645)) (.fork (leaf 35738221912093) (leaf 33538661785629))) (.fork (.fork (leaf 69823350956091) (leaf 35738356211759)) (.fork (leaf 69823350956087) (.fork (leaf 35738356146207) (leaf 69823350956079))))))) (.fork (.fork (.fork (.fork (.fork (leaf 69823350956063) (leaf 69823216705583)) (.fork (leaf 69823216672815) (leaf 69823216607263))) (.fork (.fork (leaf 70927023349823) (leaf 792339658304644127970357018656)) (.fork (leaf 792339658304644129069868646432) (.fork (leaf 792339658304644129070137081888) (leaf 792339658304644129070137147424))))) (.fork (.fork (.fork (leaf 792339658304644129070137147440) (leaf 792339655980340863884071403552)) (.fork (leaf 4227393) (leaf 4260161))) (.fork (.fork (leaf 4292929) (leaf 4325697)) (.fork (leaf 4358465) (.fork (leaf 4374849) (leaf 4399639)))))) (.fork (.fork (.fork (.fork (leaf 54430456635395) (leaf 54431396159491)) (.fork (leaf 55531042021381) (leaf 802244386511778662864833232900))) (.fork (.fork (leaf 4227397) (leaf 4391237)) (.fork (leaf 831958574674831012416107118608) (.fork (leaf 70926084087889) (leaf 4227409))))) (.fork (.fork (.fork (leaf 4292945) (leaf 836910939368709853920291733522)) (.fork (leaf 4325715) (leaf 117104230178837))) (.fork (.fork (leaf 841863304062557166928214392852) (leaf 841863304062539150880236142612)) (.fork (leaf 841863303177095435342177665044) (.fork (leaf 841863304062557166928214507588) (leaf 53332555800661)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 65426781003799) (leaf 846815668756404478836625522710)) (.fork (leaf 53332287348821) (leaf 48934106603545))) (.fork (.fork (leaf 53332287348761) (leaf 53332287332377)) (.fork (leaf 52233044189211) (.fork (leaf 67626206978075) (leaf 53332555817045))))) (.fork (.fork (.fork (leaf 53332555767837) (leaf 861672762837914890463374573596)) (.fork (leaf 4325725) (leaf 53332690034775))) (.fork (.fork (leaf 69825498701915) (leaf 69825498701911)) (.fork (leaf 69825498701855) (.fork (leaf 70927023611999) (leaf 53332555800657)))))) (.fork (.fork (.fork (.fork (leaf 871577492225609515379708264480) (leaf 871577492225609516479219892256)) (.fork (leaf 871577492225609516479488327712) (leaf 871577492225609516479488393248))) (.fork (.fork (leaf 871577491081897872010833952800) (leaf 871577492225609516479488393296)) (.fork (leaf 4227425) (.fork (leaf 4342113) (leaf 4366867))))) (.fork (.fork (.fork (leaf 4391265) (leaf 124801348558915)) (.fork (leaf 124801482776643) (leaf 124802288083011))) (.fork (.fork (leaf 876496006111077417330701516834) (leaf 4211043)) (.fork (leaf 4276579) (.fork (leaf 4358499) (leaf 57731139264581))))))) (.fork (.fork (.fork (.fork (.fork (leaf 64328209031237) (leaf 57731273482279)) (.fork (leaf 65427854876711) (leaf 62129454243881))) (.fork (.fork (leaf 62129454227497) (leaf 891386950410734484999266664520)) (.fork (leaf 4309353) (.fork (leaf 62129722712109) (leaf 62129722662957))))) (.fork (.fork (.fork (leaf 69826572574827) (leaf 69826572574823)) (.fork (leaf 69826572574767) (leaf 70927023743087))) (.fork (.fork (leaf 62129856913489) (leaf 911196409186092209084383756336)) (.fork (leaf 911196409186092210183895384112) (.fork (leaf 911196409186092210184163819568) (leaf 911196408632676376074215096368)))))) (.fork (.fork (.fork (.fork (leaf 911196409186092210184164016176) (leaf 911196409186092210184164016208)) (.fork (leaf 4227441) (leaf 4292977))) (.fork (.fork (leaf 4334095) (leaf 4358513)) (.fork (leaf 4391281) (.fork (leaf 67627817787491) (leaf 64329148555347))))) (.fork (.fork (.fork (leaf 64329148555315) (leaf 67627952005219)) (.fork (leaf 64329148440629) (.fork (leaf 921101138278652443468940214324) (leaf 4227445)))) (.fork (.fork (leaf 69826975162455) (leaf 69826975031351)) (.fork (leaf 4301323) (.fork (leaf 137997233119347) (leaf 137997233119339)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 137997233119323) (leaf 137997233119291)) (.fork (leaf 4268551) (leaf 69826438225983))) (.fork (.fork (leaf 945862961526514563876414799934) (leaf 4211071)) (.fork (leaf 4235779) (.fork (leaf 70927023743073) (leaf 70927023743041))))) (.fork (.fork (.fork (leaf 70927023611969) (leaf 70926084087873)) (.fork (leaf 74225961426947) (leaf 955748349207967563039883952259))) (.fork (.fork (leaf 4407683) (leaf 4432411)) (.fork (leaf 4440451) (.fork (leaf 4473219) (leaf 4497955)))))) (.fork (.fork (.fork (.fork (leaf 4505987) (leaf 4538755)) (.fork (leaf 4571523) (leaf 4596271))) (.fork (.fork (leaf 77524764762243) (leaf 81922811273347)) (.fork (leaf 108311090339971) (.fork (leaf 108311895646339) (leaf 960700713901814876047806603268))))) (.fork (.fork (.fork (leaf 4473221) (leaf 4538757)) (.fork (leaf 83022725570691) (leaf 109411004637315))) (.fork (.fork (leaf 109412615250051) (leaf 965653078595662189055595044870)) (.fork (leaf 4571527) (.fork (leaf 92918464454791) (leaf 110510650499207))))))) (.fork (.fork (.fork (.fork (.fork (leaf 92918464454789) (leaf 110510650499205)) (.fork (leaf 110512261177481) (leaf 970605443289509498214958530568))) (.fork (.fork (leaf 114912455172233) (leaf 4424073)) (.fork (leaf 85221614641283) (.fork (leaf 85221748859011) (leaf 94018647187587))))) (.fork (.fork (.fork (leaf 111610833232003) (leaf 95117487743109)) (.fork (leaf 112711552868493) (leaf 112711552835717))) (.fork (.fork (leaf 112711552966797) (leaf 96216999387271)) (.fork (leaf 113809185431687) (.fork (leaf 113810124972175) (leaf 113811198713999)))))) (.fork (.fork (.fork (.fork (leaf 985462537371051437238592258062) (leaf 131405532487823)) (.fork (leaf 4456847) (leaf 4505999))) (.fork (.fork (leaf 88520417992841) (leaf 88520417976457)) (.fork (leaf 990414902064831194602836918288) (.fork (leaf 4424081) (leaf 4506001))))) (.fork (.fork (.fork (leaf 4538769) (leaf 4571537)) (.fork (leaf 85222151577731) (leaf 85222285795459))) (.fork (.fork (leaf 98416693764227) (leaf 116008879808643)) (.fork (leaf 117110136283269) (.fork (leaf 1000319631452557349114944307220) (leaf 1000319630567095617528907464724)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1000309959160538700495509815316) (leaf 134704470073493)) (.fork (leaf 4424085) (leaf 4473237))) (.fork (.fork (leaf 4522389) (leaf 1005271995260933923337441165334)) (.fork (leaf 4522391) (.fork (leaf 102814874558491) (leaf 120409073868827))))) (.fork (.fork (.fork (leaf 1015176725534081272640691126410) (leaf 4407707)) (.fork (leaf 4489627) (leaf 4522395))) (.fork (.fork (leaf 4538779) (leaf 4571547)) (.fork (leaf 88521223397525) (.fork (leaf 121506840682651) (leaf 88521357615255)))))) (.fork (.fork (.fork (.fork (leaf 88521357615247) (leaf 105014166282395)) (.fork (leaf 122606352326811) (leaf 87421577519247))) (.fork (.fork (leaf 106113677910161) (leaf 106113677893777)) (.fork (leaf 1030033819615609698666218192928) (.fork (leaf 4424097) (leaf 4489633))))) (.fork (.fork (.fork (leaf 4538785) (leaf 124805644050563)) (.fork (leaf 124805778268291) (leaf 124806046703747))) (.fork (.fork (leaf 124806583574659) (leaf 99517413499013)) (.fork (leaf 125906229502117) (.fork (leaf 1039938548413022026771641434148) (leaf 4424101))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4440485) (leaf 4555173)) (.fork (leaf 100617059360903) (leaf 127005875364007))) (.fork (.fork (leaf 127005875298439) (leaf 1044890913106860332580175134758)) (.fork (leaf 1044890912811712427400822308902) (.fork (leaf 105015642808487) (leaf 4407719))))) (.fork (.fork (.fork (leaf 4456871) (leaf 102816082665643)) (.fork (leaf 129204361732267) (leaf 1054795642494563965795006758954))) (.fork (.fork (leaf 4407723) (leaf 4506027)) (.fork (leaf 4555179) (.fork (leaf 4571563) (leaf 97318390292525)))))) (.fork (.fork (.fork (.fork (leaf 95119232770093) (leaf 103915460059181)) (.fork (leaf 95119232573485) (leaf 130303739125805))) (.fork (.fork (leaf 97318390243373) (leaf 103915728511021)) (.fork (leaf 130304007577645) (.fork (leaf 103915460010029) (leaf 95118829920301))))) (.fork (.fork (.fork (leaf 130303739076653) (leaf 130304812884013)) (.fork (leaf 130303738880045) (.fork (leaf 1059748007188411278803332268172) (leaf 4424109)))) (.fork (.fork (leaf 4440493) (leaf 4489645)) (.fork (leaf 4555181) (.fork (leaf 4571565) (leaf 131404458745999))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1064700371882245078263190896686) (leaf 1064700371882249584611597336622)) (.fork (leaf 1064700371882249584611865772078) (leaf 1064700371365736244199323451438))) (.fork (.fork (leaf 1064700371882249584611865968686) (leaf 1064685864255900868649226977326)) (.fork (leaf 4407727) (.fork (leaf 4489647) (leaf 4555183))))) (.fork (.fork (.fork (leaf 106114751783085) (leaf 97318524526737)) (.fork (leaf 132503030849709) (leaf 106114751766673))) (.fork (.fork (leaf 132504104607917) (leaf 132503030833297)) (.fork (leaf 102816619602099) (.fork (leaf 133602945179827) (leaf 1074605100974805312646807699506)))))) (.fork (.fork (.fork (.fork (leaf 101717107974323) (leaf 4407731)) (.fork (leaf 1079557465668652625654730358836) (leaf 1079557465668639113206580805684))) (.fork (.fork (leaf 1079557465521065160616904392756) (leaf 1079557465668652625655669882932)) (.fork (leaf 1079557465668652625655670014004) (.fork (leaf 1079540540559590555808458506292) (leaf 1079557465668652625655670014100))))) (.fork (.fork (.fork (leaf 136905640845493) (leaf 4424117)) (.fork (leaf 4440501) (leaf 4473269))) (.fork (.fork (leaf 4522421) (leaf 135802505322675)) (.fork (leaf 135801968418871) (.fork (leaf 135802505322551) (leaf 1084509830362486425114991837238))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1084509830362490931463398277174) (leaf 1084509830362490931464203583542)) (.fork (leaf 1084509830362490931464203714614) (leaf 4407735))) (.fork (.fork (leaf 106115288719541) (leaf 136901614297269)) (.fork (leaf 136902151184567) (.fork (leaf 136902151184565) (leaf 141303955857593))))) (.fork (.fork (.fork (leaf 105015911211163) (leaf 138001528610971)) (.fork (leaf 138001260044443) (leaf 106115557187757))) (.fork (.fork (leaf 103916399665325) (leaf 106115557138605)) (.fork (leaf 139101174472877) (.fork (leaf 103915996946589) (leaf 139100905971885)))))) (.fork (.fork (.fork (.fork (leaf 139100905906333) (leaf 106115691405495)) (.fork (leaf 106115691405487) (leaf 106115691372719))) (.fork (.fork (leaf 106115691372703) (leaf 106115691307167)) (.fork (leaf 1104319288879598739917588643902) (.fork (leaf 1104319288916514748262167855166) (leaf 4555199))))) (.fork (.fork (.fork (leaf 106115691389089) (leaf 141300197744801)) (.fork (leaf 1109271653573455062324326301760) (leaf 4424129))) (.fork (.fork (leaf 4456897) (leaf 4489665)) (.fork (leaf 4522433) (.fork (leaf 4555201) (leaf 4571585)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4596271) (leaf 124807791796355)) (.fork (leaf 124808194449539) (leaf 124808731320451))) (.fork (.fork (leaf 117111747322053) (leaf 125907840344261)) (.fork (leaf 112713432342661) (.fork (leaf 125908377215173) (leaf 117111478853765))))) (.fork (.fork (.fork (leaf 114912724066501) (leaf 121510330736837)) (.fork (leaf 118211393167559) (leaf 127007486189767))) (.fork (.fork (leaf 113812943986823) (leaf 118210990497927)) (.fork (leaf 127007083520135) (.fork (leaf 114912858284231) (leaf 119311441666247)))))) (.fork (.fork (.fork (.fork (leaf 114912455614661) (leaf 110514274869385)) (.fork (leaf 128107132035271) (leaf 128106595147913))) (.fork (.fork (leaf 119310502109321) (leaf 128106595131529)) (.fork (leaf 128107132035209) (.fork (leaf 1129071441495734758279226654792) (leaf 1129071441495734758279360872520))))) (.fork (.fork (.fork (leaf 1129071441495703231432567619656) (leaf 1129071441200555326253214793800)) (.fork (leaf 1129066605497276867736515969096) (leaf 1129071441495734758279361364040))) (.fork (.fork (leaf 136904835801289) (leaf 4424137)) (.fork (leaf 4473289) (.fork (leaf 4506057) (leaf 4587977))))))) (.fork (.fork (.fork (.fork (.fork (leaf 120410416455883) (leaf 129206509478091)) (.fork (leaf 1134023806189564056888371396682) (leaf 114912858317003))) (.fork (.fork (leaf 4407755) (leaf 4489675)) (.fork (leaf 4538827) (.fork (leaf 4587979) (leaf 121509793849541))))) (.fork (.fork (.fork (leaf 130305886871749) (leaf 1138976170883411369896294056012)) (.fork (leaf 1138976170883397857448144502860) (leaf 1138976170883411369896696709196))) (.fork (.fork (leaf 1138976170440675999679115264076) (leaf 1138971334737397541162416439372)) (.fork (leaf 1138976170883411369896697167948) (.fork (leaf 4424141) (leaf 4440525)))))) (.fork (.fork (.fork (.fork (leaf 4489677) (leaf 4506061)) (.fork (leaf 4538829) (leaf 4587981))) (.fork (.fork (leaf 113813078204559) (leaf 122609439694991)) (.fork (leaf 1143928535577249675704961974350) (.fork (leaf 1143928535577249675705230409806) (leaf 1143928535060736335292688089166))))) (.fork (.fork (.fork (leaf 1143923699357457876775989264462) (leaf 1143928535577249675705230868558)) (.fork (leaf 132507191877839) (.fork (leaf 4407759) (leaf 4489679)))) (.fork (.fork (leaf 114912858317001) (leaf 132505178595533)) (.fork (leaf 114912858316945) (.fork (leaf 114912858284177) (leaf 132505178595473))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 132505178579145) (leaf 114912724066449)) (.fork (leaf 132505178579089) (leaf 132505178546321))) (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 1153833264669796396540917596242)) (.fork (leaf 4407763) (.fork (leaf 4473299) (leaf 4522451))))) (.fork (.fork (.fork (leaf 4587987) (leaf 121510599237781)) (.fork (leaf 121510330277973) (leaf 1158785629363652716748094996564))) (.fork (.fork (leaf 1158785629216065251710269030484) (leaf 1158785629363652716749034520660)) (.fork (leaf 1158778375661147563935220793428) (.fork (leaf 1158785629363652716749034913876) (leaf 4473301)))))) (.fork (.fork (.fork (.fork (leaf 1163737994057491022556762914902) (leaf 1163737993836125587323841855574)) (.fork (leaf 1163737994057491022557568221270) (leaf 1163730740281207899548793618518))) (.fork (.fork (leaf 136905775325399) (leaf 4407767)) (.fork (leaf 4473303) (.fork (leaf 119311441764553) (leaf 136903762043093))))) (.fork (.fork (.fork (leaf 136903762043081) (leaf 136903762026697)) (.fork (leaf 122610379350171) (leaf 121510733373595))) (.fork (.fork (leaf 138003542139035) (leaf 138003676356763)) (.fork (leaf 138003407855771) (.fork (leaf 138003407790235) (leaf 121510733455565))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139103053766861) (leaf 139103053717709)) (.fork (leaf 139103053717661) (leaf 139103053652125))) (.fork (.fork (leaf 1178595087991454503742496538716) (leaf 4424157)) (.fork (leaf 4489693) (.fork (leaf 122610245099727) (leaf 1183547452611514839355532492894))))) (.fork (.fork (.fork (leaf 4587999) (leaf 4563499)) (.fork (leaf 129207986053219) (leaf 133606166782051))) (.fork (.fork (leaf 1193447346517305449837751713954) (leaf 4407779)) (.fork (leaf 4473315) (.fork (leaf 4506083) (leaf 4555235)))))) (.fork (.fork (.fork (.fork (leaf 4588003) (leaf 1198399711211152762293703704676)) (.fork (leaf 4473317) (leaf 4588005))) (.fork (.fork (leaf 128108608643239) (leaf 135805726941411)) (.fork (leaf 131407143526567) (.fork (leaf 127008828350631) (leaf 1203352075904991068102371623014))))) (.fork (.fork (.fork (leaf 4456935) (leaf 136905372803303)) (.fork (leaf 136904835915977) (leaf 136905372803301))) (.fork (.fork (leaf 136904835899593) (leaf 136905372803273)) (.fork (leaf 141303956250857) (.fork (leaf 138004750229731) (leaf 131407411962059)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138004481728715) (leaf 138004481728683)) (.fork (leaf 132507057873069) (leaf 139104127639725))) (.fork (.fork (leaf 130307900154029) (leaf 132507057823917)) (.fork (leaf 139104396091565) (.fork (leaf 132507057627309) (leaf 139104127590573))))) (.fork (.fork (.fork (leaf 130307497500845) (leaf 139104127393965)) (.fork (leaf 132507192090831) (leaf 132507192090799))) (.fork (.fork (leaf 132507192058063) (leaf 132507191861423)) (.fork (leaf 131407411798191) (.fork (leaf 131407143362735) (leaf 1223161534422098876556561989742)))))) (.fork (.fork (.fork (.fork (leaf 1223161534459014884902751813742) (leaf 4489711)) (.fork (leaf 4506095) (leaf 1228113899115946189564484649072))) (.fork (.fork (leaf 1228113899115955198962762645616) (leaf 1228109365533442170262822191216)) (.fork (leaf 1228113899115955198964373258352) (.fork (leaf 4424177) (leaf 4456945))))) (.fork (.fork (.fork (leaf 4489713) (leaf 4506097)) (.fork (leaf 4530727) (leaf 4555249))) (.fork (.fork (leaf 4588017) (leaf 134706483716307)) (.fork (leaf 138005287166179) (.fork (leaf 135805995344051) (leaf 138005018599635))))))) (.fork (.fork (.fork (.fork (.fork (leaf 138005018599603) (leaf 139104933028083)) (.fork (leaf 136905641320661) (leaf 136905641320629))) (.fork (.fork (leaf 139104933028069) (leaf 139104933028053)) (.fork (leaf 139104933028021) (.fork (leaf 136905641205941) (leaf 136905641074869))))) (.fork (.fork (.fork (leaf 139104664330421) (leaf 141304224751861)) (.fork (leaf 136905775538391) (leaf 136905775538359))) (.fork (.fork (leaf 136905775440087) (leaf 136905775440055)) (.fork (leaf 136905775308983) (.fork (leaf 141303956300021) (leaf 141303956300009)))))) (.fork (.fork (.fork (.fork (leaf 136905641238713) (leaf 136905641107641)) (.fork (leaf 1247920940039696207939779362936) (leaf 1247920940039705215139034103928))) (.fork (.fork (leaf 1247918824308831417896466317432) (leaf 1247920940039705221736103870584)) (.fork (leaf 1247920940039705221737177612408) (.fork (leaf 1247920940039705221737177874552) (leaf 4424185))))) (.fork (.fork (.fork (leaf 4456953) (leaf 4473337)) (.fork (leaf 4497955) (leaf 4522489))) (.fork (.fork (leaf 4588025) (leaf 139105067229403)) (.fork (leaf 139105067229371) (.fork (leaf 139105067229307) (leaf 139105067163867))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 139105067163835) (leaf 139105067163771)) (.fork (leaf 139105067032699) (leaf 139105066770555))) (.fork (.fork (leaf 139105067245789) (leaf 1257824460501553204927940493436)) (.fork (leaf 4424189) (.fork (leaf 4440573) (leaf 4465183))))) (.fork (.fork (.fork (leaf 4522493) (leaf 4432411)) (.fork (leaf 141304224751857) (leaf 141304224751809))) (.fork (.fork (leaf 141304224686273) (leaf 141303956250817)) (.fork (leaf 1267728283084220669928156954752) (.fork (leaf 4588033) (leaf 1089541)))))) (.fork (.fork (.fork (.fork (leaf 1105927) (leaf 1122313)) (.fork (leaf 1171471) (leaf 1220629))) (.fork (.fork (leaf 1237015) (leaf 1286173)) (.fork (leaf 1302559) (.fork (leaf 1351717) (leaf 1368103))))) (.fork (.fork (.fork (leaf 1384489) (leaf 1400875)) (.fork (leaf 1450033) (leaf 1515577))) (.fork (.fork (leaf 1531963) (leaf 1548349)) (.fork (leaf 1564735) (.fork (leaf 1581121) (leaf 1597507))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1613893) (leaf 1663051)) (.fork (leaf 1712209) (leaf 1728595))) (.fork (.fork (leaf 1777753) (leaf 1810525)) (.fork (leaf 1826911) (.fork (leaf 1876069) (leaf 1892455))))) (.fork (.fork (.fork (leaf 1908841) (leaf 1941613)) (.fork (leaf 1957999) (leaf 1974385))) (.fork (.fork (leaf 2007157) (leaf 2023543)) (.fork (leaf 2105473) (.fork (leaf 98418035154991) (leaf 99517546799151)))))) (.fork (.fork (.fork (.fork (leaf 100617461096501) (leaf 117110135758901)) (.fork (leaf 138000856997941) (leaf 138000991215671))) (.fork (.fork (leaf 10201686040) (leaf 11678081070)) (.fork (leaf 12080734260) (.fork (leaf 12214951990) (leaf 12886040640))))) (.fork (.fork (.fork (leaf 1138755) (leaf 13422911560)) (.fork (leaf 13691347020) (leaf 13825564750))) (.fork (.fork (leaf 14228217940) (leaf 14362435670)) (.fork (leaf 16107266160) (.fork (leaf 16912572540) (leaf 10201751576)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1204259) (leaf 11678146606)) (.fork (leaf 12080799796) (leaf 12215017526))) (.fork (.fork (leaf 12886106176) (leaf 1204291)) (.fork (leaf 13422977096) (.fork (leaf 13691412556) (leaf 13825630286))))) (.fork (.fork (.fork (leaf 14228283476) (leaf 14362501206)) (.fork (leaf 16107331696) (leaf 16912638076))) (.fork (.fork (leaf 10200834072) (leaf 10939990040)) (.fork (leaf 95667712540696) (.fork (leaf 98966247473176) (leaf 100065759117336)))))) (.fork (.fork (.fork (.fork (leaf 105563317338136) (leaf 10201096216)) (.fork (leaf 13087473688) (leaf 109961363914776))) (.fork (.fork (leaf 112160387203096) (leaf 113259898847256)) (.fork (leaf 116558433779736) (.fork (leaf 117657945423896) (leaf 131951596797976))))) (.fork (.fork (.fork (leaf 138548666662936) (leaf 11677319203)) (.fork (leaf 11678277678) (leaf 12080021539))) (.fork (.fork (leaf 12080930868) (leaf 12214255651)) (.fork (leaf 12215148598) (.fork (leaf 12885426211) (leaf 12886237248))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1335363) (leaf 13422362659)) (.fork (leaf 13423108168) (leaf 13690830883))) (.fork (.fork (leaf 13691543628) (leaf 13825064995)) (.fork (leaf 13825761358) (.fork (leaf 14228414548) (leaf 16107462768))))) (.fork (.fork (.fork (leaf 16912449571) (leaf 16912769148)) (.fork (leaf 98967723868206) (leaf 100067235512366))) (.fork (.fork (leaf 105564793733166) (leaf 11677491246)) (.fork (leaf 13087653934) (.fork (leaf 109962840309806) (leaf 112161863598126)))))) (.fork (.fork (.fork (.fork (leaf 113261375242286) (leaf 116559910174766)) (.fork (leaf 117659421818926) (leaf 131953073193006))) (.fork (.fork (leaf 138550143057966) (leaf 100067638165556)) (.fork (leaf 105565196386356) (.fork (leaf 12080144436) (leaf 13087703092))))) (.fork (.fork (.fork (leaf 109963242962996) (leaf 112162266251316)) (.fork (leaf 113261777895476) (.fork (leaf 116560312827956) (leaf 117659824472116)))) (.fork (.fork (leaf 131953475846196) (leaf 138550545711156)) (.fork (leaf 105565330604086) (.fork (leaf 12214362166) (leaf 109963377180726)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 112162400469046) (leaf 113261912113206)) (.fork (leaf 116560447045686) (leaf 131953610063926))) (.fork (.fork (leaf 138550679928886) (leaf 12885450816)) (.fork (leaf 109964048269376) (.fork (leaf 112163071557696) (leaf 113262583201856))))) (.fork (.fork (.fork (leaf 116561118134336) (leaf 117660629778496)) (.fork (leaf 131954281152576) (leaf 138551351017536))) (.fork (.fork (leaf 13422362691) (leaf 13423370312)) (.fork (leaf 13690830915) (.fork (leaf 13691805772) (leaf 13825065027)))))) (.fork (.fork (.fork (.fork (leaf 13826023502) (leaf 14227767363)) (.fork (leaf 14362001475) (leaf 16107044931))) (.fork (.fork (leaf 16912449603) (leaf 16913031292)) (.fork (leaf 112163608428616) (.fork (leaf 113263120072776) (leaf 116561655005256))))) (.fork (.fork (.fork (leaf 117661166649416) (leaf 131954818023496)) (.fork (leaf 138551887888456) (leaf 113263388508236))) (.fork (.fork (leaf 116561923440716) (leaf 117661435084876)) (.fork (leaf 131955086458956) (.fork (leaf 138552156323916) (leaf 116562057658446))))))) (.fork (.fork (.fork (.fork (.fork (leaf 117661569302606) (leaf 131955220676686)) (.fork (leaf 138552290541646) (leaf 117661971955796))) (.fork (.fork (leaf 131955623329876) (leaf 138552693194836)) (.fork (leaf 131955757547606) (.fork (leaf 138552827412566) (leaf 138554572243056))))) (.fork (.fork (.fork (leaf 2302091) (leaf 2433163)) (.fork (leaf 2629771) (leaf 2891915))) (.fork (.fork (leaf 3285131) (leaf 3530891)) (.fork (leaf 3580043) (.fork (leaf 3678347) (leaf 3776651)))))) (.fork (.fork (.fork (.fork (leaf 4071563) (leaf 4137099)) (.fork (leaf 2302099) (leaf 2433171))) (.fork (.fork (leaf 2531475) (leaf 2629779)) (.fork (leaf 2891923) (.fork (leaf 3022995) (leaf 3137683))))) (.fork (.fork (.fork (leaf 3285139) (leaf 3580051)) (.fork (leaf 3678355) (leaf 3776659))) (.fork (.fork (leaf 3842195) (leaf 3858579)) (.fork (leaf 4071571) (.fork (leaf 4137107) (leaf 4169875)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 19932577816) (leaf 20335231000)) (.fork (leaf 20737884184) (leaf 21543190552))) (.fork (.fork (leaf 23690674200) (leaf 24764416024)) (.fork (leaf 25703940120) (.fork (leaf 26911899672) (leaf 28790947864))))) (.fork (.fork (.fork (leaf 28925165592) (leaf 29327818776)) (.fork (leaf 30133125144) (leaf 30669996056))) (.fork (.fork (leaf 30938431512) (leaf 31072649240)) (.fork (leaf 33354350616) (.fork (leaf 33891221528) (leaf 34159656984)))))) (.fork (.fork (.fork (.fork (leaf 2301987) (leaf 2433059)) (.fork (leaf 2433187) (leaf 2482211))) (.fork (.fork (leaf 2629667) (leaf 2629795)) (.fork (leaf 2891811) (.fork (leaf 3022883) (leaf 3285027))))) (.fork (.fork (.fork (leaf 3285155) (leaf 3514531)) (.fork (leaf 3530915) (leaf 3580067))) (.fork (.fork (leaf 3678243) (leaf 3678371)) (.fork (leaf 3776547) (.fork (leaf 3776675) (leaf 4071587))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4137123) (leaf 4169891)) (.fork (leaf 18859016238) (leaf 19932758062))) (.fork (.fork (leaf 20738064430) (leaf 20872282158)) (.fork (leaf 21543370798) (.fork (leaf 23690854446) (leaf 25704120366))))) (.fork (.fork (.fork (leaf 26912079918) (leaf 28791128110)) (.fork (leaf 30133305390) (leaf 30670176302))) (.fork (.fork (leaf 30938611758) (leaf 31072829486)) (.fork (leaf 33354530862) (.fork (leaf 33891401774) (leaf 34159837230)))))) (.fork (.fork (.fork (.fork (leaf 18859065396) (leaf 19932807220)) (.fork (leaf 20335460404) (leaf 21543419956))) (.fork (.fork (leaf 23690903604) (leaf 24764645428)) (.fork (leaf 25704169524) (.fork (leaf 28925394996) (leaf 30133354548))))) (.fork (.fork (.fork (leaf 30670225460) (leaf 30938660916)) (.fork (leaf 31072878644) (.fork (leaf 31475531828) (leaf 33354580020)))) (.fork (.fork (leaf 33891450932) (leaf 18859081782)) (.fork (leaf 19932823606) (.fork (leaf 20335476790) (leaf 21543436342))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 23690919990) (leaf 24764661814)) (.fork (leaf 30133370934) (leaf 30938677302))) (.fork (.fork (leaf 33354596406) (leaf 33891467318)) (.fork (leaf 18859163712) (.fork (leaf 19932905536) (leaf 20335558720))))) (.fork (.fork (.fork (leaf 20872429632) (leaf 21543518272)) (.fork (leaf 23691001920) (leaf 24764743744))) (.fork (.fork (leaf 26912227392) (leaf 29328146496)) (.fork (leaf 29462364224) (.fork (leaf 30133452864) (leaf 30670323776)))))) (.fork (.fork (.fork (.fork (leaf 30938759232) (leaf 31072976960)) (.fork (leaf 31609847872) (leaf 33354678336))) (.fork (.fork (leaf 33891549248) (leaf 2302019)) (.fork (leaf 2433091) (.fork (leaf 2433219) (leaf 2482243))))) (.fork (.fork (.fork (leaf 2629699) (leaf 2629827)) (.fork (leaf 2793539) (leaf 2891843))) (.fork (.fork (leaf 3022915) (leaf 3285059)) (.fork (leaf 3285187) (.fork (leaf 3530819) (leaf 3530947))))))) (.fork (.fork (.fork (.fork (.fork (leaf 3580099) (leaf 3678275)) (.fork (leaf 3678403) (leaf 3776579))) (.fork (.fork (leaf 3776707) (leaf 4071491)) (.fork (leaf 4071619) (.fork (leaf 4137027) (leaf 4137155))))) (.fork (.fork (.fork (leaf 4169795) (leaf 4169923)) (.fork (leaf 18859229256) (leaf 19932971080))) (.fork (.fork (leaf 20335624264) (leaf 20872495176)) (.fork (leaf 21543583816) (.fork (leaf 23691067464) (leaf 24764809288)))))) (.fork (.fork (.fork (.fork (leaf 25704333384) (leaf 26912292936)) (.fork (leaf 28925558856) (leaf 29328212040))) (.fork (.fork (leaf 30133518408) (leaf 30938824776)) (.fork (leaf 33354743880) (.fork (leaf 33891614792) (leaf 34160050248))))) (.fork (.fork (.fork (leaf 18859262028) (leaf 19933003852)) (.fork (leaf 20738310220) (leaf 20872527948))) (.fork (.fork (leaf 21543616588) (leaf 22885793868)) (.fork (leaf 23020011596) (.fork (leaf 23691100236) (leaf 24764842060)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 25704366156) (leaf 26912325708)) (.fork (leaf 28925591628) (leaf 29328244812))) (.fork (.fork (leaf 30133551180) (leaf 30670422092)) (.fork (leaf 31073075276) (.fork (leaf 31475728460) (leaf 33354776652))))) (.fork (.fork (.fork (leaf 33891647564) (leaf 34160083020)) (.fork (leaf 18859278414) (leaf 19933020238))) (.fork (.fork (leaf 20738326606) (leaf 21543632974)) (.fork (leaf 22885810254) (.fork (leaf 23691116622) (leaf 24764858446)))))) (.fork (.fork (.fork (.fork (leaf 30133567566) (leaf 30670438478)) (.fork (leaf 30938873934) (leaf 31609962574))) (.fork (.fork (leaf 33354793038) (leaf 33891663950)) (.fork (leaf 34160099406) (.fork (leaf 18859327572) (leaf 19933069396))))) (.fork (.fork (.fork (leaf 20335722580) (leaf 21543682132)) (.fork (leaf 28791439444) (leaf 30133616724))) (.fork (.fork (leaf 30670487636) (leaf 30938923092)) (.fork (leaf 33354842196) (.fork (leaf 33891713108) (leaf 19933085782))))))) (.fork (.fork (.fork (.fork (.fork (leaf 21543698518) (leaf 30133633110)) (.fork (leaf 30938939478) (leaf 18859556976))) (.fork (.fork (leaf 19933298800) (leaf 20872822896)) (.fork (leaf 21543911536) (.fork (leaf 26912620656) (leaf 30133846128))))) (.fork (.fork (.fork (leaf 30670717040) (leaf 30939152496)) (.fork (leaf 33355071600) (leaf 33891942512))) (.fork (.fork (leaf 17517478012) (leaf 18859655292)) (.fork (leaf 19933397116) (.fork (leaf 20336050300) (leaf 20738703484)))))) (.fork (.fork (.fork (.fork (leaf 20872921212) (leaf 21544009852)) (.fork (leaf 22886187132) (leaf 23691493500))) (.fork (.fork (leaf 24765235324) (leaf 25704759420)) (.fork (leaf 26912718972) (.fork (leaf 28925984892) (leaf 29328638076))))) (.fork (.fork (.fork (leaf 29462855804) (leaf 30133944444)) (.fork (leaf 30670815356) (.fork (leaf 30939250812) (leaf 31073468540)))) (.fork (.fork (leaf 31476121724) (leaf 31610339452)) (.fork (leaf 32684081276) (.fork (leaf 33355169916) (leaf 33892040828))))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h sub fit,bLLLLLR h sub fit⟩,⟨bLLLLRL h sub fit,bLLLLRR h sub fit⟩⟩,⟨⟨bLLLRLL h sub fit,bLLLRLR h sub fit⟩,⟨bLLLRRL h sub fit,bLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h sub fit,bLLRLLR h sub fit⟩,⟨bLLRLRL h sub fit,bLLRLRR h sub fit⟩⟩,⟨⟨bLLRRLL h sub fit,bLLRRLR h sub fit⟩,⟨bLLRRRL h sub fit,bLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h sub fit,bLRLLLR h sub fit⟩,⟨bLRLLRL h sub fit,bLRLLRR h sub fit⟩⟩,⟨⟨bLRLRLL h sub fit,bLRLRLR h sub fit⟩,⟨bLRLRRL h sub fit,bLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h sub fit,bLRRLLR h sub fit⟩,⟨bLRRLRL h sub fit,bLRRLRR h sub fit⟩⟩,⟨⟨bLRRRLL h sub fit,bLRRRLR h sub fit⟩,⟨bLRRRRL h sub fit,bLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h sub fit,bRLLLLR h sub fit⟩,⟨bRLLLRL h sub fit,bRLLLRR h sub fit⟩⟩,⟨⟨bRLLRLL h sub fit,bRLLRLR h sub fit⟩,⟨bRLLRRL h sub fit,bRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h sub fit,bRLRLLR h sub fit⟩,⟨bRLRLRL h sub fit,bRLRLRR h sub fit⟩⟩,⟨⟨bRLRRLL h sub fit,bRLRRLR h sub fit⟩,⟨bRLRRRL h sub fit,bRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h sub fit,bRRLLLR h sub fit⟩,⟨bRRLLRL h sub fit,bRRLLRR h sub fit⟩⟩,⟨⟨bRRLRLL h sub fit,bRRLRLR h sub fit⟩,⟨bRRLRRL h sub fit,bRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h sub fit,bRRRLLR h sub fit⟩,⟨bRRRLRL h sub fit,bRRRLRR h sub fit⟩⟩,⟨⟨bRRRRLL h sub fit,bRRRRLR h sub fit⟩,⟨bRRRRRL h sub fit,bRRRRRR h sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [43893531317140859200334999466348545,244597423605448176702958263867608043539,186104251986542214890497141950568992790,186104252471826803828207027284756697114,22717804197570936019325552790081565,2795589178279578608743152335584827031729545696354209435681,42512821916204311943080085215842338,4536095224758256227553485590568,32886730854116157514563312765433374896712696565804,329669314529127012267222960764056244269,334986226631124635566015799560618381358,22717804196366732980586534314741811,204715716399240931661029344854877540405,43567269502090665129625028923592759,186104251986542214742670987781759832210,20203191553824763773782839824879770,196739373710084838569004015051107209372,233962301555033768375663631139632320671,3169205089899514502266808701088,334986226631124635566015735788138664097,145237708962,110339657892,3644650234838908657026756776101,2439314167801031911181859215795346656301224,337644439194149424428049649083057311915,3644650234838908665822849798316,41216362200273177183272971102195887,337644682622678749505226878858565652657,24989711405599679413259709092335795,147387617460,149531234485,129667010742,146314006711,139865002168,3347527697054309484932488564921,129667797179,146311647420,139864215741,3644632100508856551023087980736,16227651028448488187694398508830914,142011240643,15578396065443909484708332898619589,310730685032267724477960390,304677643984648196863725768,232140323415797669238149322,233962301564917945434128989302559871179,37930991825220477128909,212692057929625910616795628322530791631,3169281252668872079474821173464,212692057335377215059369014069516308706,1644360053834124851057981014944967000494325,45353864808603779470859201558941947,196739374185455023761037313553412002045,24016036828635119678110564402598143,11106734903522168657075624285598344569473208599,745358899820014609241247434468926551770089629256814884,186104252075671479867369263687937560869,8378088711829442461749785205251286741586710766219988168327768610165859633872925525786038047445294,37731557200672035913732255532858209115922325818957603026255893360418427290094279024078373123449646285580979507556,43162096766047774152942870219264358,24989711368122979023220606944547176,186104251986539797038821883895201075561,751328401830199965595201289394025873053751355124289911,312791155741081850783378613050422792786936352785138452048799862867926339309761267150631857764789670132189303012430297,43242750948432238402841872903016923,312791155741081850783378613050422792786936352785138452051411186286575188857070478625085807174125202904913517868061160,482852225323376703758321714209074688439512139416571486957981521127274151230435219990263337795236872601756141440109656348972181811268093158390667675437968723862662255103]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 117033923742998099732056850878168627470940352715018073040170239946012021199227336372927095070517527471632003345753719405515091155584779525900415262685417458572247248524369394621247116030938972655141830490795827924284317397363708313858468597151111379261509051212980370930465195963939525610760332266607334915145695131630794986028887713575708678446972651338396630359115072526397291087752487388382327573755221757358331777034513540987720356088495609751288867065639393901342254665960527724050087195687627155010887057922942530673505147233907439407069052014918951983868325749974669835500716177535990715973632210620589234240972330523159301730838996234273850444474261524758403673915326153976906259844787270546306005474607646589886271330051247669283653964691309372737351645481414477305388226840144394681351634142977441389231580465606312874978076297398418007668734150266601970987967317556216272787507029448364925684782237748088907454012790753221282568442709601071494994221871899240773928665870370631406707458495670182964699362795438510810369276749059182824316851421863140706818666795022940914541271994762873269432551829984776906355222332126438879126247437372756276980757304579612341376639944394460399401650996486807951201432655013884252516693922221413705649461749460963461957904615581881467219806698011629035552955926013675041069712035513188925944259646219339315472803869709516711189805199376480463127378630452300216059659764561970128386188383287984196386223453548242496491454736460690353515800402256496898163273487499676785051933780078285788463307269882246525964533615802703625311315219695468815345989513168096445263999204514209158557237581768163621595394145541267418660750247407418337173347787835282459057391856228751002485061740345702268057142765330014386130050103654729854361881384823579491104618756176732190917134260163470642667010609172412240064359317399048096115217869233065725698865386987755177449775020327198277982937504758510533774892970523246725903746871992749619179015088218816794998297607772051643313938303973355472530426806509592042061601332999014077250242756996900590257280728102425714658413122456536349031710646251177203188979682540388672623634752261276392710259024971750985943002949956324966714294945880686730474916550552093173626606738333079323156284901443566504475586218736361291723085161787914351297107922382600236992594743414238130825393745586787146005931452825790467588617507940365554618134212487024836676706960711069380575297349275586308669844475319435175271100443858596281653388371730930758392197433868251662732532637385350939984046211415375245258507527260594001236621322617445725345767576723715070750668947287830009402697662815386699610317413739933506927360795037981738109834801856234173676560061023120329649145377607187609725031895317326803923944895084371615551249795805266085670183222839650534287612965448392467603173407586320355191443079821813213011399868273433522894947115033545292287614140163750554443944004018936694764196633586456245604488460877380934358160620401777923409057078670637429305117166204021977081721367117317449283078657325300504119916298383478285097366477739741979113697838601408267836093714522583187632428186825182763739596007277382)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [37889938074459964754846613085688365,212690516010896621932307325074059301429,1644360053834124907879560590187592115753529,2911758290802637286683556647482,774433391252568589952131785468706073014155010197070138138052550643475001474891546125393246340071221920419260521082474870123104521973875689493052,4912455596463784758257670165055,37321971159045143031472553543995969,94535326080623628297049227038318024586507755596163059410213322613032571577142865253440022573019639096766085863053242039253469272874005140035,2341300881777161219535163002771723456516676,34887794776707811614253449079099975,41657524977320113908159717963498964063937754141259,42594189297145527381072347183256141,33385888809055385189680695459645643486644550930817575079508966375953508845173739149469780616424627317366756313140754538140242,1377018814961397306686435673510585542567921425727230549,162272016188431513905416040058893723223115048424548055225143603044745190060631952038751318704560686662550254322324166594174870203709396193883,6204287331346666654518686071043287980762753540412666548833,377066161866087543968528468546465283540501290731103681361508429325300312089682423123061734538697810828711570480520609496024846946,51971345130624437840633891265425165532332890033702688579230414074012744438885933291016438041675890324481081171430495893924411361319001449498542860243557,44542568424457712653901311507501671,41945152189828673927506035142103660,334986226591504507170974256626002563693,51971395084703990700388240536468604970725704653891856964173946994380231991575109002403938621743403866227524452800398208567346897065443641732272215921262,200727545010068633427437175704557556340,371650791369757827445914378343060823182226999568260289613128586394412379847874560578061784526775663215240103271611618144796381814,305741587804222453912633502745214980728,200727545178486508832921899181491556987,2674044785497858175912212894338,904031575804392245143645056591249485087655456158093956,24502874146735860711267074377716357,5556157812406466560071081202311,220046931257423040980193935,25962752096817538833002882751959698,42837340469862738669863241236419223,370973870057716612881027997921594577566396940113263966519821709620275074498541113021404256606987472170503819988623928808054035101,373681555305881471142335043023296807745534085694685662394011631085719040619445044293904231612948545977239553593078424483668267678,43812262964150707576747827131454113,45110337178784414483880451213759139,45434994447018386152554990564086441,138791064234,138790015659,138790277804,138790802093,138793685678,41944676733798531495709248820712111,145237447346,145239020211,145237840564,145237971637,145238626998,145238758071,145238889144,366235420873428110923300288139656362823952708405416897864748743463524447606066698033061834514853515601768636062702626793567916729,366235420873428110923740668993615674752906935345775998739989347055748133786959233294529300346555593008716286180828561375729128122,43893452030941640426186517068976827,146312434365,368943106121592969184607333241358593003089853986838593738938664928968413726970629305561809520814589408504369667157122469182149310,44217911156223740985226772157174463,140938351296,42593713841115384949275560861864641,142012093122,142014190275,42918232394773811676058716882440900,143087669957,143085310662,43242988661935772078342186262139591,144159052488,144159576777,144160363210,147385389771,147386503884,147386438349,147386045134,147384341200,147386372817,148457951955,148461097684,148459786965,148459918038,148461032151,148457886424,374358476617922685707221423444763053361364145149681985487318507859856345968778491850561759532736737021975836876066113820410614489,44867086978116139380684467528078042,44867007691916920606535985130705627,149531693788,149532218077,149533659871,377066161866087543968968849400424595469455517671462782236749032917523998270574958384529200370399888235659220598646544078186058464,150607008481,150605435618,379773847114252402229835513648167513719638436312525377235698350790744278210586354395561709544658884635447304084975105171639079653,379773847114252402230275894502126825648592663252884478110938954382967964391478889657029175376360962042394954203101039753800291046,42269848960903835281478738002481895,167493437809288859307717168816780907240,42513475589652959781402306807206633,42270086674409139736314939791774442,42513495399111735134625541478879979,44542112777886345611356556604084972,45191149885203199064922868645237485,45515688248320401180953658309939950,43812342201985809133755960339600111,19148456740462739700920832449975025,45110416416619516040888584421905138,44217990394058842542234905365320435,45516064608692549449367529447625460,156866104848038585181989455003231326965,156864157617871972998593020418441286390,156864157617870763629943435240900662007,45435014256477161523720047385776888,44542588233916488025066368329192185,44136959851301934857934275641283322,167502687717267732912241755258331796219,25963197756440607443559670334100220,33385888809055385189680697374057403303760581030457915052402981557700532184010309700020413522115275242223061736703949084398333,33551152801252947339423153776204941449895416843002200060665435901270583874948688262176498655251839698988786094589720125346558,2406849253253268726902484868241354485036559486660897519349339836967110308500139574662540123705030626992765879624013631625558726120191,26286993318058866233089087030530816,33385888809055385189609023627895953751906712777839384862609073720042000060056939498238939276546862167114568233356063110435585,37159692081219635016118158491751170,2584300113677000877915503376098192423877073844230940464344860070596576198090284233683431815844587733623460674483591999437891841397507,2584300113677000877915503376098191877064392648477959371219303291191234859797926510380322709401936131135210874639611193559597585634052,2931508511770125558515583161093,32291636424574613711617968346075910,3169281252668908119266956415751,3169281252668872081673844429576,4417277155666058993048671425289,5070913132336882679712627823370,3644650234838872628229737812747,4417277155518394959670354580236,3327718237245794467389037351693,4912455596463784758257938600718,29856974740725743914825768683082511,2753282622960706511864854680336,2733473164185317259833700913937,2931567749578026538715247285010,2931509719957967308410813944595,3446574989898129970780940669716,3684259481425906158219732587285,4714380351965818014969986159382,3565412400770423373424914338583,4912455596463820795851050586904,4912437462133768681051288769305,4892646137688395506226247963418,280485769175762097949789580204547707675,4892646137836059539611007259420,3882421773158037992859834127133,4734189810446059357422129976094,4437086614293820249297305211679,3169281252668908119269104423712,3644650234838908665829293298465,3644650234838908665829292249890,2931567749577900431328611144483,2931567749578026538715785073444,2931567749578026538715784155941,2931567748397308810611199841062,24014927634359034497631122274652968,28559851265248772635984480359682857,25962603507745050016945417319617322,3644649025913053013600563106603,36348613544294680262278551577203500,265862394982951749853871815225852302125,40242836246231324739633639013782318,24015403004544226530929624579445551,24015492193046716318264766279848752,94535326080623627305465259077192802510704815435872952429909910528061735536144279318476235120674715355725245275033722561941822771108386018097,94535326080630398006203726333492050768197507119529952631737065180858901391915011974224277617486464673814070159155948948031338093299445633843,4549711394572603867728902718383357571207631669,35374939035030261663501614721930039,2896650335649181557428597256690425469670201,28559851377683448706738262461387583,305741587804228498985678562294759822145,34238985495089327314007140776121154,8475241526908129331717708580266692677624140619,3039017943512814492721381487449945328702294655285040932803786034011627313982811913580284009198920249293736628471896840387295627547469,303082807244587407241764982834264806223,34887794776707811614198458733531987,303081428020921273522829946884962128724,305740289611161949215212099532488086358,10616287311809095625144310778086313423119586136,168165110917787155334188282055131665245,2504635087292160627064355110713220795863903,244591987919657472651178308204752180064,1484762178059136712309388905867018780776934723655471970,212690516020836410021178806148493480803,212690516020761455292052988652118086500,370973870077892906436747466304932901593403003623241354484254735777473218115457646641846559497120546697351585410123683637391102821,364893450828653913605018805230894125926,371650791369757827446042861303203556303150020035887803433386111109002294891967498701180252603883080280830664939267954696540754791,370973870077892906437096163204863595219727849582133933300138382278355691762948086345019208398377101234294152703541167062817805161,13470597561009150779875443102776468853170017130,110356576607101797108096338201424233487612941472620,379773847114252402229963996608310246840561456780152891055955875505334193254679292518680177621766301701037865752631441723383452526,285799435537612702230394078295844393839,904041075565377921909525143115272847847696676619228016,37240900967143111301280301044536177,372204367015233805325378681560091399027,13634720672396285235902949762227739489604444759074491667319,334986226631124637632339372797094269816,379773847114252402229835513650081591739631323141541831136382616628708742868663148425690504397871075268806403753618159392675435386,2373971972710146969380657314727730106438523,196734749390021057261558246488035038076,334986226631124635565961729976810869629,11106778459664890910575025910906120530865951621,119642852593410636267825210153010729866,94535326080623628297119845285877701857581524892459047139843724303916649163919954502159954668918390840137065814769871236904592970791748998031,24015403003335005581428613681812370,90986729141574786338816573450770883391011580285845,334986226631124635566015755579347964822,1355813235325100650345196425946160530461593,337644682622694467902191211262225814427,37159860451945310204367207345001373,285803329859305104825625751834766807966,279639917296305761231099711035664362217539326016409803838878101723658683004760278203394443844625309057128336846335162739474310166413268630542387542753312692210163174590730760983457,303084186616800300898129499820508058530,5787373705115954696724124158258484712745684104637124973480,212690516010896621932289288684243522473,957900702535614515878022165413000364305656897671533484,372204042546194121397460360335843201966,253903155390880391863926667978708063151,1408686132440323059216574627327106181758078050718600943585901515680931982336483246900927789310775245675583445954557256976001516278705,372203474559489802933572223882201469875,233962301564917945434110979303439078324,2515526118092786814324220618171232805131189,24014927625896553688260121381278646,11280532145852970960674608749816073786152906063209134560184,40891843652660117640549271938536378,265862476172013705378482625205320029125,1408686132440323057987215682567911895108054038788356554595770375005932899211361333434615322086591320090775036067019277866699317154812,189992898103070466651347929090729890522011392469853168605832488434025492185085746484679679]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 39950298409002920306720051505130429991832329822646938350709217749813066365109653011054331197539569924903326586622802826390966060872719567406744062856257786541766099039293813662306722853249867147325525512298934075690870696376200420389351465647709473499749796974290107608766395465526897910584125019675796430371101157602240661486112886804981709179120298550999437321656438764835937653814327927902401863790219002354494042714031953764091719130966809941400705546696072163590293469982818881163959401723858053927789916788211331893252310878379428742097851897673733794062412150886731493828140565084536506085521176956996337041381009636446075025351356781925327592062544356476109046122262591880447366735887862697244767232376863340089488857555585182479685898337457517231161048712798689104957768905616442690372069154934026589593233878201164980527700361262092308602682730320495112849116873320815535403584613917359041566036601470030477412636708409614437373154704896758735398383003431571232753003739487320937388375818817722625588981903325290862817313946933299748250126504705540853284956296108780917585862911378394370675832220018328722359478465684959475766937165243311865757409877856585220746627251160836055399050847244350550125082449768398432563400428278389556815830816306789137783392642621672545234407094413927016387135123894365378746442709982255517792982024051952700769815893793401149252197816664962627277350998025943828762841936209130569983724993527028699981934645247415539613833189329169561502735705697475986175745277642425984132461017321971907958008549059660357376340378780309023993641352558163980913091713220811341134392384647182728739811538208089844428677747933314751377178259337373418697851097895828452791221602571136602230238028656349881778263426026381700857930342442524528947016354276341054724975973195767360337185325291501984492575911242079651852376735611449948760157674921881755881925051726699712949636413685029039143481014225317259714125551695493951281779044501282664601604535922959188885326768288517393990818867274756201953952810846345714928307570986610112029936197769887624613506447542685461466498688319345905253176396543895166441821011536387222328188065732618507925653684357909886346898408233380205397263611258416293421128092624022347982176478735158694958267230215363814891281867830113207323947650843736350627793653028518539755918076881341965908077578984121209762995099721215007004139456916469848423756432599912124425933870511084050614764187409388628355668492403178388920600179717522218219061661884194868519720813845770668388749127612720873311392574713202035882539824994197684862373863933484978924945098352908164114011121114888378080841590248380462407413090089402707910159924262292176044670982482533892229135483958354405868878394443305339370641918429726897121953740989414895679965799467362823599733844353490854089266491177823509295843094409959401222775767841507989017572008720979649129344737482818663453512706535738137032416944000765420257628687805507591816904398528587735303633882926117890958660413940708503173644620089107399471656580653914925571860267462694736110749883361325489174476089284761703111757728106516499348813967319109171022211137875338325430941026790409960204017648250054383794630143856109403914940314575230013295465102214606258107082090540594987276076274658897276874660741790959133695021016592545235340100821428019165003679114710370800720040153674925606794278642937325205539062746558328650074711004019826350587582603554769465388323269765717477351380770582831946394624301424158769965669623637586069144290808531467809981931416377961509797283286419505918953558900424046092229463239140965888758157893851758643912889285208780116724184705131891801483057511152672039862935977230217885207826339483833437574783009388302356586699195911084645419204568150475944525838801545174109599413460698679584382425947674715132343960923747287891967379373808891844300541363252095869103309823840544121089710171516782665161153609909822372193429984914857942732590183139850517130229948866977236796601)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [305742966938750860027394045231904461836,253903155390880393044860577660962051210,253903155390880391863926667976828753035,253903155390880392306648525745857991820,303082807254493345407687254275701085325,41216362206313673940457628393936015,11539956796951126501100948034535177534620886994412950027163113540034360689479842095695623183452872961198784136350712559176726658154599569,353595011675925481313622101479824364690,40891873363221060705815666282468501,34887794776707664004217072038155414,233962301564954213651421275947709502615,305741587804222453913786439643521488078,341258444614200906683808091031364788934652587824747728,2931567749430452586125570872530,24015403004543931401038843735184595,5492263877363797816890018819641349366986621770950736351963332142631247124070233464978726462590061694920768127211490238167170203632302310796726209815736777544917,33385888809055385189680695459812517473825872031004686150303462634906845135982852647121893242035738233443368856111298451182973,3049085545949190580234953248023801542809050,2482843722555726864727908406820889285629404,2562385147831236210405366143293018694928137605040349769268980541916128839842280807755447679874122728035677819348149442026,36348613544294680244259755021211115,337644682622688423272967090107370575340,45191318289781158529746954191279598,6344158341141041888887863503897369767205009504401426321247536941554763934324918739460540064774253067196563553751078165251936671196704330443781150192,37322139518890043049210806425490930,36997412993724048717548217946084852,36348613544294532688325962169226742,2853011777545171869053897302618575758235127,40242836246231619437187652528805369,36348613611995264138558121526695418,2931567749430542671314674816507,2765985240045063563448456260643141984327164,36348613611995264138558122063566333,2931567750906282192812317611518,334986226591469448026535107444248155647]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 6364736558659042152001841163075220868703370706833991485019460735861668678446241017159725154386003996245734270124755011807218442405666041088664224405510479386653369084490219070463953967684062363577910290485053258531410166888450302304146744155336325495205848596276180023167413835839734077239370270619432195837226619347231751146473957859424452346172978846958163388267655266791898188786116427027225590704761406397080617772726928827846311586577344188189273878760476907213366414948576059563579823522671925630204795973008374134551803520595295623141259211179170001100998078321175992850976562888328204761663219170380821166977429879051434700896880764051807585068378472936251059237805333451688189327841484494816895163680896145748806742840669292517440808232860683756545615865274191217658774232429444705742341565554866096112088011613594136475141548392748014432103766983616570058544469345956619358797503916755099111949622513025768148486489134582031378982830570004820455751199103033014977866170747753038831543786116430859837408354195073715205897999403130082743516802347470536361455557184944037131217220337547189421032608172002855106856688485918198373786387830077421058346573628339603089070377888609165930988110438530464484767166577118490049166795987704221187945028383404414185365832278551977076457733431917308701983035587679328745118441799062554683359974007116269523288863438850590784998502062016335197700957188986553177204286992428160334548455066554083128543742914741529025102496008506261858112713753580693350488548921483249789545131115842407287276563892916497843546259163256081482196940332495312909865504248269584215195340062841817795670717897697944514874488831266555321374278883588090955581325557724101329062650449170683242243498770331768736888020387955292547580659070256195379647560292639377954319639335512859678768716773242391386166876536981089084686115485301705012928341098741795628933762856708980160796922941324032045294893307078221918544235329182240392622439278062188004330259983663176579017783831582223976164811385158746638066772458356839026030972722935506640986398528679286561987338160854402429152352337451190982668215436960285715948630066576574750976143989047238796849581808994360214116596845301031400490376154236912317665351220430543369163297322034448513792662353717452704539418121239692856164347924595484129632203261347223056782595971595646723287316433727433998590475445960774864152085880707496576847014129514524856546280449167123451983722494649860866253112031998077077741456962323491153724446644849755812744731268519467595785965402446728193175581624574588820917889135339513938140451237559268838638748959408110935417041858058392759124721463435172255758612493186372913969301939500145078039643741921203107892162667386032993544822157074955578686472989048911002239724028810587437959582893597334151687848017465678018823999740107214190336779749021096538791109295413681664951320880)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [19716909082650777410785156040633175941419562137655732549763168759622351925641710267874134175361569070311411749242613826986962974947776001,200727545178486508242608070025156171268,334986226591506929154738201590283113989,334986226591503298392206174830169167366,1687921509249808483641026407172188303300105,40242806545342526317202417183528459,312791155741088583961929299979234823923754706985890207420891442404026161420876484089502673481881997783289565332739603,334985658634503496390561780943600490004,204715715527663444600999124053932512789,88431287059663199562113333663126607758584455468566,5476929649892202222477537252887,94535326080623628297180366767395363777651038651984648844160935025145748211190009448181993585505531555665114095241604059710504977876660622873,44867176101329992963947236874851866,99064256027,5358087406120805716087221327389,19148842992262549350840910433326622,446096283949101959950210594,36429713539850698912568583945590309,11539962343646423227273991557725509066884102574362998705428216724420107838534902973507707197074027013303397916407032754723586392218244646,426753470835267893154911785,94535326080630398254160250887556346250958440106956566965736615136401888376352396792822106324820523376482218859417740827171386405793376081450,19148843016445345784024781799429677,86177519150,196739779833637423912077283177338770991,20528264743312024857154649294214705,28559851264039846780347651235780147,34239015205649089571513020943799861,289791500535351403996074101564446774839,3971604240612295381216374363709,34238985495088146722386423364818494,615378959296248039395661377,2765985240045132897769147393483157471630914,3836087548218650282393803440915119821295818308,25962128096455789640779783964759622,285803329829580036330057194135986017864,269415772397458143863466829732639541073837354066744906,24015403000916416018380015402784332,334986226591504509679803576414528869965,334986226631124635565997741180838483536,40242836260739172444772137492321873,186104251986539796595883853344057595475,200727545634048443732645679314963469909,22124680549787531966599505094049096421189523033,25962752096817538850997489246410331,206045106109543777319787973784808134237,1552866987464057731682191038986043672266530438353053181125781446456481253856704678951569598431274462781536350588807579869751032256096,24015403000916416018380011912566369,3169205089899388377286107469411,13311989516201943984362558549896054000489342479098235695425324827301781787072877639554236550615681600103238508079729247248352535570161352565445465705,1552866987464057731682191038986043672266530438353053181125781446456481254057571934483943382874019724324181678321934593321858486081130,24016086405474498940258565040117356,183032921968220390457774383868034097515472595634617523317246015567984715162185797870917233,372203474579310141894088338353777874547,289791500574969112473224769864224839284,24015403015424706445376282910922357,11539956796951126440583158500599751678995612795171550401424051143471977015948285745766965133477484078538902164446513716258723610312676983,1552866987464057731682191038986043672266530438353053181125781446456481254057571934483942892235841303235853758660592090131301587326584,4437078158896686718790319642237,24014927634359181999515119844038275,305742967166545125882749791263095395973,16415090826825700055800632573809323406120720006,25962752021862366931282223063635593,212690516020836410021160769758677702282,1377018814961397298710094143134070100016189727008233099,196739779833647096794409754901029820045,40242766921589124199874298682840719,24014927625896258540359344638301841,244591987919674398055338741975812839060,25963197680277837977869680838186646,269408099157033899893044085076450046244453651451057816,1552866987464057731682191038986043672266530438353053181125781446456481254057571934483943338272529327262935392832646408795877124707995,305741506674584039602324779197553579677,265862232476086909831791068532863112864,1552866987464057731682191038986043672266530438353053181125781446456481254057571934483942892235841303235853758660592090131301587326625,1552866987464057731682191038986043672266554891737680253465328122345659914844369966991509831518902131200033337056857812048854995015331,5427436234807343818367428925092,315466322470337021229919845715111313118211993222407149807043858787992536596426575973982070134256398646121066192733040750018795173,350936555684355638941192705867319154343,334986226631124637632339366196803278504,36348613611995264102518327780742825,337644682622688419878622027969315346099,24502874167286566609022247913330357,334985658654325046490110490913550374582,289791906767859638938543304787067803320,24014897915335315691232747059418810,40242836246230733993472114470327995,24014917721167018437698118224189116,212690516020836410021178788556307437245,212690516010915964745421141548668556990,334986226631124637631780853866942961344,60854784436397336552745274175149470662315621810984083760779988517865485705711519035397246900945343602700454327368697154529724635863977048572413633849389002155726532,22124680539817591831485038769703506774580434629,37321971167507476194809173950994119,303082807254493345260005092149665470156,3039017943512814492721381487449947515953019438296965305306013151632992667152242806792720434969526659246735827847820063900472650602190,334986226631124637632033121417578682067,353583896776796470836774495817057769174,289791500574969112473224703885473126104,774434135626315931981626757032701446729466961696437261124578146399331602986392176396587180554863543156595836698318499642667959351142026504672985,1552866987464057731682191038986043672266530438353053181125781446456481253856704678951569598485722300675094346370205612448455740987099,359053624936848659371366110,339710811823014592576067297,233962301564917944991317048532981880547,4912455596463262281318677255908,4408294028358784260286864386332123542718418992029651251484725743739236133846339675252338298708180269454405407329673647847,167502038204720104756529083238304880361,64786859554665123525512271331287848956255987374024750046617238679024040045534411149530721728383505727967123838702,1780225902381964550167621717699904796566552870978196153796094433878466077248575950672224986248775261255624610049120110900331398928115,162184233775764140360870569237741704949,25962752021862366931282220647487223,29856964820279730161315023364265721,29856964820279139865504664390113018,168167544767308587315906208762735892222,196739779833645886687998519554443843328,12721086361305560937940508991373669763207417350988211659782401609371494433241035407133026584569156593105376265390873009131859636870289154,1552866987464057731682191038986043672266530438353053181125781446456481253856876324439919499806419361639163300831071356587698659891037,1408687486448463317769548743508661413032260230236150827613107187231162546709535790343212168084333087854105454560278158342884333557655,1408687486448463317769548743508664147496188224160337719325857970934618338564741223084393142977653458467689017828189925381039892567988,24015492194255199235868844431808437,11539967888985811499168143306822969977054547398908854924390586792563559064585868395558743927305634245708931484396746430278078620923697138,774434135626315927919850948421138514735683498743979737300227264087400388486123959097477947312637256574657525880085172595264299091399576438020095]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 1545251538120705834118697430801682447771786047137518264400638663787547627281809922891208364985542285092964264116461853377932598929335982104674577018128474090280750827345306131411219232562866097246578287932854063546316047612932888979491312524003463847746825161355945538428869248499761376236641645104528078098730364728640823491783834094956999686035353111305056738374968175587802612393808872807938938025146613152533494793220138102599946750522713157068025209993135737917421200726542457011137178251434766894534468568788988890192676415644606127560551753805127984028294679522408758839759155039636614906347790434828239566699867928543309607088832395887602348057065376604080530431461856529890739631724513372853096534050384194892790123010412780151187295166835917674783589365871116458816984121205261466508294899868750621709607499098516426814375300003190546888771494901538457193656163313276618612997399967133440693440496141545318222097883813546051566862492441984460392250097835706682717527174265828294016580147559780765124639034792036842772179954303299364812140340367880872518907579325493945415750561607938655014411508782974823978792851918097735799527728828039001274578161395999682142619908297998572031363022707850121813470925991211853877532345414675545700157462394314888132102761985745738629354825543729172512459899652041573897138840667342675801841889100330071936100390432924864387108019219616011570814923190440905898214240487631436586526879482161805633117363933732828943843977832307456990384890248057744482253326014969425953026939743758430383891990660816802533418122831820943625262406762199982673419691705392367260806540418971889358917447045240910650945622126984374840429448742575844079630733365771435050376664818080956969999730102671494622435176154616253277127805134667730624000974198210042961452645378231594030231077254486287079702844822412034773386655211890749498650669909869258204610441813478281386929326951062161489482808988963528318427495753502871770343071165313849342814210674172845636133473273444811755048386064241835891521019492601524122861791272785470869187039225480494933423935715809305395307322920252163244195112005005754562127792228007581323045202864179630467447416901614256506050129121961786996542503776643721304308353973451273286651590758203739122219611997634348570902920030046727345682486695225252866179581578101144337090625770746147480374447398913893758028870322375273748336069968969438218278153915646202579222597568772098271545737976571454060700024512938098675174215120651452388996114061158592779525063548497726965848309922675703291958355941056535072263087566173472459361078380333285437836167128560112366022710603597966112066176171615534227452962277483969443321468471413703103178889464164358547328235536446864585968477023824962260236063047909673227720098235160897246726631942080916085384600866937431976782416122329754153275662556353712514424457408313547833586198294930065837529720690420379178902056905031876729160408389151989434310212416498506217147257865068283207241024292181711829968133846922774650891712788721784016048318022938072403251910063946579447403505481576514428664784401970028302775448219964026257999802390544029910931503738993555270798431240327645430479179207173961387272994040913496829800981546232375841850293326725762)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [40891843652660117082052339804411994,189558958430671109824486210813726034212222953900519187149143242975644684259639913072121813444984466371155621133520544471271446620,1552866987464057731682191038986043672266530438353053181125781446456481253856704678951569553829784065720290073562000132646173893826660,206045106109574001498440136028421134442,200727545336963393126781705927613782127,233962301564954213651421278132505647417,312388539099347892856093180699561630010,204715715834672573900997489475398572347,29857420400348812579478538015906108,13070007970606138236865124198943010155658872549020031621443,334985658654325046490164494525854914884,334986226591490000208712833665045633349,334986226591490000208748862462601468230,12721086361305560937940508991373669763207417350988211659782401609371494433239629287292464192503969586316399991770168348479679370975353159,110166583430809121037469062242034236860126262912235414883440185067834169053277423167209331170993654902324009504732305458179244552645733620041,35537218121318102841946314344470859,233962301555033768375663628940072196428,11539956796951126380061677133446387025232521415511835013416737125007536076189487221493681045004237714321929354862514961174538911414851917,40242836246230734389795478748698959,24014927624687332720740317417150801,110356576607101798486824804139141376371162039458132,904041075565377933208449875214025093337189220350171479,116933333969600480352173641170382078465030152788312,233962301564917944991317063940371913050,24895634993256976324373555641939228227175761710785886810326850728769666557009976139056869313181099207009945700811883509829587528616876379,4912451970867007538901256018271,30994037522090575153807239197202785,4912447133983083493446827645283,289792231296310772607553017854593472868,212690516010915964745421159140854602105,354244615838900884223001227105633671546,334985658634503496242735626774791330171,25962762000337853134059480454011319,35537218121317955232211248051067321,312791155741088583962963967591606568368135753262375493009251419115976378761224711714957761403271749178464763914590650,112939394021406580939312738520027667952909764723083257587479320038605013898450648044744487487472671275469564064793300379605640018920335824047886540315105,373681555305881471142335058705064786060267857700532364688084553028807063206580370080172134439146055688357199969721364991153641959,13493352505869643259149165537254674580958161296718487098831484946000923676861520700667104575997142760946489160911432497387122340294400497,25077583125955667173581693295077130891625698652245497144768354980463883262819447576858824792645536823602194119237812122098570110164900338,1682912857649953325001312008315979240176149815966826430400558343651431258752520295592643888337239667619820783231082210308794615887881866622114293,62091985750016816165697647107704479005576306656496143262216877944017159468446650248775243810128393385179957230882807655661143666842226475350882860448339112220531199]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 804364856580607844056450598165114352302962888019059431820515144432021064478909308703929342785466007543450389676760914708275868521645146763444311969166588924211068535022490804161351473439761364155853649499422445971387987802497492556105803555705221864555563447198751195464898535915730056596637873416055740373231049941178924401880715523005461508336456343324171031054273902211933325859519635648298416629552502575927630767190878747921974734768911424494912441015864790337406403840063747389766945575835975443675670761985552158732786245434752620451075727837863892852412067644381221938033444479818860954868242828491510761896556231876891958389489475362730390860188151686857386667178444871923815345823318907042593787739089531497775085810858765759092226328175470707131294406160557295117653146053826451103075197870423283353038449522840404282839821407512454323673007906569673341631244279377661330691966436085038839883680444895812110200403509145504008389760175800211004053302371261679869471647415540212558764760097005609903264087185276209752857997745739605379472882162586811624425415293606199534063636611273678244832822075146137616654616350600321745924877745909923911890061937427427945892509955808775293497100297584243991586539239627254796747206193613619701719252533316877583527128886620663475872049588052101828725850699369233655834364291311936189443344829629240178270968772661190237395045983016355494709239738462269778598951832021169075892001465771962432798819883523434155917097971377462483160050099443856981202461474508955750181983681072535990612096734325035309844259436868528820168451870578532720150005687973413819838012948709802914165473463389941304791580419672751167215397813678672273689479893806405967165838553776916031444461526742683601571111301420202997869062527385895060966425004308576488546613993593103685217269161386035305038528296103139817150989416529298438484349859756068734812119125786002393067430878395812591232800643910335001946053692453893548060069345469882616290918713067317616918622580460922567331661808096495985927373984594659181933878646271088136746777501392719520305580705050685411382531911941196637082417013172991996425836634840680395290461953066517377419941592855812044176635197019946033707594372631731949230157058195611540145622562768605442734244925897071952845841127598766665345683936279224709820719676552785904640151978126015824188022506705265676299691829473274718650487135258773345935408043645971720143606445856094715595136151576400470059844680020999427565662690503315320630977302901883935090949174266832860323931033648282738051499906966481857638867900199002820464428582563098628030070908423631148730725885461485080633155915050126367230041812530262705956103387462246959245087194130427734078090914949530678141412178016082719257166100231978398940831061733339442862708010468961074489796806824945707895869956142217027204752625376638982146035972838673591181314236817332299860016021429042011932754110513397970855680165027701)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [305741587804222453913786512211288922635,5578428951263698047934139661511120680774299294121475926053742573960715266141641808419089955575737789357049035129266215438,3049095516132774056459739129932759820212751,2941395102990340828864211687954,205442420508289365276010807955086510220616362152785109400292321832930864157194540878737753775466201713725084283808111013823824385314425772567,303084186616802718602122595749840820787,24544265226485810233769671935542054745307107253608568678521778467258488802915236936065273206708346132789711887260692005362237,189558958430671109824486210813726034212222953900519187149143242975644684308679770379830267801487312709996345837307634197729483397,233962301564954213651421278147269630603,36997412994931793837440328041503475,2744234417979515155211373306034811603393268,20898022009631138547406325711192963795640560888759913598360723944148680345463488438225488907741413139365906639983168022618923622218177271,4536115777825355249546074102549,27422946905149826026989546490665750,315466322470337021229919845715111379867806865750847224651472176586496117930942899619381130979306643090487496837750228967584013079,484814970777868088527395608,23853123972658047252902510973786905,4437086614293694133112160033562,24016086405474351366305971874011933,3169281252668745956693143198495,1552866987464057731682191038986043672266530438353053181125781446456481254057571934483943382874019724324181678322229777269029534276384,1552866987464057731682191038986043672266530438353053181125781446456481254057571934483943382874019724324181675904082954092600136669985,1552866987464057731682191038986043672266530438353053181125781446456481252048850327324429919800840903107130806671306919150877545700130,5387812481848380719962680138531,5437327665273008792122359421733,5546266388730122256313482353446,5159845313771883211573554453287,5189555874714732338171133434664,5189558292861519477007419120426,5556114288125048972284382124844,5437269626206829298261298420525,5159816296010221388152397011758,40891843652658051298917663467379503,11539956796951952911884796250922405548212700208368721553405000818186179494218769086444588527164863183529893880533613146431095299765279536,305742966998171982208312261200453180209,2931508511032147689380639906610,29856964820279730161315023095765811,1552866987464057731682191038986043672266530438353053181125781446456481253454970167886822029589342741848333664908826876564940949396276,20445896999212123640973902074780469,20447105434236783802763886139939638,35374988619123491063346348387081015,2003795266946496588842850655980383863053112,11539956796951126501120650240160566867389042804197344829609483710947071976610922035607267347954767797415189079751868234640931186236562233,1377018814961397311337922372282001047773227418799971130,13448069266456191532894172636967069929214631703153737168388694466288350714511404195215982808959186389443848816495641723071685943856569147,14274088619335996136739946431877354068587584316,205433698443597817993324219765134184591815163081900213710608250600908279999201071424881039752658298765332314793950219737010218269431610579773,110356576607101797108096330946540970069349691235134,110356576607101798487359603907814437536325272083263,538121829633640656773298846764686986215870323615107688404284324166327834035449351844340796734462564214300185314040642,43893452080509369971880380652952387,44867007741484650152229848714681156,44867176101329992963947234995575621,43812263020971992040116267060927302,45110337235605698947248891143232327,44217911213045025448595212086647624,45516044799233774060102301738179401,1624989044426103925782985592307004686845775464343862166925808012697883223835903234191207469431389246392173205369489131920715259854678175852370762,81841109355744686974436324450085346753148806917277612672640465335359755337664785599242569241177335979002763780939122216768672791547770010207225974463307,4166959480264519782893626990033637983592558470545625407994223543792331022441218787562045749782244369728972463309962751912518897331803772145099767266410987222161884549585740,24544265228948736638157411530233221408651759376330630065572279225573327780774178809413722145830009154159499526761794068650917,20898022009631138547406325711413153094955314464933497185010840280002316368809200629440205417227749903198925294603004542726658210345884582,2901984522646476960621228546986305709513650,206045106198705684326987515821158079411,24544265228948736638157411529966223029161645616031252352301085211247989715479597213170341944852231688436919458008923807783866,24544265228948736638157411529565676568078921352361228144834885406910690908604011163900148943183951864103987339250957157505982,24577643051377648309744684742209568393496537683981705573073414887461631051740692863695220601471319291852802978209873125717499508783422399,13493352505869643259149165537254674580958161296718487098831484946000923676861922606823657673467354387731172664700888623684346555177999304,25962752096817538832985289760185301,24544265228948736638157411531034216547122100657228763205385861268549341976657923598143862748763341551327239733020404851252182,905524302639623228319371120420099631480094700195957308894756906470746043831112506296014525744379592701816917439793479721087858586513948589267956,273677927437393006988799270671405905514695562520333583189589371637693038030198498101797072835935009689586886961478387781900258347633048861911756597343843997859553844223]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 4493916343404940812040346345634559037956558055649353984063302826010490795543874409095701736057734573461390114555229986707327207797450671826521088126194325148033107639625525250192922084950284975304485295991331594160458420789977935909594677327964730982514181063280918335140008186938920674809984886837258794683259372130865324358387206836051705469973771879136595565583665571389185797737418250551513643907490182404002746235872735273022658909871087628013535836286379543904313033084345805541705037885621379084747924104661032352798377107337127882060638199933627455878679794778077450851199006627028359210693892781984541331831156722310968845185541598985349546217517863952763880249120993918021901183592176617546867409196152252963536646485540431765512472034237901040708123299910231567993552726942856113663917087948647889783771973500162586591276589766399397712474697064963546182009598843257981437136025754325685767340206457994266363483132525600215348665030221682419667875140741470632698013791684656783047277541678376094678890143503801980405335188906488341088987325766985865421511511826519225105358835068397014259166100171166744678066104814377765839106474836577313989669598414670499111657114155087537126387377602291647757171663833571735168355996171204248750531218669492921608815672831337750024333912909226846536302411729452683949257925796169535883150377441098500886769344948074035887420989772134706075288384212188632351527889595642958626724571102346407056872322289278205213121589159715309363173054610485157560358541481213386397371243990954677774657409281188963595437798436736628410244993352246344571148954697063512470590076421528924076841384216538847425591227557525642147222068098533293605895031287092850121250064073956755342115299411784373553470785881729257352192321683789478884865503106929909239925945509314544876868671415112790441581123869776652818199861605983154490044773677196566124593344710404685846891319980059929321074883314988054611754388741103518881608685743329608925610521811257511898419896337807068347028226619847280554338104582785239226189930043919793883927367051588974391778066678677458403959145927269184677672493325233386225190949914921205002942381348514716115456388461914456484970820524673829443075947543620944655074923159868473235984085602626695455221721194195498808979119122888567957430032799081963624102935674232013116736637416283545305534520169706097065447852162273778142757757619817110475254524681249362354510594275812197903672551604604191316358214744440545777801865802983381510188087206575597886993759748744454103866698241548683680290796667545025815651332096010534543122621998178364899384643973962580777707135292001827173442339513093318566015895378275404888419257619687189449431428799188985216237285056577078587162244597099832600995229335390845423866779913060794914254692592553773003821902132696605862237354134846315459631671863319421689405623854841538670244291586519170132702156796075147008613130064720591964876238997186000463725458279805990423394843514965364636265813103938561426814021419653459791572857081893323986405737462365125530119676447921917896678413800870138326627084413077017307646284)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [2996126126580656327900074649605185127939321454145657732523789722523277698804200581530779088955000640641773711714387336452,3169280043742926342063968492806,2373971973440353332822661843203198518172936,3179071127019234747127374650634,2817205722073709755585030199392341734009346398973758823549852619317161287411834284178022801357796598157452292072748399224504742681884,2562385147830997679825968989005435071061605397930247514068477088270873188270157884493141023794572815826398756779937864989,289786876145961771415217476801295686942,20991059131031532993143295297264235762037852813709281851518417700052164491356864470478981576544644390382819022653422789827871,112943165099752900027556945799629107339043591387598675387992531218627353404301978700512031048956820812982239943289456570723536737403800206409802037959968,2556573416901076903964995553901064514212935127221467648808905148643013750061572746003220718905529269022870421121038412500297807142184,10385623761770341198625959405952298,312791155741088583961929299979234823923763753684614080509363391255044488247500982908847414042369956402569175646707100,212690516020814649356227553649929002399,82955771296,4650379954429431947300285125758527961644214264450236044172006686083072406537906410815043405098022872080170370340768292257,20991059131031532993134337958867067322199623204113367269257552140102968095773882631524771317013561878994527964691654259088803,20991059131031532993161218177049785716479369710682595846933850937311937327953209533757316735863888807986853433009984470359460,20991079307324637737416461936871805056610833388303012966986159783529696695796908917569313966828758613836198272453576971361701,20991079307324637737416461935336515483689954293276374104358743383495854224709792153510471674073897773207530568993491067706790,2562385147831254580792563406828508413570207645246047694287980472370074230887877533431906731460482204165653507885330701735,2562387610757402089953988192015111281472404935798050444797968932580864446287331770286309488643193087453530500331607268776,2562385147831254558394295265406711134560844589893223421570741201478121499883833903478707453951424754548040846096136773033,20991059131033637342366066815146320834385390664674065903516099755496746264513116579054531512858492961002219960369955712638378,2562385147830997679825968788756650453476285173396962560672966344267324217333960701957990290461473523891347192127242214827,20991059131031532993134336318295524545195623044587008074405931118063225893217264514075126409059923746601295512680336361364908,2551028077347551081130421007738314272219506225379956805370177159325186262182607199593202057018787500327791263954638800417685187435949,20898022009631138547406325711413153101244060820699815748963407701130819314296626834001506836257163518221628262523562088982455317770116526,20991059131031532993156735406355594959177726066993896140356567098656649107446527921595254285969807854878981756812587895463343,20991059131033036115464875073268438350348612434868698533931958203570102995467786216094457265143328121665401007570661639560625,20991059131032735502014281116440879672955770906204841290329776125955371457800584503407080950972397467173504420497914759060914,2562385147830997679816124825429891677583472671994051694073531159136988903007360435658723318973119919227846723544601959859,2562385147830997679816124825438041313883508315885280507515836052506708625925907746692524168023231442143381446613859933620,20898022009631138547406325711413139662775607753874552404309724290465150584423643426104297436322557735470401181557889803717495688127421877,20898022009631138547406325711413153102884498864287074692242784371469035338311503907171416163576491473029093011923094031400090200537406902,2562385147831181170918893787117703182842019733916387979235163109496918348845104344189536930505336400524934037690504027575,2562385147831181184357362240184528446186673417327053647965036092904815558245038949972288157586302072810198997320146722232,20991059131031532993116417265931695689687306415974065877143825277933303009969671777130512364817588245703285566240253632683449,20991059131031833661662494323843077740530075201185125405061575805503943139187252618630946983132024907934247200116415033089466,771042663122008701427304889316129481796756069018819105790305490633777850075374788548856659194149115790154484798773691984951863690623330555981887161805938107,20898022009631138547406325711284717180389054859636868722105867502784427698918080164242111188570823791968137862671172992425923162090347964,20898022009631138547406325711413137423030865576070341846867441008143780963179815951509801395210616460663264400446224748052877231056330173,311404794618266024688047603155505490934691488016550152717835473133954232159107768001397376787628163534725948982161249137498103230,20898022010985146566610829025688804528258417254645468866746266023903513434101656096609996403646763181236718666217328954657696060350242239,20716312328557236784421340414204769333153501116320102180087275543140159152110425072008011255828897494001473661099904608304113055195831744,343897017596244323823732144375931986085957744879850203830401259525267500271889648689800833478960071438089029655546444374608027073,20716312328557236784421340414241476511374425736334249996687152702816281371587880575733444828810454013375229750629072368520964878010260930,34135732062326946061464592302355571513292253262533812617355792836134826865076344355306617275833000828619284401923552555616209290816996624602700333298476402100793534794543766979,171958921685603432344915593461423953855720573662026453536297833940719230854578306545650886216704174975293581635281876460805135812,171958756401421400545194630470916561453878003384631255075633411531882799372430291340731841190726994468110965109823335087462260165,20898022010985146566610829025798892463466378730790047213000142867399964577596610663719309995256663434096430686404221787624616976072154566,1402518433900711354776476381295887188890807609785435331234135014367174504031418355376649143140827509338672435392460511764661013228049495069138375,2218307714053053297981010498251229122297321770664116313319175594809562012480102431927213200384635294263285469019609519283905287527880,20898022009631138537319412125136166425908096301639692010875185010178394344662471689992769162839312185513261475172165579368289170658270665,20898022009631138547406325711413150861499318642895605191521127132686541192651129599351971936268062554429757082362616708104962046163000778,22533420232005959865664700052841945225719767437221596937094648609828938980292231762021535085998830999492789233006883860533985910462717387,2750661649414790022664147863922514244006305261379560881680595454922870621821958298659711894076582227388709565784251362022414784503244,20898022009631138547406325711413153102611092523689198201696215260699452501912920501771521946403309421525562484804826133160525620660248013,1405491843901168859126580223246469795390173067493647608014773064997958398704944867628717527093314996930496817923155841518720266557689846342720974,20716312328557236784421340414259797620903848566175658507838873315440221848324544639846014424390812919080766660667201416227485729039687119,2765985240045063563446242651354296838135248,24941062413525451785301019720299250355035874469766716943791705778091300029489523771217615236798543629011277908810028161432094619868437974,9809162813379557668365207738423880430771185112591521816023,24015403004543193477223899436588505,24397081257588042056772529879214798024216998688727751496978852305055033812620812971497737110131727027881472543270930526889039521550278109,198362920462170889377805858435913658062228450237287862173560548425034573222156156517481350613904528589760764013404216994845848008630605028839,11539956796951374457588558508772655257137471161512794982999029434834053162316833457117634667374054198084902064860742367025494821311716840,116933333969616434252208668891460359412122296524265,43246662847419894103605071604456939,37403942388724213395600376214953452,2341268975356205881830385299460412090523117,2750661649414790022664147955669182765776864099780672532210433258724135752320615103006215541149349792813987853310295477466867024633331,36997412993723310739679069849525749,29856974723800044570458016686972406,774394205930668363684555459938099143858611125527007482179482205310872433480801330039857602221543383193367842498542369036989910469176271992824421910646463992,33385888809055385189680695459645643486644550930822098207994799039837242086775641020870298975200628901899547625016063644769785,104211139471815155203608649657333102700195162939295429916937433983971282397099043121499893607044630644484418344933757996576128150215009082874,893389525292469804149571884196654545652096674585920225200529661916869030210735947285639473141041259945474823006676759838244953619602735391991843050448068091,1673820698309403215981077385318589937794432026462421161110000745058114277770809879135647783941773580618300522891590922628608947169785364332256764,1379979449092618591925011379756969116824384764916112894,334986226591506929302600382357087985151]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 11127369733479949753426787235158095908123093922333164846645409690518183067691396328528740459614100929445821812608083841096171484411492576329835718146613486409623284094996800326305326273570088771924562770683266798612119284786921910440417178610033824193760946964409656999882446859592412020722750446533289931414865759817610069022946937496918359615055420624465500945571220727063401654145098552810194389861525932311590826878268743336968358250907290726372317834605825785610263419719502024209428144965821503696659227316567841354388563332145175616059292568083513647326306006997994667155023578502667942354672515978298662647034402804380375704270393271597170229280872186834571677353446217888688721535824308591727234747242806942581256324553854942301781720324099360647164920670433632590385403800165941660708107240585807295612444611923515937163684364776796299499669676039912335630365767496743150614000144163881968400944457147998396358150127113209979560774560443197047971185738019943952249226174730594599032208712836194798396958667302830016053767431504603556042885922731807577541869914278162681120298049989153942105263810823847279242977388464440829089352462035194240472313452123818457179228964823308784877307061170255319245760133242477710394095072433872059536443968447394407596950840496172945567943440778662126079437386713164346641150137073820820114481500004197634179191746324975028004972829638922370178850627094128137543859803658808436783319298728644482504776364304735919548055667329119022024396039422658603829094176930001497902627289078518361860165193554158753956993423484898923126276466395325737826015851703158669796005011433624682308350321638017443518998977617843628407289135616748117176273369059583185894033220749911788069107606471213899967500283221006053872645545912187405818422417056555892819371971509243609297576944935841438628097299821607942689892611397770339937500540525712406140588717339462508804916008902422576632392087246404234845698144906218896748063156727562539063214754886657846028793710953419703809799819614548331334951572717302791388798841459465824479145671357531659318168589885736873084002333688769342630221175297266815619969822737434834016983864363570338441920924983066135025423052544445291987823652166224772991908816206349294000722685930753433529782459976321938217858218781288396502761423520263364280468219634677204372157481003277689387061245885150934065854044102805436502812671831757088236279867230737489356605385319388455947912145945054231281293373415442729717335226349586490609882442198412571102728641283733180114938499830404430381314675961736513295495051324879597100539280324540338413638558889825773391839048488744196911306141070919059116740756538398345170708255640574524592445490988003509579573117302783227764633058633613541420466121640804273327147399270010124899724202011707841175835962287196698789654234739678082581312226894822592851115365923918861571920300024726431584046764692350320766414571372912332068473874889579121200313564309894670949474250743155067333959552993633424054705080874717574543706322191748933268740439107968769774500186321097099504669246333381249316)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [334986226591489999765774803113902611968,34238985495091836323404952289517059,2528846719794584568410808156030853716709537086539908112951479658941851793280826147275387936483373775592354550133909181343276912975370,334986226591504511303081021705903939100,335773961831573458039415958675704170810677935448822160860622885255439800969393483888553941284075079751526870669025567684593557349,40242766921588976751985115715248033,25962742118342052648240021454495651,116933333969617100732574493059120497116948065427364,42269215117469833962630544577699749,94535416946571768049121794245033821620312949885396419878589842193689594413574179391545156500166681557330688511270190592664879881172386160550,112770392289120221946717486819022244096743643602749287394812262569522490653922417066589092481851731109326699102714095910927691691247829884843,156867321842132405853503949265734344621,171958756401410318279958326677265057984116034205556213335945159734659001431626396425603402979088478191349870147514335028962238382,1408686132440444113266234412833432973371768999519365267880717705300812203298142597496199720710629493984143803015407029803825395507119,1408686132440444113266234633022738576871700939421515870564474687439781036436538373514128236461008349705766343409473393335520947445680,1408686132440444113266234633009300108418634114158171216881064021771051163453130476304728301855225598478685377737188128375891304751025,1408686132440444113266234633022740217309744526680459149941145025655805051313611543423455555788963157170515742941415810970403714736050,93707150309368201798451919293329466692534334756486571200707619776418346145837382748887049552168697977652953050744060861015428936402784061952343956103091,1408686132440444113266234504586817721865739876474489013024276341048165657889868614118480550121282096215366491020376836803365267677108,1408686132440444113266234633022732288125345173102951917997053558936835549010333812212709207047393327002798422851927137538413523214261,1408686132440444113266234633007060363676456309947613774597781700401429919625655881808687189913950791341904266072132463757434233659318,20991079307324637737416459749020333919746153055127185994504607898128255155671663900251102104675760116584469894246441861357495,1408687486448463317769548908674165591228134885074633653422797460133900841465800982003695626060671364796170037176339068576263527571384,1408687486448463317769549018762100799189611029652979907299640956585044336420368091317287235960924224508190224069172035497179249483705,170452313449219585524500724738262480304537885155322059123098910464543233476768213230385905274475419218931177766130385846492903369210654203834,1408686132440434026352648356036063240907181879297777782341783735014811402281394364776454818609675641338978992012963779169373835599803,1408686132440444113266234633020498832129523135210958428283906243161659390939303723979228247360044557834586182464092515842249340329916,1408686132440444113266234633022739943903403928803968603372034256072968652730206143529238382606911653639988624673517571405823837577149,204317183291600502429929900774664329575918764647416747809098383861258223738065944267154880843829814106838760006951972939310693999222643072962,206922173279475956864632984028397438427924767554353322354265948338224661197920809550054009975153647964623093495224982250829835052322893438916,41070664446242025152510152938829485202929484124772624242075021797164839446790763197183324108054162841188164961244775022960582,11330096293705026225103510946061609143865778122,1670718527375270388312792474580057612913718946267526968056334910464581052614407470017112243330601452280132818329872616725105378221525376276996044,20991059131031532993158975423502820546329293831500856359340513099649208719222153901164030254586587104246766245193403502534606,304680891188065929563774928,1710350100767953883437754158161415568284403088062436559435409869284665678574849382995283478844133963158314934494241475496215535194415384796176340,1408686132440353327349268397168243945972636724672929144117429852337994781613417144432054355449214511332314102795519435235399475240918,1408686132440444113266234412833434340403471988901818000688277273933999819591810367511309866856532797918366084279451207874128285638616,334986226631124637189058998297473851354,112124517753819752481434479988185910011925783410162124858498960975006694872263162064455710697435967029196094995823141188913407623329630195517776193495003,51971345130627415153769378501096572118503795458278189867706839564170279336546314881616789536046067738368279940130516353142857516157652469015660416049116,425749259310099783451022180935672608179248181015707720078988009141581617731498288945653272939118049782015961355769408355752813505758954229285464754993864669,1643333277851200350167818181110087466559919368892456927,171958756401410318279738137370020352339355991480990071240061590650236951324033819014744584565697265756187954793829028088703459296,1552866987464057731682191038986043672266530438353053181125781446456481254057792619829600992692626773050086604989518341382823104061409,1552866987464057731682191038986043672266530438353053181125781446456481254057743579972293284238270270203747764264814554293096646025186,109051818116726325119898079640748474372008693588772746816924260985256560664947836105480820152487791696814109490551491689342374713093862415177055838773222,1539629476922548058284073059657101785810333981304613548921377846563975171675301771538874362055894255082350872660506455157258806647034755802046440,315466322470337021680840021607687359622587140334399933907603225976893533106742766153565263801311464235517704527625819949715529705,20991059131031532993158975424237114981774660295537865261066165398974724553338400867674163678107335450023772968492136369594347,11630828275539237400071892924380175841148798493968639201134101030169446006496582524529344377748776918415190079812192345730830558363230189,2817205722073709755585030199392343647620107002055343109227345848123561208900415508606145777194119531010771309019423659639773159596014,11888392913366783306189691374039554493923366162007338234679292963927105550212227705955675584103405352371728530529146248635451579392517857854942715889,366307179854536434419605490,20716312328557236784421340414259797620903848566175658507838868791869983807899956424236597999435588938620197921691245363440323898346938355,11539962343646423257538422496418795539901421798818611794277585528333785684839255067485746070815619139661960440705320393208655787235319798,25151990502771689855203334876340215,904041075565377921906117698301859367216473538402983928,291120890849841525408581173294466277369,334986226591490000060922708293792309242,6344158341141041888886509661273279950198230853863578744982135364970789465518511917163328980413470966148163041079781893529941320653119443250568077308,334985658654310536576153805993287622653,12721086361305560937940508991373669763207417350988211659782401609371494428303115615328846066039062033991644823580477532975506211960102911]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 87836849479577189305050308581125218047626994650975233373710469202015494881336995030610776988468680452850042281251314130956424565788025656781573426429804947803591346440182496569443188668309733543808839095236138093582106852800759766608260226990493537815885922809500879590381185589192008770403594903639652200693508322009458719690791444046806384604122399297777406941452882963147524158687835802633937105151618235717112280488202296822734104119068189657665143205474844387270472491950073029453650481632956414366122168118567470464041632496854306311529552544620029053066806408930371097308707625390688286356506360125556312516942470675061983145702358210923514292126595811069550253623853493974117724364453166524621606643119023031241604739086094834843575381698994387084483968717524681998164403153734310249166143934654824580726343107988526738741470457171785705314567331168872111106870506789950123434084548532356078144824622573665012926275800860536663875513762580292795703307400395884387015854857043353498765577397632130681078030057656581852303493084806828832346388622935916612375297470781048348617745258898012378311941790468986523881988552744618093948266307175630726218259691651002166599964268858357166511275704564972498840308725852157706424829150106303530554156107852188501680827955628475730970589078259951892842870095822438710880708633890523770777540188954838335255576181739410672102524571671634010213859428960684764968575608806787326386150145163082259656625118171851495766990487600506517838421412729342427575714579873965223188831703536269571688846628829490930389677172162162761397832856580482620282325489965425002845959905400437946720296216645139299087444749060388966572592788143736212348396741222955914977697988064828217922142993221534662601167410343800937921609431102507922232500372007415092000928768089042596662023249593864938793590474759417512301360258566105719907352358769304382908617286183114116267598393694157427954047941037671940988205543284224901400191218898562186800999766536850916678040185975279183708354384794129665350842405204028558180901082479853665617173375902014652777232404280164241460756097321722708582190769820222454089014113837894882320295099575756348042804001604411309167258498777681266433636980053829801330412460067515292619368097255161209800452152973700190962349895074254862390354379464646800214341519512489386446149167524075944224860588199667604011453105621572011893754414571708913132902419322148366881946396484423520060186661369440020202760449875208958869568311504439092095983313992948373935598777409050892574000751641569653995312712700618936290856030952887153194368929795881237263074034805897728749655264459493832477876217974653496906371432647471115030800911462628617667353203227358771125427648496682794007536391998779887495574905332006591912692639683950430926063472447146423196298676127694971397562506961078015215840592973934392445755683726494006074504217790459179405681383101842372461003135778251305775617385737116976333553981177163862294072447135109973882323711550245796584597071761985096805816821099095182022966496592178341142)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [1552866987464057731682191038986043672266530438353053181125781446456481253454970167886822029545783939696245702376108470653311172845568,1419778842146258635661256725035648828731719200817823059666444132828918021721423970994964442965056656771321703403125792907036446531586,42269215117471162128203851665416195,40891843652658051316932061976862724,45284896249742786430267021140643321706458701433406285117012172915198436234755206009040290101042835249099265390906312895864837,1372133491951551531699563201354615676215302,1780225902381964550167621002085776535948318278533870140289760772066880201096937625529197401112398007677293564494616254116948296704014,11689247306395400264820531288812080553396980233703187896775950806550652851562679257609646905616375989805721142282473499287271116070778926668988915729,232140616978426982589833234,44136959851301934857934280207081494,365738052524414811041499256127209287066863585317262540437605656195558440416491307823625365547472141981703255785316381,388067844607599759564316702,379096925802211188416647976732635534160181931246718008756567524349932110193558976239422645021131509412979193710692005260503916576,13732465152881297704364014811889153839608921599601142276129,51971345130625182305191703670300347056197788274620591872931050895986735907161486854065002399868926625225942865532663134553820888838355835669634611257382,1408687486448463317769549037110088086672139535280603790333333764861374505452317373066008011767626723464917070751470206117869225353255,244591987919657472651088113057507156012,12359349148265862711576879661726096599133574075008847093807,304686056654878271126118448,3179079590533133841644843540530,1552866987464057731682191038986043672266530438353053181125781446456481254057743579972293284254603823815952810511056535449820714868789,875470296023511009631199057961418927071713886432060262220806365240,49267170479788046605848193332926883972874208918625153659987432797400597926438877205517158063981339543998117777508220155280887776078229963220761116936056560748175418,87990549381404710765005387815752771066989573938485007232704577,170452313449219585524450290170331095371147535015696864679881141212168986218386585145722779008380668895977573725948632764424685581118700888131,110356576607101797108096329737615150454717026869318,11539956796951126380061677133446387025232521415514819074318697852369229430708714210369219681982932752552701181848877095226689899666186311,348268039251119611297962568813996482632,774433391252568589952131785468706073454594107910321194691470777397088708927687461258662360314759494071296537784919328947792998010792023349633097,1073195599497202961289520832062403725580387811763367921039247977106338784958283707334688831372268566715876234464716144527612659466974840047640651,13711494066379090471004699840563556680366141064061103643018615020174511906430443461004408160325462633825984734519373119563529305945441760904866799694,104211139471815155203608649657333102700195162939295429916937433983971282397110562055233753781155549386344738353352682927368274275488671834192,42269452840646544884311788559409233,2384869653139197765524257545557531678154841,171958756401421400545194630471189967794475879875177816949397417036019168804643622514910782412856483392693980541963899172768817243,784452107747255246597405018668634470130795427715546357177825238693806947728132629760438514795049639074456646260670812873104968934510147965773747414852804703,2416733410593332912086616514657,212690516010896621932289288681827377250,335774127125828860188494623494773286825767921829141387802393674156253566174233596140995335406854598484023567132408306050925699171,187943051382146979771005012165173557838175534827223333608566631654308678816271745641845093217215450400675461301558472434997472382495666315367,774433391252568589952131775378095091656618473128935236465435311302455628118633374629019547026020633168531499889799018912654801056024539160485992,4549891071638355204385110300131858758770991209,11438861121749048071100087804361507164616007660703927148523879367238567644754766836823080573977903939403780193720687629020543130692579925542039560298,110356576607101797107680383093341082296983585300587,13986762781950910508289252801191513875771335479766945532962123934134223622971092140630255822681350067916940035029268310419147428666494491311246254189,51971345130627414881188218163815419658269501703388261646279939510361883293935631833478404094410203017503763392009888780511364331467459700357053651460206,780531672995944629613200492880725198900277694079395211153916116568777388337061217970880527320977121783690460957952698552092562433201857980637295,13765917027480495843105161965212676281340776806976231371437043770693663409902638802073863828351041395181319515256467873590785283576668277,110692908842633240972016369867534720162712322123989466030666852702716496461709658618898087299678677828373051036108432198016526077055833092053226638909558,1624989044426103925782985592307004686845775464343862166925808012742349196348413274781335624232174008157265046476629742744780409158952463074697335,921591829993047712885147511673375922489412435538744578950473457784,508662043514313707856860306824339201387501968382616921114688107251204949726018009174178805775827906011376339512385527096492848906936550529107140284784838930506249773177,62990779947886030830564222981332998597438864850435345458571647300238852850897189583690476359031844653401564368673237387534512699554089946380688905898651258863067258,132938378182530959275584872833445011580,1165254444261573980250573286358040473247871,4179560028158991884237173530752,307071221468006483743758749000073158786,2902012438381806820879504223724781080748164,904041075565377933207963028057686032226135089380335750,330332467688374718072334730655377563783,253903155390880392306702568941386440840,2490029344076893154219695675495613152549726279149842901964754665646388289200192292380045291856072450346497636943359432590656257761418,41070664446242025152456395510134019325725668653455332519327383413756428998251835534087903192485521064653923900431800081686668,3487737932268037732072405955892515407004293673190024369429699269499633026306646672418360207801340678811809395160510119635657858801777067495250337148619771191438,372204042496676520563914927684375879824,24015393153007870083274670648598679,334986226591504507170974276417211867288,171958921685603432344915651702443028537385749172255599219720443337895344845362178017243978619402643496269231944768473437405552797,11539956796952118236402170170912194730179794943413761651291570009406747042756714201706523736626037691952706848554286806361257110138888351,11196291815866810011968004041531986138970038432,334986226631124637632339300220736905384,2750660295324249768259647122193340935102117267333952065170443068517354285084182597422687479107637033715588108554300954991016875761833,233962301564954213651403263748223279276,35339273541604490807566324430217932508003237424806448085807211201796612564,2562385147830997679816398632292504713355371207373688958611713240032228948175356198595561596274188354706920926499332792789,291121297022968533017237208294028419543,2562385147830997679816398632292504713355371207373688958611713240032228948175356198595561596274188354706920926499332792792,212686783750385253642010752775200612827,42512841755890364929399155574841820,425749259310099785684143323131437253114851113255506509526262781481033892981861427450536251729687814209817929287832343280645437011823017796060918031793103326,204715715527662235232439632857025094111,1552866987464057731682191038986043672266530438353053181125781446456481254057571934483943784341881135768956219328409894341811684614625,233962301555014424677034017337763701218,196734181383506071096749467152341541348,204715715834702797046487874998929105382,25962752021862809653139989676859879,290370052970161854091564477485846026588871671232438761,11539956796951126319540195465386001712186667201592129618596712767507951443891465513985630840759441182627827798595918820201001432893202923,40891873363221060489675868712215021,3479275611749555716875708097932225714808005103,1017796326450663813898155357799849828476367701811503603,171958839053607333563840742396530539878138474625522919196939189177944705403297343306198384197309976538061143992888918024086725108,304677791756888929427988981,25962742157029449979516414812234230,51971370110715587899869229145748568269739863343573352907854641361513225543730787497413945610266537147360359370889827778912420342828728150300657572749817,334985658654310536871517881755730977274,2341310183939242557876867318352200762368507,277606859826035884970708345031676065736304372240231612355022275815307329242690163089169157652050264573324222890364558657050646329549552939304962575802352340735332622678852576059903]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 527207950852725544877565613658047424239195258825913715666542957181766793634162246551550791133429206483657508958522097136791654788556660058191121778348908988278689627575608296557779774651048509826685357715839201900147375703741479017630312428145166071703962093666995365768033844130533631074255013539048018410103810840326872370229905445950416431620835172109979609172594445168123809808392293966352111178300633275532319517116521706452164897261262330900419223730207411401470791876111448679984358211350916776156650074533863486277467661710918913426849475197899566819088200448476456951726189769092004296344298605437719637078419038374224012114340904730500277969998043944216330844543003664495694142344700102946615152076848213497778647712282803173050316004647521998739542289672475724625078450636744007388482818260598992363635001446242784527490779718756975965678261578603486205323632624436816929085403087261925535350055427595878481683185862119355435349509362366515234225732398479188454093443084631292490539519136177407124802775270004269115429088411698176579450022727374961835034668009859738087278158005623288527613453987751283361463749025006521461571760375697635658701458221795927646306861199449126809126242460103061671019242436062240160617579074018441109936189226255668780149898211816763024414294434161782981718167938249871120588916945736853319747280563767536997000380175582320456937684233466999079415373844395696564007725861950506887829993171815396694942738846125871359232933043679855711749123589202970380237220518300983390218963313279184867511649441015539728528642906059184220768114932466005701660158027635844220793938488296635892513926053557903491458021170454135523236741953404283158652787678084785287012211796119367806771280601833976303735442694315641025768630392242973749006204251286897401828322642359398051642970593316052075476912696175054647267879871617622499746656245489437689650163369388060138413144373172529692722928588137439084312552189516967489338526957160181574000954221497034299136451002464225464727937224434469562687387396635201300001265779305545739273139013963030447383285191108626426519694835957222750367126849232249406620956802821657768510873621200754533940109891058244758253128400029740167507520456408347877010910238147343603265183796817180913869111770600226438407747884750534247219575144066185929315208372360001732964547051933586650840737389924634035826263228300853971350924392909648289090945125998455682654782881091650408449924135035392619094702946549964572922343604937791827167994598528830239256608578115052018815178226721898925205812160874952075679991141285094524965006770775586330265705356582899078765508910349282017024731293006617965620873736376911290354331467094064251375980750070520675996172854612747807982264766591025660097972069575845855317000942975925713387200472999295159800142301298691869161074414038452077487926044952796302420384716053696563776114508339055849195888312798720379808901095676049955098796750551336516173462928075942063684785396871971048275952873947856210379646078735680313167596815585635537498837477080854539847000660523549960803618217057126226081894590482244633131523808914011137727371000647343336900707280175718031877055993278697083605996510260609925706106465126090132827167282121327929909354937816060125736728287309)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [51971370110715587899869229145748568269740615005664882992556105890782346949028029340580119678406619996366355892277133045125127486080830095444654543708688,6344161390468211363648168847989936455478498718295405220626295394975704916750176498655452022879446682872252406090602674385171826379793814837451137608,94535371519151499325754774331896550289966146920552927562925537272726078461252076622977162713345033085073075830588880676154012450003152380500,20991069220411051460429770467997379132699163881849050646558097203132334680257698043644478609858709515260921341939558041887453,14274088619337862504664399796668290998189957857,289786876145964189709578563828674339554,334986226591503298392764623382986367720,289791500535351403258168309819045749482,24015403000916268444427422236156651,233962301564917945434038917297127465708,4229211504824543257045158216811988124589329830757558641421839569000463270489181497483505012400609439634811288487650994389648985025247866654416269700963932152559,2562386379444708430228243865878172402633829573570234156453478312290546948859694050904675671105918004942097804724506043184,234058243064552855109476456182259705302263878515052004222582040069333836457600365989608077620832027812125524866189820706806730103478904474582197581280836793976181859125,1408686809527151276554983490170698125547493076443828350840966355161737101722173582411922205975849211228024909412802331773040251216753,6154882267792998118155888963003082593794934523380638229417,1425324181617152445156868731391937179604757229193946497556892778620403015166848690575212805123719528896048777977260399728323431867357,430777801119516647411533712615433744385851327239277168247475930042902095655972454979622191502191448261545481227317070188493565669223774220082195309875274751]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 22990839799569741534306623472918390121802817395863687290809097917601910685960228695469196143630762439118047391716007821646098386481936946954100082229226864491449314310124886906364527125227284641992643095613673413673328957689021460002694822896769026526931263431834608085568247759367990865150689087762575433890556486657175480398771214948748143329495270710568900036664924088710523076291922273024956317890709378815330491453083020913766094524454398889975871532788552838856997493224938006883285965722989078483783011137561258475039839368894884686325157931192353878052283254864760926190935955173058780539238790553867611487333429842708711166423251674632859586074372228615975952374027336531232439103419032304858607620774385571243784532826883883956833731871927187772295861541263240751019316604894164428022763479383546362104426863304130615621179327346585577163702304926817016206298491530416632528791295089159041009023078160166049758603175036076209421254251743245141539426798001331111713250641172070835600014595550150922778747973113593452006418330368675434401988927434212837842451942132109879640241897046527317976063139040814053343042437840100801468885722630852535573368649986895892637166421215296978176359986614131249728156068225307415666867163696212793948174153743704178438558302516465461643252747619360622971811680301186983071140867838398031355794146311414581536047145654355198385910890833858034555997102196766032365767522261040421539298864177807592123128237655204972396404891370156006536063735870216339469752661146301560975445618011120586783038165497525481934260534087383664591147699045865064842454587663234950053603682408468373366999201677631858655147281313864867115050377124168739841639186741360191476566144021254242227392779792079511116815616281264056642490819594282047608996668635417133347436590233084136969009987547100103162710496889908966370583585542708156971492009703230970367686513019720570178386072050874594207229042171637989555688923851892880690948192432523455713913776858287892305017548978551195407080482442641520269460289373898214715663231461799773518013280086539880824132968572250239127542249383846031135842171789196396598493669775280386795828499365628914905240932790969798483298129451687579967068983846286843450552036885073710189135528068315259388433504844483619288807557581509187846300267808433414290223618406358085278711895625373370370732158402681939211852411920722505088859537385965937723422060541957645375191983913239677712958120743914319261514723981987921253716855460947157395656088808314648502408185010545126413489583420650059967608232581841520679796324687457191773478270215122308767090313969622272618076833708631528446038853268203281948543646305566875659437662969657683773677766448742320849234231788433773430345760668537813135097375179135526642481280045622443406460)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [20991069220411051460429778123775437888400180611696336015147665465211238000899911471776296378174417671193564450491339781547191,265862394982954168886102676221156926650,20991069220411051570524437214805780829573490268246373533149122680542309034942954740274958824169784035384993461846142525482262,11539962343646423348324343370959820855941725755058887954540631430324676386352313358271682890832253751195023929821977264913067855036130688,171958839053607333563840755836092618307355243932362853721163668590494273526641156732004194518076987412084581589497082727050094079]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 920963562305467817331178980641136009478887326409896922021722275577378820188052019823748166192813358916094855441811763769414620392108780557955743052440778822884517542475227599188123797033159813878213226342210055773471615932332461504832201224697338693426604768991450218916410481262582604446153555797463418452600084810944610804481074071715279685734705856498094714814680824388345573855688786203505822302802066307751068525985024100246295729313369359092665680736734400693915568197318250783418007086509058539391949283352935518188471151712956205936489093696482891391201414318284122464536222105646041449107086858628855823515964561181600835550720502009111986996687038082937477255959318556512776776723543786211612430326925736173288303645269099986883747478362574796690444310811329303213457238317471724808961873019856076630263883616956060219069955415896225665926910888947925751837358208054818200161231892382363231473440814331862262971975417286059807825019097546463624630104843374271784551442028372481361810354146659207934909836459743082852172613608827013856828098805791108812458938154789174965636643504131927457933134881335789893940693632431318186268593453874744853795274285589735223824331763198550252818469400941234968527158752437388130927127003139633606251423468210567384627596826802035658892877483415946636304990369637213997611534295639342763385108199080023181795241828340423845134237942414636565776721314424389629879338891684541051300659501150296771355132249944538700356087555864945044390032661972353663292239537913823065543880250705875835239457649953930561849710893154987796152182745662835937524562751610171148846334606755222522298337165259095325353842719440190028789866274074762742849389386548418856471962210810405701959108864064909006369492571012287297781988899807903854639184045810841475120529620458185843539913655878407322573428004840735071658446296646977687394922140203182364272208208214753854637261080750957228944229510498729250950303735980367776064199356597875738870029684739125779628511973588709112645747056075052112120733322454179755813020605704735797634805392485983522226241378849256653003858271304050245471612418095458792139287064892967811086874999958964317803402621911303274605606268131687480231264144979346925753492429947236296418195458067159991354164755550127944529502269920418381971670167500250167491821904499528834188475913582173693876130284177506298284099890032190549886736058691795729351614916139198676400552037123623861642434498694095371140495113981850469620243060226964682644447238902375743095437472373793229105209840623282377490469556508136616405325654272324942462292610385215057612367350192145343859295471941686273171716211488259726917855617895571664287234167620430126079050991063594618045729424)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [233962301564954213651421275933482198528,233962302485982816232872464770445125121,312791306084559134549346126139124916981148181585208336212606686400358895663286716394656681913998743338975361335666349,35616952703722474211134459941737309343100185606489586494580718456830447258308257231808100819295702419456803599407446449301168,334986226631124635123293915403310081714,5516518345920857878089835914934,80356661767205336419247791762621884832238187176470805066393272,204715715834672573900997509266607875769,40242766921589124326005875112584891,102050766867106107148710146799778123056234725450622634407503549,21238985382534567495888673565284179606641833764218671966398525260741088034377222626050921690874250019038255589644231000565438,162265202058753870170338498061255505155943028569574490397609502696843359521924133158629520778919234499498970867392911924839441914929852032703,334986226631124635565997719190605932224,1408686132440353327342353333590412018693538960145604856323123710306874799718223233387611822309248678431603784303370727769034738214594,171958756401410318279095865916798342125676142595899030312881379696481171218127271673623096323106345380708682950262924636489623236,1408686132440353327342353333590412018693538960145604856323124262473573754618898609547397401804225375846926243203747087104595403581125,1408686132440353327342353333590412018693538960145604856323123710306874799718223233390169539399338617985886537938962644233102230136518,171958756401410318279095865916798342125676142595899030312881312293319677699978421679233817788938475307747812009159070305925310151,1408686132440353327342353333590412018693538960145604856323124262473573754618898609550320851126462912223879595481832072085484572092104,920766471063804897024051071078400575166112355044803557374522207523294691328532552924439216070777285413271206789594527330329966246034823197075145,171958756401410318279095865916798342125676142595899030312881379696481171218127271673578538392840501998510313476997739121079330506,1408686132440353327342353333590412018693538960145604856323124262473573754618898609549955163495805712462455279910775548865385907463883,1408686132440353327342353333590412018693538960145604856323123710306874799718223230394091093646225446668342467098521347728300291761869,1408686132440353327342353333590412018693538960145604856323123710306874799718223224408145762548181148663596098416678073779574859212494,1408686132440353327342353333590412018693538960145604856323123710306874799718223233387611822309248678107035710625520946545623597950671,1408686132440353327342353333590412018693538960145604856323123710306874799718223230394456469055558172397893388306700418483214006462160,1408686132440353327342353333590412018693538960145604856323124262473573754618898609549955118894315315076640923161489222345252560545489,1552866987464057731682191038986043672266530438353053181125781446523884413542613681448370754560426569742166779717431301295813727200978,1408686132440353327342353333590412018693538960145604856323123710306874799718223233387246446899914623149489004501468971983649871341267,112398250862280871218756234262500070210707074590430121749819605410558433932661847408390935143019880781090078423000529154628757053323134215892,920766471063804897024051071078400575166112355044803557374522207523294690776365853969538540712574239299374506056178227905422481032482346428901077,1408686132440353327342353333590412018693538960145604856323124262473573754618898609550320538905138437867438127441104838396888750335702,1408686132440353327342353333590412018693538960145604856323124152045632205969878010594226742472731198974262646392769737019912309810905,516257895982586511956685615347211520548904918013397824916663484334252162270479696473476564600684123938295718286065567858121048246631985725587924110566074074,1774680562993722920448464173717490368541445404383118507139419812973054118166818526017257644416386009392100280834114311950698713032411,1408686132440353327342353333590412018693538960145604856323124262473573754618898609549224412677140260678785363816567626132147606234844,30994037522089836995798518816286429,40891804034951787901631410705540832,25962603507745049890820435007547106,2562385147830997679821593886809515194456899719876157411151238517398439850588714795674868917796876188174797036467804808934,1385352578833162265796670570674462030242058534684439320355819904236783078646787446075969087209,29856974740725743986936139547649771,41979616403328617031126449122228081691573022079356990232675360128528412449034741037243395857211104195311314853784828745197292,2562385147831254580792563406828508413570207645246047694287980472370074230887877533431906731460482204165653507885330704113,1408687486448463335008377741611719753417151751967074243840932533500251430403267282810050896777555067253620468784716598177563857233650,3479275611749555716875708097932232311877773043,2592649582828926664918225203113468447125753930191369294778893673731410723119410870610106018758776273041533598305571940084,212685647935447449738618691502568417013,6344158341140360422091852520827018678846452379499595307204317036981069152629764119778084526164654625305462717320940688149161989259444324914887239415,2562385147830997679827062414119041959438471424510521371355642928982770823552173587261195266961073211852958948715753744120,312791155741110982231272263376066898831378217157442706507475647359516496302506777539846381376797979334097097021564665,171958756401410318279958326676990883974285276084325570698685389513242078589782544519138460475308059894019516478305252669256738554,2562385147831327950350006013200754465431333208853332462471344447790852571691107433180038863244152966111499735072193488635,40891873363220617479515155763832572,1408686132440323044441122696953904666065942659332498144095842536397611589636257573966559713165379375519995054321162113332835847874301,20807167169094187615479265131268065440788316273422867584624581062302645845413691750307778984601701762190151541172007397576423260452660990,37484279964356112486494038563170047,25962742157029449907472015451137792,1366734840804053956537292051786639048025857,233962301564917945433984757552561039106,34888101789465955160890588653889283,40891843652655542505694842486269700,94535326080635814203141087093347909357250257313186069229374548899614779136661030610207343438386698597085899531924670116018679962336579659525,14538183172044578164313818511093681099091520752707004315855158950034709321015594581396033586297343915421192059035656604749233330579416838,189558958430671109824486210813726034212222953900519187149143242975644684259639913072121829778538078576201867375501701195340293896,198362920462170889377805858435913658062228450237287862173560548429557922685191677701433699135549227109828948828362182334416861104421176715018,2332246036804215900374415359562191453559487294068923375087175944218380,25077344675684886187290375792252789503192016098200331852858275147671823481471372701340344641861642911295461919669271297974623801073313549,51971345130622949184066145954914620623056496280283098957351724870080944270338739597696687462210074752940725772584429963434526059529451108952979749840654,337644682622688423273093164504631355151,40891873363220765341768491141441296,40891873363220617461566728757323537,343897182870323434972158869035015872430970367378306848536103246938123617229757981550618759903091975736261650020113392120470021906,343897182870323434972158869024352758100381846579607379843554012179229741624379348108512344454992262134690932887123536652282210067,44542677381315352227436342755338005,4529336991394108107160164582115727352873033274813286929401888191136896439632041766582340033718879646618460977285132560309,303968080243454839098265280586369670505868375713400278442318357532613328102319651243182144412509459304045388794825730116399769593,11539956796951374457588558508772655257137471161512794982999029434833918359291684948590673933045360777313670110666198218975664543832844282,2490128174836367360758628164313276315622667854828049688703500575477766547947262658456965865446404960279554005516760855410515871115263]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 16455494901798642789753338463599053108141746724184087338370563106841369263170333762330831334092279345869292289149488718182859503976819233055460909422331751215236732605089084269374392498934009560672946417476938634622388348749187072681635449548101384061929362852444256566214022600150289998507097574198878511047891971221300465036017032391367190076637006044344983510896191491127505894879703331798091270046028582802009484340947233783700470950290099756829205246960226846508595138999645190192769730807862642005636104392889363665059622804957717200043265233936152463164854585802160159262684886347995951650493317367403055779797507996351930472598490831823605561213733850091467352680185050806184445951766779468412917641714245995274927050919413490983455693827860691333987982063785965782925085774373720222512630587968841630688972805177352563391443331129951606286501336556506243272135161010230333142540055241010650336492718816099158698969332745277619286679710689414905685623543991975916373442185960956668473676375153179524548352713155098074524972744946958791591738301058977218631586885089904512518086486298099138525178476388623772241976255652459608285561182049932389215895802339101722168215493784351516619471218517472362752779554213738938927619462881607733145054055332790990869239465519821350982476818452979508866887840068247813330352189355801207590501262864256004764732021927916253676837827033738113874518338718062130381304821568448304565005018475891374236070009959295274293208725714010181137386097395335052201946512360597942800669403703503024262308584306188563650285424335695761613828364773814869716579621698309000965040773934841575157537010832867675563766058911638352869879812337255543288029233697862338896781768143964140136928289100116461180609327718245649870779887510017906046143385362054650623446442357586120003949734697224806734396463600733636055211149059964035986219953138904464669239423412891170603068598924378154008564105994854078289736888085938329746249728791587190401898499375586818166823031423048621173909707704630999779533565293851128263483425464779420904431822054929527841030455095963781286241451994545249361989057121239911042176637640503488052097013669855552417454085533487225449346461728656011570538690661231729116679906694039873224320315907074169129783046658929867371196959088180390226041391463198556462615717866533405219312029148066703328811702993446070482926007828291870289183020393773802502628093664672380151347437728701289344973887177194634247288827523986311796907946079654832877682942790965792421506467392160964709207627869416345968282583199551437670018112716115811334343903950732822140254889362917084298306555627725804322963716608096589923343169586923473413768753266304986692315787115692431137364443590089678722595327396962027455661986711506343779705947289076087005168407645622111890769932400080204817913083059840788398195624288728215911545310630018194744013072251055786048035810538349486872479713137070215369253427918932707031510017855102260020381256301762817585096982550667944313622049171162343646485044118784937269010914947022809080778777381307274304864739194912139822)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [343897182870323434972158869033102261670367285794021171042874440538202128648533553427642923580159122417244703344852976852053108803,2592649582828926696275472847243241548592406706573397222370743584238092182886603391178874736543408949342793738921716066378,29856964820279730287382827313309772,2482854356379693144054891637277371528390734,88066000864186343800356661137207883472475207936212,25077344674330878248777485125689529434015998138703973103434417119908099894097031175766687530983405162218068850291802564117802341846067413,32453905637567647569104328710432987,43893620448823244052956347889723689,11630828274862150602116526286208334511419713155705562075638259350368335419808631454691675681235936443806318611941617793355056062331463996,11630828274862150602116526286171629574311463584907633956777703484934616323479013171993921282596590074295051787285578660083787709007636797,1419778842146258618422427525156235706573524983857524101831418490330373631144554463620281156442147666878544337240285591794151137061182,11630828274862150602116526286153281585383576387612183653835324211622402702817457590262182394581025113811466131004233834167500812297808191,171958756401427557108662783510755582731112447677304788559559540476137956306794953810954820658400794057763356146055722461428820288,1419778842146258618422427525167434977097095200663292406359817491126323196923085434597890208389618228722694941811170785138803428403521,2750660295324249768259647122193341207941086308793950871097043817518737673789018070323256140311779907881935893815808711830314699303295,395289557171710670450708536202316997420673389770111625438566876248742731745114215782186065238635828712308226778048896,25077344674330878218499505537658663106465907150058582215885614705643599605667451920024058377284855036204080251473828511232300107299924354,1408686132440353327342353333590412018693538960145604856323123710306874799718223233390169539399338617661318455798336869711318410701187,25077344675684886187269440920677810342290246321079219055510854141675268558264135875562208806664176648281810208684768348987352774634219913,2795023010430182794930335917713067054740113142522844399742567250208295749241618777756459327825221435954303960383208845818619997825418,1097584260046546644504649341570463894956608004694409033040423096763771169068772369758445581398477416834786856827232523085247798616411122847295883,1408686132440353327342353333590412018693538960145604856323124262473573754618898609550320494303648040806191835906892299801793596074380,4912447133983029388669789579661,40242836255903469112285819234068878,171958756401410318279095865916798342125676142595899030312881312293319677699978425333300170551630202757448893603556728665297496464,10544766659305177203909880124859981902607642170569716672913,2562385147830997679820499994448744198380953169384885329274547607344927949788905666991462963519810777633116527009032415634,233962302396851128977052448708120029587,20991059131031532993053694569921672622763201000475955848740394567055624719235647623672084422288446601050916517273255568058773,20991059131031532993053694569921672622763201000475955848740394567055698285009381706752329317885017790842807630530070821579257,56689801552528904091959223844191794728506353244292073704886391815516934697205710137451528241469047728179030124839198643236821632729823403635785163947298536825137663]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 62590447368181893749951703297944351109406010239933912171566365192442741625274272702835476282071360835904416923022654838994120994548720246425133579272033818326375886189927327159411380379835067530670588920634379203273060947177208919678205977268228666499050923539566574230679500154704011406467748695522026610778374279549270467505670274242943568574191474372430713013378009977374559657988029556318040103605455461193190510183025128926152835301970036433614786364378076261818338349747284207468529071061424036201627147389753185766063364906444498176971241571001935519701432062148068768287016610500389773732073061334311099754885031817963607393020280926225209732298894469318635755685250203201566925057105066917677574623001306833118910293121402339128619379000814907009605250507594893832506331057031967453514671579977901383299707763094698055356882663230454827469038376773141364705505952555508759955651079263907247425468403859303774318605469499165427510155071499945007126799411014841121032327783071789527033733920708914781091758399010104357687982315116053040515965915339206112628159492321498051508593886685958522387680609633243781339635320665259003142347574062391598692695340761599995070740098264924617677674013934017518639262818732084590985074153554242325451721683933068848426521967367114445964369995381976317363863297455738399095504430569697658628694084509669269335429832201224896989355181900289404620524593555842591410101692631991498066516027216025734752877249957306034024281611555561424791705901316548409380690605579089504687363253143102917290523709353148875430162791658173463552667718268995090215077808166103997684837653895246462229753709797603861994281526391281386760909466995678123686297046713009125578089581457010647561245011126295059487255640228858426970043205696762122918610675302497672910499793344703494833361508952143570583427308671847354695356437434327722656885291099414019925262048852504084097790957761641108680073335455288075790323256328854201110212295163237138207893383471074678339758317143636120014902128728583042733603293477120020107272861540494047299593550336611176894925256617800114065406409807419052432896896261412760470562180707349924863354103740817887552629349361210104127432305455746751257718497470515127878019428362065586741480866750943073294623278283940368507671297945767511193931145292216556435929548772156680004946899261508369801719551059112541427868779792293764811359788270274437976471664237747635282284567640374615400579701240521621924575305230861559912534381046638642203601724233706931258908443816502279421519958266377519652070127044643737066119168948023034286619381505186742827491702325046308574213874006231559531384961656215523253371140662477440549063227195985732063418268904622575671237864849568996882213558428646801637040113863318828028330541323697334606626398974030719279423732771108834975844069482407705041177819896131406825957433539681023652919072547960064289533168959143491784858355266947640724396)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [1408686132440323059216424247212095970367469731142581777383276487217891871731143010029461495308509282704366870987332645018022644394528,171958756401410318279939989888428046878020764199438200485659485672577825586483237101097571156670957949105723468034586661057833628,3039017943512814496416221170149537610296936210092433807534686523014343606433633618017659751646018141164823195669847269767379196947129,94535326080627690651574350254906875690970426979653080553749872778582634723768078405895710082972022347922057616801168923967440442857923652282,171958756401410318279095865916798342125676142656629666181026174542987742449047451582791917343323437613063067094421611584082258619,2562385147831327986186743542183705223183510995438818853097506840773931043130672520746692790055306117044617991536943147708,2562385147830997679829248730300605903239709573698631225491128296581839861680426846630764665098729834913633695764960094909,312791155741088583963464589553150531668697086474758981786111427988403719254181049591791094151501586807376395653720767,2562385147831291254372150372305353309882328599995564670827028499296421741205874424949172180820323137749701537713904265921,2817204367983149328584819904052438652357443879749563220644647594341130712737522720093495025207701309047071748621780347022392686652098,24168796268961369464092358965609741179277268781813471109215872248123103687056867512695183425307694803982642913165466466179709033752144579,363527735625263253113463858598094323221784557506863147065845697130419507356072008979853205150346124253413073328089997209772337860,358112365128933536590849768394689862863510266344019755317465854199531575114264146434853255138423976639941606119181005858543872709,355404679880768678329542723292987632684373120762598059443275932734087608993360215162353280132462902833205872514726510182929640134,1408686132440353327342353333590412018693538960643110225354966421856155586142596723366231253072036403909075165184214135768617914051271,1408686132440353327342353333590412018693538960145604856323124041631173925480074280898427662115652728517675991606027901077729581312712,360143129065057180286830052220966535497863125530086027223108295303551666493653670324038727043490919584391586328704724009159338697,1408686132440353327342353333590412018693538960145604856323124041631173925480074280898427662115652728517675991606027901077729581312714,2795023010430182812169465217326270111632392480149441726145085582711357024075597883212307779619871910095749920615462530121661193235147,2817205722073689579293278270715464180738531674409570317176579097530085080494995730942926361994815469468095369445652211534905303214796,312791155741088583962396596035190076627499575621674205728810075727225392869207528787879984288611266532364914610252493,2562385147830997679816124825429891677583398559628412579191942696173782314359820266560868966658338392252492315172838419150,23078549275227665033580387448065761802293732542197259781369473900192095941583529411527075649728762946414338903377570296264649530159508175,774433391252485403087384340921266928570123581481884192773964178474277146483963074919651430365921471619265363079869102743872235293049206232689360,312791155741124420699725330201330243485061627823111436380459055256725896237112560291073462342470264599056726664260305,171958756401410318279939978689703401445779648460442537005877113183073046640500795798362653772809103167172834180134631979280870098,774433391252485403087384340921266928570123581481884192773964178474277145490084634450312649913458597271546313204579415906715899304247408726223571,2040856853629321146967991935395226404071343363619196898355785852833385751643323466632250849702352375717618606622202342009917401049812,171958756401410318279095865916798342125676142595899030312881501016241173396006347675592461218702758033537175517008028042319211221,20991059131031532993053694569921672622763201007889363547488546697142058404424737742040022990155215138356433576041668845611734,22896839594153763310945517768665443519801137518397306772876489503935719763208127570615620791943997696611980334551728883757949568768125655,171958756401410318279095865916798342125676142595899030312881501016241173396006347675592483002755766954630958601050035446746295000,171958756401410318279095865916798342125676142595899030312881501016241173396006347675592461224019670016676839008623256283440589529,40988032450143244389577143393030212801005537428075951105798602033889299112856605678821829553738521619582623117644674090773210,312791155741106502741787907767645783946817080268886463216481178060446696324304849956104021054907217579110553807334107,205433698443596463985385700718655686771596236778265335495391757547931473681038317575060954793043700619180754069310123621991418556906979044060,20991059131031532993053694569921672622763201000475955848740394567055624719235647623666638574865108109333450099606013012454110,2817205722073689579294480889656465062221208458249026698973079351403608141472971507299811287159529469841677168451852904392358254193375,171958756401410318279095865916798342125676142595899030312881312293319677699978425332987916560713641551975310246914048473478310624,22896839594153763310941823830584500173019778616993116014819977324643683575889016278769427250937557469269761880556145046437888769403235041,2562385147830997679816124825429891677583398559628412579191942696173782314359820266559539738662553476379588508112558074594,20991059131031532993053694569921672622763201007889363547488546697142058404424737742040024319383210923272306479848729125956323,11539956796951374457588558508772655257137471161512794982999032148932121864772463916133598052505007836514824997692814683370432245048388325,94535326080625659556565471303865591866470163755112816500728049130160342649816402382617425425633039912639602521365929969982204104027926538982,94535326080625659556565471303865591866470163755112816500728049130160784361582596978797900964623642529203493683247021158337147673983777352423,774433391252485403087384340921266928570123581755390661839714658950441967247743221193844294648229974333180579477651120209210322567378404609469160,171958756401410318279095865916798342125676142595899030312881312293319677699978425333121748255823731569377903678942481518235331305,1408686132440353327342353333590412018693538960643110225354966421923558747636114872212572022072604205941626910333046078541298007124714,20991059131031532993156733764916258556983302563281743812840863302905468686446752413793889525761732960754010809501163821574891,94535326080625659556565471303865591866470163755112816500728049130161115739770348073813919569454397601225691033438371952752630826221311208172,20991059131031532993053694569921672622763201000475955848740394567055624719235647623693862493771386662712572492148888733592301,171958756401410318279095865916798342125676142656629666181026174559443190222655208947661079068635367048514009550441233095652911854,22896839594153763310928279390954520926943475096024890432779771499671334312461142824627231183973736625356796179517911053551139928838089456,189066744061000697729729846911991137102967081172179927331147544784891037904377805126113690709615663317978834538343455818316769574070396234481,171958756401410318279095865916798342125676142656629666181026174542987742449047451582791901004452913424877157360825226618086730482,2562385147830997679816124825429891677583398559628412579191942696173782314359820266559539738662553476379588508112558074612,171958756401410318279095865916798342125676142595899030312881501016241173396006347675592482995444688370122535120558955341220522741,2795023010430182788773321364214157261139003497073130283753049660557555302430146441623980101896430661230857691348298339624227161877239,1408686132440353327342353333590412018693538960145604856323123710306874799718223200460344817987938310879522623911186865153248799599352,24214223689229844894751691703602741462674371366856428487983465384467519859032187219413289332065744583455201697011824647650055344080661241,171958756401410318279095865916798342125676142595899030312881501016241173396006347675592444883819593225014627222602922983180839674,1408686132440353327342353333590412018693538960643110225354966421856155586142596723366231119224007075592854826304750461409755844946683,3044563282901056132292693862800664945095865596869559253062021701264953105707734025819641270892717573054598220210396989763536522685181,3061199301065781015292848722164460402425038647956357833667844320739799012351203905932199910365455114317710114251607922843005948635902,19807763923187728120796417621715967045653867291014325586121656002304227022324716452900795756922857668159848175939932469795874715721640703,285799435537612702230394084892914166528,1408686132440494547834165522520110554052468249158298750901471204724640683725094329993187303993993630686438904676066321519149957884674,2562385147830997679828702852162629218381750801180859587379657806055940732879492915216002731710472743795376583598521035523,1419778842146258618422427525165195232388292193888999184116671261007100803216518043224812918819076961973736964081112416239640603896580,303084186448433200966301419676042013445,94535326080625659556575572994106087912512188532768742231776071280759991630306678567545055919473794752376875276803823212430633336468739828533,3061199301065781032531677922077472703252444991436496501197760980016752732425186859754842172803374540251615463290572107213053016255287,616811136122490088412982926373319536801067937885161310768476097812054420169309019614024124288876593998763873882711188712493745264137851285414630007643417436,2562385147830997679825147635191636761052861216282159444073125917755801797921059281033829074230942559192401146280088284018,1408686132440353327347614344235977190282692185485928669044268222294921758143647651542667014613583004428890831088005415986629271726963,171958756401410318279719787135059076757328244960054134314359048263165231857472193631580633454359456338823891687813047830406343540,1408686132440353327347614913028116726381130858223400254494510657646930796220462420735142773450927600784376774652516310503469699148661,425749259310054052479189215357072668920781060970815752976673876498910169239081944727597035081577867837087148992723434386617177600114641618964003530135939958,171958756401410318279150936762159548172110363463053182791930317864966235601933495233675501323631785372500250486661820725961272183,1408686132440353327347464496214885633531113374145802762424585455728681183671243214708700421501022213596724310555729136020442700688248,171958756401410318279719787135606156436903488054907557439600330465452296059964150561534759278819411965455645132162928871280323450,10739589446478265761355784747241823171067535650460825052357377541749109297307580315528908654490426677737390269900997951245844738933429395803024239483,23850804327082041449477029799658739195497550686512769457842720284877200214975488257750194172039670643003488740846828301208746234237528958,2562385147830997679825147968988502971248684811461938592474426673720092349861709490375134358087475882114983680727771622320,1408686132440353327347614344235977190282692185485928669039744652056881333555432042126242059389602543860151855131952628824798578977726,2562385147830997679825148002363300407512904848884152751373678464387350511684409020797659480309659097437492274836554230751,2562385147830997679825147635191636761052861216282159444073125918074566863674092673036024983056659640766920531549823806434,774433391252485403091268498705667568770434507470004447129582130248878370943035254794137828207612234050827055841439021910712168459223781007797247]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 1105906095700055568461860871329008586545982570817199008072006946628777482950178737963054528797452712920821743651388072175282739168053152639506054743923896860281608053621829637090989245562714168186984706756968999118971337532935358226469609219129257619674678203906107778138114611603521589190057327645106959100906324095404418416033215542986594995713908008512929940400447095164818961079801891350284453484096075281568194564884014762786075611978544410832861757627395950688460830726240129978642886302975339435832258204400463200474035535440393547733121742341805065923627570868805072449302255751336771726787971489841837812230008142991685523860654758121293510604102769305848304310195574919542975950431165026466001152952288112843094793981525464835737783335973323805101808865633687189943492288198283672967774556578884021964384344514839924853071079145773555658324158928238136987545030975527347612105070022433417179837498093151569365594032231284004704738836224461743057012768997524759840698642693839034917939059911347623141703862244958396519452792297998635615611778735357646445960794049974332936517764078187335763839744551819807193497762497857592353392160458285661361826371012673370257046450665325654149187035778862293060423859226243310181116796621203132101631917226535845027087047195037495173102739082355248759229433030356989063659292227055970871911690080026024119568549219374155078389070135428692084481397561344071496736730346825757259731084244177575628057247582698115177166941088908581868103357306862620229408346846186512271285953104827221614683524352324518398982862252532137030096518086839674942542278304601803457082083788716847581347182952710873237196705555124942146457665521029114010741628613351872508619520434900538234851903156693145838612790465724063004660633969089590803770043652242663812054498271634437701925747735363842813443684467949649523895917471497777367316060178252412982221375757914857855736073763852890186508674047743427486531336148916996683006709375454295333533258678482737083441882202020859031080630173920588400147527934133188057220172407422323900592968038973091625720646865384002468480187339088468089479283989312059927265400914800842477304316302906874331647828538516952280205046630656419996927285127738118495533826971731909373564034743823731354672833388453094168424781954987654807278147769875345276810213317043936444106463679163340556111881083760366961094500365859966474584570192443632539714051093910643794332596559314093427657028191078389165815261855934642542928423987663639494317835993900104831547991977419962940455691135083415307198939748098933983972942481574216014392640273512163295824299644375213973618007413353238405876455807286842506201348901222962137149300158562858917526822534340440218761225509051320865043034291339324190736171545322341192072529663280516723461181207395274285492711437777189909778973290445558665229663465284769047287061196106796855801951771411419959780966154187839244600055426030492826479296377932000013162423021799425400864447039033965163212315729343214317488767037596049610924904636554839316305600031300943568888500565102182212788918797490008866502844405499130533176298900662719429418287837829051184543619474167638813127693579612264041014430960976340)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [312791155741088583963030717186479096808210597690693291512832753632300024160285556765202205769702394195652981479812154,171958756401410318279738079130368309360680198423575273363887915930656165175935043933366412225645320978536067020362685888554183739,171958756401427557108662745430446390348990470912766372134371754272584347713937679342267101205431961920485749235629225858310450236,238974214209679773093339783919791734981475860761465136853109309719997065966136658795246373637327675549129005656796247275568475333,171958756401410318279738076890623567182875987866118171408021261335996450855204396981172092703816247806178071068732179736353156421,171958756401410318279719728901695646610783101298955754712494888816083104606214496270456997320807539927713510920307298730860719551,20991059131031532993156735678760642742118736389221192540759557986928720718007634286343170134470607260207943630075193716747712,5094204152225619354414217916395423571837247093249913747080369635320345658444563117575837845673216880929567187384934706627,1408686132440353327347614344235977190282692185485807185534118309209844612089811070617239303677112731626398190770770101638368633925061,160032444369195675174082466559715065714203706234957984800822940835736279789971627916396117642550349981867576851025867164515420870195852455366,1408686132440494561380409457142064519478078255019009884448312458130608625679759807616864119465058247191663915939281526675309309570503,21156353386435786421030883696744612761869732851099402843412441201767182146118350998434667681446448792600180050842274760863176,20991059131033637342366064627628597671883352531872461072623540388001977306006098557040544901927716295903716668103908428721609,1408686132440494558916431254259928867695097366594908033163678069149271027756116588177994732694698547085972132442052446283330563976650,2562385147831254558394294998408331644447084290515510150376726876140056205302237660098506476173959031967972093225875910091,171958756401427557860251523402174132140730021140828527928073549033336445837452267601529456473446409323812542096368575972334742988,1419778842146258635661557393628768454311841732338975362305957487774329048627141971397534241248970905574043082346645121761424972033485,171958756401427558311171699294750078520712859460161199761990439524482070345993972313014058872926108246659534463735572845683649998,2562385147830997679816672038633102589845917781008028779488536411653238258817484604626860756934698733508921897986616831439,1408686132440353327346411835362751626463966337199141057212094694794094831632238791186749677953906227179540252114474148655152949734875,774433391252513131819304241569464461296660212201435833188207513775917257969229979394780259357177265008129935948635446522703638001609941671063016,3834670177086118256226528953337365260736471114208683786002029208965605501057523404510594347303926208171096023902608876854661573940539513294144440781395447512502769903840758,6920141790670964661998264734835416000126407528604929144612380639994687578374921037317150762033116477780022909282636644966340921340876451426666555794293841309183]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 11435729325815806637576004101392023159457350551708360908024419398961135657887891573550248309916300547771210591421977097447096156087628004235486038993138522810775085915895077867694155198174620007905621491037400963678013729795805255026351865703683642923908040597487978192792574959402698712563315999140478306906337880167566732677359309993333201237336660263755340967951007083143307886583799804164359826046683340730977563783299051120444537569804229077571994362774924946153412395629962836025975251066808319264757016151529647453111571688417506511373558939861873159038533716836855085247960779898635183411092994503393792604451394807954302430878557243563975787625065263277833677694434080146912216650460526775903958232621445080191805326678108620266598156187595644301149097085375003031559830578310926367169053923043903487885879814554613376248132710670687080274016410186749245827131936764498755930215324360400345395846337396776213578388416979316497728337857454711817532954586701794064322431789446794132107019050469182352306237618876798459018745297594819357954210345470740634974989332564504951842330216548959902403889729431023020727187619028119265129155653263285917777592650297703441632043867208021092755756391022675948315146209255953383352443321272352726058097853495344865235666271428692712367652818510215010283743957166330058786441071834355688702810625744214870578662129808758725481945555494847590220639770946521827365612633745217615579529270957332974370200833910147543904707776463514681434213175807013196030680417183240453146607170797827311011761757886209743288888384629576395985665576332531825427608597052574670667757268746231147229945019953625185316074232404509663679466433561653353778567209748928257166926725020226083422050110442590695424842414209478997633864976370832962755415633913650302228157868357316149580968080819181164343650469146907088267057607526184237854168174336989262738907771078008823127204146472023198489019642743269961297056958067729749472988254788816154535998241041973916630163859788569586671064423601865153784226941397409719286100105308426700608925577647735081328409302256127408677121014060479852941940804613381474639925856112731140822634701663139493934063771712134604102519345632309968812938081255015945702735254197644220850107498498415885350552839706356901430247653225167842659201935682136321365805856788619135839366168250718655729013246701075554436131045509137626419143777684487046283453026698901357269691830591243496003753013820440526838408966635654826087642352348753363470902020128336900080587266212484790006460669195015057814385355137571040421309348398542445279071007096305877906734139705873596611972711254923555015449699863391391839223174941450193311563925747598036751989470265158289269573522606380754709145068586698060679805867455530739808956803115118119887589618541040388462864800653761655901491727494861199725695317739433428975003327827819999198000598526566323592928)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [20991059131031532993129849719445269361667859045279065846445300028031015895806012663707438503939522363811456753663831925960529,2040856853629321146967991935395226404071343363619196898355785852833377523718336464905096755304863441848564184089455896749377990012823,94535326080630398254160250885602046908521588957584751491403484726514117011051072243835023211459758069148895228065838212167679829444499976114,16414290452789936258657891342536561171718516671,312791155741088583962830468401861511487986064405739896002088750083329087963103021614468872670410459144088328784162799,28337477643101929254896,171958756401421400545194657348126873928126406564485184675354451662297912367086361695154274082030692754942231670756193493875535857,20991059131031532993116411250992202536404514391595655180776570155047607998596612729101655752712441398139171488704202283266035,41393494647729674684654854484000877171506502203782083447291948435274057273581841821365130782991538461210647789304689494458645805225723882825414152324731444769435647]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 992737542743044242169926667365280122719799077799056563359832323869674516860690707818667565635712411371183043299615834276157465121730046068992601346488673806008106756984850930432673690706527151337104548741796183800202490384020312398036399267811673617679166688710580999827050712933249053289488809732496709160025883791182142648513153072840626739001715153432390891926106283193694522143522704477788314396717841798794681556937843240398084677441483734828368690959888040464744012160487614779473069052708451229155198558090778849559528073054976779911633793204042710266611253060497911579307005726214008607648543398011966252427911808926101828873115969303288481426563755106051719540344360122909599440585331669945790369435993655714254061408410382035991099123703615712441579289010242560307182631106779966480093274639053187720853084447942693326137074962183316978395277319831552950946983183250124972497564698259394029835251092645986957163044320514672998183083740474421527979609080661605791246500832674273234744067577506276489074231633814001470975771687783728326269183838361112171229102946575952655053941060748586017428021602669442042808788818852156744820988495175140016163560144164631169515160867492976614194462847156821551001798818153596944920353149970629874994308157394314830481365968327505589401240531361049508325724423106989310844835833083241510134734383824647639033059830117592947772809642523889808780402088767226029660493829938240390213177513141340823570275353615456238677535459124795258183707647403087412604572652231940892888350376228283129230864938554208413230345777906770939570757228192534188990643815859042886562679004880305313648794270252018488190703991540461961262252893229329507539283826133575248866423715018582087783469584718144895262203146524743192494226625133431327193070581564033771609835992147570906577495695493198569081381514585863771330429057806584577495997523395992643946709321408251283592593901569500267633610056651988054991070587162673091396599516119811041777087152700637538092826539713826400844938167991784878923228872709375373865328435752924869974455604426899500668341349222140610282501977727555865003351954211196292674974036328226485872213148932001733961907158217637520460782623148573106902332397766394849868444786599492490485320998965598306641280240757067669263691989435225557325922411056060543344318014719052078630425540428920225842948165825907312303176954863931834992038140692204554854117840500096774253849016523671861649235664911927460901011477733004635749412840250871602433745379468857626460768761923172313854377563867892685068384591492509889186478823035083961344664188562125505247027319052978700825788229453905425584508056231687924051075144232920347773033796167232977097440167942164776623640529689857732247263351724269820016298760011439232146803020793043074167004317835706011320104920)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [25440764036478681673869701570119562238935056395577752578887989251475683236228723426265899270704618453276809852128783180955853399026413623,312791155741088583963264340768532946348472553189805586275367424439432783056998514441057761052209651755811742958071864,20991059131031532993098495480372303372452061289144613239812129206081572311370783340806545764037904942142279030812949128261708,2562385147830997679818039070336091972298650584044027174635728117105398857502675526554356745010942634268049982562941120759,94535326080625659556565471303865591866470163755112816500728049130160784361582596978797900964623642529203493683247029621113140976755845214457,291120323348465313965660352435650769147,2562385147830997679816672038633102589845917774675648899322806974426700016154864643901158470532480387601085272553867555071,61791591882380818156921071073627354077977578808265088138163112304537100177568493996641465340853697513725043066667275602770761623344563529260794221015310,19807763923187728292277648689136444926424920619526408208460985301025297596281990766588574866481060913458787313704357824349283805372199187,19807763923187728292277648689136433727154397049309602440156456902024501646716212235617597257429113442896943163099786939155939153080856852,1408686132440353327342353333590412018693538960145604856323123710306874799718223260324913696942156618163515820179651286428353883648277,162265202058753870170338498062007093826397438964215402848283577795690157055134535556002823591941686673684671692936689284767842542916548538646,2417939932029751967870656447945454464808032694242051469934126808167549440399321244497483303100658938851237091513581498173810049921303,1408686132440423943133601515334317204549259660834144713698266313496315672981994237615063509815920562144655173679460198983270609826072,11539956796951952911884796250683843616762889277048919859790464443381505783529978283950942035433844517207164446890408745483199208677814554,171958756401410318279095865916798342125676142656629666181026174542987742449047451582791884668905134618466987128394581724859838757,2562385147830997679816124825429891677583443031028458335460568278458123319663698558749992425389359631202865447907056791849,2562385147830997679816124825429891677583443029219206941127502724964826678902949998542648914988725818086340697783414141226,20716312328557236784421340414113006989699444774824181317119572489117001982742990586254900929596304312033001842668040105390079576023085355,312791155741088583963130841578787889468322864333169989268204755406785492258876824340568872319348361721435307827638573,2562385147830997679827609160050642839891124475222872458898477640005977803015880969067747510766506625188747638792444293423,2562385147830997679816124825446189457788846262039605684602539118644211140261320051902412240221282780458959543562236178736,20991059131031532993152253181806540557056225492466779488382437736996043995809593099866347721777272088455612655632846631842097,20988876850168089428898818359989823003127788347440786890117381239590252633530866146390835555888149421924242307588199563497531102894076211,20991059131031532993120897302228732493861402393669805802077075234987596515546384604576128268600201536503610750855709315936564,2562385147831144470460727541725369197572549865186780233055750379980633124683346148645504473347538101722439995410486505781,2562385147830997679828156506728597573099738199535078406627844583039831695288179898479751954571237914329691022827221791030,20991059131032434888563683330723011025738996181099357439545629790345785111989093537124887300641458669169103823910728621994295,2562385147831107783442671589184940057688254628271171045398800718970257815802222164585085841351800050692989500211748516152,2562385147831071078505015725937807906247020048715818107379089832315640874549687645423369152944946999838706094953386324282,2562385147830997679816124958953527346751064348836530525620921579984263098083787677765683249304897914481948266327529599292,3044563282901056126135378255389669042098279299276061532302675259595984272531170069856351164084721188213917122687943227758892690813245,3111107355559955682765260195809103050980753789085081130106766769530735183918505084809310549831220538088254511751016913482788070601022,208410738986833360272391023673787370608110869425109161912443031034906598740191518776052976648297529587301808944974402724215230173928495362367,6344158341140360422122316707108095336045177115954897072986372912572360470095811912453057661495522885269367219361419382077203948316146288680520233281,94535326080625659557019423053226840128876941191209298507084686561618868255766424002968799558648132360718457298006253685276912780663555469634,171958756401420169232501020023932366295297794963112529274178681665119293129257297670987570703814015557920830401977688052285419843,22896828501444057577118431887782829158061282285172695990761029198427998326893030365942432824300527245266296269093715721980618137491583300,171958756401421400545194657351407750015300924451043931683651003544598229286887937687172969265943335851522949647754837826660839749,2562385147830997679822686978126255872637942153086345266577929860121711389213912672757770575679327951715162808605216977222,2562385147831034382527159818044027260584255140480337044540759558483144749482858393812301492743651448896839144724836233543,312791155741088583963130841578787889468322864333169989268204755406785492258876824340568872319348361721435307827638600,22896839594153763310928279390954520927216948186217639451766409122489354781633870338005206383926018796208284748784263688971267293531189577,2795024364520723060417703104319392345835622736432794171378301965688733451653523089181534479482349902881935946148227870718152778297674,171958756401421400545194630472830405838063138818457188191981450060837385397923609559984429745633416940192073134807283684608160075,774433391252568585890355976876845045812107540616722544159666300518110479340902598456673255854813789341203027481023322077190197233059951831789901,2562385147830997679828701917619409155429966540543298605498380513283205966076703502651100232829344581411864095274779652430,20991059131031532993058177340482376416017758439790214198243421187525914303981180528499386725574802705285284845948876399685968,308697109349924874073584979984780950978495353913574988369435860465781866315754939582056601720278754092747753384001750341081215314,291774076548894509188827241797879489249193314814675293696757549989391984764537217046022235709288534179567678950652566398251938131,2562385147830997679816672038633102589845917771961771807823208644186755055013741803590143204931529667926298147368403579221,312791155741119941210240974592909128600500490934555193089464585957656096258910632707331102020579502844070183450030422,131005322204248408360537210945117128512193624832796742783761572045732908019646112166914014616711051028102264652936487861865763127528926589271,11539956796952448703861383525723931064959769462955893845830979693556993315992369252042950787990805775814446429507963977491546037106618714,2562385147830997679816124825429891677583435616715802606350169358446121667593015005594849949460185901571989909621174284641,774433391252485403090607462879918819336539363270550898410917583586986515469511750851159026456196734356520988865117051432198289724899681009512803,2562385147830997679818585883017287725279743709600806579977066409463122162804123649974471495956746690581383930023088599449,20991059131031532993096255462156986483644931237005464339954129605007532574926969744518288420476541889095200717563651569070521,11539956796951374457589791625257090809632835514253996854464852450049913079079050936887333616000010947488378886333102484398963813370671550,20991059131031532993073856100890824256403922988260331169254218466011934048017087980959369893055865980187459122056905602740725,429101825103293733856921690421700275823508633682043614482979502201730414099968953737143900743507684992561526000722027956607547975051665242433304757845209599]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 495642248480456158120549310363831260669118205106426992719089460719924969383223152376895600464943675727030937829133760128391427586372125490804203872140259696130576437417524645632272423779657386542669949759917563563093463443204292933687065391661085283134322910998316670628486453770394164097691437885624273712437519915579769701842672750227479560474313539055129762599306120478644027694666424789036955473348213582186118396700439728530745033916061648466354060490259814482909508195511302151770044227609063548677772271142919208987523104328823745418440838151826369485595402274776058982226227315251551532451330522605995748856305936230767325537604374586138804386223667268846012658191113142598357996572771957506304005687873069328205827536054505608150577955257278582605055450345518813060219532395156172226534789862841586734609758203208399366429736536077127316760066881140356948611676983303821500726737987657012348678186636204646055669772206577200552464647098653921476438627456503420810543348999807163544762811009268029345546412044991088445105557185043074600446792108295620473488018387382186747274179221181454737061607634880717207047037771565167848384576061268605510107479148567683716035133474144020349663883719670878383048501148920139468557576309025660071307750085339598835631632641115199483847664710327837718015410233066895336302758958248150317796685408448848318688761988383905805869951537653536171513481326899634067243677347995617410077557185172376710465891163178738155856103283419589434032389761022676930027880680026748625649350059748763978240284444717545200589408605311652139552425623593873396672163969295962799503295836002277683935455518960501732815756698394624896988701260213692212197848317149148714803264842782095329337163608098414391261834984016517109572695965641143609662044461355855210163486238026581696572744369989414607910153405102620737772607093971374424595753755707644834595428604467451524809957835802557530843096727850606495547425152849751595092615383198733047445890152740953685640866337667245270299672638631855287369923893573890791687290458676009279608680698645114948749189360599214636098680596301530429151285523363570989881648615190128604645905459949854397430726719828040425353705015370779038418481772249854067757736234332724195963443876724259679427944314976908667654053732095133323082776394873287268896640319157804169092684737546938022928386599264976907520138791257611541239454069040349721075042452683536215063406457818236577209818953838504973530664132142005601163878548358596933893436154276720653300137107690493430234845743602542280459143890786575416840057831585407174085326602141110060051768531137920014691198195050244280836765434912491306349713223286576277336602407056186992794848268150372198501750962097748537313162416351651465858944678008047165465182392305573398591736722009535833357373606569505366335809493142019526252756533951943452713297485718623218020609084350424597586573870936383031591367523250128238509552988330825466774115892801126439944911709635881180569186301633275903405334460472564547509273637963308948177379626519459510114029364701225189108551628565862922382103191506057)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [312791155741088583962229722048008755527312464550879709469856739436416279371555416162268873372534653989394370697212539,2562385147830997679822413571785658990976045504238888658724399642110298572816596313485733561976231785153560217086763053702,401749181222527868600392722944321969992035913241694888336150655161437691475917579238089775865123317318569068788526239196843897534100546216850355759574239268632371770024,312791155741088583961929299979234823923754706985890207420891442404026161420876497382107239022427053915454031796482770,2562385147830997679816124825429891677583398559628412579191945307497200963209367548555735592913702772143363576617498686189,2562385147830997679816124825429891677583398559628412579191942696173800274022869051440574178750677541368583708121241858819,11539956796951374457588558659189481929707045089399491177834368398127844572968453036225833669760160919201864291332851442711841162502714240,1408686132440353327347614289165131829076645755243525952306326187024266515673070385533510560764728684323503370926921071971878712750992,156867321644046279399703091632855331730,2562385147830997679816124825446189457788846251183655566396385093545348475580632480945471450905751052952366889519416456144,425749259310075394046144539503252961157038143040933966948898434270198885561781663880741255699073444528086705845209808217897147250273628508647336484421088229,46799347475810748060328132892037079623082014150366656437263274220329046091837885185285337571038708169689953484541378732713500228756714140028497949885294482128674425082979006394973588090529967776250007662682364294143]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 9618536231078913592681157939455739849812588118475108062601014892450924842328664049803751095593154455917653133709796499754984886161674089133824963728087037723964222948000299463041394692884372162569489154111171987326225522277612891399463547045324510122159626606696615871338861442400995375505592208026955002133551981970813597783365350239423379156499107392550190208906358232390726353103446388500738467139802741619778502439996682159056198907339672205875098440309389292862710370780848905224813282899577749540758387258384272401378669792861561939421348015795952557789410749283176861081082997568530249134101428545916357471772801679805837812060974403018258513030461229502541053140297373528896207527490421517546203462184976145829262314171458589801679137367918700379911175229941054082953907117779254124449454628517205753495356655809630818455358216588467384386554921873188396338516023140864335975305206046630277897225482304247961635401933590238611538441747652084386661219482255437748853939726839605036622828043836951457052018954424059536606507853492285033021113610554786624179968002979319412382847924293786124663674686757884141369856603392168633713519120775196509676213885967619220531584165844903528460590908341610388378230168535735106870026802731728274289012314943001035847443277773726709256918640814335425700107509334231715422554010169219735663477507965752670031425457492009315755291058801097588335798231180482820718295742356183677847527613952698948676820878391718163533960661776016834321184707008083669662510406978843834520274626838826557284084165131450890629532110705856672922646114099628252454135165160066665056648894122215353440815421367898303166432607287221253978689942513331623705330898609716604185158237160107232100116312869045444409456378067850295860850245366293471400122615539675627085896213139758649965914981667778326630174959578448126803947052654312869420446014107454427827819103015384366570522712346288911803441338903947746474587995433808407410188639246761350874455929135747860683379798019853466274029613375703643288083812990433327150314856194721292707834457862197536841383045028299763760703972420797112699688114161830422138560544518361211611100869810949398695529842928582653590122514355907469343978933857641324822992539474929637200781141153148294771140396669991222522569397227576968554777516304836613064188318205134644263692467559805117267879234326574440592499848899792733394384502797445929029080897128991120780287723697468199773092141756011369725379060015969996753622826791585616832116577353263938141308831100091851808044436364352566452029486057792516272583480160755784171168097559018836680104752185191067253826652496388272625200188886059557652066434800165009934774815373872805117275187202809205924581659112024136043128842429583560117719486356364443704300002338391191965649522912445435312516473839076547480)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [38182514128550852534415197751371438467255213255113550710558037402835224782821836436706869321518690466739750286375]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 40 s18 13312 (Replay.Compact.unpack 40 13312 1991717473387840691096439777392543314737087991662826837119118586608124608746132644994306473367353054913306504594460349957367116115546584198491400027591893688942037069810875588667430407952627440606481893768)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 33471151037801232743981757981672825957784485202618807832996258255005494346760 := by
  have h := step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c))))))))))))))))))) 13351
  rw [show get s19 13351 = 33471151037801232743981757981672825957784485202618807832996258255005494346760 by decide +kernel] at h
  exact h
end Q7.FiveReach.Reuse27
open Wedge Q7.FiveReach CertFive
theorem unit27 {f : Nat → Bool} {x : Nat} (h : CertFive.Valid f (CertFive.pos x)) : f x = true := by
  obtain ⟨i,hi,v⟩ := h
  simp [CertFive.pos,Nat.testBit_two_pow] at hi
  subst i
  simpa using v
theorem coord27 (q : Word 6) (x : Nat) (b : x < 64) :
    pack q = x ↔ q = (fun i : Fin 6 => x.testBit i.val) := by
  constructor
  · intro e; funext i; rw [← e,pack_bit]
  intro e
  obtain ⟨v,h⟩ := recover x b
  rw [← h] at e ⊢
  simp only [pack_bit] at e
  rw [e]
set_option maxHeartbeats 2000000 in
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 33471151037801232743981757981672825957784485202618807832996258255005494346760)
    (b1 : f 1 = true)
    (b5 : f 5 = false)
    (b8 : f 8 = false)
    (b9 : f 9 = false)
    (b13 : f 13 = true)
    (b16 : f 16 = false)
    (b20 : f 20 = true)
    (b22 : f 22 = true)
    (b36 : f 36 = false)
    (b38 : f 38 = false)
    (b39 : f 39 = false)
    (b48 : f 48 = true)
    (b49 : f 49 = true)
    (b60 : f 60 = false)
    (b61 : f 61 = true)
    (b62 : f 62 = false)
    (b63 : f 63 = true)
    (b65 : f 65 = true)
    (b72 : f 72 = true)
    (b76 : f 76 = false)
    (b77 : f 77 = true)
    (b80 : f 80 = true)
    (b86 : f 86 = true)
    (b112 : f 112 = false)
    (b113 : f 113 = true)
    (b124 : f 124 = true)
    (b125 : f 125 = true)
    (b127 : f 127 = false) : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 255 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 33471151037801232743981757981672825957784485202618807832996258255005494346760 < 2^255 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 255, (33471151037801232743981757981672825957784485202618807832996258255005494346760 : Nat).testBit z.val → z.val=3 ∨ z.val=10 ∨ z.val=16 ∨ z.val=18 ∨ z.val=27 ∨ z.val=32 ∨ z.val=41 ∨ z.val=45 ∨ z.val=72 ∨ z.val=76 ∨ z.val=78 ∨ z.val=97 ∨ z.val=99 ∨ z.val=120 ∨ z.val=123 ∨ z.val=124 ∨ z.val=127 ∨ z.val=131 ∨ z.val=145 ∨ z.val=152 ∨ z.val=155 ∨ z.val=161 ∨ z.val=173 ∨ z.val=224 ∨ z.val=227 ∨ z.val=249 ∨ z.val=251 ∨ z.val=254 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b5,b8,b9,b13,b16,b20,b22,b36,b38,b39,b48,b49,b60,b61,b62,b63,b65,b72,b76,b77,b80,b86,b112,b113,b124,b125,b127] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1.H3 := by
  intro s q inj adj a b c d e f l b2 c2 d2 e2 sh has j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17
  let p : Wedge.Path := fun i => (s i,q i)
  have g : Good p := ⟨fun i j eq => inj i j (congrArg Prod.fst eq) (congrArg Prod.snd eq),adj⟩
  obtain ⟨t,u,h⟩ := projection p g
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
  have ne : s 0 ≠ s 51 := by
    have i := congrArg List.head? sh
    have j := congrArg List.getLast? sh
    rw [List.ofFn_succ] at i
    rw [List.ofFn_succ_last,List.replicate_succ' (n:=f)] at j
    simp [List.replicate_succ] at i
    simp [List.getLast?_append] at j
    simp [i,j]
  have incl : ([0, 12, 48, 21, 60] : List Nat) ⊆ u := by
    intro x hx
    have m : x ∈ ([0,12,48,60,21] : List Nat) := (show ([0, 12, 48, 21, 60]:List Nat) ⊆ [0,12,48,60,21] by decide) hx
    have lt : x < 64 := by simp at hx;omega
    exact Carries.port (has x m) lt h
  have full : ∀ x,x ∈ u ↔ x ∈ ([0, 12, 48, 21, 60]:List Nat) := by
    intro x;refine ⟨?_,fun e => incl e⟩
    intro a;by_contra no
    have b := (List.nodup_cons.mpr ⟨no,show ([0, 12, 48, 21, 60]:List Nat).Nodup by decide⟩).length_le_of_subset
      (show x::[0, 12, 48, 21, 60] ⊆ u from fun y hy => by rcases List.mem_cons.mp hy with rfl|m;exact a;exact incl m)
    simp [h.size] at b
  have hp : Physical u t p := ⟨g,h,ne,fun x hx => (h.ports x).mp (incl ((show CertFive.ports ⊆ [0, 12, 48, 21, 60] by decide) hx))⟩
  have result := Reuse27.last (total t p u) (Reuse27.link (t:=t) (p:=p) (d:=u) hp
    (fun x hx => incl ((show ([0, 12, 48, 21]:List Nat) ⊆ [0, 12, 48, 21, 60] by decide) hx))
    ⟨60,by decide,incl (by decide),fun x hx => (full x).mp hx⟩)
  have b1 : total t p u 1 = true := by
    exact unit27 (f:=total t p u) (x:=slot 0 0) (portPin (p:=p) (d:=u) (t:=t) hp 0 0 (incl (by decide)) (by decide))
  have b5 : total t p u 5 = false := by
    have eq : total t p u 5 = true ↔ (∃ i, q i = (fun h : Fin 6 => (4 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 4 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 4 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j15.mp (eq.mp z))
  have b8 : total t p u 8 = false := by
    have eq : total t p u 8 = true ↔ (∃ i, q i = (fun h : Fin 6 => (7 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 7 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 7 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j17.mp (eq.mp z))
  have b9 : total t p u 9 = false := by
    have eq : total t p u 9 = true ↔ (∃ i, q i = (fun h : Fin 6 => (8 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 8 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 8 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j3.mp (eq.mp z))
  have b13 : total t p u 13 = true := by
    exact unit27 (f:=total t p u) (x:=slot 12 0) (portPin (p:=p) (d:=u) (t:=t) hp 12 0 (incl (by decide)) (by decide))
  have b16 : total t p u 16 = false := by
    have eq : total t p u 16 = true ↔ (∃ i, q i = (fun h : Fin 6 => (15 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 15 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 15 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j12.mp (eq.mp z))
  have b20 : total t p u 20 = true := by
    have eq : total t p u 20 = true ↔ (∃ i, q i = (fun h : Fin 6 => (19 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 19 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 19 (by decide)]
    exact eq.mpr (j4.mpr trivial)
  have b22 : total t p u 22 = true := by
    exact unit27 (f:=total t p u) (x:=slot 21 0) (portPin (p:=p) (d:=u) (t:=t) hp 21 0 (incl (by decide)) (by decide))
  have b36 : total t p u 36 = false := by
    have eq : total t p u 36 = true ↔ (∃ i, q i = (fun h : Fin 6 => (35 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 35 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 35 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j10.mp (eq.mp z))
  have b38 : total t p u 38 = false := by
    have eq : total t p u 38 = true ↔ (∃ i, q i = (fun h : Fin 6 => (37 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 37 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 37 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j6.mp (eq.mp z))
  have b39 : total t p u 39 = false := by
    have eq : total t p u 39 = true ↔ (∃ i, q i = (fun h : Fin 6 => (38 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 38 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 38 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j13.mp (eq.mp z))
  have b48 : total t p u 48 = true := by
    have eq : total t p u 48 = true ↔ (∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 47 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 47 (by decide)]
    exact eq.mpr (j7.mpr trivial)
  have b49 : total t p u 49 = true := by
    exact unit27 (f:=total t p u) (x:=slot 48 0) (portPin (p:=p) (d:=u) (t:=t) hp 48 0 (incl (by decide)) (by decide))
  have b60 : total t p u 60 = false := by
    have eq : total t p u 60 = true ↔ (∃ i, q i = (fun h : Fin 6 => (59 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 59 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 59 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j8.mp (eq.mp z))
  have b61 : total t p u 61 = true := by
    exact unit27 (f:=total t p u) (x:=slot 60 0) (portPin (p:=p) (d:=u) (t:=t) hp 60 0 (incl (by decide)) (by decide))
  have b62 : total t p u 62 = false := by
    have eq : total t p u 62 = true ↔ (∃ i, q i = (fun h : Fin 6 => (61 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 61 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 61 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j11.mp (eq.mp z))
  have b63 : total t p u 63 = true := by
    have eq : total t p u 63 = true ↔ (∃ i, q i = (fun h : Fin 6 => (62 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 62 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 62 (by decide)]
    exact eq.mpr (j2.mpr trivial)
  have b65 : total t p u 65 = true := by
    exact unit27 (f:=total t p u) (x:=slot 0 1) (portPin (p:=p) (d:=u) (t:=t) hp 0 1 (incl (by decide)) (by decide))
  have b72 : total t p u 72 = true := by
    have eq : total t p u 72 = true ↔ (∃ i, q i = (fun h : Fin 6 => (7 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 7 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 7 (by decide)]
    exact eq.mpr (j16.mpr trivial)
  have b76 : total t p u 76 = false := by
    have eq : total t p u 76 = true ↔ (∃ i, q i = (fun h : Fin 6 => (11 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 11 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 11 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j1.mp (eq.mp z))
  have b77 : total t p u 77 = true := by
    exact unit27 (f:=total t p u) (x:=slot 12 1) (portPin (p:=p) (d:=u) (t:=t) hp 12 1 (incl (by decide)) (by decide))
  have b80 : total t p u 80 = true := by
    have eq : total t p u 80 = true ↔ (∃ i, q i = (fun h : Fin 6 => (15 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 15 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 15 (by decide)]
    exact eq.mpr (j9.mpr trivial)
  have b86 : total t p u 86 = true := by
    exact unit27 (f:=total t p u) (x:=slot 21 1) (portPin (p:=p) (d:=u) (t:=t) hp 21 1 (incl (by decide)) (by decide))
  have b112 : total t p u 112 = false := by
    have eq : total t p u 112 = true ↔ (∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 47 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 47 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j5.mp (eq.mp z))
  have b113 : total t p u 113 = true := by
    exact unit27 (f:=total t p u) (x:=slot 48 1) (portPin (p:=p) (d:=u) (t:=t) hp 48 1 (incl (by decide)) (by decide))
  have b124 : total t p u 124 = true := by
    have eq : total t p u 124 = true ↔ (∃ i, q i = (fun h : Fin 6 => (59 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 59 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 59 (by decide)]
    exact eq.mpr (j14.mpr trivial)
  have b125 : total t p u 125 = true := by
    exact unit27 (f:=total t p u) (x:=slot 60 1) (portPin (p:=p) (d:=u) (t:=t) hp 60 1 (incl (by decide)) (by decide))
  have b127 : total t p u 127 = false := by
    have eq : total t p u 127 = true ↔ (∃ i, q i = (fun h : Fin 6 => (62 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 62 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 62 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j0.mp (eq.mp z))
  exact block27 (total t p u) result b1 b5 b8 b9 b13 b16 b20 b22 b36 b38 b39 b48 b49 b60 b61 b62 b63 b65 b72 b76 b77 b80 b86 b112 b113 b124 b125 b127
