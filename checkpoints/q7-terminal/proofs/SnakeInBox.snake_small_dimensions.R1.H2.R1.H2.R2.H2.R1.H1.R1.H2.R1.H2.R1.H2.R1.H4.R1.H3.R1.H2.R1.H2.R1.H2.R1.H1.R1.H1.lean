import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1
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

theorem bLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 72018481422339) (leaf 72020360470531)) (.fork (leaf 72022507954179) (leaf 638797008801739530532833755139))) (.fork (.fork (leaf 4210947) (leaf 4243715)) (.fork (leaf 4268551) (leaf 4276483)))) (.fork (.fork (.fork (leaf 4301323) (leaf 4309251)) (.fork (leaf 4334095) (leaf 4342019))) (.fork (.fork (leaf 4366867) (leaf 4374787)) (.fork (leaf 4399639) (.fork (leaf 7147429601283) (leaf 11545476112387)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 17, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 33, 65] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide))⟩⟩⟩,⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 3 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 5 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 6] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 37933755179011) (leaf 37934023614467)) (.fork (leaf 37934560485379) (leaf 8246941245443))) (.fork (.fork (leaf 21441080778755) (leaf 39033266823171)) (.fork (leaf 21441483431939) (.fork (leaf 13745036271623) (leaf 22541129293831))))) (.fork (.fork (.fork (leaf 22541666164743) (leaf 13745036271621)) (.fork (leaf 22541129293829) (leaf 22541666164741))) (.fork (.fork (leaf 22541666230281) (leaf 653673446876986924340606976004)) (.fork (leaf 4227337) (.fork (leaf 4342025) (leaf 14844279480323)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 6, 34] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 10, 34] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 7] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 35] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 20] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 20] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 4 [3, 2, 8, 12, 36, 68] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 3 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 3 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 14844413698051) (leaf 41233498071043)) (.fork (leaf 24740152582149) (leaf 24740957921293))) (.fork (.fork (leaf 25839664226311) (leaf 43431850270727)) (.fork (leaf 25840603766799) (leaf 43433863553039)))) (.fork (.fork (.fork (leaf 43433863667727) (leaf 668530540958600925356459376646)) (.fork (leaf 668530540958528860065840054278) (leaf 668530539777937239348428750854))) (.fork (.fork (leaf 44535522664463) (leaf 61028197326863)) (.fork (leaf 4210959) (.fork (leaf 4260111) (leaf 4292879)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 39] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [15, 23, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 3, 15, 39, 71] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 3, 15, 23, 71] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [7, 23, 39, 55] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4342031) (leaf 79716807745545)) (.fork (leaf 673482905652448238364382035976) (leaf 673482905652448238364382052360))) (.fork (.fork (leaf 673482905652448238364382052364) (leaf 673482905652448230117843501064)) (.fork (leaf 673482905652376172523805573128) (.fork (leaf 673482904471784551806394269704) (leaf 53331750035473))))) (.fork (.fork (.fork (leaf 4227345) (leaf 4292881)) (.fork (leaf 4342033) (leaf 4374801))) (.fork (.fork (leaf 46731190542357) (leaf 46730922074117)) (.fork (leaf 46732801155093) (.fork (leaf 46731190509573) (leaf 46732801187861)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [4, 16, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [8, 16, 40, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 42] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 46732801122309) (leaf 683387635040034771392100712452)) (.fork (leaf 683387633859443150674689409028) (leaf 4227349))) (.fork (.fork (leaf 4276501) (leaf 4325653)) (.fork (leaf 4342037) (leaf 688339999733882083300511727622)))) (.fork (.fork (.fork (leaf 65426780774423) (leaf 4325655)) (.fork (leaf 84114854322197) (leaf 84118612418581))) (.fork (.fork (leaf 48930482233353) (leaf 84114854322185)) (.fork (leaf 84118612484121) (.fork (leaf 84118612418569) (leaf 693273020434023940974270644232)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 12, 14, 2, 42, 74] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 12, 14, 2, 26, 74] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 4 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 15, 3, 43, 75] (by decide))⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [11, 27, 43, 59] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 3 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [10, 44, 76] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [16, 4, 44] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [16, 4, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [16, 44, 76] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [4, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 44] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 698225385127853240133640929290) (leaf 4210971)) (.fork (leaf 4292891) (leaf 4325659))) (.fork (.fork (leaf 4342043) (leaf 18143888236565)) (.fork (leaf 51129505521691) (.fork (leaf 33537051025429) (leaf 51129237069845))))) (.fork (.fork (.fork (leaf 703197093815532109814848192524) (leaf 4342045)) (.fork (leaf 34636831121435) (leaf 34636696870927))) (.fork (.fork (leaf 52228882915343) (leaf 53328528793625)) (.fork (leaf 35736342749201) (.fork (leaf 53328528793617) (leaf 53330676293663)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 10, 30] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 10, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 13 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 47] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 53328528777241) (leaf 53328528777233)) (.fork (leaf 53330676293661) (leaf 35736342700049))) (.fork (.fork (leaf 53328528744465) (leaf 53330676293657)) (.fork (leaf 53330676293649) (leaf 54428308889603)))) (.fork (.fork (.fork (leaf 54428443107331) (leaf 54429248413699)) (.fork (leaf 29140078370853) (leaf 24741763391493))) (.fork (.fork (leaf 55528357437477) (leaf 29140078338053)) (.fork (leaf 55528894341157) (.fork (leaf 30239724216359) (leaf 25841275035655)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [18, 1, 49] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [19, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [25, 1, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 2] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 50] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 56628003282983) (leaf 30239321546759)) (.fork (leaf 56628540153895) (leaf 31339772715047))) (.fork (.fork (leaf 34638307647527) (leaf 57727112241161)) (.fork (leaf 57728185999397) (.fork (leaf 57727112224777) (leaf 732911281978543932467369508872))))) (.fork (.fork (.fork (leaf 732911281978543932467369525256) (leaf 732911281978543928618877485064)) (.fork (leaf 732911281978507899821858521096) (leaf 732911281978543932467369525284))) (.fork (.fork (leaf 732911280207620468745741565960) (leaf 66527500378153)) (.fork (leaf 4227369) (.fork (leaf 4260137) (leaf 4276521)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 51] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 3] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 51] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [19, 20, 27, 28] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [19, 23, 27, 31] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 20 [19, 4, 52] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 20 [18, 28, 52] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 20 [18, 4, 52] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 24, 28, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [20, 28, 52, 60] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4309289) (leaf 4358441)) (.fork (leaf 4374825) (leaf 32438747504683))) (.fork (.fork (leaf 58827026571307) (leaf 95111044505643)) (.fork (leaf 95110776053797) (leaf 95111849812011)))) (.fork (.fork (.fork (leaf 95110776053773) (leaf 95115071037483)) (.fork (leaf 95111044505637) (leaf 95111849844781))) (.fork (.fork (leaf 95111044505613) (leaf 95115071070253)) (.fork (leaf 95111849812005) (.fork (leaf 95110776004621) (leaf 95115071037477)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 29] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 53] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 18, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 30, 86] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 30, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 95111849811981) (leaf 95115071168557)) (.fork (leaf 95115071037453) (leaf 742796666782183246296282071052))) (.fork (.fork (leaf 4243757) (leaf 4309293)) (.fork (leaf 25841409253391) (.fork (leaf 61026049810471) (leaf 34637770711055))))) (.fork (.fork (.fork (leaf 61027123585063) (leaf 96210421866511)) (.fork (leaf 747768376060085867642511212558) (leaf 747768376060085868192602570766))) (.fork (.fork (leaf 747768376060085868192602603534) (leaf 747768376060022817247728025614)) (.fork (leaf 747768376060085868192602603558) (.fork (leaf 747768374289135386171611070478) (leaf 4210991)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 7] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 55] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 7] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 55] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 7, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 7, 55, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4358447) (leaf 26941189365801)) (.fork (leaf 35737416622125) (leaf 26941189365777))) (.fork (.fork (leaf 62125695688749) (leaf 35737416605737)) (.fork (leaf 26941055115281) (leaf 62125695672361)))) (.fork (.fork (.fork (leaf 35737416605713) (leaf 62126769446957)) (.fork (leaf 62125695672337) (leaf 32439284441139))) (.fork (.fork (leaf 63225610018867) (leaf 757673105447744466510940487698)) (.fork (leaf 31339772813363) (.fork (leaf 4210995) (leaf 4276531)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 29] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 57] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 27, 28] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 24 0 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 762625470141591779518863147028) (leaf 762625470141591777869394378772)) (.fork (leaf 762625470141573763470884896788) (leaf 762625470141591779518863261716))) (.fork (.fork (leaf 762625470141591779518863261732) (leaf 762606125262424593148619816980)) (.fork (leaf 66528305684533) (.fork (leaf 4227381) (leaf 4243765))))) (.fork (.fork (.fork (leaf 4276533) (leaf 4325685)) (.fork (leaf 4358453) (leaf 65425170161715))) (.fork (.fork (leaf 65424633258023) (leaf 65425170161703)) (.fork (leaf 767577834835439091427274276902) (.fork (leaf 767577832769376733023948816406) (leaf 35738356228151)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 18, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 30, 18, 10, 58, 90] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 18, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 10, 58, 90] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 58, 60] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 59] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 19, 59] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 27 [31, 19, 59] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [27, 28, 31, 32] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 66528439902263) (leaf 35737953558581)) (.fork (leaf 31339772813353) (leaf 66524279136309))) (.fork (.fork (leaf 35737953558569) (leaf 66524816023607)) (.fork (leaf 31339772715033) (leaf 66524279136297)))) (.fork (.fork (.fork (leaf 66524279136281) (leaf 35737953542185)) (.fork (leaf 66524816023605) (leaf 31339638497305))) (.fork (.fork (leaf 66524279119913) (leaf 66524279119897)) (.fork (leaf 35737953443865) (.fork (leaf 66524816023593) (leaf 66524816023577)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [27, 28, 59, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 20, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 20, 60] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 12, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 20, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 20, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 12, 60] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 66524279021593) (leaf 34638710399003)) (.fork (leaf 67624059232283) (leaf 67624193450011))) (.fork (.fork (leaf 67623924949019) (leaf 67623924883483)) (.fork (leaf 35738222026797) (.fork (leaf 33539064504365) (leaf 68723570860077))))) (.fork (.fork (.fork (leaf 35738221977645) (leaf 35738221912093)) (.fork (leaf 68723839311917) (leaf 68723570810925))) (.fork (.fork (leaf 68723570745373) (leaf 35738356244535)) (.fork (leaf 35738356244527) (.fork (leaf 35738356211759) (leaf 35738356146207)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [20, 12, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 29 [30, 31, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [30, 13, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 13, 61] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [25, 13, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 29 [21, 13, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 32, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 26, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 22, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 14] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [22, 14, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 27] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 23] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 787387293610796814962434359326) (leaf 4211007)) (.fork (leaf 792339658304644127970357018656) (leaf 792339658304644129069868646432))) (.fork (.fork (leaf 792339658304644129070137081888) (leaf 792339658304644129070137147424)) (.fork (leaf 792339658304644129070137147440) (.fork (leaf 792339655980340863884071403552) (leaf 4227393))))) (.fork (.fork (.fork (leaf 4260161) (leaf 4292929)) (.fork (leaf 4325697) (leaf 4358465))) (.fork (.fork (leaf 4374849) (leaf 4399639)) (.fork (leaf 54430456635395) (.fork (leaf 54430590853123) (leaf 54430859288579)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 23, 15, 63, 95] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 30 0 0 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 24, 16, 64, 96] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [35, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 54431396159491) (leaf 802244386511778662864833232900)) (.fork (leaf 802244385921482852506127581188) (leaf 4342085))) (.fork (.fork (leaf 4391237) (leaf 807196751205662003570263212038)) (.fork (leaf 4211015) (.fork (leaf 817101480593356629586108497930) (leaf 4211019))))) (.fork (.fork (.fork (leaf 4309323) (leaf 44535523139655)) (.fork (leaf 43435743043599) (leaf 827006209981051255601953816590))) (.fork (.fork (leaf 827006209981051255601953849358) (leaf 827006209980988204657079271438)) (.fork (leaf 827006209390692394298373619726) (.fork (leaf 53332689952847) (leaf 62129856716879)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 38, 50, 2, 98] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 38, 42, 2, 98] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 4 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 43, 51, 3, 99] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 0 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 7] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 55, 7, 103] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 47, 48] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 55, 56] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4211023) (leaf 62128917192783)) (.fork (leaf 53331750412305) (leaf 62127843434513))) (.fork (.fork (leaf 62128917192721) (leaf 831958574674831012416107118608)) (.fork (leaf 4342097) (leaf 836910939368709853920291733522)))) (.fork (.fork (.fork (leaf 4325715) (leaf 51133264076821)) (.fork (leaf 841863304062557166928214507540) (leaf 841863304062557166928214507588))) (.fork (.fork (leaf 66528305946709) (leaf 4342101)) (.fork (leaf 65427317907539) (.fork (leaf 65427317907479) (leaf 53332690018391)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36, 56, 8, 104] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 39 0 4 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 10] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 58, 60] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 59] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 43 [47, 59, 11] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 47, 48] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 66528440164439) (leaf 66526426882133)) (.fork (leaf 66526963769431) (leaf 66526426882073))) (.fork (.fork (leaf 66526963769429) (leaf 66526426865689)) (.fork (leaf 66526963769369) (.fork (leaf 52233044189211) (leaf 67626206978075))))) (.fork (.fork (.fork (leaf 52232909905947) (leaf 52232909840411)) (.fork (leaf 67626341195803) (leaf 67626072694811))) (.fork (.fork (leaf 67626072629275) (leaf 53332555817045)) (.fork (leaf 68725987057749) (.fork (leaf 68725987057693) (leaf 68725718556701)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 59, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 60, 12] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 47, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 41, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 37, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [42, 62, 14] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 53332690034775) (leaf 53332690034767)) (.fork (leaf 53332690001999) (leaf 53332690001951))) (.fork (.fork (leaf 69825498701903) (leaf 866625127531762202371785605150)) (.fork (leaf 4292959) (leaf 53332690051161)))) (.fork (.fork (.fork (leaf 53332690018337) (leaf 53332555800657)) (.fork (leaf 53332555800609) (leaf 53332555735073))) (.fork (.fork (leaf 53332287299617) (leaf 871577492225609515379708264480)) (.fork (leaf 871577492225609516479219892256) (.fork (leaf 871577492225609516479488327712) (leaf 871577492225609516479488393248)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 39] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 47 [45, 43, 39, 63, 15, 111] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 46 0 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 16] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 16] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 48 [46, 40, 16] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 48 [44, 40, 16] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 871577492225609516479488393296) (leaf 4227425)) (.fork (leaf 4260193) (leaf 4325729))) (.fork (.fork (leaf 4342113) (leaf 4366867)) (.fork (leaf 4391265) (.fork (leaf 876496006111077417330701516834) (leaf 4211043))))) (.fork (.fork (.fork (leaf 4243811) (leaf 4276579)) (.fork (leaf 4358499) (leaf 4391267))) (.fork (.fork (leaf 59930430972003) (leaf 64328477483107)) (.fork (leaf 881482221023039860632889884708) (.fork (leaf 4243813) (leaf 4391269)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 54] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 49 0 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 61029942616163) (leaf 57731273482279)) (.fork (leaf 65428391780451) (leaf 61029808365639))) (.fork (.fork (leaf 61029808365607) (leaf 65427854876711)) (.fork (leaf 56631493189671) (leaf 886434585716887172541300916262)))) (.fork (.fork (.fork (leaf 66528037642343) (leaf 62129454243881)) (.fork (leaf 66527500754985) (leaf 66528037642341))) (.fork (.fork (leaf 62129454227497) (leaf 66527500738601)) (.fork (leaf 66528037642281) (.fork (leaf 67627415068771) (leaf 67627146567755)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 59] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 35] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 19] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 35, 19] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 51 [52, 55, 59, 35, 19, 115] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 37] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 67627146567723) (leaf 62129722712109)) (.fork (leaf 68726792478765) (leaf 62129722662957))) (.fork (.fork (leaf 68727060930605) (leaf 68726792429613)) (.fork (leaf 69826572574827) (.fork (leaf 62129856929839) (leaf 69826572574823))))) (.fork (.fork (.fork (leaf 62129856897071) (leaf 62129856700463)) (.fork (leaf 61030076637231) (leaf 61029808201775))) (.fork (.fork (leaf 69826438094895) (leaf 906244044492244896076461097006)) (.fork (leaf 906244044492249402425135972398) (.fork (leaf 906244044492249402425136169006) (leaf 4211055)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 21] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 62, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 63] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [53, 39, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [51, 39, 23] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 55 [53, 51, 63, 39, 23, 119] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 63, 39, 23, 119] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 51, 63, 23, 119] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 54 0 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4260207) (leaf 4292975)) (.fork (leaf 911196409186092209084383756336) (leaf 911196409186092210183895384112))) (.fork (.fork (leaf 911196409186092210184163819568) (leaf 911196408632676376074215096368)) (.fork (leaf 911196409186092210184164016176) (.fork (leaf 911196409186092210184164016208) (leaf 4227441))))) (.fork (.fork (.fork (leaf 4260209) (leaf 4292977)) (.fork (leaf 4309361) (leaf 4334095))) (.fork (.fork (leaf 4358513) (leaf 4391281)) (.fork (leaf 65428794531939) (.fork (leaf 67627817787491) (leaf 67627952005219)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 54 0 2 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 59, 49] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [59, 61, 49] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 65428660183123) (leaf 65428660183091)) (.fork (leaf 67627683438643) (leaf 68727597867123))) (.fork (.fork (leaf 66528306159669) (leaf 68727329415221)) (.fork (leaf 68727597867109) (.fork (leaf 68727597867093) (leaf 68727597867061))))) (.fork (.fork (.fork (leaf 66528306044981) (leaf 66528305913909)) (.fork (leaf 68727329300565) (leaf 68727329300533))) (.fork (.fork (leaf 68727329169461) (leaf 66528440377431)) (.fork (leaf 66528440377399) (.fork (leaf 69827109511255) (leaf 66528440279127)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [59, 49, 41] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [59, 49, 25] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 62] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 62, 26] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 50] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 43] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 27] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 43] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 66528440279095) (leaf 66528440148023)) (.fork (leaf 926053502972486242928262037558) (leaf 4211063))) (.fork (.fork (leaf 4276599) (leaf 4358519)) (.fork (leaf 66528306077785) (leaf 931005867666333555936184696888)))) (.fork (.fork (.fork (leaf 931005867666333557035696324664) (leaf 931005867408065628105368862776)) (.fork (leaf 931005867666333557036501631032) (leaf 931005867666333557036501762104))) (.fork (.fork (leaf 931005867666333557036501762136) (leaf 4227449)) (.fork (leaf 4260217) (.fork (leaf 4276601) (leaf 4301323)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 59 [57, 63, 51, 43, 27, 123] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 58 0 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 58 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 58 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 60 [58, 52, 44] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4325753) (leaf 4358521)) (.fork (leaf 4391289) (leaf 68727732068443))) (.fork (.fork (leaf 68727732068411) (leaf 137997098901619)) (.fork (leaf 68727732002907) (.fork (leaf 68727732002875) (leaf 137997098901611))))) (.fork (.fork (.fork (leaf 137997098901595) (leaf 137997098901563)) (.fork (leaf 940910596906454227163330347068) (leaf 4243837))) (.fork (.fork (leaf 4268551) (leaf 4292989)) (.fork (leaf 4325757) (.fork (leaf 4358525) (leaf 4391293)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 45] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 45] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 29, 125] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 69827243729007) (leaf 69827243728991)) (.fork (leaf 69827243728959) (leaf 69827243663423))) (.fork (.fork (leaf 4235779) (leaf 955748349207967563039883952259)) (.fork (leaf 4407683) (leaf 4432411)))) (.fork (.fork (.fork (leaf 4440451) (leaf 4473219)) (.fork (leaf 4505987) (leaf 4538755))) (.fork (.fork (leaf 4571523) (leaf 960700713901814876047806603268)) (.fork (leaf 4473221) (.fork (leaf 4505989) (leaf 4538757)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 55] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 47] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 31] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 31] (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 66 [68, 70, 74, 82, 98, 2] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 4 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4571525) (leaf 83022322917507)) (.fork (leaf 109410601984131) (leaf 83022725570691))) (.fork (.fork (leaf 109411004637315) (leaf 109411541508227)) (.fork (leaf 109412615250051) (.fork (leaf 965653078595662189055595044870) (leaf 4473223))))) (.fork (.fork (.fork (leaf 84122371432583) (leaf 110510650499207)) (.fork (leaf 110511187370119) (leaf 84122371432581))) (.fork (.fork (leaf 110510650499205) (leaf 110511187370117)) (.fork (leaf 110511187435657) (.fork (leaf 119310501748873) (leaf 85221748859011)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 2 1 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 76] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 76, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [68, 76, 100, 108] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 111610833232003) (leaf 95117487743109)) (.fork (leaf 95118293082253) (leaf 112711552868493))) (.fork (.fork (leaf 112711552835717) (leaf 112711552966797)) (.fork (leaf 87420906365063) (leaf 96216999387271)))) (.fork (.fork (.fork (leaf 113809185431687) (leaf 113810124972175)) (.fork (leaf 113811198713999) (leaf 113811198697607))) (.fork (.fork (leaf 985462537371051437238592258062) (leaf 985462536780692576485103419406)) (.fork (leaf 4407695) (.fork (leaf 4489615) (leaf 79724190703633)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [66, 86, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 103, 7] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 8] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 990414902064898750246514917392) (leaf 990414902064898750246649135120)) (.fork (leaf 990414902064898750246649167888) (leaf 990414902064831194602836918288))) (.fork (.fork (leaf 990414901474535384244131266576) (leaf 990414902064898750246649168008)) (.fork (leaf 4424081) (.fork (leaf 4489617) (leaf 4506001))))) (.fork (.fork (.fork (leaf 4538769) (leaf 4571537)) (.fork (leaf 85222151577731) (leaf 85222285795459))) (.fork (.fork (leaf 98416693764227) (leaf 116008879808643)) (.fork (leaf 117108525703317) (.fork (leaf 99516071190661) (leaf 117108257235077)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 104] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 106] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 66, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 66, 106] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 117110136316053) (leaf 117110136348821)) (.fork (leaf 117110136283269) (leaf 101716973527189))) (.fork (.fork (leaf 134704470073493) (leaf 118208171548823)) (.fork (leaf 118207768879239) (.fork (leaf 1005271996146404660473263865878) (leaf 119311441272983))))) (.fork (.fork (.fork (leaf 4456855) (leaf 101715094347801)) (.fork (leaf 1010224360840251973481186525208) (leaf 1010224360840251973481320742936))) (.fork (.fork (leaf 1010224360840251973481320841240) (leaf 1010224359954776731096469012504)) (.fork (leaf 1010214688548219814063071363096) (.fork (leaf 4424089) (leaf 4473241)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [66, 90, 106] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [74, 76, 90, 92] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [74, 90, 106, 122] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 107] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 75 [73, 79, 67, 91, 107, 11] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 107, 108] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 76 [68, 92, 12] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4522393) (leaf 1015176725534081272640691126410)) (.fork (leaf 4407707) (leaf 4489627))) (.fork (.fork (leaf 4522395) (leaf 4538779)) (.fork (leaf 1020129090227928585098253926428) (.fork (leaf 4489629) (leaf 4522397))))) (.fork (.fork (.fork (leaf 87421577519247) (leaf 105014032031887)) (.fork (leaf 124805778268291) (leaf 99517413499013))) (.fork (.fork (leaf 125906229502117) (leaf 125905692565637)) (.fork (leaf 1044890913106860332580175134758) (.fork (leaf 4407719) (leaf 4555175)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 13 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 13 1 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 95] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 66] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 66, 114] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 83 [84, 81, 91, 67, 115, 19] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 4 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 102816082665643) (leaf 129204361732267)) (.fork (leaf 95119232770093) (leaf 103915460059181))) (.fork (.fork (leaf 95119232573485) (leaf 130303739125805)) (.fork (leaf 97318390243373) (leaf 103915728511021)))) (.fork (.fork (.fork (leaf 97318390046765) (leaf 130304007577645)) (.fork (leaf 103915460010029) (leaf 95118829920301))) (.fork (.fork (leaf 130303739076653) (leaf 103915459813421)) (.fork (leaf 130304812884013) (.fork (leaf 130303738880045) (leaf 1064700371882249584611597336622)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 93] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 117] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1064700371882249584611865772078) (leaf 1064700371365736244199323451438)) (.fork (leaf 1064700371882249584611865968686) (leaf 4407727))) (.fork (.fork (leaf 4489647) (leaf 4555183)) (.fork (leaf 106114751783085) (.fork (leaf 97318524526737) (leaf 132503030849709))))) (.fork (.fork (.fork (leaf 97318390276241) (leaf 132503030833321)) (.fork (leaf 106114751766673) (leaf 132504104607917))) (.fork (.fork (leaf 132503030833297) (leaf 133603213615283)) (.fork (leaf 134702591025205) (.fork (leaf 1079557465668652625654730358836) (leaf 1079557465668639113206580805684)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 93, 121] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1079557465521065160616904392756) (leaf 1079557465668652625655669882932)) (.fork (leaf 1079540540559590555808458506292) (leaf 4473269))) (.fork (.fork (leaf 106115288703129) (leaf 101716973658265)) (.fork (leaf 1089462195056333739223231561784) (leaf 4473273)))) (.fork (.fork (.fork (leaf 4522425) (leaf 106115557187757)) (.fork (leaf 106115557138605) (leaf 106115557073053))) (.fork (.fork (leaf 103915996946589) (leaf 106115691405487)) (.fork (leaf 140200686117051) (.fork (leaf 106115691307167) (leaf 140200686117039)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 26] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96, 84, 124, 28] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 27 1 2 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 27 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 96, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 78] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 127] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 140200551866543) (leaf 141304358510783)) (.fork (leaf 1109271653573446052925511303232) (leaf 1109271653573455060124766044224))) (.fork (.fork (leaf 1109271653573455062323789299776) (leaf 1109271653573455062324326170688)) (.fork (leaf 1109271653573455062324326301760) (.fork (leaf 1109252612881106658073752371264) (leaf 4424129))))) (.fork (.fork (.fork (leaf 4489665) (leaf 4522433)) (.fork (leaf 4555201) (leaf 4571585))) (.fork (.fork (leaf 4596271) (leaf 124807791796355)) (.fork (leaf 124807926014083) (.fork (leaf 124808194449539) (leaf 117111747322053)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [93, 87, 127] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 88, 80, 128, 32] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 125907840344261) (leaf 112713432342661)) (.fork (leaf 117111478853765) (leaf 125908377247941))) (.fork (.fork (leaf 117111747289221) (leaf 114912724066501)) (.fork (leaf 119311307448517) (leaf 121510330736837)))) (.fork (.fork (.fork (leaf 118211393167559) (leaf 127007486189767)) (.fork (leaf 113812943986823) (leaf 118210990497927))) (.fork (.fork (leaf 114912858284231) (leaf 128106595147913)) (.fork (leaf 1129071441495734758279226654792) (.fork (leaf 1129071441495734758279360872520) (leaf 1129071441495703231432567619656)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 66] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 66] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 106, 108] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 103, 104] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 100 [99, 116, 68] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1129071441200555326253214793800) (leaf 1129066605497276867736515969096)) (.fork (leaf 1129071441495734758279361364040) (leaf 132506789224649))) (.fork (.fork (leaf 4424137) (leaf 4473289)) (.fork (leaf 4506057) (.fork (leaf 4587977) (leaf 120410416455883))))) (.fork (.fork (.fork (leaf 129206509478091) (leaf 1134023806189564056888371396682)) (.fork (leaf 114912858317003) (leaf 4407755))) (.fork (.fork (leaf 4489675) (leaf 4587979)) (.fork (leaf 1138976170883411369896294056012) (.fork (leaf 1138976170883397857448144502860) (leaf 1138976170883411369896696709196)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [100, 104, 116, 120] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 117] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [101, 102, 103, 104] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 5 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1138976170440675999679115264076) (leaf 1138971334737397541162416439372)) (.fork (leaf 1138976170883411369896697167948) (leaf 4424141))) (.fork (.fork (leaf 4440525) (leaf 4489677)) (.fork (leaf 4538829) (.fork (leaf 4587981) (leaf 113813078204559))))) (.fork (.fork (.fork (leaf 131405532717199) (leaf 1143928535577245169356555534414)) (.fork (leaf 1143928535577249675704961974350) (leaf 1143928535577249675705230409806))) (.fork (.fork (leaf 1143928535577249675705230868558) (leaf 132507191877839)) (.fork (leaf 4407759) (.fork (leaf 114912858317001) (leaf 132505178595533)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 119, 71] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 119, 120] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 114912858316945) (leaf 132505178595529)) (.fork (leaf 114912858284177) (leaf 132505178595473))) (.fork (.fork (leaf 132505178579145) (leaf 114912724066449)) (.fork (leaf 132505178579089) (.fork (leaf 132505178546321) (leaf 120410953392339))))) (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 1158785629216065251710269030484)) (.fork (leaf 1158778375661147563935220793428) (leaf 1158785629363652716749034913876))) (.fork (.fork (leaf 4473301) (leaf 118211661586583)) (.fork (leaf 1163737993836125587323841855574) (.fork (leaf 119311441764553) (leaf 119311441764505)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 105 [106, 107, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 107 [105, 99, 75] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 99, 123, 75, 43] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 119311441666201) (leaf 119311307448473)) (.fork (leaf 121510733373595) (leaf 138003407790235))) (.fork (.fork (leaf 121510733455565) (leaf 121510330736797)) (.fork (leaf 140202699579599) (leaf 140202699514015)))) (.fork (.fork (.fork (leaf 4563499) (leaf 127008962797667)) (.fork (leaf 129207986053219) (leaf 1193447346517305449837751713954))) (.fork (.fork (leaf 4407779) (leaf 4555235)) (.fork (leaf 4588003) (.fork (leaf 1198399711211152762293703704676) (leaf 4588005)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 101, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [107, 103, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [103, 127, 79] (by decide))⟩⟩⟩,⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 128108608643271) (leaf 128108608643239)) (.fork (leaf 127008828350631) (leaf 132506789404873))) (.fork (.fork (leaf 132506789388489) (leaf 128108474212521)) (.fork (leaf 132506789159081) (.fork (leaf 1208304440598833874761887842408) (leaf 1208304440598833875861399470184))))) (.fork (.fork (.fork (leaf 1208304440598833875863278518376) (leaf 4473321)) (.fork (leaf 131407411962059) (leaf 138004481728715))) (.fork (.fork (leaf 130307900154029) (leaf 132507057823917)) (.fork (leaf 139104396091565) (.fork (leaf 132507057627309) (leaf 130307497500845)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 99] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 99, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124, 100, 84, 52] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124, 100, 84, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 84, 52] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 101] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 102, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 140203907735787) (leaf 132507192090799)) (.fork (leaf 140203907735783) (leaf 140203907735759))) (.fork (.fork (leaf 140203907735727) (leaf 132507191861423)) (.fork (leaf 140203773255855) (leaf 141304358904047)))) (.fork (.fork (.fork (leaf 1228113899115946189564484649072) (leaf 1228113899115955196763739390064)) (.fork (leaf 1228113899115955198962762645616) (leaf 1228109365533442170262822191216))) (.fork (.fork (leaf 1228113899115955198964373258352) (leaf 1228113899115955198964373520496)) (.fork (leaf 4424177) (.fork (leaf 4456945) (leaf 4489713)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 103] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [119, 120, 127, 128] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4506097) (leaf 4530727)) (.fork (leaf 4555249) (leaf 4588017))) (.fork (.fork (leaf 134706483716307) (leaf 134706483601589)) (.fork (leaf 134705544077493) (.fork (leaf 1238016210762704572061983342708) (leaf 4473333))))) (.fork (.fork (.fork (leaf 4497955) (leaf 140204713140347)) (.fork (leaf 140204578857083) (leaf 140204578791611))) (.fork (.fork (leaf 140204578791547) (leaf 140204578660475)) (.fork (leaf 140204578398331) (.fork (leaf 141304359002363) (leaf 4465183)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 113, 105] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 106, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 90, 58] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 93] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [125, 126, 127, 128] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4432411) (leaf 141304358904001)) (.fork (leaf 1089541) (leaf 1105927))) (.fork (.fork (leaf 1122313) (leaf 1155085)) (.fork (leaf 1171471) (leaf 1220629)))) (.fork (.fork (.fork (leaf 1237015) (leaf 1286173)) (.fork (leaf 1302559) (leaf 1351717))) (.fork (.fork (leaf 1368103) (leaf 1384489)) (.fork (leaf 1450033) (.fork (leaf 1515577) (leaf 1548349)))))) :=
  ⟨⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide))⟩,⟨(Wedge.Fifth.gone h fit 1 (by decide)),(Wedge.Fifth.gone h fit 2 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 3 (by decide)),(Wedge.Fifth.gone h fit 5 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 6 (by decide)),(Wedge.Fifth.gone h fit 9 (by decide))⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 10 (by decide)),(Wedge.Fifth.gone h fit 13 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 14 (by decide)),(Wedge.Fifth.gone h fit 17 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 18 (by decide)),(Wedge.Fifth.gone h fit 19 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 23 (by decide)),⟨(Wedge.Fifth.gone h fit 27 (by decide)),(Wedge.Fifth.gone h fit 29 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1564735) (leaf 1581121)) (.fork (leaf 1613893) (leaf 1630279))) (.fork (.fork (leaf 1663051) (leaf 1695823)) (.fork (leaf 1712209) (.fork (leaf 1728595) (leaf 1777753))))) (.fork (.fork (.fork (leaf 1810525) (leaf 1826911)) (.fork (leaf 1876069) (leaf 1892455))) (.fork (.fork (leaf 1908841) (leaf 1925227)) (.fork (leaf 1941613) (.fork (leaf 1957999) (leaf 1974385)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 30 (by decide)),(Wedge.Fifth.gone h fit 31 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 33 (by decide)),(Wedge.Fifth.gone h fit 34 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 36 (by decide)),(Wedge.Fifth.gone h fit 38 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 39 (by decide)),⟨(Wedge.Fifth.gone h fit 40 (by decide)),(Wedge.Fifth.gone h fit 43 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 45 (by decide)),(Wedge.Fifth.gone h fit 46 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 49 (by decide)),(Wedge.Fifth.gone h fit 50 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 51 (by decide)),(Wedge.Fifth.gone h fit 52 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 53 (by decide)),⟨(Wedge.Fifth.gone h fit 54 (by decide)),(Wedge.Fifth.gone h fit 55 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1990771) (leaf 2007157)) (.fork (leaf 2023543) (leaf 2072701))) (.fork (.fork (leaf 2089087) (leaf 137998441078801)) (.fork (leaf 96217535471641) (.fork (leaf 98416558759961) (leaf 98418035154991))))) (.fork (.fork (.fork (leaf 117109733105711) (leaf 138000722780211)) (.fork (leaf 138000856997941) (leaf 9663807499))) (.fork (.fork (leaf 9664815120) (leaf 12214255627)) (.fork (leaf 12214951990) (.fork (leaf 12885426187) (leaf 12886040640)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 56 (by decide)),(Wedge.Fifth.gone h fit 57 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 58 (by decide)),(Wedge.Fifth.gone h fit 61 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 62 (by decide)),(uniqueC h sub rfl (by decide) 7 60 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 11 22 (by decide)),⟨(uniqueC h sub rfl (by decide) 11 24 (by decide)),(uniqueC h sub rfl (by decide) 22 24 (by decide))⟩⟩⟩⟩,⟨⟨⟨(uniqueC h sub rfl (by decide) 22 41 (by decide)),(uniqueC h sub rfl (by decide) 24 60 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 25 60 (by decide)),(jointC h 4 0 7 0 (by decide))⟩⟩,⟨⟨(jointC h 4 1 7 0 (by decide)),(jointC h 4 0 26 0 (by decide))⟩,⟨(jointC h 4 1 26 0 (by decide)),⟨(jointC h 4 0 31 0 (by decide)),(jointC h 4 1 31 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 13422362635) (leaf 13422911560)) (.fork (leaf 13690830859) (leaf 13691347020))) (.fork (.fork (leaf 13825064971) (leaf 16107044875)) (.fork (leaf 16107266160) (.fork (leaf 9866182672) (leaf 9663963152))))) (.fork (.fork (.fork (leaf 95667175669776) (leaf 98965710602256)) (.fork (leaf 100065222246416) (leaf 105562780467216))) (.fork (.fork (leaf 9664225296) (leaf 109960827043856)) (.fork (leaf 112159850332176) (.fork (leaf 113259361976336) (leaf 116557896908816)))))) :=
  ⟨⟨⟨⟨(jointC h 4 0 35 0 (by decide)),(jointC h 4 1 35 0 (by decide))⟩,⟨(jointC h 4 0 37 0 (by decide)),(jointC h 4 1 37 0 (by decide))⟩⟩,⟨⟨(jointC h 4 0 38 0 (by decide)),(jointC h 4 0 55 0 (by decide))⟩,⟨(jointC h 4 1 55 0 (by decide)),⟨(jointC h 7 0 8 1 (by decide)),(jointC h 7 0 16 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 7 0 22 0 (by decide)),(jointC h 7 0 25 0 (by decide))⟩,⟨(jointC h 7 0 26 0 (by decide)),(jointC h 7 0 31 0 (by decide))⟩⟩,⟨⟨(jointC h 7 0 32 0 (by decide)),(jointC h 7 0 35 0 (by decide))⟩,⟨(jointC h 7 0 37 0 (by decide)),⟨(jointC h 7 0 38 0 (by decide)),(jointC h 7 0 41 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 117657408552976) (leaf 131951059927056)) (.fork (leaf 11678146606) (leaf 12080799796))) (.fork (.fork (leaf 12215017526) (leaf 12886106176)) (.fork (leaf 13422977096) (leaf 13691412556)))) (.fork (.fork (.fork (leaf 13825630286) (leaf 14228283476)) (.fork (leaf 14362501206) (leaf 16107331696))) (.fork (.fork (leaf 12214255651) (leaf 12215148598)) (.fork (leaf 12885426211) (.fork (leaf 12886237248) (leaf 13422362659)))))) :=
  ⟨⟨⟨⟨(jointC h 7 0 42 0 (by decide)),(jointC h 7 0 55 0 (by decide))⟩,⟨(jointC h 8 1 22 0 (by decide)),(jointC h 8 1 25 0 (by decide))⟩⟩,⟨⟨(jointC h 8 1 26 0 (by decide)),(jointC h 8 1 31 0 (by decide))⟩,⟨(jointC h 8 1 35 0 (by decide)),(jointC h 8 1 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 8 1 38 0 (by decide)),(jointC h 8 1 41 0 (by decide))⟩,⟨(jointC h 8 1 42 0 (by decide)),(jointC h 8 1 55 0 (by decide))⟩⟩,⟨⟨(jointC h 16 0 26 0 (by decide)),(jointC h 16 1 26 0 (by decide))⟩,⟨(jointC h 16 0 31 0 (by decide)),⟨(jointC h 16 1 31 0 (by decide)),(jointC h 16 0 35 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 13423108168) (leaf 13690830883)) (.fork (leaf 13691543628) (leaf 13825064995))) (.fork (.fork (leaf 16107044899) (leaf 16107462768)) (.fork (leaf 98967723868206) (.fork (leaf 100067235512366) (leaf 105564793733166))))) (.fork (.fork (.fork (leaf 11677491246) (leaf 109962840309806)) (.fork (leaf 112161863598126) (leaf 113261375242286))) (.fork (.fork (leaf 116559910174766) (leaf 117659421818926)) (.fork (leaf 131953073193006) (.fork (leaf 100067638165556) (leaf 105565196386356)))))) :=
  ⟨⟨⟨⟨(jointC h 16 1 35 0 (by decide)),(jointC h 16 0 37 0 (by decide))⟩,⟨(jointC h 16 1 37 0 (by decide)),(jointC h 16 0 38 0 (by decide))⟩⟩,⟨⟨(jointC h 16 0 55 0 (by decide)),(jointC h 16 1 55 0 (by decide))⟩,⟨(jointC h 22 0 25 0 (by decide)),⟨(jointC h 22 0 26 0 (by decide)),(jointC h 22 0 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 22 0 32 0 (by decide)),(jointC h 22 0 35 0 (by decide))⟩,⟨(jointC h 22 0 37 0 (by decide)),(jointC h 22 0 38 0 (by decide))⟩⟩,⟨⟨(jointC h 22 0 41 0 (by decide)),(jointC h 22 0 42 0 (by decide))⟩,⟨(jointC h 22 0 55 0 (by decide)),⟨(jointC h 25 0 26 0 (by decide)),(jointC h 25 0 31 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 109963242962996) (leaf 112162266251316)) (.fork (leaf 113261777895476) (leaf 131953475846196))) (.fork (.fork (leaf 105565330604086) (leaf 12214362166)) (.fork (leaf 13087719478) (leaf 109963377180726)))) (.fork (.fork (.fork (leaf 112162400469046) (leaf 113261912113206)) (.fork (leaf 116560447045686) (leaf 117659958689846))) (.fork (.fork (leaf 131953610063926) (leaf 12885450816)) (.fork (leaf 13087801408) (.fork (leaf 109964048269376) (leaf 112163071557696)))))) :=
  ⟨⟨⟨⟨(jointC h 25 0 35 0 (by decide)),(jointC h 25 0 37 0 (by decide))⟩,⟨(jointC h 25 0 38 0 (by decide)),(jointC h 25 0 55 0 (by decide))⟩⟩,⟨⟨(jointC h 26 0 31 0 (by decide)),(jointC h 26 0 32 0 (by decide))⟩,⟨(jointC h 26 0 32 1 (by decide)),(jointC h 26 0 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 26 0 37 0 (by decide)),(jointC h 26 0 38 0 (by decide))⟩,⟨(jointC h 26 0 41 0 (by decide)),(jointC h 26 0 42 0 (by decide))⟩⟩,⟨⟨(jointC h 26 0 55 0 (by decide)),(jointC h 31 0 32 0 (by decide))⟩,⟨(jointC h 31 0 32 1 (by decide)),⟨(jointC h 31 0 35 0 (by decide)),(jointC h 31 0 37 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 113262583201856) (leaf 116561118134336)) (.fork (leaf 117660629778496) (leaf 131954281152576))) (.fork (.fork (leaf 13422362691) (leaf 13423370312)) (.fork (leaf 13690830915) (.fork (leaf 13691805772) (leaf 13825065027))))) (.fork (.fork (.fork (leaf 16107044931) (leaf 16107724912)) (.fork (leaf 112163608428616) (leaf 113263120072776))) (.fork (.fork (leaf 116561655005256) (leaf 131954818023496)) (.fork (leaf 113263388508236) (.fork (leaf 131955086458956) (leaf 116562057658446)))))) :=
  ⟨⟨⟨⟨(jointC h 31 0 38 0 (by decide)),(jointC h 31 0 41 0 (by decide))⟩,⟨(jointC h 31 0 42 0 (by decide)),(jointC h 31 0 55 0 (by decide))⟩⟩,⟨⟨(jointC h 32 0 35 0 (by decide)),(jointC h 32 1 35 0 (by decide))⟩,⟨(jointC h 32 0 37 0 (by decide)),⟨(jointC h 32 1 37 0 (by decide)),(jointC h 32 0 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 32 0 55 0 (by decide)),(jointC h 32 1 55 0 (by decide))⟩,⟨(jointC h 35 0 37 0 (by decide)),(jointC h 35 0 38 0 (by decide))⟩⟩,⟨⟨(jointC h 35 0 41 0 (by decide)),(jointC h 35 0 55 0 (by decide))⟩,⟨(jointC h 37 0 38 0 (by decide)),⟨(jointC h 37 0 55 0 (by decide)),(jointC h 38 0 41 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 131955220676686) (leaf 131955623329876)) (.fork (leaf 131955757547606) (leaf 2236427))) (.fork (.fork (leaf 2433035) (leaf 2433163)) (.fork (leaf 2531339) (leaf 2629643)))) (.fork (.fork (.fork (leaf 2629771) (leaf 2891787)) (.fork (leaf 3022859) (leaf 3088395))) (.fork (.fork (leaf 3285003) (leaf 3285131)) (.fork (leaf 3350667) (.fork (leaf 3530891) (leaf 3678219)))))) :=
  ⟨⟨⟨⟨(jointC h 38 0 55 0 (by decide)),(jointC h 41 0 55 0 (by decide))⟩,⟨(jointC h 42 0 55 0 (by decide)),(endpointC h 4 0 7 0 (by decide))⟩⟩,⟨⟨(endpointC h 4 0 19 0 (by decide)),(endpointC h 4 1 19 0 (by decide))⟩,⟨(endpointC h 4 0 25 0 (by decide)),(endpointC h 4 0 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 4 1 31 0 (by decide)),(endpointC h 4 0 47 0 (by decide))⟩,⟨(endpointC h 4 0 55 0 (by decide)),(endpointC h 4 0 59 0 (by decide))⟩⟩,⟨⟨(endpointC h 4 0 7 1 (by decide)),(endpointC h 4 1 7 1 (by decide))⟩,⟨(endpointC h 4 1 11 1 (by decide)),⟨(endpointC h 4 1 22 1 (by decide)),(endpointC h 4 0 31 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3678347) (leaf 3743883)) (.fork (leaf 3776523) (leaf 3776651))) (.fork (.fork (leaf 3793035) (leaf 4071435)) (.fork (leaf 4071563) (.fork (leaf 19932512272) (leaf 21543125008))))) (.fork (.fork (.fork (leaf 22482649104) (leaf 23690608656)) (.fork (leaf 24093261840) (leaf 24764350480))) (.fork (.fork (leaf 25301221392) (leaf 25569656848)) (.fork (leaf 29327753232) (.fork (leaf 30133059600) (leaf 30669930512)))))) :=
  ⟨⟨⟨⟨(endpointC h 4 1 31 1 (by decide)),(endpointC h 4 1 35 1 (by decide))⟩,⟨(endpointC h 4 0 37 1 (by decide)),(endpointC h 4 1 37 1 (by decide))⟩⟩,⟨⟨(endpointC h 4 1 38 1 (by decide)),(endpointC h 4 0 55 1 (by decide))⟩,⟨(endpointC h 4 1 55 1 (by decide)),⟨(endpointC h 7 0 19 0 (by decide)),(endpointC h 7 0 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 7 0 38 0 (by decide)),(endpointC h 7 0 47 0 (by decide))⟩,⟨(endpointC h 7 0 50 0 (by decide)),(endpointC h 7 0 55 0 (by decide))⟩⟩,⟨⟨(endpointC h 7 0 59 0 (by decide)),(endpointC h 7 0 61 0 (by decide))⟩,⟨(endpointC h 7 0 25 1 (by decide)),⟨(endpointC h 7 0 31 1 (by decide)),(endpointC h 7 0 35 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 30938365968) (leaf 33354285072)) (.fork (leaf 2433171) (leaf 2629779))) (.fork (.fork (leaf 2891923) (leaf 3022995)) (.fork (leaf 3088531) (.fork (leaf 3121299) (leaf 3285139))))) (.fork (.fork (.fork (leaf 3350675) (leaf 3580051)) (.fork (leaf 3678355) (leaf 3842195))) (.fork (.fork (leaf 3858579) (leaf 4071571)) (.fork (leaf 2236451) (.fork (leaf 2433059) (leaf 2433187)))))) :=
  ⟨⟨⟨⟨(endpointC h 7 0 37 1 (by decide)),(endpointC h 7 0 55 1 (by decide))⟩,⟨(endpointC h 8 1 19 0 (by decide)),(endpointC h 8 1 31 0 (by decide))⟩⟩,⟨⟨(endpointC h 8 1 47 0 (by decide)),(endpointC h 8 1 55 0 (by decide))⟩,⟨(endpointC h 8 1 59 0 (by decide)),⟨(endpointC h 8 1 61 0 (by decide)),(endpointC h 8 1 7 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 8 1 11 1 (by decide)),(endpointC h 8 1 25 1 (by decide))⟩,⟨(endpointC h 8 1 31 1 (by decide)),(endpointC h 8 1 41 1 (by decide))⟩⟩,⟨⟨(endpointC h 8 1 42 1 (by decide)),(endpointC h 8 1 55 1 (by decide))⟩,⟨(endpointC h 16 0 7 0 (by decide)),⟨(endpointC h 16 0 19 0 (by decide)),(endpointC h 16 1 19 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2531363) (leaf 2629667)) (.fork (leaf 2629795) (leaf 2891811))) (.fork (.fork (leaf 3022883) (leaf 3088419)) (.fork (leaf 3285027) (.fork (leaf 3285155) (leaf 3350691))))) (.fork (.fork (.fork (leaf 3530915) (leaf 3678243)) (.fork (leaf 3678371) (leaf 3743907))) (.fork (.fork (leaf 3776547) (leaf 3776675)) (.fork (leaf 4071459) (.fork (leaf 4071587) (leaf 18322145326)))))) :=
  ⟨⟨⟨⟨(endpointC h 16 0 25 0 (by decide)),(endpointC h 16 0 31 0 (by decide))⟩,⟨(endpointC h 16 1 31 0 (by decide)),(endpointC h 16 0 47 0 (by decide))⟩⟩,⟨⟨(endpointC h 16 0 55 0 (by decide)),(endpointC h 16 0 59 0 (by decide))⟩,⟨(endpointC h 16 0 7 1 (by decide)),⟨(endpointC h 16 1 7 1 (by decide)),(endpointC h 16 1 11 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 16 1 22 1 (by decide)),(endpointC h 16 0 31 1 (by decide))⟩,⟨(endpointC h 16 1 31 1 (by decide)),(endpointC h 16 1 35 1 (by decide))⟩⟩,⟨⟨(endpointC h 16 0 37 1 (by decide)),(endpointC h 16 1 37 1 (by decide))⟩,⟨(endpointC h 16 0 55 1 (by decide)),⟨(endpointC h 16 1 55 1 (by decide)),(endpointC h 22 0 7 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 19932758062) (leaf 20738064430)) (.fork (leaf 21543370798) (leaf 24764596270))) (.fork (.fork (leaf 25301467182) (leaf 25569902638)) (.fork (leaf 26912079918) (leaf 30133305390)))) (.fork (.fork (.fork (leaf 30670176302) (leaf 30938611758)) (.fork (leaf 33354530862) (leaf 18322194484))) (.fork (.fork (leaf 19932807220) (leaf 20335460404)) (.fork (leaf 21543419956) (.fork (leaf 24764645428) (leaf 25301516340)))))) :=
  ⟨⟨⟨⟨(endpointC h 22 0 19 0 (by decide)),(endpointC h 22 0 25 0 (by decide))⟩,⟨(endpointC h 22 0 31 0 (by decide)),(endpointC h 22 0 55 0 (by decide))⟩⟩,⟨⟨(endpointC h 22 0 59 0 (by decide)),(endpointC h 22 0 61 0 (by decide))⟩,⟨(endpointC h 22 0 7 1 (by decide)),(endpointC h 22 0 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 22 0 35 1 (by decide)),(endpointC h 22 0 37 1 (by decide))⟩,⟨(endpointC h 22 0 55 1 (by decide)),(endpointC h 25 0 7 0 (by decide))⟩⟩,⟨⟨(endpointC h 25 0 19 0 (by decide)),(endpointC h 25 0 22 0 (by decide))⟩,⟨(endpointC h 25 0 31 0 (by decide)),⟨(endpointC h 25 0 55 0 (by decide)),(endpointC h 25 0 59 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 26912129076) (leaf 28925394996)) (.fork (leaf 30133354548) (leaf 30938660916))) (.fork (.fork (leaf 33354580020) (leaf 18322210870)) (.fork (leaf 19932823606) (.fork (leaf 20335476790) (leaf 20738129974))))) (.fork (.fork (.fork (leaf 21543436342) (leaf 22482960438)) (.fork (leaf 23690919990) (leaf 24764661814))) (.fork (.fork (leaf 25301532726) (leaf 25569968182)) (.fork (leaf 26106839094) (.fork (leaf 26912145462) (leaf 27449016374)))))) :=
  ⟨⟨⟨⟨(endpointC h 25 0 7 1 (by decide)),(endpointC h 25 0 22 1 (by decide))⟩,⟨(endpointC h 25 0 31 1 (by decide)),(endpointC h 25 0 37 1 (by decide))⟩⟩,⟨⟨(endpointC h 25 0 55 1 (by decide)),(endpointC h 26 0 7 0 (by decide))⟩,⟨(endpointC h 26 0 19 0 (by decide)),⟨(endpointC h 26 0 22 0 (by decide)),(endpointC h 26 0 25 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 26 0 31 0 (by decide)),(endpointC h 26 0 38 0 (by decide))⟩,⟨(endpointC h 26 0 47 0 (by decide)),(endpointC h 26 0 55 0 (by decide))⟩⟩,⟨⟨(endpointC h 26 0 59 0 (by decide)),(endpointC h 26 0 61 0 (by decide))⟩,⟨(endpointC h 26 0 1 1 (by decide)),⟨(endpointC h 26 0 7 1 (by decide)),(endpointC h 26 0 11 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 30133370934) (leaf 30670241846)) (.fork (leaf 30938677302) (leaf 33354596406))) (.fork (.fork (leaf 18322292800) (leaf 18859163712)) (.fork (leaf 19932905536) (leaf 20335558720)))) (.fork (.fork (.fork (leaf 20738211904) (leaf 21543518272)) (.fork (leaf 22885695552) (leaf 23691001920))) (.fork (.fork (leaf 24764743744) (leaf 25301614656)) (.fork (leaf 25570050112) (.fork (leaf 26912227392) (leaf 27449098304)))))) :=
  ⟨⟨⟨⟨(endpointC h 26 0 31 1 (by decide)),(endpointC h 26 0 35 1 (by decide))⟩,⟨(endpointC h 26 0 37 1 (by decide)),(endpointC h 26 0 55 1 (by decide))⟩⟩,⟨⟨(endpointC h 31 0 7 0 (by decide)),(endpointC h 31 0 11 0 (by decide))⟩,⟨(endpointC h 31 0 19 0 (by decide)),(endpointC h 31 0 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 31 0 25 0 (by decide)),(endpointC h 31 0 31 0 (by decide))⟩,⟨(endpointC h 31 0 41 0 (by decide)),(endpointC h 31 0 47 0 (by decide))⟩⟩,⟨⟨(endpointC h 31 0 55 0 (by decide)),(endpointC h 31 0 59 0 (by decide))⟩,⟨(endpointC h 31 0 61 0 (by decide)),⟨(endpointC h 31 0 7 1 (by decide)),(endpointC h 31 0 11 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 28925493312) (leaf 29328146496)) (.fork (leaf 30133452864) (leaf 30670323776))) (.fork (.fork (leaf 30938759232) (leaf 31072976960)) (.fork (leaf 31475630144) (.fork (leaf 33354678336) (leaf 2236483))))) (.fork (.fork (.fork (leaf 2433091) (leaf 2433219)) (.fork (leaf 2531395) (leaf 2629699))) (.fork (.fork (leaf 2629827) (leaf 2744387)) (.fork (leaf 2891843) (.fork (leaf 3022915) (leaf 3088451)))))) :=
  ⟨⟨⟨⟨(endpointC h 31 0 22 1 (by decide)),(endpointC h 31 0 25 1 (by decide))⟩,⟨(endpointC h 31 0 31 1 (by decide)),(endpointC h 31 0 35 1 (by decide))⟩⟩,⟨⟨(endpointC h 31 0 37 1 (by decide)),(endpointC h 31 0 38 1 (by decide))⟩,⟨(endpointC h 31 0 41 1 (by decide)),⟨(endpointC h 31 0 55 1 (by decide)),(endpointC h 32 0 7 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 32 0 19 0 (by decide)),(endpointC h 32 1 19 0 (by decide))⟩,⟨(endpointC h 32 0 25 0 (by decide)),(endpointC h 32 0 31 0 (by decide))⟩⟩,⟨⟨(endpointC h 32 1 31 0 (by decide)),(endpointC h 32 0 38 0 (by decide))⟩,⟨(endpointC h 32 0 47 0 (by decide)),⟨(endpointC h 32 0 55 0 (by decide)),(endpointC h 32 0 59 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3285059) (leaf 3285187)) (.fork (leaf 3350723) (leaf 3530947))) (.fork (.fork (leaf 3678275) (leaf 3678403)) (.fork (leaf 3743939) (leaf 3776579)))) (.fork (.fork (.fork (leaf 3776707) (leaf 3793091)) (.fork (leaf 4071491) (leaf 4071619))) (.fork (.fork (leaf 18322358344) (leaf 19932971080)) (.fork (leaf 20335624264) (.fork (leaf 20738277448) (leaf 21543583816)))))) :=
  ⟨⟨⟨⟨(endpointC h 32 0 7 1 (by decide)),(endpointC h 32 1 7 1 (by decide))⟩,⟨(endpointC h 32 1 11 1 (by decide)),(endpointC h 32 1 22 1 (by decide))⟩⟩,⟨⟨(endpointC h 32 0 31 1 (by decide)),(endpointC h 32 1 31 1 (by decide))⟩,⟨(endpointC h 32 1 35 1 (by decide)),(endpointC h 32 0 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 32 1 37 1 (by decide)),(endpointC h 32 1 38 1 (by decide))⟩,⟨(endpointC h 32 0 55 1 (by decide)),(endpointC h 32 1 55 1 (by decide))⟩⟩,⟨⟨(endpointC h 35 0 7 0 (by decide)),(endpointC h 35 0 19 0 (by decide))⟩,⟨(endpointC h 35 0 22 0 (by decide)),⟨(endpointC h 35 0 25 0 (by decide)),(endpointC h 35 0 31 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 24764809288) (leaf 25301680200)) (.fork (leaf 25570115656) (leaf 26912292936))) (.fork (.fork (leaf 28925558856) (leaf 30133518408)) (.fork (leaf 30938824776) (.fork (leaf 33354743880) (leaf 19933003852))))) (.fork (.fork (.fork (leaf 20335657036) (leaf 20738310220)) (.fork (leaf 20872527948) (leaf 21543616588))) (.fork (.fork (leaf 24764842060) (leaf 26912325708)) (.fork (leaf 28925591628) (.fork (leaf 30133551180) (leaf 33354776652)))))) :=
  ⟨⟨⟨⟨(endpointC h 35 0 55 0 (by decide)),(endpointC h 35 0 59 0 (by decide))⟩,⟨(endpointC h 35 0 61 0 (by decide)),(endpointC h 35 0 7 1 (by decide))⟩⟩,⟨⟨(endpointC h 35 0 22 1 (by decide)),(endpointC h 35 0 31 1 (by decide))⟩,⟨(endpointC h 35 0 37 1 (by decide)),⟨(endpointC h 35 0 55 1 (by decide)),(endpointC h 37 0 19 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 37 0 22 0 (by decide)),(endpointC h 37 0 25 0 (by decide))⟩,⟨(endpointC h 37 0 26 0 (by decide)),(endpointC h 37 0 31 0 (by decide))⟩⟩,⟨⟨(endpointC h 37 0 55 0 (by decide)),(endpointC h 37 0 7 1 (by decide))⟩,⟨(endpointC h 37 0 22 1 (by decide)),⟨(endpointC h 37 0 31 1 (by decide)),(endpointC h 37 0 55 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 19933020238) (leaf 20738326606)) (.fork (leaf 21543632974) (leaf 24764858446))) (.fork (.fork (leaf 25301729358) (leaf 25570164814)) (.fork (leaf 26912342094) (.fork (leaf 30133567566) (leaf 30938873934))))) (.fork (.fork (.fork (leaf 33354793038) (leaf 19933069396)) (.fork (leaf 21543682132) (leaf 26912391252))) (.fork (.fork (leaf 30133616724) (leaf 30938923092)) (.fork (leaf 33354842196) (.fork (leaf 19933085782) (leaf 21543698518)))))) :=
  ⟨⟨⟨⟨(endpointC h 38 0 19 0 (by decide)),(endpointC h 38 0 25 0 (by decide))⟩,⟨(endpointC h 38 0 31 0 (by decide)),(endpointC h 38 0 55 0 (by decide))⟩⟩,⟨⟨(endpointC h 38 0 59 0 (by decide)),(endpointC h 38 0 61 0 (by decide))⟩,⟨(endpointC h 38 0 7 1 (by decide)),⟨(endpointC h 38 0 31 1 (by decide)),(endpointC h 38 0 37 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 38 0 55 1 (by decide)),(endpointC h 41 0 19 0 (by decide))⟩,⟨(endpointC h 41 0 31 0 (by decide)),(endpointC h 41 0 7 1 (by decide))⟩⟩,⟨⟨(endpointC h 41 0 31 1 (by decide)),(endpointC h 41 0 37 1 (by decide))⟩,⟨(endpointC h 41 0 55 1 (by decide)),⟨(endpointC h 42 0 19 0 (by decide)),(endpointC h 42 0 31 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 26912407638) (leaf 30133633110)) (.fork (leaf 30938939478) (leaf 33354858582))) (.fork (.fork (leaf 18322686064) (leaf 19933298800)) (.fork (leaf 20335951984) (.fork (leaf 20738605168) (leaf 21543911536))))) (.fork (.fork (.fork (leaf 25302007920) (leaf 25570443376)) (.fork (leaf 26912620656) (leaf 27449491568))) (.fork (.fork (leaf 29328539760) (leaf 30133846128)) (.fork (leaf 30670717040) (.fork (leaf 30939152496) (leaf 33355071600)))))) :=
  ⟨⟨⟨⟨(endpointC h 42 0 7 1 (by decide)),(endpointC h 42 0 31 1 (by decide))⟩,⟨(endpointC h 42 0 37 1 (by decide)),(endpointC h 42 0 55 1 (by decide))⟩⟩,⟨⟨(endpointC h 55 0 7 0 (by decide)),(endpointC h 55 0 19 0 (by decide))⟩,⟨(endpointC h 55 0 22 0 (by decide)),⟨(endpointC h 55 0 25 0 (by decide)),(endpointC h 55 0 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 55 0 59 0 (by decide)),(endpointC h 55 0 61 0 (by decide))⟩,⟨(endpointC h 55 0 7 1 (by decide)),(endpointC h 55 0 11 1 (by decide))⟩⟩,⟨⟨(endpointC h 55 0 25 1 (by decide)),(endpointC h 55 0 31 1 (by decide))⟩,⟨(endpointC h 55 0 35 1 (by decide)),⟨(endpointC h 55 0 37 1 (by decide)),(endpointC h 55 0 55 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 72018481422339) (leaf 72020360470531)) (.fork (leaf 72022507954179) (leaf 638797008801739530532833755139))) (.fork (.fork (leaf 4210947) (leaf 4243715)) (.fork (leaf 4268551) (leaf 4276483)))) (.fork (.fork (.fork (leaf 4301323) (leaf 4309251)) (.fork (leaf 4334095) (leaf 4342019))) (.fork (.fork (leaf 4366867) (leaf 4374787)) (.fork (leaf 4399639) (.fork (leaf 7147429601283) (leaf 11545476112387)))))) (.fork (.fork (.fork (.fork (leaf 37933755179011) (leaf 37934023614467)) (.fork (leaf 37934560485379) (leaf 8246941245443))) (.fork (.fork (leaf 21441080778755) (leaf 39033266823171)) (.fork (leaf 21441483431939) (.fork (leaf 13745036271623) (leaf 22541129293831))))) (.fork (.fork (.fork (leaf 22541666164743) (leaf 13745036271621)) (.fork (leaf 22541129293829) (leaf 22541666164741))) (.fork (.fork (leaf 22541666230281) (leaf 653673446876986924340606976004)) (.fork (leaf 4227337) (.fork (leaf 4342025) (leaf 14844279480323))))))) (.fork (.fork (.fork (.fork (.fork (leaf 14844413698051) (leaf 41233498071043)) (.fork (leaf 24740152582149) (leaf 24740957921293))) (.fork (.fork (leaf 25839664226311) (leaf 43431850270727)) (.fork (leaf 25840603766799) (leaf 43433863553039)))) (.fork (.fork (.fork (leaf 43433863667727) (leaf 668530540958600925356459376646)) (.fork (leaf 668530540958528860065840054278) (leaf 668530539777937239348428750854))) (.fork (.fork (leaf 44535522664463) (leaf 61028197326863)) (.fork (leaf 4210959) (.fork (leaf 4260111) (leaf 4292879)))))) (.fork (.fork (.fork (.fork (leaf 4342031) (leaf 79716807745545)) (.fork (leaf 673482905652448238364382035976) (leaf 673482905652448238364382052360))) (.fork (.fork (leaf 673482905652448238364382052364) (leaf 673482905652448230117843501064)) (.fork (leaf 673482905652376172523805573128) (.fork (leaf 673482904471784551806394269704) (leaf 53331750035473))))) (.fork (.fork (.fork (leaf 4227345) (leaf 4292881)) (.fork (leaf 4342033) (leaf 4374801))) (.fork (.fork (leaf 46731190542357) (leaf 46730922074117)) (.fork (leaf 46732801155093) (.fork (leaf 46731190509573) (leaf 46732801187861)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46732801122309) (leaf 683387635040034771392100712452)) (.fork (leaf 683387633859443150674689409028) (leaf 4227349))) (.fork (.fork (leaf 4276501) (leaf 4325653)) (.fork (leaf 4342037) (leaf 688339999733882083300511727622)))) (.fork (.fork (.fork (leaf 65426780774423) (leaf 4325655)) (.fork (leaf 84114854322197) (leaf 84118612418581))) (.fork (.fork (leaf 48930482233353) (leaf 84114854322185)) (.fork (leaf 84118612484121) (.fork (leaf 84118612418569) (leaf 693273020434023940974270644232)))))) (.fork (.fork (.fork (.fork (leaf 698225385127853240133640929290) (leaf 4210971)) (.fork (leaf 4292891) (leaf 4325659))) (.fork (.fork (leaf 4342043) (leaf 18143888236565)) (.fork (leaf 51129505521691) (.fork (leaf 33537051025429) (leaf 51129237069845))))) (.fork (.fork (.fork (leaf 703197093815532109814848192524) (leaf 4342045)) (.fork (leaf 34636831121435) (leaf 34636696870927))) (.fork (.fork (leaf 52228882915343) (leaf 53328528793625)) (.fork (leaf 35736342749201) (.fork (leaf 53328528793617) (leaf 53330676293663))))))) (.fork (.fork (.fork (.fork (.fork (leaf 53328528777241) (leaf 53328528777233)) (.fork (leaf 53330676293661) (leaf 35736342700049))) (.fork (.fork (leaf 53328528744465) (leaf 53330676293657)) (.fork (leaf 53330676293649) (leaf 54428308889603)))) (.fork (.fork (.fork (leaf 54428443107331) (leaf 54429248413699)) (.fork (leaf 29140078370853) (leaf 24741763391493))) (.fork (.fork (leaf 55528357437477) (leaf 29140078338053)) (.fork (leaf 55528894341157) (.fork (leaf 30239724216359) (leaf 25841275035655)))))) (.fork (.fork (.fork (.fork (leaf 56628003282983) (leaf 30239321546759)) (.fork (leaf 56628540153895) (leaf 31339772715047))) (.fork (.fork (leaf 34638307647527) (leaf 57727112241161)) (.fork (leaf 57728185999397) (.fork (leaf 57727112224777) (leaf 732911281978543932467369508872))))) (.fork (.fork (.fork (leaf 732911281978543932467369525256) (leaf 732911281978543928618877485064)) (.fork (leaf 732911281978507899821858521096) (leaf 732911281978543932467369525284))) (.fork (.fork (leaf 732911280207620468745741565960) (leaf 66527500378153)) (.fork (leaf 4227369) (.fork (leaf 4260137) (leaf 4276521))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4309289) (leaf 4358441)) (.fork (leaf 4374825) (leaf 32438747504683))) (.fork (.fork (leaf 58827026571307) (leaf 95111044505643)) (.fork (leaf 95110776053797) (leaf 95111849812011)))) (.fork (.fork (.fork (leaf 95110776053773) (leaf 95115071037483)) (.fork (leaf 95111044505637) (leaf 95111849844781))) (.fork (.fork (leaf 95111044505613) (leaf 95115071070253)) (.fork (leaf 95111849812005) (.fork (leaf 95110776004621) (leaf 95115071037477)))))) (.fork (.fork (.fork (.fork (leaf 95111849811981) (leaf 95115071168557)) (.fork (leaf 95115071037453) (leaf 742796666782183246296282071052))) (.fork (.fork (leaf 4243757) (leaf 4309293)) (.fork (leaf 25841409253391) (.fork (leaf 61026049810471) (leaf 34637770711055))))) (.fork (.fork (.fork (leaf 61027123585063) (leaf 96210421866511)) (.fork (leaf 747768376060085867642511212558) (leaf 747768376060085868192602570766))) (.fork (.fork (leaf 747768376060085868192602603534) (leaf 747768376060022817247728025614)) (.fork (leaf 747768376060085868192602603558) (.fork (leaf 747768374289135386171611070478) (leaf 4210991))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4358447) (leaf 26941189365801)) (.fork (leaf 35737416622125) (leaf 26941189365777))) (.fork (.fork (leaf 62125695688749) (leaf 35737416605737)) (.fork (leaf 26941055115281) (leaf 62125695672361)))) (.fork (.fork (.fork (leaf 35737416605713) (leaf 62126769446957)) (.fork (leaf 62125695672337) (leaf 32439284441139))) (.fork (.fork (leaf 63225610018867) (leaf 757673105447744466510940487698)) (.fork (leaf 31339772813363) (.fork (leaf 4210995) (leaf 4276531)))))) (.fork (.fork (.fork (.fork (leaf 762625470141591779518863147028) (leaf 762625470141591777869394378772)) (.fork (leaf 762625470141573763470884896788) (leaf 762625470141591779518863261716))) (.fork (.fork (leaf 762625470141591779518863261732) (leaf 762606125262424593148619816980)) (.fork (leaf 66528305684533) (.fork (leaf 4227381) (leaf 4243765))))) (.fork (.fork (.fork (leaf 4276533) (leaf 4325685)) (.fork (leaf 4358453) (leaf 65425170161715))) (.fork (.fork (leaf 65424633258023) (leaf 65425170161703)) (.fork (leaf 767577834835439091427274276902) (.fork (leaf 767577832769376733023948816406) (leaf 35738356228151)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66528439902263) (leaf 35737953558581)) (.fork (leaf 31339772813353) (leaf 66524279136309))) (.fork (.fork (leaf 35737953558569) (leaf 66524816023607)) (.fork (leaf 31339772715033) (leaf 66524279136297)))) (.fork (.fork (.fork (leaf 66524279136281) (leaf 35737953542185)) (.fork (leaf 66524816023605) (leaf 31339638497305))) (.fork (.fork (leaf 66524279119913) (leaf 66524279119897)) (.fork (leaf 35737953443865) (.fork (leaf 66524816023593) (leaf 66524816023577)))))) (.fork (.fork (.fork (.fork (leaf 66524279021593) (leaf 34638710399003)) (.fork (leaf 67624059232283) (leaf 67624193450011))) (.fork (.fork (leaf 67623924949019) (leaf 67623924883483)) (.fork (leaf 35738222026797) (.fork (leaf 33539064504365) (leaf 68723570860077))))) (.fork (.fork (.fork (leaf 35738221977645) (leaf 35738221912093)) (.fork (leaf 68723839311917) (leaf 68723570810925))) (.fork (.fork (leaf 68723570745373) (leaf 35738356244535)) (.fork (leaf 35738356244527) (.fork (leaf 35738356211759) (leaf 35738356146207))))))) (.fork (.fork (.fork (.fork (.fork (leaf 787387293610796814962434359326) (leaf 4211007)) (.fork (leaf 792339658304644127970357018656) (leaf 792339658304644129069868646432))) (.fork (.fork (leaf 792339658304644129070137081888) (leaf 792339658304644129070137147424)) (.fork (leaf 792339658304644129070137147440) (.fork (leaf 792339655980340863884071403552) (leaf 4227393))))) (.fork (.fork (.fork (leaf 4260161) (leaf 4292929)) (.fork (leaf 4325697) (leaf 4358465))) (.fork (.fork (leaf 4374849) (leaf 4399639)) (.fork (leaf 54430456635395) (.fork (leaf 54430590853123) (leaf 54430859288579)))))) (.fork (.fork (.fork (.fork (leaf 54431396159491) (leaf 802244386511778662864833232900)) (.fork (leaf 802244385921482852506127581188) (leaf 4342085))) (.fork (.fork (leaf 4391237) (leaf 807196751205662003570263212038)) (.fork (leaf 4211015) (.fork (leaf 817101480593356629586108497930) (leaf 4211019))))) (.fork (.fork (.fork (leaf 4309323) (leaf 44535523139655)) (.fork (leaf 43435743043599) (leaf 827006209981051255601953816590))) (.fork (.fork (leaf 827006209981051255601953849358) (leaf 827006209980988204657079271438)) (.fork (leaf 827006209390692394298373619726) (.fork (leaf 53332689952847) (leaf 62129856716879)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211023) (leaf 62128917192783)) (.fork (leaf 53331750412305) (leaf 62127843434513))) (.fork (.fork (leaf 62128917192721) (leaf 831958574674831012416107118608)) (.fork (leaf 4342097) (leaf 836910939368709853920291733522)))) (.fork (.fork (.fork (leaf 4325715) (leaf 51133264076821)) (.fork (leaf 841863304062557166928214507540) (leaf 841863304062557166928214507588))) (.fork (.fork (leaf 66528305946709) (leaf 4342101)) (.fork (leaf 65427317907539) (.fork (leaf 65427317907479) (leaf 53332690018391)))))) (.fork (.fork (.fork (.fork (leaf 66528440164439) (leaf 66526426882133)) (.fork (leaf 66526963769431) (leaf 66526426882073))) (.fork (.fork (leaf 66526963769429) (leaf 66526426865689)) (.fork (leaf 66526963769369) (.fork (leaf 52233044189211) (leaf 67626206978075))))) (.fork (.fork (.fork (leaf 52232909905947) (leaf 52232909840411)) (.fork (leaf 67626341195803) (leaf 67626072694811))) (.fork (.fork (leaf 67626072629275) (leaf 53332555817045)) (.fork (leaf 68725987057749) (.fork (leaf 68725987057693) (leaf 68725718556701))))))) (.fork (.fork (.fork (.fork (.fork (leaf 53332690034775) (leaf 53332690034767)) (.fork (leaf 53332690001999) (leaf 53332690001951))) (.fork (.fork (leaf 69825498701903) (leaf 866625127531762202371785605150)) (.fork (leaf 4292959) (leaf 53332690051161)))) (.fork (.fork (.fork (leaf 53332690018337) (leaf 53332555800657)) (.fork (leaf 53332555800609) (leaf 53332555735073))) (.fork (.fork (leaf 53332287299617) (leaf 871577492225609515379708264480)) (.fork (leaf 871577492225609516479219892256) (.fork (leaf 871577492225609516479488327712) (leaf 871577492225609516479488393248)))))) (.fork (.fork (.fork (.fork (leaf 871577492225609516479488393296) (leaf 4227425)) (.fork (leaf 4260193) (leaf 4325729))) (.fork (.fork (leaf 4342113) (leaf 4366867)) (.fork (leaf 4391265) (.fork (leaf 876496006111077417330701516834) (leaf 4211043))))) (.fork (.fork (.fork (leaf 4243811) (leaf 4276579)) (.fork (leaf 4358499) (leaf 4391267))) (.fork (.fork (leaf 59930430972003) (leaf 64328477483107)) (.fork (leaf 881482221023039860632889884708) (.fork (leaf 4243813) (leaf 4391269)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 61029942616163) (leaf 57731273482279)) (.fork (leaf 65428391780451) (leaf 61029808365639))) (.fork (.fork (leaf 61029808365607) (leaf 65427854876711)) (.fork (leaf 56631493189671) (leaf 886434585716887172541300916262)))) (.fork (.fork (.fork (leaf 66528037642343) (leaf 62129454243881)) (.fork (leaf 66527500754985) (leaf 66528037642341))) (.fork (.fork (leaf 62129454227497) (leaf 66527500738601)) (.fork (leaf 66528037642281) (.fork (leaf 67627415068771) (leaf 67627146567755)))))) (.fork (.fork (.fork (.fork (leaf 67627146567723) (leaf 62129722712109)) (.fork (leaf 68726792478765) (leaf 62129722662957))) (.fork (.fork (leaf 68727060930605) (leaf 68726792429613)) (.fork (leaf 69826572574827) (.fork (leaf 62129856929839) (leaf 69826572574823))))) (.fork (.fork (.fork (leaf 62129856897071) (leaf 62129856700463)) (.fork (leaf 61030076637231) (leaf 61029808201775))) (.fork (.fork (leaf 69826438094895) (leaf 906244044492244896076461097006)) (.fork (leaf 906244044492249402425135972398) (.fork (leaf 906244044492249402425136169006) (leaf 4211055))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4260207) (leaf 4292975)) (.fork (leaf 911196409186092209084383756336) (leaf 911196409186092210183895384112))) (.fork (.fork (leaf 911196409186092210184163819568) (leaf 911196408632676376074215096368)) (.fork (leaf 911196409186092210184164016176) (.fork (leaf 911196409186092210184164016208) (leaf 4227441))))) (.fork (.fork (.fork (leaf 4260209) (leaf 4292977)) (.fork (leaf 4309361) (leaf 4334095))) (.fork (.fork (leaf 4358513) (leaf 4391281)) (.fork (leaf 65428794531939) (.fork (leaf 67627817787491) (leaf 67627952005219)))))) (.fork (.fork (.fork (.fork (leaf 65428660183123) (leaf 65428660183091)) (.fork (leaf 67627683438643) (leaf 68727597867123))) (.fork (.fork (leaf 66528306159669) (leaf 68727329415221)) (.fork (leaf 68727597867109) (.fork (leaf 68727597867093) (leaf 68727597867061))))) (.fork (.fork (.fork (leaf 66528306044981) (leaf 66528305913909)) (.fork (leaf 68727329300565) (leaf 68727329300533))) (.fork (.fork (leaf 68727329169461) (leaf 66528440377431)) (.fork (leaf 66528440377399) (.fork (leaf 69827109511255) (leaf 66528440279127))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66528440279095) (leaf 66528440148023)) (.fork (leaf 926053502972486242928262037558) (leaf 4211063))) (.fork (.fork (leaf 4276599) (leaf 4358519)) (.fork (leaf 66528306077785) (leaf 931005867666333555936184696888)))) (.fork (.fork (.fork (leaf 931005867666333557035696324664) (leaf 931005867408065628105368862776)) (.fork (leaf 931005867666333557036501631032) (leaf 931005867666333557036501762104))) (.fork (.fork (leaf 931005867666333557036501762136) (leaf 4227449)) (.fork (leaf 4260217) (.fork (leaf 4276601) (leaf 4301323)))))) (.fork (.fork (.fork (.fork (leaf 4325753) (leaf 4358521)) (.fork (leaf 4391289) (leaf 68727732068443))) (.fork (.fork (leaf 68727732068411) (leaf 137997098901619)) (.fork (leaf 68727732002907) (.fork (leaf 68727732002875) (leaf 137997098901611))))) (.fork (.fork (.fork (leaf 137997098901595) (leaf 137997098901563)) (.fork (leaf 940910596906454227163330347068) (leaf 4243837))) (.fork (.fork (leaf 4268551) (leaf 4292989)) (.fork (leaf 4325757) (.fork (leaf 4358525) (leaf 4391293))))))) (.fork (.fork (.fork (.fork (.fork (leaf 69827243729007) (leaf 69827243728991)) (.fork (leaf 69827243728959) (leaf 69827243663423))) (.fork (.fork (leaf 4235779) (leaf 955748349207967563039883952259)) (.fork (leaf 4407683) (leaf 4432411)))) (.fork (.fork (.fork (leaf 4440451) (leaf 4473219)) (.fork (leaf 4505987) (leaf 4538755))) (.fork (.fork (leaf 4571523) (leaf 960700713901814876047806603268)) (.fork (leaf 4473221) (.fork (leaf 4505989) (leaf 4538757)))))) (.fork (.fork (.fork (.fork (leaf 4571525) (leaf 83022322917507)) (.fork (leaf 109410601984131) (leaf 83022725570691))) (.fork (.fork (leaf 109411004637315) (leaf 109411541508227)) (.fork (leaf 109412615250051) (.fork (leaf 965653078595662189055595044870) (leaf 4473223))))) (.fork (.fork (.fork (leaf 84122371432583) (leaf 110510650499207)) (.fork (leaf 110511187370119) (leaf 84122371432581))) (.fork (.fork (leaf 110510650499205) (leaf 110511187370117)) (.fork (leaf 110511187435657) (.fork (leaf 119310501748873) (leaf 85221748859011)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 111610833232003) (leaf 95117487743109)) (.fork (leaf 95118293082253) (leaf 112711552868493))) (.fork (.fork (leaf 112711552835717) (leaf 112711552966797)) (.fork (leaf 87420906365063) (leaf 96216999387271)))) (.fork (.fork (.fork (leaf 113809185431687) (leaf 113810124972175)) (.fork (leaf 113811198713999) (leaf 113811198697607))) (.fork (.fork (leaf 985462537371051437238592258062) (leaf 985462536780692576485103419406)) (.fork (leaf 4407695) (.fork (leaf 4489615) (leaf 79724190703633)))))) (.fork (.fork (.fork (.fork (leaf 990414902064898750246514917392) (leaf 990414902064898750246649135120)) (.fork (leaf 990414902064898750246649167888) (leaf 990414902064831194602836918288))) (.fork (.fork (leaf 990414901474535384244131266576) (leaf 990414902064898750246649168008)) (.fork (leaf 4424081) (.fork (leaf 4489617) (leaf 4506001))))) (.fork (.fork (.fork (leaf 4538769) (leaf 4571537)) (.fork (leaf 85222151577731) (leaf 85222285795459))) (.fork (.fork (leaf 98416693764227) (leaf 116008879808643)) (.fork (leaf 117108525703317) (.fork (leaf 99516071190661) (leaf 117108257235077))))))) (.fork (.fork (.fork (.fork (.fork (leaf 117110136316053) (leaf 117110136348821)) (.fork (leaf 117110136283269) (leaf 101716973527189))) (.fork (.fork (leaf 134704470073493) (leaf 118208171548823)) (.fork (leaf 118207768879239) (.fork (leaf 1005271996146404660473263865878) (leaf 119311441272983))))) (.fork (.fork (.fork (leaf 4456855) (leaf 101715094347801)) (.fork (leaf 1010224360840251973481186525208) (leaf 1010224360840251973481320742936))) (.fork (.fork (leaf 1010224360840251973481320841240) (leaf 1010224359954776731096469012504)) (.fork (leaf 1010214688548219814063071363096) (.fork (leaf 4424089) (leaf 4473241)))))) (.fork (.fork (.fork (.fork (leaf 4522393) (leaf 1015176725534081272640691126410)) (.fork (leaf 4407707) (leaf 4489627))) (.fork (.fork (leaf 4522395) (leaf 4538779)) (.fork (leaf 1020129090227928585098253926428) (.fork (leaf 4489629) (leaf 4522397))))) (.fork (.fork (.fork (leaf 87421577519247) (leaf 105014032031887)) (.fork (leaf 124805778268291) (leaf 99517413499013))) (.fork (.fork (leaf 125906229502117) (leaf 125905692565637)) (.fork (leaf 1044890913106860332580175134758) (.fork (leaf 4407719) (leaf 4555175))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 102816082665643) (leaf 129204361732267)) (.fork (leaf 95119232770093) (leaf 103915460059181))) (.fork (.fork (leaf 95119232573485) (leaf 130303739125805)) (.fork (leaf 97318390243373) (leaf 103915728511021)))) (.fork (.fork (.fork (leaf 97318390046765) (leaf 130304007577645)) (.fork (leaf 103915460010029) (leaf 95118829920301))) (.fork (.fork (leaf 130303739076653) (leaf 103915459813421)) (.fork (leaf 130304812884013) (.fork (leaf 130303738880045) (leaf 1064700371882249584611597336622)))))) (.fork (.fork (.fork (.fork (leaf 1064700371882249584611865772078) (leaf 1064700371365736244199323451438)) (.fork (leaf 1064700371882249584611865968686) (leaf 4407727))) (.fork (.fork (leaf 4489647) (leaf 4555183)) (.fork (leaf 106114751783085) (.fork (leaf 97318524526737) (leaf 132503030849709))))) (.fork (.fork (.fork (leaf 97318390276241) (leaf 132503030833321)) (.fork (leaf 106114751766673) (leaf 132504104607917))) (.fork (.fork (leaf 132503030833297) (leaf 133603213615283)) (.fork (leaf 134702591025205) (.fork (leaf 1079557465668652625654730358836) (leaf 1079557465668639113206580805684))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1079557465521065160616904392756) (leaf 1079557465668652625655669882932)) (.fork (leaf 1079540540559590555808458506292) (leaf 4473269))) (.fork (.fork (leaf 106115288703129) (leaf 101716973658265)) (.fork (leaf 1089462195056333739223231561784) (leaf 4473273)))) (.fork (.fork (.fork (leaf 4522425) (leaf 106115557187757)) (.fork (leaf 106115557138605) (leaf 106115557073053))) (.fork (.fork (leaf 103915996946589) (leaf 106115691405487)) (.fork (leaf 140200686117051) (.fork (leaf 106115691307167) (leaf 140200686117039)))))) (.fork (.fork (.fork (.fork (leaf 140200551866543) (leaf 141304358510783)) (.fork (leaf 1109271653573446052925511303232) (leaf 1109271653573455060124766044224))) (.fork (.fork (leaf 1109271653573455062323789299776) (leaf 1109271653573455062324326170688)) (.fork (leaf 1109271653573455062324326301760) (.fork (leaf 1109252612881106658073752371264) (leaf 4424129))))) (.fork (.fork (.fork (leaf 4489665) (leaf 4522433)) (.fork (leaf 4555201) (leaf 4571585))) (.fork (.fork (leaf 4596271) (leaf 124807791796355)) (.fork (leaf 124807926014083) (.fork (leaf 124808194449539) (leaf 117111747322053)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 125907840344261) (leaf 112713432342661)) (.fork (leaf 117111478853765) (leaf 125908377247941))) (.fork (.fork (leaf 117111747289221) (leaf 114912724066501)) (.fork (leaf 119311307448517) (leaf 121510330736837)))) (.fork (.fork (.fork (leaf 118211393167559) (leaf 127007486189767)) (.fork (leaf 113812943986823) (leaf 118210990497927))) (.fork (.fork (leaf 114912858284231) (leaf 128106595147913)) (.fork (leaf 1129071441495734758279226654792) (.fork (leaf 1129071441495734758279360872520) (leaf 1129071441495703231432567619656)))))) (.fork (.fork (.fork (.fork (leaf 1129071441200555326253214793800) (leaf 1129066605497276867736515969096)) (.fork (leaf 1129071441495734758279361364040) (leaf 132506789224649))) (.fork (.fork (leaf 4424137) (leaf 4473289)) (.fork (leaf 4506057) (.fork (leaf 4587977) (leaf 120410416455883))))) (.fork (.fork (.fork (leaf 129206509478091) (leaf 1134023806189564056888371396682)) (.fork (leaf 114912858317003) (leaf 4407755))) (.fork (.fork (leaf 4489675) (leaf 4587979)) (.fork (leaf 1138976170883411369896294056012) (.fork (leaf 1138976170883397857448144502860) (leaf 1138976170883411369896696709196))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1138976170440675999679115264076) (leaf 1138971334737397541162416439372)) (.fork (leaf 1138976170883411369896697167948) (leaf 4424141))) (.fork (.fork (leaf 4440525) (leaf 4489677)) (.fork (leaf 4538829) (.fork (leaf 4587981) (leaf 113813078204559))))) (.fork (.fork (.fork (leaf 131405532717199) (leaf 1143928535577245169356555534414)) (.fork (leaf 1143928535577249675704961974350) (leaf 1143928535577249675705230409806))) (.fork (.fork (leaf 1143928535577249675705230868558) (leaf 132507191877839)) (.fork (leaf 4407759) (.fork (leaf 114912858317001) (leaf 132505178595533)))))) (.fork (.fork (.fork (.fork (leaf 114912858316945) (leaf 132505178595529)) (.fork (leaf 114912858284177) (leaf 132505178595473))) (.fork (.fork (leaf 132505178579145) (leaf 114912724066449)) (.fork (leaf 132505178579089) (.fork (leaf 132505178546321) (leaf 120410953392339))))) (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 1158785629216065251710269030484)) (.fork (leaf 1158778375661147563935220793428) (leaf 1158785629363652716749034913876))) (.fork (.fork (leaf 4473301) (leaf 118211661586583)) (.fork (leaf 1163737993836125587323841855574) (.fork (leaf 119311441764553) (leaf 119311441764505))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 119311441666201) (leaf 119311307448473)) (.fork (leaf 121510733373595) (leaf 138003407790235))) (.fork (.fork (leaf 121510733455565) (leaf 121510330736797)) (.fork (leaf 140202699579599) (leaf 140202699514015)))) (.fork (.fork (.fork (leaf 4563499) (leaf 127008962797667)) (.fork (leaf 129207986053219) (leaf 1193447346517305449837751713954))) (.fork (.fork (leaf 4407779) (leaf 4555235)) (.fork (leaf 4588003) (.fork (leaf 1198399711211152762293703704676) (leaf 4588005)))))) (.fork (.fork (.fork (.fork (leaf 128108608643271) (leaf 128108608643239)) (.fork (leaf 127008828350631) (leaf 132506789404873))) (.fork (.fork (leaf 132506789388489) (leaf 128108474212521)) (.fork (leaf 132506789159081) (.fork (leaf 1208304440598833874761887842408) (leaf 1208304440598833875861399470184))))) (.fork (.fork (.fork (leaf 1208304440598833875863278518376) (leaf 4473321)) (.fork (leaf 131407411962059) (leaf 138004481728715))) (.fork (.fork (leaf 130307900154029) (leaf 132507057823917)) (.fork (leaf 139104396091565) (.fork (leaf 132507057627309) (leaf 130307497500845))))))) (.fork (.fork (.fork (.fork (.fork (leaf 140203907735787) (leaf 132507192090799)) (.fork (leaf 140203907735783) (leaf 140203907735759))) (.fork (.fork (leaf 140203907735727) (leaf 132507191861423)) (.fork (leaf 140203773255855) (leaf 141304358904047)))) (.fork (.fork (.fork (leaf 1228113899115946189564484649072) (leaf 1228113899115955196763739390064)) (.fork (leaf 1228113899115955198962762645616) (leaf 1228109365533442170262822191216))) (.fork (.fork (leaf 1228113899115955198964373258352) (leaf 1228113899115955198964373520496)) (.fork (leaf 4424177) (.fork (leaf 4456945) (leaf 4489713)))))) (.fork (.fork (.fork (.fork (leaf 4506097) (leaf 4530727)) (.fork (leaf 4555249) (leaf 4588017))) (.fork (.fork (leaf 134706483716307) (leaf 134706483601589)) (.fork (leaf 134705544077493) (.fork (leaf 1238016210762704572061983342708) (leaf 4473333))))) (.fork (.fork (.fork (leaf 4497955) (leaf 140204713140347)) (.fork (leaf 140204578857083) (leaf 140204578791611))) (.fork (.fork (leaf 140204578791547) (leaf 140204578660475)) (.fork (leaf 140204578398331) (.fork (leaf 141304359002363) (leaf 4465183)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4432411) (leaf 141304358904001)) (.fork (leaf 1089541) (leaf 1105927))) (.fork (.fork (leaf 1122313) (leaf 1155085)) (.fork (leaf 1171471) (leaf 1220629)))) (.fork (.fork (.fork (leaf 1237015) (leaf 1286173)) (.fork (leaf 1302559) (leaf 1351717))) (.fork (.fork (leaf 1368103) (leaf 1384489)) (.fork (leaf 1450033) (.fork (leaf 1515577) (leaf 1548349)))))) (.fork (.fork (.fork (.fork (leaf 1564735) (leaf 1581121)) (.fork (leaf 1613893) (leaf 1630279))) (.fork (.fork (leaf 1663051) (leaf 1695823)) (.fork (leaf 1712209) (.fork (leaf 1728595) (leaf 1777753))))) (.fork (.fork (.fork (leaf 1810525) (leaf 1826911)) (.fork (leaf 1876069) (leaf 1892455))) (.fork (.fork (leaf 1908841) (leaf 1925227)) (.fork (leaf 1941613) (.fork (leaf 1957999) (leaf 1974385))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1990771) (leaf 2007157)) (.fork (leaf 2023543) (leaf 2072701))) (.fork (.fork (leaf 2089087) (leaf 137998441078801)) (.fork (leaf 96217535471641) (.fork (leaf 98416558759961) (leaf 98418035154991))))) (.fork (.fork (.fork (leaf 117109733105711) (leaf 138000722780211)) (.fork (leaf 138000856997941) (leaf 9663807499))) (.fork (.fork (leaf 9664815120) (leaf 12214255627)) (.fork (leaf 12214951990) (.fork (leaf 12885426187) (leaf 12886040640)))))) (.fork (.fork (.fork (.fork (leaf 13422362635) (leaf 13422911560)) (.fork (leaf 13690830859) (leaf 13691347020))) (.fork (.fork (leaf 13825064971) (leaf 16107044875)) (.fork (leaf 16107266160) (.fork (leaf 9866182672) (leaf 9663963152))))) (.fork (.fork (.fork (leaf 95667175669776) (leaf 98965710602256)) (.fork (leaf 100065222246416) (leaf 105562780467216))) (.fork (.fork (leaf 9664225296) (leaf 109960827043856)) (.fork (leaf 112159850332176) (.fork (leaf 113259361976336) (leaf 116557896908816)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 117657408552976) (leaf 131951059927056)) (.fork (leaf 11678146606) (leaf 12080799796))) (.fork (.fork (leaf 12215017526) (leaf 12886106176)) (.fork (leaf 13422977096) (leaf 13691412556)))) (.fork (.fork (.fork (leaf 13825630286) (leaf 14228283476)) (.fork (leaf 14362501206) (leaf 16107331696))) (.fork (.fork (leaf 12214255651) (leaf 12215148598)) (.fork (leaf 12885426211) (.fork (leaf 12886237248) (leaf 13422362659)))))) (.fork (.fork (.fork (.fork (leaf 13423108168) (leaf 13690830883)) (.fork (leaf 13691543628) (leaf 13825064995))) (.fork (.fork (leaf 16107044899) (leaf 16107462768)) (.fork (leaf 98967723868206) (.fork (leaf 100067235512366) (leaf 105564793733166))))) (.fork (.fork (.fork (leaf 11677491246) (leaf 109962840309806)) (.fork (leaf 112161863598126) (leaf 113261375242286))) (.fork (.fork (leaf 116559910174766) (leaf 117659421818926)) (.fork (leaf 131953073193006) (.fork (leaf 100067638165556) (leaf 105565196386356))))))) (.fork (.fork (.fork (.fork (.fork (leaf 109963242962996) (leaf 112162266251316)) (.fork (leaf 113261777895476) (leaf 131953475846196))) (.fork (.fork (leaf 105565330604086) (leaf 12214362166)) (.fork (leaf 13087719478) (leaf 109963377180726)))) (.fork (.fork (.fork (leaf 112162400469046) (leaf 113261912113206)) (.fork (leaf 116560447045686) (leaf 117659958689846))) (.fork (.fork (leaf 131953610063926) (leaf 12885450816)) (.fork (leaf 13087801408) (.fork (leaf 109964048269376) (leaf 112163071557696)))))) (.fork (.fork (.fork (.fork (leaf 113262583201856) (leaf 116561118134336)) (.fork (leaf 117660629778496) (leaf 131954281152576))) (.fork (.fork (leaf 13422362691) (leaf 13423370312)) (.fork (leaf 13690830915) (.fork (leaf 13691805772) (leaf 13825065027))))) (.fork (.fork (.fork (leaf 16107044931) (leaf 16107724912)) (.fork (leaf 112163608428616) (leaf 113263120072776))) (.fork (.fork (leaf 116561655005256) (leaf 131954818023496)) (.fork (leaf 113263388508236) (.fork (leaf 131955086458956) (leaf 116562057658446)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131955220676686) (leaf 131955623329876)) (.fork (leaf 131955757547606) (leaf 2236427))) (.fork (.fork (leaf 2433035) (leaf 2433163)) (.fork (leaf 2531339) (leaf 2629643)))) (.fork (.fork (.fork (leaf 2629771) (leaf 2891787)) (.fork (leaf 3022859) (leaf 3088395))) (.fork (.fork (leaf 3285003) (leaf 3285131)) (.fork (leaf 3350667) (.fork (leaf 3530891) (leaf 3678219)))))) (.fork (.fork (.fork (.fork (leaf 3678347) (leaf 3743883)) (.fork (leaf 3776523) (leaf 3776651))) (.fork (.fork (leaf 3793035) (leaf 4071435)) (.fork (leaf 4071563) (.fork (leaf 19932512272) (leaf 21543125008))))) (.fork (.fork (.fork (leaf 22482649104) (leaf 23690608656)) (.fork (leaf 24093261840) (leaf 24764350480))) (.fork (.fork (leaf 25301221392) (leaf 25569656848)) (.fork (leaf 29327753232) (.fork (leaf 30133059600) (leaf 30669930512))))))) (.fork (.fork (.fork (.fork (.fork (leaf 30938365968) (leaf 33354285072)) (.fork (leaf 2433171) (leaf 2629779))) (.fork (.fork (leaf 2891923) (leaf 3022995)) (.fork (leaf 3088531) (.fork (leaf 3121299) (leaf 3285139))))) (.fork (.fork (.fork (leaf 3350675) (leaf 3580051)) (.fork (leaf 3678355) (leaf 3842195))) (.fork (.fork (leaf 3858579) (leaf 4071571)) (.fork (leaf 2236451) (.fork (leaf 2433059) (leaf 2433187)))))) (.fork (.fork (.fork (.fork (leaf 2531363) (leaf 2629667)) (.fork (leaf 2629795) (leaf 2891811))) (.fork (.fork (leaf 3022883) (leaf 3088419)) (.fork (leaf 3285027) (.fork (leaf 3285155) (leaf 3350691))))) (.fork (.fork (.fork (leaf 3530915) (leaf 3678243)) (.fork (leaf 3678371) (leaf 3743907))) (.fork (.fork (leaf 3776547) (leaf 3776675)) (.fork (leaf 4071459) (.fork (leaf 4071587) (leaf 18322145326))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 19932758062) (leaf 20738064430)) (.fork (leaf 21543370798) (leaf 24764596270))) (.fork (.fork (leaf 25301467182) (leaf 25569902638)) (.fork (leaf 26912079918) (leaf 30133305390)))) (.fork (.fork (.fork (leaf 30670176302) (leaf 30938611758)) (.fork (leaf 33354530862) (leaf 18322194484))) (.fork (.fork (leaf 19932807220) (leaf 20335460404)) (.fork (leaf 21543419956) (.fork (leaf 24764645428) (leaf 25301516340)))))) (.fork (.fork (.fork (.fork (leaf 26912129076) (leaf 28925394996)) (.fork (leaf 30133354548) (leaf 30938660916))) (.fork (.fork (leaf 33354580020) (leaf 18322210870)) (.fork (leaf 19932823606) (.fork (leaf 20335476790) (leaf 20738129974))))) (.fork (.fork (.fork (leaf 21543436342) (leaf 22482960438)) (.fork (leaf 23690919990) (leaf 24764661814))) (.fork (.fork (leaf 25301532726) (leaf 25569968182)) (.fork (leaf 26106839094) (.fork (leaf 26912145462) (leaf 27449016374))))))) (.fork (.fork (.fork (.fork (.fork (leaf 30133370934) (leaf 30670241846)) (.fork (leaf 30938677302) (leaf 33354596406))) (.fork (.fork (leaf 18322292800) (leaf 18859163712)) (.fork (leaf 19932905536) (leaf 20335558720)))) (.fork (.fork (.fork (leaf 20738211904) (leaf 21543518272)) (.fork (leaf 22885695552) (leaf 23691001920))) (.fork (.fork (leaf 24764743744) (leaf 25301614656)) (.fork (leaf 25570050112) (.fork (leaf 26912227392) (leaf 27449098304)))))) (.fork (.fork (.fork (.fork (leaf 28925493312) (leaf 29328146496)) (.fork (leaf 30133452864) (leaf 30670323776))) (.fork (.fork (leaf 30938759232) (leaf 31072976960)) (.fork (leaf 31475630144) (.fork (leaf 33354678336) (leaf 2236483))))) (.fork (.fork (.fork (leaf 2433091) (leaf 2433219)) (.fork (leaf 2531395) (leaf 2629699))) (.fork (.fork (leaf 2629827) (leaf 2744387)) (.fork (leaf 2891843) (.fork (leaf 3022915) (leaf 3088451)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 3285059) (leaf 3285187)) (.fork (leaf 3350723) (leaf 3530947))) (.fork (.fork (leaf 3678275) (leaf 3678403)) (.fork (leaf 3743939) (leaf 3776579)))) (.fork (.fork (.fork (leaf 3776707) (leaf 3793091)) (.fork (leaf 4071491) (leaf 4071619))) (.fork (.fork (leaf 18322358344) (leaf 19932971080)) (.fork (leaf 20335624264) (.fork (leaf 20738277448) (leaf 21543583816)))))) (.fork (.fork (.fork (.fork (leaf 24764809288) (leaf 25301680200)) (.fork (leaf 25570115656) (leaf 26912292936))) (.fork (.fork (leaf 28925558856) (leaf 30133518408)) (.fork (leaf 30938824776) (.fork (leaf 33354743880) (leaf 19933003852))))) (.fork (.fork (.fork (leaf 20335657036) (leaf 20738310220)) (.fork (leaf 20872527948) (leaf 21543616588))) (.fork (.fork (leaf 24764842060) (leaf 26912325708)) (.fork (leaf 28925591628) (.fork (leaf 30133551180) (leaf 33354776652))))))) (.fork (.fork (.fork (.fork (.fork (leaf 19933020238) (leaf 20738326606)) (.fork (leaf 21543632974) (leaf 24764858446))) (.fork (.fork (leaf 25301729358) (leaf 25570164814)) (.fork (leaf 26912342094) (.fork (leaf 30133567566) (leaf 30938873934))))) (.fork (.fork (.fork (leaf 33354793038) (leaf 19933069396)) (.fork (leaf 21543682132) (leaf 26912391252))) (.fork (.fork (leaf 30133616724) (leaf 30938923092)) (.fork (leaf 33354842196) (.fork (leaf 19933085782) (leaf 21543698518)))))) (.fork (.fork (.fork (.fork (leaf 26912407638) (leaf 30133633110)) (.fork (leaf 30938939478) (leaf 33354858582))) (.fork (.fork (leaf 18322686064) (leaf 19933298800)) (.fork (leaf 20335951984) (.fork (leaf 20738605168) (leaf 21543911536))))) (.fork (.fork (.fork (leaf 25302007920) (leaf 25570443376)) (.fork (leaf 26912620656) (leaf 27449491568))) (.fork (.fork (leaf 29328539760) (leaf 30133846128)) (.fork (leaf 30670717040) (.fork (leaf 30939152496) (leaf 33355071600))))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h sub fit,bLLLLLR h sub fit⟩,⟨bLLLLRL h sub fit,bLLLLRR h sub fit⟩⟩,⟨⟨bLLLRLL h sub fit,bLLLRLR h sub fit⟩,⟨bLLLRRL h sub fit,bLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h sub fit,bLLRLLR h sub fit⟩,⟨bLLRLRL h sub fit,bLLRLRR h sub fit⟩⟩,⟨⟨bLLRRLL h sub fit,bLLRRLR h sub fit⟩,⟨bLLRRRL h sub fit,bLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h sub fit,bLRLLLR h sub fit⟩,⟨bLRLLRL h sub fit,bLRLLRR h sub fit⟩⟩,⟨⟨bLRLRLL h sub fit,bLRLRLR h sub fit⟩,⟨bLRLRRL h sub fit,bLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h sub fit,bLRRLLR h sub fit⟩,⟨bLRRLRL h sub fit,bLRRLRR h sub fit⟩⟩,⟨⟨bLRRRLL h sub fit,bLRRRLR h sub fit⟩,⟨bLRRRRL h sub fit,bLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h sub fit,bRLLLLR h sub fit⟩,⟨bRLLLRL h sub fit,bRLLLRR h sub fit⟩⟩,⟨⟨bRLLRLL h sub fit,bRLLRLR h sub fit⟩,⟨bRLLRRL h sub fit,bRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h sub fit,bRLRLLR h sub fit⟩,⟨bRLRLRL h sub fit,bRLRLRR h sub fit⟩⟩,⟨⟨bRLRRLL h sub fit,bRLRRLR h sub fit⟩,⟨bRLRRRL h sub fit,bRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h sub fit,bRRLLLR h sub fit⟩,⟨bRRLLRL h sub fit,bRRLLRR h sub fit⟩⟩,⟨⟨bRRLRLL h sub fit,bRRLRLR h sub fit⟩,⟨bRRLRRL h sub fit,bRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h sub fit,bRRRLLR h sub fit⟩,⟨bRRRLRL h sub fit,bRRRLRR h sub fit⟩⟩,⟨⟨bRRRRLL h sub fit,bRRRRLR h sub fit⟩,⟨bRRRRRL h sub fit,bRRRRRR h sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [43893531317140859200334999466348545,29856974738307892275596510602104835,249914984625692740376979467474434691081,2416720113589386319141960028172,204715715923834479875035254791665913877,252573765135816229811806240186385731606,2795589178279578608743152335584827031729545696354209435675,252573765135816230549585931142220648476,42512821916204311943080085215842333,180786690887057399296261342489443831839,252573765135816230549585931140341338145,65041907921175605201674990179909239969990794612776,30830530399283172329856185555914794,180786690887057399296261375476134842412,4536095224758256227553485590573,29856974738307891843248747082846257,329669314529127012267222960764056244274,2177945403340812686520137377560824216293427,204715716399240931661029344854877540406,43567269502090665129625028923592761,252573765581478272060221599536183152699,20771485298711682736296312020930623,196739373710084838569004015051107209280,3169205089899514502266808700993,139864739906,285804709201814690946484862031746240581,140940972102,145237708871,110339657801,3644650234838908657026756776010,252573765135816230549585931148931764300,24989711405599679413259709092335694,35569088025425112076368,42269670743487100654289191162679378,29856974738307892383682901658996819,26449559607646075569163022626820182,149531234391,129667010648,139865002073,212692057483959033993285391561339703386,140938743899,3347527697054309484932488564828,3644632100508856551023087980639,42918648374063510722972253082226785,30507200271690417960916900147597412,26854801702185222375792807223038054,28337441763843861024872,2341300881777161219535163002824500014649449,249914984625695158228834904707861024874,212692057929625910616795628322530791537,329668097554835392535778668967513034866,162180745131974368052331511499049046136,329669314667782341886561352488838500475,212692057483959033993285395959386706044,3169281252668872079474821173375,249914984625692740377231669061352165508,212692057483949362586728481124206514309,3624840776063483376198047174794,1644360053834124851057981014944967000494219,196739374185455023761037313553412001942,24016036828635119678110564402598064,265862232723678546680097515606527971505,265862232723678548598829126245079847090,1889953984792138484242370885903537887025772856442901351994923487541009685226492223,24015571433298488652639064568369482,196735561181581219780415100482062913952,1889953984792138426648707043383664542679637740627920450972591813494600222503113164,2177964678688214697677821434983189379027405,11927324648677453734947196079215059,265862476172014914599720371987679810004,43162096766047774152942870219264469,126832664931673685943088115464378511825558167769743515790955730702083202402350214847140318,1039013191120270844293028840271335638674289542816628814774270854329472545536244678551529066988,80936788413033098460605737090888882981862912156313971033191840304244345473550132923368158233384194559]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 863763682021892731877969298436917162979442335790177072396163045462345875724213401513301567263606746903967868565465031913506905606869393951479250784535817714769148574729298173551537777426211385016524801320001386896678640093054863883957518432325213038865239678137140235905488833688784299873867297330812605016327203021762998628561352261323306961052511975239741803109554365483868451201876306742257365368651786772088538000885611899933621119142824575919341981909621026715764415375249136252701414557569899131577288196235926055458069015286885999495012789909581270730591830895837632799700510449716748382455544307748015431076848906674101629924263583929239717850531344285959085165599898678208921125666226328487102652232638644336097239170983376307816903708917945690935151387866260738685668877617878645040271098680973502403313430154134162232251830313343921710792650164315698957624195646160147080829296613618561367841981055129928228844225997012792523418929719661800864623846144362040231469621292689667488164967045162608232284565223220005099181545038326385964207858785304284911747405335660219967720016694775732536636042693463876677911167680775087920725614582077256196560114955877625258676072829306109355106672963044880319303680440281337649230553134875069531396784813872957592213474688171123006297505917108784478087160197132385126554191946421548813437365971264745108334465305546782338590541947136190925434610468409529147150330126524102631874456187937392935859970359994231738899279588910401151387086494688298179463398010316120376461753749471475519278010772387425533665149368592456167639425881094771814661394995378752374969712283100908045560002463127101836407088641209291212022473341569427526071126084109331796817313616881311610216832760415319772421319885953773916083326188232951305874291926686711144289992490064033495608526927871458626739164869357971889616392201763089592669090303357907589583438597377105863654722471869405192383071327253905505892211678696058602927299627998419650084878932690696319546830450356315475831260558218887368642859152564014120879954560779548846681597606159047282178798210926073768353291528896370248979712143759474515658398101920326571976609142341743389509455291173788978786062442812347886524826047372526355600067402015630603535136023837883890015692168846674721040351230973578397704985034676475863710834553835806023043269310523770776681716015296725794231937232211181181394369743026771705312265887076088607459425748391490298769679502828511816957349385589689207401490879993640552824749276898709683407450171216887145841466437332077347222492307197755467944614513719535900004002931766287042853966620423307907597855841134540006228224205803134797058142008145549495429940882433362262246888818600594834531022706694556790622344166356666970827103068598274983053512272818800753970882115469330380390559015546841709248624369674521651835500006918245850303416224513471851505835231852618854464182665779987726749841118671845007926915741263779889919137598408677122357215550698282319757296414441018077942888327861241758272881615289637180159699294878850748191887373444418266088837274551550227010085819567914981756644462450144385901893441816278320646178312858707992172063015009006258718318961233174)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [285804709201814690946484862032551547427,43242750948432238402841872903016997,271179793743935201531046476141237637724,30830530399284353119650688324735581,252567355894381476621443718037472711263,30507200271690417996945696361288293,265862476112593790500286729158346150502,285803329829594543882776625237187826279,25962752094399687139712835882324587,265862232723678548598829143839681811058,32454242362093741088905258800255605,25962752089563983969351706162401912,38332820851612734547911518235339422063663814577181585948438201995375495315148783487435085393438965340995071545978,4912455596463784758257670165116,25962752089563983807211123655053950,37321971159045143031472553543996032,4679299420362281823686195068075902712600698332373860627514760560848557678578862369263452173286690077667529349,212686865038518680231740483573186597511,25962752089563983807211123655053963,41657524977320113908159717963498964063937754141327,285803329997958016003047179914728379024,42594189297145527381072347183256210,249914984625687903935524994637622907552,4912455596463820795857493037729,18590801185190290831690275566741490940607330360211571971450411792073433085617127795328051286676133,113278777098418822272698911679437475072252835992234,41945152189828673927506035142103727,2733473160643470340087429075632,30830530399281991810323858977591989,30830976061325863755319076650914488,180789044280418483373714350468254405308,3268289863133308068728265839293,40242687689799242288995239051301568,4912454387537965143628763894467,18323802805700177071390897853470296926281992294916990375207031591095655619894547726575181025809094,30830530399284353119650679734309578,3704068939758483449699226030796,2674044785497858175912212894413,24502874109260193320881697697501903,2177945402285968896952347396363626518450896,24502874146735860711267074377716433,2047303554053694738629205264566972849066706,22392612138036380899976930207601364,249914984625692740376979467473628992213,24015571422417713554258430401975000,1481004570367263352856031381048371540398810,249914984625692740376979467476850610907,25962752089563983933327306921513693,32453915510862602248077773164024543,42837340469862738669863241236419301,43486615319706200879726026239840999,18290428008263912851375187097876498516281708973382776968527232332747335179775796688956208404796140,18423927198008969731524875954512095523444378006030067766648922433236223912637086723332643535229677,45110475893359959425771834543510255,45434994447018386152554990564086512,138791064305,138791195378,138790015731,138791588596,138791850741,138791981814,138792112887,138793161464,138793423609,41944676733798531495709248820712186,41944914447302065171209562179834619,139867362044,42269195287456958222492404841288446,145237447423,145236660992,145238627073,145238758146,18056804426210063311091520140199102911956654229622408778963651390117878154171967657822310764942083,18056804426210063311113231598764203753747038166250018071814274656891779897268539128797446926537476,146312434437,140937696007,140938351368,140940907273,42593713841115384949275560861864714,142012093195,142014452492,42918232394773811676058716882440973,143087670030,143087145743,143085048592,143084786449,143084983058,143085179667,143086752533,143087276822,43242988661935772078342186262139671,144158790424,144159576857,144160363290,147384472347,147385389852,147386438429,147386045214,147387487007,147385520930,147387093795,148457952036,148461097765,148459787046,18457301995445233951540586710105893933444661327564281173328721691584544352755837760951616156242728,149531693865,149533659947,18590801185190290831711987025306591782397714296839181264301035058847334828713699266303187448271660,150607008557,150605435694,18724300374935347711839964423377087947769999392858862769572101892562321818478417829704486417109808,43243642335384419916664407853503281,42269611266746657269405941041074994,43487744333112172858460556668048179,42270799756893072633023721590887220,152872903351945423021205300577623872309,44542112777886345611356556604085046,44866631331544772338139712624661303,45191149885203199064922868645237560,45515668438861625791706024665813817,130279110805469487187167224528493482810,44542132587345121000604190248211259,44461220852975272587126889360790332,44785739406633699313910045381366589,45435014256477161523720047385776958,25963197756440607443559670334100287,1654200045448534375739454802574588779826740501795882547540369533503856673182009378267725075265,26286993318058866233089087030530882,37159692081219635016118158491751235,30830976061325863755319075576124228,2931508511770125558515583161157,29856974738307892275633893191226182,2931520601028285667213412930375,37322020676646271670718814619046728,32291636424574613711617968346075977,3169281252668908119266956415818,3169281252668872081673844429643,2614616409171798506208734876492,2733434475017242671953838478157,4437086614293784211702045217614,4437010451524426632295009489743,4437086614293820249297304687440,30830530399284353119650679734309713,30830530399283615339959725778703186,3763492480381300689683561190227,3644650234838872628229737812820,3624840776211147409582806471509,3624840776211147409576364020566,3327718237245794467389037351767,2674044787859293618926168249176,4912455596463784758257938600793,3941850147122770305940413682522,3307889435804919377075756274523,3307908778618033211142551573340,3307908780684086572792720855901,3466384448673483194015612343134,4357848780225334956892926251871,2931567749578026538715247285088,2931509719957967308410813944673,4575714142308998702820923478882,215350837706835706419815510222974325603,4575714142308998702820921643876,4575714142308998702819847902053,4575714142308980677426222142310,4912455596463820795851050586983,4912437462133768681051288769384,4952064843050818288247933375337,4833217762395335503453114078058,4833217762395335503445597885291,4833217762395335499047551374188,4437086614293820240499064181613,4437086614293820249295157203823,3169281252668908119269104423792,3644650234838908665829293298545,3644650234838908665829292249970,3307908780684086572791647114099,3149471793893482829642153792372,2674006099871630507778622296949,2931567749577900431328611144566,2931567749578026538715785073527,2931567749578026538715784156024,2931567748397308810611199841145,29856974723800339718363196039795579,24014927634359034497631122274653052,25962752079892577376412472009823101,40242687689799242252902669551702910,24015571433298488742719854550979455,24015571433298488598595869039924096,36348603640773775629365205426770817,40242836263157023597555461481075586,4437085405367964597072870511491,25962752094399687139712835882324868,25962752094399687247816819930993541,40242836246231324739633639013782406,24015403004544226530929624579445639,249914984625692740377231688852561466248,116933601584033242607104381085009596091044570010505,59459674890208201036099136939375703364598566099826459122176906,3211666669366701461346791100682493295813825420,22392701337419202919728546404504461,354244615838900883189965544579389297551,303082807254490927556011996220332708752,13584581569750657826076943442906603172007241635938167041887033023740105603318751506211733895418769,2896563935180329289225474785376220488995730,265862476172014914599450145013847561107,134471353372573996202513605735724408152606538601365,249914984625692740376979467482219418518,353584789282056866021444330250694628248,372202987712335879953086845153663128474,34238985495089327314007140776121243,285803330275256584802972368094839116700,1481023850745019859579198114395175669470110,108163253709872121097190598311940256327146248868768,22068687928581750510445708561355681,1644360053833649465157786344317817163551650,30830976061325863755319075576910756,252563705030931376126233574522846286758,7239232804119049745371730425634590856876680098575943128531986326590383,149835186243697974078465539039178128829492621966493417175812029925480093756294179304231885233198502833,354247131342993247830427383323773178803,265862395022569459364706811967606887350,1481023850745307100354381416260042961982391,249914984625687902164655577960015369144,249914984625687902164817707546600707001,37484418632984506334753979539854266,37484418632984506334753980345160635,303082807244587407241764982834264806333,305740289611161948329642283204863235007,2047303554053655122129358605391571908826048,11182087256052562950760103708399113960963103997317276439492,303081428020921273522829946884962128837,2232718262727528424236159562612143445699585253990082950059095181426237899111156093143510979527,2814898823222011153470953464510555282019272,30830530399283615249872336041448394,305740289611161949215212099532488086476,3479275619725248328983523385117586881175983054,244591987919657472651178308204752180175,40242836263157024156074383848739792,249914984625687902164655582358061945809,1341079759840499971006083916684386130050996685400183762,249914984625692740377231704237939528659,25962752094399687247816819930993620,25962752094407951443202838046872533,329669314667782341296265610299314705366,329669314667782341296247582706665690071,150108592584295850568886120928109355830981685654938030024293044432571983584578463786622971523202585560,110356576607101797108096338201424233487612941472731,2880193821469335973430541766318724724397020,1677031144686099795064038543006562897466334,904041075565377921909525143115272847847696676619228127,25962752094399687139712835882324960,36348613619248819020208302120735713,5620408538847735341439116704470729969573630947,2069001871613459166340822378953902260655076,36348613619248819020190709665764325,28559851265248772599960081387230183,24015403015424558907461287151801320,204715715834672574343773432228915319785,265862475865002155865607695309296112618,24015403003335005581424214561461228,196734749796073853808509927370574140397,204715715923870747649659740058528388078,24015403003335005581428613681812463,36997412994932088985341109347816433,233962301564917944991317059540984763379,37159860451945310204367207345001462,233962301564951795799709984695933473783,10544832519685995402344480995411874415589267173789083833336,6154876281482826839552003768441090460240063201800580568059,25962752021863400093087530986476540,233962301564917945138891016524679582718,32453905642403350847595833979311103]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 48450646881167132704427161881586471138159259778797920988517514002232575466060878517435862110116905185108913485718849284678095099388460821643605820379165131391017666351340038448081824872456336349691014929101951541556985814181265302230281591953973494289529230797241635436634652684597606396809505819914835545307925811098596202373477929773326016371525777534251816248155662268674060662262224446148725347080577719105926049734802909630519690281632628590329300078309181480769460411512628639648647041782457646064737005450495641809411423237624788298672507719348507047348687766340548450287339933575463385339803139605128162044844198429996941129451387121036163673593695084629564021740517572654785736185154780521634465443999299925397652342831029072055169271928611973937331280398950752177476986668797983341954562488655865143002436131744490124573583473482466162194527256242908350654098505444048661483773114772114082805461369487715801040671986743464676462112091663772102145215457343564992030593951181383779246418936284053358168272058181135447154584047743579272603421629017156290051569984402351864628838225668448508367491724183929659827999952905946855497529847898700621135877936434043912686480091580663317203836333741081365725069396989026829818882837119493109438117848030584096068470591744397680062891858364811955837992232547675938619446389372420599870524976705355069944845431223772513552005931873644778082007205714375502030257763463898862507143214130892499300077889279960944540085984365098699790838743872699634624672085090572347766720904723151853462440849633532813696835962015564337372383839832315737051510140641269194645386082924407712747127796308664547407286594482387365561245655670236170757549626298653003685532000060668519139556442591532313805270322687657051595599716867544746518626736449827583964786206519781700562242952713195986796930453619264691386874024602076905902283722613521197334910992387890976076803473919077197843413137273079373579389354987583081353370322527690448493400116191550794137753212338004528128575753216822847286737660191651974635748833134641326725419728151037203647517208484085232409124978814353884533917878813500461193719138043854082277059906966156362627809667624697941598165161045738619432318959400129427064476121201289865150474543854510832420154830422778242389467332822528046355694027942353875678108559980720495549678682803001867205431694184455762730569423073532675716996068187334446508198696222479396807178531277066709640127556603696917253223185433928169620744753893586977028881737222955613208049651695680744006683324344174431056659223824047560071589869094968839592365082741822252574962610567036923157817446356318297669487583287552522602371689905592620772615414890697880027636944568601887768709280982738701738821781563738735051741186328989599231701614129202018780733982908931791795213371101141961365551948300237091600630289927826376746600853321276567325576653805691842486744573230987117981061591042418579723884614372113980757914354718913538293328975559297985650938565960487785245086184942281471098214403677051418554486800579107551968316221042169325197622124040773289706458757506051686144307907318570477213393195318347444233434178438105097753615936790801790264454145202601464153984167695108912419552368437400015070595095968599241092642052072525690227509183881568546860608518086770365647336022966381648734993474985167579565970151034368980490521126823674419444184287234758329046759729356414594907846147655943320994764513483842156184855827513671136132619209531965033839389898897968459391965534226896077194375028411508851973228552920425546956315773980513183335097544823110217701238625950151269463853198679024771209783426410213651177790971058701174572293463398558894314885820543305208077414217753311523998025009332327023660792422462531843752399020033029813748134941692846983081044670178559460433810315743744684780568648007109423864220074558411189002553718636024832252281796595076583151252467956397913444806480714978102524790225323633092498248582569435555449009361906257266044426503723276824111256141063169116243337846484146119868365145194530693069543259733315670164066172899452185604551661864881)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [4728248039213607473803321072649480717419746305,265862476172013705378482625205320029186,751327671079381300143742187551609514912241527158019076,180786690887019922300633359198328099846,36348613619248819020188510105637898,27098388731364037204309181976843275,4575714142308980684023291909133,116933333724601831631168808249794883836862996288526,305741587804222453913786439643521487887,341258444614200906683808091031364788934652587824747537,2931567749430452586125570872339,2482843722555726864727908406820889285628950,29856826164950110480508988338770969,24015571422418008684149211246236698,249914984625692740376979487273428685852,212690516020829156466243086382749717533,303082807244587407241764982818158679071,233962301564917944548577176378059789344,45191318289781158529746954191279138,36997412993724048717548217946084388,249914984625687903935543013434178901029,30507200271690417438457553072329767,30830530399284353209722672281719848,25962752021863252519134941309998122,2931567749430542671314674816045,4912455596463820727671933408304,2931567750906282192812317611057,200727545010072261828227523482348885045,1742442458415276322546730454003616658527290,233962301564917945138945061925136897083,40242836263157024156074383580238908,43163374320168316665386566115464253,1595459959802725429652189596414422045134519129371415615,36348613544293647046401456796636227,446096283949101959950210118,1030085803425866628615685379147,11683460271360928952060639893886030,52093929536524157817939,18057399242704628229760291096494718296428161746648719252205195750050978770301146469873809574106196,18323802805700177071390897853470296926281992294919548181505544848801172277714617371641012412519510,18056804426210063311091520140199102911956654229624966585262164647823394811992037302888142151652440,19148843016445345784024781799429211,353588683574009687255113186076496532573,86177518686,289791500535351403848500148974770361440,7405832655303098032851550218666524904986062293192180733026,289791500535351403996074101564446774372,180791640716103037802978328794078909542,247185130998707378349377851444595046954658551314850758370226651530316805583596981581026409,3971604240612295381216374363243,36348603640774365979214358124205164,18724300374935347711846298128513890121949638647616924575349023541700248431191136510269349061497966,37484418636611283793597867063972975,271179793743946081863423007803809993840,200727545634048443732645679314963469426,36348613544293647100473241506714739,303083537579696611560004540344373089396,40242687689799242252957645939315830,249914984625692740377231662456496755832,249914984625692740376979467473628468346,24016086405474498940258565040116861,24015403015424706445376282910921854,29856974738307892383735682780533888,3704068939758213198527815980165,41965017434389698994899431035885241410077246356048445281603365106438444168,25962752021862366931282223063635082,24015571422416532836517127920325773,353584464743682867896637870471059149966,1377018814961397298710094143134070100016189727008232591,265862475865004573717246933364547753104,30507200271690417996945697166496914,27098388727737259745465289083917460,3644650234838872628229469377686,196739779833647096794409754901029819545,24015571421209230582608956893566107,311059148814575586531792921486783288479,24014927625896258540359344638301345,29856974738307892383735677411693731,40242836263157024156127160138372261,24015016763624011405781651561878695,252563705030939839788697532302248219816,305741506674584039602324779197553579180,24015403004542750683297541253534894,24014927634359919941346655232824500,40242836263157023633650230003930293,180789044280397931634582743388680098999,372202663164052316589805480618274985145,2047303554053635309039967933707229289092283,24014917721167018437698118224188604,25962752079892577412450068075025597,249914984625687903935993375598354666687,37321971167507476194809173950993601,348267877318712142683245419468543038659,11280538133259982205459231384879482356524236259778277807300,29856974733472189069193388112516293,305741993452420571576293064305409397961,351586159847331051444157930458828608714,353583896776796470836774495817057768652,212686865157322237048653658938628543693,233962301564917944991317048532981880017,455767690506018993347859668,2703702151933648721566110946517,2693930422095688636439908979928,26167211596150080562373150460784857769879480144224860682927807257461604713325332305117,24014917728420573355390289171453152,2931567749135250637747737105634,24015571433298341168771663995901156,249914984625687903935993375595133441253,29857420400348812579478538015905013,22068687851210498055109441380160759,249914984625692740376979487264837768440,4912455596463820795849171539195,19983809010063978008470333803460392383122150657,2047303554053694738629205264566972849067291,1916619174420104949668499079423309298799901,9220546855156625615821563300950689968967005640846692324639,271179956122054274515806374113321948451,2700778631646068291820592459300206359778598,571203542524692603441150758605919958463470843720763467037852313531118468268966074855735271059800028648749,36348613544294975410161736666748207,289791500822568000662839593871653606834,230702082679476152434025562109993134063549163141473682208730231340708644623808,1677031144361581242614537671884426062206401,38332820851607812699714721343607297096157199609348435671163420271834495133959717126052942968240367068525377131971,37484250253795317373500194782680516,196739780002075849433127916062397175238,2901971892952276043554826052449351789286855,2901971893439053865579837921443282954589640,249914984625687904231195361362805298633,2047303554053694736210910903464550158603723,24014927624687332720740317417149901,24015571418791378817263514471896526,9024291662490232695854643721978398610828715440780866491858,116933333969600480352173641170382078465030152787411,25962752094407951443180846203278804,40242687687381390667784777257948629,3169281252668782003083959244247,2896650335486922270927977336381814061733336,271180036964461581656322212317681587673,25962752094404409668342884298429915,571203542524704830630848213649124310102794916993688914261198085926820968331514871376316836870074849662463]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 4708889262422728872208930815647824231400388307415307593121960462000449291798987692411843678646501306390865355247661488121181568446281409553718941261974151395886815393927361849986131333959056102045667462146545228817073358178370315250798393104337287969974643181688193352759454898159878630496356375859255187104114469636898457276877141144132025503625039115812523306451109524656543531893306648113158616225507269341667450653227155927324839885208484419212852725338344844942461000317653448231590839523124825849874384788897416579559608256489870508916452381128686086897904655080443314013478045935249876767504806622216337536712054871682235450180879467953631801919995215089456873825672084809806702406439538347706340302446520377117169539856189563527867148651897380345980055727540236375041879009771367087466870978619430388359296275253856517571510899172216846608326272898285699894180326167664841609957293751055283821224743086976740054594414540108178825500638252641063556096498470674546482706772165423237867458358578219158924447916062887432702478858922770948234241223838541047251825684543510825837461071234015550107397396230778425182974998817443695768441213637402214649445630906785453053928117316472980218740964836734284152535326797517890534167396152979949906953428190952947027200938088780945776611890953541302844813406238697478068453504124588939133067738713337824881505763843162308282053845444300913202718803084842212476714055042401824931026718884841908393600725045359348568933022333836701942518322321457436696325421812955211992241491612704612234739321912794963617289163526631971744402012583534891335917373352998966552004739082983744980966874742067279675989687563235906416792306771802164737042057898635351398670289814317288834089486860701276801555377299118452823030732732463336384525587823564268710652176396262656643554422849952451541812189525987328758225075434074144253755596331531621461245316151928786727763752763491003192946573376052318349722251246684997715495740397130982235096120243569641020079243848396369654443373989581753056572010472631681168093799716115766619341545812645516231264585347400856756021612928178651448073803933112318652264734168469774910228957483944017302160297938620694000297432741609070945562472308614726837187849353496385716080857871106251170076156048471291065193880557272137513661238262438387539676277160292825723597838811020039154672335081145854193201320474494977397014322883037244571944434699820615472184594247406648767256344764950120883426204619407128577603117250580084120535472705877058669854448067031028074109955235141144895009971713984381807639758663129858997221277116271562464897827538408826901410600865698778165573491943393884961867681055473367632569520686073887507254263261360591253119827548168017082273568842979818484835421894004373832352835346794070595635952363769304590029674113285102636007799838245527893463191008900021800418655863243819165859360666602103156474724610854702560585996864574316766628855328310713694496529940956109744727503875996202143441959261234304934355744451251935076726897253111810316596106409745190808961714461152490902502024028264992293749959909263338882479336950376407705361756281318931514960934968288925112094568857691586301253229857137791346391648841921354256991261331378804146964723566076312238979112898040580464254517735183236595370831504322419099593945015276339138232885638287171173645877544992491956667850406000262118815266677747568705964727147413746568154502)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [1595459957349382108992000183049648198050710214917854722,249914984625687902164655577962431288835,30830530399281401352353118770599435,212686865157360924003064914777278813708,25962752094404409668318693969139214,265862475835275876673440246468148991504,204715715834672573900997509270903330323,354244615838900884223001227105633670676,1484762178059212957491922394822854707339775886719620635,28559851265248772599962280142050845,249914984625687902164817707546600707615,249914984556357215335738343404422796833,2814891514334511264904423498508034680886819,2814859607507362968965365026380577339708964,2253109510309658361462819327142400812029097892050233678987160828572102881336435171207947785771,271180037271470711399096540311254210093,151203619704477460865871166093220070914535642170373990437605345375751100001510722769807089777864119858,122688149043,2177945404801314537828400712023808433198649,2482854357028740152473468802026570443396666,4536115777825355249546074101307,54455112777958980425276,30173966186365646771144540643608365514829444249769898445509670352548094801561074832957,27422946905149826026989546490664510,37159692092101738334143883918808639,484814970777868088527394368,1426203646406363384273394832961,21905774902143333542426947486848578,32291636405231357677767748917237316,26286983396404664655827450216945221,21905457970150020451226353882207814,203386325559850936588295129537867519559,2931588309728765365812755437130,25962752094406770851597516214277707,24016086405474351366305971874010700,3169281252668745956693143197261,2931508511770089520916028692046,5308427139790646515001352918607,5546266388730122256313482352210,5278687557543279717963870377555,5427395123654208079483262867028,5467009204911340248280034842197,5556111869978225804651614344790,5159874335076400882013458011735,5437269626206829298261298419288,5476883707463961467058070394457,22068687852418981315028874801878618,2931588308253061875310080955995,24502874146737336648951355551454812,25962752094399687139728229582411358,29856974723800044570455817663714911,4575714142308980675212971578976,11683836680097637267488645384246882,15903211768245787010152249087956579,265862475855098635551324661907005347428,41657524977319446616675792362226858838780171884133,14274088619335996136739946431877354068587583080,163706025371154781616953599482190788302644208735850,110356576607101797108096330946540970069349691233899,134472424723062406418541725303249061733913276487276,10293792992105965636709821389455915200866643502080454506910139438381274370992305683768029034742727130669913709,1365000885748603875825207972216688715919853511757993583,55635704398676391728753,330041766593454182076880498,26773830569670458128924066040616563,249914984625695158228834889314428294773,4728297049179121278206568344148675895746467446,110355506171332270396523925940045996997198638978679,1125555036029861525368843176385582271386229502267889272,107872386159347065404812297706829627713147262336835170689193593,41965017434389698994899431035885241410077246356043609283158967218520299130,5457589154973131089889065805119485604407251370356637813671034247740645203269181378165197248454048024804638531184179320445,10147103151055498112313071905519548831474838496715260470630749336284947371069979047495097888175684361294190207,7282939682441825156102819972570534694166056436853437994642,24989711405600417246976269611570837,24015571433298341060680873818592920,388070205934956382462776989,33103021952493062383989320865027743,27098557094836009810795287969994402,200727544980378624075911516424575162023,29856974723800044570495394712688297,249914984625687903788257317617523234475,45110475893359664259779680321902252,249914984625692740376979467474166257328,44542300985878451421402722958808753,200727545010089186199406317931283912370,2901971893439123215611988925883110001841890,233962301564951795799818077685403883239,271180036964461581656322210144965105435,99063207708,25962752089563983933311912147687199,212690516020829162959677139914486454049,212686865157389942945264271735558543138,2703710616775713404783830341412,666201497081014974878120987358892923978968155960767493176865166505389300345717444452161140306059563580441789941421906,74556815046992924835375968097351758390120359128188928009656671911477620648772250453532972914329144304654069372755,571203542524704830631394730099956755369846550995357691789754294504181971536013772073666339364048598046549,27988463682611701566360145998431906744856736555836241484101381391591827480705215272793,10385623761770341198625959405950811,147921341859512838644602547025525993303713818740531491362600206171734548537199977762219398560801396657,69726994937097757645204170175502323540351983022239730433364833019134002907032361567020284700403013554,571203542524704830631394700443611531132680711807309739821729075742140087579187529843336320317584692058035,39593719909542588390183142310385589,2177945404801116451703865372547618703939510,1032592053138904838824626095512228314537618923395735320832836078245356841197949341227877318845090028951479,2896563935017990779398043879188531699062712,106870600178746003567644729227627030779574972110519428736686009,571203542524704830631151940956209309154066792015249588544102106425389252722635154300394284867287014021050,571203542524704830631880530729974000180498068853784674650970731662626089317461569136170040552264386582459,571203542524704830631880486237767342412197982432043820494716282458897728910426774391377082616454404216764,69726994937104720960056672010538617453959760353923149162496645766464772245348975570276981451532638141,571203542524761869131369656643414102705069569169563011678437983672278250634757735381735249119740059293630,571203542524761869131369656660602984977955511030131155560034038456813944579187991773902013729230811142079,571203542524704830631151896474858159751761807503423201326349435985179447172228306756515261219154480437184,69145772936282012611038844636794711686495267072981873803590706374650824773196429277880494423963717637341647574977,566442171894022249770387421340075539478169922189299135628597566741575081171147402165668583749649419510672639580542914,571203542524704830631759024986839100883062189414625234843188607122800389833426979491554217206537284327363,571203542524737424699653628007989592647554649828605753468018590563455617202204175960850625425999659112388,69726994937097757645204170175502323540351179357058171707393288168219412850491524962324785664484284357,69726994937097757645204170175502350503591266225566196174965400365971718716744778041853708323545782214,69726994937102731181443809807537728195101696364683020677291746612560130076488300497562860016728381383,69726994937102731545694227099861928992500803894092815672743028934836290311203127323607413492704974792,571203542524704830630666199609026882731085913592250920231738173177495535258718100189684231210632738871241,571203542524712980267937569705364349986875497978935002588855737992151841379633430794191632096512748656586,74556815046992924835400415015866249926689979224126917123689895662774286656974541955109826640249987451669304154059,74556833403941652177341320157043749819419938940161670417148037605332100972307405767659445255845114066871099955148,492563410275782598786606937656553918805178193317434150093562629808217594670620491818400653543612704249760526677153741,60127369418430493015943229694403554541647728676444598399970485835179390537822152076527973816399276552875338209230,60127369418430493483202627456395057163327287354400983935304677373690177463830393690211010522399445656188221495247,610769428864966040251600199809976319584719795982117832368901719710857516103682871523828057231254510485010272101701584,69145772936282013078298232949948286767814960973508735675288262401823909690591029225310017128561657085616875214801,566442171894022249770387421336594276867765577961340878934221079104208044731221642255191312502549015290623547733546962,60127369418430493015943232678342965589673870420501580172475094505721739024248264046963623861944640755498301364179,69145772936282012611038844636794667216000620063397101715105924795831589156796615385501684926343621973267116562388,561516921119472938775227178933565313007784137986414179563762815783406182313502084510180735944229063067857227712927701,60127369418430493015943232678342965589673870420501580172352485881890192712629438118315736650070882121635294451670,74556833403941652177341325627781786791187414535864127581976225203606414934737919221118904901906253377401440540631,610769428864966040251600199809976319540255633714988413326250461467521359488027197412222080640102798225971630319966168,60127369418430493015943232678342965589673870420501580172352485881890192712629438118315736650070882121635294451673,74556833403941652177341320157043935093095429985312604776208821806453451033131068368127033544337847234301935065050,4599946617810722334605730861288054770330121505864377141467767919919057154134412521373813955130533830573358612584606046171,2743954517935756754431923813123157870828379706680492949287087143091821702718416217538498100960795134546989195242353301468,38015338325884277716031894452715946289155050587349319450913696443521358014050200635945134547636202386812370916815857587951581,84176445466034545436425881479564984529258703142839512362721584916889470897719562995935464720360930624278198589406,38674346646290810318550787417385832715083083936459197489655371241459632806175914849610250912024978177224804310017697221023711,566442171894022249496981080742199049013124774622667066537645361326039813746628145569035415933505568249304335719176160,566442171894022249770387421340075478769767040135265669395412978506609248595933681786308544630511615169913726917777377,568904797281296905267967542543082082213351041325762338660962881368847987528351629991197975032016668750032292643182562,38015338325884277716038614233755160897539704007316581563153402718305419685958009709690677525737992669492494355173966665062371,566442171894022251137419124329458295790051692963921002675794240027085416597477696829456556362309509610824914706733028,83125069013446640536080915222681542274644950133916631003598815706744729856880408712201257814909873803996659029989,566442171894022249770387421340075539515223390745240318164140110304854634704641661123806523407647281094423156501878758,9119521700719049092033755249177644217440859938723612388701866857535979774208969167937208768864912250836719591,492563410275782602614395924122788490503529325764249904049581870155189009400345940268830258832809852534150354884990952,82523071487761766677097316665386709488170793404016870421994164366346972509420422585915044625005004587545609213929,561516921119472938775227178934061907676645907697200952507856901615672931895471137211975425703826394224161761272109034,9101173711791128519940868682156038845494090382519967612833582934595504879937223165322799885669164562631464939,561516921119472941236051130528326816117159500805202977550110068632218116784503949213273526385863503168331406284789740,4599946617810722303247116819531624805001416237129102470607965699556709607920436713586005565110556274750933003020676470765,27988463682611701566360145998431906744856736555836241484101381391591827480705215272946,4599946617810722314446661049827841116173145033439295883829396927930609971963662474147878158440839596929512475615779985395,102286268404,168454522594325096021949675901564113533564725860350,180786691213895330479568463007444113407]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 3639381976732831574341297570802612224102008478008472037714939530867283676848473456414132404156723305041947152131983862479850595419757090280485595266521638035391858224547232650953930017961537017867239103096486431847535263237509112324013411503489920924321133520248534598882605164227357243533875083817976772122823266325286187140256363147508337974205006853396258092976380346950791134228416666200539709388346148190700101480176637009286763648191149512694757077862972477061155250952264865170669394529673356601369295831413145804039792876049391299528364481911883149254070363562872688362271702894998716254833704437209586833672707579013998036605701646760388857183789512602142178648547937744772237572293594508021314109552513813540110172759703544010682218822758450591996370699517606069650928054128912846039088864984723657725868635995555490041443554767561576107649104545255214103562479492279502558985784327897664953822017949590668834004789778615098076600109995019263157816767731109994995848808386240434753131767448504556788965841671974288277538069972158852849502259649820695025825841198229587790296570774025738947930618843876002384518168865027693600552199178105209266749059724978514474117315420845870034915480854695092558297197344011684178137184779575807183641146468046939882828863589482283620134966006884937875531222655368420657509714524711213076060030458102252798554044147933920207915748998610737752535745666445202092038241764033521477531872923894073477394337662036034374144036397678333220047138684621539647688522792674840457054216898643889014945963386265813506405890584773408735594036891557829225795690813294729450193084762688157778299527307067967466571822793846900055571201397877241341645757805617556153574629323373533929701489258612653377767960873205024339735466845697940103178915608304571975564288230472794635642717967569004871289876272621438035485342186344191374960197282970861757890957695814376697643754513625519803349879799618670158031503990400244211631185152443421300098911015479554326942762034020229991966177645170612432757058204040713874863997227389760741217255238264130328888518770537309999108470645726427861211612187906071024266451808378711863924753667434370745847663469833271049752497666404011957601840885439095315565232748789036164500994548496724301989159807966271777944564185322279019953997251290108087866910683794337359986191141047655171328510043171400686570138459851578129381617526759010879428606536173404736015799012493821526786528588280601447220781705892031910319322518961619321860614314950156923113867106938727438314084102721010365031886084150049202711332026039736278061563304941580290667277095923431264687938875730806471099821544416222276764851477108881906579781070999519577951992290541166973987523822591323714360064817761721371948091544563813955455795354922841803707862786891706139539767570658286704094935859326134446844134836975871492734120140805532541196322501642105414760074763923468469259297265598811006061387599894082883965937587372425985877840937457986126805972998203345102350163333100722643769404308731842140512712803589993960270846843514381383187673263363734612051289198782324767731202547533899954810667499638740268512947907997106217620293036085912279476591351898816951770346244971738653503457444869345799856053404834951026725679217905169844190606379986567329447035845453624571452181277633512420826673309146770351599623714978240914824070576133130082572783042854903421509162494013071682366027160190132057292529513063711329366219360535275899575791131837807042763544731327862122980429755102276278810117876941037852287616629876446215672386971246413)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [180786691213895330036846605238414874624,13202983128245516506623520665225158532456880148,5538029581334482064333056139359935450487536928157211735163366176665070076870988655181166998090160777733692316955877414954,676029001627744392618781218122847438393175839732744363814179939914291000468583671719632108169358268251327275835955243,610769428864966040251399930653505968982283274523355626632774566629703092408767535675474325712829756646627676245825663,249914984625695158228618696741105604779,36997412991305459100454209546623162,30830530399284353119661683441015032,252563705030937420756268510750086437113,36348603640773775629360803890108666,252563705030937420756268510746865211654,24015403004543193477223899436587277,36348603698803543262541502466758926,364890367446768142612498218911770253608,25962752089568706389877770529839457,1032623221595244419149433691806615792126303968211702994617657431242660377013396269373044636534814990768499,27422996422752135257797150006942070,249914984625687904230979148989682456951,11329021263305985529095083601888864744012129861820592855417,45367538330292077071016392613161038280214044897994186010400644394365056241813587859591977678137195274141225067812362882488698,528259996122553125859839694090074859684572028957901408817184348550,26043059639074307014221981877901703,960911027232220818239393647272359377425656651473590666,610800392142132956056071990435846249613614961727942196919881714831976451550935696403630090307268215483353426248702347,7847263242607742227210763747446380634049648053007063194000,107068917050387563242925899095298320969759679980099353473816978,343615416905822228274264701989685369235,5120677323338031513768032311704,40242687687381390649757184340433306,74556815046992924835375968097351617581511760909623569078600779366893260523726371214242292684106932550926837324188,5538029581334482064333055738923487739487743264426551481656402126777091798316612388268672650928471750229858118073793485213,168443773352013172651168028938717956628601035135393,29856974723800044570458016686971298,561516921119472938775227178933564948712885494512811077180143239307035549503783948826498184737335916901222024764037540,20563339771269161309761520585585154725876177332,329669233399483758415451884721966324204,69296079661579538404903531560543643448798830218634291499272340135245472432515527540174287157947262409862535027182,244588337016604172855156494590861154802,2510167335832447547428261149052109513595379,567673484587659574785013780437101460270629260490772083120599752328081966526195500662194041393279209465289140309432824,8458994099313908439651336974458418194511968798797906683692332391859322287532620141836910580765812064289659388,1390277961541617553748894655698780962316737004810348056990279382767904797883532826115451365731616415266179167024432859134727949132367101283113471]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 1400789529461263134088798175846070075660223601904882792419367324263021878173509829752686790449751285608197054756709483413071645265763828856186260057733338995369838032361267254362399474370703596376354864333975426892218026435903956205534993589474855378215744618995170017179808090040436884654829319715519348540359848007609021029093081676553114748047300765341200077398122733140458067435435647760363021570097353219131996773704922458354585354153421169359426454365995220598543762599752495373477840763584278040837864385994379428275109034246682324531563990492448483651629592030200106135590811244978971956236527571929633945039407758381396069984298659850289506928403945099333648946314311919596156075561621029923540697577732489639256170189098517705011669497368084500319012081555663783971779103616308812378368409655400738291155848213174942157940185084946904524123993262107086138974408291540231762180566008133978846620211107609970720939968799724807302186166908028536809331830221642884643295887321718830689477458038232954443242492586626885056145750946668812802485502835989150316974053407731996215935595201769109402149067272188870090860270100609150967537782881334929579317640426695964472911438056014973667316787232515881864645419734305937831172243502015358387002412163397690772868293454614785810029931362438049238038354205949745538127982671900147172492473161372845698679646201550433354401238549756957632047016572756052785063684065339286130242359558245919227295566500288741169854522306866171854094464252432366920043893752191433025664197521459909786523192245308939672388886135907610724574125691438633689138969813492336837723224916127307846766152084128109805977041027863451218006429516993790639122132399036436797137553964296895872981297795629908827391968468650853350838890463666502798586716452755999961571232495062180794633828806083146173120132307290072404075537764647062744666650978161882572765561789740732444805642796212277447993339425713338791155889822395441411119764403022737048725757968151828957888310601962205479905715853928065195588242831741479634905773710942226717222090772000097245077831005048381456195149682724303903313199182220257833486157994444856273167991033379032388923607383152733872186146172437332806797747414463849079530036468837263624011396340874717001539069114833607864904482790197184300438077490904524932843385062227360969321130215420248669762660934493216031978124091299887528166839874047349209853608671077425470446246813973213310858099759170972702140648948748220973717782952693327174311269091551724318839602080719122676560127492005923829820051389216770310520619442644294181835945010513267075400626780988704733651379540823551440559431921447159198013594921444479150239618795830289362553021539914239929140170519895668393830138802079943962921837164923020207433411744886202062343372790762068813347259995333477590764397822318540836424457148950413573121917069832460746578375863304070906306361918057307598983134013227752273569650902139953730169737867052003974631244119419265627194704)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [2836646320513669412425570823782266377968256,42918846523059568028655923019422345,676029001627744392618781267021160558414247348639124205917084673584356343875220836695161477934167634046344219320228494,4599946617810722314446661049827838131808626943221485235636552172774386996192313627705570681611636964914396656280992324240,492563410275782602614395924122788308281977138007252860398015917045269933783698585110208598223675365917965405778975377,34753566459996380427636555832741417969961038425321494710164126,2204199759058845619028401322974412151444864696478759842550189215135276560914469379256943418017,29856974738307892149493521744042658,38332820851608633119013825057829687747975848926714347258348935107306076752746105316932907140112548527294759672483,314022468416398081033993424986857718977906084727519451880235463006869142527996941013043901880378770041771100463012516,38332820851612460907922886411916753918908282042766800204727909709217720049308874659582903206432508797959584979621,314022468416398081033993396468354414545518169293480611548048737696106626656171754383237845633867399399610689872042662,38332820851608633119013825057465385455827546408261398391018241420127907205470698949725502636288868428736704387751,37848026685302999423092660892561399986432548070599410044032739270860947147147272165416528712282178157578038288522460048497320,314022468416395841289251247182647829328057218877609458799768698941958400866246901394133152029949236912625868146317993,314022468416398081033993424986360395741496298085364069632088642166768686377199593295603437903485610544758567087479466,37848026685302999478141107165807471873513364442410633511706542301894163415919204288904605322148173873149245318152019740039851,314022468416409279757704314010397425913372270429854302515383017907536955025770826764115544791836870489208934212147884,314022468416398081033993424986858022519920494997686783044752333392971688912966326079045580198860864126005720045951661,446097317110909466358946487,314022468416377922510927900449648908470889872348782792825340549902274531677099328131334840663785495123708106604911288,3833341185253671335851539014318062776516286010452614217676439298214729509605617039679387801304780121595929978557977172667,561516921119472937408095314884231482826390209805487870213939802617660310350638845359501877355430282626658184724585152,40288013329350044785352,249914984625692740376979460877364009681,3733735970368301969457898134230,18323802805700177071397231558607099100461631549675052180983953240233582232607266407140043670199000,290171713678002073629924060,74556815046992924835375968097351758400071904364670080447993397172224516324356075067197787243579326032659588684509,2572472061267243183443348715220689409935760049278592483712373166475630317630944910382209324745528549966323376147349674718,45600675622578395650789,303081509101040876746742897576557943526,16714488301824730090027308998466280,250564832167677445103468593877522422505,250574081738822964200127396881602026224,30507200271690417744706725779118833,37970849813664483375029323817425652,108163253709872121097180694791625973284947055876854,40242826342711010456573848172534519,169708076022960475622626223186913448023683832634919206948486093600514130608888685980623890419598264745377106567606989289755270909280733207292,93302371917535104084427713125897463080745744654079095628081536763681375053273566775779990969274773752173290561312488778415631142257785062735828991712000,5538029581334482064333055738911259555690191027587180909472734911372466816648231988871867162625503606712973188523523939073,3049099504547007381474554782094352685538050,204715715834702797636837746145348459269,44461082167422359932136099688848135,5486560503535783591158812091441884316251036424,379790538817814476585513022561057972273960444794879259351143069034126388164955944979067204004012338915903338130302459850048772873,204710523230804909330594681593364912907,47371563053654512605980,696967412583814226732186496665067318254368,2941594590952405942802891414307,3179279078495198955583523265318,38674346646290810318550787417419207512519348156496619703814270493250300064337737549140673437147200360440126818611806003632935,350926332983410195683655685715863608105,2941454345225658593522458630955,117293223019939310667490138593108784160215018871596,383165177455254058511779487991840815487736376153185083,1677031148742581776241253940384222216330055,1607519186605733576692537134727423810386756514615499593,371667483073319901801591887255951281769145065359579637789741757591713860242593109481304336472984968207038454860016760244408523600,117299244634937572902422251864791301887882577419090,348932491296809660466281005539713424216,36348603640773332763359257603644249,249914984625692740376979465275143002973,33103031852386599208192030580415327,136924845225330047798064499586089622369,3773490297352181487535102892899,249914984625692740377141590459922815849,388071239078751689385286507,2814896167119304057994264879638778559404908,4599946617810722303247116852906422240901363625177858864000297057065436306669377133849198724109729087391267524332591618925,37848026685302999423081462168850510965380064401210978092809462209297715074301935095980311649726472948540155604850665326746479,60277676143728018509414377288211616640121223401993153470877674387324413524052070745828019008050485339180989782899,136922167501574935201461389091970489205,26123742508572972948343,27259962848027053164765347783373087154865343347574732136247760875067771515258673601403,36348613619248819002176310619413373,223313615651037619525986903400215523229323323525065413626292305857281558099010151100226430,13167719555614527817531649824205329782929833043260092816255,877118412492851883641872908759770636015395602715381948600855665540,330042799611146500409760645,1677031144848408590703749141223767389379462,9220546855156625615821563300950689966162812284866598542219,42270255077785405874425325301439372,35421207493800379325326,9101173711791128519940868682200512959637794027254338570878637453526307398852443311681304483902694579895376783,49819321750746959640498562318226617722167865507627547026889616,37484418636611283793597867869281169,2703769857682865580741826780051,252563705030937421494138273698468502420,2047303561031487377150436827686595246857109,3733681566197788195914233519005,159522937652562406013775413608962366371,30507200271690417996972085445172132,41070674533155461269575613273857601554897574486604937255417330685921037859670106593063512675241062051544010521069589863963558,20339439441622902250991693577708638945314905000,1677031144117637725396971433747280679771049,3307929332865723853856846683050,38674346646290810006628255041377742267616268244628165251647384245632105161302824770778612620679716642955926825897015726152623,45367538330292077327906162671552695788365398012846615243238302237108896927356995969432873819221562806885742048238435005733810,233962301564946960096413498573700242355,25111423198109535113332885581654124277511383157483258131880886,2047303554053694738629205264547179759180727,2373971310124419751478118015423057409514425,1496748683559338275923789573420080080966150396565920703,9024147946090807727622075473780279607283238922298585258944,35421459800942292016066,212686865157389938222717651478962510787,7552964202039888681551870985883288603421395771230087879621,446099678294150901181553608,1113222863857305797367401763815630397636823722988378927435992122325587603130810774898645197725622662699977,10073617124970918783825356038255213560567723804201278054119061148847123478365113853348925330580910981811117002,25962752094406770851584319121529803,9101173711791128519943355480633742380224175804135825076516171122689749335574039854876973845145034473628343244,2052698227172434172356616876867954600418253,14318020388176185384215104365935133688061860814,74556815046992924835375968097351802854282515829666422011894316291540439872039122841766009339856520742908270320591,60127369418430493483202627456395057163327287354400985140630819191764430431920788874730849625925449627145854884816,24502874143112625009266541457873873,2069001871613459173593639282677774916885458,16714508171728172569941815892155347,249914984625692740377141594861191076820,34888131550802225155689387042216917,68544546035091911471585348990913645547077255689590898932770102545807874007183367958521751528016885702497308613590,43243335317791163621579481021979607,25962752089563983933305315077921752,1238660052619079359413216785341741800717143371181062069168792420533016474404297011884064942634699816704985,5709682307680152672496673525822275573690670043,1256566527356685258387429368830067773543291443125055481800554041431571279053681810976941093752924231179228,45367538330292077162763062776070617387853429027304158564971083193236698937013346105621605179173464873965256885905242198219743,107066489577462889866352630024235140246282740528980237018569697,107069505615490646057029528997785546528875578533956164713028578,24831626732744891826116020399843688521562334798759557734682995362894141158752162978788,250569294921735001846295281856107617253,14318020414759203727827894992865140775942462438,234620424716309014562779574406723247079,2009142084206554078047524597867788462300136,81320617685381564431552908055457969918183344969085860864393919229707337639623527212766348870391349652271918259178,4610033531396999289925460186978400510368476723831833691480151803964077140252552251234493462970895220893933175964545686507,528259996122553125861043972448402215669221564191593622248404130796,14604483842678171126063670352780271,38332820851608633119013824560142097163042411237192416301511490895315298162978891763537546097628313692464211926001,4415972265572616196957905085072841903035227122,204715715834671364975213941032007900147,249914984625687902164655582360477866996,11061866597186511351409974675896925689316645877,5149982904610735908258527517686,676071989424578165549626542642768698267015112588240162462591700317200412951813522652085469875655043641843654769515511,11061866597186511232567729575578131291539872760,152295843309078862493384623945898650818199160412469507620925165778402788691831470333629867770871323641,388070943804739122054142970,30587775312967423657212670842018814,4179560028158991884237173529599]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 378087753679433664987759805492196883501387086623142786817115944504872904300312192637388089894810552591815758549836650260917726856961117959212014498617185916360754237251579644282587501880288867354407736836890359709322609853779585474229241129329491224596961716809279298158118710991821824301341487421510356757416428200437121810323169942980959798131347181163355173442299464798530310815297650730464009184651345042148420114360167380686192423855371730742061260335453259944530806635778514799891593539552806268997049242932076938311324946984698153261181237013944549527576236734907829806703094724845121235503167796352658952750803270811505537745325275600400650081859655324243239848012665281473268943425586702367019773593092861583822461221731958878002675972544797501051576630879519894210654040990888225080105271914045723244060190816200794655804600711132365038461293591157062042662129840624672072747909897293032449528986219139803138490182726748732938497042470975729861857933491872949670336274142494062255220514889811921793501088853987788957833396823431406249167564317036695574089053664134558205625380162372402475400465596262132585915115782228626800612767794612923021561572660760107995261630867823482755119474029484925622959545606906498167630147962852409511712710700420902661964338256006545458443184722707292480814066824824143853697373459402540483174019209925089539105457885008566403352607424153005542598794178935418967126514511934952669895758047150759291588255190264583091381380171759476325323145536242983183231318464225533275503102423940582521725027938124539485700202540545130398057433118898565380857648231102177465492832595097164741681522339756937147942931281998736042549655674001470109522205414814282109769087099491618826002119783663555611698320915334001123389936015705929002455213851388340719503497412549182327305373822853257268606373853182190206998632868940398927949642466331232124157781555434212013527974355261299694246002260787359566577289219948888307475654976632546847387023946638270890194301825664356351179292105859243485736994055765986061206240941810483107454352989649516547072355919570377030101364741377368916342230326023676835676939835554627969606633308943625554727708240899121596826747673651548520637777596187222230063305279170190793408634256270397048672177382428246576480386090361961855880738227110630587790777467704414497980909508196959860706711951138481294068663498501695551217867740699320873928391512313754742450793325019023960168819840052002777676985542745758398169882191845203858641749088655882407552563006292893681833883748102182646462013597639529711633564252122842321141383827376132381688514246327495627484077532749830328246208045001627442900232631930252231503275305304307332769238206694508808649060196685946491128330064417329262433786812229460496163939210667619774908977727813619196883588634789071824052105099364618401473574852609742805586388410359779605674626398620720500892383694780755949428774851373459522278513014425428606151240989629112975206720195221430734556391800527978484581250564844191497609234616143768174493945614171965770214949567848065094099385961507213101873998822696250082576282346789230063630000618621453725138779749219836545743381482364758391058304961022978353201545907806814440057898177434255026587964305114532883197804585614821307856582969169499706956430127398102437935209559284718740110384796058103022071465635086833042006543246354677961203476658699197289532263136033055198264339026682409979236378868469530769177787457455435022338340526606854094998643739987359347363404203954958745811437918126437475737086592618742142105103157813829431421108676453058381287745393095434501579930607943647387899482103548)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [37484279964356260222626800415054849,343615579006593158382684746884321713156,297767842590622960051455434777733536773,266529037340689135331563949185522998282,26861702229149930003467,249914984625687902164817707545795009549,303081428020920063711476432574995504142,249914984625695158228618716532314905615,8238818232178861562310504453171351314852420968514503499354477246158156412889313884563944829471249361355414547,314022468416395841289251218664144160645252011119369821068474444221400889543139392488166861068611040225911981578755093,561516921119472938775227178932570362948468803282533778917034185861800469777402973770977295902687402247955870675737622,21073691125901105723597729846892141094624835423049016361527579644509246371703990970961759044819192009188596085310370690997297,742349301056656129060975643788103904195851593319554099,271179793743946081863423007806225914933,1125555036029861525368843176385582271260102312611290166,850787727663722854937536428098011226918276921986850677017778658361,30587775312967424449863800934931515,45369565804848620825389634674798736372781450562804634484831951815659268931256290286962228366074370818836244616694100312300604,28640030162088792050197058114067517,250567915232603412913353430185436879937,314022468416377922510694150553955359319347899794785076575260011313003018843000078533975454923167131811493850667654212,66263839466624786078789,134831242798593200716016781838597741825683110337614,4679299420362849252296032871036382412649648334187717123154697326909878132606134062306573867186208177366604879,310051034606002171724931949902294809575599265654220993210289320411599039287733486821698369245946703261001468376685448022945012816,36347989618887069809970804823989330,2024940593141410843438103359034122624652562849813495748215137394898308731397017856659445554259,13045727560882080513620531455540520705080953712498487401556,348932491227475346269392866984326143062,16415090826825781185439051903163766630641081433,25962752094407951443218230672661597,252563705030931376127170446398963358814,24015393153007870083274670648597600,33103031856013376667005104130006114,14318058513757038759248835857827861892312439914,561516921119472938775227178932570362948483278287715165260564734740078809397342802051628034852882335323873770402323564,27387855146364434054297886782736594248108908522200680935059759379595238512,31402730989598075675035752245063325087195335254759267058508095214227633152309181138811825785465011247963185452691735477066866,314022468416409279757704285485924724867286859852190245028984215497811106493140953495241922589973110974496317372472435,4599946617810722314446661049827835147565666470091362136011899176787031141618155424925923779743322595227778270024177917044,21261984817746840305614416610103290971453169677943818385022599988372185994218320133064977975481545568427732791332092116400268010976287862,271179793743935201531046476143653559420,27098557094836157474870455781858433,45367538330292077071016395894037125450752799189843295063288438340283341746136100114945622139302630185819594860151647447915651,2221504870350406302625161279719902338653317,196739780002063761798353350045605305479,24015571418791378817272311907097736,82372764762464241350512399358215696076707670933403611152963186797486194755045711455065447336302929156099423706250,3763492480381030438511077399693,25962752060549764190503218990455951,5620408539512755027140146931054765458236447888,24015571433296865213048790492388500,196734181541973276900448600354816367767,25963197756447100751516811624717465,116933601584033242607243033996187017525720796601499,24015016766041863045010915011599516,2786688632000993360155136049364506393798438453602538055155819631490991396961229982,106870600178746003567579392354559949831107299908980553555188895,2528847396715886527637037980354762615346986520854647530398226319650637288688571594476776991630917058188469064343914414984137860553889,21905457970150020451226354687515810,18724300374935347711839964423377087947769999392861420575870615150267838476298487474770317803822244,244591987919657471765212051955220913318,265862394982954168886102676221156924583,36348464991490261164546344451316904,58861759635148802806123765577677272310071588816921656580005631363255475375,2482843722555667435136162192754301986938032,13045524001472219136027974776387593668905564941460181753009,285804709508816567281951479211538980018,22068687892321207279888501615795380,4679299420362815857126742930959968246042712894442289948028012609861919656321535814897453761490010486727613882,199442100303367860702299381130344929647836459055905273431996239699790737092568668653788604,85080734054259977307366579462151871936,2201203107740681027510699164375030545332438696219986827590162142004583243609906651,2941483367563356061683125034463,374362029834105053871847958968772579669332445146356060576002900858849953474807181708690507439970492453825061797026881903962627563,898207368608236591661735455644284970702243012461130405855407398925775002926780523948304113009511644831213,889012816660039536006311880263509061962860440328445427,24096770410870817749105698128961013,30830530399281401442425111318011382,2941496666928071542907461541371,9318461902378148855145492951022871097001289514183333060095]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 539468723323699206289722030424079238957287827098440713780498327102933423498261435855798452160618162713906705109575578430537314947034564660142264571675556861167200510595370957927874113596682604872446481929499793693701647646237080497979380681923028677060717495386153409261085094007119276849462411054499065266461477117763459959902786274677381826961707227222858570056577882285887833082839669564372887197723137543981100179496730491293769394357089625067998793835103271638985312096688930528036017996271473563678130006642804980071471702168290337384263937113568011099303384307436726361744245699936033555061313518173914550664591352466297563526372667353213932922750060610081169522673342461239030062315566774670214404529661863917581893140929898129148502582828685931632246326413703566557486568509322916052339831309953040442154035360533216246560929714730017278221254033697789070347753508220317448176785357635038852666808457138822744354837104161622471918493921714986615024116856736184846661703184625716956521480310105594240394313022175511361939031011298583390395353683892975090406553688937656451359486906128882915127696285141517134008929048981416571197624078018337996198672654537539242359233219978966918115494885228557972664745273936216921731926033369955091119159285333149480207297821296094638929041504997586725234885880010327690853192613660501245551530550798107722941535855593046421570870777958525609797183878360623480461493151468695564347679951343852995141750810287492460870696583286423283187988981299220726000383837606066187290283838770936535883442946932916787854908257689480549342430505149516477667560122429382910560425941716693163358267788742721883431542304812720199627203308612835330533006087805769376107587561448358036715680917046453316788693173464560210339876652295400333165530757822781100017847531505054604076164297170165545717709498962430990551046299352148680974360940674494454071653118832945804595638426836278194667859251452926527988825672253453090869486776994963436355133293737604153723196482558056900764165058201700259615270500361641676883428998068083331761879751512271505710759342828167756644836554563788416396767291674921709610253170853002595669833311305806874062608536500336514946900436520112007404477087826418211106576806809388231389167421081191140321076054656957631886567312469241034506223853238642960550343449925565146710689775914786935857610842833783896075118269395902025903609920665213065656184803051018379082895619429601380240188145329043125340080347572588633768220014260913319065801639596742486210979067412194745738401529634869565457494631860437886295527482476363998244556402802145633920385061176428115521733777694366083431543997183670492308315491830641975280426185553785496853690410185473696949342360169026127093967290963157440711747792070962230863706651914180755660777660356659876448625562993278476374844041611174446011614757239755208659665735663862158340261240843801082483986735047046227649588975116396012415248899379986816236531994221072202917943988623479942155094016090715720031069999343227929819268506098299983518199669902475977718973420099855817595381371520996223480226002589061084066845122129172642902664806840003230754894326461976909920150152170902)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [60127369418430493015943229695071391437512590173992206081699313795494333544420436642934875483959283939556410367721,10055269136042998211732470199638096516582579467952986208392456874987787048000922609937118144778675155533668074,665273915421744948293205561499003452925669061849252797109237865709073045807343007847069384824179627499250,2941491830929447007632860356342,2177973983284185192088931761632634967269111,5516518345920857878089835912955,1317137439660976751701284066221841639483111674288447228,204715715884220399208252957143729348350,84776730046938696971980846140639459486599932550915,233962301564946960096503596969291161348,60127369418430493483202627457548583526090400914233760273592438908526192636600141207725988431376141636885406654213,186099059659935638877296115249930477541,1110994602314944519411624819106467283268273382090037689427229217840935402927709108078066337180728032337904,74556815046992924835355596243736603001040849251972969357545812120397942863741425571943808013137982244910509694961,5449923915134934616417939959799836286367080954669078913918876595264294622701936458669444168768141072636420085,5449923915134934616417940627658983231489581056172546553735517518057730779510576822654294432725690089967034365,197397659685322313485423255928779120639]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 1421425147084266562116442653034361578198762528535809498849308228266120609684670107334867221553213050544595995137841107833155863767717544965717802535789699970487442764358714564981265256105595714361266828012563504639467843220794537564605175917386907197602257430410080098163615778435541444564074027915469553785396640389625282538506154691902076475254583636419741210482436914058385112833658960948875799978270673547897290820692568307515376716540409533091191164247835261840453169798087511979868310736133559663408827862084373581781446701879037545638592929194545266215665353994527684260325450001524106027926682776793587914063809368843592891785377688878079548264640374440813461068211416071865306265819818083158731586196715341911793589497250305441171125116987560477309378440925112949508266041990114208318007175180096879315007256380721445015665952912800866255629588568876539170675803697681945508276735556855120132645495667890907287426261027295598242739536441957513174849982584707178754959836347728655052817986242806142968117620714784519610466715481560538393430639883429055986431665597136165096006704446183305368360990601503799224884069317696722755637601341493089775348129086491458422875369804991824621300722687713618256195689385238690695699766838738451976641847111285060894784111282405827128141574228161350386832294046174131992636530749188231435048924183110437740199043547098082667646603272515950925362196964619260986447419772790582863893999628213408797187470609308730639875813495918591734230007316792171590493887643978101465885136361374616730618128392097031122339357339418675154205326309269482773447682271702513686748453349964924863109810272280389450212797673992477628984638105199790468433217247576330119296908374818279959310569503080495740877744460098979382992075765682582483388966012234630815524636984258605669691715395595711939582433089524515090110425754788688461357247761380836017421325878351606422871944312310376858997251836585376321119574928484693209780838427904353781078731195854403717434920743638301589496978893963944380994743517998728290260322251573190802921931676552374984380868133743760992514958309879099374141511423057478609345605236559754587805257045176550557281554572614146291836921780341712956500664478250387108301599817195051371287888371422892655382551183209053442919399494450190340380797539620422365995166964484140631944704858757837992150406896318689449499919845353012236868734150250402858253485200568935381303275484439877047760195383391775542612374701445077630090902779162339626021638289177758426716426453031074596528736691870015719196380526333953876393750858568673257815029485967333418625160300961778331889415276050036697420094501685365447607284253207940809275744300093541025608747992366733697216362558089974174727384366231755502340290943804175630851514158011324768020158952108248906078052558546208995306349949991518764)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [24989711405599531839307121832534165,353595011656118440685056017081438380183,1256566527356685258387429368830067773543291443125055481800554130634552073176174377119814184346370255102104,249914984625692740377231704237133832347,29856974733472189105285956805894300,314022468416377922509692869957754353067292752854670971326450467845900685430434179197046693692096169751982405127872670,314022468416377922509692869957754353067292752854670971326450247151576292288698377216967834125336676970578062950375583,314022468416377922509692869957754353067292752854670971326450124545939039248993263764590642628876615405066677777440928,314022468416377922509692869957754353067292752854670971326450247151576292288698377216967834125336972280632622782193825,38332820851608633118858992914764935677159759869954952554498321185495152867272751125088428417039000733246231257250,314022468416377922509692869957754353067292752854670971326450247151576292288698371899812422452721330719249770517471395,314022468416377922509692869957754353067292752854670971326450124545939039248993268417050926770619418522795651065028772,38332820851608633118858992914764935677159759869954952554498306218986699127073708809808617672154150793157323890853,4679299420362381972516966908540641562153290999750360419250286636217447772274821681154583715591320594966225062,38332820851608633118858992914764935677159759869954952554498348123893332150475339455407265043272471126215510565031,172635677703364619258310799292535788547284436578383675224020301376005848173187715207949183754340081046560794915072827684783497384,38332820851608633118858992914764935677159759869954952554498321185495152867272750881729228570307805088762522869929,184143670566336260770253372433243416803951301258106301432828128440598160310051926015227268860780487133811726680246785785118957738,204451309927572697730056210696283983380815796000369376130881376637060272942497573184828310084254444472795053159907901673815777451,314022468416377922509692869957754353067292752854670971326450247151576292288698376552759514140349158122679717993750700,314022468416377922509692869957754353067292752854670971326450247151576292288698383199061742438237421686035601193803949,38332820851608633118858992914764935677159759869954952554498321185495152867272751855334407147159400649226549567662,38332820851608633118858992914764935677159759869954952554498321185495152867272751044038025419534770952326579593391,38332820851608633118858992914764935677159759869954952554498321185495152867272751043978601879207047587521819156656,314022468416377922509692869957754353067292752854670971326450247151576292288698376552353836232878740518674532810203313,44045426392711579873112556801674064452227789264726621699436832265581951554105672432763841047820525225054478034156139009122482,314022468416377922509692869957754353067292752854670971326450247151576292288698383199142852264775253801330706084896947,38332820851608633118858992914764935677159759869954952554498321185495152867272750232622785728855922330343485579445,314022468416377922509692869957754353067292752854670971326450247151576292288698377216724405589965642493646651598676150,38332820851608633118858992914764935677159759869954952554498318192339799613583574562841967996573706374371164135607,314022468416377922509692869957754353067292752854670971326450124545939039249042267748659546124440943234753672442388664,314022468416377922509692869957754353067292752854670971326450124545939039248987818582105909718584085118612876889792697,38332820851608633118858992914764935677159759869954952554498306218986699127073708809788805793756108782200892268730,314022468416377922509692869957754353067292752854670971326450124545939039248993263764590642628875287203464572865454267,38332820851608633118858992914764935677159759869954952554498321185495152867272750881699513171595606138598172238013,26444811223671210926017811725301535516796514580802634235983058091400897362438882850162739784410817427798525487422368569729214,249133487642390631251174167168330478016134190005376823059708757878938092046509259185364391039958791574279664294245397539407896767,314022468416377922509692869957754353067292752854670971326450124545939039248993263099976644733999499112331784912740544,3712378258144715894031139719014323920251938551744473324115704862459571537760256361642300030613935813395675951023068913857,38332820851608633118858992914764935677159759869954952554498348123893332150475339374297438505735665885670451290306,14538282990861417237634706073387063817143285182806267612451141711640971142397218411889763672834916305907131707450646663202376263657431235,360820133009093262320538065319313935992650049656640484961786529919647347131233668569201353196638518233553791571844783911326556356,184143670566336260770253372433243416803951301258106301432828128440598160310051925649851859528054757582890518501176030871135822021,314022468416377922509692869957754353067292752854670971326450247151576292288698377216967834125335348768975958038388934,314022468416377922509692869957754353067292752854670971326450222631647638434476643483415399720389739070752108012740807,38332820851608633118858992914764935677159759869954952554498318192339799613583574643961702890865942878580497293512,2955838529610492004929847831095819763651789206787198852806955253034347905803764507163094918532391204582345933877439623285632460234953,38332820851608633118858992914764935677159759869954952554498312206029093106205221681678531605284977410079994257610,314022468416377922509692869957754353067292752854670971326450124545939039249042269077887541909358144466265825687478475,139936761875812416642007642664434982997936958097460629796310670171697217676680932099736347932044868230384692701323046918253058369649136214220,314022468416377922509692869957754353067292752854670971326450247151576292288698385857598873550004088296238328668332237,38332820851608633118858992914764935677159759869954952554498348123893332150475338562941622355384540628489701793998,200727545039799747142237425732306903248,2896563935180319389331789792725976390639826,4679299420362381972516966908540641562153290999750360419250286636217447772274821681154583715591320594697789655,244588337056218254407436643335656612056,36348464991490261110485553246937310,2955838529610492004929847831095819763651789206787198852806955253101751067699066212918897886854726146818389300748539008785093627060448,22124778550444591208909806031404287723499331835,31072203005202951118681218881530932795595347361552602770975599660732267573118800723908116864795733196937188397168949100388626,40242826342709977006577748664558035,571203542524704830629512562077715034442561797404884426414186250128414879267185456974957101099828060987860,212690516020800142246590349681066222038,38332820851608633118858992914764935677159759869954952554498318192339799613583574643961702890866105027960976286169,2572472061266967941199403990693923660327262231385464597106282232471012779254757221278184017325532235569271983213773955550,40242836246231619959596417774166495,4446929681232726042436055835105,27259962848027053164768640600611803397322182663168102975069575153159938784875829830125,4529338222706783396498711678140865299564152856122546953699245535034335128784478350176389458935354432625453974234840801780,113966124635659147669655233002741651856506719928708227608381248663838253038830038101608670208372234935106894608251958638783951994671608694599967219753471]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 113431497321147689496384490892856200726864881714293227617395778251286731007775811885667422199058767732619508218573101781844253023263047616722081958467224842815055392023227731351349948352538127358554738690100540740156177855088498602527755422536563102296240049060830196389036079390128536582580556333187664127215715126726455594312390434184720867739478288069126150637491680293670122987270358757214415501820942349050707737348037928590730219096685399707604394971168943718632992608229328399719531306326015128635712686371053248635265866439651398539995228167017489843109953171401544477723409934373325662427033597614687228528673769271142299393343292141547660506870776714125161627663825262377061760884374703878113897963697977818491024600667780950658185718032858133873746262893518318175614528150354201159326756437572643833449063391304289557999602779699596585949132441376810563118402658578174040461110745524317830790246920039467127065503402907547454080776791414808622874840272358474390259906765949824845307738246098834600654640434274561780525584624295126589212371639103249382769652139282094927323513759559079965258411499287319017952366919313475089845893470349146099304571109753792259936062670189212287129838113838357089349291660682530973312894004465680668515646282691320340884116398541901428979888317124764214721687340518359519496382943659175263580625634430014214000954199270478256610462516594761808523980764914415723467789172636473058517002368563965719308512069207207056831633478828854340773908385445377617475966175642218438229868979510696904628024307750346707342734969145111554566370919235568451403125189909900913774530054935339323239848332439483744657814915337135997485890896134922138067579273806659690932041198688766684502720927310947007953819002779191091837668569491117877301900166082226617150109460811608257869219760192731256440900808123547277912451807256488107567064394660992640175957703920293573423054736125393636178971058876580388470103917803202694472066645688833974403864454134495503317557947853245799799918831224223209001199307684036116233348587235051207611494589130926725276249205130886140313237018176885246456381242981691408005981761583310116443878770444434615209206555785634132003232434838157309880596565978198371638184422198754262344016125607881829986744387525901947081835492862870432441465336324774569993732395387620771469858117560648753983924951304823464997325081802008017062006407271615744882715241665349039793078623339461459018900126339531234742638892861874686371642570491790883148469113801793666007542007595978001134405303374376911891197519744689700194767486396824941071368868860090886149863925596326781153546425614687546535345330642511092172828903897482444650904295368789709677542626153946691506495869353172687047818775444951210553007523420844428834886750657163498833120131366494720525907740272574168147410153933076704907473920780318570694700192814916785076253785879719230583000968465313786295431584325700031140134332366782018411702903496208314111092091787251393640093583797321853122483527132165445793369964431978526282632493832217271342802816253)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [9188604003168638358319673236350935948919743097,346278497435313939672508409063586046698,7846895031882913633248852929735000331746253367525679145727,1005715116232771188297936788145406983200159177428919526414036209055569410226727471544962763801463909098417,492563410275782598786606937656553918805178193317434150094767833341411837377276963387656525495504356495097621303632819,38332820851608633118858992914764935677159759869954952554498321185495152867272751125088428415415525114178089100218,20398420205494747792688629274484100375369518653347769473470656442534875402811489168707179019214635051911226934424864637241776343949091780,4446988934242293590981405942729,8238818232178861631575200025381642832174978982880180222040413351766635260429623701670814335536146577264583639,67492398958009234018604646317158352869349609867382447969690230216861096597900836410074640204245388325673293161438,3327632183597052388277019993087535053084164690746998457498701044648203716713030633,67492398958009234485884410462209536378674813470197216010481620277264062347546967324806895262899311864598256264174,552897732264011647541333387517037644181661397354348483748119623697841819763245161279127059886676808666927849627821042,2218390975704982551454965259913026502668319231819472872322896012121800709885499537826879347282687531752863932580722744103068621710325,20398996920791124922196661766851802026493175288197579840308170259410247687309188896472625543832250866359867417167426497064014932795827199]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 63125838315192291134060730365920239994721657826525157033899211370667783085441034377106381400762671455477899504263466941553142958440438318832006518498769496276948425792109495135905420292914358506864440390536706378053976650715437160637966571930797216549663056758689177508982603241312424969131188992468652089725627124430266306329693137756600827415850584670812301639051094846637034052453816664416937405291026508736836106242396612403336937840618148491935210668532024031329613204971003703158720902777978396839688335203551460028978558067437260749116936052982304846983668014962334828955147803656259281254878205209322098604270883913485451789289829478662690921493770210585053239618102508121632817461152217244650791049415544756068897667784514927628075266323153570748201277180718578661370565537878817361132148011287236789839304027331811865057572354883271538566123577131261342184219645117187996912063793738690235032578210325372212615758067122426493580315996905138932882186825566404530948253478445501347707896015539179298136525225560977971762435338144571540811854458895591655391594925987609239470135656279103865020176485233924243701503192112764263362930887424661304576187202481059494821495402100810149636731824367967983046742635614107169228447893280552888151964692930659969648143097168473203289748817881170454776709820777704240952250929556394632982114938872789554830820362634069218983486303553971098982354031471006484311592816886597803822240378147984072223515804840261553969524817655253278224560965907388412592299284883815577983681072314245395530287153604136422542346397738898522327718483673889696113961664661467862260120639542384780672817129812397056897612929065913974713125386979218670386176566900830268101076611130264804449157524171602759289954638593027221669817464887477807996145035082468052074552082287707352893481093044833321060038453385774017814820835652573521577090012496947617202934983013822224049872928100582502470823418993795807296717706896970609881691917572947502188535986719707317880083816159988433184507602082929199116594869618097262733029441353390541686570306658486067836115754615620239495464333066313847295435521398457989940689956843454298850460918325225691014582218289199873756487583180701816094623639090334911477601880971324737623779606352845884470933619432303321775533118809982616059532324523269403345033949809247759525451989871647635125759241584413701696817938494845091086588211452777091985728929622255719684937396596721592803940606603836642080096941269482345977790089422605258073978074271141397470428708163690781841055553959258185490655502387298807462189715057020786880383477142119141288720748998216814657715939726965734989515336825277109971881784456387397880150096706953010006687191496517296061502339432217430031245067619795294290966447227289589376843679367240867455695957868883407606487409782709002632210695619229)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [45367538330292077071016395894504450026704540232893189783487151906166108850929141546211245039979179750377744794497830029993102,82525878739027538413231290912444981760232062338524642919645100222256597651201354459758481473030650235394468881555,2572472061266967941199403990693923660327262231385464597106283236929896076915574249381984513242549195389294367792548652231,24345959509688459558386154923137808794901733088996522854370042260459415087450860856520,4679299420362381972516966908540641562153466244340813221185013761676406459509006611066636737384483300856407241,492563410275782598786606966175057405266431213318636304254495531600982104107418206514919347994107022525201259138491594,2743954517935756754431923813123157870828379709394370040786685473331766663859539057849513123133205648074352763056005686475,60127369418430493483202627456395057163327287354386173389878940091283397959765370052174126229778176965650088568012,334955385490204681937490699844135482278854944994429936619468441568819172834416388897645644913721392587201262605411533,60127369418430493015943232678342965589673870420501577360137339662498747946500076751015769142761947644225359291598,60127369418430493015943232678342965589673870420501577360137339662498747946500076751015769142761947644225359291599,334955385490204681937490699844135482278854944994429936619468441568824288179442584655784345638840072655793199945721040,10055269136042998211732470199675149985138520650488528923595237005500833443093927590429744571661207357018449105,22478475410929719332306319877104909277826086579358679374124527397533832510337343961903213498873822037786119800541182118962386,4035079456979211049259884266906071756701560021611919602461360930183126181633082064384937325291696724120329324529767785683,33055370911573696915536971914494539830899179697044845604273279958817974095840066023889345613339129937543189435568246847808724,22478475410929719332306319877104909277826086579358679374124527397533832510337343961903213498873822031740162464837135119787221,22478475410929719332306319877104909277826086579358679374124527397533832510335882281729250584646391481936699521503248968164566,22478475410929719332306319877104909277826086579358679374124527397533832510337343961903213498873822037786119800545581239215319,22478475410929719332306319877104909277826086579358679374124527397533832510337344095729478712438749269444101160989474146067672,22478475410929719332306319877104909277826086579358679374124527397533832510337344095729478712438749269443363129083745039131865,492563410275782598786606937656553918805178193317434135283017204070935187891116426794762616659320082981069988544226523,60127369418430493015943229694403554541647728676444595587755339615787945771692790709228006309090342075465403049180,4620120444983276281084113691793105957459912740855693423568807813315721897909701243852764383976637101665584525354867991773,4575717769086439512511479325918,252563705030937420756178438757539030239,33055370911573696915536971641722344829738861064138443513726654150161129579578525554717197857574615502293276395735160673379552,4035079456979211049259884266906071756701560021611919629427889615563050800468717028134797400948772090123436125086772471009,22478475410929719332306319877104909277826086579358679374124527397533955115973135499905672468356993058326626792022310301836515,562748233813110264883479026730761052483300473704978744654140186207244634693006186139090805331493334620361373140493540,2700778631646068262806372788549106166834405,303293803175467538251661614734481151314551057295619065506694058786188933601947823640232287987055966003222430648649757330658927846,413071463209325571228008657693760857269184382082194313080043840743,44045426392711579873112556801674064452227789361068354153286194343361321449420539939374051226467936409915267344412916295247080,3479275619725248328994404160306048305324991721,46359122283477449969444267489054579022108146329921336714314018781414508504431648623445382431555587522519759198895006434829546,360820133009093262320538065319313935992650049656640484961786529911419422095186097065807468836198724110277618810304419729951007984,308697191981919742143193112836274699919472622865816965229347052071476159313654178792647991635214969804744494245875226792964498673,360820133009093262320538065319313935992650049656640484961786529919647347131233668569201396754775650695241253128905326213489337586,1263271719916741504847717972698755879937270,7871687354483501998499691075807841635354505588774858237175,1592449266742126785812457037646964734266745270385583352,103855923787075543815617239758058001155006723928314101265147129,24214229234569150504385313432336955503835457234965160538740476881028745003086184376526633816392215108169614084422504086729042956554183930,4035079456979211080617131410515738096961054999694010309356852930799948441103798082012122177215890013582330921953026745596,4242378718261277087365491013761560238079828666017984390397,8656052683306421775560640672904329952097524516780679210239,4599946617810722334605730861288054770330121505864377141467767919894537225480558299640080402696128883635458786629668414722,122767958524508201696525486834156125878925680838491153126713404416423929334067311692347268374340937107,314022468416389122055024685248029707886765362908642497207377091164487916607989491059800332734085454675514504402544031,217312814856355775222853439463722924707690465330359773829057794581924022503076714747684465954448073309929268929544578918370092475,610779349182234353782707741788858664182385222709777769399010645923646349414146812732729372746067121780042945764894141,217312814856355775222853439463722924707690465330359773829057794581924022503076714747684465954448073309929268191584724183278527988,2750798399584134128546403699760823998606791953502515051840999067790360694954391088013948667156287624529346530148196214509672008361468,16415096272009645419343064271971056511188641279]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 855524119964088370542043491207064882924544963858544050532572331586809989864565893602667532988072060015056591629130616915265950261620187289996878865080696297918187117375256385406474941319467093439665339814131874264129376702110604807422786879334335325955821013366149385932897797192841831726600852236962540765378683681983485625355261655052289828836487055550349055028928926932032656323876824256224084286761632831744965552930538572286201318081046911442230606312631816233859524718380307855462501803706577290514212615521019781226428848727956475410046450285339751491235870249866243279700969267210654784551421563461734215975502584135357234724964939741679809437000963741737032939912926689895615848042676950724117048412631036461846761766428492734776265067845762511780021208785001665713140745642359790653203035388013639673712945713112862934914579437476115560874829572265233471870141588627801029551525111211997091315825908126425163478271781618845085335960887234907596707246448825204268792609273504059208375652199072061097768269020734307158376900587800313026537166821159092352469634151411488126845236883015760279302174321221953648810357526650379824747673114800028274996400145717858891441878190096873193232823910132705396435465628504458520116342312172077157033447835122207689092101701711451387783417298840792873084192073466053831987587674584765885271403033966761770710075697161044085011761349726109839036011203652590967654504188170026354060292222691035972734963981875360951177026390532020466773024658430654217413405646303727494601479112454590827181898245579926303693469460174342072926826949168850992227460986276353508703640923258959319972764819872768748881349804125181070619138493862371306956710938998009802964273336271718634118551232941114571046342096652541691719898338908175036742304621826510671246522715885549707714106020656024728238886256747920864865101426563829626472627925441945090417027572475738679260042851249986850343969560017606542649560362796713933175973513128696382587673188247072251375298157435778694823382785873053495875934642521117276524167184527746416754813717149092307480606369376281245732376987628821626206671509696700542357616471306814038829956802640013161024269108177950523493930268853476170569686150456998337431813628076746498613840765509214699386864560588139950127313857463658933575736351240481390408501183568590464757142925768665306910333297352977756384762310742695900898439785800731148703272322196790563893361417486323968880820525249430463511406416996675218158727286293662410781862199219260793704996021144778415751756885385824936601496864301317106351097450778253267978738983134676805532119440843060921282124779503928921983138858175526467913740753870702205885984160210346006311100721786669146452939930749211457652388435225977652950829819296069368159706886973378600512008098841728700060372721348046644358794663992764705153502610190617698284441939794758946335318459218674940338906911902536913750890345889016859497269635020296579664365000388680835890148000715782477652922788237889912881802166687072234784424161525665748)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [213352858537415744389747911811858343426,395289707478433728231293077779683953347196261920918930874027226754771234705967399599335458644403940272383910484223543,7339766774710753541985257531055121404009732504448803515621397196677171696511493173404293678759677313582999178,3238213283663329101670752092139359362399299947042623216356645409034448008586843477580795711595548163047568330303660467853,82525878739027538413231290912444981768373693613023437910364935105679966172134400256561333632055011610950860809957,48253138119925992682993413560181695515678949946953292195081229537067899039491319550273558788233924703128811317013,38332820851612460907922876464723524895829231741502592988422547260108272597709741128368111432745744391151800133401,898207368608236584698542197828383600096460879130877633777426451357693817751274866444854580564737855366947,612010661875871681258091461791990155683775251902883491576821717483457174288931044258877514948522504830908377551972146,48253138119925992682993413560181695522012765457762316165719986586083440585516776760907385132139753669897547261806,48253138119925992682993413560181695515678949946953295007296375756459343805620680917573526295542751094147689588720,3238213283663329133028000103505989219651108519652895700271967701955872597599295366205832614030592656228265042949663991796,4679299420362381972522438010672418720986844659050129449336488538745821982938227658548149264057282486601885687,295792788099575785882460944456910088924788100413137671165334473732702155511976930106500019123956366898269505825485262249513950132528264244859474400173436392303711332351]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 14699234457162354356150375424967945177366506670969588430614933219517313036366152229890211692385904837744767019681130662829793010055285140073938204592744933673968753887380339593201648765648745952286052329452962610450416444818321687107740979932266005309641192317885375361944439476932205895417925369742722710948944876076912024864528936327064461312568820501748684943236270836106541027731125585572879359263220193237280266197905031770186848090140160560864444241248949415992944133665562804945683388900744037389033701405740849019759899873255670197794390093370850184449588896995416208196744935523398642535671318756461035970840110008866224749582152246039964366277976921260719833906751093690908024651770306832399562875236335135721264270441061117633958533364109977710515274381118056045746791292763375459772193205522563520509128295042780032022129951299172624706903164952300561724005373019651657559671085775024956101707199851244142341709412423666492137132522675268157859648395245493883447722220799733065525465865022296775251813963226988471352644103034903393263366776381557483963812914711443822949857595946597058983122854603452642009971565559812737091576204792796683557135443653433785536928800371854561222891912491039038591979850007976785669632715798525845200490310074343296457737875024141492067466804807024598565099959793233708699144504984370856404361759507512748688597895134329034608709297446558953811297800842223163139587630682265349117376798877215210380286755485791078593078755139002715551553773212934073895320868421152744591931004859041475975232079650966315525996377648404709739262272177172649510696642462854132416945536604130099402303473043392278237226174488178227964501225849115193322847333128095836193605344071912383428356075241265949656082800059173950445737351291162796083467744326437619598918823792457272282949556179775755129067107498155954351220087949619945273439658947015449393439873414252873878243932995555195700316724965327550589275458119345638450021105551527752669052978545558595805052893313850989315311284203613018793748657593166703738776425780300229284453158466216165648439068155108827734894041492590986859669774770549713513032647997709428798434326538360085456621524223437911986691769686469516668258244339988037717823265984307048599576739033849008118789276450128985316792220846564282459424307476064004200880033229598906065568175702990018970057491990790788119688149697872560475528797726515534437842863426157231484230651771791820154531345646292050467332665047636407184161667293484220409155425405831951881082227318542281107401822297656916003426031339112606582497993707814543272612383389176458764346210227961727950242409590062218898876061266142502710469086126471817800735233678517156426069408700491796575326373789725343164938362700708952960012179777641894641799837904589868468935829880921865719889698199986041125772865717329109344424300088)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [169714663021082793868608860402690544897373025721954227789182241263674745119066904564532751193247560253563521682189589397978119903968084732073,238297375529633428100743566679643147860344167337036044623968865736845007937389289693178715818809497130566442994148756771169216683,38483200975586845987713772536292859735809489741411546353932483083143613707682804179870942656440537553954945476780,38332820851608633118903813178135672440058812757328285556815147503394833684547966659406246132822100644069384497325,38332820851608633118903815167550042296567826331192784398564666713291064190762285497536807412912409093530330441902,33055381003412985272563343831371251190752176389127597422854656464728060707521120235087319415699648820266949746241661864880303,38332820851608633118903815167550042293852513609049894347127649165188464531280876675004216202548456018027758069936,38483200975586845987713772535807170272528857003830072839680574218019858829979274142835201328436154637459252160689,38483200975586845987713772535807170275244169725972962891117591766122458489460682965367792538800107712961824532658,610769428864966040251399930653505119064642020920158801856854003770777627378752409008706600844175357155299568365185203,4337686864567520680967434438427804043768214941609677895070105523191295604226859672521559882549934118297203481471065630900,4679299420362381972522438010672416005674122516160078012318940436146162501529405125956938900104206984029513909,38332820851608633118903816162075090899683291386788307214486836426512112748737943057390424398337345094331459020983,610769428864966040251233044436150768174981805964204059171282567729550853472725229087205370171520394080108253343230136,233962301564951799341646976434752727225,38332820851608633118858992914764935677159759869954952554498306218986699127080355436654506840429494643975574890690,6770979117945215807105772795493838364265902388430008841191727767375593967880721169731523087071127301053851849,610769428864966040251233044432669505520113299469116383434254821848847660417143795065122122333268277601020519714498814,60127369418430493015943229695071391437512590173992203269484167576102888778291075275634907976650349462146475206958,38332820851608633119009753472796779892615348920762470701787410282092887981980410043530171158759093243314069154160,1916619174420104952083103929550612602595698,233962301564951795799818077685401823605,58863215814559288182033420351699170610362232525135435629356397450542524794,314022468416377922509692869957754353067292752854670971326450124545939039249042272401606598194362064266789637530429819,38332820851608633118858992914764935677159759869954952554498306218986699127080355193186361015653088049811375106428,21073691125899001374305517491764622625400932199509725979494665695313213888328578516524575295456130315509023717789116605245821,314022468416377922509692869957754353067292752854670971326450467830934176976693986801439389406515724578178555332110718,38332820851608633118858992914764935677159759869954952554498348123893332150475340185742388755291130119820572469631,38332820851608633118858992914764935677159759869954952554498306218986699127080355517774241734721893297565387041152,5366552050367773290801216722188716805694487143476084783572540425803405156249999428590911683310905298500878219017841650049,661253249304096462914176500673449784102171534392368231849061796996217505177064632634491800854376855108901972597647746,646477496980448533209571860635895928925266632165943689348581186969625359512753178655211451008795011743599487101282691,656327998529547153012641620660931832376536566983560051015568260320686789955627481308065017572516240653801144098859396,2572472061266967941199403990693923660327262231385464597106280022955727844319071038842084257324748556312696552516722207109,314022468416377922509692869957754353067292752854670971326450124545939039249042271737073799268588302394661123561466246,5376638963954050277479560156454353570828587556729323937919535188669671820569540091881476684358447143338155379833744501127,656327998529547153012641620660931832376536566983560051015568260320686789955627481308065017572516240779910731100432776,4679299420362381972516966908540641562153290999750360419250281520872399795786176161138527719815922023930112393,571203542524704830629512562077715034442540405242963918365512880965869115696554695080086560468042873153930,5366552050367773290801216722188716805694487143476084783572540425926004798788475106200737965022118594132674629749723736459,4679299420362381972516966908540641562153290999750360419250281520872399795786176141329068649152668421903722892,38332820851608633118858992914764935677159759869954952554498306218986699127080355193255688076295166514409366464909,651402747754997843111106740648413880650901599574751870182074723645156074734190329981638234290655626324809902601644430,38332820851608633118858992914764935677159759869954952554498306218986699127080355112106242621059918734221975333263,571203542524704830629512562077715034442540405242963918365512880965869115696554695080086470391652279232912,4679299420362381972516966908540641562153290999750360419250281520872399795786176171039629591911703235457558929,4679299420362381972516966908540641562153290999750360419250281520872399795786176141329068649062576637878577554,38332820851608633118858992914764935677159759869954952554498348123893332150475340185682954334630958165759201749395,44045426392711579873112556801674064452227789264726621699436832265581951554105672432660389891039988905733684909291183529896340,38332820851608633118858992914764935677159759869954952554498306218986699127080355112056722601046406354022369962389,5376638963954050277479560156454353570828587568489789325352318645429848809743718254305493659347096821084164742554562177430,2867148976558722384789202283182299027119969044711910120022888390830377674575466508613968655606054918627199456816526141965177687484823,314022468416377922509692869957754353067292752854670971326450124545939039249042273731240321403140852760197069195553176,172635677703364619258310799292535788547284436578383675224020139606452817925421710951992149901347554699785094416113574207501216153,656327998529547153012641620660931832376536566983560051015568260320686789955627481308065017572517273815593257344805274,21073691125899001374305517491764622625400932199509725979494652530875094373395439039163605846374440948072077402069497775499675,44045426392711579873112556801674064452227789264726621699436832264577566173728771168403654459778841269423874768239457877469597,38332820851608633118858992914764935677159759869954952554498336151271919135718634261096804722840461144359809690014,21073691125899001374305517491764622625400932199509725979494641010936533789087126113698608442109082413912270629127068516985247,360143211697052047755211304043888378447865763261285060993239049556577967391045332626793750114149853854314026232144774869939235232,4679299420362381972516966908540641562153290999750360419250281520872399795786176210653710849133963816254679457,571203542524704830629512562077715034442540405242963918365512880965869115696554695080086470376258848008610,79967857157703836125153552326391887749649392716230225318261093281345785444607870101051820854078671231569159629219,2955838529610492004929847831095819763651789213252583073576718369266204224009543991275223854431174298468200006759204374543997067176356,21073691125899001374305517491764622625400932199509725979494641010936484737247331633121049687090050262758719509097743720229285,38332820851608633118858992914764935677159759869954952554498306218986699127080355193176457495338786993213672630694,314022468416377922509692869957754353067292752854670971326450467845900685430434179197776969381387232838875604962093479,38332820851608633118858992914764935677159759869954952554498306218986699127080355193186361015653034006615846660521,464243218322124066852781300172731715076772838040040998509320329989955404773318785266200375636462507644625057342400940,16815741970008914239983919107045335599935498671,6081481120892882395238958414278041452898797009177971632562,454392716773025447049711540147695811625502904658028321831686705950440843920609512448848659480641896021878605204269492,2572472061266967941199403990693923660327262231385464597106282232593618415046116795982207326081465553779362139249037126073,7358114763638674114078143551841909445737081685370624475044856203936686987488992357760322854314386594698734022,172635677703364619258861259121630534620227589507128606623916120127176363959876797669098692052543767342728716719182823047427107288,7358114763638674134449997227564891894077075635673565586744967542899970502562629186818119799365585275218667994,7358114763638674114078144766084082166996538517194925802203422892757084193481802087534327563415173466563914214,24941877581123374028855674305212488009043486571958558015105111600194244955054581854434604846111572631882438397233991988150964344433256959]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 364109120978825156656758568661951599252858688497667682289727727031998214489379569849702125169780505627732976838626693145133922184153225275665627643717661361195274131097679987297009552873915219984433053827711960249437910775486616515871241337220532186716000993849180589491256432762966469038174035698507283299355453436625946083860138064754150882493758935057870179594553082479083883019025168788850989622923983956736111627504457546426062521311016119897954187556695751560701236073573138352535916118703160638403812677865273863620042415198613042686723416253972650161436633526854906428424146248746775005913517871798696066572854401772400549278976539895461768349512713647022598178729620584362433415517301510191892212552413075151631252663542277172833180513225411559451336887898205219647278400645258854590960424287853796491343837397198600187638426915872920837206845148469656277644329288926081521979350018402085237053470981038986545966593405259735463629130150428588680023266808700200329973442263335407764484600153075004390574703561062411915846645801313543257504647460327248249683854382216430088321019201359526243272277836104705928828775433748571900640579173943143639953598484344675092254369377613969429968094020336260589614505611944310238989525249084970272781568232835518714324413464096188193130670716264319686083561557466682211277033151126761615154052722663007246462160933401701963054610624685876600957554622647004878223610552647399220387618550276151298305522667563374298120929572344773581270566298494978506754168146255265463915453160373037032000333180636619547696489943107717157487919654649405202671030703629624217249274564735722438633774127667019173479638020652537132280277601839809353375565939663651246344833823550549601491304321850448625227715263928336707344583068132984737985314638658597556298551019336307761195044538533626839734360602395553852359021429341520302420910661130806211263142842057626903929805189311870766436866782392171083461448062456535018522421527869356629836351654822967591407905342731900893783082819350301852535899984135463523253737208581938114250001451448455721141609213186095268981752440654499635389350268656517639954635349334788991845307476054568365146251507841228352526456878868402097931060938058803365861325627644638615409367264658436312528921295411579206963789257804805732150819397819268194018119324848967597747749799988017195881913565017760266617572985424125731285852372952824306068503004162718636016263793479177702490052630389644977689303711347488585187721528245942467310141242216276080621983897851686285276039643225827906319254475076470493943449032985279490476043220612574569308523635230477229939214991272974352316203441007932132499668667948307927600648277190072404047141578370399937396092105663888319726798713384632309437727846667188027926137044445946991830863423580127423731683593345923319489876548623682212537577699086422845737536342901462728648546517234228192999208690930377939547805357284156219439264454720596212076996064850966486507547168258835366744341739233461531738217314323021178575754000455028954534380347257438690432842301867303833389530473453658812957204971207580505851334012300815603116350134019714074825186148645399707667924075225991875668)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [109644454175810130150290473471450397686806664253131878508158780777964211338871056153006189312202615774,60127369418430493483202627457548583526090400914233757461377292689134747870470779840426020924067207159475471494111,561516921119472938775227178934062271949295281154966459428289986587350044091916095343281345499388262698756693326670816,29856974738309073029346813793315810,38332820851608633118858992914764935677159759869954952554498321185495152867272751043978601879206885438141340167140,611520041609477653705211456558512237182192883460996591517938412912350506545990746240169142240041039408127]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 20797579650630960401587635022793959908447318190231796974189667700619736575805591312528396627862857610445093195743848724067438263112641994111214900783684636377562061717129522472963027760265163470368639492161165165105586168611052610844254429877101764603828364639992310485905860800344656241715322819712914545569832304296343714491240608478577742736469548984365777217614846660571772895420024632881226274758514027884956062856142338516263105377361693137433545482331441866879342416393934970132143439836499599998221213358578880750981959732709597782678656073336628047393192305805036816687369341411838868014591115492202507591736101966961858090824645309880534894580948997219780459284453332540113137824359450864582650580129941738461128364120033399663862926927821894330730341169098578717207850720518425565382497102246224137512138417217156656267892881490784177393147039786725691825282245577447315659535118330514676807690053031904196079751069897174159543722400311708101860413854833163355082903707213881900471126691437701718220801547066667891131021322565953803286275001244821954299434792835362257358531414371855489629969302278030541147175988341862327035142921881781083103077969179561551255120787940740445402842210892072136227598788528318821815502956467018030876142764165436961022750066284083966614941357239249901273274136250259209512069105078577012502462597379154508450516099983645036268547363063476978548089251855742674039506242557381642291107766778422472374497775884815871168315770699814332702333797275207975519199869178575767632883041625058259576770429229558468891033553041222648090709609050808297464572964712606030606743097650782949997262870433166318489760040224896865373112102635714638492980480149290541152978644479732787414958788382731474202578482526369310685672056895579308892879998066427420940042914895116686866041707064677658169287213462786272416489303252683983378514514042131156541248535649477485432568900802048015214830050212911208458679131054084399312714424650618067277143408264994248348441449436721309083650660065850455846336588318272564833426064137709019299444470854784501439071196855792836876771038486115312059041730122652072517370684229380660329543882881272863994305939222917486781544855977753022396462902848207781270683889992908987486974837006630031131026360029083021717653231855741111881795116151581496707845519041713670529624489648252833868485357213251718827043039931156817387055591631842908273376033699640624428697454585414366365546026014171264258643498820635058132570547290402216397477762456115156199361344025490140697546413900212099553603958151829440423625117422555128293334187065672339805091703669853423175650209711453747321114521003884441030708177842155323044322885022138284392353002081923369096753574119569205206726894840429145060986533194335537421500256887878959283189531881977682644399313240)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [2572472061266967941199403990693923660327358573117918446468358204035608302758203846780343923502352968018591690387936619569,38332820851608633118964923262232702934472437818220905141864047910581963703073872241019808045577015118409259658291,2572472061266967941199403990693923660327358573117918446468358204035608302758203846780343923502346922061255986340937444404,314022468416377922509692869957754353067304513320058404109907007328565466645288555514935273059202173705642834961476661,2572472061266967941199403990693923660327358573117918446468358204035608301296523672817429696071797118598312652454785821750,2572472061266967941199403990693923660327358573117918446468358204035608302758203846780343923502352968018591694787056872503,2572472061266967941199403990693923660327358573117918446468358204035608302758337673045557488429584625999952138679963724856,2572472061266967941199403990693923660327358573117918446468358204035608302758337673045557488429584625261920232950856789049,4679299420362849231924178588029262509814102333184699772291220058846916831393899503431871128098168032553184314,2572472061266967941199403990693923660327358573117918446468358204158213938549741849239313406673373508525583171516119493691,2582563900555324967578429732699199331942240913536458622216701007771145705552943827858893713884577887389144990493949668412,2572472061266967941206512855987839478945548830784971324656612919284392492443992518021504239807384091068389110359133367357,38332820851608633118858992914764935677161195473639941907947632730537776690098700624381747199609640344924687805502,4679299420362381972529400535937688856397168448588670030690791274196903566100598345074784111868846607823907903,2572472061266967941199403990693923660327351167852292765498905115148812129035019013906985821910796974303559088803858721856,2572472061266967941199403990693923660327336341036784881758836878406486634679896018943288120514057392162462182062162029633,4679299420362381972526416596526640830255424391606897648690744563394728758814556557311950440263277847867665475,38332820851608633118858992914764935677161195473639941907947632735653121716294458763082472318289708936862028115013,20716317873896542394054960789958268629907704327111232353146696269661482164061502451915869681251247440636906557034235102696763637863918662,4679299420362381972526416596526640830255424391609709863836963954839494888175923857279457749197775049548999751,4679299420362381972526417264363536695116921939214579377518704878337735357099122964213618000270664528939822152,138859427057150584934369816013521413593143224609872,9220546855156625615821563300950689967195992089189799210086,314022468416377922509692869957754353067292752854670971326450124545939039249042272401606598194362064176697853505285227,31072737616548725879014871764986953478319850406884101716053681807176090230996926919728307494876306502468751556642499459132544,571203542524704830630969630454888418169727383362865384192863236354261727213892009023400939636402052770992,247185130998707378349216076952439730297480249532450654306280781481534048805771872704965809,38332820851608633118858992914764935677159759869954952554498348123893332150475339374297438505735503736292388220089,612000741558603363898827777965585168002751098368942514395832565165054708991611408323850660729840448935963935784414458,2047303554053674929165854596294736162237691,1113222863857305790404694017612692308549998161296182704089235685825606838921327152433988047148404491529536,74707121772290450128565725564999100689163686194862417812341391971738970297993517493487123783443318238254335110469,38332820851612460907922870993135718480397126313449060534609674722073942682778824732311963525435437401602546314566,204451309927572697730056210696283983380815796000369376130881376637060272942497573184828310084255093529714246787927868669970984263,2572472061266967941199403990693923660327358573117918446468358204158213938549741849239313406673373508525583186911966637483,1113222863857305793388815872537337260393765737813812206632342915946805863607098959753369221645147404611054,9119521700719049034995253392283175391641584958730490632407067411652533770207488470182164602485234016901508600,46361563321491031080260120173188790897788959153928097687432363655270948063938742491531666118976668010650774703297561748418047]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 9635921058640647548437361799690584141054138087958355915733882655790825870278173191608838809503610306357248505645375173257401399072174651552728877799697108464896019932117540985855543424030260060739428752156000014170685261575364776624511760007006955352933529940193496140010646012865048594677162644149911322630401599113204372922128193720558118284339428494944449015484382665484024465523660768524654086945096020954990489873528928245565369140916295260970729407822530985287726214282279700821222174162165818645769956119014951368542910715199990397224757775139913635685635255528555900883639344659976259967355049257008401676498618140171469476517860287333658525968922506352103401514398491273175351463469411991992297384955828067040661286349845703698903632496374327015318614235254338869529326056600695683877114228702035179507801581860690992662728128487860018994909208930661293944686299343666784723385590422177622268111297026657662389962120744765600165045252608300012315377648705756515493821353199046854704326486807974465869286329879624989323391787136017392408254001317822689371162095464430075463348923459203005634464964218396570715990401834808387995848916048729968644935474532073334883749762844156798755567362080570543561785140004621792183165083231679398736466102272905412182000385926686923415228237392381725891974036341794669831874406845709925359125441423066504200983463204781344619994231930707982880431277284508308795147328205437180251064012704375026254582671744138597054109560842284446946955542139446435084766561691883847517083333382569034167023497056651216158661208899868448942212702444895067209441082574251935510441598444869125140052020544030716568345005866742020264024061857413565101471847728467909422191621594102415809633187520049223470346557860472051591240855739219106184546303186169555894487375749285605587057144797038044378651780796916550865791077455013219970731182429369986306735334504546913252918772444724660746654247581110317245315206172950597164703489192624032718897356200193879723874479018652638880949492635676193896318757818378554600580968037208725465611767202142387084454712340956994022255479686258716476490650543071696933522483315446859288585878229246927379443993454430846255570050491438667901574060254028643099344778263890520617497450312334366604401690378299665820273220433787925285908426126043507835289289516578355678742314853090914294368386232718782966731537220663897632687682965967156440517107415428066225402853123726086789394490037349030709202509756176363599219209498062916892177508618852629331374800049175529007240779915427193317357039655148345818579765519578493111930823235254680045417671686057451039541128813451467815893319046457073520773200823623852835378953291126805032020145197418620458303130616444402911988589637995784734999663069369583983868304749986501224285611855877303469005601459401837374633991524600769395168578980567770768804596252838446960489432547753134050120154668717424484198774874130022048239119978015145699425029705106559968288474548691762095432402130851550882057290445126982036034327410)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [249914984625692740376691234898991296161,2582563900555324998938684746589692122546555120304644674286907796254110478575928302925731254792325767386034768087028444837,4679299420362849231924179741555625273921581057868708600466799887932683207601741012715658675698407826402684582,38332820851612461074809101279590753130023285909274901908908533015980896535511238420987163468157711243197638880935,4679299420362849231924180105887568339141838721835596905553418969066918161085179981585327404776309252360875689,38332820851612461074809101279955003546410984412905768239691294490595973537729842826021561388425493421611794149034,38332820851612461074809101279590834653081863162875676763361869054550270918202473563146148685646427064411833347755,314022468416409280304617135892260394160452566101247080533389998634118503403967493852714268683121783395576039977627308,38332820851612460907922880443491541377340776901960081056274083038972958937030588200995382552085168517785864744621,29856974738309073029344614770060974,30830530399284352993549892046991030,38332820851612461074809101278437241597692968233618028778278621005485204784260130345737575007262886893162797838060,43962794396612798798243567388169968072249238679356086547026251168181495034013319147782719101098931789242378238112712383115002,1125555036029861525368843176385582271386229502267404045,4679299420362849231924179255888402216495394450903294564764091249595117773768969741297015040575477648717885198,38332820851610273657198087981211345978170008705563680698754101406971024455682230116042204677954042821177138851644,69726994937097757645337570805370616939566648468668942187239719857414483751386519854066982653299633982,2572472061266967941199403990693923660327358578546003953735412223691852685061300050941615130210048642875491123722023186239,920766843205226191035390871399012863678046648529630343360212923382901804400820812230071579652406223987867072016886523288234543538172417762504512,11062215086872503649392225826688992429357707075,568904797281296905267967542535621687172999060761267405825601243741900142906029333148742347738686214180923480985415493,4679299420362381972516966908540641562153290999750360419250281520872399795786176161136109277628661036264566632,571203542524704830629512562077715034442563444114718849580629574321764705643827804695928675394100255633265,314022468416377922509692869957754353067292752854670971326450124545939039249042272401606598196780506363958841170833267,571203542524704830629512613964331698990064772715661663900829226006414585208662037576539120556659276099483,1159815908647521589614421197194514825752477,1414231471746053746886610166319287431132706224085461945768356780064546900498770002861516048933055208727979219886038545664554582519711,4679299420362849231924179741555625272927662180768771270643817910196827536803687755326565417128361857936109473,38332820851612734547911518235339422069997519713983760128077456753437301092070432625361698106157645905857715941289,17315053055247636578578682461358558501959574700137165189429532228952707660947412795763970284768416007949366077075470013898029215440977265475814234973825088603692259583643987889,3833341185253671315693014713811928505311224328983733322829336432906429500578241834773723211207086202200884289718162927539,360153540736915746829255155702932161143555871878788586010640172828105461865229368956780374410224939071638997682327580887262277557,571203542524761869131369456546540833717541790526640721213632133574418881153571050815001699072312841711543,24957435293893151578376002282261228440040990722701339859726730546516146599425973289163612070750711727893383007810105135706040,249914984625687902164817711944378396601,4679299420362849231924179255888409454936602426460041950169460645510943902897773276516713446601738569994317754,10055269136042998211732470199593631449689752882377558203500800337997851270217561433029059874257261451930611668,427425235276356426472181465270701509517987901466946854910133834482986791401053151931873802482988042277083850940195554655431250304029804113989761116498145265,28941099222322904555615953499920340535357299806130890917007803294142725590468344790514886977061190183570905647935454193994072647550726851791605087304155230258592280296602841086,21073691125899001374305517491764622625400932199509725979494642656843291500002339469179636033998036098695979970732979086536703]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 3678173729816566157588390414705437858312842635624643339846303402475506394683299989203439315822731588021445461431377996341057145407510788088854914955193351581612425547048708923551237964392037720302330616652447594704527933770629791493625743088892308373911629151515185614855647023981312862395965146770781899268180421788694324335285541101694842938455739667465380519640932209971565815462038374728405085448286337237748342930768976142831560441705450579863554719074567094177827105784060379996278884695998557684012484285906277000289376230420352872701809990052046187555044154065263526266414349642973834875417350057838080856440967932622992010746251758767153745667147705689029921153551552471223967828012372884613255810091729314415287617604098322286350765140864188223118108818181147276515245454815238638284182023133457002188709783444462354067260341267292680628685066326226136567830490787555373670117137353995384760263677909583794756086538249537231982581837108274951237167864104099938170604084977889414919683189355662139876455415783635625958993627917927141939687665347554257949335255636773836848982734133041339128713199922197705441531745312974496146579964917614050583101853182557480051787442848507322068775531837905627353038972239593476131679912542883358312562418598761654821424189891180778875103666681169020949714713102361618437256607555024578571528608026499918633562511012993698044268071224075393348617727341420420579456237863637454877070169388321956842779896530917333207678627756214381217469612944063463015770554269444875765438365425424140216232844609156001270795085888085996283418451001597714502642256829779683083116614013442572987879096403919281712781642261741926666716793302231180950899215499922234103818758377568900401687799691235127365683599023511511593734422795064783034176131568522608648191825083300056357897194920345483551380975592793135603581783042757634824652428219531651381405656691893282272478876546187263816137038020136663399592859823864327049498375568353229362930970683267029839258901635746878080179753031585277135492419354619337992563997911162008686424454492812697674048276567449735405070470476381263014652635959163915476296297999821291702003221004740240079301451229632097687173723617813769694067590861004389259893937343132006728108280407028989176891303975404074284928273182425213541217981170876971721093769674936425908558249930019685815688938494379076356233868852934636716664452990780776517247690861100912959421068287811407519778320551476332478835773425072274116238720432545304081602251806989553691513181849546532546533270763974318241525355762967624190631742873017407865763602109332678350841710465858954542004182891176610647984640118801205263554767822562744585460465721199975427628987960344114669413472622476180605406079373393135823412299113064869857501184958361878579109286871892029834980746478649618869407991248175736104190707656980217958190567209978691503751951587521884207649350280402509387881352437490911668046265201205350893234203777616996725132855913946047683579875156698243558277145354845704979587888407919125850445449844)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [38332820851612460907922876464237790957530271341799789074547435516683204802714070567992738231809021479493845496180,4679299420362849231924180470056459857576063775566986329463407901099392181356008224764682140502802943696810451,636940442591823484415250900825791514864464438783721658661501784340437785892242294737994621950168119634439306046536079683615000375344499161161959803176727020,11585384216544085454475605440100787010132051560720758379819780707565528923791613422672740157347348222638350180372736519950916718015132150,1158556283561327161785161073766150567692706050915351109134750014372272657325054034767789109192916019269700371141164549370499592793369147640754687]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 425394177600761430724853467050442786942475501309636119499305275382843312985810224516099053517961111294586692482714390617676218836976386176470240704303059973240476894949575007139669350666377768373928077754343650436438399827694378757154558733344949545665472825898537765332182354321595544023111035810431734750303385057732436063387838391327781785657054736837794865207720150806643579789554199311518272755398417058235923512880424812355403706291374222790150211568677624246084023876610396135231154045360591515844660851639185165264951721324803297799616801787144529330608579067844539223454661156530878880524141190069228316378674525252753022515089798342735089178293891730095524299181350025025360830951633851823159709850258106504729323079014083098762991365138096278823316621533395781422432748491196444448698532409299977070004953248985829925932170986133597987399376737996984802267601530170239300192467045598220506860973657598004691090192328673218225317107749313576613799437519213920708516450047864423940141225251922350517531573370687801185843369478024504297023069171140380974700922605925017864786679231233492397450207910219999887833409834899262111123089694694161446975677940718037390023252165581388435615712653386795641514657591732874191146267448138457684463398754689222124425372444617415828156406006317965087187675134333577416144743893932928835242793699233638874388407594544493108445681663560299858013110897164696791855670515474699959614117381215574256049509208776794114099044206690565514203795272375687511919071182811258823868674093339477098897279750174685885944202689281970138808958505331008880914474046390835548648754689617650262947969823473124704932891344050547846256641445531082398614496366483961148485975522066744038989410200763743795608382504834759969585325683668077435040676239026440879997364276015684131034394421110791831755727603876903419524474139598464424324950046290134793576790020059542555071829417127894408686923937902002548968155675071010977030170271836172554722246212244080193263889311537044750034483185475820643109903183183277117563819452185567848979695074228821142018996582275414278730470952971274286938088960527764764920604428164773201618805569478297802078502764026862730797206741196829084939274104442677619376705748564295191106051043974991990242218001147908006344607063934596778433132593222514418604212611397784355887422261400348397293219356150856465702093602693770539011834445202333729265703743888586999360067944033248032805725229878149548765403790694448782832822731619308633201507798891390862946728637076003264169765925431785595565610482668410593820849338243850357864082362923357597213297394657894915152422889735648032282491813236835718020923784461559727221539499574406027132330888627451793411131041719548731189152693544207744238781224)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [571203542524761869131369456546540833717541787714425574994240688808289519786271091770764049909244967891608,159522937652567243044913224847344317085,25453227270485838027589938763486055504529879555149084059143612653716101596429557667305245811707675824390031448585265123275426,3307929332865723845060753666723,561516921119472938775227178933565312822491463257530238854664196283952441169072118122752110156365482744903080739975853,571203542524704830631394700443611531132680711807260690983859092095722462307842857472276261181378244227758,315254382392007446159507415355187026537237670735844505232732150166899294934855854608598830351551791957814176928346799,571203542524761869131369656643414102705069569169219723696721749365055822734200203647420392072074359845554,4679299420362849252296032870984507556671330678637956978582823427957305957048026532085162554693615429588464313,571203542524704830631637652626239126278329758282302279743607034699068277363936910428059648320073646584506,561516921119472937408095314884229964908798830788245589506174202422389359763451664693647081450111907351038463364412093,4115774765669426942686631907949970835000004233964689600923717469436551870421029937695447602965666266335739755010805838526,4679299420362849231924179255888404027182419427263381470279538363265263280867242074615274097027488199066366658,20716317873896542343616697717946854048790239255658309953226077244823673320573361382002344339129411884245449376473575388402685793708126916,159517745325993310243496011666420544197,69726994937097757645204170175502323540351982777031463332547412731640312087120415003762540854454104845,314022468416407040012961981371557248349132689763316429653863936138832037762141188714370605069743372423337229009662736,4398208346085182569680248067387800258269081885755552960781141382964940473184399587814002836847671252750349971372787217273,314022468416377922510026654605230074918599453965508060197659996887658926105324848977668112223533673678785357759493047,151847695210129259186797581624616382593358902469023742701967317381430846676700216722050253801992227478824685361174474219911829213680251286475,4679299420362381972516966908540641562153290999750360419250286270842038441543258830643383592725039235570185190,561516921119472938775227178933563430795294115495568788244252177173364262787187684185267082671674037502216157400249319,2572472061267059687874761520603701361660646967677988048654017804729734565721629784370368081034900719392081645393003262963,314022468416407041380093979868747204212870921622368482935744238376922311877116790727860214137677316036587549353948152,7692765909952380584068238685520682440523626211926439844287579080629385300996034294731509339582711449238837317316329626956320355337447029230320858111]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 326659064083309318535482058303641538147867789202762724252371455304158829652618726919170838823779785639694600361724282520536384582133252821992751686857613746255232958674483981760289092785176297821682253624818264963115864889963138648451658103829868990323489279816478000417419715215312663220268541008792976350691647448121757296659152482223108123144843144234363355007197964826680145715183904142471843689756967410486386155531584886952722804962486866798026459939555750637921388326857285108334847687078478206353617050500179543263078210896648238962887540879380705145151368988050974620506857297799958600260950491606434398454959345983562935696802438239245780325351192417081548957419829744557233246826489520848337438038840698249841783128576392865972589284036303704286911824863954358926922866624763737160112797870794732924025113766982050374155363353018655803750459103581072071768979398268681851606320815583886037457810638811482091745018225187126756475743792957807743852660174485983289309229161638972171529183372652634325081983830878041304866085472511992137081279239668444830967061108769657424625478705382725850477664856043472729294564953780737063469597302153549035836596013758019547150178911540681468802467012040845775487683270111633855261178522795008374765757640212806121981299180033402287286129506914107346777840376877819204610368397028336243488797756314482373493731374165330536605031796238238144802352076098998141228444775837111362141763283492647594866128055858865447835745605861948345359938416234569995636858118572005867118730889115804776173603550021650113416985140294903644243345889867180741135228314394629904511624018614436352398685676542205763642796439669031396273653334392289228341381038625931067125133572661633358398176749440173390687340090332100978835322662824146501232270102340418245811928487097426762968780814909880456498358837659889962826753792551536563318421470455504536328091906529074368287286643118760886947547219382933296186762489370458828069759345083008478168219265138207988298064096481544377451505019112690378604370636071697067782177710626522317739855196692316940093415572701923560923830803637037857112550883809789404697004636780641447517081932708432504647682238297420957847198188666043516619851892576150504981341980249289785225964253196735572489216536120385236824993745906422467116220126380782275369628305938337653041254770901928410681179754463136924250297245479907450838682618409882680341496652940322065002869831020922927410324989351217147910203045959892582211494474543111813163209643154610099366482222403990038583170194150133507812433969531696097073711046387614325454214573747842215192457632928330907490611487806486726105162703632981996296607615693979885880770104096819959208304580208367636643025669899463218060343262794431331147859284366084222655722652054045933409087710142129894808087243553708011251195688561869164882682630544084790846645560526615158045032254990991456332627976253904306390528048621080290483964823128025)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [8511596061657441118799337179626748479046529609605132317029131665317254002338001427591313922045187]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 260 s18 13312 (Replay.Compact.unpack 260 13312 1059008424047026588202362177397702147301291251428446115850108173231615416526641520891877807482875517076482181564820130998022253198314019315338369985898065426745368993923832991119891933812315103592528723571964690288048280914384367145173492321951541172477444841937630507255891938022229421585403348391090335063866489928005013108518364297682631077180832146521077749061943177977518036047591919086626057237748159409112390710383452084001256732920593257917474047846176600876279149168628287282693838288823012382916322665359323547700811983471005437841260932903355471059345358655155074045714502011657327899663447479471344006111867150843306120393990970486240017533508206561086894299383272404630764367720054683723493374171249892960516472774414372490391260933556520937350471662426738485502648507088249877826702387747190911991939668033355138698852155175808555719605804950230421673800003227392002234001523250040645334981172480838867292595162684138786448430477155195854213108651848961903581797407351485613930154066059123496091857831818819880280321089360469540417926144393618609524426192862707968496591803416027301154931213731192909879933438244326548797365661788947489333612143506613088581537763385722075689646541553147610520703859180279280503002055096918417393227825007946064762892480588976021372864760319538374981934360927304370481226695977069222222219922762631883539925351740750903861577927933659827107391033983329195559672388228650534820166178076632)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 61966860498547015211507310054362242088625840799000469365380564810187248238600 := by
  have h := step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c))))))))))))))))))) 13571
  rw [show get s19 13571 = 61966860498547015211507310054362242088625840799000469365380564810187248238600 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 61966860498547015211507310054362242088625840799000469365380564810187248238600)
    (b1 : f 1 = true)
    (b9 : f 9 = false)
    (b13 : f 13 = true)
    (b20 : f 20 = true)
    (b22 : f 22 = true)
    (b36 : f 36 = false)
    (b38 : f 38 = false)
    (b48 : f 48 = true)
    (b49 : f 49 = true)
    (b60 : f 60 = true)
    (b61 : f 61 = true)
    (b62 : f 62 = true)
    (b64 : f 64 = false)
    (b65 : f 65 = true)
    (b76 : f 76 = true)
    (b77 : f 77 = true)
    (b80 : f 80 = false)
    (b86 : f 86 = true)
    (b91 : f 91 = false)
    (b112 : f 112 = false)
    (b113 : f 113 = true)
    (b124 : f 124 = false)
    (b125 : f 125 = true)
    (b127 : f 127 = true) : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 256 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 61966860498547015211507310054362242088625840799000469365380564810187248238600 < 2^256 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 256, (61966860498547015211507310054362242088625840799000469365380564810187248238600 : Nat).testBit z.val → z.val=3 ∨ z.val=18 ∨ z.val=27 ∨ z.val=41 ∨ z.val=45 ∨ z.val=72 ∨ z.val=76 ∨ z.val=97 ∨ z.val=99 ∨ z.val=121 ∨ z.val=123 ∨ z.val=125 ∨ z.val=128 ∨ z.val=131 ∨ z.val=153 ∨ z.val=155 ∨ z.val=160 ∨ z.val=173 ∨ z.val=182 ∨ z.val=224 ∨ z.val=227 ∨ z.val=248 ∨ z.val=251 ∨ z.val=255 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b9,b13,b20,b22,b36,b38,b48,b49,b60,b61,b62,b64,b65,b76,b77,b80,b86,b91,b112,b113,b124,b125,b127] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro s q inj adj a b c d e f l b2 c2 d2 e2 sh has j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13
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
  have b9 : total t p u 9 = false := by
    have eq : total t p u 9 = true ↔ (∃ i, q i = (fun h : Fin 6 => (8 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 8 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 8 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j6.mp (eq.mp z))
  have b13 : total t p u 13 = true := by
    exact unit27 (f:=total t p u) (x:=slot 12 0) (portPin (p:=p) (d:=u) (t:=t) hp 12 0 (incl (by decide)) (by decide))
  have b20 : total t p u 20 = true := by
    have eq : total t p u 20 = true ↔ (∃ i, q i = (fun h : Fin 6 => (19 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 19 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 19 (by decide)]
    exact eq.mpr (j9.mpr trivial)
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
    exact Bool.eq_false_iff.mpr (fun z => j8.mp (eq.mp z))
  have b48 : total t p u 48 = true := by
    have eq : total t p u 48 = true ↔ (∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 47 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 47 (by decide)]
    exact eq.mpr (j7.mpr trivial)
  have b49 : total t p u 49 = true := by
    exact unit27 (f:=total t p u) (x:=slot 48 0) (portPin (p:=p) (d:=u) (t:=t) hp 48 0 (incl (by decide)) (by decide))
  have b60 : total t p u 60 = true := by
    have eq : total t p u 60 = true ↔ (∃ i, q i = (fun h : Fin 6 => (59 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 59 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 59 (by decide)]
    exact eq.mpr (j5.mpr trivial)
  have b61 : total t p u 61 = true := by
    exact unit27 (f:=total t p u) (x:=slot 60 0) (portPin (p:=p) (d:=u) (t:=t) hp 60 0 (incl (by decide)) (by decide))
  have b62 : total t p u 62 = true := by
    have eq : total t p u 62 = true ↔ (∃ i, q i = (fun h : Fin 6 => (61 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 61 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 61 (by decide)]
    exact eq.mpr (j2.mpr trivial)
  have b64 : total t p u 64 = false := by
    have eq : total t p u 64 = true ↔ (∃ i, q i = (fun h : Fin 6 => (63 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 63 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 63 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j13.mp (eq.mp z))
  have b65 : total t p u 65 = true := by
    exact unit27 (f:=total t p u) (x:=slot 0 1) (portPin (p:=p) (d:=u) (t:=t) hp 0 1 (incl (by decide)) (by decide))
  have b76 : total t p u 76 = true := by
    have eq : total t p u 76 = true ↔ (∃ i, q i = (fun h : Fin 6 => (11 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 11 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 11 (by decide)]
    exact eq.mpr (j1.mpr trivial)
  have b77 : total t p u 77 = true := by
    exact unit27 (f:=total t p u) (x:=slot 12 1) (portPin (p:=p) (d:=u) (t:=t) hp 12 1 (incl (by decide)) (by decide))
  have b80 : total t p u 80 = false := by
    have eq : total t p u 80 = true ↔ (∃ i, q i = (fun h : Fin 6 => (15 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 15 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 15 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j11.mp (eq.mp z))
  have b86 : total t p u 86 = true := by
    exact unit27 (f:=total t p u) (x:=slot 21 1) (portPin (p:=p) (d:=u) (t:=t) hp 21 1 (incl (by decide)) (by decide))
  have b91 : total t p u 91 = false := by
    have eq : total t p u 91 = true ↔ (∃ i, q i = (fun h : Fin 6 => (26 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 26 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 26 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j12.mp (eq.mp z))
  have b112 : total t p u 112 = false := by
    have eq : total t p u 112 = true ↔ (∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 47 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 47 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j3.mp (eq.mp z))
  have b113 : total t p u 113 = true := by
    exact unit27 (f:=total t p u) (x:=slot 48 1) (portPin (p:=p) (d:=u) (t:=t) hp 48 1 (incl (by decide)) (by decide))
  have b124 : total t p u 124 = false := by
    have eq : total t p u 124 = true ↔ (∃ i, q i = (fun h : Fin 6 => (59 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 59 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 59 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j4.mp (eq.mp z))
  have b125 : total t p u 125 = true := by
    exact unit27 (f:=total t p u) (x:=slot 60 1) (portPin (p:=p) (d:=u) (t:=t) hp 60 1 (incl (by decide)) (by decide))
  have b127 : total t p u 127 = true := by
    have eq : total t p u 127 = true ↔ (∃ i, q i = (fun h : Fin 6 => (62 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 62 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 62 (by decide)]
    exact eq.mpr (j0.mpr trivial)
  exact block27 (total t p u) result b1 b9 b13 b20 b22 b36 b38 b48 b49 b60 b61 b62 b64 b65 b76 b77 b80 b86 b91 b112 b113 b124 b125 b127
