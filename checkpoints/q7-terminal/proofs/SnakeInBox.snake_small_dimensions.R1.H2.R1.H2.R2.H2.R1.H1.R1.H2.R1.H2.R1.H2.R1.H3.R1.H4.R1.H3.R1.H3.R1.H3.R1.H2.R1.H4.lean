import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1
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

theorem bLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 72020360470531) (leaf 72022507954179)) (.fork (leaf 72022507970563) (leaf 638797008801739530532833755139))) (.fork (.fork (leaf 4210947) (leaf 4243715)) (.fork (leaf 4276483) (.fork (leaf 4301323) (leaf 4309251))))) (.fork (.fork (.fork (leaf 4334095) (leaf 4342019)) (.fork (leaf 4366867) (leaf 4374787))) (.fork (.fork (leaf 4399639) (leaf 11545476112387)) (.fork (leaf 37934560485379) (.fork (leaf 643768717489364360317315907589) (leaf 4243717)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 17, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 33, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [3, 33, 65] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 5 (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 10, 34] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4276485) (leaf 4342021)) (.fork (leaf 4374789) (leaf 21441080778755))) (.fork (.fork (leaf 21441483431939) (leaf 39033669476355)) (.fork (leaf 21442020302851) (.fork (leaf 39035280089091) (leaf 648721082183211673325238550535))))) (.fork (.fork (.fork (leaf 4210951) (leaf 4342023)) (.fork (leaf 13745036271623) (leaf 22541129293831))) (.fork (.fork (leaf 40133315338247) (leaf 22541666164743)) (.fork (leaf 40133852209159) (.fork (leaf 40134925950983) (leaf 13745036271621)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 19] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 35] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 19] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 19, 35] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 3 [4, 7, 11, 19, 35, 67] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 2 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 2 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 20] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 20, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 22541129293829) (leaf 40133315338245)) (.fork (leaf 22541666164741) (leaf 40133852209157))) (.fork (.fork (leaf 40134925950981) (leaf 22541666230281)) (.fork (leaf 40133852274697) (.fork (leaf 40134926016521) (leaf 40134926082057))))) (.fork (.fork (.fork (leaf 653673446876986924340606976004) (leaf 18143619719177)) (.fork (leaf 57729259741193) (leaf 4227337))) (.fork (.fork (leaf 14844279480323) (leaf 14844413698051)) (.fork (leaf 23641312026627) (.fork (leaf 41233498071043) (leaf 24740152582149)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 36] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 20, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 20, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [12, 20, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 4 [3, 2, 8, 12, 36, 68] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [4, 8, 12, 16] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [4, 20, 36, 52] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 3 0 0 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 42334217707533) (leaf 42334217674757)) (.fork (leaf 42334217805837) (leaf 25839664226311))) (.fork (.fork (leaf 43431850270727) (leaf 43432789811215)) (.fork (leaf 43433863553039) (.fork (leaf 43433863536647) (leaf 43433863667727))))) (.fork (.fork (.fork (leaf 668530539777937239348428750854) (leaf 44535522664463)) (.fork (leaf 61028197326863) (leaf 4292879))) (.fork (.fork (leaf 18143082831885) (leaf 79716807745551)) (.fork (leaf 79716807745545) (.fork (leaf 79720029102097) (leaf 673482905652448238364382035976)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [3, 23, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [15, 23, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 3, 15, 23, 71] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [7, 23, 39, 55] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 2 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 16, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [4, 16, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [16, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 673482905652448238364382052360) (leaf 673482905652448238364382052364)) (.fork (leaf 673482905652448230117843501064) (leaf 673482905652376172523805573128))) (.fork (.fork (leaf 673482904471784551806394269704) (leaf 673463561658670717739598970888)) (.fork (leaf 4227345) (.fork (leaf 4260113) (leaf 4292881))))) (.fork (.fork (.fork (leaf 4309265) (leaf 4342033)) (.fork (leaf 4374801) (leaf 29139004497941))) (.fork (.fork (leaf 46731190542357) (leaf 29138736029701)) (.fork (leaf 46730922074117) (.fork (leaf 46732801155093) (leaf 46732801122309)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 40] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 42] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 683387635040142859982180859908) (leaf 31339638366229)) (.fork (leaf 48933971894293) (leaf 4243733))) (.fork (.fork (leaf 47830836387863) (leaf 47830433718279)) (.fork (leaf 47832447000599) (.fork (leaf 688339999733990172990103502854) (leaf 48934106112023))))) (.fork (.fork (.fork (leaf 4342039) (leaf 48930482233367)) (.fork (leaf 18143619751945) (leaf 48930482233365))) (.fork (.fork (leaf 48930482233353) (leaf 693292364427837485998026162184)) (.fork (leaf 693292364427837485998026178568) (.fork (leaf 693292364427837482149534138376) (leaf 693292364427729395758477246472)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 14, 2, 26, 42, 74] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [10, 12, 26, 28] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [10, 12, 42, 44] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 1 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 43] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 44] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 44] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [16, 4, 44] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 693292363247137775041065943048) (leaf 693273020434023940974270644232)) (.fork (leaf 35737953378329) (leaf 4260121))) (.fork (.fork (leaf 4276505) (leaf 4342041)) (.fork (leaf 4374809) (.fork (leaf 698225385127853240133640929290) (leaf 4210971))))) (.fork (.fork (.fork (leaf 4292891) (leaf 4325659)) (.fork (leaf 4342043) (leaf 4374811))) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 4325661)) (.fork (leaf 34636831121435) (.fork (leaf 34636696870927) (leaf 708149458509379421723259224078)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 44] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 28, 32] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 5 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4325663) (leaf 18144022437905)) (.fork (leaf 35736342749209) (leaf 35736342749201))) (.fork (.fork (leaf 35736342732825) (leaf 35736342732817)) (.fork (leaf 35736342700049) (.fork (leaf 53330676293657) (leaf 54428308889603))))) (.fork (.fork (.fork (leaf 54428443107331) (leaf 54428711542787)) (.fork (leaf 54429248413699) (leaf 29140078370853))) (.fork (.fork (leaf 24741763391493) (leaf 55528357437477)) (.fork (leaf 29140078338053) (.fork (leaf 30239724216359) (leaf 25841275035655)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 14 0 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [18, 1, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [19, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [21, 1, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [25, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 50] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 56628003282983) (leaf 30239321546759)) (.fork (leaf 56628540153895) (leaf 56627600613383))) (.fork (.fork (leaf 727958917284696619459446849542) (leaf 4210983)) (.fork (leaf 4260135) (.fork (leaf 31338833174537) (leaf 57728185999399))))) (.fork (.fork (.fork (leaf 732911281978543932467369508872) (leaf 732911281978543932467369525256)) (.fork (leaf 732911281978543928618877485064) (leaf 732911281978507899821858521096))) (.fork (.fork (leaf 732911281978543932467369525284) (leaf 732911280207620468745741565960)) (.fork (leaf 4227369) (.fork (leaf 4260137) (leaf 4276521)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 51] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 3] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 51] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 3, 51] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 19 [17, 23, 27, 3, 51, 83] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 1 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 20 [19, 28, 4] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 20 [19, 28, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 24, 28, 4, 52, 84] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4309289) (leaf 4358441)) (.fork (leaf 32438747504683) (leaf 737863646672391243276268879882))) (.fork (.fork (leaf 4292907) (leaf 4309291)) (.fork (leaf 4358443) (.fork (leaf 95111044505643) (leaf 95110776053797))))) (.fork (.fork (.fork (leaf 95111849812011) (leaf 95110776053773)) (.fork (leaf 95111044505637) (leaf 95111044505613))) (.fork (.fork (leaf 95111849812005) (leaf 95110776004621)) (.fork (leaf 95115071037477) (.fork (leaf 95111849811981) (leaf 95115071037453)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 29] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 20 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 18, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 742796666782183246296282071052) (leaf 4243757)) (.fork (leaf 4292909) (leaf 4309293))) (.fork (.fork (leaf 34637770743847) (leaf 61026049810471)) (.fork (leaf 34637770743823) (.fork (leaf 34637770711055) (leaf 61027123585063))))) (.fork (.fork (.fork (leaf 96214716899367) (leaf 747768376060085867642511212558)) (.fork (leaf 747768376060085868192602570766) (leaf 747768376060085868192602603534))) (.fork (.fork (leaf 747768376060022817247728025614) (leaf 747768376060085868192602603558)) (.fork (leaf 747768374289135386171611070478) (.fork (leaf 4210991) (leaf 4292911)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 55] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 7] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31, 7, 55, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4358447) (leaf 26941189365801)) (.fork (leaf 35737416622125) (leaf 26941189365777))) (.fork (.fork (leaf 62125695688749) (leaf 35737416605737)) (.fork (leaf 26941055115281) (.fork (leaf 62125695672361) (leaf 35737416605713))))) (.fork (.fork (.fork (leaf 62126769446957) (leaf 62125695672337)) (.fork (leaf 32439284441139) (leaf 63225610018867))) (.fork (.fork (leaf 98414008639539) (leaf 757673105447744466510940487698)) (.fork (leaf 31339772813363) (.fork (leaf 4210995) (leaf 4325683)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 57] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 57, 89] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 27, 28] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 24 0 3 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4358451) (leaf 4374835)) (.fork (leaf 762625470141591779518863147028) (leaf 762625470141591777869394378772))) (.fork (.fork (leaf 762625470141591779518863261732) (leaf 762625468075538427215415115796)) (.fork (leaf 762606125262424593148619816980) (.fork (leaf 4227381) (leaf 4243765))))) (.fork (.fork (.fork (leaf 4358453) (leaf 4374837)) (.fork (leaf 34638307680295) (leaf 100609005346855))) (.fork (.fork (leaf 34638307581975) (leaf 100609542250535)) (.fork (leaf 65424633159703) (.fork (leaf 35737953558581) (leaf 31339772813353)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 24 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 24 0 5 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 18, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 30, 18, 10, 58, 90] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 90] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 19, 91] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [31, 19, 11] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 27 [31, 19, 91] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [19, 11, 59] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 31339772813337) (leaf 35737953558569)) (.fork (leaf 35737953558553) (leaf 31339772715033))) (.fork (.fork (leaf 35737953542185) (leaf 35737953542169)) (.fork (leaf 31339638497305) (.fork (leaf 35737953443865) (leaf 34638576115739))))) (.fork (.fork (.fork (leaf 34638576050203) (leaf 67624193450011)) (.fork (leaf 67623924949019) (leaf 35738222026797))) (.fork (.fork (leaf 33539064504365) (leaf 35738221977645)) (.fork (leaf 68723839311917) (.fork (leaf 68723570810925) (leaf 35738356244535)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 20, 12] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 20, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 25, 13] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 21, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 13, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [25, 13, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 32, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 26, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 62] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 27] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 35738356244527) (leaf 69823350956091)) (.fork (leaf 35738356211759) (leaf 35738356211743))) (.fork (.fork (leaf 35738356146207) (leaf 787387293610796814962434359326)) (.fork (leaf 4211007) (.fork (leaf 4292927) (leaf 4358463))))) (.fork (.fork (.fork (leaf 35738356260897) (leaf 70922862583841)) (.fork (leaf 70922862534689) (leaf 792339658304644127970357018656))) (.fork (.fork (leaf 792339658304644129070137081888) (leaf 792339658304644129070137147440)) (.fork (leaf 792339655980340863884071403552) (.fork (leaf 4227393) (leaf 4260161)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 63] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 23, 15, 63, 95] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 30 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 30 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 30 0 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 16] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 16, 64] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [28, 16, 64] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4292929) (leaf 4325697)) (.fork (leaf 4358465) (leaf 4399639))) (.fork (.fork (leaf 54430456635395) (leaf 54430590853123)) (.fork (leaf 54430859288579) (.fork (leaf 54431396159491) (leaf 46734412161093))))) (.fork (.fork (.fork (leaf 55530505183301) (leaf 42336097181701)) (.fork (leaf 46734412128261) (leaf 55530505150469))) (.fork (.fork (leaf 802244386511814691661852196868) (leaf 44535388905541)) (.fork (leaf 51132995575877) (.fork (leaf 4342085) (leaf 4391237)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [35, 49, 1] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 42, 50, 2, 98] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 38, 40] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [34, 38, 42, 46] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 47834058006599) (leaf 43435608825863)) (.fork (leaf 47833655336967) (leaf 47834057990151))) (.fork (.fork (leaf 44535523123271) (leaf 57729259987013)) (.fork (leaf 812149115899509319876720754696) (.fork (leaf 812149115899509319876720771080) (leaf 812149115899509316028228730888))))) (.fork (.fork (.fork (leaf 812149115899473287231209766920) (leaf 812149115309177476872504115208)) (.fork (leaf 812149115899509319876720771140) (leaf 4227401))) (.fork (.fork (leaf 4260169) (leaf 4276553)) (.fork (leaf 4309321) (.fork (leaf 4342089) (leaf 4391241)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [39, 43, 3] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 39, 40] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 52] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 50033081294923) (leaf 58829174317131)) (.fork (leaf 44535523156043) (leaf 822053845287203943693542785036))) (.fork (.fork (leaf 822053845287203942044074016780) (leaf 822053845287203943693542834188)) (.fork (leaf 822053845287149898848545570828) (.fork (leaf 822053844696854088489839919116) (leaf 822053845287203943693542834244))))) (.fork (.fork (.fork (leaf 4227405) (leaf 4243789)) (.fork (leaf 4292941) (leaf 4342093))) (.fork (.fork (leaf 4391245) (leaf 61028197556295)) (.fork (leaf 43435743043599) (.fork (leaf 827006209981051255051862458382) (leaf 827006209981051255601953816590)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 37 [38, 39, 45] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 37 [38, 39, 53] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [37, 38, 39, 40] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 54, 6, 102] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 55] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 7] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47, 55, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 827006209981051255601953849358) (leaf 827006209980988204657079271438)) (.fork (leaf 827006209390692394298373619726) (leaf 827006209981051255601953849414))) (.fork (.fork (leaf 62129856716879) (leaf 4211023)) (.fork (leaf 4292943) (.fork (leaf 4391247) (leaf 44535523156041))))) (.fork (.fork (.fork (leaf 62127843434573) (leaf 44535523155985)) (.fork (leaf 62127843434569) (leaf 44535523123217))) (.fork (.fork (leaf 62127843434513) (leaf 62127843418185)) (.fork (leaf 44535388905489) (.fork (leaf 62127843418129) (leaf 62127843385361)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 55, 7, 103] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 55, 56] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 836910939368709853920291733522) (leaf 4325715)) (.fork (leaf 46734814781461) (leaf 841863304062557166928214392852))) (.fork (.fork (leaf 841863304062557166928214507588) (leaf 4243797)) (.fork (leaf 4342101) (.fork (leaf 846815668756404478286534066198) (leaf 846815668756404478836625424406))))) (.fork (.fork (.fork (leaf 846815668756404478836625522710) (leaf 846815668756404478836625522758)) (.fork (leaf 4211031) (leaf 48934106603593))) (.fork (.fork (leaf 48934106603545) (leaf 48934106505241)) (.fork (leaf 48933972287513) (.fork (leaf 851768033450251791294591041560) (leaf 4276569)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 3 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 42 [41, 34, 10] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 4 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 35, 59, 11, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 59, 11, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 107] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 42 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 60, 12, 108] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 43 0 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 67626206978075) (leaf 52232909840411)) (.fork (leaf 67626072694811) (leaf 67626072629275))) (.fork (.fork (leaf 51133398294605) (leaf 68725718605901)) (.fork (leaf 68725718556749) (.fork (leaf 68725718491165) (leaf 52232909938767))))) (.fork (.fork (.fork (leaf 52232641437727) (leaf 866625127531766708720460546078)) (.fork (leaf 4211039) (leaf 4366867))) (.fork (.fork (leaf 124801751228515) (leaf 124801348558915)) (.fork (leaf 876496006111077417330701516834) (.fork (leaf 4211043) (leaf 4276579)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 37, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 42, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 38, 62] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [45, 43, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 15] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 43, 63, 15, 111] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 46 0 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [50, 53, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 49 [50, 33, 113] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4358499) (leaf 4391267)) (.fork (leaf 59930430972003) (leaf 64328477483107))) (.fork (.fork (leaf 61029942616163) (leaf 57731273482279)) (.fork (leaf 61029808365607) (.fork (leaf 65427854876711) (leaf 56631493189671))))) (.fork (.fork (.fork (leaf 62129454243913) (leaf 62129454243881)) (.fork (leaf 57731273269289) (leaf 62129454227529))) (.fork (.fork (leaf 62129454227497) (leaf 57731139051561)) (.fork (leaf 62129453998121) (.fork (leaf 891386950410734484999266664520) (leaf 4260201)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 54] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 19] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 35, 19] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 36, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 36] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [56, 36, 20] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 52 [51, 50, 56, 60, 36, 116] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 51 0 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4276585) (leaf 4309353)) (.fork (leaf 61030076801067) (leaf 62129722712109))) (.fork (.fork (leaf 59930564993069) (leaf 68727060930605)) (.fork (leaf 62129722466349) (.fork (leaf 68726792429613) (leaf 68726792233005))))) (.fork (.fork (.fork (leaf 62129856929871) (leaf 62129856929839)) (.fork (leaf 62129856897071) (leaf 69826572574799))) (.fork (.fork (leaf 62129856700463) (leaf 906244044492249402425136169006)) (.fork (leaf 4211055) (.fork (leaf 70926084202601) (leaf 911196409186092209084383756336)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 51 0 3 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 21] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 38, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 39] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 51, 63, 23, 119] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 0 0 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 911196409186092210184163819568) (leaf 911196408632676376074215096368)) (.fork (leaf 911196409186092210184164016176) (leaf 4227441))) (.fork (.fork (leaf 4260209) (leaf 4292977)) (.fork (leaf 4309361) (.fork (leaf 4334095) (leaf 4358513))))) (.fork (.fork (.fork (leaf 67627817787491) (leaf 64329148555315)) (.fork (leaf 67627683438675) (leaf 67627683438643))) (.fork (.fork (leaf 68727329415221) (leaf 68727329300565)) (.fork (leaf 68727329300533) (.fork (leaf 68727329169461) (leaf 4301323)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 49, 25] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 62, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 42] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 69827377979483) (leaf 69827377979451)) (.fork (leaf 137997233135739) (leaf 68727732068443))) (.fork (.fork (leaf 68727732068411) (leaf 137997098901619)) (.fork (leaf 68727732002907) (.fork (leaf 68727732002875) (leaf 137997098901611))))) (.fork (.fork (.fork (leaf 137997098901595) (leaf 137997098901563)) (.fork (leaf 137997233119323) (leaf 137997233119291))) (.fork (.fork (leaf 940910596906454227163330347068) (leaf 4243837)) (.fork (leaf 4268551) (.fork (leaf 4292989) (leaf 4325757)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 45] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 29] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 45] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 45] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 29, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 29, 125] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4358525) (leaf 4391293)) (.fork (leaf 4235779) (leaf 70927023841393))) (.fork (.fork (leaf 70927023743041) (leaf 70926889525313)) (.fork (leaf 70926889394241) (.fork (leaf 74225961426947) (leaf 89619124215811))))) (.fork (.fork (.fork (leaf 107211310260227) (leaf 955748349207967563039883952259)) (.fork (leaf 4407683) (leaf 4432411))) (.fork (.fork (leaf 4440451) (leaf 4473219)) (.fork (leaf 4497955) (.fork (leaf 4505987) (leaf 4538755)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 56] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 81, 1] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 97, 1] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4571523) (leaf 77524764762243)) (.fork (leaf 81922811273347) (leaf 960700713901814876047806603268))) (.fork (.fork (leaf 4571525) (leaf 78624276406403)) (.fork (leaf 83022322917507) (.fork (leaf 91818415939715) (leaf 109410601984131))))) (.fork (.fork (.fork (leaf 91818818592899) (leaf 109411004637315)) (.fork (leaf 109412615250051) (leaf 92918464454791))) (.fork (.fork (leaf 110510650499207) (leaf 92918464454789)) (.fork (leaf 110510650499205) (.fork (leaf 970605443289509502063450554376) (leaf 970605443289509502063450570760)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 70] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 74] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 66 [68, 70, 74, 82, 98, 2] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 100] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 76, 84, 100, 4] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76, 84, 100, 4] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 970605443289509498214958530568) (leaf 4424073)) (.fork (leaf 4456841) (leaf 4473225))) (.fork (.fork (leaf 85221614641283) (leaf 85221748859011)) (.fork (leaf 95117487743109) (.fork (leaf 95118293082253) (leaf 112711552868493))))) (.fork (.fork (.fork (leaf 980510172086854270676569718796) (leaf 4440461)) (.fork (leaf 87420906365063) (leaf 96216999387271))) (.fork (.fork (leaf 113809185431687) (leaf 96217938927759)) (.fork (leaf 113811198713999) (.fork (leaf 985462537371051437238592258062) (leaf 985462536780692576485103419406)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 76, 84, 100, 4] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 3 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 3 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 3 1 2 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 70 [69, 72, 66, 78, 102, 6] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 5 1 1 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 103, 7] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4407695) (leaf 4456847)) (.fork (leaf 4489615) (leaf 79724190736401))) (.fork (.fork (leaf 990414902064898750246514917392) (leaf 990414902064898750246649135120)) (.fork (leaf 990414902064898750246649167888) (.fork (leaf 990414902064831194602836918288) (leaf 990414901474535384244131266576))))) (.fork (.fork (.fork (leaf 990405230067978467210733617168) (leaf 990414902064898750246649168008)) (.fork (leaf 4424081) (leaf 4456849))) (.fork (.fork (leaf 4489617) (leaf 4506001)) (.fork (leaf 4538769) (.fork (leaf 4571537) (leaf 85222151577731)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 8] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 104] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 85222285795459) (leaf 98416693764227)) (.fork (leaf 116008879808643) (leaf 117108525670533))) (.fork (.fork (leaf 117110136283269) (leaf 1000319630567095617528907464724)) (.fork (leaf 134704470073493) (.fork (leaf 4473237) (leaf 1005271995260933923337441165334))))) (.fork (.fork (.fork (leaf 4407703) (leaf 4456855)) (.fork (leaf 4473239) (leaf 4522391))) (.fork (.fork (leaf 87421711769627) (leaf 120407060602907)) (.fork (leaf 120407194820635) (.fork (leaf 1015176725534081272640691126410) (leaf 4407707)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [78, 66, 106] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [66, 90, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [74, 90, 106, 122] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 2 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 107, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 3 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4489627) (leaf 4522395)) (.fork (leaf 4538779) (leaf 4571547))) (.fork (.fork (leaf 121506572230797) (leaf 1020129090227928585098253926428)) (.fork (leaf 4538781) (.fork (leaf 122606218076303) (leaf 124805644050563))))) (.fork (.fork (.fork (leaf 124805778268291) (leaf 124806046703747)) (.fork (leaf 124806583574659) (leaf 99517413499013))) (.fork (.fork (leaf 102816082665643) (leaf 129204361732267)) (.fork (leaf 97318390292525) (.fork (leaf 95119232770093) (leaf 103915460059181)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 70, 110] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 13 1 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 111] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 66] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 93] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 117] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 95119232573485) (leaf 130303739125805)) (.fork (leaf 97318390243373) (leaf 103915728511021))) (.fork (.fork (leaf 97318390046765) (leaf 130304007577645)) (.fork (leaf 103915460010029) (.fork (leaf 95118829920301) (leaf 130303739076653))))) (.fork (.fork (.fork (leaf 103915459813421) (leaf 130304812884013)) (.fork (leaf 130303738880045) (leaf 131403384741935))) (.fork (.fork (leaf 1064700371882245078263190896686) (leaf 1064700371882249584611597336622)) (.fork (leaf 1064700371882249584611865772078) (.fork (leaf 1064700371365736244199323451438) (leaf 1064700371882249584611865968686)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 94, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [71, 119, 23] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1064685864255900868649226977326) (leaf 4407727)) (.fork (leaf 4489647) (leaf 4506031))) (.fork (.fork (leaf 97318524526737) (leaf 132503030849709)) (.fork (leaf 97318390276241) (.fork (leaf 132503030833321) (leaf 132503030833297))))) (.fork (.fork (.fork (leaf 133602945179827) (leaf 100617462112307)) (.fork (leaf 102816619585587) (leaf 133602945163315))) (.fork (.fork (leaf 1074605100974796305447552958514) (leaf 101717107974323)) (.fork (leaf 4407731) (.fork (leaf 1079557465668652625654730358836) (leaf 1079557465668639113206580805684)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 121] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 25] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 25] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 89 [91, 121, 25] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 89 [90, 93, 81, 73, 121, 25] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [89, 90, 91, 92] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 24 1 0 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1079557465521065160616904392756) (leaf 1079557465668652625655669882932)) (.fork (leaf 1079557465668652625655670014004) (leaf 1079540540559590555808458506292))) (.fork (.fork (leaf 1079557465668652625655670014100) (leaf 136905640845493)) (.fork (leaf 4440501) (.fork (leaf 4473269) (leaf 4571573))))) (.fork (.fork (.fork (leaf 1084509830362486425114991837238) (leaf 1084509830362490931463398277174)) (.fork (leaf 1084509830141125496230477217846) (leaf 1084509830362490931464203583542))) (.fork (.fork (leaf 1084509830362490931464203714614) (leaf 136905775063223)) (.fork (leaf 4407735) (.fork (leaf 4456887) (leaf 4522423)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [90, 92, 122, 124] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 83, 75, 123, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [91, 92, 123, 124] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4571575) (leaf 136901614297269)) (.fork (leaf 136901614297257) (leaf 138001260109979))) (.fork (.fork (leaf 103916399665325) (leaf 139100905971885)) (.fork (leaf 140200551866551) (.fork (leaf 140200551866543) (leaf 140200551833775))))) (.fork (.fork (.fork (leaf 140200551833759) (leaf 140200551768223)) (.fork (leaf 4596271) (leaf 124807791796355))) (.fork (.fork (leaf 124807926014083) (leaf 124808731320451)) (.fork (leaf 117111747322053) (.fork (leaf 117111478853765) (leaf 1119166712108040132263515553860)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 84, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 93 [89, 77, 125] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 90, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [93, 91, 127] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [93, 87, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [91, 79, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 66] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 102, 106, 114, 66, 34] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1119166711812874212685653246020) (leaf 119311307448517)) (.fork (leaf 4473285) (leaf 4587973))) (.fork (.fork (leaf 1124119076801887445271303995462) (leaf 1124119076506712518494186946630)) (.fork (leaf 4407751) (.fork (leaf 4456903) (leaf 4587975))))) (.fork (.fork (.fork (leaf 110514274869385) (leaf 1129071441495734758279226654792)) (.fork (leaf 1129071441495734758279360872520) (leaf 1129071441200555326253214793800))) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 1129071441495734758279361364040)) (.fork (leaf 123709622460617) (.fork (leaf 4424137) (leaf 4473289)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 114, 66, 34] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 106, 108] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 99 [97, 103, 107, 115, 67, 35] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 115, 67, 35] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 68] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [100, 104, 108, 112] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4506057) (leaf 4587977)) (.fork (leaf 122609439662223) (leaf 131406606491791))) (.fork (.fork (leaf 123709085573321) (leaf 132505178595529)) (.fork (leaf 114912858284177) (.fork (leaf 132506252353743) (leaf 132505178595473))))) (.fork (.fork (.fork (leaf 132505178579089) (leaf 132506252353737)) (.fork (leaf 123709085524113) (leaf 132505178546321))) (.fork (.fork (leaf 132506252353681) (leaf 141303419248849)) (.fork (leaf 133605092925651) (.fork (leaf 1153833264669805403740172337234) (leaf 4407763)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [99, 111, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [111, 119, 71] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [104, 112, 120, 128] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 105 [106, 107, 121] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 134705007206597) (leaf 121510330671189)) (.fork (leaf 1158785629363652716748094996564) (leaf 1158785629363652716749034520660))) (.fork (.fork (leaf 1158778375661147563935220793428) (leaf 123709890961621)) (.fork (leaf 4473301) (.fork (leaf 135804653068487) (leaf 135804653068375))))) (.fork (.fork (.fork (leaf 1163737994057491022557568221270) (leaf 1163737994057491022557568614486)) (.fork (leaf 123710025179351) (leaf 4407767))) (.fork (.fork (leaf 123709622509781) (leaf 136903762043093)) (.fork (leaf 123709622509769) (.fork (leaf 136904298930391) (leaf 136903762043081)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 106 [110, 98, 122] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 106 [110, 98, 42] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 110, 112] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 107 [111, 99, 123] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 107 [111, 123, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 123, 75, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 123709622493385) (leaf 136904298930389)) (.fork (leaf 136903762026697) (leaf 136904298930377))) (.fork (.fork (leaf 141303956119769) (leaf 122610379350171)) (.fork (leaf 138003676356763) (.fork (leaf 123709890978005) (leaf 123709890928845))))) (.fork (.fork (.fork (leaf 139103322218709) (leaf 123709890928797)) (.fork (leaf 139103322218701) (leaf 1178595087880760525202285363292))) (.fork (.fork (leaf 4424157) (leaf 4440541)) (.fork (leaf 4489693) (.fork (leaf 4587997) (leaf 140202833862875)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [108, 112, 124, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 111, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102, 126, 78, 46] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 127] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 140202833862871) (leaf 123710025162911)) (.fork (leaf 140202833862863) (leaf 140202833862815))) (.fork (.fork (leaf 141304358772959) (leaf 1188499817268446144018875940960)) (.fork (leaf 1188499817268455151218130681952) (.fork (leaf 1188499817268455153417153937504) (leaf 1188499817268455153417690808416))))) (.fork (.fork (.fork (leaf 1188490447982663666200514658400) (leaf 1188499817268455153417691201632)) (.fork (leaf 4424161) (leaf 4456929))) (.fork (.fork (leaf 4489697) (leaf 4522465)) (.fork (leaf 4538849) (.fork (leaf 4563499) (leaf 4588001)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [111, 112, 127, 128] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1193447346517305449837751713954) (leaf 4407779)) (.fork (leaf 4440547) (leaf 4473315))) (.fork (.fork (leaf 4555235) (leaf 4588003)) (.fork (leaf 134705544192197) (.fork (leaf 135805726941411) (leaf 136905372803303))))) (.fork (.fork (.fork (leaf 132506789404873) (leaf 136904835915977)) (.fork (leaf 136905372803301) (leaf 132506789388489))) (.fork (.fork (leaf 136904835899593) (leaf 136905372803273)) (.fork (leaf 136905372803241) (.fork (leaf 141303956250857) (leaf 138004750229731)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 122, 98] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [116, 120, 124, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 132507057873069) (leaf 132507057823917)) (.fork (leaf 139104396091565) (leaf 132507057627309))) (.fork (.fork (leaf 140203907735787) (leaf 132507192090799)) (.fork (leaf 140203907735783) (.fork (leaf 132507192058031) (leaf 140203907735759))))) (.fork (.fork (.fork (leaf 140203907735727) (leaf 132507191861423)) (.fork (leaf 140203773485231) (leaf 140203773452463))) (.fork (.fork (leaf 140203773255855) (leaf 141304358904047)) (.fork (leaf 132507192107241) (.fork (leaf 141303419363565) (leaf 132507192074449)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 127] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [117, 127, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [115, 127, 87] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [119, 120, 127, 128] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 104] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 132507192074417) (leaf 132507191877809)) (.fork (leaf 132506789224625) (leaf 1228113899115946189564484649072))) (.fork (.fork (leaf 1228113899115955196763739390064) (leaf 1228113899115955198962762645616)) (.fork (leaf 1228109365533442170262822191216) (.fork (leaf 1228113899115955198964373258352) (leaf 1228113899115955198964373520496))))) (.fork (.fork (.fork (leaf 4424177) (leaf 4456945)) (.fork (leaf 4489713) (leaf 4506097))) (.fork (.fork (leaf 4530727) (leaf 4555249)) (.fork (leaf 4588017) (.fork (leaf 135806129692899) (leaf 138005152948451)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 88] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 104, 88] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 120 [116, 104, 88] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 123, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 138005287166179) (leaf 138005018599603)) (.fork (leaf 136905641320661) (leaf 136905641320629))) (.fork (.fork (leaf 139104933028053) (leaf 139104933028021)) (.fork (leaf 136905641205973) (.fork (leaf 136905641074869) (leaf 1238016210652010589123188785268))))) (.fork (.fork (.fork (leaf 4473333) (leaf 140204444672243)) (.fork (leaf 136905775538359) (leaf 140204444672231))) (.fork (.fork (leaf 140204444672215) (leaf 140204444672183)) (.fork (leaf 136905775308983) (.fork (leaf 140204310421687) (leaf 140204310192311)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 90] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 106] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 122 [121, 126, 114, 106, 90, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [127, 107, 91] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 141304358969591) (leaf 136905641238745)) (.fork (leaf 136905641107641) (leaf 1247920940039696207939779362936))) (.fork (.fork (leaf 1247920940039705215139034103928) (leaf 1247918824308831417896466317432)) (.fork (leaf 1247920940039705221736103870584) (.fork (leaf 1247920940039705221737177612408) (leaf 1247920940039705221737177874552))))) (.fork (.fork (.fork (leaf 4424185) (leaf 4456953)) (.fork (leaf 4473337) (leaf 4497955))) (.fork (.fork (leaf 4522489) (leaf 4555257)) (.fork (leaf 4588025) (.fork (leaf 140204578857083) (leaf 140204578791547)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [123, 124, 127, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 124 [122, 116, 108] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [122, 108, 92] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 140204578660475) (leaf 140204578398331)) (.fork (leaf 139105067245789) (leaf 4465183))) (.fork (.fork (leaf 140204578889951) (leaf 140204578824415)) (.fork (leaf 140204578693311) (.fork (leaf 140204310388959) (leaf 140203773386943))))) (.fork (.fork (.fork (leaf 1262776220732490710621275799678) (leaf 4407807)) (.fork (leaf 4432411) (leaf 4489727))) (.fork (.fork (leaf 4522495) (leaf 4555263)) (.fork (leaf 141304358969585) (.fork (leaf 141304358969569) (leaf 141304358904033)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 126 [125, 122, 110] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [125, 111, 95] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [123, 119, 111] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 127 [119, 111, 95] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 62 1 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 62 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 62 1 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 141303956250849) (leaf 1089541)) (.fork (leaf 1105927) (leaf 1122313))) (.fork (.fork (leaf 1155085) (leaf 1171471)) (.fork (leaf 1220629) (.fork (leaf 1237015) (leaf 1286173))))) (.fork (.fork (.fork (leaf 1302559) (leaf 1351717)) (.fork (leaf 1368103) (leaf 1384489))) (.fork (.fork (leaf 1400875) (leaf 1450033)) (.fork (leaf 1515577) (.fork (leaf 1531963) (leaf 1564735)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide)),(Wedge.Fifth.gone h fit 1 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 2 (by decide)),(Wedge.Fifth.gone h fit 3 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 5 (by decide)),(Wedge.Fifth.gone h fit 6 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 9 (by decide)),⟨(Wedge.Fifth.gone h fit 10 (by decide)),(Wedge.Fifth.gone h fit 13 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 14 (by decide)),(Wedge.Fifth.gone h fit 17 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 18 (by decide)),(Wedge.Fifth.gone h fit 19 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 20 (by decide)),(Wedge.Fifth.gone h fit 23 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 27 (by decide)),⟨(Wedge.Fifth.gone h fit 28 (by decide)),(Wedge.Fifth.gone h fit 30 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1613893) (leaf 1630279)) (.fork (leaf 1646665) (leaf 1679437))) (.fork (.fork (leaf 1695823) (leaf 1712209)) (.fork (leaf 1728595) (.fork (leaf 1777753) (leaf 1810525))))) (.fork (.fork (.fork (leaf 1826911) (leaf 1843297)) (.fork (leaf 1876069) (leaf 1908841))) (.fork (.fork (leaf 1941613) (leaf 1957999)) (.fork (leaf 1974385) (.fork (leaf 1990771) (leaf 2007157)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 33 (by decide)),(Wedge.Fifth.gone h fit 34 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 35 (by decide)),(Wedge.Fifth.gone h fit 37 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 38 (by decide)),(Wedge.Fifth.gone h fit 39 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 40 (by decide)),⟨(Wedge.Fifth.gone h fit 43 (by decide)),(Wedge.Fifth.gone h fit 45 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 46 (by decide)),(Wedge.Fifth.gone h fit 47 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 49 (by decide)),(Wedge.Fifth.gone h fit 51 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 53 (by decide)),(Wedge.Fifth.gone h fit 54 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 55 (by decide)),⟨(Wedge.Fifth.gone h fit 56 (by decide)),(Wedge.Fifth.gone h fit 57 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2023543) (leaf 2072701)) (.fork (leaf 2089087) (leaf 2105473))) (.fork (.fork (leaf 96216998600721) (leaf 99515533533201)) (.fork (leaf 137998441078801) (.fork (leaf 98418035154991) (leaf 138000454344751))))) (.fork (.fork (.fork (leaf 138000722780211) (leaf 138000856997941)) (.fork (leaf 138000991215671) (leaf 138003004481621))) (.fork (.fork (leaf 9663807499) (leaf 9664815120)) (.fork (leaf 1204235) (.fork (leaf 10200743947) (leaf 10201686040)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 58 (by decide)),(Wedge.Fifth.gone h fit 61 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 62 (by decide)),(Wedge.Fifth.gone h fit 63 (by decide))⟩⟩,⟨⟨(uniqueC h sub rfl (by decide) 7 22 (by decide)),(uniqueC h sub rfl (by decide) 7 25 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 7 60 (by decide)),⟨(uniqueC h sub rfl (by decide) 22 24 (by decide)),(uniqueC h sub rfl (by decide) 22 60 (by decide))⟩⟩⟩⟩,⟨⟨⟨(uniqueC h sub rfl (by decide) 24 60 (by decide)),(uniqueC h sub rfl (by decide) 25 60 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 26 60 (by decide)),(uniqueC h sub rfl (by decide) 41 60 (by decide))⟩⟩,⟨⟨(jointC h 4 0 7 0 (by decide)),(jointC h 4 1 7 0 (by decide))⟩,⟨(jointC h 4 0 8 1 (by decide)),⟨(jointC h 4 0 11 0 (by decide)),(jointC h 4 1 11 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 12080734260) (leaf 548875)) (.fork (leaf 13422362635) (leaf 13422911560))) (.fork (.fork (leaf 14227767307) (leaf 16107044875)) (.fork (leaf 16107266160) (.fork (leaf 9866182672) (leaf 83572547584016))))) (.fork (.fork (.fork (leaf 9663963152) (leaf 10939924496)) (.fork (leaf 95667175669776) (leaf 98965710602256))) (.fork (.fork (leaf 9664225296) (leaf 13087408144)) (.fork (leaf 109960827043856) (.fork (leaf 116557896908816) (leaf 117657408552976)))))) :=
  ⟨⟨⟨⟨(jointC h 4 1 25 0 (by decide)),(jointC h 4 0 32 0 (by decide))⟩,⟨(jointC h 4 0 35 0 (by decide)),(jointC h 4 1 35 0 (by decide))⟩⟩,⟨⟨(jointC h 4 0 41 0 (by decide)),(jointC h 4 0 55 0 (by decide))⟩,⟨(jointC h 4 1 55 0 (by decide)),⟨(jointC h 7 0 8 1 (by decide)),(jointC h 7 0 11 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 7 0 16 0 (by decide)),(jointC h 7 0 16 1 (by decide))⟩,⟨(jointC h 7 0 22 0 (by decide)),(jointC h 7 0 25 0 (by decide))⟩⟩,⟨⟨(jointC h 7 0 32 0 (by decide)),(jointC h 7 0 32 1 (by decide))⟩,⟨(jointC h 7 0 35 0 (by decide)),⟨(jointC h 7 0 41 0 (by decide)),(jointC h 7 0 42 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 131951059927056) (leaf 10201751576)) (.fork (leaf 1204259) (leaf 11678146606))) (.fork (.fork (leaf 12080799796) (leaf 1204291)) (.fork (leaf 13422977096) (.fork (leaf 14228283476) (leaf 14362501206))))) (.fork (.fork (.fork (leaf 16107331696) (leaf 10200834072)) (.fork (leaf 10939990040) (leaf 95667712540696))) (.fork (.fork (leaf 98966247473176) (leaf 10201096216)) (.fork (leaf 13087473688) (.fork (leaf 109961363914776) (leaf 116558433779736)))))) :=
  ⟨⟨⟨⟨(jointC h 7 0 55 0 (by decide)),(jointC h 8 1 11 0 (by decide))⟩,⟨(jointC h 8 1 16 0 (by decide)),(jointC h 8 1 22 0 (by decide))⟩⟩,⟨⟨(jointC h 8 1 25 0 (by decide)),(jointC h 8 1 32 0 (by decide))⟩,⟨(jointC h 8 1 35 0 (by decide)),⟨(jointC h 8 1 41 0 (by decide)),(jointC h 8 1 42 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 8 1 55 0 (by decide)),(jointC h 11 0 16 0 (by decide))⟩,⟨(jointC h 11 0 16 1 (by decide)),(jointC h 11 0 22 0 (by decide))⟩⟩,⟨⟨(jointC h 11 0 25 0 (by decide)),(jointC h 11 0 32 0 (by decide))⟩,⟨(jointC h 11 0 32 1 (by decide)),⟨(jointC h 11 0 35 0 (by decide)),(jointC h 11 0 41 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 117657945423896) (leaf 131951596797976)) (.fork (leaf 11678277678) (leaf 12080930868))) (.fork (.fork (leaf 548899) (leaf 13422362659)) (.fork (leaf 13423108168) (.fork (leaf 14227767331) (leaf 16107044899))))) (.fork (.fork (.fork (leaf 16107462768) (leaf 98967723868206)) (.fork (leaf 11677491246) (leaf 13087653934))) (.fork (.fork (leaf 109962840309806) (leaf 116559910174766)) (.fork (leaf 117659421818926) (.fork (leaf 131953073193006) (leaf 13087703092)))))) :=
  ⟨⟨⟨⟨(jointC h 11 0 42 0 (by decide)),(jointC h 11 0 55 0 (by decide))⟩,⟨(jointC h 16 1 22 0 (by decide)),(jointC h 16 1 25 0 (by decide))⟩⟩,⟨⟨(jointC h 16 0 32 0 (by decide)),(jointC h 16 0 35 0 (by decide))⟩,⟨(jointC h 16 1 35 0 (by decide)),⟨(jointC h 16 0 41 0 (by decide)),(jointC h 16 0 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 16 1 55 0 (by decide)),(jointC h 22 0 25 0 (by decide))⟩,⟨(jointC h 22 0 32 0 (by decide)),(jointC h 22 0 32 1 (by decide))⟩⟩,⟨⟨(jointC h 22 0 35 0 (by decide)),(jointC h 22 0 41 0 (by decide))⟩,⟨(jointC h 22 0 42 0 (by decide)),⟨(jointC h 22 0 55 0 (by decide)),(jointC h 25 0 32 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 109963242962996) (leaf 116560312827956)) (.fork (leaf 117659824472116) (leaf 131953475846196))) (.fork (.fork (leaf 13422362691) (leaf 13423370312)) (.fork (leaf 16107044931) (.fork (leaf 16107724912) (leaf 116561655005256))))) (.fork (.fork (.fork (leaf 117661166649416) (leaf 131954818023496)) (.fork (leaf 117661971955796) (leaf 131955623329876))) (.fork (.fork (leaf 131955757547606) (leaf 2236427)) (.fork (leaf 2236555) (.fork (leaf 2433035) (leaf 2433163)))))) :=
  ⟨⟨⟨⟨(jointC h 25 0 35 0 (by decide)),(jointC h 25 0 41 0 (by decide))⟩,⟨(jointC h 25 0 42 0 (by decide)),(jointC h 25 0 55 0 (by decide))⟩⟩,⟨⟨(jointC h 32 0 35 0 (by decide)),(jointC h 32 1 35 0 (by decide))⟩,⟨(jointC h 32 0 55 0 (by decide)),⟨(jointC h 32 1 55 0 (by decide)),(jointC h 35 0 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 35 0 42 0 (by decide)),(jointC h 35 0 55 0 (by decide))⟩,⟨(jointC h 41 0 42 0 (by decide)),(jointC h 41 0 55 0 (by decide))⟩⟩,⟨⟨(jointC h 42 0 55 0 (by decide)),(endpointC h 4 0 7 0 (by decide))⟩,⟨(endpointC h 4 1 7 0 (by decide)),⟨(endpointC h 4 0 19 0 (by decide)),(endpointC h 4 1 19 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2465803) (leaf 2531339)) (.fork (leaf 2629643) (leaf 2629771))) (.fork (.fork (leaf 2695179) (leaf 2695307)) (.fork (leaf 2727947) (.fork (leaf 3022859) (leaf 3022987))))) (.fork (.fork (.fork (leaf 3121163) (leaf 3285003)) (.fork (leaf 3285131) (leaf 3530891))) (.fork (.fork (leaf 3596427) (leaf 3940363)) (.fork (leaf 3940491) (.fork (leaf 4071435) (leaf 4071563)))))) :=
  ⟨⟨⟨⟨(endpointC h 4 0 21 0 (by decide)),(endpointC h 4 0 25 0 (by decide))⟩,⟨(endpointC h 4 0 31 0 (by decide)),(endpointC h 4 1 31 0 (by decide))⟩⟩,⟨⟨(endpointC h 4 0 35 0 (by decide)),(endpointC h 4 1 35 0 (by decide))⟩,⟨(endpointC h 4 0 37 0 (by decide)),⟨(endpointC h 4 0 55 0 (by decide)),(endpointC h 4 1 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 4 0 61 0 (by decide)),(endpointC h 4 0 7 1 (by decide))⟩,⟨(endpointC h 4 1 7 1 (by decide)),(endpointC h 4 1 22 1 (by decide))⟩⟩,⟨⟨(endpointC h 4 1 26 1 (by decide)),(endpointC h 4 0 47 1 (by decide))⟩,⟨(endpointC h 4 1 47 1 (by decide)),⟨(endpointC h 4 0 55 1 (by decide)),(endpointC h 4 1 55 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4136971) (leaf 4137099)) (.fork (leaf 18858770448) (leaf 19932512272))) (.fork (.fork (leaf 20335165456) (leaf 20737818640)) (.fork (leaf 21543125008) (.fork (leaf 22079995920) (leaf 22482649104))))) (.fork (.fork (.fork (leaf 23019520016) (leaf 24764350480)) (.fork (leaf 25569656848) (leaf 28925100048))) (.fork (.fork (leaf 30669930512) (leaf 32280543248)) (.fork (leaf 33354285072) (.fork (leaf 33891155984) (leaf 34293809168)))))) :=
  ⟨⟨⟨⟨(endpointC h 4 0 59 1 (by decide)),(endpointC h 4 1 59 1 (by decide))⟩,⟨(endpointC h 7 0 11 0 (by decide)),(endpointC h 7 0 19 0 (by decide))⟩⟩,⟨⟨(endpointC h 7 0 22 0 (by decide)),(endpointC h 7 0 25 0 (by decide))⟩,⟨(endpointC h 7 0 31 0 (by decide)),⟨(endpointC h 7 0 35 0 (by decide)),(endpointC h 7 0 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 7 0 42 0 (by decide)),(endpointC h 7 0 55 0 (by decide))⟩,⟨(endpointC h 7 0 61 0 (by decide)),(endpointC h 7 0 22 1 (by decide))⟩⟩,⟨⟨(endpointC h 7 0 35 1 (by decide)),(endpointC h 7 0 47 1 (by decide))⟩,⟨(endpointC h 7 0 55 1 (by decide)),⟨(endpointC h 7 0 59 1 (by decide)),(endpointC h 7 0 62 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2236563) (leaf 2433171)) (.fork (leaf 2465939) (leaf 2482323))) (.fork (.fork (leaf 2531475) (leaf 2629779)) (.fork (leaf 2695315) (.fork (leaf 2728083) (leaf 2793619))))) (.fork (.fork (.fork (leaf 2810003) (leaf 3022995)) (.fork (leaf 3121299) (leaf 3285139))) (.fork (.fork (leaf 3530899) (leaf 3580051)) (.fork (leaf 3596435) (.fork (leaf 3743891) (leaf 3842195)))))) :=
  ⟨⟨⟨⟨(endpointC h 8 1 7 0 (by decide)),(endpointC h 8 1 19 0 (by decide))⟩,⟨(endpointC h 8 1 21 0 (by decide)),(endpointC h 8 1 22 0 (by decide))⟩⟩,⟨⟨(endpointC h 8 1 25 0 (by decide)),(endpointC h 8 1 31 0 (by decide))⟩,⟨(endpointC h 8 1 35 0 (by decide)),⟨(endpointC h 8 1 37 0 (by decide)),(endpointC h 8 1 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 8 1 42 0 (by decide)),(endpointC h 8 1 55 0 (by decide))⟩,⟨(endpointC h 8 1 61 0 (by decide)),(endpointC h 8 1 7 1 (by decide))⟩⟩,⟨⟨(endpointC h 8 1 22 1 (by decide)),(endpointC h 8 1 25 1 (by decide))⟩,⟨(endpointC h 8 1 26 1 (by decide)),⟨(endpointC h 8 1 35 1 (by decide)),(endpointC h 8 1 41 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3858579) (leaf 3940499)) (.fork (leaf 4071571) (leaf 4137107))) (.fork (.fork (leaf 18321965080) (leaf 19932577816)) (.fork (leaf 20201013272) (.fork (leaf 20335231000) (leaf 20737884184))))) (.fork (.fork (.fork (leaf 21543190552) (leaf 22080061464)) (.fork (leaf 22348496920) (leaf 22482714648))) (.fork (.fork (leaf 24764416024) (leaf 25569722392)) (.fork (leaf 26911899672) (.fork (leaf 28925165592) (leaf 29327818776)))))) :=
  ⟨⟨⟨⟨(endpointC h 8 1 42 1 (by decide)),(endpointC h 8 1 47 1 (by decide))⟩,⟨(endpointC h 8 1 55 1 (by decide)),(endpointC h 8 1 59 1 (by decide))⟩⟩,⟨⟨(endpointC h 11 0 7 0 (by decide)),(endpointC h 11 0 19 0 (by decide))⟩,⟨(endpointC h 11 0 21 0 (by decide)),⟨(endpointC h 11 0 22 0 (by decide)),(endpointC h 11 0 25 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 11 0 31 0 (by decide)),(endpointC h 11 0 35 0 (by decide))⟩,⟨(endpointC h 11 0 37 0 (by decide)),(endpointC h 11 0 38 0 (by decide))⟩⟩,⟨⟨(endpointC h 11 0 55 0 (by decide)),(endpointC h 11 0 61 0 (by decide))⟩,⟨(endpointC h 11 0 7 1 (by decide)),⟨(endpointC h 11 0 22 1 (by decide)),(endpointC h 11 0 25 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 30669996056) (leaf 32280608792)) (.fork (leaf 33354350616) (leaf 33891221528))) (.fork (.fork (leaf 34293874712) (leaf 2236451)) (.fork (leaf 2236579) (.fork (leaf 2433059) (leaf 2433187))))) (.fork (.fork (.fork (leaf 2465827) (leaf 2531363)) (.fork (leaf 2629667) (leaf 2629795))) (.fork (.fork (leaf 2695203) (leaf 2695331)) (.fork (leaf 2727971) (.fork (leaf 3022883) (leaf 3023011)))))) :=
  ⟨⟨⟨⟨(endpointC h 11 0 35 1 (by decide)),(endpointC h 11 0 47 1 (by decide))⟩,⟨(endpointC h 11 0 55 1 (by decide)),(endpointC h 11 0 59 1 (by decide))⟩⟩,⟨⟨(endpointC h 11 0 62 1 (by decide)),(endpointC h 16 0 7 0 (by decide))⟩,⟨(endpointC h 16 1 7 0 (by decide)),⟨(endpointC h 16 0 19 0 (by decide)),(endpointC h 16 1 19 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 16 0 21 0 (by decide)),(endpointC h 16 0 25 0 (by decide))⟩,⟨(endpointC h 16 0 31 0 (by decide)),(endpointC h 16 1 31 0 (by decide))⟩⟩,⟨⟨(endpointC h 16 0 35 0 (by decide)),(endpointC h 16 1 35 0 (by decide))⟩,⟨(endpointC h 16 0 37 0 (by decide)),⟨(endpointC h 16 0 55 0 (by decide)),(endpointC h 16 1 55 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3121187) (leaf 3285027)) (.fork (leaf 3285155) (leaf 3530915))) (.fork (.fork (leaf 3580067) (leaf 3596451)) (.fork (leaf 3940387) (.fork (leaf 3940515) (leaf 4071459))))) (.fork (.fork (.fork (leaf 4071587) (leaf 4136995)) (.fork (leaf 4137123) (leaf 18322145326))) (.fork (.fork (leaf 19932758062) (leaf 20201193518)) (.fork (leaf 20738064430) (.fork (leaf 21543370798) (leaf 22080241710)))))) :=
  ⟨⟨⟨⟨(endpointC h 16 0 61 0 (by decide)),(endpointC h 16 0 7 1 (by decide))⟩,⟨(endpointC h 16 1 7 1 (by decide)),(endpointC h 16 1 22 1 (by decide))⟩⟩,⟨⟨(endpointC h 16 1 25 1 (by decide)),(endpointC h 16 1 26 1 (by decide))⟩,⟨(endpointC h 16 0 47 1 (by decide)),⟨(endpointC h 16 1 47 1 (by decide)),(endpointC h 16 0 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 16 1 55 1 (by decide)),(endpointC h 16 0 59 1 (by decide))⟩,⟨(endpointC h 16 1 59 1 (by decide)),(endpointC h 22 0 7 0 (by decide))⟩⟩,⟨⟨(endpointC h 22 0 19 0 (by decide)),(endpointC h 22 0 21 0 (by decide))⟩,⟨(endpointC h 22 0 25 0 (by decide)),⟨(endpointC h 22 0 31 0 (by decide)),(endpointC h 22 0 35 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 22348677166) (leaf 22482894894)) (.fork (leaf 24764596270) (leaf 25569902638))) (.fork (.fork (leaf 26912079918) (leaf 32280789038)) (.fork (leaf 33354530862) (.fork (leaf 33891401774) (leaf 18322194484))))) (.fork (.fork (.fork (leaf 19932807220) (leaf 21543419956)) (.fork (leaf 22080290868) (leaf 24764645428))) (.fork (.fork (leaf 25569951796) (leaf 26912129076)) (.fork (leaf 32280838196) (.fork (leaf 33354580020) (leaf 33891450932)))))) :=
  ⟨⟨⟨⟨(endpointC h 22 0 37 0 (by decide)),(endpointC h 22 0 38 0 (by decide))⟩,⟨(endpointC h 22 0 55 0 (by decide)),(endpointC h 22 0 61 0 (by decide))⟩⟩,⟨⟨(endpointC h 22 0 7 1 (by decide)),(endpointC h 22 0 47 1 (by decide))⟩,⟨(endpointC h 22 0 55 1 (by decide)),⟨(endpointC h 22 0 59 1 (by decide)),(endpointC h 25 0 7 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 25 0 19 0 (by decide)),(endpointC h 25 0 31 0 (by decide))⟩,⟨(endpointC h 25 0 35 0 (by decide)),(endpointC h 25 0 55 0 (by decide))⟩⟩,⟨⟨(endpointC h 25 0 61 0 (by decide)),(endpointC h 25 0 7 1 (by decide))⟩,⟨(endpointC h 25 0 47 1 (by decide)),⟨(endpointC h 25 0 55 1 (by decide)),(endpointC h 25 0 59 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2236483) (leaf 2236611)) (.fork (leaf 2433091) (leaf 2433219))) (.fork (.fork (leaf 2531395) (leaf 2629699)) (.fork (leaf 2629827) (.fork (leaf 2695235) (leaf 2695363))))) (.fork (.fork (.fork (leaf 2728003) (leaf 2744387)) (.fork (leaf 3022915) (leaf 3023043))) (.fork (.fork (leaf 3285059) (leaf 3285187)) (.fork (leaf 3530947) (.fork (leaf 3596483) (leaf 3743939)))))) :=
  ⟨⟨⟨⟨(endpointC h 32 0 7 0 (by decide)),(endpointC h 32 1 7 0 (by decide))⟩,⟨(endpointC h 32 0 19 0 (by decide)),(endpointC h 32 1 19 0 (by decide))⟩⟩,⟨⟨(endpointC h 32 0 25 0 (by decide)),(endpointC h 32 0 31 0 (by decide))⟩,⟨(endpointC h 32 1 31 0 (by decide)),⟨(endpointC h 32 0 35 0 (by decide)),(endpointC h 32 1 35 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 32 0 37 0 (by decide)),(endpointC h 32 0 38 0 (by decide))⟩,⟨(endpointC h 32 0 55 0 (by decide)),(endpointC h 32 1 55 0 (by decide))⟩⟩,⟨⟨(endpointC h 32 0 7 1 (by decide)),(endpointC h 32 1 7 1 (by decide))⟩,⟨(endpointC h 32 1 22 1 (by decide)),⟨(endpointC h 32 1 26 1 (by decide)),(endpointC h 32 1 35 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3940419) (leaf 3940547)) (.fork (leaf 4071491) (leaf 4071619))) (.fork (.fork (leaf 4137155) (leaf 18322358344)) (.fork (leaf 18859229256) (.fork (leaf 19932971080) (leaf 20738277448))))) (.fork (.fork (.fork (leaf 21543583816) (leaf 22080454728)) (.fork (leaf 24764809288) (leaf 26912292936))) (.fork (.fork (leaf 28925558856) (leaf 29462429768)) (.fork (leaf 32281002056) (.fork (leaf 33354743880) (leaf 33891614792)))))) :=
  ⟨⟨⟨⟨(endpointC h 32 0 47 1 (by decide)),(endpointC h 32 1 47 1 (by decide))⟩,⟨(endpointC h 32 0 55 1 (by decide)),(endpointC h 32 1 55 1 (by decide))⟩⟩,⟨⟨(endpointC h 32 1 59 1 (by decide)),(endpointC h 35 0 7 0 (by decide))⟩,⟨(endpointC h 35 0 11 0 (by decide)),⟨(endpointC h 35 0 19 0 (by decide)),(endpointC h 35 0 25 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 35 0 31 0 (by decide)),(endpointC h 35 0 35 0 (by decide))⟩,⟨(endpointC h 35 0 55 0 (by decide)),(endpointC h 35 0 7 1 (by decide))⟩⟩,⟨⟨(endpointC h 35 0 22 1 (by decide)),(endpointC h 35 0 26 1 (by decide))⟩,⟨(endpointC h 35 0 47 1 (by decide)),⟨(endpointC h 35 0 55 1 (by decide)),(endpointC h 35 0 59 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 18322456660) (leaf 18859327572)) (.fork (leaf 19933069396) (leaf 21543682132))) (.fork (.fork (leaf 22080553044) (leaf 22483206228)) (.fork (leaf 24764907604) (.fork (leaf 25570213972) (leaf 26912391252))))) (.fork (.fork (.fork (leaf 32281100372) (leaf 33354842196)) (.fork (leaf 18322473046) (leaf 19933085782))) (.fork (.fork (leaf 21543698518) (leaf 22080569430)) (.fork (leaf 22349004886) (.fork (leaf 22885875798) (leaf 26912407638)))))) :=
  ⟨⟨⟨⟨(endpointC h 41 0 7 0 (by decide)),(endpointC h 41 0 11 0 (by decide))⟩,⟨(endpointC h 41 0 19 0 (by decide)),(endpointC h 41 0 31 0 (by decide))⟩⟩,⟨⟨(endpointC h 41 0 35 0 (by decide)),(endpointC h 41 0 38 0 (by decide))⟩,⟨(endpointC h 41 0 55 0 (by decide)),⟨(endpointC h 41 0 61 0 (by decide)),(endpointC h 41 0 7 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 41 0 47 1 (by decide)),(endpointC h 41 0 55 1 (by decide))⟩,⟨(endpointC h 42 0 7 0 (by decide)),(endpointC h 42 0 19 0 (by decide))⟩⟩,⟨⟨(endpointC h 42 0 31 0 (by decide)),(endpointC h 42 0 35 0 (by decide))⟩,⟨(endpointC h 42 0 37 0 (by decide)),⟨(endpointC h 42 0 41 0 (by decide)),(endpointC h 42 0 7 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 33354858582) (leaf 33891729494)) (.fork (leaf 18322686064) (leaf 18859556976))) (.fork (.fork (leaf 19933298800) (leaf 20201734256)) (.fork (leaf 20738605168) (.fork (leaf 21543911536) (leaf 22080782448))))) (.fork (.fork (.fork (leaf 22349217904) (leaf 22483435632)) (.fork (leaf 23020306544) (.fork (leaf 26912620656) (leaf 28925886576)))) (.fork (.fork (leaf 29462757488) (leaf 30670717040)) (.fork (leaf 32281329776) (.fork (leaf 33355071600) (leaf 33891942512)))))) :=
  ⟨⟨⟨⟨(endpointC h 42 0 55 1 (by decide)),(endpointC h 42 0 59 1 (by decide))⟩,⟨(endpointC h 55 0 7 0 (by decide)),(endpointC h 55 0 11 0 (by decide))⟩⟩,⟨⟨(endpointC h 55 0 19 0 (by decide)),(endpointC h 55 0 21 0 (by decide))⟩,⟨(endpointC h 55 0 25 0 (by decide)),⟨(endpointC h 55 0 31 0 (by decide)),(endpointC h 55 0 35 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 55 0 37 0 (by decide)),(endpointC h 55 0 38 0 (by decide))⟩,⟨(endpointC h 55 0 42 0 (by decide)),⟨(endpointC h 55 0 7 1 (by decide)),(endpointC h 55 0 22 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 55 0 26 1 (by decide)),(endpointC h 55 0 35 1 (by decide))⟩,⟨(endpointC h 55 0 47 1 (by decide)),⟨(endpointC h 55 0 55 1 (by decide)),(endpointC h 55 0 59 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 72020360470531) (leaf 72022507954179)) (.fork (leaf 72022507970563) (leaf 638797008801739530532833755139))) (.fork (.fork (leaf 4210947) (leaf 4243715)) (.fork (leaf 4276483) (.fork (leaf 4301323) (leaf 4309251))))) (.fork (.fork (.fork (leaf 4334095) (leaf 4342019)) (.fork (leaf 4366867) (leaf 4374787))) (.fork (.fork (leaf 4399639) (leaf 11545476112387)) (.fork (leaf 37934560485379) (.fork (leaf 643768717489364360317315907589) (leaf 4243717)))))) (.fork (.fork (.fork (.fork (leaf 4276485) (leaf 4342021)) (.fork (leaf 4374789) (leaf 21441080778755))) (.fork (.fork (leaf 21441483431939) (leaf 39033669476355)) (.fork (leaf 21442020302851) (.fork (leaf 39035280089091) (leaf 648721082183211673325238550535))))) (.fork (.fork (.fork (leaf 4210951) (leaf 4342023)) (.fork (leaf 13745036271623) (leaf 22541129293831))) (.fork (.fork (leaf 40133315338247) (leaf 22541666164743)) (.fork (leaf 40133852209159) (.fork (leaf 40134925950983) (leaf 13745036271621))))))) (.fork (.fork (.fork (.fork (.fork (leaf 22541129293829) (leaf 40133315338245)) (.fork (leaf 22541666164741) (leaf 40133852209157))) (.fork (.fork (leaf 40134925950981) (leaf 22541666230281)) (.fork (leaf 40133852274697) (.fork (leaf 40134926016521) (leaf 40134926082057))))) (.fork (.fork (.fork (leaf 653673446876986924340606976004) (leaf 18143619719177)) (.fork (leaf 57729259741193) (leaf 4227337))) (.fork (.fork (leaf 14844279480323) (leaf 14844413698051)) (.fork (leaf 23641312026627) (.fork (leaf 41233498071043) (leaf 24740152582149)))))) (.fork (.fork (.fork (.fork (leaf 42334217707533) (leaf 42334217674757)) (.fork (leaf 42334217805837) (leaf 25839664226311))) (.fork (.fork (leaf 43431850270727) (leaf 43432789811215)) (.fork (leaf 43433863553039) (.fork (leaf 43433863536647) (leaf 43433863667727))))) (.fork (.fork (.fork (leaf 668530539777937239348428750854) (leaf 44535522664463)) (.fork (leaf 61028197326863) (leaf 4292879))) (.fork (.fork (leaf 18143082831885) (leaf 79716807745551)) (.fork (leaf 79716807745545) (.fork (leaf 79720029102097) (leaf 673482905652448238364382035976)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 673482905652448238364382052360) (leaf 673482905652448238364382052364)) (.fork (leaf 673482905652448230117843501064) (leaf 673482905652376172523805573128))) (.fork (.fork (leaf 673482904471784551806394269704) (leaf 673463561658670717739598970888)) (.fork (leaf 4227345) (.fork (leaf 4260113) (leaf 4292881))))) (.fork (.fork (.fork (leaf 4309265) (leaf 4342033)) (.fork (leaf 4374801) (leaf 29139004497941))) (.fork (.fork (leaf 46731190542357) (leaf 29138736029701)) (.fork (leaf 46730922074117) (.fork (leaf 46732801155093) (leaf 46732801122309)))))) (.fork (.fork (.fork (.fork (leaf 683387635040142859982180859908) (leaf 31339638366229)) (.fork (leaf 48933971894293) (leaf 4243733))) (.fork (.fork (leaf 47830836387863) (leaf 47830433718279)) (.fork (leaf 47832447000599) (.fork (leaf 688339999733990172990103502854) (leaf 48934106112023))))) (.fork (.fork (.fork (leaf 4342039) (leaf 48930482233367)) (.fork (leaf 18143619751945) (leaf 48930482233365))) (.fork (.fork (leaf 48930482233353) (leaf 693292364427837485998026162184)) (.fork (leaf 693292364427837485998026178568) (.fork (leaf 693292364427837482149534138376) (leaf 693292364427729395758477246472))))))) (.fork (.fork (.fork (.fork (.fork (leaf 693292363247137775041065943048) (leaf 693273020434023940974270644232)) (.fork (leaf 35737953378329) (leaf 4260121))) (.fork (.fork (leaf 4276505) (leaf 4342041)) (.fork (leaf 4374809) (.fork (leaf 698225385127853240133640929290) (leaf 4210971))))) (.fork (.fork (.fork (leaf 4292891) (leaf 4325659)) (.fork (leaf 4342043) (leaf 4374811))) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 4325661)) (.fork (leaf 34636831121435) (.fork (leaf 34636696870927) (leaf 708149458509379421723259224078)))))) (.fork (.fork (.fork (.fork (leaf 4325663) (leaf 18144022437905)) (.fork (leaf 35736342749209) (leaf 35736342749201))) (.fork (.fork (leaf 35736342732825) (leaf 35736342732817)) (.fork (leaf 35736342700049) (.fork (leaf 53330676293657) (leaf 54428308889603))))) (.fork (.fork (.fork (leaf 54428443107331) (leaf 54428711542787)) (.fork (leaf 54429248413699) (leaf 29140078370853))) (.fork (.fork (leaf 24741763391493) (leaf 55528357437477)) (.fork (leaf 29140078338053) (.fork (leaf 30239724216359) (leaf 25841275035655))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56628003282983) (leaf 30239321546759)) (.fork (leaf 56628540153895) (leaf 56627600613383))) (.fork (.fork (leaf 727958917284696619459446849542) (leaf 4210983)) (.fork (leaf 4260135) (.fork (leaf 31338833174537) (leaf 57728185999399))))) (.fork (.fork (.fork (leaf 732911281978543932467369508872) (leaf 732911281978543932467369525256)) (.fork (leaf 732911281978543928618877485064) (leaf 732911281978507899821858521096))) (.fork (.fork (leaf 732911281978543932467369525284) (leaf 732911280207620468745741565960)) (.fork (leaf 4227369) (.fork (leaf 4260137) (leaf 4276521)))))) (.fork (.fork (.fork (.fork (leaf 4309289) (leaf 4358441)) (.fork (leaf 32438747504683) (leaf 737863646672391243276268879882))) (.fork (.fork (leaf 4292907) (leaf 4309291)) (.fork (leaf 4358443) (.fork (leaf 95111044505643) (leaf 95110776053797))))) (.fork (.fork (.fork (leaf 95111849812011) (leaf 95110776053773)) (.fork (leaf 95111044505637) (leaf 95111044505613))) (.fork (.fork (leaf 95111849812005) (leaf 95110776004621)) (.fork (leaf 95115071037477) (.fork (leaf 95111849811981) (leaf 95115071037453))))))) (.fork (.fork (.fork (.fork (.fork (leaf 742796666782183246296282071052) (leaf 4243757)) (.fork (leaf 4292909) (leaf 4309293))) (.fork (.fork (leaf 34637770743847) (leaf 61026049810471)) (.fork (leaf 34637770743823) (.fork (leaf 34637770711055) (leaf 61027123585063))))) (.fork (.fork (.fork (leaf 96214716899367) (leaf 747768376060085867642511212558)) (.fork (leaf 747768376060085868192602570766) (leaf 747768376060085868192602603534))) (.fork (.fork (leaf 747768376060022817247728025614) (leaf 747768376060085868192602603558)) (.fork (leaf 747768374289135386171611070478) (.fork (leaf 4210991) (leaf 4292911)))))) (.fork (.fork (.fork (.fork (leaf 4358447) (leaf 26941189365801)) (.fork (leaf 35737416622125) (leaf 26941189365777))) (.fork (.fork (leaf 62125695688749) (leaf 35737416605737)) (.fork (leaf 26941055115281) (.fork (leaf 62125695672361) (leaf 35737416605713))))) (.fork (.fork (.fork (leaf 62126769446957) (leaf 62125695672337)) (.fork (leaf 32439284441139) (leaf 63225610018867))) (.fork (.fork (leaf 98414008639539) (leaf 757673105447744466510940487698)) (.fork (leaf 31339772813363) (.fork (leaf 4210995) (leaf 4325683)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4358451) (leaf 4374835)) (.fork (leaf 762625470141591779518863147028) (leaf 762625470141591777869394378772))) (.fork (.fork (leaf 762625470141591779518863261732) (leaf 762625468075538427215415115796)) (.fork (leaf 762606125262424593148619816980) (.fork (leaf 4227381) (leaf 4243765))))) (.fork (.fork (.fork (leaf 4358453) (leaf 4374837)) (.fork (leaf 34638307680295) (leaf 100609005346855))) (.fork (.fork (leaf 34638307581975) (leaf 100609542250535)) (.fork (leaf 65424633159703) (.fork (leaf 35737953558581) (leaf 31339772813353)))))) (.fork (.fork (.fork (.fork (leaf 31339772813337) (leaf 35737953558569)) (.fork (leaf 35737953558553) (leaf 31339772715033))) (.fork (.fork (leaf 35737953542185) (leaf 35737953542169)) (.fork (leaf 31339638497305) (.fork (leaf 35737953443865) (leaf 34638576115739))))) (.fork (.fork (.fork (leaf 34638576050203) (leaf 67624193450011)) (.fork (leaf 67623924949019) (leaf 35738222026797))) (.fork (.fork (leaf 33539064504365) (leaf 35738221977645)) (.fork (leaf 68723839311917) (.fork (leaf 68723570810925) (leaf 35738356244535))))))) (.fork (.fork (.fork (.fork (.fork (leaf 35738356244527) (leaf 69823350956091)) (.fork (leaf 35738356211759) (leaf 35738356211743))) (.fork (.fork (leaf 35738356146207) (leaf 787387293610796814962434359326)) (.fork (leaf 4211007) (.fork (leaf 4292927) (leaf 4358463))))) (.fork (.fork (.fork (leaf 35738356260897) (leaf 70922862583841)) (.fork (leaf 70922862534689) (leaf 792339658304644127970357018656))) (.fork (.fork (leaf 792339658304644129070137081888) (leaf 792339658304644129070137147440)) (.fork (leaf 792339655980340863884071403552) (.fork (leaf 4227393) (leaf 4260161)))))) (.fork (.fork (.fork (.fork (leaf 4292929) (leaf 4325697)) (.fork (leaf 4358465) (leaf 4399639))) (.fork (.fork (leaf 54430456635395) (leaf 54430590853123)) (.fork (leaf 54430859288579) (.fork (leaf 54431396159491) (leaf 46734412161093))))) (.fork (.fork (.fork (leaf 55530505183301) (leaf 42336097181701)) (.fork (leaf 46734412128261) (leaf 55530505150469))) (.fork (.fork (leaf 802244386511814691661852196868) (leaf 44535388905541)) (.fork (leaf 51132995575877) (.fork (leaf 4342085) (leaf 4391237)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 47834058006599) (leaf 43435608825863)) (.fork (leaf 47833655336967) (leaf 47834057990151))) (.fork (.fork (leaf 44535523123271) (leaf 57729259987013)) (.fork (leaf 812149115899509319876720754696) (.fork (leaf 812149115899509319876720771080) (leaf 812149115899509316028228730888))))) (.fork (.fork (.fork (leaf 812149115899473287231209766920) (leaf 812149115309177476872504115208)) (.fork (leaf 812149115899509319876720771140) (leaf 4227401))) (.fork (.fork (leaf 4260169) (leaf 4276553)) (.fork (leaf 4309321) (.fork (leaf 4342089) (leaf 4391241)))))) (.fork (.fork (.fork (.fork (leaf 50033081294923) (leaf 58829174317131)) (.fork (leaf 44535523156043) (leaf 822053845287203943693542785036))) (.fork (.fork (leaf 822053845287203942044074016780) (leaf 822053845287203943693542834188)) (.fork (leaf 822053845287149898848545570828) (.fork (leaf 822053844696854088489839919116) (leaf 822053845287203943693542834244))))) (.fork (.fork (.fork (leaf 4227405) (leaf 4243789)) (.fork (leaf 4292941) (leaf 4342093))) (.fork (.fork (leaf 4391245) (leaf 61028197556295)) (.fork (leaf 43435743043599) (.fork (leaf 827006209981051255051862458382) (leaf 827006209981051255601953816590))))))) (.fork (.fork (.fork (.fork (.fork (leaf 827006209981051255601953849358) (leaf 827006209980988204657079271438)) (.fork (leaf 827006209390692394298373619726) (leaf 827006209981051255601953849414))) (.fork (.fork (leaf 62129856716879) (leaf 4211023)) (.fork (leaf 4292943) (.fork (leaf 4391247) (leaf 44535523156041))))) (.fork (.fork (.fork (leaf 62127843434573) (leaf 44535523155985)) (.fork (leaf 62127843434569) (leaf 44535523123217))) (.fork (.fork (leaf 62127843434513) (leaf 62127843418185)) (.fork (leaf 44535388905489) (.fork (leaf 62127843418129) (leaf 62127843385361)))))) (.fork (.fork (.fork (.fork (leaf 836910939368709853920291733522) (leaf 4325715)) (.fork (leaf 46734814781461) (leaf 841863304062557166928214392852))) (.fork (.fork (leaf 841863304062557166928214507588) (leaf 4243797)) (.fork (leaf 4342101) (.fork (leaf 846815668756404478286534066198) (leaf 846815668756404478836625424406))))) (.fork (.fork (.fork (leaf 846815668756404478836625522710) (leaf 846815668756404478836625522758)) (.fork (leaf 4211031) (leaf 48934106603593))) (.fork (.fork (leaf 48934106603545) (leaf 48934106505241)) (.fork (leaf 48933972287513) (.fork (leaf 851768033450251791294591041560) (leaf 4276569)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 67626206978075) (leaf 52232909840411)) (.fork (leaf 67626072694811) (leaf 67626072629275))) (.fork (.fork (leaf 51133398294605) (leaf 68725718605901)) (.fork (leaf 68725718556749) (.fork (leaf 68725718491165) (leaf 52232909938767))))) (.fork (.fork (.fork (leaf 52232641437727) (leaf 866625127531766708720460546078)) (.fork (leaf 4211039) (leaf 4366867))) (.fork (.fork (leaf 124801751228515) (leaf 124801348558915)) (.fork (leaf 876496006111077417330701516834) (.fork (leaf 4211043) (leaf 4276579)))))) (.fork (.fork (.fork (.fork (leaf 4358499) (leaf 4391267)) (.fork (leaf 59930430972003) (leaf 64328477483107))) (.fork (.fork (leaf 61029942616163) (leaf 57731273482279)) (.fork (leaf 61029808365607) (.fork (leaf 65427854876711) (leaf 56631493189671))))) (.fork (.fork (.fork (leaf 62129454243913) (leaf 62129454243881)) (.fork (leaf 57731273269289) (leaf 62129454227529))) (.fork (.fork (leaf 62129454227497) (leaf 57731139051561)) (.fork (leaf 62129453998121) (.fork (leaf 891386950410734484999266664520) (leaf 4260201))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4276585) (leaf 4309353)) (.fork (leaf 61030076801067) (leaf 62129722712109))) (.fork (.fork (leaf 59930564993069) (leaf 68727060930605)) (.fork (leaf 62129722466349) (.fork (leaf 68726792429613) (leaf 68726792233005))))) (.fork (.fork (.fork (leaf 62129856929871) (leaf 62129856929839)) (.fork (leaf 62129856897071) (leaf 69826572574799))) (.fork (.fork (leaf 62129856700463) (leaf 906244044492249402425136169006)) (.fork (leaf 4211055) (.fork (leaf 70926084202601) (leaf 911196409186092209084383756336)))))) (.fork (.fork (.fork (.fork (leaf 911196409186092210184163819568) (leaf 911196408632676376074215096368)) (.fork (leaf 911196409186092210184164016176) (leaf 4227441))) (.fork (.fork (leaf 4260209) (leaf 4292977)) (.fork (leaf 4309361) (.fork (leaf 4334095) (leaf 4358513))))) (.fork (.fork (.fork (leaf 67627817787491) (leaf 64329148555315)) (.fork (leaf 67627683438675) (leaf 67627683438643))) (.fork (.fork (leaf 68727329415221) (leaf 68727329300565)) (.fork (leaf 68727329300533) (.fork (leaf 68727329169461) (leaf 4301323))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 69827377979483) (leaf 69827377979451)) (.fork (leaf 137997233135739) (leaf 68727732068443))) (.fork (.fork (leaf 68727732068411) (leaf 137997098901619)) (.fork (leaf 68727732002907) (.fork (leaf 68727732002875) (leaf 137997098901611))))) (.fork (.fork (.fork (leaf 137997098901595) (leaf 137997098901563)) (.fork (leaf 137997233119323) (leaf 137997233119291))) (.fork (.fork (leaf 940910596906454227163330347068) (leaf 4243837)) (.fork (leaf 4268551) (.fork (leaf 4292989) (leaf 4325757)))))) (.fork (.fork (.fork (.fork (leaf 4358525) (leaf 4391293)) (.fork (leaf 4235779) (leaf 70927023841393))) (.fork (.fork (leaf 70927023743041) (leaf 70926889525313)) (.fork (leaf 70926889394241) (.fork (leaf 74225961426947) (leaf 89619124215811))))) (.fork (.fork (.fork (leaf 107211310260227) (leaf 955748349207967563039883952259)) (.fork (leaf 4407683) (leaf 4432411))) (.fork (.fork (leaf 4440451) (leaf 4473219)) (.fork (leaf 4497955) (.fork (leaf 4505987) (leaf 4538755))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4571523) (leaf 77524764762243)) (.fork (leaf 81922811273347) (leaf 960700713901814876047806603268))) (.fork (.fork (leaf 4571525) (leaf 78624276406403)) (.fork (leaf 83022322917507) (.fork (leaf 91818415939715) (leaf 109410601984131))))) (.fork (.fork (.fork (leaf 91818818592899) (leaf 109411004637315)) (.fork (leaf 109412615250051) (leaf 92918464454791))) (.fork (.fork (leaf 110510650499207) (leaf 92918464454789)) (.fork (leaf 110510650499205) (.fork (leaf 970605443289509502063450554376) (leaf 970605443289509502063450570760)))))) (.fork (.fork (.fork (.fork (leaf 970605443289509498214958530568) (leaf 4424073)) (.fork (leaf 4456841) (leaf 4473225))) (.fork (.fork (leaf 85221614641283) (leaf 85221748859011)) (.fork (leaf 95117487743109) (.fork (leaf 95118293082253) (leaf 112711552868493))))) (.fork (.fork (.fork (leaf 980510172086854270676569718796) (leaf 4440461)) (.fork (leaf 87420906365063) (leaf 96216999387271))) (.fork (.fork (leaf 113809185431687) (leaf 96217938927759)) (.fork (leaf 113811198713999) (.fork (leaf 985462537371051437238592258062) (leaf 985462536780692576485103419406)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407695) (leaf 4456847)) (.fork (leaf 4489615) (leaf 79724190736401))) (.fork (.fork (leaf 990414902064898750246514917392) (leaf 990414902064898750246649135120)) (.fork (leaf 990414902064898750246649167888) (.fork (leaf 990414902064831194602836918288) (leaf 990414901474535384244131266576))))) (.fork (.fork (.fork (leaf 990405230067978467210733617168) (leaf 990414902064898750246649168008)) (.fork (leaf 4424081) (leaf 4456849))) (.fork (.fork (leaf 4489617) (leaf 4506001)) (.fork (leaf 4538769) (.fork (leaf 4571537) (leaf 85222151577731)))))) (.fork (.fork (.fork (.fork (leaf 85222285795459) (leaf 98416693764227)) (.fork (leaf 116008879808643) (leaf 117108525670533))) (.fork (.fork (leaf 117110136283269) (leaf 1000319630567095617528907464724)) (.fork (leaf 134704470073493) (.fork (leaf 4473237) (leaf 1005271995260933923337441165334))))) (.fork (.fork (.fork (leaf 4407703) (leaf 4456855)) (.fork (leaf 4473239) (leaf 4522391))) (.fork (.fork (leaf 87421711769627) (leaf 120407060602907)) (.fork (leaf 120407194820635) (.fork (leaf 1015176725534081272640691126410) (leaf 4407707))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4489627) (leaf 4522395)) (.fork (leaf 4538779) (leaf 4571547))) (.fork (.fork (leaf 121506572230797) (leaf 1020129090227928585098253926428)) (.fork (leaf 4538781) (.fork (leaf 122606218076303) (leaf 124805644050563))))) (.fork (.fork (.fork (leaf 124805778268291) (leaf 124806046703747)) (.fork (leaf 124806583574659) (leaf 99517413499013))) (.fork (.fork (leaf 102816082665643) (leaf 129204361732267)) (.fork (leaf 97318390292525) (.fork (leaf 95119232770093) (leaf 103915460059181)))))) (.fork (.fork (.fork (.fork (leaf 95119232573485) (leaf 130303739125805)) (.fork (leaf 97318390243373) (leaf 103915728511021))) (.fork (.fork (leaf 97318390046765) (leaf 130304007577645)) (.fork (leaf 103915460010029) (.fork (leaf 95118829920301) (leaf 130303739076653))))) (.fork (.fork (.fork (leaf 103915459813421) (leaf 130304812884013)) (.fork (leaf 130303738880045) (leaf 131403384741935))) (.fork (.fork (leaf 1064700371882245078263190896686) (leaf 1064700371882249584611597336622)) (.fork (leaf 1064700371882249584611865772078) (.fork (leaf 1064700371365736244199323451438) (leaf 1064700371882249584611865968686))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1064685864255900868649226977326) (leaf 4407727)) (.fork (leaf 4489647) (leaf 4506031))) (.fork (.fork (leaf 97318524526737) (leaf 132503030849709)) (.fork (leaf 97318390276241) (.fork (leaf 132503030833321) (leaf 132503030833297))))) (.fork (.fork (.fork (leaf 133602945179827) (leaf 100617462112307)) (.fork (leaf 102816619585587) (leaf 133602945163315))) (.fork (.fork (leaf 1074605100974796305447552958514) (leaf 101717107974323)) (.fork (leaf 4407731) (.fork (leaf 1079557465668652625654730358836) (leaf 1079557465668639113206580805684)))))) (.fork (.fork (.fork (.fork (leaf 1079557465521065160616904392756) (leaf 1079557465668652625655669882932)) (.fork (leaf 1079557465668652625655670014004) (leaf 1079540540559590555808458506292))) (.fork (.fork (leaf 1079557465668652625655670014100) (leaf 136905640845493)) (.fork (leaf 4440501) (.fork (leaf 4473269) (leaf 4571573))))) (.fork (.fork (.fork (leaf 1084509830362486425114991837238) (leaf 1084509830362490931463398277174)) (.fork (leaf 1084509830141125496230477217846) (leaf 1084509830362490931464203583542))) (.fork (.fork (leaf 1084509830362490931464203714614) (leaf 136905775063223)) (.fork (leaf 4407735) (.fork (leaf 4456887) (leaf 4522423))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4571575) (leaf 136901614297269)) (.fork (leaf 136901614297257) (leaf 138001260109979))) (.fork (.fork (leaf 103916399665325) (leaf 139100905971885)) (.fork (leaf 140200551866551) (.fork (leaf 140200551866543) (leaf 140200551833775))))) (.fork (.fork (.fork (leaf 140200551833759) (leaf 140200551768223)) (.fork (leaf 4596271) (leaf 124807791796355))) (.fork (.fork (leaf 124807926014083) (leaf 124808731320451)) (.fork (leaf 117111747322053) (.fork (leaf 117111478853765) (leaf 1119166712108040132263515553860)))))) (.fork (.fork (.fork (.fork (leaf 1119166711812874212685653246020) (leaf 119311307448517)) (.fork (leaf 4473285) (leaf 4587973))) (.fork (.fork (leaf 1124119076801887445271303995462) (leaf 1124119076506712518494186946630)) (.fork (leaf 4407751) (.fork (leaf 4456903) (leaf 4587975))))) (.fork (.fork (.fork (leaf 110514274869385) (leaf 1129071441495734758279226654792)) (.fork (leaf 1129071441495734758279360872520) (leaf 1129071441200555326253214793800))) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 1129071441495734758279361364040)) (.fork (leaf 123709622460617) (.fork (leaf 4424137) (leaf 4473289)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506057) (leaf 4587977)) (.fork (leaf 122609439662223) (leaf 131406606491791))) (.fork (.fork (leaf 123709085573321) (leaf 132505178595529)) (.fork (leaf 114912858284177) (.fork (leaf 132506252353743) (leaf 132505178595473))))) (.fork (.fork (.fork (leaf 132505178579089) (leaf 132506252353737)) (.fork (leaf 123709085524113) (leaf 132505178546321))) (.fork (.fork (leaf 132506252353681) (leaf 141303419248849)) (.fork (leaf 133605092925651) (.fork (leaf 1153833264669805403740172337234) (leaf 4407763)))))) (.fork (.fork (.fork (.fork (leaf 134705007206597) (leaf 121510330671189)) (.fork (leaf 1158785629363652716748094996564) (leaf 1158785629363652716749034520660))) (.fork (.fork (leaf 1158778375661147563935220793428) (leaf 123709890961621)) (.fork (leaf 4473301) (.fork (leaf 135804653068487) (leaf 135804653068375))))) (.fork (.fork (.fork (leaf 1163737994057491022557568221270) (leaf 1163737994057491022557568614486)) (.fork (leaf 123710025179351) (leaf 4407767))) (.fork (.fork (leaf 123709622509781) (leaf 136903762043093)) (.fork (leaf 123709622509769) (.fork (leaf 136904298930391) (leaf 136903762043081))))))) (.fork (.fork (.fork (.fork (.fork (leaf 123709622493385) (leaf 136904298930389)) (.fork (leaf 136903762026697) (leaf 136904298930377))) (.fork (.fork (leaf 141303956119769) (leaf 122610379350171)) (.fork (leaf 138003676356763) (.fork (leaf 123709890978005) (leaf 123709890928845))))) (.fork (.fork (.fork (leaf 139103322218709) (leaf 123709890928797)) (.fork (leaf 139103322218701) (leaf 1178595087880760525202285363292))) (.fork (.fork (leaf 4424157) (leaf 4440541)) (.fork (leaf 4489693) (.fork (leaf 4587997) (leaf 140202833862875)))))) (.fork (.fork (.fork (.fork (leaf 140202833862871) (leaf 123710025162911)) (.fork (leaf 140202833862863) (leaf 140202833862815))) (.fork (.fork (leaf 141304358772959) (leaf 1188499817268446144018875940960)) (.fork (leaf 1188499817268455151218130681952) (.fork (leaf 1188499817268455153417153937504) (leaf 1188499817268455153417690808416))))) (.fork (.fork (.fork (leaf 1188490447982663666200514658400) (leaf 1188499817268455153417691201632)) (.fork (leaf 4424161) (leaf 4456929))) (.fork (.fork (leaf 4489697) (leaf 4522465)) (.fork (leaf 4538849) (.fork (leaf 4563499) (leaf 4588001))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1193447346517305449837751713954) (leaf 4407779)) (.fork (leaf 4440547) (leaf 4473315))) (.fork (.fork (leaf 4555235) (leaf 4588003)) (.fork (leaf 134705544192197) (.fork (leaf 135805726941411) (leaf 136905372803303))))) (.fork (.fork (.fork (leaf 132506789404873) (leaf 136904835915977)) (.fork (leaf 136905372803301) (leaf 132506789388489))) (.fork (.fork (leaf 136904835899593) (leaf 136905372803273)) (.fork (leaf 136905372803241) (.fork (leaf 141303956250857) (leaf 138004750229731)))))) (.fork (.fork (.fork (.fork (leaf 132507057873069) (leaf 132507057823917)) (.fork (leaf 139104396091565) (leaf 132507057627309))) (.fork (.fork (leaf 140203907735787) (leaf 132507192090799)) (.fork (leaf 140203907735783) (.fork (leaf 132507192058031) (leaf 140203907735759))))) (.fork (.fork (.fork (leaf 140203907735727) (leaf 132507191861423)) (.fork (leaf 140203773485231) (leaf 140203773452463))) (.fork (.fork (leaf 140203773255855) (leaf 141304358904047)) (.fork (leaf 132507192107241) (.fork (leaf 141303419363565) (leaf 132507192074449))))))) (.fork (.fork (.fork (.fork (.fork (leaf 132507192074417) (leaf 132507191877809)) (.fork (leaf 132506789224625) (leaf 1228113899115946189564484649072))) (.fork (.fork (leaf 1228113899115955196763739390064) (leaf 1228113899115955198962762645616)) (.fork (leaf 1228109365533442170262822191216) (.fork (leaf 1228113899115955198964373258352) (leaf 1228113899115955198964373520496))))) (.fork (.fork (.fork (leaf 4424177) (leaf 4456945)) (.fork (leaf 4489713) (leaf 4506097))) (.fork (.fork (leaf 4530727) (leaf 4555249)) (.fork (leaf 4588017) (.fork (leaf 135806129692899) (leaf 138005152948451)))))) (.fork (.fork (.fork (.fork (leaf 138005287166179) (leaf 138005018599603)) (.fork (leaf 136905641320661) (leaf 136905641320629))) (.fork (.fork (leaf 139104933028053) (leaf 139104933028021)) (.fork (leaf 136905641205973) (.fork (leaf 136905641074869) (leaf 1238016210652010589123188785268))))) (.fork (.fork (.fork (leaf 4473333) (leaf 140204444672243)) (.fork (leaf 136905775538359) (leaf 140204444672231))) (.fork (.fork (leaf 140204444672215) (leaf 140204444672183)) (.fork (leaf 136905775308983) (.fork (leaf 140204310421687) (leaf 140204310192311)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141304358969591) (leaf 136905641238745)) (.fork (leaf 136905641107641) (leaf 1247920940039696207939779362936))) (.fork (.fork (leaf 1247920940039705215139034103928) (leaf 1247918824308831417896466317432)) (.fork (leaf 1247920940039705221736103870584) (.fork (leaf 1247920940039705221737177612408) (leaf 1247920940039705221737177874552))))) (.fork (.fork (.fork (leaf 4424185) (leaf 4456953)) (.fork (leaf 4473337) (leaf 4497955))) (.fork (.fork (leaf 4522489) (leaf 4555257)) (.fork (leaf 4588025) (.fork (leaf 140204578857083) (leaf 140204578791547)))))) (.fork (.fork (.fork (.fork (leaf 140204578660475) (leaf 140204578398331)) (.fork (leaf 139105067245789) (leaf 4465183))) (.fork (.fork (leaf 140204578889951) (leaf 140204578824415)) (.fork (leaf 140204578693311) (.fork (leaf 140204310388959) (leaf 140203773386943))))) (.fork (.fork (.fork (leaf 1262776220732490710621275799678) (leaf 4407807)) (.fork (leaf 4432411) (leaf 4489727))) (.fork (.fork (leaf 4522495) (leaf 4555263)) (.fork (leaf 141304358969585) (.fork (leaf 141304358969569) (leaf 141304358904033))))))) (.fork (.fork (.fork (.fork (.fork (leaf 141303956250849) (leaf 1089541)) (.fork (leaf 1105927) (leaf 1122313))) (.fork (.fork (leaf 1155085) (leaf 1171471)) (.fork (leaf 1220629) (.fork (leaf 1237015) (leaf 1286173))))) (.fork (.fork (.fork (leaf 1302559) (leaf 1351717)) (.fork (leaf 1368103) (leaf 1384489))) (.fork (.fork (leaf 1400875) (leaf 1450033)) (.fork (leaf 1515577) (.fork (leaf 1531963) (leaf 1564735)))))) (.fork (.fork (.fork (.fork (leaf 1613893) (leaf 1630279)) (.fork (leaf 1646665) (leaf 1679437))) (.fork (.fork (leaf 1695823) (leaf 1712209)) (.fork (leaf 1728595) (.fork (leaf 1777753) (leaf 1810525))))) (.fork (.fork (.fork (leaf 1826911) (leaf 1843297)) (.fork (leaf 1876069) (leaf 1908841))) (.fork (.fork (leaf 1941613) (leaf 1957999)) (.fork (leaf 1974385) (.fork (leaf 1990771) (leaf 2007157)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2023543) (leaf 2072701)) (.fork (leaf 2089087) (leaf 2105473))) (.fork (.fork (leaf 96216998600721) (leaf 99515533533201)) (.fork (leaf 137998441078801) (.fork (leaf 98418035154991) (leaf 138000454344751))))) (.fork (.fork (.fork (leaf 138000722780211) (leaf 138000856997941)) (.fork (leaf 138000991215671) (leaf 138003004481621))) (.fork (.fork (leaf 9663807499) (leaf 9664815120)) (.fork (leaf 1204235) (.fork (leaf 10200743947) (leaf 10201686040)))))) (.fork (.fork (.fork (.fork (leaf 12080734260) (leaf 548875)) (.fork (leaf 13422362635) (leaf 13422911560))) (.fork (.fork (leaf 14227767307) (leaf 16107044875)) (.fork (leaf 16107266160) (.fork (leaf 9866182672) (leaf 83572547584016))))) (.fork (.fork (.fork (leaf 9663963152) (leaf 10939924496)) (.fork (leaf 95667175669776) (leaf 98965710602256))) (.fork (.fork (leaf 9664225296) (leaf 13087408144)) (.fork (leaf 109960827043856) (.fork (leaf 116557896908816) (leaf 117657408552976))))))) (.fork (.fork (.fork (.fork (.fork (leaf 131951059927056) (leaf 10201751576)) (.fork (leaf 1204259) (leaf 11678146606))) (.fork (.fork (leaf 12080799796) (leaf 1204291)) (.fork (leaf 13422977096) (.fork (leaf 14228283476) (leaf 14362501206))))) (.fork (.fork (.fork (leaf 16107331696) (leaf 10200834072)) (.fork (leaf 10939990040) (leaf 95667712540696))) (.fork (.fork (leaf 98966247473176) (leaf 10201096216)) (.fork (leaf 13087473688) (.fork (leaf 109961363914776) (leaf 116558433779736)))))) (.fork (.fork (.fork (.fork (leaf 117657945423896) (leaf 131951596797976)) (.fork (leaf 11678277678) (leaf 12080930868))) (.fork (.fork (leaf 548899) (leaf 13422362659)) (.fork (leaf 13423108168) (.fork (leaf 14227767331) (leaf 16107044899))))) (.fork (.fork (.fork (leaf 16107462768) (leaf 98967723868206)) (.fork (leaf 11677491246) (leaf 13087653934))) (.fork (.fork (leaf 109962840309806) (leaf 116559910174766)) (.fork (leaf 117659421818926) (.fork (leaf 131953073193006) (leaf 13087703092)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 109963242962996) (leaf 116560312827956)) (.fork (leaf 117659824472116) (leaf 131953475846196))) (.fork (.fork (leaf 13422362691) (leaf 13423370312)) (.fork (leaf 16107044931) (.fork (leaf 16107724912) (leaf 116561655005256))))) (.fork (.fork (.fork (leaf 117661166649416) (leaf 131954818023496)) (.fork (leaf 117661971955796) (leaf 131955623329876))) (.fork (.fork (leaf 131955757547606) (leaf 2236427)) (.fork (leaf 2236555) (.fork (leaf 2433035) (leaf 2433163)))))) (.fork (.fork (.fork (.fork (leaf 2465803) (leaf 2531339)) (.fork (leaf 2629643) (leaf 2629771))) (.fork (.fork (leaf 2695179) (leaf 2695307)) (.fork (leaf 2727947) (.fork (leaf 3022859) (leaf 3022987))))) (.fork (.fork (.fork (leaf 3121163) (leaf 3285003)) (.fork (leaf 3285131) (leaf 3530891))) (.fork (.fork (leaf 3596427) (leaf 3940363)) (.fork (leaf 3940491) (.fork (leaf 4071435) (leaf 4071563))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4136971) (leaf 4137099)) (.fork (leaf 18858770448) (leaf 19932512272))) (.fork (.fork (leaf 20335165456) (leaf 20737818640)) (.fork (leaf 21543125008) (.fork (leaf 22079995920) (leaf 22482649104))))) (.fork (.fork (.fork (leaf 23019520016) (leaf 24764350480)) (.fork (leaf 25569656848) (leaf 28925100048))) (.fork (.fork (leaf 30669930512) (leaf 32280543248)) (.fork (leaf 33354285072) (.fork (leaf 33891155984) (leaf 34293809168)))))) (.fork (.fork (.fork (.fork (leaf 2236563) (leaf 2433171)) (.fork (leaf 2465939) (leaf 2482323))) (.fork (.fork (leaf 2531475) (leaf 2629779)) (.fork (leaf 2695315) (.fork (leaf 2728083) (leaf 2793619))))) (.fork (.fork (.fork (leaf 2810003) (leaf 3022995)) (.fork (leaf 3121299) (leaf 3285139))) (.fork (.fork (leaf 3530899) (leaf 3580051)) (.fork (leaf 3596435) (.fork (leaf 3743891) (leaf 3842195))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 3858579) (leaf 3940499)) (.fork (leaf 4071571) (leaf 4137107))) (.fork (.fork (leaf 18321965080) (leaf 19932577816)) (.fork (leaf 20201013272) (.fork (leaf 20335231000) (leaf 20737884184))))) (.fork (.fork (.fork (leaf 21543190552) (leaf 22080061464)) (.fork (leaf 22348496920) (leaf 22482714648))) (.fork (.fork (leaf 24764416024) (leaf 25569722392)) (.fork (leaf 26911899672) (.fork (leaf 28925165592) (leaf 29327818776)))))) (.fork (.fork (.fork (.fork (leaf 30669996056) (leaf 32280608792)) (.fork (leaf 33354350616) (leaf 33891221528))) (.fork (.fork (leaf 34293874712) (leaf 2236451)) (.fork (leaf 2236579) (.fork (leaf 2433059) (leaf 2433187))))) (.fork (.fork (.fork (leaf 2465827) (leaf 2531363)) (.fork (leaf 2629667) (leaf 2629795))) (.fork (.fork (leaf 2695203) (leaf 2695331)) (.fork (leaf 2727971) (.fork (leaf 3022883) (leaf 3023011))))))) (.fork (.fork (.fork (.fork (.fork (leaf 3121187) (leaf 3285027)) (.fork (leaf 3285155) (leaf 3530915))) (.fork (.fork (leaf 3580067) (leaf 3596451)) (.fork (leaf 3940387) (.fork (leaf 3940515) (leaf 4071459))))) (.fork (.fork (.fork (leaf 4071587) (leaf 4136995)) (.fork (leaf 4137123) (leaf 18322145326))) (.fork (.fork (leaf 19932758062) (leaf 20201193518)) (.fork (leaf 20738064430) (.fork (leaf 21543370798) (leaf 22080241710)))))) (.fork (.fork (.fork (.fork (leaf 22348677166) (leaf 22482894894)) (.fork (leaf 24764596270) (leaf 25569902638))) (.fork (.fork (leaf 26912079918) (leaf 32280789038)) (.fork (leaf 33354530862) (.fork (leaf 33891401774) (leaf 18322194484))))) (.fork (.fork (.fork (leaf 19932807220) (leaf 21543419956)) (.fork (leaf 22080290868) (leaf 24764645428))) (.fork (.fork (leaf 25569951796) (leaf 26912129076)) (.fork (leaf 32280838196) (.fork (leaf 33354580020) (leaf 33891450932)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2236483) (leaf 2236611)) (.fork (leaf 2433091) (leaf 2433219))) (.fork (.fork (leaf 2531395) (leaf 2629699)) (.fork (leaf 2629827) (.fork (leaf 2695235) (leaf 2695363))))) (.fork (.fork (.fork (leaf 2728003) (leaf 2744387)) (.fork (leaf 3022915) (leaf 3023043))) (.fork (.fork (leaf 3285059) (leaf 3285187)) (.fork (leaf 3530947) (.fork (leaf 3596483) (leaf 3743939)))))) (.fork (.fork (.fork (.fork (leaf 3940419) (leaf 3940547)) (.fork (leaf 4071491) (leaf 4071619))) (.fork (.fork (leaf 4137155) (leaf 18322358344)) (.fork (leaf 18859229256) (.fork (leaf 19932971080) (leaf 20738277448))))) (.fork (.fork (.fork (leaf 21543583816) (leaf 22080454728)) (.fork (leaf 24764809288) (leaf 26912292936))) (.fork (.fork (leaf 28925558856) (leaf 29462429768)) (.fork (leaf 32281002056) (.fork (leaf 33354743880) (leaf 33891614792))))))) (.fork (.fork (.fork (.fork (.fork (leaf 18322456660) (leaf 18859327572)) (.fork (leaf 19933069396) (leaf 21543682132))) (.fork (.fork (leaf 22080553044) (leaf 22483206228)) (.fork (leaf 24764907604) (.fork (leaf 25570213972) (leaf 26912391252))))) (.fork (.fork (.fork (leaf 32281100372) (leaf 33354842196)) (.fork (leaf 18322473046) (leaf 19933085782))) (.fork (.fork (leaf 21543698518) (leaf 22080569430)) (.fork (leaf 22349004886) (.fork (leaf 22885875798) (leaf 26912407638)))))) (.fork (.fork (.fork (.fork (leaf 33354858582) (leaf 33891729494)) (.fork (leaf 18322686064) (leaf 18859556976))) (.fork (.fork (leaf 19933298800) (leaf 20201734256)) (.fork (leaf 20738605168) (.fork (leaf 21543911536) (leaf 22080782448))))) (.fork (.fork (.fork (leaf 22349217904) (leaf 22483435632)) (.fork (leaf 23020306544) (.fork (leaf 26912620656) (leaf 28925886576)))) (.fork (.fork (leaf 29462757488) (leaf 30670717040)) (.fork (leaf 32281329776) (.fork (leaf 33355071600) (leaf 33891942512))))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h sub fit,bLLLLLR h sub fit⟩,⟨bLLLLRL h sub fit,bLLLLRR h sub fit⟩⟩,⟨⟨bLLLRLL h sub fit,bLLLRLR h sub fit⟩,⟨bLLLRRL h sub fit,bLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h sub fit,bLLRLLR h sub fit⟩,⟨bLLRLRL h sub fit,bLLRLRR h sub fit⟩⟩,⟨⟨bLLRRLL h sub fit,bLLRRLR h sub fit⟩,⟨bLLRRRL h sub fit,bLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h sub fit,bLRLLLR h sub fit⟩,⟨bLRLLRL h sub fit,bLRLLRR h sub fit⟩⟩,⟨⟨bLRLRLL h sub fit,bLRLRLR h sub fit⟩,⟨bLRLRRL h sub fit,bLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h sub fit,bLRRLLR h sub fit⟩,⟨bLRRLRL h sub fit,bLRRLRR h sub fit⟩⟩,⟨⟨bLRRRLL h sub fit,bLRRRLR h sub fit⟩,⟨bLRRRRL h sub fit,bLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h sub fit,bRLLLLR h sub fit⟩,⟨bRLLLRL h sub fit,bRLLLRR h sub fit⟩⟩,⟨⟨bRLLRLL h sub fit,bRLLRLR h sub fit⟩,⟨bRLLRRL h sub fit,bRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h sub fit,bRLRLLR h sub fit⟩,⟨bRLRLRL h sub fit,bRLRLRR h sub fit⟩⟩,⟨⟨bRLRRLL h sub fit,bRLRRLR h sub fit⟩,⟨bRLRRRL h sub fit,bRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h sub fit,bRRLLLR h sub fit⟩,⟨bRRLLRL h sub fit,bRRLLRR h sub fit⟩⟩,⟨⟨bRRLRLL h sub fit,bRRLRLR h sub fit⟩,⟨bRRLRRL h sub fit,bRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h sub fit,bRRRLLR h sub fit⟩,⟨bRRRLRL h sub fit,bRRRLRR h sub fit⟩⟩,⟨⟨bRRRRLL h sub fit,bRRRRLR h sub fit⟩,⟨bRRRRRL h sub fit,bRRRRRR h sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [43893531317140859200334999466348545,29856974738307892275596510602104835,329669314667782341886561420658827857924,19959713518988996835090832587165707,2416681423240792168138723168271,20690524044323148489539790337413141,26611551472501694385986224773140507,20771693305280312827445610525757469,2535586541190792238241093783582,186104251986539797038821883895200616480,43974660955555465882030788471492641,4476666847251496850742612987938,204715715923834479875035254791665913893,26611551468874179003327384360587302,180786690887054981592196098807461842983,22717804197570936019325552790081580,2228539930171862519384753442865,2795589178279578608743152335584827031729545696354209435701,43567507215594198805125342282715191,42512821916204311943080085215842366,38944762048520955777485351886524481,180786690887057399296261342489443831875,180786690887057399296261375476134842445,32886730854116157514563312765433374896712696565841,4496476306026850073976747790418,29856974738307891843248747082846294,311059879278437808195661973974506147928,180786690887054981592196065821307703385,22068687851214777970012097658523749,180781498580256658232740009300354928752,43567269502090665129625028923592818,1481004571746774251303190768474697601945716,186104251986542214742670987781759832182,196739373710084838569004015051107209335,4753999269073820604872522731640,22717804196366732980586532435136634,139864739963,145237708924,143085244541,110339657855,3644650234838908665822849798272,24989711405599679413259709092335746,147387617411,29856974738307892383682901658996868,2951377208353343733151826251910,129667010696,139865002121,3347527697054309484932488564874,146311647371,3644632100508856551023087980684,42918648374063510722972253082226830,159516447083345077272912675471578501263,101030090274871637800221066389944144016,3288099320137791868688260272273,24177731657999892822884622046400658,3288099321908733349556975440019,217629079942496937877180564,1393966071032206892330924618769496099524758,2341300881777161219535163002824500014649495,70159795450151237697604468861385340754863166623905,2700651025758472944737219356782598322393256,789930173649967159846743261843397559707765810672137657591438971127,15482488215697506405073217675813865140391713436931210936936144729897484310500328378694,26611640623527778859129845882032455,220668398984603230484223859161219600714,289791906223162394432705172794662064459,20202993461656632660168403024515410,196739374274607258476056057037340283219,212692057483891333409445140783845380436,212692057483891333409445134186775613781,24015492156778941549673108508283223,212692056859963508390201584337504178520,1045445139580978672961499611927830439170398,19229546761166655046053559698624881,6106135774058810131713127474749464439415377511613019361685,24015492156778941693797094019338646,7761601342347372803214149535614483935052206494,180786690887016294932716542378822078879,196739374185455023761037313553412002209,24016036828635119678110564402598307,14929606600550300934881348075032997,51227256344410725109879253536087219566170922898283665097527741,3033309972487199328255975770438584012224501047706673687014743636742613,163012483371708531141260716982970124721011335338476981223999124298452176877033075313863753478281612223151101099867978162320324241209331651071]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 11870056939456514750363552386282614569990119376503804559176576020847411042190746493782318788744841768861666241177067821898640899283286395019267003011450556175571666877550425942789869859502027537276441219426331970689331355878773808585556998740186634655724262972311160763975937684182723892631163713202156395272155546201092366978505258040821152811219021775776615540541368949858273868187645046352292946911091577327570418887327907933041794746681859943185797502150783064149450113054635692887527425379420358146852642140441142635624786966869978293234762907093936187708102871598400992021146269244300788954430937508321167085026687163304716254059395455721109865998231701731216875374207750373270801341735739105437662438059845645177698328097177476155031958222085347925359106433608872634505052280747433664687795959154976858641856577275778071445045559537481739680758144828818420570219592283946647123813765913050924677408464746268699496907213583282777788341840614257137720368243378980881096716208982327024910410551417468313911509595718483070239082703419297248631866247077273729065347899818755801194433780247715896802724650378850264561516827588503733508884410187556771135057721455590301382841959831391215424568621630571181574192069956606928017760892613546705372405157724150400781410806165891914041319110201943054405810356199892351224203369876043582448249656678609970214439668821687221889536770638761215505503863388945672420642455897315749914967254929302742147117167787896931980348007072120455707552711552202086289796110242890580916326094307465105289145486473015852996550679037622501428591345643846976833261478134132634353612282766294203816980746663602237306964397342269968752343037962450710045420910572339380031989648091441250725801941675352511045202533491559633296686753253173855986072213888855499096915500402670413153743573658696400675254458434869266826984981957835569176247737537696196110497383034376657652268891725109196079341393352400226875248816563980794794459528707024455227652063405816842200576848177291505979711770781318056289625930446471409410235140837698243572752061220129636905480646632601850242838305505565339027471315547120330427121253193822532511111474933945532089501226986371989471461972869632576374348934405540072670157765173941342969681462374788304185221802982015935284285987448786150953489556075909136991803094650647900165915048127131285097289503450554387565960086989820052730222612247400421167530833474289087252124784714480573981916205497972964358095488190873751563726743664547754317974123393198508643365259564036436649773016279621440144831376152084198223492480380716105873509887310671183496694000194062722790550712249394749957718210909991740082471233355503528563810658081655410083394602978787081126160072822364498486567570996662166923345317959006260318405651936640721655003042015806375447444180900740840265423661245813591756132004289728893153998111829697192696042100740670785831196132273706678585161478671896270323658787221382103457780063949149978856875784371774080640106422074594708682892359835494299611823753059634977096007669635295947802722700930215191043722989755955238929517232602366260379009853992230060054)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [1889952173000470080463056223395524994482107544851669366511428625845630295294972478,25963385847162776283964542435725896,26936109646286007343011323707790171,2341300876828104719811334990829858818790236,43162096766047774152942870219264861,220668398865760987745790957904384791502,43242750948432238402841872903017424,180786690857339584946068513693184037841,69726994941170833008738841242737021468074544354156727099742873075463381477607278987012165712713192402,22433889053163522397139,69726994941170833008738841242737021468074544354168700452040625316979676675754983962788028304452588535,270794969627709497491900485630059561718193209284447957966812505016224526558777063958102068452134551368695843458258755399505253375]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 1404296825583697912206988353588896290612950797513881962150723899388288057981856826914663880048793573550251212654921405154162998278638833665786204846701471174214834040439368397675268347339893231607114349079137865095707976122361523231310754311307852898011200412502034407734119591442467792500284162332307668070098589403798231138822380052930575418236893531356960748129060282994113985762757353944464856816813744834908262995515774428207215972627086699485501006307164513423149194454634438771493628123264678361394506431072813253111286896584956758754677076816114265472855086887324639311120956803716747045181350123567770226406405233546599771409556393851529104689151832030695497078984964352722248394637451451488053813873766875065117541730639359536407794426449258064548646684779151049851326110573597098150992448235579627328891850268102993077481505560354501802283637923905686212398142522474980529857913011341117846642476786757781595928498365477956710700945526822450132678013685811121767328779818544783709787142187017091609383437147565324634088210023724376004243727075944959077466116452348573913913847501171339029212408233718280188524205572766799367054862064398716402711345072337367936913494963316763494758002842407961613030477330987936540448062598826694291120368299996359370962075504382907953392019829980559804317597936566060285788160789490774161388359185177204621052508417959493211883072069869661031471299115789844440509972120456596222289072315482886242388043443727109386724259910353284999351949005032164460238424056690994788720066430593167587537653239756080667182072391139039346911824497209479826951724997703869859274942454105294688627692666318777866135448367675917511166792564744079139004595272915598137480727193709166441737752661362461115635307745315756009756082283475256900002466407727791523030904917232802887954253804366967461649473635349626721379194573609310211078615458848475579221713695595229871759448146913089336962821527806601061971406721096327950187320571964828333125616045498273361819749013806954109217839775851376341570499460691474501556581991211152445444532585979714506790739986626717617699610490513295867680537222009550066052757741385971172925374317457784449657926202786397485188127179266574174597714637758416055784901848844916435686285638000402197204118505745751214369073462095646494775617013577531613842223187156465943551007494768326380390378636734169440324612310677663215655072231386228218237545513381992183363585092441492243779756805928594059452235540830082902245697207522009413546801225679924297957560084280275352848867280318458328540358317411519945207980865807271928616665665021790816156482668357606416138194939719514326117341109126913456463692554964894123083231633314893162719996199085890862764655961872015644726635218220342965615620776864979496196482866636362101323766660128081973890019576809999849149461963909325153023716073998387268)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [33207904783999414309899,285804709538530755002259443106014761996,204715715329584574506237204186199102485,2911758290802637286683556647962,2341300877963929563555027474510490168103963,22717804197572706780649241734026268,1414231471828746273086999965950646787480546634448416265316630773456139808138509316813868952780384394229377583189382715027862379926560,38944752137747086612768778280244258,334986145461866096401557601740264313892,172635677713449069317580377960171143538118895135861485499425421928611294825047220671820434282654587128139072133553203046462362662,180786691213871151963536491380830639144,34888101785837554388561591848637481,41657524977320113908159717963498964063937754141749,32453915510862602248077773164221495,42594189297145527381072347183256635,390026365525899742774819871393052573043983938822874510915921515588,15543241092694035709114597247429460818355630870496370802917882822263593136942226347092,35374632025900666463176820036080726,60728596319620867661825046391863262113479987392699181918569620646254563356649384856139125794168557280283949372509,159519692466975041696094689461447201889,4912455596463820795857493038178,29856974723800339286011030179058790,212692057454238801643915383324452230249,2177964678688214697677821434996383518561386,1508725689655709113839715823289162686991541515308504180,44542568424457712653901311507502199,19310735824332138836455026089268348,914780032049367663205597321200357838722176,957920064979232636976704988630423006101575012922627203,41945152189828673927506035142104203,334986226591504507170974256626002564242,204715715923870748239973569215937516694,32453915510860388548708134814192791,30830530399281991810323858977592474,4912454387537965143628763894941,200727545010068633427437175704557556895,676029001627746631815709434142066837342047031360593188004006727365273175628265699591525068117742928693525530309399713,26611551472501694331934218119287974,291121621541477460303176515840265360553,24502874109260193320881697697502380,1644360053834124834132871930343378427253934,40242836263157024156072184019195062,26936099741556029352577140663915706,10750184341129333779722616180284837265597535421,1481004570367263352856031381048371540399294,180786690887057403723516010550748517571,32453915510862602248077773164025030,212692057483966287548185071534948652232,42837340469862738669863241236419790,5268800961895575607762986800337,43486615319706200879726026239841490,674797688934109304341126709278900267566312234269413908009564270964465206244115050076425756845171112024794564382528728,679722939708658614242661589291418219291947201678222088843057807639995921465552201402852540127031726479895392881317081,45110475893359959425771834543510748,45434994447018386152554990564087005,138791064798,138792375519,138791195872,138790802658,138791589091,138792113380,138792637669,138793161958,41944676733798531495709248820712679,41944914447302065171209562179835112,139867362537,139863954667,139865789676,139866051821,42269195287456958222492404841288942,145238496495,145239020784,145240331505,145236661490,145236923635,145237841140,145237972213,145238889718,666178500078648012012639674117030933890777096542976826337019654014211745185391396938671501554021699783323873311823095,666178500078648012013440669256993852046451041303999591550950581782286454606600035255178886101915036728368114509649144,146312959225,671103750853197321914174554129548885616412063951785007170513190689742460406828548265098284835882314238424701810611450,44218049870799285927118155486926075,44217673442718436314202398311978236,140937827582,140938351871,140939400448,140939924737,140940449026,42593713841115384949275560861865219,142011307268,142012093701,142013142278,142014190855,142014453000,42918232394773811676058716882441481,5239090400952726481165407819018,143085311243,143086884108,143085049101,143086753040,143087015185,143087277330,43242988661935772078342186262140179,144159053076,144159970581,144159905046,144158790935,147385390361,147386438938,147386045723,147385914652,147387487517,147383948574,147384341791,147384407328,148457952545,148461098274,148459787555,148458935588,680954252402295941717244314154584789067681998769401368837500264040803890849702850917951851399603543148626358808188197,149531694374,149534315815,685879503176845251619580189307065658948990910939232314884924728484409315492348640560886019229357494548771428504802601,150606615850,150605436203,150606681389,690804753951394561520314074179620692518951933587017730504487337391865321292577153570805417963324772058828015805764910,690804753951394561521115069319583610674625878348040495718418265159940030713785791887312802511218109003872257003590959,42269848960903835281478738002482480,42594367514562262008261894023058737,43243404621879115461828206064211250,43567923175537542188611362084787507,41945350216704183943947613135672628,43243424431337890851080237217977653,42837994143311386508185462827783478,42838013952770161861408697499456823,42513000181990477314493308056507704,8762595218031459531729805416699193,8762595218031459531729811590747450,42269611266746657269405941041075515,115651598228505712549790953035593553212,45515668438861625791706024665814333,40242836246231619887554211526120767,61029209770215918315003048052157635197329369397596182074489108598428220050639067924346466767957174319480016311616,4378034518912646977909480871610973555519437105956831331344704707507944363361926114468103414798762091393463929693311964481,26936753373896771997326899487872322,4700815753673510551616470768217289837330587293212973781507518480407383482503716690501503038538160525237080340927730521411,36672854840490146402280107889759556,2931508511770125558515583161669,2931578632419250345192301827398,2931520601028285667213412930887,32291636424574613711617968346076488,3763492480381300689683561190730,3466384448821147227396076672331,3644650234838872628229737813324,3624840776211147409582806472013,4753961791930654664802058638670,4753999269073784576075503768911,4516285764802221305012859180368,4516285765982939033117443495249,4516285765982939033116906624338,4912455596463784758257938601299,3941850147122770305940413683028,3307908780684068547398021354837,3307889435804919377075756275030,3307908778618033211142551573847,3307908780684086572792720856408,2753282622960706511864854680921,2733473164185317259833700914522,4952064842608042356492755146075,2931567749578026538715247285596,2931509719957967308410813945181,3248480404358026903089242707294,3248480404358026903088705836383,3882421773158038008253802222944,3882421773158038008253802288481,5051104882929962842485103203682,4516285765982939033117445461347,4516266421989107470946063881572,215350837716757361801984392577199215973,3565412400770423373424914339174,3288099321908733349558586053991,3288099321908679299764377228648,4753999269073820613670764811625,4753999269073820613670763238762,4753999269073820613668615755115,4912455596463820795851050587500,4912437462133768681051288769901,3882421773158037992859834127726,4714380351523042100809141458287,3406956073380423191238183490928,3644650234838908665829292250481,3307908780684086572791647114610,3307908780684086572792722691443,3149471793893482829642153792884,2674006099871630507778622297461,2931567749577900431328611145078,2931567749578026538715785074039,2931567749578026538715784156536,2931567748397308810611199841657,3248480404358026903089244673402,3248461060364195340917863093627,3248480403177309174984658392444,3248480404357900795702069695869,4496476307207549781085215987070,4476666848432160529054062220671,24014927634359034497631122274653568,24015492156778941549673108507727233,26936159182022499016046890506032514,4753998063689829875798022034819,29856974740725743464459209144702340,40242836246231324739633639013782917,314022468434721425386710700814732192452198840346062970138813397266941082711709650435009659546635534010381029982967174,2931530272877618485211369182599,24015403004544226530929624579446152,24015492193046716318264766279849353,26936277996459205673996728802874762,26936278003712760627722096963097995,40891863459700451058748290502497676,170161873905298692911489821609418298765,172635677713449067513899674389046705124027240952030622434847583944226933605281301570749752726422733139319847135466420345203955086,4549711394572603867728902718383357571207632272,26611551472501989533895802172478865,26611551472501989515868194491078034,35374939035030261663501614721930644,3211666669366701461346791100682493295813825942,354244615838900883189965544579389298072,24015403025096113002293316307948954,285803330275256584802972368094839117211,1481023850745019859579198114395175669470621,29856974740727514964384231824332193,10055269136043031578365846393591809650463345136888630051169295938499644181684674680930821149310498845709407651,372203474579307724337596985681841821093,40242836263157024156074383848740262,329669314667782341296265539930570528167,1742373338559495459771904199387447418688936,2874788520043643710325391624171279861749161,5516526806482755459275999810986,212692057483963869696599885472127686059,212692057483963869696599885471321462188,329669314667782341296265610299314705837,5538029581334500407836205595662263160942507400231865911832478494157579936276958831029729234706554837644120491083075524014,32453915510862602248082166647133615,38944762048520955687397962955101616,5659072544369824247976326806849904342551712359270735763996415651495422793558998262027993860641561298492678452269298062770,265862475864986437616253218924920280500,712440403252966455397998297409037011897371061100746172,212692057483963869696491781488079017405,175397146440018657051985400766827420561547909273027,829430722490879618731146630074117024735892011835123750618359797189,1355834505569181663658741819946406215292359,50021464261098907118058952196761480891833868004144344929670613,3644650234838800511252675728856,41378651200962255605644567039120857,41378641290188386404914592797890010,30830530399283615249887734573471195,1355834505569657065274824571666120959071710,766340951198792179646674693281892823566601570704692707,38944762048524497642419495325668837,1388501613280369568504978614305522044048873,334986226650931676194563843172215821805,41378651200962698327502338215843311,26611551471292768566375994720818672,26611383109028836191610010159289842,334986226650931676194744017943636219380,38944762048524497642430492320994806,5659072544369824247974412895679452713540227886030109817424445033448607610053930971032192534438271067706767468326130128376,6277847115846370821451187642460635716393163313187046299133,3644650234838314113696827479551]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 2005259517806105137145671211907080709237691917063243483159929553803816295328452412672821624196754842311042844072098862612465464965442792301964730096463099730738719579705194722124126482314315271650156474401849147659458443966034095329699825391553242013953569684411127647851663645571560507946442500251226995726513739516592252188123945846247336885381861812027163145660336233860883629286811810435799127403405887096580030464691318534029255936038786310176653107261489942885076632992217624266039562618843122415702855015037073802487665832486424532971204694250586334945486146206092597096725896670572541430702496655506125308292368891862530305353740368674471770105923447636501153412395918079124491457227273057211374750231352748294126887679852892631506946804053952939073038728000950039022439223999379654933238905977682409666476813510465494629816032672763908570292870159197315600193014471982579363247047331537108126182972574506810563453924251887527523677387160020551088174692466606614868509337324538066324759432543203620830352391503445786436088989582796870102017983023705131946039571524473805763070330499626031798253453703433367499432862429140786070311046276924378918903843434286319200078989318704752410945340676947441827727530589673373878900556893650787566839849730971131797143036171388636862650801829947374200723271712523262876289497102999891998228500929005495578934135745848120907550613001854753136799117726271075445503301760958739188080022024749386284144354328492753810339597034149955068647715574994971835972601424103646224796142626203377369917763747794099118131738004677307071000448994212979969321768175467844957225488630959749549431380980850208389448521176204097575441014839460029460888545546297512506358814565381036843557624106420413464138241555964311939511699437822233804594789686271616339304760280402646478430309174839711465915093797245526211195969139273585575936996365015331803271013092765025432775783605361905253568728954327999303487669757461100368463183986145439224080600630181656308708930426449576557119973384903802957523664929592786384093374420558595511982501963415016108554984827888281506700975006001051964634239152208874569818303735411917716072152305653776003315085488804658266733001757050748870136054055859853372535487480216601251850588835941174627550058543923022871144489144856186919087972684477309869381018105468433242644851065431166412975182704463163676533002733090605282938179419563871810682188847814560465993269136197749411762327820542050168009592427639944051045545018501401163153322555423040833977789904232467281398811435133589496347151662431099187981526179891947043209877623056430653946445895238927475076890415234459317001211904578226679118675529291512622964832211557454788382129436203308069366827854057869020004614033024785256615788607812506274625195979446483859049411383868554770341246062986801597153011606022470458258491515525477036802888364896056675072903949820397153438573977235470079042110616887106865348420388873027876516799801073372301542393467842488741918212843922500962610638506994633650324025741858858819094487087683671535685717495424991306727990162557624606045887268739915289574826040592293895948279590895488476654697463772361730044471878325172443320655943391966628245885551782057734055744114906816083311969139779499970881151634626485896748907539966568554981785327771826062903857490179924461986926267106112423318869639910582949245747655621525503375032526561242407100856045644356527645734594223351465136867437827416498641188003724876214785462897916500271362088664095469224518401923144392999938166757679215632013794150499688901005603529944339413125257642611830414645338553516441961378664293240487818989434181628135778903971924961442608790593802957150943661887191386483601657752591679171252030277711531969423013005948769612972270789852077705615379551448398008205627984694667400336328468345103639576748259863912578645855784485269792643766783806741745279981769722514200380510899871535322949868393333236008617282921769463685740194052660947386031723513450219769154871102253629618317430186627054514748822136130872941147305629605550211194897303389753078221816670442083437085489425643364864353154183476701156108068719312)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [24942182574789727328583298230879702008954625389640576890383248798534412220260281017894096739048441150125298268261976939358075962664261120,1045467074033716370395754619240544956323357,26286993318060046824709804441835079,204715715834672574343773432228915320394,766340951198813989620279044680796958845116478222767691,230707273547702895328418272454236918114512073400364201598344115715177448019542,38944752137747086612753374111110743,334986226650931677965469251263178479192,204715715923870747649659740058528388697,90987041417362385198030670414071333863177434437211,3288099320875715681430851163740,5578377235679608354547665421554358592467424580004196582648486928556712371865904683700016117148266760474395494201981769310,172635677713455226933562632818764799791700534046021467762897616637311341916098712373170564731542767551429106473043177970956605024,334986145461851586930250754379193521762,419653683752832088400871435182126030313794787482934052418224920166,24014927625896553688260121381279338,265862475855098635551324661907001448043,2384862337841862140300303956764093941651052,751327671079381300143742187551609514912241527158019693,1481023850745019875295676635358312045745774,180786690887019922300633359198328100464,5268825141150053860269454464625,957917872726526151593719225228766893514713917566522996,341258444614200906683808091031364788934652587824748150,334986226650931676047007904981048891000,24015403004543931401038843735185017,914780032049367674085929697732020411078267,29856826164950110498593756398720636,45367538330292227341007634708118326639704365276382856215400401924845981134641148096171336293048274071777329899182362982454909,29856974723799896564157659196331647,329669314608361220295993045049566205569,2931567749430542671314674816642,127330231023949704645568399964788868432098433376603503854426947260852229385204017062778514,51428123614920933093721679138326802435393016487147196809352854,107672989922924603427946649144337168615704443799778809363175065,70000534789118536647824714542928164581358072686080227229753310883731090886300392055317536824182806215,334986226591506925170187436274468263632,2931567750906282192812317611729,3248480404210543035688134416114,3557364593711310134348818411233646576962646073796792839102951779334755783874647901,291384330431801867641821084,22068687851214777970012093631698845,571203542558079628563707176672442229203716480320128432212123790950274493344509064845035665037030529800160,1480962036369759683704171710419881752565732,1158556655884480333122042745696281820349930212425249978778973591944785736763312754966773075971621583626981360538872477082819457956939862951598079]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 5475063037462857363231445641343161904924463137582947576924258248925021688644396390838265201648411090592517566656150599162023247379880247118252923318781113788175651259551410427255365858783118192014088774787274959645243257455298964632180164080589375675565194498958227618236342747721011090168802911176973293209337945859340333802927950020351689253148273708762363058591069541540456152654434158350463844599668148020257673554431600071474740027831398939269095712248301836893345304525969192368995915164194310356031915383734544499266559352258400558386484528683372897728143866250647205713492601521189324866025670564490476527507762528279813365332089730319942162536533542629662489502282104450389428955981613337735776008186241411304093813767424101902572355495066903176156368409235458613971710886676083702653286107980867856948995340985602721721436250066085141194713496885917617273949114447915888845490323405529862614276998221680523073660534974878797648250892910770138477846909341746043436108014428685182882119678377800847105412652734443522127329319840687443656602071962663866176872043291642897589450799210614810333340213488547366786695702139531514799954482248125064529497769694938086824671436862592195897322234211606024184120438027377586777479275908969605486408714563151323862569908748541314447219471090419838304226908199249542922996133029329575352105641483990659422651369897661375750404456713035683245505678143525945454933803357857416185787617016445814310802089638823426157937930441999708902708811620151773553943973410194993836579581342874060562797015049096128753354260495972943481438688245852569254121342732593720402692670494068387952573137345527528636628440000155069838594035215118590432081251168166873334482292010130385483323738241002857684578182648747540343208733526460614092130777217468686565524866322332745001117683230901541636604835571375769054921441800035555043736244017303246731856098603980483026947790309429321736467351992534651866864113402494424106347572373417084116128157390292161347641988185418510517399785874261726320643650168007831091259241763076237166997538037212901979507377448584006785588644435342547493347865543659078549786773055080050235939358823705203193448893092927533254734558946673839375134460504180402590719156171221733160480744571172767995247803155176089700003310747592149551295102338386310639175828056425765004474784574998784625604483874363404846142954827607027997484539156201534317475713526485080104549534524310350657476526224394912922197384706807382374885647540647668860895929828700629965701164323599154722870497101444132062405458029506800971285875236922136097965805711904150846536315643960162455160273385561566572449122757668010094903668041881834412374494220504172268981583532165659094737852922852074675302289233908599992193098462585126016133844035908115669155345162480675416931832038384504345579420636891703042057204712276282072338147022934810828910067223248781092123143940906996872434918686324307559688912867370244035189136363563366119599267737451124042)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [334986226591506926498353009581555980305,200727545010072261828227523482348886058,334986226650931673833344533357150345274,334986226591469448026535107444248156252,348928272010818129802198241841128773828,25800472935574820990574969593108747,69726994941171829658655661214897733057094296914066204407971265208468384165186014731835469543059331393,40242836263157024156074383580240194,334986226591503298392206174830169168197,3049094187148236516265884678856758157973830,26611393006504373730557868005103943,3248480404358008888690196355401,397739251164516792961964364,446096283949101959950211407,353583896776798888393265819896591227217,1030085803425866628615685380436,666200444933937892474274510473254680928855583906550121487289985882376197947860444967188985815396729953552472226240853,11585384217219684563760074393597722688971279561619480392543213838616156764993969148521393482641570336618175621667867054571175210226129238,41378651200962698327495732555651416,137187072345,50420746497902202079889737350110888934293412654479100730480986,354245183993966258135752028319805184348,2814898825899734948486219871193763530479965,34888101785837554388561591849425246,289791500574969112473386972039515609439,343615741612568149783125404800753408353,289791500535351403996074101564446775651,180786690877151461277913056608269048165,269408099157023010857464874322448136472502234062625127,362234832558000212017263669949102102889,212692056859965925798992848436161452397,285803329829580036330057194135986018671,36997502145959058812132676432304496,269415772397458143863466829732639541073837354066745714,24015403000916416018380015402785140,121319087369427989526499044688662689905019254315382,186104251986539796595883853344057596280,29856945013239396436858044321012089,200727545634048443732645679314963470715,993845963730354090201080174089524756296421469681981821,2824649826625990995847872947949664302633412261102755954176388190234645194569074532734922309033626242354351612779330378114,24015403000916416018380011912567171,26611551471292030570492455897831813,25963385847163809301628271050365319,31804799165710647363615147497200009,29856945013238510993142506262534538,329669314667782341296247521126498343309,24014917728420868575359661779753358,27098388731365660535821866189134223,2901971893925831704530549098773975979366800,1644360053833817841928238240636792017688977,2824649826625990995847872947949664302633412261102755954176388190234648187724427786424098790180163645302011896926197356946,24016086405474498940258565040118164,24015403015424706445376282910923157,344805887039305541485336053216511755692555207654145013937547386503252952603079563771580531194596139512092979754015126,29856974738307892383735682780535192,30830530399283615249872344632400281,24014927634359181999515119844039067,212692057483891332376283350875260328349,42090562382727727232096686183656220177313868121843873771673264954010370190805610811960514061840313028339453499809,3644650234838872628229469378981,24014927625896258540359344638302631,29856974738307892383735677411695016,40242836263157024156127160138373546,24015095995414188626730668753361323,24015016763624011405781651561879981,252563705030939839788697532302248221102,212692057929549747847329938333034879408,186104251956814728986137381747525163441,40242836263157024156133766066608562,26611551472501694331934220267067827,3288119872614595078127415237048,350936555684355638941192705867319155130,24989711416483701102559725712349628,24015403004542750683297541253536190,354245183993957794326849152608494524864,180789044280397931634582743388680100290,289791906767859638938543304787067804100,24014897915335315691232747059419590,24014917721167018437698118224189895,57868744179562830861597193530148325863003932300853175597429772981887113673,27098200556015585089220392424806859,212692057483949362586764518720271718860,348267877318712142683245419468543039950,21073691127130765061611495986472991927821344987637198950991786523682719042301493050814288795459322368663957106497265216887247,1742373334908632020553660800057733929146832,690804753951394561521115069322070226871507959336112927996765203067631496131497250722970205821972104418024383313975762,346274602856122751956330644648507906515,180781498580257865239828013289903987156,359053624936848659371366871,2703702151933648721566110947801,24015403004542750683273349849848282,26611551472500956462171267321207259,965399710873574785583266361766242220891897281241238322236452706114134962615663373097374271067983395789279,7908554431476324643498118035589056273546422546029778802571948901113868348186083203199182234351032431527696868,334986226650931677965757552016664304101,2945645024209743396757208639063229174192614,2931567749135250637747737106920,204715715834672573900997489475398572521,37971087502988172222401559665482218,40242836255903469238423998906767853,2814859607994071457883925199271443317234158,22068687851210498055109441380162031,334986226591490000208712833665045633520,36997412994932974555168432090946033,1641610017960585064079026776483058785534901829127769689840277925190958390659761158075187617469371166395664290442637458024176082328051,329669314608361220295884897078341966324,334986226591504509679947687204558215669,200391847895579231454959323301154636906115945938448448466830801414908899790868568868208558216561847179830656279447398636775905784,1335389331660003344055288779934332453987904344959451271783072925026113963064858609238917634135342879050295284855454982859914052893692933733194236,21073691127130013124255331346319177871585356561527175590191355461941764356113440133148163174612150041420879777278615764441597,2901971892952276043554826052449351789287934,2901971893439053865579837921443282954590719]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 45982864091315477569179595259514379137767769728319756416329897218280090266446482762464736068862553513806584221717874701635933240644666873573280649098164018133576709956836551320435182901099787657339948672279502678331728105686068584688278871926382807480430474899587004172966721355202210825653125832592571001231905341465296388075136299784695933291170423882842305566246596801859776304381267511853627527646836028665949858283859420311767245843062955494365049596254639136508203920343214666061843543489381214748501881551259033452603017122111902813469338547253185097137163118399897625378416405116568864691253446605725401957177827869437160267669744391632670728465834263992130738450699435613653924735420771659338137187165802076250263280291077144172630757049193284347634144140516693054192326116785246110944808152248706094624087752107118406186076114560049558220696308074676264939587185461805355273928689627061977481338416669481436411075968830647267022301808596105044984280109269850772394442957204460318774200325975356122209048744731688386582119956064869502369883511442846978256241850890071039987539423440213193642222489471219883703973551414041255115771496304085797733045622380158628576511690653434927545648886498512217647676188099815326253393354797939650734467431291227698355677968776501629252785703558375278193399103443249292318391486039402379480024991941242121781187667901482941047073023264180692247831923209203456680238644423533458060701501977216136924657879425756526650135610526063057682298807531590483562106201648582030715428995719157312814538274185040688213258703837248005449473483543662067441045720765166159792349817245591244809509719943150597511088410410484484945029621002824355567476932119901388949423745773337604617079367622690800121288560503254298426853558605321811959651260896303808116049130227908542633335370962085654567197582320666015982515499506896932492129489045476112580813824953560983574909635932114140105357165090780183778559081870555769003733737114475967974850711604180214569346182504766983937180160007432521188723754664960152121914747808833188336940823290478329796748144406437785502822737742050969352748454818459817160662665846170995192065191168370999909456028168324421736913499156549789830199560360748262502925596167700712068911665521711942602702848844448561434677629493613026410287535279249120955284772964278506830218958521753669784275151600772987478832803785013503727971958508133784524122400101778742317222178556646312439286366201724323369916477339138196715306216772837506980848231007212415808770361141440062435508615600967558348441832633236711253672005857888679816488348598664253387889556534758869547838425715129657335115055909867401836624275008438381107375214876452023666151254579463940918544327808162025178088123324746024846796943011694582717807763419835207908279547523240939207984638353557837999752343542190475113753294075427234810297131472903545897228564532453552436788201257924526548456159487423921469268869046280104050620090819378540823434411049498546870426224017054040018645812036703494257878152865116875667810210978720872308990495234790667779434597722911486265761109341591858666170152892360421533961500450951478395364508061779867967299834487706828722880345534524918322904245774677822265791434653494477826299549105)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [40242836246230734389795478748699136,334986226591490001536878406972133349889,24015403025095670316473141196265987,24014927624687332720740317417150981,24015403025097441311990608369850890,40242836246231324739686415571917324,2896650335486922270927977336381814061734413,3644646608061341673967591004687,329669233478722800228498581110063012369,5051103672675887553964964518420,40242826342710420034693485685021206,65041908008317137881781279712488734027491754711581,1862167348761152628301430196632405077039646,30830530399281401352353118770600480,4912447133983083493446827645474,22124517209599111930889837118966118070140541479,265862475835275876673440246468148992554,26611551471292030678585444024490539,354244615838900884223001227105633671726,4753998060147964961446329063989,38944752108732128964152934479206966,38944752137747086234360845190076984,5620277838513471104152997434859958932336876094,3248491284542811467755845098048,334986145461851586929980538401551292994,829430722490882611887124342746459633731324248616651903312349502019,829430722490879618731146630074117024725988491520840708419166804549,35537218121317955232211248051067463,12163171762661072547793770085909063407722688868319363504712,334986145461851586929980536201991166537,3383679019506195164679838232448158383390542095068301686511282872752716,4753999269073820598275452967502,334986226591506929155026502343768939087,212692056859963508242483509958655384146,42269383506330724808859309045881429,180786690887054981149402183444394678870,42269383506330724898931301593291351,200727545010051708318298544116743772762,83125069013446640569447553076059618724669233101166410796144261345278653446459937756548437371151174022128983972445,22068687892318255800852101250423400,54455112777958980426345,27422946905149826026989546490665578,23853123972658047252902510973786733,21905457970150020451226353882208878,36835133924361464179372770690439792,36835133924360283479665662222244465,3288105366537777359709937375858,25963385919706884966298264565881459,3644646608061449760358647896696,25963385923326578659207678086093433,3644646608061449813135206029946,2824649826625990995847872947949664302633412261102755954176388190234648187724427786424098790180163645301975868129178393211,2824649826625990995847872947949664302633412261102755954176388190234648187724427786424098790180157599935008032034922797692,2824649826625990995847872947949664302633412261102755954176388190234621248594962417663322350604440582527516091427258997373,2824649826625990995847872947949664302633412261102755954176388190234648187724427786422104948186486271492656186335776840318,2824649826625990995847872947949664302633412261102755954176388190234645196761416257052267595048178848637888385884685965951,5199430377267353556949168986752,5229169955971864506967905409665,5556111869978225804651614345858,5229172374118651645804191095427,5278660957928441062175480715908,5120204632899912386988392815238,5159816296010221388152397011591,5318272621038750063339484912264,5278658539781617894542712937097,4753998063689829893392087128714,40891863459698680045194426265115275,5051103673118555368540612795020,4753998063689829904389082454669,24502874146737336648951355551455887,2931508511032147689380639906448,212692057483963869696491796881779104401,4912447133983047440458673822354,24015403025097441167866622859057811,197398795728060430382278419822793562772,172635677713455227234377929211894527935181803888307562025128018780730048571039513742442378262877724404395833491350753766126230165,35374988619123491063346348387080854,14274088631969260427988175005441735774836398744,41657524977319446616675792362226858838780171885209,24461895495065824152216714270160478137953606681939507869486181813343371556502510848169990016670147360819171909096835163200154,116933334073092181426079129646202085038728600099483,957909103716947191410707977176834039758159244750789276,181245383025747839290583665398798318501103398197917,379773929746248501161474026822939942950116098237948176380107843608338905635601248079887322139198156478845386096009520705280514718,216639281748683726728715824850448574809109600120417609443063203417330633043871004310846170466902493556581092921587055095565097631,48552154674371923909282,43829788191502278695587,8762595218031459423623622881811109,8762981469831269181649889574099622,42918628614172464879400884390435495,1604372926958157698836743419768482128931013011853154985,862311481966456641026256861575338835238032302225819112693119130282,23139531379720118237985775189603649967172913242953776776612972054402213451869521977772176803248679020499518109070878591523503,137186810547,42269383506331905562609613042522806,180784175838518508550489500568850275000,24544275313399396510758595219173288426808273194252874367592850744360350284163840490104133306665789706296384166844201026296516,44645776712785657784040453506590378852400949046520645352740030298184860420232094136202579050005584097653194595019,365738202831140108566859293269713050526503819141579782479894917374257396167959464050240402150842079254012275468638931,24989711405600417246976269611571926,3644649025912530536666133600984,43242770778445114142980012639427293,212692057483891333409246967007078292190,24990355211792098100055484337363679,4516266421989107466531910228706,180786690887057399443330880924664699619,5659072544369824247981795734742560330712007506691004572006227217143029982939083004123889237598949549851104145750987217636,29207858387111308239065902180702949,360820133009094493633250073035899159361504963311199603396525999758992182610643176958103951739538604990025128455838197990518004455,291121134763639718960558638954847083241,5457334272644284514407544210366717410433245974880066255724198077890021280055637493860844922661829309910502050093833755370,4714380351523042100796253969131,36672854840489556052283616873847532,44217198072534424908549013467732717,40242766921589124758391021220961006,2177945402042579981707936028535229224819440,329669314667792014030970073047151057651,4516266421989107470929955560183,180791964947377231140621025841147812600,3288119873500074831258585701115,4516285765540217175348414257917,24015403004543193477223899436587776,343610791872621557239770770623390915329,329669233399483760924227053562556226308,957917872726771166196340265089409001712146944822090501,2341268975356205881830385299460412090522379,343610791872621556206735088097146542861,25800473008111698387069222691642126,12176773166748799644962375064497673980281461521,1287202231928277182200142455520274339261030427176409876,29856974723799896546138862640339734,1481004570367263352856621676858730246052631,29856974723800044570458016686971672,40242836263157024156133772509059868,334986226650931677965757549813882952477,334986226591489999765774803113902611230,40242836263157024138059985339194143,41378641290187648300942468996111136,32291636454800120439294718759770914,117293535295683707425618002597225946623524535900969,43243523518530599723453031593024298,40242766921588976751985115715246896,40891873363220765341770689896258354,1617090934604280949211939098245918508555063,38944762012251852897356972601285432,315971628572131556474181719606844038374655247240072655257643096896,9926833213547587573715640423454892781778737497495206308239990963493976500623719531678900110336331807262350146,74707121772290723034247679335851609260799121070203808884585144860105999412473097492719694572099224157001374341956,446097317110909466358946631,4516266421989107466531909114696,1643333277851200350167818181110087466559919368892455756,19960139378827648578792758921861965,40288013329350044785486,2824649826625990995847872947949664302633412261102755954176388190234648189916769510741443913856206422826440880239193201488,16227710467706179821688084836948823,2941563158437869562961677032282,2297891170954439507351533886301,36835133924361464179372771495746401,353589089083546430226425327349546457955,22799528081060079025852177921481573,2824649826625990995847872947949664302633412261102755954176388190234639208258368025356569346740551436459139130876653312872,23139531379720118237985775189603649967172913242953776776612972054402213433909858929025414039394638196643348752794538031029097,45600675622578395650925,850780496270947030184693009000118460968403774504092543313112046449,4753999269073784573876480514933,3773394791769710010273758747510,3248480404210434936088977513336,289791500822561956476607513468725762939,285803573664171828623017455461854550908,59461415981752675016551666062361036806906173073685667043711878,334986145461851586930250752179633396623,21262616986437099861468381458335589635347266129031898184220105359012109514828126029827054523510978217668263879048751366612525494703332242,6253327187192918187392822432251633452963176810426621336471,117291929440570952916515340009386268936195962674077,29938094473203659080596152629402527,47371563053654512606112,41378651200962255371417797554314145,82372764762464514690078944004075547332563619050210138090861910821365523250338833866221031430485886705377524947875,41378651200961074779814674208365477,212692056859963508242501528757627526054,12163321420428735275814719365679841826739547524187421055912,108163253709872121097180705671958349816611776011178,13732465152881297704364014811889153839608921599601142274987,203391599669690787708135267567518456753,38944752128075679929750955316222898,39025881766491910105069208336800693,3307948677597569298569443351478,904041075565377921905630841241999991822377204750490552,29938936276057447151195979118975929,204715716112049727158698142856815057852,388068877769407265973050302,329669314667782341296679943664056048576,3238213283663347449659954487204472808109688672737743950259537633110992265132395668225297346095652572204424964154425711555,338973910638288843731310175021873175495,11463938866548280968041886031634095326540864458,47375869029320257706955,189559041062667208605579470353233100531080505286277339354013467069663133514010513723402558579624589459242257786990935303732173772,1576221399186235156931770619539484503356621794089190587562267214000354825195697690009999104549899004042952052533837547194430253740004221309262798,50420746497889777487240531022600987329246764481108271459048399,38944762048520955777485350545693649,19473212983437327904354151263149010,2009110840776696811857920514226550019824601,3773497558581160744200061098971,148868156119957510868964421571099387471210033544647420589576267848832269415166807072636209871311368701479329547589530671278366476420425817055,26123742508572972948449,291121621501903273450427572234391067619,5538029581334500407835658782981067407961414274675086506487849192562614577814271341344344283274764787242548323287434370020,3179084428597937832759425866725,2703769857682865580741826780135,4549711394572603867728902718473438359848066024,107066489577450831630405440836474270603173593462468647604820970,25111423198109535113332885581654124277511383157483258131880947,8825953877872353248143441586632455259433786191470404477669809008333619776751160600240032792523520584884263924,138253748573827632040485981406441774069,2248356640289046589891889732598,446099678294150901181553655,25963385919706884966285067473132536,25963385923326578767318260009835513,3248457433439234608620227501050,3248491284247627533779473308667,43242939167307185742983270360062972,4912454388718646845140989647869,40891873363216485354799449295821822,40242826342711010330433475649772543]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 778196503172614982537199560305602014333203883568745139825149236310774866641537314146943351702033700877952595245042522691228411634349195772080097981733137958143403323080430692018916697989183749130295558287989998726963005650209712556032144725778674813915704314835866807848989652105242126934111329188288383130417396401299719870984377816518085839811529594674218058867749541621579053146776386104768561449756838874082775488442651764206584101174037424910463198523697411814594219345200420499552904453170240214856644296094339739777132965748167469379560669202179237483865621389978564627670835598949128526840987487645954713557865946902046728438794158940145436915360288526328648276930613822538630794645111008854493173146277258391442453100993895468373808115706519847595782925441799982071912581074537162810288789651529906643509948394550223342713856804202075486246608264372965869605021665460453618763659402281470375092723578421759284030250775528003997136950520777156170820210748136911128149466207091710915027414178436518416876765047628549650035297369045414053756875530870221018797061855021769465482888910141049037728867623185204394970283463952715444925834401492501479354822385918943082315786590472849072885471448476045586972703577034787153457993872002238789328615133341899111149810383890019433263298009815138502973004612805177439408646997633452783701648973721291490340893102227689966161517016740796133862359620899061302388008259546790548929545459110516660078817068522470027259814808101647788925447916802457297240437595210268952463368991635466696619297245197997609628816989988007097295522383437420783164329214224281126538411386097554535420719994146307136611498677088422479973641739994388594265128970711836887775920345439713592720790065101015097544371964962811749079334851893232318339402735016877940648636616035355252225926581394867190625237220109965874508506248259294047288166460222467287778654025130312492100752319610189561238217406522220628974051086376355700973711418841548305369423287050432405084114992773699572052130462004672046543137011829783497655125665640985868096005196414936676232613681964760595244838262915706057254043967045005170312346496494214563680505813740203444200067859390362511641089200200960572065615007780951353988376488502567681523907454151492124117521228968053797087914755114789948109213263948704304569657898110707351884525427783108015453409473819826754041857919604373447133386648647417076891328839769556234218324187732106364088503941029856634018234624042165792567364428778051423921769991809379434822709122853868010149003322633610255240740351961578477927908969401604228332933120715356944481779359879518958649261209799223855800321121011346423289502932997531882556942915736242702406915511393069236101766974103289896452003025935314494148369245960461862022716066733853546802563369237560468197233371230891099884294995717417921704791204961291091930820617886801846087805845135094795095443093040557650210721084580072312340524291254438644355180437931729891230335310828836330076515457191056641578998325875242283525198845989656405363612130410903987077870354558079302669693908023151278481087441122011973802812595500952141076937183838759139492437599803920759642388540354981862138277651570373635109555255990112789488489945271009002004730790356945942013130255626364595613238589968813536465228156952277324795345788329383242608671963631223635261277974165626120072890900140317991607499079151120781953241609098784403992481110281676076156412942153254166563066352634183871625905931609070032982543387797903878339520192629094998946432694801534273296601230824523967262590051472651764798213445665928008679644809734969319709162125974528668786618092363030635936895340873551794143095690245231812696326883059571069366959749834507186594331783394886319908971195013386311264749925464884063968618544339301716390332203068185627082294890048612823802431053474496945291247222929683570609599902621958850590531982716156090185545064011177580709958990)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [34888131550802225155689387042216960,212692056859963508242483509961071533057,1481069051069654847481852208435033685629954,7258473630585043336981404548618150312086532377698063457285,46359122283477600239437747414909661004652844023187033249524883252569200688178175634248091318215133553248447543025509880404998,13203522181380874157370691610346478247218813959,4549891071638355204385110300131858758770990088,107066489577462889866352630024235140246282740528980237018569738,413046755310814839438456815484394333870361783832884797891529513995,1077386947982464996111138475794664434797979556102970798981452161162324556174671420366418145731563751578637,1747809876437242430098969665973495267433487,181448059778641439907432735099429428240,220665883629064880959728941110247463957,350926333013140101358080030046031256598,980554908393378670689491459098,142244596270373913730397472127357164575,329669233399483760923632574006180617248,194748884720298308927348689736665649560902680288290,45284916426032584371517284281396712201476519284790344460166188186735364125775359195167099285113677078397373927347568020397096,341258444614200913996833975057638725687079334980983849,2874788522477691342063081152862347763981354,8762912169371864912962428359253036,612000741558605603096657219450904218972905156526213567130645971311439565842882758372496699200105336361868337180941357,4753999269073658457680864320558,8032388858218151860399957738626098,3044563959822368173506657760797037514145378352995848857598048350720966432566620130051746671964176783160360412207530078030133475777587,1069699889406013868998261840950,180781498580257865092398186884493483063,1486409877147907927196495103754901710281785,22068044119972070678404813124017211,4516266421989107334573065411646,319700023431096891877448496178315828287,1287202962679106736687261877935975113250463131167530048,74707121772290723034149901608805354601314275410614255448663675128351042496437221980509395114517995696440981167170,212692057483963869696599885471322250307,24015393153007870083274670648597573,285804709479109633116561196507926568006,204710522983212065327464236343005191239,40891863459698680045194425459809353,1508725698576007191921357810928753318219063019377007694,110356576607101796621070923332704526101786609884242,14318020388172696730525442357800960131483147368,13634588975388199043094391367419139333993302822670820973716,26611551471291883068604057329114307,3288099321908715335158465961252,4679299420636255572522553008970386213122826583519951050819008757516290978247990265548180043138655361454677286,902484651510615739807421998656389040885488796502316930980359315487475307875899652749314192143170196269952918708875469484206353917557310180400426,21905626349338176376777806958402859,344805887039305541485336053216511755692555207654145013937547386503252587227670236364385694852391454527427980701048109,291121297022968533017237208294028418351,3044662113743162328773242621318275163939207258086185199728624531635036140620656802505794379171925133722117284902080291386039568801076,1481058415947535167675331137665250783141178,3307908780684068553995091123515,3248480403915251002112605723964,3248459852176353591022632312126,40891863459697646811283146866957632,30830530399282434243902862874025282,278644593320595867425281739901218278747926050733860478624069801983688388484420,3387302585072822131430645243209,22068687851214777970012095779478860,3763492480381030438511077399887,1414231471828574775849618456249722007931064399611752977605372783034198823851753831722710011989038512267124072922376305883005554105680,1335398263781224848960923323758778335070625217796652833482537090957824610670361154133920163498580277058277969886380222579204540914482197620170091,21073691127130013014167397778795741237707384736003182475723894178399143965641763209154859771144339138560384972483249995619693,23071475751690340659189279273491665629804875028051583626609151858563350719914708376944,40891873363221060489675868712213874,4549891071639085450359005602841166739734109567,4679299420636222197725116744750345170970248373197216221126292220175218397576929972964671421898690737828109746,334986226650931677818183599426451021235,27098319412768532356438579984407989,26936753373896624423361109497650615,40242826352383154955397185897143736,61846441990025262051576792303910200922375582437207864677431658577259142587,22068687848796336359231651895090620,180786691213871154472293705198686739901,921570136329438242433468261916099306944085352131808833627187748287,38944762048520955651369154930253248,957920064979232636976705127283334183523009689149218242,29856826164950110480574959842729411,4912455596463658589289255050693,1512245822260878297568184654767807808300195459948938589392766531671007631865702074742019229613934543835500452306418607817103174356866080601906637,329669314667782341148691644515498761678,148868156119957511860719854750816044014161857195741815600657312400800981787340075275567926370148735078750078264925119659991633425529793781199,175401428183101427229613827673078337083423846735314,105260302682750399229780314955974853603950566366635089505623507,24015016766041863045010915011599828,112543654968936352920353586962009383450412436823510,112498021908509621475820009055347863115289884623480265897680345,289791501060241607873256039778228805083,26611551471292030678585439728967132,1698250302774372294029001650812467152135363018287908146540150906842336190687480989459034004966011452804698059787635899706391066785631592979209696,13470597561009151205735280425850159129778658785,26611521761939866039092088924282340,7549614500735505621528542875798604100841877822919458419154095506365926,329669233399483760924100952772989853159,1484780446829679599098476485068340066614505056675208680,58862568374311256329405420677104155423026272332320249501718621103188975082,29857776927081897710416996169326059,3307912409379988781548408610284,343615579333458902830439810956124036589,7358114763638707480711521020716555407755246937110256854397776480081375697841575234695589395154402977926716911,27098388727738292781167619959365104,354245508532341465924518042068999904753,2814902813746090523622507485805807757532661,24096770410870817875193291408186873,252563705030939839641123597313348869626,2941648992171746874136607170047]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 823290730860868350953833469457413548237524428062775646374540293946741995039627821013901469809867195518120460635677837047504170441273454628110848275424948001531326970428516080922768791731407130210984474421614473325165170394190838892520046338196917193147547131581059738998164219724777400874775092229614316146084227558519748239185199285495025290828341923301736841290182364274078698367264050568815287700381275299336801092267259718096656531806175982256664949357671138697082905839057658270698100746567104587518916889491336776237310150750730046771353528006790029882462304746858275408074861879372937519546889315508181793244712341968228802949762455376738816720988743969003647137383767422117652021935743791611886874247477709663128411258091614526969013807791990506965024769901706199444013861399156200954941585712104226174364142846038620967691391516803052710168471358490424958908971511229591192140468649094460107451848457465957949979019970045179420400690707389509535664870248400400173735290757538171110385132000595612855808880305088939514984647415831609900713042234396411181612704337616854285986889920638115291321089559365325983063116165620620996796132628364629661958091540613577835021629577963519875125706242594438081486518260041952841673478626273134077504999999937883487821154483249179535365079600150465200080598919420575737088202012963904938870570161325647274741450810672918268756382548818414703042112851510521975643576850957265283462581625141791858935486834860821740134920034166387280815855066729581307368197085829052271712874412767583442153268247168254105693308942581484982775947138492430354136339364244734632978560666844664563085543586771511511153086962509070763917160750645217709069405894166213292392738099781806166690403317797199223003595831896474055977571783589716444951425427458083800344721679882600435066829477533591803902683200973467982208665018521539181516720109317248487460169407378777779428365797105473447443677568040150195934296568770401595719206909071683103380029757067714689015977555401738857340780593969285412682769339170439248096583582198421589151378848195643311313087360434232118781036263733000663999542302132802033949343894289745620683858866918240544174536116021493090160350114628866785211810493943990289086984338889067048289992332986175241406807864367108842512537060981289504041783323064200215717448049763671961039402511883221641113905858285133906249062174081766430882894259188751821194988230975747264678037068157423842757616312846599590843667707151618090275199496058167281594778051379420431410664443084878321173069602734095600565619263178891312091923542613673977093907566276022177459526063773974977162287590847794603918393115399152325229853156231179127598067542825446971312395368060165980292601963222589729217837898029725332023083723030166245541545673799589042768680331699195819256681509088619311094986627529865376278709382632269397849510760760537827643626875062191602734452793555345280587714435189454006221861920647564551072991488499655851433073667439170166178325051370030556725681703044331457167287830803585946824673765636606257469188656407467494542854899748908608181299947511369584190881745942710359123771259351273136117554137929247536199244863344863687851623127934495303764426762822288452579311046079235795798830765933898825044453140823840226083907804567177472575085380614484473834994)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [3111307047677556026373358267515736508816426698957356681710938500361512504945423638698908953285431824863170067708908834942323695656454,1617188635864193656767726449505859653639692,29856826164950110480574959574228494,379773929746248501161474042501700251281711822434749457282980676303729485874401441875169561605101459317336211027390837241533275663,41071098188451786909668316947378372734258256105793206002729870171589691025959381232040346333103942598106861877585940718919204,218001829652820687655492902081750343221,43242859928264339102089824987946550,43242859934308968200162970861477431,204715715834672573900997509266607873592,26936109645076196025629148209913401,26936109645076196025629157068283450,42270017320750506637071800070217275,36997502145960387247928571922226748,36997581385003233888797828038532669,303084186705946492017247991068830637631,10348721929557946407712505632402277769360350789,3308045391662868248526655528518,24098196608470085410477897188941384,325623695367137605318682932081474404917941711622578339669013204447793340146401809877111522186788066172804746138633034506086489767,665273915421749022365219012990042848335185806975604978069704734251454654124672986792852559064198499377140,112331827572384844853477578118460673781519591473205369944462498845451372939975142383539895220630663097117863578100252532001071141886833539348267672903679]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 38176168525362696033216588107241883100351359692108073111007782901872179594434841044106576208139560771128601392377342318933963489881232142226929819380764251501199804588873137036188923113483112456432274859701858248473836845743877748133776155513712471949318980044715495779574070222191813994109743862581060217065998701647347138598956346064252091646439238365539803231466448956236063887411720528500147937159742798519646979867957928752970047110014775928681375445042643137233738438362415276020815457893604512982532714311814960483079410989523532992456104990098735452413361463517232965940702303870363569625472268600100998886233484478712350784254849033853884984454614332706481008557768313586127315812944945293355214222953659490598091382987485193924298432362354046301076189694797066537520676772354934208473560796944545758005156095091006778486931548928971040534619376238692862344184524926639637739209702705090475371482596237411222126298135916504724682424396898934562204547016481403694721010150607591139232348999933349986248694593454696704447791279878641642735131184553263409434338911749606437855112151927595197918789237698384994171935155821007401453338050749788744482658458028013646448624861968413626093304359189895329136526802290634790510286129424348019602261962905196383085068132813455711266911216334135855433572023909598953268752588220208144207846359970067966745703931236427022546418354730002224471166340931154858483449535394521996784346901129088206115604640425335503003127908034595208546752143147636974195130396403279637600356991721780127012105079088332015694761387979553935406233025289162303954815403672878537724349222261960113131106064676761926463905100000083070471139749139460034123455112993749663828969135611122502349845779492038766432691950095496391744147009408512389900047434340267471836875415819719855826506106825704798103981171773931005640139001831392181308021371645403088915396623892319849352796541344023081494435038087768729418344088980344108582248994111928767721913373108381364819659055363896337370445633975980570905733633835359937651090803050282408966470563486263658232987937234073574542040638110758195684766694783109734912936763679722877182493036432187862147110745732092329657838306287600773935975324321944364158835708030303557208240686604068129305940179177204417702375458150020594284456608903867978090435373044257116542218758676036110173716572779037817620279611931557219447772290133480375884963800853259219167226571687583483404735109776266480968032505948877222270259715494048732290514948178496030152957054526880909906152665147815387994558713228616942670407436426801706464204289969280543341894179665362617273780018392555310740447659271926519995396444739591084044289371396532647466616503966572142026011931695913355357943494214784161568439525952593396573335630284137981719390020699048)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [5051103673118609405130481050016,353595011656118440685056017081438380449,3367464108536527704703445377444,314022468434725911711353571370065085296550195792737017854519140947419121664629047533483242489266020168174330016014757,314022468434725911711353571370065085296550195792737017854519018287912014042361039141912055665844709304068587202388390,38332820853848377894452340255134898107489037572355592999819231072682998250076788028959938227088969385296556827047,314022468434725911711353571370065085296550195792737017854519140947419121664629042216327830816650673916846037583110568,38332820853848377894452340255134898107489037572355592999819216099598634526654736077548047974518420067937830412713,314022468434725911711353571370065085296550195792737017854519361626777006352668213260596050396550054737057274088497578,38332820853848377894452340255134898107489037572355592999819258011081177533284694001507893247229602843062475792811,314022468434725911711353571370065085296550195792737017854519361626777006352668213260596050396550054737072669935641004,4679299420635788317193889191300646741636845406781688598610744152783036441241870874079068134199149127335518637,314022468434725911711353571370065085296550195792737017854519361638756935363094383346717186638169539855438869822546350,4679299420635788317193889191300646741636845406781688598610745980552123809823826633980837766314141683088990639,38332820853848377894452340255134898107489037572355592999819231072682998250076787947909535229584739604376905163184,314022468434725911711353571370065085296550195792737017854519140947419121664629045539641248811892505960384314795467185,314022468434725911711353571370065085296550195792737017854519018287912014042355597947273609007254897322669490227487154,38332820853848377894452340255134898107489037572355592999819231072682998250076788028959938227089131534677035819443,314022468434725911711353571370065085296550195792737017854519140947419121664629047533239813953894985691242918664315316,38332820853848377894452340255134898107489037572355592999819216099598634526653406362754620692607384075187087581621,314022468434725911711353571370065085296550195792737017854519018287912014042355593959427322755552179017614786314740150,314022468434725911711353571370065085296550195792737017854519018287912014399221968296799730649240691465246023536976311,314022468434725911711353571370065085296550195792737017854519018287912014042344705588299850619597139121309758221558200,314022468434725911711353571370065085296550195792737017854519018287912014042361039141912055665843381102466482290401721,314022468434725911711353571370065085296550195792737017854519018287912014042355594624041320648010115469518316186476986,38332820853848377894452340255134898107489037572355592999819231072682998250076787785571022981645574790648497807803,314022468434725911711353571370065085296550195792737017854519140947419121664672609658624140752027908786528861418529212,2824649826625990995847872947949664302633412261102755954176388190357280758991052637989230400681821458297064170970905944509,38332820853848377894452340255134898107489037572355592999819231072682998250082105671109823621745571985855218819518,394058394784798640500684853341691272948904881742226822272482753273529900713222182902658400317562262118119029447172543,26445063401436569949072460194258791257438820730832351527340128199166588930211444885645557647908163576947338863476116501406144,314022468434725911711353571370065085296550195792737017854519018287912014042361038477298057770967593011333694337688001,38332820853848377894452340255134898107489037572355592999819231072682998250082105671189056620700984529520412434882,314022468434725911711353571370065085296550197228381141118569969396073093758049162558515631810554262881895487398584771,334955385490206921682266293191475852241285272836703901797325944371805929136554177057685124657354634330601177045115332,314022468434725911711353571370065085296550195792737017854519140947419121664629047533483242489264691966572225104028101,1674865130926685626718357245235981516342048067022653275361564193266598802481064030469526706690469123822785842118801184182554392109510,3046561925524084702771428501793673633696104056112114040591339641226275360993386317628890132097668183296084026209415045575,314022468434725911711353571370065085296550195792737017854519140947419121664672609658380771648660863307857571948372424,26444811223671361232745351729767505166314936657775183204347005564120756055203293516808684308942978248833864808949395228828105,104211184899235423679049419301905630034645888223707685134256845766289623311153183288209226379548356565446431593867553490923447763040209052106,314022468434725911711353571370065085296550195792737017854519116427490467810407313799930808084319082268348375078379979,38332820853848377894452340255134898107489037572355592999819216099598634526654735590750405609808615587340332671436,314022468434725911711353571370065085296550195792737017854519140947419121664629045539641248811890882610861635488817613,163012483282989195370209942630039524143995244599889915671932739674992097815060184306167843838452266933639764646458200964710019080519285842382,354246563187936337726579473214343553488,200727545010089185166370624409654501841,212692057483963869696599878874252485074,221990000487332983556174780021484921299,4679299420635788317193889191300646741636845406781688598610744152783036446559756492112705566457558893288595925,35864858778932404043034467300237095366815228772000172953400798969295749362574853202632920825871810060868324403615982036296150,314022468434725911711353571370065085296550195792737017854519140947419121664672609658380781552181177590899771141366231,3644632099622890358545768161752,38332820853852205850361703423189283639840498666573920034018603409977178074634790354704379751035968081802423280106,38332820853852205650104754249485433500677040125141470053902929445867958692580968081918356168828641913629042647541,3515203827222173513630983346810918701951895687276462502300140275420636275764514879299844660400296324355196368135903567990408501428409668856887684003791770853887]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 82748838819152708844479056676067975748647300076125051520075631278127704811993552746565405242696040665411814306350163201542318990131636448905057430268562667511509003769585982218074528113589115782350570283565683187176271594238868876904740629407271392834266700958668430105772362403647495187684560966278713021990604247501416503075406526926812677551905104505704961761134944004856476302800323123803683267930965062062208331524224147629362976120122077084070236174036126062973663029730601418781115516426862201816178937165442958661413196868812683705920950802213552186927529124351557195212988126000655629581923879931889417627431202077893992507662876180838768582043273826039167632285511610622032340262608318911004815065794239945984872518999166293390523896569102433519488528090080165042980903594908306142046375774733174453323051709084121864792077215800091110209411227112332392731497834749403480138194778229647189898551922875255167953956386495828242781726027894900626004887611236086360551875494979384143238306644255276916739932346702263040258402081133305936938950772750548640972294110946682550788950777318005561630883774949885948376734583605562383613555826131508007916936978844300379718510984491959894130669076130130456661632605897981363507408991214758178106181485244895211207580032852495762072542328370501304582178802824743933531256391602558760777594320603301639959800764097374170871358598071902700438876771799349027286968663349048747302280656729907494307312913744425228479273074557246365451013396124258263591041532182978413940318275353602308642411492517337501467094511993559211383449064487929854510063229390723748050024338777379203180716480309735385199592472264244131879594138731727183127041589370738288558004999931449471022630619408555583183995283132671845225695303452930705550178281305227391205824250815502593501150541239247546429784538870875929263261149248832211503943206729792884698108242082945698884316661066093773569805839647982683720303640926351328160393577835012492847390704128637457689951204333724224162662026215682088463398544588826936119201154478523424060651784650627352926920592202424776825503241083285804798287679613876928981459837019163682023039357085546082312876440631851992337037792396701086935170530624129800945259612672005375301919370466063975721240464477437521271073114115384793252401473388750863020838947677790216128885442020501883300157605786514130505257417435710593796847111230523055848622147323425450864873639338254888836055387388520350646729817909505142702985244818718652853927015318731787402929962248820588451604204096667372306580475350401457035865096095078779444924705138314927250119836971332090743992251616415730425975596970270467336912453876605213938978240019803600394722800009715637325682710308565145864222156041734331389875196995111287715691175403461887918590163220969863184366228749307934530283507534257702705235982588660744257954466019538673973776185034502981654597776734201194634300911391016168124421237072429713996765758858740275517592595735435981462776298836901222975444129814996978005)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [148112887547411795972980754703655199046873712032893758155765424671,194748527886597060954438363504550474099199276327465,2923872924840597328651607569360796778832600,29856974723795764439373782738969315,40242826342709977006577748664558373,22717774487010435892056724240343846,571203542558079628563707176672442229203716482931451793990290697149430360503767103837491329572784086033196,29856945013238510939116907483538223,1595382863628683746732840535666752228087485845148377904,289791906470754029510015992413751485233,12358966026938541713632423240168055296501873005062968189749,21696115886713367581569410883856090192613504910596813965337402,980516218044207988565208048443,38332820853848377894452340255134898107489037572355592999819258011081177533284694001537603808172451954263402324803,7185003521376989461186718621927837405915550665658286826965435458626372,265862475855098635551324653110103122761,212692056859965926832136617351583408972,38332820853848377894452340255134898107489037572355592999819231072682998250076788028959938225465493766228414669646,40891873363220617479515155763831631,898207368608240659266543093349188892548247916324198836189453033085221206480258544735947946269835182318416,1069691426925276478632840242001,492563410275784838531382518781678066473219432533885409926057865189741561299873852524751816699794436515979845636825938,2743954517935775102421125473824570181560608955078278363523694136293819198767752772688885273992865239220065193968093209427,334955385490206921682266293191475852241285272836703901797325944371809217515238171589251082948228983873187145878446932,40888108580347524619417272118100079619297518656824206762368889693823742842708350643950520771251955842769162969941,38332820853848377894452340255134898107489037747605119765450435717294078827886860663881302711249299668200132289366,40888108580347524619417272118100079619297518656824206762368889693823742842708350643950520771251955858165010113367,3763492480380742175149576856408,1747805223165612392653747998189517231203161,40888108580347524619417272118100079619297518656824206762368889693823742842708351293165891453762504184062525154138,40242826352383154432911458860180315,5159836853800137316764074812252,5278669425574825219746456314717,55467860934207481298155167662968283885245755920447056519719752045096321000377086334851144718426287414989073523550,22478475410929869639033859881570878927344508560001256353986102364518966876305430713867350158716153408451796034573003110064991,4035079456979229397249085593859506720730835143505456730051184185719520484892399190934871056309924665665457541400311735136,33055370911573847222264509184897079056227001495596701532606267379104175140078569624121908818447960605129523563335949029057377,4035079456979229397249085593859506720730835143505456730054475998303185026471846900281031927901191398498221592523426603874,4035079456979229397249085059826077611484417374502835625665714569026113192094768575602386798934167038821361944763111154531,334955385490206921682266293191475852241285272836703901797325944371804101367466808475323795796511366977575300133659492,2743954517935775102421125473824570181560608955078278363523694136293819198402288095029852535165021118280296854298160112485,40888108580347524619417272118100079619297518656824206762368889693823965959052023566611953693524735636059713545062,40888108580347524619417272118100079619297518656824206762368889693824367372465597117828501336453643306566821192551,38332820853848377894452340255134898107489037747605119765450435720582457517327240302304318257085109097448087855976,46359122283477600276171804759123382497775132369096880443130654570218365352356518833812502105549090703070060739291822841504617,3228126370077070462981610318575134907997428791232322168499390327651459479394933290626060096276800501541469387603398730602,35537247895951966520913191889478507,26611551471291587848570910898627436,200727545010089185018760643022959125357,216637298328599590774202641996059985209898991022295671191547703337881808639190807230711911394487403888983819513713284343257998190,5527943899662180709413730957998486527149682726816021915629260469146161156298164104809214113692642067449131305036398306159,204451309927573929042768218412595399944097664431476229902534691560864111630989261531924646812136630419861665560135798015358247792,172635677713449069317580377960171143546272509718231564649093357303979348467593476640643365094142253442544736804311283129626239857,41657524977319447509379147341180510025884494832499,1664287923620950975713233509933789797460869917592789877,1676260545301552901382340618968583327043327390255227767,148868156119957511034399893763005295324267722154778015815151458695449457681529080178224409662890630583537257502054387024125747280005073838968,19898984775755517012965080887455996599608794506822499471671477011107433815314963904561504374811067740922092626454955451444209351699571578,4679299420635788317202344779211688980417511448246318592926881376992450113484850452795756934042429027321488251,154207973622649109478481197839203607420,22124952775017104152805744060629058325168169853,360820133009094493633250073035899159361504963311199603396525999758992182610646173401791298824544518516530809607540261813380817790,1676351158135453029134208657396451941024630504339284863,112496354532402129203304231190930091179697918961329848215577472,4035079456979229397249085593859506720730835143505456730051183984852264952518614748189609513664599350390083318551207322498,166626084729669667230207910864066079616867043320707,5120321914200544736655003853700,397747368002151592428151686,212692057483963869696599867879135683465,3238213283663347449659954487204472808109688672737743950259537633110992265132395668225297346095652571466519172409024684938,314022468434725911711353571370065085296550195792737017854519018287912014042317481004779633598509038581865614395155339,204715715824816203021845010916611597198,2814864261346811340001456716493312160277391,343611360027686931152521571837562430352,334955385490206921682266293191475852241285272836703901797325944371804101367466808475323795796510628945660773054653331,169714663021082793951240856501621926491659964886412028884997182905497602467351886013452488357744448214852761739768486996918334400966200239002,719027789234016323418597627723685511010105298909236566907304472674585659032996849481993510796532388045727,2902011111831505045450090534905467262804896,314022468434725911711353571370065085296550195792737017854519361641750090716348072522954845220287755092211911058629537,30830500677841897014108343892353954,6794696466794142298129297579407159459404412121316175346400676021707689,325625678535043976064571532253989048609519135353744029254121686470585837042489304347935266133061348024462066303240119781593031618,1780226579303276597539201671394606073030413787659168516245157526356352249763428352902193615583401638649707929945533000539481835676657,1508725698576007191921357810928753318092839084508324850,2965562183138547911993894067398897983866581483144926398185890137042368096257005741797721974908874865849896521627504134614473036343881508576795055701014992602310401687855088206746389872665653956548688808394646550359159448575]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 6027038188239034790794099841310069849936560969488144644123261807773860933189367134512701836542505646829397689312559375572436216996966125873531606863852933819651873614189753370871949508824147775952050627262683705647340717951342103255842626730092472990415390461923389435281734655934451328265845761466583523257618596170977310992277543817317248582084291114276316631600604275518716328316203458416316278419706900907315269051871845025015573726845920227984193535513218561468458805524894366598956101150781373648115727120006722867815402006228683057437075851204251596641440420251633100022444806194731119137467898261662342045522403865639008295120533936866787916660034525149868557640849330983047251719637915878781406611946240172169823243741435806359455525676035306322735588672088859491927865942359104464208789952079628466498012158413874687110777356782900777983021097505264828226196656133717337109456102653480882886030040521123155978888171439001405562448747808454591115464810278177870995502065043506588305282065466760303083558917044132470764062452061249550904023333015103513996392544698368902380591717217189027838587143380466661425440042576768022468577461433065742101952316080092003776904331459925354174151506597650578674721288726955582261913081170274289837436720784001370063807336534805735657382807071346282526696489121551149569166275616413328539321383366258899445772458504246559100719904474826058075812507615251225898463674830114104272346127729607174377104957099860219069182418621066369071425538276123461969842284978284912009008324820918542868707211187392703054433435191170038219652705685638367590274528751935037647597642687845871681301139854636599868267679795056612693057797777497112191892954701846861803565209748890444047216124437962915106578119983500151245616309059478844760495613574911432470835667793630618966278395680165333169268334366670763746582004799223355664566645095711601083579331598662601770959744440486989263390486947424384064188045086012764983581025549242824866919329404684963406334723855239600487584886574806595626895584288028657660954587295137304935723157221443128248283626533492900592079237920968943019837687520786390253069056149776606967532172521127135777965127493104462133593900143004651632243054236857976989754923271516206457107292239406688856050266942667131924707396259760303260642813359219754568209763300796402306529163078193299691028104393120378684002812778212680328301989200737948495336213382768957789861939445345654836120693497225355118338077984368381937939463998949818692370184874012317941695327000519331138316284399141372883754924229650929333249379341268691832230561959541958830503883130085687698494010926509066972780513123948862427611273146468060013169255334864071337805394912875871364391961425634330834330198068932298693091889035332198511560795300196500262317671309000227510364684641853376342413472834513783366960616054197516523799076213530727305022651062936001514020578354233195337595753953467604207330368761785193123594577724492951433522374138440652868299232020606148350531403281985996832932842786716147880584181603677804682469258851315887519827652100133992911330856413909197997956773080345110937035325842914777431330567371079499673001528232)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [719027789234016323418597627723685511010105298909236566907304472750822201665623057708610161154134554813660,3307948675236133855555487999197,5084199737341459843591809005440099154267787211610490512309793616713354224050478276466930714375640031715417050471888692448,14317759063947273463624428474746132925394789608,3179247645980662575742308885829,719027789234016323418597694428071647433396025829432224109962398158906709033916200070667124096074770392472,719027789234016323418597627723685511010105298909555343939467581816744064472135345975054337856002873992605,5890275649405061721445151766319851447598573155439179141469671263719966044842793190118462558516162783441167801,1780226579303276597539201671428202244196496399418201835364825944939165649671131164770136612897121245362921869323711734251391000094198,6700075005178104839592455331518952270843730883609304908953332611491327]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 1052568032793891745149566226473908131295650046172037365687919125785017532708755156473810339990406387876951026570998457782119161304256525953286085530079261876939089766974893452328309951947028565570962316862499752952042160791851075116632840117221424611749523805705149544768759667773632648497124405747267212126325240884027008426590543814599653805577850407915850233635790684231283868804379717625618994334105793818328785904181068014833117890592115668694721775043816645614677424763513110265885931707925354482680549799690089142666467541573050133592189424337471481716952121562666191013365559527902904801653569136350773918801927830434182962958829619658649495572417739015262709320267933573601381284482103892023533366580015627714418386563455802636561993573946594063146177013924089986691033861023790771753437803268078085606086394027892692098447675290723009683859275592705549579447929654803374539233128380303018071992636079471240676536101203984925109316081103576739825936452040477660164395760391539006665601925192704356282265776215533107808472778477398643218949590913367937348076220825829936319578633834129483003169558337778227957230595197831367659745881726563506522711238394266270073920421494741973367086918300217669610560260108102960807453721816872044463385250907815853551679565575814379546286879339810082954857311255133243819757907579910807338110757890679046544538241904731577261419599349587875497214499768503992132322552749045167005658992521513202290440773555451557955294062129337339715770177670900682467593784700804905676710157916252007185925199291278612838534657313517410682455730907940765168384553696425096619886697124981660441245341196849156613105105067767035745196257061587986373951050364655981980633711017648291125891936539183796786334192899143109919846042936344559929253532886158222580628852855524519931617005812173074951527059469225197311136457952969586370111308029865984640329526891934412442749113130304682585476752569263974875466646520555196315781972670682325128356165777444660865678267511901481101888724905019321897086402012659270926846942633929164761203581825664237338389838993540208929380711921844065113595245198902205496938178798779270552247111602966447255167218231936570438334491049818104946586819953956037164955863361231257596158904332847428348814026095886961182872364294615830414406255674898142296866220911825424226089785948801339504164124931973215339938297743127499292188383519174307164334385824617576934264833853675984466064556552363882292009936771970071938432257716123476294898454855771813525312392787370919484576861248307606115922096977401350730329033510848770795387915709799688556237209381240863446133492846041328968981797476202879381739926002660103472317214994146015370687266273472003741660771124280916408976072776609236444306211057)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [87771946927980508229809280727988953980725744495756416858801815512034382206176373227782410985904645852,397742645635668722782938848,314022468434725911711353571370065085296550195792737017854519140947419121664672609657893974006296153503361578335053539,397742645509565734193309415,736945747171438757103057165968233065235078462887113763186504385482295994002438137045040638848889927083770,314022468434725911711353571370065085296550195792737017854519140947419121664629047533402112850850085158753656836826876,40242836255903469112285819234068251,204621336309722945621448038459299403909772506572572,26692889115069735832734267453384479,49455591922306468702013426000037360385301568022450827924030787051010657321171090436669007799624674268035038685022,3318908592353563374446956474512525754673892910351096569716817856653738395614422705621144105114878783749919232448771762024,736945747171438757103057165968233065235078462887113763186504385482305298760786774708242557614410491340678,405140209027534587779138333369856664331583558412220478674608841998116793272946214876905457563025122962762104630781834,49455591924546760523927848927322090841358547019711609383958447536824697642689149338019916275033954005929445926882,405140209027534591607294491517642304037340443158092842983009992267302050245901209182268498180965127076965304458389478,46277236723909755490008516605024233685472479123797510223112556238830172813540701422059370823465781966206941773963449602254829,341195529778052540453662938456219489906171103639720679087869521130084907901464289578443250309727764084728406663703620786338244606,12912555091983220527452487697927695076185316566055669340543540865592303437770567929343546811318401118693611825806699517184131512355175986185050892287]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 574167347093554143074805598157851979216071588891289027694056864714560984523814203097918003612186633895870573358947442330366850767721273600591419563811857884436539169244984152088296338307048927533370250841430526724749822402611892767843709664883039593816236059822747247651097074189706715874398568215535511146797619981350567938963917929861475921155541416839409757325758680735712959136830796652860756335231658760624447266286865042224083351935420987084135165433175653060852638597851220476021046719691019786256968674829856696913095890406412419453154920738639528734897350771194281038979644396691756008251464448686601524294105411845520784325380974073538437181969770457740743862896925517339217258873276484686520574854135713439675764158620692972389424845192897909026675275798291418588081877414921783170849265863740777308367249851645549926499245544786999256214579015848384852744761752265637596551519601220235375346193443524027146946679419601613542584221839778014314156015031686359610980372286262322714666617036256855468616120786571323300711116725638010069776760162530621742377530404942177995801682688864624347967083931675247459786312515444780376370212342987438653749038005374623156719163272516953462268716956182903750378559512264590303523573798241619768426219916398773835883441351272449359063998791321244854492537833950660013111603166904013979267537631169377511442040117619110439352509858709017807839561737700329185106899063936734510344564741337005040094565877646855581247822791878490955477353171236266351497731927555944087149012010681162453192853739578055618069684320323081130587356304521565524856074060260548812845382119007499298398597947436110487547225993339254804840570713141702407646114914372635354493141840905272049776236135355148326975868915991087030648792534697410302440474086487830101519815980830491605350917660708132897026970711995845558840872162065846984628959364103142321213745872499070442919252813792821675513750760402118172148802363543883738000991515729435932389104239416820799240553342402472770010019473334093951229848758652953054290346511673693340039733212445231700737160410505705836211254828804619049037041595598929834958949362058949790614117942637183652817588779327063516407050691265835271089058153760210955008714055403554309885398766016781932663767893308159176809283737546442526377886889936036733311260127410789620860914215048983195382827219437202633212066778955639848722226687882660192698102124679399147411833766037544561469569484225063541900715281753125649257069138487267252971571742797277025701845700091654662055389239409882900790028621478767789462649952631331335740085511924107875001625468015983966462931724826279142802397519012580003560212261368611909220435118281014530954688721188620988197302737409293293559855749966673147538196553669156469451878148592453951494888463335561075920882221467278764352249835898310937570034906197804)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [11374692334266168799627486669565117960050616428,208789421984374083436260748715092949252558948949107002265610945493414407111693995362842475207504365167542056506351385760875438347880767793262,1480962036369759653480730837909009407912049,54458607832977480525950,160038985923259675024197820937904438244151879062855964659559071447951197650915836853508311913466534413582303741001965401639264164138534938751,2009193922394261207295017991806457228109956,492563410275784838531382518781678066495463274353693448491772602906107475527827428528976632432778941663897196205025502,44045426392711730179840096806140034101746211341699170336489990204955100416341201841951179657847304822252930216736663726565681,314022468434725911711353571370065085296550195792737017854519140947421314006353370196249028792474840677510483214969138,314022468434725911711353571370065085296550195792737017854519018287912014042393714225396935823498522866330611086371123,4714342874379803979978128140596,2572472061417274668739408456663573178749339203934101650264219798035263561501961887407737784339037963603105372123233888565,314022468434725911711353571370065085296550195792777461066131975634978789518073920274766623303615665873517869355084086,4679299420635788317193889191300646741636845406781688598610749268930807804355392681416692981062108354327980343,5406899704712899585503792119952676176963118053931979467007047547143148624750101307525644602277927494695512263285836720440,5366552050367791638790418382890129116426716400919022849619068494697201005656088163859556393632925341079326276223762540857,5295943655263852732042014343030671760488013508146348769190105152916792672241565162443902028504171572251000798865132726586,661253249304098702658952094020790154064601863670070632489507117906098117112464213661759540284679219378176753104169275,651402747755000082855882333995754250613331928852454270822520044555036686669589911008905973720957990467975096106592572,646477496980450772954347453983236298887696961443646089989026507879505971448152759682479190439097376012874267607804221,656327998529549392757417214008272202338966896261262451656013581230567401891027062335332757002818604923075924605380926,636626995431352153151277693958200395436427026626029728322039434528444541005278457029625623875376147102672610610227519,641552246205901463052812573970718347162061994034837909155532971203975256226715608356052407157236761557773439109015872,314022468434725911711353571370065085296550195792777464357542898411105152975345422665790122920034180903050525932628289,38332820853848377894452340255134898107489037572355592999819231072683355105565413784780554823796789593516412086594,2572472061417274668739408456663573178749339203934101650264220400931326172421277652969917676637384697036703766676076865859,2572472061417274668739408456663573178749339203934101650264222811485521119603473512365802713304241583922643833057559292228,362850896945218137329230356862175831995857822497265875302168440882763551324649651667548426604188558346577124633108760765669681477,1414231471828594958295679087072752649885590280000978064259130085341157603338665124597085837980790525847912533218892981376658593392966,314022468434725911711353571370065085296550195792737017854519018287912014042393709572449883753578139866204776104569159,43962794396612949104971107392635937721767660756328635184079409108559642304773649397172824699838303877254299760236523465845064,5376638963954068625468761817155765881560816814172262003966063257440808156291650615467238874006037150040837512840647649609,4679299420635788317193889191300646741636845406782291249426185721680205904216675693118217176331398599992781130,314022468434725911711353571370065085296550195792777461066131975676890272061080541592221921866266935552352984462633291,38332820853848377894452340255134898107489037572360529915299313432004246767343007521512392810943324133314932091212,38332820853848377894452340255134898107489037572355592999819231072682998250076788515737768713105710052749544106317,2824649826625990995847872947949664302633412261102755954176388190357280758991052637989230319552183043690382475182169237838,22478475410929869639033859881570878927344508560001256353986102364518966876305430713910917601499350125131157353630294119393615,38332820853848377894452340255134898107489037572355592999819258011081534356099565338095708041920610341486072015184,38332820853848377894452340255134898107489037572355592999819216101790976250978063051664239691172258522809992587601,314022468434725911711353571370065085296550195792737017854519140947422044801784417739616073701186117623618229856479570,314022468434725911711353571370065085296550195792737017854519018287912014042382821865855279869248578100878230797003091,21073691127130314086313234076987991480314586758628160718964490233218951701966876053691428704287363545025028839024578820942164,38332820853848377894452340255134898107489037572360529915299313432004246767343007845931904010015683409922169612629,4679299420635788317193889191300646741636845406781688598610749268930807804355392621982272320890154292957260119,38332820853848377894452340255134898107489037572360529915299313432004246767343007764911211575077652262881140517208,314022468434725911711353571370065085296550195792737017854519140947422044757172035647708130634891198819020311181240665,21073691127130314086313234076987991480314586758628160718964493524228066344378959962221827421926231955402778781306277578516826,314022468434725911711353571370065085296550195792777461066131975649951873881797339003404676628212246590422637464365403,172635677713451532995078013558685626206737094726681892609757130952125841444660072719397401452654226949117356086152580333750561116,656327998529549392757417214008272202338966896261262451656013581230567401891027062335332757002819638084868037851326813,12721091906644949179571462317127152103838609402308067032990337617955276283099753819361477463757834302662545883466434941198044158952057182,38332820853848377894452340255134898107489037572355592999819216102521994689477591724940563759631931098778531113311,38332820853848377894452340255134898107489037572355592999819222093217339913319844625583542277985664558615060654432,175401428183083481921464366653289968014589962922337,38332820853848377894452340255134898107489037572355592999819231072683355072896977007776871415391992043337439881570,2572472061417274668739408456663573178749339203934101650264220802641281391016217950122934875760116675572680538985536268643,24957435293893301885103542286693774407238484427670438220524254340925794876829743839346270362809647268048634350058112668510564,2429048211090896484202152269330239431873257156956264177423041718458353839337881154061795481630710636649581809205721756651270017493349,2572472061417274668739408456663573178749339203934101650264220400906746379929072310019384416313882888961061978612749674854,79967857157704109531498229248674647754828876270637256646440453743978498902628645328201041433053803891077402437991,5295943655263852732042014343030671760488013508146348769190105152548912918103624328135062456716032841775429856190254917992,2572472061417274668739408456663573178749339203934101650264220802641275404705511442744581913467041869677432028285840238953,314022468434725911711353571370065085296550195792737017854519140947422044757172035647708130634891198819020308496886122,11585384217219849898358203081299989707862755573768012302410793659114870929630432996621773507197318697862615921200492491517985864156293483,44045426392711730179840096806140034101746211341699170336489990204955247541900897175426291315042408011573169147222748980947308,314022468434725911711353571370065085296550195792737017854519018287912014042393714225315776469685203895592871289530733,4679299420635788317193889191300646741636845406782291249426185721680205904216675782259572001893635371418364270,38332820853848377894452340255134898107489037572360529915299313432004246767343008008220896237941245767060377676143,6770979117945249181903706990108433091460663564505085907619872354474784103216937592437938873429836033907861872,6110451516540108586559790572261432052511252847624620943983446768731350314902804732531212621543758791903914353,39748562595575114249918596248493121057002919356760449299939836184491901960407259720312778075299219473999908306853164663023989,59181641068527588354492,2223853730362606968914883253696311815782229271546131575179334380810836713654806082903219396510268221079327765426052820024209264716243,493794722969422166006766275451455128425377727218109828400478281766528972676730069840739175486733910266238754919393750,60277694500676746185091037560902300817066497530962305521129068698237092888443434871593998922373996993711765039599,3971619958861469559655840623089,204323861144562680127068118270755180059863367037438099839130271307258886233177083467558629274682057512886995130905090946981085371934145882623]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 2882092412894250383404683224457903950178097566649969877635399475906979671842872854266586981810363292066101694193502601669978190284434862633177363504888593615258372507312233900815000830748763615987213158419352356192078896661729932972826244962179311636390384348457198799764402187490521734482410916021244810110295507176278796052739961710268284425667077327900295548682971875048677357427268445296667722754712072858802713695774832547688140552342898276357135246029746373404030937086613384946364329298969317670115263988247587719382466868466808544354402637969804753260345718924119414201911376266405804950593369229293751071031439955050624764261568590327265948703298268659897093718671357692321012373608301723371824260718866804364806940164064837049176891568880035005491891410333402010048305817811547483302640477480635869626199670684284191264195155383002408225840571928409123335645145226225698000627130939679269939497033371584822694178133968440058635346134077559789458007151599947266458718255811944862158152577219900803238049069563995563219144789517721790321702878094775699164511435254442684651572895840465518705314614209603056630362582399124808064638339880826064268408710215929186203567587779948101221714863838961965971749926248584052228321358823784358440779125190605872889679338797378884756061877766610799581220621674514612491662565300922985686938296295022122359489014746891840379382642340219735453197510948155483799664162449124002343850370126663529330619604967968814800199365009103789455466697181658342445425419246440670936473942827109392368727754126441751139764620399735737894747212728720696411828225153372607147918217672847056903898775238195648844764319129167452828241451736698513862674222713791362198025540022118154063871930990069802008749574560018037036708766345840827447119078714068496066539620469212287722236530930467792049868060622511712980403193730614037361497047326365612867662065616380018529242412926643161220393140889742830113701954336774936125250777796723176454861161051192038673313880704047177765473269447978587058517932307929421573190478226897877673867210444716824197060718353783549649984885749517110739733839869543666405394217796421530781980406601409161774098035492524822715633192040549657855562913431912316290220652830268868691573597875284880655222897008922543109630659062174991860888268214506465974153552484562194613928219835398947113445926017117128371547095738468249901365257010678762964046256461352462402580603703401446295615144560952353729129313630326518652264837820503464341506934221107383260311455772335943061065420063283476198541203392410833280302641280721567529419019954359244878694533548040607389462699344359556075760217002585153707053680946481078919787181096346862955361870074366969735476308826159044893381178118166516247091819638887432886722848766599221968984414915156505161824820356465925203501700846376078841305510592019522538234619427497100697690125465337510874109057806079538631171035944317474930468359374003527910555951084067495565414061521986846145403857953503931711807900263890737970082841774139015890481077756722016706150078793018702090575925497021207251241363966261173746555876641604221)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [60277676143728291748872836358820206106613492092054425023589206484893336253052285358539483078433048516837219871328,7358117004477141868297245796008581642708312686885047060642794401540543154852453110354137876266512464390236803,2009098880077761702631933017050561378364119,314022468434725911711353571370065085296550195792737017854519140947419121664672609658624170467424997635971741504350937,7358117004477141868297245796223499903068500704462525885765646981912030427101286391997746135994445428714220536,265961618741707578720528336974536556812758103094068886484806852431337218332687403117305141867863395608040064448056003195170680029992530115636380134625741613143781661054097109920767]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 95653810055002966173805734822337777817468501362357118102347022845098582287222237357052824941976406971320986890718992486672613208689571911124492507169349347400829379897804132831335970676046390141264214349455991962059678569934865632750801268626435911773601910052653126804784739009172427291879458487196323142707036451806735021205220319226769949983465161640923943713109333295002957946126939376255765353322786211565501931582713636094495574795369725270729490006011851985412612142584616737434677114164523676417073424703864066669776631887123343706892316910527952721883009898710880602667818868098754032940385218433570645825669093636271530889490659179654781760170455055424708241539173126533949611204699691638706971798949702545012897235098762293125939488634461050347498547047787323711716294111876488868874024394122932138428070847613961573338179658431926269879076774660677890408197742648068220479504645363844024389363715873629665727138542560729142701304921006401419911541945843751660356328075583663725121526776853428762200929978149925167791923109874617374376189016179005417237080811388825690192955988314479694118440236041543782245857844416597144516493690001898609251506798902889300451616083104383681690703509812294066024402386439455555265918433564162040084073291821934507404766308578821950002817784338910464766324946313134758567198820655555371033783889689932526967061595844888355302550375750750012004633518721262610294059010939735668228657099185903104385537576111557340687065356210083998035198507314914176639298457400565744315172626386393091667968904530230373807903601396954703471572686706587953871271912839930073742753247148576749013717543480593035979694633862510457500747800939183592718001629535732709293883068975248628620969535782079950593217642743922659706774798386565927444676681835187690043158976640065759344156452935795451083925117856913481287843799919651030158737366911312835526773647408598367446284218636666028813149119306562167143348091666333016192311371650430603997708450770825539467775572133563775220865533132767424591605711550256279831078384725009803475370620581823950313880741300012948468471943438123906461077725213390498430764185997912377176461764518568710734074919341885095352121789549019262162979163428836544380115250195518432610662601412143225309325578619984450192667997241045692842375683995532249443311109290315164057791967548752433889961978096343627585648678701309766796672661343536196139390135175579230957838219541802451670351008393560249330200956087105127767228476945253815368068854562241447250289122573070277883387965628775912340778565166655750997492757836558364579387668981351938092085556043178372791858733718719091774312593465210937604476194644607287064933862246643007484412532498186579414424363754886525324205951446248442857874679663019241435018822903749440176953)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [109644454175810627473534302999165167634257438804688541223059521576133912198170132460017542756135185472,314022468434725911711353571370065085296550195792737017854519140947419121664629047533402112850850085284876436635757633,330047522103732358644608067,13364869760195802538687778451535725207056494826935738444878,2572472061417274668739408456663573178749339203934101650264219798010743632848107665672674760321857612917245984187953032274,41038415305645049946002198876719630127921738699908795991636158922842466996522361484599859344061030980758532107490,330042799737249488999394532,169496773159288726130318943305263230228,41038415305645049946002198876294597189049562339932946469596398598763539123243680676280699381179824293565427723708,81170641232844541230121436021582004096424517791924358577648565380278969535295248138209327988177397578983528312290,41038415305645049946002198876294597189049562339932946469596398598763539123243680595071827966289528421220259835377,35534330794537279725210520718300125527819590314733762072519109423853908294398722774391753256528689958843932059511610587327992,87982363014927772645605756847939770956172800147515748566590031594978335995264486514908359799630015805467096828689690564190930949807225000877057852419583]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 25977068945719612946858370536171300106643604904762310353363707191196651128688297907983908093680110724118281573529028795531410640391130954877386096722066799270074612401184807911786593825586628079356203298894896299709799003634496530499437086103536452780981376432194547583681396698236970758103633403092329440577476404910937781345817414661782294174113929114734532529845737354680364414200056224642032020335354734111032345086876667014411020038737683343578199018039085262040402832350588638387269575740082511083279450992384552338281155253103372344216703497430476023180433694013176271649831098751497279921057677145039602314643514471270784674321781589070048175739064514959243269631967890262579246132808866869542151081484567248302378089848985232757703507460545981041015936863996949780389277788922882627828237868848293948902562678450497696545145528925973085534164752421886623222018174133039155986264837301060620534877784124862063698193688011785548905824259314243418175658725505488755391899703161881803313636969223196766233235793794499929897701818709873181980872494051561728271792351731425756294232761568090916064181950781345465809638067704006335805056550580649769607658579934660309563234001543389757234846596074170110092071826775018941423089600384055522273212351050461144570767497922681790310285033928145299169880670490956200508019494632842295145529928317590785777891812501249590692983041673670406356244252236931525933679036835846014607246664732467696549629661082620787056719725675259729981556521944384490186402990046623342124296556970204356872889775299805160723427604449448171523522440420809723163459168011338276693865975689883340869659232876503576039318527107249541682844662086686027812000997053080065705776683273807103629712910932879619195052349796000159140701478695619054305413835956698778473595941461847533914298294265371944524837602981719287472504866414757092892736102660567230588020662300471047992427705096648310951430340154253728864228826128892045547049511097678218361733574410772867847550395105125705049462304678893841408161909776454888060760792493917868595614571393929663312140299164587569038923009418259934674439913956337593031815398238353764838932449471520324541592267736700489405278663674814611386054118782423083962947139600960902887851667539950720169309649646972641547460219095354607123316814395071710183824289813608380554053305717230946451096632409555169922397980327448614780035248837641044671382772095858716533513491185634006149801262368104537539299556819613192421881272505534172072219388419772780145396808198197446316515772420703281542128006317106452582611175289973455949702335963288877195932402264437848742967241388772972526360385714213670052374472454124102804594962466498078933591930747544525160008508530738903275025433358380399253805246540591510099139330455568645222417310562646500027894620888609)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [13364980504385576015721542045759506945040971022011119316527,2572472061417274668741869414142879174010285033405198218859323675976135554168362450787911757011105352982820476745087561267,4679299420635788317193889191300646741636845406781688598610749268930807804355392513038711832242581887453867777,175401428183083482408301623105602656685133379579732,7387815280415060154270841510026186832458262745965438868915103176961884,2572472061417274668739408456663573178749339215694898308043325189169974270844955810917003765833723633694825722208927723358,314022468434725911711887604800667090669842209794991253278941124758575491084824326050191809709304046858835192893779807,38332820853848377894517529882893909722691653067326576704197636670039156158719882073488513732991005896995757993824,314022468434725911711887604800667090669842209794991256570753708423117070532533672211063400976036879622886316008648545,21073691127130314086313234076987991480314586758628160718964488583897916525645731325287730221139965943673459287037233265225572,2572472061417274668743783258527064806767347382640568414267534380128134733803038473282477391251410752567149271924076556133,2572472061417274668743783258527064806767347382640568414267534380128134733803038473282477391251410752567149271922465943398,38332820853848377894452340255134898107489037747605119765450435715466309740518278302532629989584030718962216054631,4679299420635788317193889191300646741636845428174453096368461391048133513246860134448607369902260389238910824,314022468434725911711353571370065085296550197228381141118569969381100009394325735854347304874672379649734077115903849,314022468434725911711887604800666908448290021927579756280787765560652767774863803392028380029174529208924063209205611,2572472061417531545072912106090364085490213598984418753801063137637123968974539246519417381393102554326918489665507012460,11585384217219849898377907541966688641971486015277069502265903254531475905185481020482476711852356693093077091073783337860866464792293229,2572472061417274668739408456663573178749339203934101650264219797839101138384488681724394509775234333569582849817250475886,2384668572621614244315172125377441386110786048576243800725707484521571305658130394504277017352686011633528487867717038002980046090095,38332820853848377894452340255134898107489037572355592999819216099598634526649418516468364154185800561969160367984,21073691127130314086313234076987991480314586758628160718964488583897916525645731325287730221058836313721480970639633687883633,4679299420635788317193889191300646741636845428174453096368461391048133513246860134448607369902275785086054258,314022468434725911711921016269227262997137438998805232953401444272723814465001425485450036640471882534414961940213619,4679299420635788317193889191300646741636845428174453096368461391672663270493334012429172571589724186897133428,4679299420635788317193889191300646741636845428174453096368461391048133513247509349819289880450601682601095029,38332820853848377894452340255134898107489037747605119765450435715466309740518278302532629988845998804435137048438,314022468434725911711887604800667090669842209794991253278740257503043117300381580788649164383988771484612343789367159,2572472061417274668739408456663573178749339203934101650264219797839101138384488687168912380510249748983576559929180401528,38332820853848377894517529882893931966533472875365142418935353035953384112295886298304246717496153814346326191993,314022468434748309706689500784569714738716485225581873175085683577410115205817932086374292897923213786022917483638650,2572472061417274668739408456663573178749339203934101650264222610740871216809666685667562787609469165263968558025229315964,160032398925138033782189476850079959059665860740240271786702074792708417651105383225130491214553985083987761932369268258208686876273213026175,3644777173820909614581161570176,43384370423921481580888181498107263061917806658734889117205341410685521307327608710935435565214789740484603008243642199551875,224758949288810366002571092516200149730984951554188124278596683418038212868755430134387610582927511714067857580538611540523331463,641552246205901466607161885786836207091595093271938785157816618573743332981301910476777813868072318261046157114453897,9119521700719082401628631468308558178287008848791496757428244708730532466677531567293363643942979505200672650,314022468434725911711353571370065085296550197228381141118569969381100374859003400205620837388231132199246571048644508,172635677713451532995371601541969632436536195142381866595775691741083393453124748889896274629550649328135509143901982412119322530,4679299420635788317193889191300646741636845406781688598610744153139891929867870083610908662064444714206212004,612000741558605605010701880933193027942715777765293683353903054821722903707042909881477974486859303360912347969466298,1113222863857309863480057552283759543288372390296383200808947687017330064970269573629326433863948220608444,336450965775610769281486711917934922171675537467528916943613679563453626621701511902212176128484537320832879192069633334336139201,330333847476615261707193743153582321604,612000741558605603096723981267992605419896518565205496090496272136573573237561107239583839692823779959076791846547414,336450965775610771385817591177826983824445272347112384790757863756005217622563434060447571919588486214450913741226815032752451574,21073691127130314086313234076987991480314586758628160718964511624778221403564773580055711043567491525473806431035157903421439]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 170749117548142165703971213939208475393510533009350877588586337231102331295639621693426671144283698251269611656882613568650415122374213679054023336556095301093332014935006264520956857560325667089467453759837352948424977575524221605033911121569642293239576121227677696112547610233041460775665640963460959835319394849516522762947926500153698879673466507883890688688278466520792427372177787087152306329999041006375150171558374003842220638850169422052105739466428811531094205008387695959871793122011311232190458274047037927159583955295331652811703467426802450949677153420610049875527874621531395428661463842840265935144882905555673266713074293895044974574420361624189409021755034689093839301862115084865876024955501883284700469006381947750693744531913747049414723141292062467919050619767917662653610440101805984954136783381518720329419976871464895703892657647637556147683748494312918838615175921514125524505924770961202550248445197680701489634322191446747196855722771235089102750868145267240194209148497867124434045457671870585292808751465049333199446453005586320078987889552160259512249913271700486433342628550723603822597818185204300358250463420390678409828404447901987629770268535688310344980228345101729190948759703858614521717402412287801955335538883450597517514767728286624066801009962545132915063093715458619791266653850476780449148677028008876344536060346305477219116707852932286457406016142029702450483067604603856384315454638113779102557351528300927645256043376469111386525035988772749815657415656415678192137601517696539735017459711633826939016050643671963984797328556706426567766149040392267893627179040043006761819959821002784849810932503020259007471160820123289332475392481250067704607883356015005657108068260739247630031357063429630012462410045223535101760461834033949821187545110716314988086838458358682736701726555403016808216985859522563644651652377302722460970026718749425226502902160777835354535700736696687178572329094871611904013164714771140999167688558018053116270071456551186970130251887287139777653200789782738142088354220553703851400211378269010354526204479373835881292956841515704667227368663263045879544196971265338066428222880405857988711626089517294616570293015919578232049976193133226503084721501376391299448602468920889478045789605177263935500139509311956633222553078571757868697021664829754845941802388803290470566970356429892124505425061181050624612378331735293891457129896317626218895919598031306242646801792117895231948583242385261663562291468438388017526485295412826629996017132860659576617779940363787948337066294982359651187628669587368233994959681486967961816295793253404178074936825026441271214479220146625526541354178741585433157466190709258757437211452038211892362136177761483289979941342302688170474493154273159305122575805716819605413958497543143516429414550741488095980692523562437632515432948984004655798549136381539753033697548976646559275622400341427006617062868510977212650145493175617829936241638620698240143681403142764319320131047539184)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [314022468434725911711353571370065085296550197228381141118569969381100374859003394887086132718793319544183333782139230,9266305612142446978371724005607893552301563511864129874095448214874216859535711238892224802008619352982663521,314022468434725911711353571370065085296550195792737017854519018290905900681700278530809876675502235613589892671582565,21806581508387274287136886800699346668089413942226466436871383995886691954354881524247647989629769183087918544106587634855111315293319532,315254382392009685904249576863109834204724942693094062913390471260038071732536581638522954483339210570625000639934829,2582563900555343346927065720981400008824013604985378617117683857648773202866891687157339825824443587800439290259849720174,2582563900555343346927065720981400008399054784810668923781524156430160780512770101980661026176782444382095699986381648239,314022468434757271146548978388134494307812156155104287024501108125580850050492527694472544305756364536118287102226800,315254382392009685904182827268237305646070856371066449111889563468285834951747081331123821250535496107155081285185906,38332820853852205650104758725940951637893415226228819033261673549100041723204309897848575977743986035251625439603,291097237868849395509126418091034482651461766728053149919408423571735670214260562517842763009695306523206034068548521221549044084,4679299420636255592893909422343231976433128455335326535923231413169605080922704040707234206846238123796574581,315254382392009685904182827268237305646070856150035318133129483099580402653090354547062190978082893031477584037261686,38332820853852205950506467088395205432941986311744789543135865614628481112669655748060939003567905024560114807159,38332820853852205816986905987896464753822463370704206927295012368767242057258093914715955652890526031978380243320,38332820853852205950486095731981943753917828168249678185611365290026620378354799130781087876673545029856415297913,315254382392009685904149432099445599565504003379998916854534664619776103309058617799813256099104368060867716231311738,38332820853852205816986905986925063604228971532652671022942332642735822256664698641892355015383510653421284864379,4679299420636255572522553919729835501224628995505277437255625421239145238186331938474002699826146925500019068,315254382392009685904015932909700542752058700328327538046882746979709127377968222587054339988212964954627513230930301,314022468434757269232537712059218914065954703987732580593223803670868697426495178063582600231552278284701432537002366,315254382392009685903949183314828014245279470095045521343790661070805167111876082649079922999812433009303063535661439,2911560429999122391222473148948133677463268438289429223667926419136915310724867333321308860309263263017286869266046472409211444769154,4679299420635788317193889191300646741636845406781688598610749268930807804355392681403394206498331097521303940,114631144850737244061964525411788209852169162915322214862548637081948288382911678630991257012270132045700594898391805565767227630378981372301,4679299420635788317197868323641669671058515373082754381561803546692245699666828924122569165070561688351256988,4679299420635788317193889191300646741636845406781688598610744152783036441241384096248578870759467112261071318,2572472061417274668741596007802284281519961675770420914379598229058087999547864171983846921153207823938080232836656378352,324943303470910123775262649497780056693668399237388483318621277304563112779541471646337415394801964542498916439306042684051927551]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 22901587600673013269027965304449853538176921772697733134389702281760678106201667596989207218964627919416118970563959802181472981071922027482899384473422817526304267571599199586882944425837560533915387175298284459007282301740517685912563140358777407613571922539349481446634232267718664164130356793043754191558029977435763065739813059138986530182944476873963751562214147861038291561052361255003222249420838637280542606474547204993909282974461505376473365545934384456945910828502474397417278107033297011557547203924300530611636423379627122100541212858842544181783890626101974595645113870595485425001361789152329121465876130336412566155239093166616472856402455524231165106148884585275878315681632058655046165213332483290494979473148927300361987355203999659682637348196026403995464870160884696385327577058747644632463120585313518909016324209363021370289898954113189107354988887212266204369513274303038235160509092106391535913099168939249221220394806065426706678544509653344822572526789571629341989131658055737184780045720465660968977359753185206709195755396349541328138709330847734562847347713647504943714221215575288728265793088771414052002560269255067438493419865146883224691770215959074718884419870516364620463308754112802508143971987599248157445358402993387259623430495187642848656578679174932069202770792217102452430173353022885303781727972307986265504274846647232058796194972035697260434676845367232231380237786184015102396935195826421026298216138940610070932579130027030453340041881153005564111315154122044155534454284808406288201431303781361426514270823237410169572196250253933781168008494845852928270054107334028206695522744868433840561205750565053312985072336094462341013880240280137180747865137761987053520533597208523749141369035154557244938623206583096927005326680271935138982505569200625822829842562402627824608381960373680567379703750150544611003965523222480147605189983319306977292075004044425730115393498644676598552684370581848768387329187446213714393302109175945738720418664805927871462403013388037858982729143610940599759591903491073991182966353171799847072771308969382119009292659370057532388308135532079704013825376111810564711801376972621564902946331650119805568473523454798991754659130280860210008266418038779088493384746966828149386584122722626801048922908862989310043114881885227971619073943960969341356007756933160206317372294976978208812657542517640623817883386270233342027924873998992667426640103808999898609154996978417394926483383855063018527125233401953755979545402335133281184675661542175875847367003371279092810155292730544630760661694575279604133138841404600921039507756674623613767319438227366657940712884044644940815461033221776367203299466604189931876801582074961354880267462135787022324697965870980180639297537733318228645727301093256889889853023507165073790004212178281678112567678991455518174769405920032733603459712584430620600573628413)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [571203542558079628564192910600789754767885177378265915717993596932094231252554084780938789102554160673322,1414231471828746279243262802334212220677704295601889544694183053805303779626916464255824421371060211067738087571428129179604374106725,314022468434725911711353571370065085296550195792777461066131975649951873881797339002512210980689245677276753662423654,38944752137747086576724577092153961,571203542558079628563707176678776044714527149594432726025956948898509013697605953873025251062531099832987,27098388731363889594259614822675102,1580431701878755946094407624953704173203978832291639976,8032477999572977350579135126287017,77749396069862912301178756407665401130420180706066248812573548403171367071870834494187040914333645072767239171881866742653002942169659878726288149689005,172635677713468771674007921894798546069539984010578474247006729338300807500951722031566276431049766202947825752045977984433238711,4679299420635788317193889191300646741636845428174453096368461391048133513246860144352127684257379976363488062,11770990589344316488914010862710522215844786272656714806079,172635677713451532995078013558685626206737094726681892609757090490810264079338272946466460918083634209095606664722895877414433633,764337942757368719314377569069834272677435000656393530160570830911996157186783602987592692484494703386478481956604046996935645746847415955957123079527838676,571203542558079628563707176672442229203716482931451793990290697149430360503767103837491329572781670118375,571203542558079628563707176672442229203716480320030346510101184516039852493855350518430527904924169253865,1131140821794732297164517090528307097472899048036602387819051899585455561082995283055559205570082322363370,4679299420636255617338341138312600849387347297205213210297515980545184414444783456368658091747239956215608300,46299150691058436376474635413102764016987755810490278884273724270168994621637413021851591585520627764189171135469,3644650234838350151290476475374,4679299420635788317202344232769357750837913813318888057825720215301896474496284410718633571459602608547804143,25453227270485988334317478767718377131541503953726684356336001849919678957449624465280574964825640251943361210264117919724528,25453227270485988334317478767718377131541503953726684356336001849919262058798670592373542500320773380678399151084546067379185,3107083407041746622841489107387497208440124994351401898966797100820270317080196607795268380460941786659186779241505207282,314022468434725911711353571370065085296550195792737017854519018287912014042317481004779574166505492197370271000278003,4753998062509238272672796783604,379773929746248501462399424588652660592224518611318011933986536222873276625920465353454753057161871538898998918615205879002280950,21073691127130314086349072453853714897038109758591535897486014005430275464944688160793984650230210069661082540940691910013943,355415091552627245022274554314957724299715385533377590779776174211049232119093598300009711114769466319433021669232202993838961656,901787925682692542945914087221927716024000228185092523421674091513,983317668810997219267725900010789775116870445219115518515652618921845297585104660660421291014156252722170,592299738460408363490083757764493447400760580383904810389783215597023864860296675856331984469562807475406103774344187,1419779519067570676876573640568176201425766455326604157240553398630144359828024286275152969480294709237238304279371500501273518650364,11585384217219849898358203081299989707862755573768012302410807229825638998772313421285704730156418205636422117929086208971591793596543999]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 2475346696455055585214078781987263426408154759595290378950413137375414089885393303031578488379476992957795075136712097446467881032399825171674036545597635513424563729975133822411763187273292441406732180133188504493778518483838274054266736921042607097259180989576832734393104143290614789759232641298262656011638015881909416958548702726762711394707482400845591645681469307394550189195856580754252288552815054383341756091960384228066007206062662229560943558402370138937708594354475925394306998612692085725780987777668236268707611203505265631779010100098350596801285835576911972953220948093309992272164450977578223467752043082695492713724740493547911615352469912915956016258454065825020622407007643862202293013247252733968803448205388827615170596593564193298396499020542229272484320611354060247254969834722574672545557558332593542650183585586158390933093951391230925223365804196264875032930299806836685631070059330346996502292741501973222056160754014553347723350435687226002689422372357516374172895827336113159724269715628591292157436965920503703419215725657812930983537891217400880292198089032449305760372419241230944810743777153691014273290554441605424131566294604250961921441984259747797850256154413915227495084335849154488382137707478798864295983647623435917068109938362124896303876633988648477425860365820349991677226648829049803650750351774543807543957538351917752678791073321462403803711415638019241305768759694477981536277929058897913856936462907162374236684642804102241009730473305913169520387871210276224329422874222216183989823392933927437436222358364680371159092916597403979912921106287650370042393302504903652130137898226166086122765683325322667753647523476261817982914360211206715528895825294084395523035242324629469233685054981122679676298501507802453873149166264470566412153457927487791013929489733179917839785417303518823882939341310569823678156078105732548348999283376019435523001028233011405455961104410759787156236655117872890505231721925282492954621650738382343133180071852000188979840626398176898749569890163796364455605167687366367541035876104691970951789507423380557303826709478486201429045826344547796750072386328438893329690970495774819670658590125403681575685021982046725186128559418594681831732745917278819374570089068839027833584345882850423701554029501602799849241259454103105031820894424821276360273506762673117567227361039589095891721534582139428721915660334055577864583717770774560736154736040204810981891441328880437753428540509348283665736551967298333097999746818236073358580080817266738182904729664126124552707137145022586880913926865001934210240270928764764308121194517149682129035209817284227349401323264645038974438370184035913010831350146910905667574714425418535214458629652939878954843439694130346570226761240837497202840022051350317209626278145211357106953278357249719886338004417698385891981604218348184269859572350769851144941363311508799721745685596147837665332069542121219397852783294475674552163678437690676213657125918156317586884540)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [10739592495060834490316359224163164360608390268384219613738463705725373655781882727284591379816509424790038589291602776600465555412409536465642566733,69726994941171829658655661214897733057094296914066204407971336000493146056378825934492095040379270651,2099701067581046917718372103677,1600698262932189488634608512191921012269690061022144249436853964373047868911230073038520659154048162082099333433141698157544420143310059394414078,160032398925138033782209659296140718332061841760868715313698005380377634587424745699123729745852774949542722311610559912386060092750954608127]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 318353735493401678847426303229975306834265473039974556071540333013210613240977596698778385379799317978624465015470437488664590885099091022659908642524171272376764183357524542245295517183535613152204979253290431807545873442457986632991801820817435547728325816096682560837826881215000097799535191300087038533842356811560657500944036211107924560940243886412292719902467858160959790702277076075953275101609871154536910896160735755658181689815200483169553859823832954976929399434330482487467954081878341114878493565580207087827379252550112007490487403319000678053008174033413793601675290824015388748484946656140867397466718986538949096883535030873007995801262492838014863803587907743764393129059672905149190601930077040930944027299837545735246413437378996064382694328781323685027787407955241512115503714829707115261424212815527577115246518046684953857941718850602238354104736958124069405725504910009944954407324313048560919057319664634686485565773583195854721186558326749853570485649897313993991860529849924214850190626078626634288400871550030015790866693651225738759252035134527756035925908082516406053347690145319941884581070133570049865330832705116472666143887632432926221358291853493076759554270786495342133387491873029422945369750954237364458017332938526670486946449953891471459412915553213395680711275983921892632684746049449661530437048077816387626850450588608375820967136843304087754053818298684543061633124754403590467024643542524108633197773267900997023421505562095459801682784246649043798852490165378283341014689095055008125057378366919026645482440577874098114085443320207724929195871511724469484673989620412855756678668942829513889886533254273884090250769130803448870673744236155741990583960970033086791961009561501474028403877381327502896711004562350151711034979300675338848928809163661193219533734890997591732835910963722660429889594996372969067722321312959654115719821806498538308693887401381335689224834368393038706649751829168251350930993120412450012000840275066904674330352345126783677599869060656419482243683061525481498950571416054704262261590852488609053055317055243584120719886438376993417521530803807956382302721141414339970320733414975387213560725878316144104027672190192474064519588472500975430836053451365736150382624862182669544163107515368352428979738747841002451450542939031287532658610916192698426855323354285702571838861460067560649584574328267050332248767924593226311534600462561503341781086957535633718763739341309381785697675855807011166035797610228868224674016992762837324467933251259234240348418053391157279127619626300028848432724864697014826908037475231492987402181409478642581896818907552041200752366431723113272608092232162592345234551549159022027290943944041035628123225033748875016270183205727441488564834954357575974512961873100573532409842)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [8511596062154764362628864894396695929821081166267847217769929835018113301414308438944757854615461]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 422 s19 13824 (Replay.Compact.unpack 422 13824 45359642929982149190042176864466890832540425191289164011929163630540273033081945906147266331013244511081000129933455769593581617002601020855239753556617104211699973294885406285008323919849404632782471509717990237702913984150367002791570167445130097014054033553383835658032263447565101391446422753180293451990377880910798592646735054372407017921161685655091258766039771581447093790237956216479881296333489003767459924546426953050808866236774388769184064842804255442581879338776184454557251943034981438191545329788169673453473489974008238883322311156724293356599724418429732540251610748145413419255997606415749265657913692605583785707024476048650159871299787885774403580482065820108432902755603412447731603396985492739113765773973157931799137045558359273685374386694625133384916184324398125653608308670461265501134542905209126043529000918507800512394815516983409678832595672242875986314860652968817933934667533262115227321927454590592831502138507951017560867576121801647198959753208330905447020163980791552107222090575476910325060145980770598852493943229321892604924338542638410218864521906780869196908374664458746300215315969527189070620583837685244803505625779384412497918529808847677130775690738932070152117740488889279803140637291915243960050372328571389525857086748527322157186968289536318251583057150130733772007700559289779263818386940349007674269638842270937528629467688550632470165910819565034689303590595992581987390567023934193682790817486264502431616667873301694737163735286157034512864590332408977174048910357998585756654427253155171935284247981663929915136342037316549482407305110167182925047224693349169852288610555200345304048381237289468561302468684569062171294023597512929009172769076800820974276462756054660753093646006904462382612768193777167597797119554065220249678138407804095498056188218535364507028929972673114238798618927257005608242605104812213008225642095269308956690720047449049050409742397969834971178012588459562705725951405695356001615111600940364677902766573678159720284616845805718484552719330818179403087128457317965711250393507849942769116619869897777481733614677877013646470873911932026776454638757530614774522520050204220951161605788867496381354864064298843964184660503636875296957812530192564379869689365385842731428527297117413700387023846276268646844016503203929348526661832935937907131483467115857002049500599593136762307525085256495724706163461649895713154810198234896260190285633067139214108560)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 62419173374090228273314505726763879643854094726954627721129794348056555290632 := by
  have h := step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c)))))))))))))))))))) 14245
  rw [show get s20 14245 = 62419173374090228273314505726763879643854094726954627721129794348056555290632 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 62419173374090228273314505726763879643854094726954627721129794348056555290632)
    (b1 : f 1 = true)
    (b9 : f 9 = false)
    (b13 : f 13 = true)
    (b20 : f 20 = true)
    (b22 : f 22 = true)
    (b32 : f 32 = true)
    (b38 : f 38 = true)
    (b39 : f 39 = true)
    (b49 : f 49 = true)
    (b60 : f 60 = false)
    (b61 : f 61 = true)
    (b62 : f 62 = true)
    (b65 : f 65 = true)
    (b76 : f 76 = false)
    (b77 : f 77 = true)
    (b80 : f 80 = false)
    (b86 : f 86 = true)
    (b91 : f 91 = true)
    (b96 : f 96 = false)
    (b112 : f 112 = true)
    (b113 : f 113 = true)
    (b124 : f 124 = true)
    (b125 : f 125 = true)
    (b127 : f 127 = true) : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 256 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 62419173374090228273314505726763879643854094726954627721129794348056555290632 < 2^256 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 256, (62419173374090228273314505726763879643854094726954627721129794348056555290632 : Nat).testBit z.val → z.val=3 ∨ z.val=18 ∨ z.val=27 ∨ z.val=41 ∨ z.val=45 ∨ z.val=65 ∨ z.val=77 ∨ z.val=79 ∨ z.val=99 ∨ z.val=120 ∨ z.val=123 ∨ z.val=125 ∨ z.val=131 ∨ z.val=152 ∨ z.val=155 ∨ z.val=160 ∨ z.val=173 ∨ z.val=183 ∨ z.val=192 ∨ z.val=225 ∨ z.val=227 ∨ z.val=249 ∨ z.val=251 ∨ z.val=255 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b9,b13,b20,b22,b32,b38,b39,b49,b60,b61,b62,b65,b76,b77,b80,b86,b91,b96,b112,b113,b124,b125,b127] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1.H4 := by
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
    exact Bool.eq_false_iff.mpr (fun z => j7.mp (eq.mp z))
  have b13 : total t p u 13 = true := by
    exact unit27 (f:=total t p u) (x:=slot 12 0) (portPin (p:=p) (d:=u) (t:=t) hp 12 0 (incl (by decide)) (by decide))
  have b20 : total t p u 20 = true := by
    have eq : total t p u 20 = true ↔ (∃ i, q i = (fun h : Fin 6 => (19 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 19 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 19 (by decide)]
    exact eq.mpr (j13.mpr trivial)
  have b22 : total t p u 22 = true := by
    exact unit27 (f:=total t p u) (x:=slot 21 0) (portPin (p:=p) (d:=u) (t:=t) hp 21 0 (incl (by decide)) (by decide))
  have b32 : total t p u 32 = true := by
    have eq : total t p u 32 = true ↔ (∃ i, q i = (fun h : Fin 6 => (31 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 31 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 31 (by decide)]
    exact eq.mpr (j12.mpr trivial)
  have b38 : total t p u 38 = true := by
    have eq : total t p u 38 = true ↔ (∃ i, q i = (fun h : Fin 6 => (37 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 37 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 37 (by decide)]
    exact eq.mpr (j4.mpr trivial)
  have b39 : total t p u 39 = true := by
    have eq : total t p u 39 = true ↔ (∃ i, q i = (fun h : Fin 6 => (38 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 38 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 38 (by decide)]
    exact eq.mpr (j11.mpr trivial)
  have b49 : total t p u 49 = true := by
    exact unit27 (f:=total t p u) (x:=slot 48 0) (portPin (p:=p) (d:=u) (t:=t) hp 48 0 (incl (by decide)) (by decide))
  have b60 : total t p u 60 = false := by
    have eq : total t p u 60 = true ↔ (∃ i, q i = (fun h : Fin 6 => (59 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 59 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 59 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j5.mp (eq.mp z))
  have b61 : total t p u 61 = true := by
    exact unit27 (f:=total t p u) (x:=slot 60 0) (portPin (p:=p) (d:=u) (t:=t) hp 60 0 (incl (by decide)) (by decide))
  have b62 : total t p u 62 = true := by
    have eq : total t p u 62 = true ↔ (∃ i, q i = (fun h : Fin 6 => (61 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 61 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 61 (by decide)]
    exact eq.mpr (j2.mpr trivial)
  have b65 : total t p u 65 = true := by
    exact unit27 (f:=total t p u) (x:=slot 0 1) (portPin (p:=p) (d:=u) (t:=t) hp 0 1 (incl (by decide)) (by decide))
  have b76 : total t p u 76 = false := by
    have eq : total t p u 76 = true ↔ (∃ i, q i = (fun h : Fin 6 => (11 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 11 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 11 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j1.mp (eq.mp z))
  have b77 : total t p u 77 = true := by
    exact unit27 (f:=total t p u) (x:=slot 12 1) (portPin (p:=p) (d:=u) (t:=t) hp 12 1 (incl (by decide)) (by decide))
  have b80 : total t p u 80 = false := by
    have eq : total t p u 80 = true ↔ (∃ i, q i = (fun h : Fin 6 => (15 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 15 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 15 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j9.mp (eq.mp z))
  have b86 : total t p u 86 = true := by
    exact unit27 (f:=total t p u) (x:=slot 21 1) (portPin (p:=p) (d:=u) (t:=t) hp 21 1 (incl (by decide)) (by decide))
  have b91 : total t p u 91 = true := by
    have eq : total t p u 91 = true ↔ (∃ i, q i = (fun h : Fin 6 => (26 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 26 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 26 (by decide)]
    exact eq.mpr (j8.mpr trivial)
  have b96 : total t p u 96 = false := by
    have eq : total t p u 96 = true ↔ (∃ i, q i = (fun h : Fin 6 => (31 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 31 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 31 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j10.mp (eq.mp z))
  have b112 : total t p u 112 = true := by
    have eq : total t p u 112 = true ↔ (∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 47 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 47 (by decide)]
    exact eq.mpr (j3.mpr trivial)
  have b113 : total t p u 113 = true := by
    exact unit27 (f:=total t p u) (x:=slot 48 1) (portPin (p:=p) (d:=u) (t:=t) hp 48 1 (incl (by decide)) (by decide))
  have b124 : total t p u 124 = true := by
    have eq : total t p u 124 = true ↔ (∃ i, q i = (fun h : Fin 6 => (59 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 59 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 59 (by decide)]
    exact eq.mpr (j6.mpr trivial)
  have b125 : total t p u 125 = true := by
    exact unit27 (f:=total t p u) (x:=slot 60 1) (portPin (p:=p) (d:=u) (t:=t) hp 60 1 (incl (by decide)) (by decide))
  have b127 : total t p u 127 = true := by
    have eq : total t p u 127 = true ↔ (∃ i, q i = (fun h : Fin 6 => (62 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 62 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 62 (by decide)]
    exact eq.mpr (j0.mpr trivial)
  exact block27 (total t p u) result b1 b9 b13 b20 b22 b32 b38 b39 b49 b60 b61 b62 b65 b76 b77 b80 b86 b91 b96 b112 b113 b124 b125 b127
