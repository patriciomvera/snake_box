import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H4_R1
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

theorem bLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 638797008801739530532833755139) (.fork (leaf 4210947) (leaf 4243715))) (.fork (.fork (leaf 4268551) (leaf 4276483)) (.fork (leaf 4309251) (leaf 4342019)))) (.fork (.fork (.fork (leaf 4366867) (leaf 4374787)) (.fork (leaf 4399639) (leaf 37934560485379))) (.fork (.fork (leaf 643768717489364360317315907589) (leaf 4243717)) (.fork (leaf 4276485) (leaf 4309253))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide))⟩⟩⟩,⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 5 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 10, 34] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4342021) (leaf 21441080778755)) (.fork (leaf 39033669476355) (leaf 21442020302851))) (.fork (.fork (leaf 39034206347267) (leaf 648721082183211673325238550535)) (.fork (leaf 4210951) (leaf 4374791)))) (.fork (.fork (.fork (leaf 13745036271623) (leaf 40133315338247)) (.fork (leaf 40133852209159) (leaf 13745036271621))) (.fork (.fork (leaf 40133315338245) (leaf 40133852209157)) (.fork (leaf 40133852274697) (leaf 18143619719177))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 19] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 19] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 35] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 3 [4, 7, 11, 19, 35, 67] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 2 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 2 0 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 36] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [4, 8, 12, 16] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 48933166587913) (leaf 14844279480323)) (.fork (leaf 14844413698051) (leaf 41233498071043))) (.fork (.fork (leaf 24740152582149) (leaf 42334217707533)) (.fork (leaf 42334217674757) (leaf 25839664226311)))) (.fork (.fork (.fork (leaf 43431850270727) (leaf 43432789811215)) (.fork (leaf 43433863553039) (leaf 43433863536647))) (.fork (.fork (leaf 668530540958600925356459376646) (leaf 4260111)) (.fork (leaf 673482905652448238364382035976) (leaf 673482905652448238364382052360))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [4, 12, 36, 44] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [3, 23, 39] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 1 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 673482905652448238364382052364) (leaf 673482905652448230117843501064)) (.fork (leaf 673482905652376172523805573128) (leaf 4227345))) (.fork (.fork (leaf 4260113) (leaf 4292881)) (.fork (leaf 4309265) (leaf 4342033)))) (.fork (.fork (.fork (leaf 15944596496389) (leaf 29139004497941)) (.fork (leaf 29138736029701) (leaf 46730922074117))) (.fork (.fork (leaf 46732801155093) (leaf 46732801122309)) (.fork (leaf 683387635040142859982180859908) (leaf 31339638366229))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 42] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 14, 2, 26, 42, 74] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [10, 12, 26, 28] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 48933971894293) (leaf 4325653)) (.fork (leaf 30238650343447) (leaf 30238247673863))) (.fork (.fork (leaf 47830433718279) (leaf 47832447000599)) (.fork (leaf 31339772583959) (leaf 65426780774423)))) (.fork (.fork (.fork (leaf 18143619751945) (leaf 693292364427837485998026162184)) (.fork (leaf 693292364427837485998026178568) (leaf 693292364427837482149534138376))) (.fork (.fork (leaf 693292364427837485998026178580) (leaf 693292364427729395758477246472)) (.fork (leaf 693292363247137775041065943048) (leaf 4227353))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [10, 12, 42, 44] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 3 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 27, 28] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [11, 27, 43, 59] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4276505) (leaf 4325657)) (.fork (leaf 4342041) (leaf 4374809))) (.fork (.fork (leaf 85214231765019) (leaf 85214097530891)) (.fork (leaf 85216110813211) (leaf 85218258296859)))) (.fork (.fork (.fork (leaf 85218258313243) (leaf 698225385127853240133640929290)) (.fork (leaf 4210971) (leaf 4292891))) (.fork (.fork (leaf 4325659) (leaf 4342043)) (.fork (leaf 18143888236565) (leaf 18143888236557))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [14, 29, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 6] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 51129237069845) (leaf 17044242358287)) (.fork (leaf 18144022437905) (leaf 18143888220177))) (.fork (.fork (leaf 713101823203226734181224775696) (leaf 4374817)) (.fork (leaf 54428308889603) (leaf 54428443107331)))) (.fork (.fork (.fork (leaf 54429248413699) (leaf 29140078338053)) (.fork (leaf 55528894341157) (leaf 30239724199943))) (.fork (.fork (leaf 56628540203047) (leaf 727958917284660587363893002246)) (.fork (leaf 4260135) (leaf 4358439))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 10, 46] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 7] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 8, 32, 48, 80] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 15 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [18, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [19, 1, 49] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [25, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 3] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 51] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 19 [20, 17, 23, 3, 51, 83] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 58827026571307) (leaf 95111044505643)) (.fork (leaf 95110776053797) (leaf 95111849812011))) (.fork (.fork (leaf 95111044505637) (leaf 95111849844781)) (.fork (leaf 95111044505613) (leaf 95115071070253)))) (.fork (.fork (.fork (leaf 95111849812005) (leaf 95110776004621)) (.fork (leaf 95111849811981) (leaf 95115071168557))) (.fork (.fork (leaf 95115071037453) (leaf 747768376060085867642511212558)) (.fork (leaf 747768376060085868192602570766) (leaf 747768376060085868192602603534))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 53] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 18, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 30, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31, 7, 55, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 747768376060085868192602603558) (leaf 4358447)) (.fork (leaf 26941189365777) (leaf 32439284441139))) (.fork (.fork (leaf 63225610018867) (leaf 98414008655923)) (.fork (leaf 31339772813363) (leaf 64324987412501)))) (.fork (.fork (.fork (leaf 99509359501333) (leaf 99513654517813)) (.fork (leaf 99513654485013) (leaf 762625470141591779518863147028))) (.fork (.fork (leaf 762625470141591777869394378772) (leaf 762625470141573763470884896788)) (.fork (leaf 762625470141591779518863261716) (leaf 762625470141591779518863261732))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 29] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 57] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 25 [27, 57, 89] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 27, 28] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 26 [25, 10, 58] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 26 [25, 10, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 18, 10, 58, 90] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 30, 18, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 18, 10, 58, 90] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 58, 90] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 34638441930775)) (.fork (leaf 34638307680279) (leaf 30239992635415))) (.fork (.fork (leaf 767577834835439090877182820374) (leaf 767577834835439091427274178582)) (.fork (leaf 767577834835439091427274276886) (leaf 767577834835439091427274276902)))) (.fork (.fork (.fork (leaf 4210999) (leaf 4358455)) (.fork (leaf 31339772813337) (leaf 66524279136309))) (.fork (.fork (leaf 66524279136281) (leaf 66524279119897)) (.fork (leaf 33539064504365) (leaf 33538661785629))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 11] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 11] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 19, 11] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 11, 59, 91] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 26 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 12, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 26, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 69823216705591)) (.fork (leaf 34638307647519) (leaf 69823216672815))) (.fork (.fork (leaf 4399639) (leaf 54430456635395)) (.fork (leaf 54430590853123) (leaf 54430859288579)))) (.fork (.fork (.fork (leaf 54431396159491) (leaf 46734412161093)) (.fork (leaf 55530505183301) (leaf 42336097181701))) (.fork (.fork (leaf 46734143692805) (leaf 46734412128261)) (.fork (leaf 44535388905541) (leaf 51132995575877))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 63] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 15] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 63] (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [35, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 38, 40] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [34, 38, 42, 46] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 47834058006599) (leaf 56630151028807)) (.fork (leaf 43435608825863) (leaf 56630687899719))) (.fork (.fork (leaf 47833655336967) (leaf 807196751205662006868798095366)) (.fork (leaf 44535523123271) (leaf 4211015)))) (.fork (.fork (.fork (leaf 4260167) (leaf 57729259987013)) (.fork (leaf 57729259970569) (leaf 812149115899509319876720754696))) (.fork (.fork (leaf 812149115899509319876720771080) (leaf 812149115899509316028228730888)) (.fork (leaf 812149115899473287231209766920) (leaf 812149115309177476872504115208))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 51] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 3] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 35 [33, 39, 43, 51, 3, 99] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 39, 40] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 52] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 36 [34, 52, 4] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 812149115899509319876720771140) (leaf 66527500640329)) (.fork (leaf 4227401) (leaf 4260169))) (.fork (.fork (leaf 4276553) (leaf 4309321)) (.fork (leaf 4342089) (leaf 4391241)))) (.fork (.fork (.fork (leaf 50033081294923) (leaf 58829174317131)) (.fork (leaf 44535523156043) (leaf 51132458688581))) (.fork (.fork (leaf 822053845287203943693542785036) (leaf 822053845287203942044074016780)) (.fork (leaf 822053845287203943693542834188) (leaf 822053845287149898848545570828))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [36, 44, 52, 60] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 37 [38, 39, 45] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 37 [38, 39, 53] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [37, 38, 39, 40] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 54, 6, 102] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 822053844696854088489839919116) (leaf 822053845287203943693542834244)) (.fork (leaf 4227405) (leaf 4243789))) (.fork (.fork (leaf 4292941) (leaf 4342093)) (.fork (leaf 43435743043599) (leaf 827006209981051255051862458382)))) (.fork (.fork (.fork (leaf 827006209981051255601953816590) (leaf 827006209981051255601953849358)) (.fork (leaf 827006209980988204657079271438) (leaf 827006209390692394298373619726))) (.fork (.fork (leaf 827006209981051255601953849414) (leaf 69826438225999)) (.fork (leaf 4342095) (leaf 4391247))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 7] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47, 55, 7, 103] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 55, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [39, 47, 55, 63] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 44535523156041) (leaf 44535523155985)) (.fork (leaf 44535523123217) (leaf 44535388905489))) (.fork (.fork (leaf 836910939368709852820780105746) (leaf 4211027)) (.fork (leaf 4276563) (leaf 841863304062557166928214392852)))) (.fork (.fork (.fork (leaf 841863304062539150880236142612) (leaf 841863304062557166928214507588)) (.fork (leaf 846815668756404478836625424406) (leaf 846815667870933741150711365654))) (.fork (.fork (leaf 846815668756404478836625522758) (leaf 846786653651262990050518417430)) (.fork (leaf 4211031) (leaf 48934106603545))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 41 [42, 45, 33, 57, 9, 105] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 2 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 34, 58, 10, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 11, 107] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 11] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 42 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 66526426882121) (leaf 48934106505241)) (.fork (leaf 66526426882073) (leaf 66526426865737))) (.fork (.fork (leaf 48933972287513) (leaf 66526426865689)) (.fork (leaf 66526426767385) (leaf 51133398278171)))) (.fork (.fork (.fork (leaf 67626206978075) (leaf 67626072694811)) (.fork (leaf 67626072629275) (leaf 68725718605901))) (.fork (.fork (leaf 68725718556749) (leaf 51132995575837)) (.fork (leaf 69825364451415) (leaf 69825364418639))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 60, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 41, 13] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 38, 62] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [45, 43, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 63] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 69825364418591) (leaf 4366867)) (.fork (leaf 876496006111077417330701516834) (leaf 4243811))) (.fork (.fork (leaf 4276579) (leaf 4358499)) (.fork (leaf 4391267) (leaf 881482221023039860632889884708)))) (.fork (.fork (.fork (leaf 4243813) (leaf 4358501)) (.fork (leaf 57731273482279) (leaf 66527500755017))) (.fork (.fork (leaf 66527500738633) (leaf 59930564993069)) (.fork (leaf 59930162339885) (leaf 68726792233005))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [43, 63, 15] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 49 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 36] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 38, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 69826438324303) (leaf 69826438291535)) (.fork (leaf 69826438094895) (leaf 4334095))) (.fork (.fork (leaf 65428660183123) (leaf 67627683438675)) (.fork (leaf 66528306159701) (leaf 66528306159669)))) (.fork (.fork (.fork (leaf 68727597867093) (leaf 68727597867061)) (.fork (leaf 66528306045013) (leaf 66528306044981))) (.fork (.fork (leaf 66528305913909) (leaf 68727329300533)) (.fork (leaf 70926889590901) (leaf 66528440377399))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [53, 63, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [51, 63, 39] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [59, 49, 41] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 26] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [58, 60, 62, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 27] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 69827109511255) (leaf 69827109511223)) (.fork (leaf 66528440148023) (leaf 69826975260727))) (.fork (.fork (leaf 69826975031351) (leaf 70927023808631)) (.fork (leaf 931005867666333555936184696888) (leaf 931005867666333557035696324664)))) (.fork (.fork (.fork (leaf 931005867408065628105368862776) (leaf 931005867666333557036501631032)) (.fork (leaf 931005867666333557036501762104) (leaf 931005867666333557036501762136))) (.fork (.fork (leaf 4227449) (leaf 4260217)) (.fork (leaf 4276601) (leaf 4301323))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [57, 63, 27] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [63, 43, 27] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [59, 60, 63, 64] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4325753) (leaf 4358521)) (.fork (leaf 4391289) (leaf 69827377979507))) (.fork (.fork (leaf 69827377979499) (leaf 69827377979483)) (.fork (leaf 69827377979451) (leaf 137997233135739)))) (.fork (.fork (.fork (leaf 137997098901619) (leaf 137997098901611)) (.fork (leaf 137997098901563) (leaf 69827243696219))) (.fork (.fork (leaf 69827243696187) (leaf 137997233119347)) (.fork (leaf 69827243630683) (leaf 69827243630651))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 53] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 45] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 29, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 45] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 45] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 29] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 137997233119339) (leaf 137997233119323)) (.fork (leaf 137997233119291) (leaf 70927023841403))) (.fork (.fork (leaf 70926889607261) (leaf 68727732084829)) (.fork (leaf 940910596906454227163330347068) (leaf 4227453)))) (.fork (.fork (.fork (leaf 4268551) (leaf 4292989)) (.fork (leaf 70927023825007) (leaf 70927023824991))) (.fork (.fork (leaf 70927023824959) (leaf 945862961526514563876414799934)) (.fork (leaf 4211071) (leaf 4235779))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 29, 125] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 63, 64] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 46] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 0 (by decide))⟩⟩⟩,⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 2 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 55] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 47] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 31] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4260223) (leaf 70927023841401)) (.fork (leaf 80823031193603) (leaf 80823165411331))) (.fork (.fork (leaf 955748349207967563039883952259) (leaf 4407683)) (.fork (leaf 4432411) (leaf 4440451)))) (.fork (.fork (.fork (leaf 4465183) (leaf 4473219)) (.fork (leaf 4497955) (leaf 4505987))) (.fork (.fork (leaf 4538755) (leaf 4571523)) (.fork (leaf 77524764762243) (leaf 81922811273347))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 62 0 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 73, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide))⟩⟩⟩,⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 70] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 74] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 108311090339971) (leaf 960700713901814876047806603268)) (.fork (leaf 78624276406403) (leaf 91818415939715))) (.fork (.fork (leaf 91818818592899) (leaf 92918464454791)) (.fork (leaf 110512261111943) (leaf 92918464454789)))) (.fork (.fork (.fork (leaf 110512261111941) (leaf 970605442699177659059233914888)) (.fork (leaf 128106594902153) (leaf 4424073))) (.fork (.fork (leaf 4456841) (leaf 85221614641283)) (.fork (leaf 85221748859011) (leaf 94018647187587))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 98] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 66 [68, 70, 74, 82, 98, 2] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 84] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 84, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 100, 4] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 3 1 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 3 1 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 111610833232003) (leaf 95117487743109)) (.fork (leaf 95118293082253) (leaf 95118293049477))) (.fork (.fork (leaf 980510172086854270676569718796) (leaf 4440461)) (.fork (leaf 4489613) (leaf 87420906365063)))) (.fork (.fork (.fork (leaf 96216999387271) (leaf 113809185431687)) (.fork (leaf 113810124972175) (leaf 113811198713999))) (.fork (.fork (leaf 985462537371051437238592258062) (leaf 4407695)) (.fork (leaf 4456847) (leaf 114908697043081))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [66, 78, 86] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 70 [69, 72, 66, 78, 102, 6] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 5 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 5 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 104] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 990414902064898750246514917392) (leaf 990414902064898750246649135120)) (.fork (leaf 990414902064898750246649167888) (leaf 990414902064831194602836918288))) (.fork (.fork (leaf 990414901474535384244131266576) (leaf 990405230067978467210733617168)) (.fork (leaf 123709085196433) (leaf 4424081)))) (.fork (.fork (.fork (leaf 4456849) (leaf 4489617)) (.fork (leaf 4506001) (leaf 4538769))) (.fork (.fork (leaf 4571537) (leaf 85222151577731)) (.fork (leaf 85222285795459) (leaf 98416693764227))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [72, 80, 104, 112] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 116008879808643) (leaf 117108525670533)) (.fork (leaf 1000319630567095617528907464724) (leaf 4473237))) (.fork (.fork (leaf 4522389) (leaf 4571541)) (.fork (leaf 87421711769627) (leaf 86322065858587)))) (.fork (.fork (.fork (leaf 102814874558491) (leaf 120407060602907)) (.fork (leaf 87421577486363) (leaf 102814740275227))) (.fork (.fork (leaf 120409073868827) (leaf 1015176725534081272640691126410)) (.fork (leaf 4407707) (leaf 4440475))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [78, 66, 106] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 77 [78, 93, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 77 [73, 93, 13] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 77 [93, 109, 13] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4489627) (leaf 4522395)) (.fork (leaf 4538779) (leaf 4571547))) (.fork (.fork (leaf 88521223397525) (leaf 121506840682651)) (.fork (leaf 1020129090227928585098253926428) (leaf 4489629)))) (.fork (.fork (.fork (leaf 4571549) (leaf 105014166282395)) (.fork (leaf 105014032031887) (leaf 122608365592731))) (.fork (.fork (leaf 106113677910161) (leaf 123705863954577)) (.fork (leaf 123708011454623) (leaf 106113677893777))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 74] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 13 1 2 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 13 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 95] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 95, 111] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 96, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 96] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 123705863938193) (leaf 123708011454621)) (.fork (leaf 123708011454609) (leaf 123708011454497))) (.fork (.fork (leaf 141302345244833) (leaf 124805644050563)) (.fork (leaf 124805778268291) (leaf 124806046703747)))) (.fork (.fork (.fork (leaf 99517413531813) (leaf 95119098552453)) (.fork (leaf 125905692598437) (leaf 96218610196615))) (.fork (.fork (leaf 127005338443943) (leaf 1044890913106887354177939357734)) (.fork (leaf 4407719) (leaf 101716168335525))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 96, 112] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [96, 112, 16] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [80, 96, 112, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 66] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 114] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 83 [81, 87, 91, 67, 115, 19] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 92919941079177) (leaf 128104447402149)) (.fork (leaf 101716168335497) (leaf 128105521160359))) (.fork (.fork (leaf 101716168319113) (leaf 128104447385737)) (.fork (leaf 128105521160329) (leaf 1049843277800734667185862017064)))) (.fork (.fork (.fork (leaf 1049843277800734667185996234792) (leaf 1049843277800703140339202981928)) (.fork (leaf 1049843277505555235159850156072) (leaf 1049843277800734667185996464168))) (.fork (.fork (leaf 1049828770395719859609753681960) (leaf 4424105)) (.fork (leaf 4456873) (leaf 4473257))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 68] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 116] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 84 [83, 92, 68] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 84 [83, 92, 116] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 84 [82, 92, 68] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 84 [82, 68, 116] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 84 [92, 68, 116] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 88, 92, 68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 4555177)) (.fork (leaf 4571561) (leaf 1054795642494563965795006758954))) (.fork (.fork (leaf 4506027) (leaf 4555179)) (.fork (leaf 130303739125805) (leaf 97318390243373)))) (.fork (.fork (.fork (leaf 103915728511021) (leaf 97318390046765)) (.fork (leaf 130304007577645) (leaf 103915460010029))) (.fork (.fork (leaf 95118829920301) (leaf 130303739076653)) (.fork (leaf 103915459813421) (leaf 130304812884013))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 85 [87, 81, 93, 69, 117, 21] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 20 1 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 94, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 1059748007188411278803332268172)) (.fork (leaf 4440493) (leaf 105015105904807))) (.fork (.fork (leaf 131403384971431) (leaf 131404458746027)) (.fork (leaf 105015105872015) (leaf 131404458746023)))) (.fork (.fork (.fork (leaf 131404458745999) (leaf 1064700371882249584611865772078)) (.fork (leaf 1064700371365736244199323451438) (leaf 1064685864255900868649226977326))) (.fork (.fork (leaf 4407727) (leaf 97318524526761)) (.fork (leaf 106114751783085) (leaf 97318524526737))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 119] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 119] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 119] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 119] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 132503030849709) (leaf 106114751766697)) (.fork (leaf 97318390276241) (leaf 132503030833321))) (.fork (.fork (leaf 106114751766673) (leaf 132504104607917)) (.fork (leaf 132503030833297) (leaf 1079557465668652625654730358836)))) (.fork (.fork (.fork (leaf 1079557465668639113206580805684) (leaf 1079557465668652625655670014004)) (.fork (leaf 1079540540559590555808458506292) (leaf 4473269))) (.fork (.fork (leaf 106115288703145) (leaf 136902151184553)) (.fork (leaf 105015911211163) (leaf 138001528610971))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 26] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [96, 84, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [95, 85, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 138001260109979) (leaf 138001260044443)) (.fork (leaf 106115557187757) (leaf 139100906021037))) (.fork (.fork (leaf 106115557138605) (leaf 106115557073053)) (.fork (leaf 139101174472877) (leaf 139100905971885)))) (.fork (.fork (.fork (leaf 139100905906333) (leaf 106115691405487)) (.fork (leaf 106115691307167) (leaf 1104319288879598739917588643902))) (.fork (.fork (leaf 4407743) (leaf 4456895)) (.fork (leaf 4489663) (leaf 4522431))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [89, 77, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 93 [85, 77, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 96, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 86, 126] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 78] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [86, 78, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 95 [93, 91, 87, 79, 127, 31] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 30 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 30 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 30 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 30 1 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4555199) (leaf 106115691421881)) (.fork (leaf 106115691389089) (leaf 1109271653573446052925511303232))) (.fork (.fork (leaf 1109271653573455060124766044224) (leaf 1109271653573455062323789299776)) (.fork (leaf 1109271653573455062324326170688) (leaf 1109271653573455062324326301760)))) (.fork (.fork (.fork (leaf 1109252612881106658073752371264) (leaf 4424129)) (.fork (leaf 4456897) (leaf 4489665))) (.fork (.fork (leaf 4522433) (leaf 4571585)) (.fork (leaf 4596271) (leaf 124808194449539))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 30 1 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 80] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 88, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1119166711812874212685653246020) (leaf 4424133)) (.fork (leaf 4440517) (leaf 4473285))) (.fork (.fork (leaf 1134023806189555049689116655690) (leaf 4538827)) (.fork (leaf 131405532684431) (leaf 131406606491791)))) (.fork (.fork (.fork (leaf 1143928535577249675704961974350) (leaf 1143923699357457876775989264462)) (.fork (leaf 123710025113807) (leaf 132507191877839))) (.fork (.fork (leaf 132506252353743) (leaf 123709085573265)) (.fork (leaf 132505178595473) (leaf 132506252353741))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 114, 66, 34] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 2 (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 101 [102, 97, 109, 117, 69, 37] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [99, 119, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [111, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 111, 112] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 119, 120] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 132506252353737) (leaf 132506252353681)) (.fork (leaf 141303419248849) (leaf 120410953392339))) (.fork (.fork (leaf 134704738771093) (leaf 1158785629363652716748094996564)) (.fork (leaf 1158785629363652716749034520660) (leaf 1158778375661147563935220793428)))) (.fork (.fork (.fork (leaf 123709890961621) (leaf 1163737993836125587323841855574)) (.fork (leaf 123710025179351) (leaf 123709622509781))) (.fork (.fork (leaf 123709622493385) (leaf 121510733373595)) (.fork (leaf 138003542139035) (leaf 138003676356763))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [104, 112, 120, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 105 [106, 107, 109] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 106 [108, 122, 74] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 110, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 101, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 139103322218715) (leaf 139103322218709)) (.fork (leaf 139103322218653) (leaf 1178595087880760525202285363292))) (.fork (.fork (leaf 4587997) (leaf 123710025195735)) (.fork (leaf 123710025195727) (leaf 123710025162959)))) (.fork (.fork (.fork (leaf 123710025162911) (leaf 123710025097375)) (.fork (leaf 123710025179297) (leaf 123709890961617))) (.fork (.fork (leaf 123709890896033) (leaf 123709622460577)) (.fork (leaf 1188499817268446144018875940960) (leaf 1188499817268455151218130681952))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102, 126, 78, 46] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 80] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 112 [110, 104, 80] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 112 [108, 104, 80] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1188499817268455153417153937504) (leaf 1188499817268455153417690808416)) (.fork (leaf 1188499817268455153417691201632) (leaf 4522465))) (.fork (.fork (leaf 4538849) (leaf 4563499)) (.fork (leaf 4588001) (leaf 133606166782051)))) (.fork (.fork (.fork (leaf 1193447346517305449837751713954) (leaf 4407779)) (.fork (leaf 4440547) (leaf 4473315))) (.fork (.fork (leaf 4506083) (leaf 4555235)) (.fork (leaf 4588003) (leaf 134705544192197))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 121, 49] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 122, 98] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 131407277777123) (leaf 131407143526567)) (.fork (leaf 132506789404841) (leaf 132506789388457))) (.fork (.fork (leaf 136905372803241) (leaf 132506789159081)) (.fork (leaf 138004750229731) (leaf 138004481728683)))) (.fork (.fork (.fork (leaf 132507057873069) (leaf 132507057823917)) (.fork (leaf 139104396091565) (leaf 139104127590573))) (.fork (.fork (leaf 132507192090831) (leaf 132507192090799)) (.fork (leaf 132507192058063) (leaf 132507192058031))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 83] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 132507191861423) (leaf 1223161534422098876556561989742)) (.fork (leaf 4456943) (leaf 4506095))) (.fork (.fork (leaf 4588015) (leaf 132507192107217)) (.fork (leaf 132507057856721) (leaf 1228113899115946189564484649072)))) (.fork (.fork (.fork (leaf 1228113899115955196763739390064) (leaf 1228113899115955198962762645616)) (.fork (leaf 1228113899115955198964373258352) (leaf 1228113899115955198964373520496))) (.fork (.fork (leaf 4424177) (leaf 4456945)) (.fork (leaf 4489713) (leaf 4506097))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 119 [117, 115, 127, 103, 87, 55] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 3 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 104] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 104] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4530727) (leaf 4555249)) (.fork (leaf 4588017) (leaf 138005152948451))) (.fork (.fork (leaf 134706483716307) (leaf 134706483716275)) (.fork (leaf 138005018599603) (leaf 139104664576213)))) (.fork (.fork (.fork (leaf 139104664576181) (leaf 134706483601589)) (.fork (leaf 139104664461525) (leaf 139104664461493))) (.fork (.fork (leaf 139104664330421) (leaf 1238015001726190974494014079092)) (.fork (leaf 1238016210762704572061983604852) (leaf 4424181))))) :=
  ⟨⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 113, 105] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 113, 89] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 126, 106] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 126, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 106, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 114, 106, 90, 58] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4473333) (leaf 4522485)) (.fork (leaf 4497955) (leaf 139105067229403))) (.fork (.fork (leaf 139105067229371) (leaf 139105067229307)) (.fork (leaf 139105067163867) (leaf 139105067163771)))) (.fork (.fork (.fork (leaf 139105067032699) (leaf 139105066770555)) (.fork (leaf 1257824460501553204927940493436) (leaf 4424189))) (.fork (.fork (leaf 4440573) (leaf 4465183)) (.fork (leaf 4522493) (leaf 4555261))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 3 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 109] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 93] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 109] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4432411) (leaf 141304224751809)) (.fork (leaf 141304224686305) (leaf 141304224686273))) (.fork (.fork (leaf 141304224555201) (leaf 141303956250817)) (.fork (leaf 141303956119745) (leaf 141303419248833)))) (.fork (.fork (.fork (leaf 1089541) (leaf 1105927)) (.fork (leaf 1122313) (leaf 1155085))) (.fork (.fork (leaf 1171471) (leaf 1220629)) (.fork (leaf 1286173) (leaf 1302559))))) :=
  ⟨⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide))⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 1 (by decide)),(Wedge.Fifth.gone h fit 2 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 3 (by decide)),(Wedge.Fifth.gone h fit 5 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 6 (by decide)),(Wedge.Fifth.gone h fit 9 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 13 (by decide)),(Wedge.Fifth.gone h fit 14 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1318945) (leaf 1351717)) (.fork (leaf 1368103) (leaf 1400875))) (.fork (.fork (leaf 1515577) (leaf 1531963)) (.fork (leaf 1548349) (leaf 1564735)))) (.fork (.fork (.fork (leaf 1613893) (leaf 1630279)) (.fork (leaf 1646665) (leaf 1663051))) (.fork (.fork (leaf 1679437) (leaf 1695823)) (.fork (leaf 1712209) (leaf 1728595))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 15 (by decide)),(Wedge.Fifth.gone h fit 17 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 18 (by decide)),(Wedge.Fifth.gone h fit 20 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 27 (by decide)),(Wedge.Fifth.gone h fit 28 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 29 (by decide)),(Wedge.Fifth.gone h fit 30 (by decide))⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 33 (by decide)),(Wedge.Fifth.gone h fit 34 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 35 (by decide)),(Wedge.Fifth.gone h fit 36 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 37 (by decide)),(Wedge.Fifth.gone h fit 38 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 39 (by decide)),(Wedge.Fifth.gone h fit 40 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1777753) (leaf 1810525)) (.fork (leaf 1826911) (leaf 1843297))) (.fork (.fork (leaf 1876069) (leaf 1892455)) (.fork (leaf 1908841) (leaf 1941613)))) (.fork (.fork (.fork (leaf 1957999) (leaf 1990771)) (.fork (leaf 2007157) (leaf 2023543))) (.fork (.fork (leaf 2039929) (leaf 2072701)) (.fork (leaf 2105473) (leaf 137998441078801))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 43 (by decide)),(Wedge.Fifth.gone h fit 45 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 46 (by decide)),(Wedge.Fifth.gone h fit 47 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 49 (by decide)),(Wedge.Fifth.gone h fit 50 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 51 (by decide)),(Wedge.Fifth.gone h fit 53 (by decide))⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 54 (by decide)),(Wedge.Fifth.gone h fit 56 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 57 (by decide)),(Wedge.Fifth.gone h fit 58 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 59 (by decide)),(Wedge.Fifth.gone h fit 61 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 63 (by decide)),(uniqueC h sub rfl (by decide) 7 60 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 138000454344751) (leaf 9663807499)) (.fork (leaf 9664815120) (leaf 1204363))) (.fork (.fork (leaf 11677319179) (leaf 12080021515)) (.fork (leaf 12080734260) (leaf 12214255627)))) (.fork (.fork (.fork (leaf 12214951990) (leaf 12885426187)) (.fork (leaf 12886040640) (leaf 13825064971))) (.fork (.fork (leaf 13825564750) (leaf 14227767307)) (.fork (leaf 16107044875) (leaf 16107266160))))) :=
  ⟨⟨⟨⟨(uniqueC h sub rfl (by decide) 22 60 (by decide)),(jointC h 4 0 7 0 (by decide))⟩,⟨(jointC h 4 1 7 0 (by decide)),(jointC h 4 1 8 1 (by decide))⟩⟩,⟨⟨(jointC h 4 0 22 0 (by decide)),(jointC h 4 0 25 0 (by decide))⟩,⟨(jointC h 4 1 25 0 (by decide)),(jointC h 4 0 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 4 1 26 0 (by decide)),(jointC h 4 0 31 0 (by decide))⟩,⟨(jointC h 4 1 31 0 (by decide)),(jointC h 4 0 38 0 (by decide))⟩⟩,⟨⟨(jointC h 4 1 38 0 (by decide)),(jointC h 4 0 41 0 (by decide))⟩,⟨(jointC h 4 0 55 0 (by decide)),(jointC h 4 1 55 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 16912449547) (leaf 16912572540)) (.fork (leaf 9866182672) (leaf 9663963152))) (.fork (.fork (leaf 10939924496) (leaf 95667175669776)) (.fork (leaf 98965710602256) (leaf 100065222246416)))) (.fork (.fork (.fork (leaf 105562780467216) (leaf 9664225296)) (.fork (leaf 13087408144) (leaf 113259361976336))) (.fork (.fork (leaf 116557896908816) (leaf 131951059927056)) (.fork (leaf 138548129792016) (leaf 1335443))))) :=
  ⟨⟨⟨⟨(jointC h 4 0 61 0 (by decide)),(jointC h 4 1 61 0 (by decide))⟩,⟨(jointC h 7 0 8 1 (by decide)),(jointC h 7 0 16 0 (by decide))⟩⟩,⟨⟨(jointC h 7 0 16 1 (by decide)),(jointC h 7 0 22 0 (by decide))⟩,⟨(jointC h 7 0 25 0 (by decide)),(jointC h 7 0 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 7 0 31 0 (by decide)),(jointC h 7 0 32 0 (by decide))⟩,⟨(jointC h 7 0 32 1 (by decide)),(jointC h 7 0 38 0 (by decide))⟩⟩,⟨⟨(jointC h 7 0 41 0 (by decide)),(jointC h 7 0 55 0 (by decide))⟩,⟨(jointC h 7 0 61 0 (by decide)),(jointC h 8 1 16 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 11678146606) (leaf 12080799796)) (.fork (leaf 12215017526) (leaf 12886106176))) (.fork (.fork (leaf 1597587) (leaf 13825630286)) (.fork (leaf 14228283476) (leaf 14362501206)))) (.fork (.fork (.fork (leaf 16107331696) (leaf 16912638076)) (.fork (leaf 11677319203) (leaf 12080021539))) (.fork (.fork (leaf 12080930868) (leaf 12214255651)) (.fork (leaf 12215148598) (leaf 12885426211))))) :=
  ⟨⟨⟨⟨(jointC h 8 1 22 0 (by decide)),(jointC h 8 1 25 0 (by decide))⟩,⟨(jointC h 8 1 26 0 (by decide)),(jointC h 8 1 31 0 (by decide))⟩⟩,⟨⟨(jointC h 8 1 32 1 (by decide)),(jointC h 8 1 38 0 (by decide))⟩,⟨(jointC h 8 1 41 0 (by decide)),(jointC h 8 1 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 8 1 55 0 (by decide)),(jointC h 8 1 61 0 (by decide))⟩,⟨(jointC h 16 0 22 0 (by decide)),(jointC h 16 0 25 0 (by decide))⟩⟩,⟨⟨(jointC h 16 1 25 0 (by decide)),(jointC h 16 0 26 0 (by decide))⟩,⟨(jointC h 16 1 26 0 (by decide)),(jointC h 16 0 31 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 12886237248) (leaf 13825064995)) (.fork (leaf 13825761358) (leaf 14227767331))) (.fork (.fork (leaf 16107044899) (leaf 16107462768)) (.fork (leaf 16912449571) (leaf 16912769148)))) (.fork (.fork (.fork (leaf 98967723868206) (leaf 100067235512366)) (.fork (leaf 105564793733166) (leaf 11677491246))) (.fork (.fork (leaf 113261375242286) (leaf 116559910174766)) (.fork (leaf 131953073193006) (leaf 138550143057966))))) :=
  ⟨⟨⟨⟨(jointC h 16 1 31 0 (by decide)),(jointC h 16 0 38 0 (by decide))⟩,⟨(jointC h 16 1 38 0 (by decide)),(jointC h 16 0 41 0 (by decide))⟩⟩,⟨⟨(jointC h 16 0 55 0 (by decide)),(jointC h 16 1 55 0 (by decide))⟩,⟨(jointC h 16 0 61 0 (by decide)),(jointC h 16 1 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 22 0 25 0 (by decide)),(jointC h 22 0 26 0 (by decide))⟩,⟨(jointC h 22 0 31 0 (by decide)),(jointC h 22 0 32 0 (by decide))⟩⟩,⟨⟨(jointC h 22 0 38 0 (by decide)),(jointC h 22 0 41 0 (by decide))⟩,⟨(jointC h 22 0 55 0 (by decide)),(jointC h 22 0 61 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 100067638165556) (leaf 105565196386356)) (.fork (leaf 12080144436) (leaf 13087703092))) (.fork (.fork (leaf 113261777895476) (leaf 116560312827956)) (.fork (leaf 117659824472116) (leaf 131953475846196)))) (.fork (.fork (.fork (leaf 138550545711156) (leaf 105565330604086)) (.fork (leaf 12214362166) (leaf 13087719478))) (.fork (.fork (leaf 113261912113206) (leaf 116560447045686)) (.fork (leaf 131953610063926) (leaf 138550679928886))))) :=
  ⟨⟨⟨⟨(jointC h 25 0 26 0 (by decide)),(jointC h 25 0 31 0 (by decide))⟩,⟨(jointC h 25 0 32 0 (by decide)),(jointC h 25 0 32 1 (by decide))⟩⟩,⟨⟨(jointC h 25 0 38 0 (by decide)),(jointC h 25 0 41 0 (by decide))⟩,⟨(jointC h 25 0 42 0 (by decide)),(jointC h 25 0 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 25 0 61 0 (by decide)),(jointC h 26 0 31 0 (by decide))⟩,⟨(jointC h 26 0 32 0 (by decide)),(jointC h 26 0 32 1 (by decide))⟩⟩,⟨⟨(jointC h 26 0 38 0 (by decide)),(jointC h 26 0 41 0 (by decide))⟩,⟨(jointC h 26 0 55 0 (by decide)),(jointC h 26 0 61 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 12885450816) (leaf 13087801408)) (.fork (leaf 113262583201856) (leaf 116561118134336))) (.fork (.fork (leaf 117660629778496) (leaf 131954281152576)) (.fork (leaf 138551351017536) (leaf 13825065027)))) (.fork (.fork (.fork (leaf 13826023502) (leaf 14227767363)) (.fork (leaf 14362001475) (leaf 16107044931))) (.fork (.fork (leaf 16107724912) (leaf 16912449603)) (.fork (leaf 16913031292) (leaf 116562057658446))))) :=
  ⟨⟨⟨⟨(jointC h 31 0 32 0 (by decide)),(jointC h 31 0 32 1 (by decide))⟩,⟨(jointC h 31 0 38 0 (by decide)),(jointC h 31 0 41 0 (by decide))⟩⟩,⟨⟨(jointC h 31 0 42 0 (by decide)),(jointC h 31 0 55 0 (by decide))⟩,⟨(jointC h 31 0 61 0 (by decide)),(jointC h 32 0 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 32 1 38 0 (by decide)),(jointC h 32 0 41 0 (by decide))⟩,⟨(jointC h 32 0 42 0 (by decide)),(jointC h 32 0 55 0 (by decide))⟩⟩,⟨⟨(jointC h 32 1 55 0 (by decide)),(jointC h 32 0 61 0 (by decide))⟩,⟨(jointC h 32 1 61 0 (by decide)),(jointC h 38 0 41 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 131955220676686) (leaf 138552290541646)) (.fork (leaf 131955623329876) (leaf 138552693194836))) (.fork (.fork (leaf 131955757547606) (leaf 138552827412566)) (.fork (leaf 138554572243056) (leaf 2236427)))) (.fork (.fork (.fork (leaf 2236555) (leaf 2301963)) (.fork (leaf 2531339) (leaf 2695179))) (.fork (.fork (leaf 2695307) (leaf 2727947)) (.fork (leaf 2744331) (leaf 3088395))))) :=
  ⟨⟨⟨⟨(jointC h 38 0 55 0 (by decide)),(jointC h 38 0 61 0 (by decide))⟩,⟨(jointC h 41 0 55 0 (by decide)),(jointC h 41 0 61 0 (by decide))⟩⟩,⟨⟨(jointC h 42 0 55 0 (by decide)),(jointC h 42 0 61 0 (by decide))⟩,⟨(jointC h 55 0 61 0 (by decide)),(endpointC h 4 0 7 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 4 1 7 0 (by decide)),(endpointC h 4 0 11 0 (by decide))⟩,⟨(endpointC h 4 0 25 0 (by decide)),(endpointC h 4 0 35 0 (by decide))⟩⟩,⟨⟨(endpointC h 4 1 35 0 (by decide)),(endpointC h 4 0 37 0 (by decide))⟩,⟨(endpointC h 4 0 38 0 (by decide)),(endpointC h 4 0 59 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3121163) (leaf 3285003)) (.fork (leaf 3285131) (leaf 3481611))) (.fork (.fork (leaf 3481739) (leaf 3678219)) (.fork (leaf 3678347) (leaf 4071435)))) (.fork (.fork (.fork (leaf 4071563) (leaf 4169739)) (.fork (leaf 18858770448) (leaf 20335165456))) (.fork (.fork (leaf 20737818640) (leaf 20872036368)) (.fork (leaf 22348431376) (leaf 25301221392))))) :=
  ⟨⟨⟨⟨(endpointC h 4 0 61 0 (by decide)),(endpointC h 4 0 7 1 (by decide))⟩,⟨(endpointC h 4 1 7 1 (by decide)),(endpointC h 4 0 19 1 (by decide))⟩⟩,⟨⟨(endpointC h 4 1 19 1 (by decide)),(endpointC h 4 0 31 1 (by decide))⟩,⟨(endpointC h 4 1 31 1 (by decide)),(endpointC h 4 0 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 4 1 55 1 (by decide)),(endpointC h 4 0 61 1 (by decide))⟩,⟨(endpointC h 7 0 11 0 (by decide)),(endpointC h 7 0 22 0 (by decide))⟩⟩,⟨⟨(endpointC h 7 0 25 0 (by decide)),(endpointC h 7 0 26 0 (by decide))⟩,⟨(endpointC h 7 0 37 0 (by decide)),(endpointC h 7 0 59 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 28522446864) (leaf 28790882320)) (.fork (leaf 29327753232) (leaf 30133059600))) (.fork (.fork (leaf 33354285072) (leaf 34159591440)) (.fork (leaf 2236563) (leaf 2302099)))) (.fork (.fork (.fork (leaf 2482323) (leaf 2531475)) (.fork (leaf 2695315) (leaf 2728083))) (.fork (.fork (leaf 2793619) (leaf 2810003)) (.fork (leaf 3088531) (leaf 3121299))))) :=
  ⟨⟨⟨⟨(endpointC h 7 0 19 1 (by decide)),(endpointC h 7 0 21 1 (by decide))⟩,⟨(endpointC h 7 0 25 1 (by decide)),(endpointC h 7 0 31 1 (by decide))⟩⟩,⟨⟨(endpointC h 7 0 55 1 (by decide)),(endpointC h 7 0 61 1 (by decide))⟩,⟨(endpointC h 8 1 7 0 (by decide)),(endpointC h 8 1 11 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 8 1 22 0 (by decide)),(endpointC h 8 1 25 0 (by decide))⟩,⟨(endpointC h 8 1 35 0 (by decide)),(endpointC h 8 1 37 0 (by decide))⟩⟩,⟨⟨(endpointC h 8 1 41 0 (by decide)),(endpointC h 8 1 42 0 (by decide))⟩,⟨(endpointC h 8 1 59 0 (by decide)),(endpointC h 8 1 61 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3481747) (leaf 3514515)) (.fork (leaf 3530899) (leaf 3580051))) (.fork (.fork (leaf 3678355) (leaf 3842195)) (.fork (leaf 3858579) (leaf 3940499)))) (.fork (.fork (.fork (leaf 4071571) (leaf 4169875)) (.fork (leaf 2236451) (leaf 2236579))) (.fork (.fork (leaf 2301987) (leaf 2531363)) (.fork (leaf 2547747) (leaf 2695203))))) :=
  ⟨⟨⟨⟨(endpointC h 8 1 19 1 (by decide)),(endpointC h 8 1 21 1 (by decide))⟩,⟨(endpointC h 8 1 22 1 (by decide)),(endpointC h 8 1 25 1 (by decide))⟩⟩,⟨⟨(endpointC h 8 1 31 1 (by decide)),(endpointC h 8 1 41 1 (by decide))⟩,⟨(endpointC h 8 1 42 1 (by decide)),(endpointC h 8 1 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 8 1 55 1 (by decide)),(endpointC h 8 1 61 1 (by decide))⟩,⟨(endpointC h 16 0 7 0 (by decide)),(endpointC h 16 1 7 0 (by decide))⟩⟩,⟨⟨(endpointC h 16 0 11 0 (by decide)),(endpointC h 16 0 25 0 (by decide))⟩,⟨(endpointC h 16 0 26 0 (by decide)),(endpointC h 16 0 35 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2695331) (leaf 2727971)) (.fork (leaf 3088419) (leaf 3285027))) (.fork (.fork (leaf 3285155) (leaf 3481635)) (.fork (leaf 3481763) (leaf 3579939)))) (.fork (.fork (.fork (leaf 3678243) (leaf 3678371)) (.fork (leaf 3940515) (leaf 4071459))) (.fork (.fork (leaf 4071587) (leaf 4169763)) (.fork (leaf 18322145326) (leaf 18859016238))))) :=
  ⟨⟨⟨⟨(endpointC h 16 1 35 0 (by decide)),(endpointC h 16 0 37 0 (by decide))⟩,⟨(endpointC h 16 0 59 0 (by decide)),(endpointC h 16 0 7 1 (by decide))⟩⟩,⟨⟨(endpointC h 16 1 7 1 (by decide)),(endpointC h 16 0 19 1 (by decide))⟩,⟨(endpointC h 16 1 19 1 (by decide)),(endpointC h 16 0 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 16 0 31 1 (by decide)),(endpointC h 16 1 31 1 (by decide))⟩,⟨(endpointC h 16 1 47 1 (by decide)),(endpointC h 16 0 55 1 (by decide))⟩⟩,⟨⟨(endpointC h 16 1 55 1 (by decide)),(endpointC h 16 0 61 1 (by decide))⟩,⟨(endpointC h 22 0 7 0 (by decide)),(endpointC h 22 0 11 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 20738064430) (leaf 22080241710)) (.fork (leaf 22348677166) (leaf 25301467182))) (.fork (.fork (leaf 26912079918) (leaf 28522692654)) (.fork (leaf 30133305390) (leaf 33354530862)))) (.fork (.fork (.fork (leaf 34159837230) (leaf 18322194484)) (.fork (leaf 20335460404) (leaf 22080290868))) (.fork (.fork (leaf 22348726324) (leaf 22482944052)) (.fork (leaf 25301516340) (leaf 25569951796))))) :=
  ⟨⟨⟨⟨(endpointC h 22 0 25 0 (by decide)),(endpointC h 22 0 35 0 (by decide))⟩,⟨(endpointC h 22 0 37 0 (by decide)),(endpointC h 22 0 59 0 (by decide))⟩⟩,⟨⟨(endpointC h 22 0 7 1 (by decide)),(endpointC h 22 0 19 1 (by decide))⟩,⟨(endpointC h 22 0 31 1 (by decide)),(endpointC h 22 0 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 22 0 61 1 (by decide)),(endpointC h 25 0 7 0 (by decide))⟩,⟨(endpointC h 25 0 22 0 (by decide)),(endpointC h 25 0 35 0 (by decide))⟩⟩,⟨⟨(endpointC h 25 0 37 0 (by decide)),(endpointC h 25 0 38 0 (by decide))⟩,⟨(endpointC h 25 0 59 0 (by decide)),(endpointC h 25 0 61 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 25704169524) (leaf 26912129076)) (.fork (leaf 28522741812) (leaf 30133354548))) (.fork (.fork (leaf 32280838196) (leaf 33354580020)) (.fork (leaf 34159886388) (leaf 18322210870)))) (.fork (.fork (.fork (leaf 18859081782) (leaf 22080307254)) (.fork (leaf 25301532726) (leaf 26912145462))) (.fork (.fork (leaf 30133370934) (leaf 33354596406)) (.fork (leaf 34159902774) (leaf 17516986432))))) :=
  ⟨⟨⟨⟨(endpointC h 25 0 62 0 (by decide)),(endpointC h 25 0 7 1 (by decide))⟩,⟨(endpointC h 25 0 19 1 (by decide)),(endpointC h 25 0 31 1 (by decide))⟩⟩,⟨⟨(endpointC h 25 0 47 1 (by decide)),(endpointC h 25 0 55 1 (by decide))⟩,⟨(endpointC h 25 0 61 1 (by decide)),(endpointC h 26 0 7 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 26 0 11 0 (by decide)),(endpointC h 26 0 35 0 (by decide))⟩,⟨(endpointC h 26 0 59 0 (by decide)),(endpointC h 26 0 7 1 (by decide))⟩⟩,⟨⟨(endpointC h 26 0 31 1 (by decide)),(endpointC h 26 0 55 1 (by decide))⟩,⟨(endpointC h 26 0 61 1 (by decide)),(endpointC h 31 0 1 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 18322292800) (leaf 18859163712)) (.fork (leaf 22080389184) (leaf 22348824640))) (.fork (.fork (leaf 23019913280) (leaf 23959437376)) (.fork (leaf 25301614656) (leaf 26912227392)))) (.fork (.fork (.fork (leaf 28522840128) (leaf 28791275584)) (.fork (leaf 29328146496) (leaf 30133452864))) (.fork (.fork (leaf 31072976960) (leaf 32280936512)) (.fork (leaf 33354678336) (leaf 34159984704))))) :=
  ⟨⟨⟨⟨(endpointC h 31 0 7 0 (by decide)),(endpointC h 31 0 11 0 (by decide))⟩,⟨(endpointC h 31 0 35 0 (by decide)),(endpointC h 31 0 37 0 (by decide))⟩⟩,⟨⟨(endpointC h 31 0 42 0 (by decide)),(endpointC h 31 0 49 0 (by decide))⟩,⟨(endpointC h 31 0 59 0 (by decide)),(endpointC h 31 0 7 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 31 0 19 1 (by decide)),(endpointC h 31 0 21 1 (by decide))⟩,⟨(endpointC h 31 0 25 1 (by decide)),(endpointC h 31 0 31 1 (by decide))⟩⟩,⟨⟨(endpointC h 31 0 38 1 (by decide)),(endpointC h 31 0 47 1 (by decide))⟩,⟨(endpointC h 31 0 55 1 (by decide)),(endpointC h 31 0 61 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2236483) (leaf 2236611)) (.fork (leaf 2302019) (leaf 2695235))) (.fork (.fork (leaf 2695363) (leaf 2728003)) (.fork (leaf 2744387) (leaf 2793539)))) (.fork (.fork (.fork (leaf 2809923) (leaf 3088451)) (.fork (leaf 3285059) (leaf 3285187))) (.fork (.fork (leaf 3481795) (leaf 3678275)) (.fork (leaf 3678403) (leaf 3940419))))) :=
  ⟨⟨⟨⟨(endpointC h 32 0 7 0 (by decide)),(endpointC h 32 1 7 0 (by decide))⟩,⟨(endpointC h 32 0 11 0 (by decide)),(endpointC h 32 0 35 0 (by decide))⟩⟩,⟨⟨(endpointC h 32 1 35 0 (by decide)),(endpointC h 32 0 37 0 (by decide))⟩,⟨(endpointC h 32 0 38 0 (by decide)),(endpointC h 32 0 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 32 0 42 0 (by decide)),(endpointC h 32 0 59 0 (by decide))⟩,⟨(endpointC h 32 0 7 1 (by decide)),(endpointC h 32 1 7 1 (by decide))⟩⟩,⟨⟨(endpointC h 32 1 19 1 (by decide)),(endpointC h 32 0 31 1 (by decide))⟩,⟨(endpointC h 32 1 31 1 (by decide)),(endpointC h 32 0 47 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3940547) (leaf 4071491)) (.fork (leaf 4071619) (leaf 18322407502))) (.fork (.fork (leaf 18859278414) (leaf 22080503886)) (.fork (leaf 22348939342) (leaf 25301729358)))) (.fork (.fork (.fork (leaf 26912342094) (leaf 28522954830)) (.fork (leaf 28791390286) (leaf 30133567566))) (.fork (.fork (leaf 33354793038) (leaf 34160099406)) (.fork (leaf 18322456660) (leaf 22080553044))))) :=
  ⟨⟨⟨⟨(endpointC h 32 1 47 1 (by decide)),(endpointC h 32 0 55 1 (by decide))⟩,⟨(endpointC h 32 1 55 1 (by decide)),(endpointC h 38 0 7 0 (by decide))⟩⟩,⟨⟨(endpointC h 38 0 11 0 (by decide)),(endpointC h 38 0 35 0 (by decide))⟩,⟨(endpointC h 38 0 37 0 (by decide)),(endpointC h 38 0 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 38 0 7 1 (by decide)),(endpointC h 38 0 19 1 (by decide))⟩,⟨(endpointC h 38 0 21 1 (by decide)),(endpointC h 38 0 31 1 (by decide))⟩⟩,⟨⟨(endpointC h 38 0 55 1 (by decide)),(endpointC h 38 0 61 1 (by decide))⟩,⟨(endpointC h 41 0 7 0 (by decide)),(endpointC h 41 0 35 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 25301778516) (leaf 26912391252)) (.fork (leaf 28523003988) (leaf 30133616724))) (.fork (.fork (leaf 33354842196) (leaf 18322473046)) (.fork (leaf 26912407638) (leaf 34160164950)))) (.fork (.fork (.fork (leaf 17517379696) (leaf 18322686064)) (.fork (leaf 18859556976) (leaf 20738605168))) (.fork (.fork (leaf 20872822896) (leaf 22080782448)) (.fork (leaf 22349217904) (leaf 22483435632))))) :=
  ⟨⟨⟨⟨(endpointC h 41 0 59 0 (by decide)),(endpointC h 41 0 7 1 (by decide))⟩,⟨(endpointC h 41 0 19 1 (by decide)),(endpointC h 41 0 31 1 (by decide))⟩⟩,⟨⟨(endpointC h 41 0 55 1 (by decide)),(endpointC h 42 0 7 0 (by decide))⟩,⟨(endpointC h 42 0 7 1 (by decide)),(endpointC h 42 0 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 55 0 1 0 (by decide)),(endpointC h 55 0 7 0 (by decide))⟩,⟨(endpointC h 55 0 11 0 (by decide)),(endpointC h 55 0 25 0 (by decide))⟩⟩,⟨⟨(endpointC h 55 0 26 0 (by decide)),(endpointC h 55 0 35 0 (by decide))⟩,⟨(endpointC h 55 0 37 0 (by decide)),(endpointC h 55 0 38 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 22886088816) (leaf 23020306544)) (.fork (leaf 23959830640) (leaf 25302007920))) (.fork (.fork (leaf 26107314288) (leaf 26912620656)) (.fork (leaf 27717927024) (leaf 28523233392)))) (.fork (.fork (.fork (leaf 29328539760) (leaf 30133846128)) (.fork (leaf 32281329776) (leaf 33355071600))) (.fork (.fork (leaf 34160377968) (leaf 17517478012)) (.fork (leaf 18322784380) (leaf 18859655292))))) :=
  ⟨⟨⟨⟨(endpointC h 55 0 41 0 (by decide)),(endpointC h 55 0 42 0 (by decide))⟩,⟨(endpointC h 55 0 49 0 (by decide)),(endpointC h 55 0 59 0 (by decide))⟩⟩,⟨⟨(endpointC h 55 0 1 1 (by decide)),(endpointC h 55 0 7 1 (by decide))⟩,⟨(endpointC h 55 0 13 1 (by decide)),(endpointC h 55 0 19 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 55 0 25 1 (by decide)),(endpointC h 55 0 31 1 (by decide))⟩,⟨(endpointC h 55 0 47 1 (by decide)),(endpointC h 55 0 55 1 (by decide))⟩⟩,⟨⟨(endpointC h 55 0 61 1 (by decide)),(endpointC h 61 0 1 0 (by decide))⟩,⟨(endpointC h 61 0 7 0 (by decide)),(endpointC h 61 0 11 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 20336050300) (leaf 20738703484)) (.fork (leaf 20872921212) (leaf 22080880764))) (.fork (.fork (leaf 22349316220) (leaf 22483533948)) (.fork (leaf 23020404860) (leaf 25302106236)))) (.fork (.fork (.fork (leaf 26912718972) (leaf 28523331708)) (.fork (leaf 28925984892) (leaf 29328638076))) (.fork (.fork (leaf 30133944444) (leaf 31476121724)) (.fork (leaf 32281428092) (leaf 33355169916))))) :=
  ⟨⟨⟨⟨(endpointC h 61 0 22 0 (by decide)),(endpointC h 61 0 25 0 (by decide))⟩,⟨(endpointC h 61 0 26 0 (by decide)),(endpointC h 61 0 35 0 (by decide))⟩⟩,⟨⟨(endpointC h 61 0 37 0 (by decide)),(endpointC h 61 0 38 0 (by decide))⟩,⟨(endpointC h 61 0 42 0 (by decide)),(endpointC h 61 0 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 61 0 7 1 (by decide)),(endpointC h 61 0 19 1 (by decide))⟩,⟨(endpointC h 61 0 22 1 (by decide)),(endpointC h 61 0 25 1 (by decide))⟩⟩,⟨⟨(endpointC h 61 0 31 1 (by decide)),(endpointC h 61 0 41 1 (by decide))⟩,⟨(endpointC h 61 0 47 1 (by decide)),(endpointC h 61 0 55 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 638797008801739530532833755139) (.fork (leaf 4210947) (leaf 4243715))) (.fork (.fork (leaf 4268551) (leaf 4276483)) (.fork (leaf 4309251) (leaf 4342019)))) (.fork (.fork (.fork (leaf 4366867) (leaf 4374787)) (.fork (leaf 4399639) (leaf 37934560485379))) (.fork (.fork (leaf 643768717489364360317315907589) (leaf 4243717)) (.fork (leaf 4276485) (leaf 4309253))))) (.fork (.fork (.fork (.fork (leaf 4342021) (leaf 21441080778755)) (.fork (leaf 39033669476355) (leaf 21442020302851))) (.fork (.fork (leaf 39034206347267) (leaf 648721082183211673325238550535)) (.fork (leaf 4210951) (leaf 4374791)))) (.fork (.fork (.fork (leaf 13745036271623) (leaf 40133315338247)) (.fork (leaf 40133852209159) (leaf 13745036271621))) (.fork (.fork (leaf 40133315338245) (leaf 40133852209157)) (.fork (leaf 40133852274697) (leaf 18143619719177)))))) (.fork (.fork (.fork (.fork (.fork (leaf 48933166587913) (leaf 14844279480323)) (.fork (leaf 14844413698051) (leaf 41233498071043))) (.fork (.fork (leaf 24740152582149) (leaf 42334217707533)) (.fork (leaf 42334217674757) (leaf 25839664226311)))) (.fork (.fork (.fork (leaf 43431850270727) (leaf 43432789811215)) (.fork (leaf 43433863553039) (leaf 43433863536647))) (.fork (.fork (leaf 668530540958600925356459376646) (leaf 4260111)) (.fork (leaf 673482905652448238364382035976) (leaf 673482905652448238364382052360))))) (.fork (.fork (.fork (.fork (leaf 673482905652448238364382052364) (leaf 673482905652448230117843501064)) (.fork (leaf 673482905652376172523805573128) (leaf 4227345))) (.fork (.fork (leaf 4260113) (leaf 4292881)) (.fork (leaf 4309265) (leaf 4342033)))) (.fork (.fork (.fork (leaf 15944596496389) (leaf 29139004497941)) (.fork (leaf 29138736029701) (leaf 46730922074117))) (.fork (.fork (leaf 46732801155093) (leaf 46732801122309)) (.fork (leaf 683387635040142859982180859908) (leaf 31339638366229))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 48933971894293) (leaf 4325653)) (.fork (leaf 30238650343447) (leaf 30238247673863))) (.fork (.fork (leaf 47830433718279) (leaf 47832447000599)) (.fork (leaf 31339772583959) (leaf 65426780774423)))) (.fork (.fork (.fork (leaf 18143619751945) (leaf 693292364427837485998026162184)) (.fork (leaf 693292364427837485998026178568) (leaf 693292364427837482149534138376))) (.fork (.fork (leaf 693292364427837485998026178580) (leaf 693292364427729395758477246472)) (.fork (leaf 693292363247137775041065943048) (leaf 4227353))))) (.fork (.fork (.fork (.fork (leaf 4276505) (leaf 4325657)) (.fork (leaf 4342041) (leaf 4374809))) (.fork (.fork (leaf 85214231765019) (leaf 85214097530891)) (.fork (leaf 85216110813211) (leaf 85218258296859)))) (.fork (.fork (.fork (leaf 85218258313243) (leaf 698225385127853240133640929290)) (.fork (leaf 4210971) (leaf 4292891))) (.fork (.fork (leaf 4325659) (leaf 4342043)) (.fork (leaf 18143888236565) (leaf 18143888236557)))))) (.fork (.fork (.fork (.fork (.fork (leaf 51129237069845) (leaf 17044242358287)) (.fork (leaf 18144022437905) (leaf 18143888220177))) (.fork (.fork (leaf 713101823203226734181224775696) (leaf 4374817)) (.fork (leaf 54428308889603) (leaf 54428443107331)))) (.fork (.fork (.fork (leaf 54429248413699) (leaf 29140078338053)) (.fork (leaf 55528894341157) (leaf 30239724199943))) (.fork (.fork (leaf 56628540203047) (leaf 727958917284660587363893002246)) (.fork (leaf 4260135) (leaf 4358439))))) (.fork (.fork (.fork (.fork (leaf 58827026571307) (leaf 95111044505643)) (.fork (leaf 95110776053797) (leaf 95111849812011))) (.fork (.fork (leaf 95111044505637) (leaf 95111849844781)) (.fork (leaf 95111044505613) (leaf 95115071070253)))) (.fork (.fork (.fork (leaf 95111849812005) (leaf 95110776004621)) (.fork (leaf 95111849811981) (leaf 95115071168557))) (.fork (.fork (leaf 95115071037453) (leaf 747768376060085867642511212558)) (.fork (leaf 747768376060085868192602570766) (leaf 747768376060085868192602603534)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 747768376060085868192602603558) (leaf 4358447)) (.fork (leaf 26941189365777) (leaf 32439284441139))) (.fork (.fork (leaf 63225610018867) (leaf 98414008655923)) (.fork (leaf 31339772813363) (leaf 64324987412501)))) (.fork (.fork (.fork (leaf 99509359501333) (leaf 99513654517813)) (.fork (leaf 99513654485013) (leaf 762625470141591779518863147028))) (.fork (.fork (leaf 762625470141591777869394378772) (leaf 762625470141573763470884896788)) (.fork (leaf 762625470141591779518863261716) (leaf 762625470141591779518863261732))))) (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 34638441930775)) (.fork (leaf 34638307680279) (leaf 30239992635415))) (.fork (.fork (leaf 767577834835439090877182820374) (leaf 767577834835439091427274178582)) (.fork (leaf 767577834835439091427274276886) (leaf 767577834835439091427274276902)))) (.fork (.fork (.fork (leaf 4210999) (leaf 4358455)) (.fork (leaf 31339772813337) (leaf 66524279136309))) (.fork (.fork (leaf 66524279136281) (leaf 66524279119897)) (.fork (leaf 33539064504365) (leaf 33538661785629)))))) (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 69823216705591)) (.fork (leaf 34638307647519) (leaf 69823216672815))) (.fork (.fork (leaf 4399639) (leaf 54430456635395)) (.fork (leaf 54430590853123) (leaf 54430859288579)))) (.fork (.fork (.fork (leaf 54431396159491) (leaf 46734412161093)) (.fork (leaf 55530505183301) (leaf 42336097181701))) (.fork (.fork (leaf 46734143692805) (leaf 46734412128261)) (.fork (leaf 44535388905541) (leaf 51132995575877))))) (.fork (.fork (.fork (.fork (leaf 47834058006599) (leaf 56630151028807)) (.fork (leaf 43435608825863) (leaf 56630687899719))) (.fork (.fork (leaf 47833655336967) (leaf 807196751205662006868798095366)) (.fork (leaf 44535523123271) (leaf 4211015)))) (.fork (.fork (.fork (leaf 4260167) (leaf 57729259987013)) (.fork (leaf 57729259970569) (leaf 812149115899509319876720754696))) (.fork (.fork (leaf 812149115899509319876720771080) (leaf 812149115899509316028228730888)) (.fork (leaf 812149115899473287231209766920) (leaf 812149115309177476872504115208))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 812149115899509319876720771140) (leaf 66527500640329)) (.fork (leaf 4227401) (leaf 4260169))) (.fork (.fork (leaf 4276553) (leaf 4309321)) (.fork (leaf 4342089) (leaf 4391241)))) (.fork (.fork (.fork (leaf 50033081294923) (leaf 58829174317131)) (.fork (leaf 44535523156043) (leaf 51132458688581))) (.fork (.fork (leaf 822053845287203943693542785036) (leaf 822053845287203942044074016780)) (.fork (leaf 822053845287203943693542834188) (leaf 822053845287149898848545570828))))) (.fork (.fork (.fork (.fork (leaf 822053844696854088489839919116) (leaf 822053845287203943693542834244)) (.fork (leaf 4227405) (leaf 4243789))) (.fork (.fork (leaf 4292941) (leaf 4342093)) (.fork (leaf 43435743043599) (leaf 827006209981051255051862458382)))) (.fork (.fork (.fork (leaf 827006209981051255601953816590) (leaf 827006209981051255601953849358)) (.fork (leaf 827006209980988204657079271438) (leaf 827006209390692394298373619726))) (.fork (.fork (leaf 827006209981051255601953849414) (leaf 69826438225999)) (.fork (leaf 4342095) (leaf 4391247)))))) (.fork (.fork (.fork (.fork (.fork (leaf 44535523156041) (leaf 44535523155985)) (.fork (leaf 44535523123217) (leaf 44535388905489))) (.fork (.fork (leaf 836910939368709852820780105746) (leaf 4211027)) (.fork (leaf 4276563) (leaf 841863304062557166928214392852)))) (.fork (.fork (.fork (leaf 841863304062539150880236142612) (leaf 841863304062557166928214507588)) (.fork (leaf 846815668756404478836625424406) (leaf 846815667870933741150711365654))) (.fork (.fork (leaf 846815668756404478836625522758) (leaf 846786653651262990050518417430)) (.fork (leaf 4211031) (leaf 48934106603545))))) (.fork (.fork (.fork (.fork (leaf 66526426882121) (leaf 48934106505241)) (.fork (leaf 66526426882073) (leaf 66526426865737))) (.fork (.fork (leaf 48933972287513) (leaf 66526426865689)) (.fork (leaf 66526426767385) (leaf 51133398278171)))) (.fork (.fork (.fork (leaf 67626206978075) (leaf 67626072694811)) (.fork (leaf 67626072629275) (leaf 68725718605901))) (.fork (.fork (leaf 68725718556749) (leaf 51132995575837)) (.fork (leaf 69825364451415) (leaf 69825364418639))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 69825364418591) (leaf 4366867)) (.fork (leaf 876496006111077417330701516834) (leaf 4243811))) (.fork (.fork (leaf 4276579) (leaf 4358499)) (.fork (leaf 4391267) (leaf 881482221023039860632889884708)))) (.fork (.fork (.fork (leaf 4243813) (leaf 4358501)) (.fork (leaf 57731273482279) (leaf 66527500755017))) (.fork (.fork (leaf 66527500738633) (leaf 59930564993069)) (.fork (leaf 59930162339885) (leaf 68726792233005))))) (.fork (.fork (.fork (.fork (leaf 69826438324303) (leaf 69826438291535)) (.fork (leaf 69826438094895) (leaf 4334095))) (.fork (.fork (leaf 65428660183123) (leaf 67627683438675)) (.fork (leaf 66528306159701) (leaf 66528306159669)))) (.fork (.fork (.fork (leaf 68727597867093) (leaf 68727597867061)) (.fork (leaf 66528306045013) (leaf 66528306044981))) (.fork (.fork (leaf 66528305913909) (leaf 68727329300533)) (.fork (leaf 70926889590901) (leaf 66528440377399)))))) (.fork (.fork (.fork (.fork (.fork (leaf 69827109511255) (leaf 69827109511223)) (.fork (leaf 66528440148023) (leaf 69826975260727))) (.fork (.fork (leaf 69826975031351) (leaf 70927023808631)) (.fork (leaf 931005867666333555936184696888) (leaf 931005867666333557035696324664)))) (.fork (.fork (.fork (leaf 931005867408065628105368862776) (leaf 931005867666333557036501631032)) (.fork (leaf 931005867666333557036501762104) (leaf 931005867666333557036501762136))) (.fork (.fork (leaf 4227449) (leaf 4260217)) (.fork (leaf 4276601) (leaf 4301323))))) (.fork (.fork (.fork (.fork (leaf 4325753) (leaf 4358521)) (.fork (leaf 4391289) (leaf 69827377979507))) (.fork (.fork (leaf 69827377979499) (leaf 69827377979483)) (.fork (leaf 69827377979451) (leaf 137997233135739)))) (.fork (.fork (.fork (leaf 137997098901619) (leaf 137997098901611)) (.fork (leaf 137997098901563) (leaf 69827243696219))) (.fork (.fork (leaf 69827243696187) (leaf 137997233119347)) (.fork (leaf 69827243630683) (leaf 69827243630651))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 137997233119339) (leaf 137997233119323)) (.fork (leaf 137997233119291) (leaf 70927023841403))) (.fork (.fork (leaf 70926889607261) (leaf 68727732084829)) (.fork (leaf 940910596906454227163330347068) (leaf 4227453)))) (.fork (.fork (.fork (leaf 4268551) (leaf 4292989)) (.fork (leaf 70927023825007) (leaf 70927023824991))) (.fork (.fork (leaf 70927023824959) (leaf 945862961526514563876414799934)) (.fork (leaf 4211071) (leaf 4235779))))) (.fork (.fork (.fork (.fork (leaf 4260223) (leaf 70927023841401)) (.fork (leaf 80823031193603) (leaf 80823165411331))) (.fork (.fork (leaf 955748349207967563039883952259) (leaf 4407683)) (.fork (leaf 4432411) (leaf 4440451)))) (.fork (.fork (.fork (leaf 4465183) (leaf 4473219)) (.fork (leaf 4497955) (leaf 4505987))) (.fork (.fork (leaf 4538755) (leaf 4571523)) (.fork (leaf 77524764762243) (leaf 81922811273347)))))) (.fork (.fork (.fork (.fork (.fork (leaf 108311090339971) (leaf 960700713901814876047806603268)) (.fork (leaf 78624276406403) (leaf 91818415939715))) (.fork (.fork (leaf 91818818592899) (leaf 92918464454791)) (.fork (leaf 110512261111943) (leaf 92918464454789)))) (.fork (.fork (.fork (leaf 110512261111941) (leaf 970605442699177659059233914888)) (.fork (leaf 128106594902153) (leaf 4424073))) (.fork (.fork (leaf 4456841) (leaf 85221614641283)) (.fork (leaf 85221748859011) (leaf 94018647187587))))) (.fork (.fork (.fork (.fork (leaf 111610833232003) (leaf 95117487743109)) (.fork (leaf 95118293082253) (leaf 95118293049477))) (.fork (.fork (leaf 980510172086854270676569718796) (leaf 4440461)) (.fork (leaf 4489613) (leaf 87420906365063)))) (.fork (.fork (.fork (leaf 96216999387271) (leaf 113809185431687)) (.fork (leaf 113810124972175) (leaf 113811198713999))) (.fork (.fork (leaf 985462537371051437238592258062) (leaf 4407695)) (.fork (leaf 4456847) (leaf 114908697043081)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 990414902064898750246514917392) (leaf 990414902064898750246649135120)) (.fork (leaf 990414902064898750246649167888) (leaf 990414902064831194602836918288))) (.fork (.fork (leaf 990414901474535384244131266576) (leaf 990405230067978467210733617168)) (.fork (leaf 123709085196433) (leaf 4424081)))) (.fork (.fork (.fork (leaf 4456849) (leaf 4489617)) (.fork (leaf 4506001) (leaf 4538769))) (.fork (.fork (leaf 4571537) (leaf 85222151577731)) (.fork (leaf 85222285795459) (leaf 98416693764227))))) (.fork (.fork (.fork (.fork (leaf 116008879808643) (leaf 117108525670533)) (.fork (leaf 1000319630567095617528907464724) (leaf 4473237))) (.fork (.fork (leaf 4522389) (leaf 4571541)) (.fork (leaf 87421711769627) (leaf 86322065858587)))) (.fork (.fork (.fork (leaf 102814874558491) (leaf 120407060602907)) (.fork (leaf 87421577486363) (leaf 102814740275227))) (.fork (.fork (leaf 120409073868827) (leaf 1015176725534081272640691126410)) (.fork (leaf 4407707) (leaf 4440475)))))) (.fork (.fork (.fork (.fork (.fork (leaf 4489627) (leaf 4522395)) (.fork (leaf 4538779) (leaf 4571547))) (.fork (.fork (leaf 88521223397525) (leaf 121506840682651)) (.fork (leaf 1020129090227928585098253926428) (leaf 4489629)))) (.fork (.fork (.fork (leaf 4571549) (leaf 105014166282395)) (.fork (leaf 105014032031887) (leaf 122608365592731))) (.fork (.fork (leaf 106113677910161) (leaf 123705863954577)) (.fork (leaf 123708011454623) (leaf 106113677893777))))) (.fork (.fork (.fork (.fork (leaf 123705863938193) (leaf 123708011454621)) (.fork (leaf 123708011454609) (leaf 123708011454497))) (.fork (.fork (leaf 141302345244833) (leaf 124805644050563)) (.fork (leaf 124805778268291) (leaf 124806046703747)))) (.fork (.fork (.fork (leaf 99517413531813) (leaf 95119098552453)) (.fork (leaf 125905692598437) (leaf 96218610196615))) (.fork (.fork (leaf 127005338443943) (leaf 1044890913106887354177939357734)) (.fork (leaf 4407719) (leaf 101716168335525))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 92919941079177) (leaf 128104447402149)) (.fork (leaf 101716168335497) (leaf 128105521160359))) (.fork (.fork (leaf 101716168319113) (leaf 128104447385737)) (.fork (leaf 128105521160329) (leaf 1049843277800734667185862017064)))) (.fork (.fork (.fork (leaf 1049843277800734667185996234792) (leaf 1049843277800703140339202981928)) (.fork (leaf 1049843277505555235159850156072) (leaf 1049843277800734667185996464168))) (.fork (.fork (leaf 1049828770395719859609753681960) (leaf 4424105)) (.fork (leaf 4456873) (leaf 4473257))))) (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 4555177)) (.fork (leaf 4571561) (leaf 1054795642494563965795006758954))) (.fork (.fork (leaf 4506027) (leaf 4555179)) (.fork (leaf 130303739125805) (leaf 97318390243373)))) (.fork (.fork (.fork (leaf 103915728511021) (leaf 97318390046765)) (.fork (leaf 130304007577645) (leaf 103915460010029))) (.fork (.fork (leaf 95118829920301) (leaf 130303739076653)) (.fork (leaf 103915459813421) (leaf 130304812884013)))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 1059748007188411278803332268172)) (.fork (leaf 4440493) (leaf 105015105904807))) (.fork (.fork (leaf 131403384971431) (leaf 131404458746027)) (.fork (leaf 105015105872015) (leaf 131404458746023)))) (.fork (.fork (.fork (leaf 131404458745999) (leaf 1064700371882249584611865772078)) (.fork (leaf 1064700371365736244199323451438) (leaf 1064685864255900868649226977326))) (.fork (.fork (leaf 4407727) (leaf 97318524526761)) (.fork (leaf 106114751783085) (leaf 97318524526737))))) (.fork (.fork (.fork (.fork (leaf 132503030849709) (leaf 106114751766697)) (.fork (leaf 97318390276241) (leaf 132503030833321))) (.fork (.fork (leaf 106114751766673) (leaf 132504104607917)) (.fork (leaf 132503030833297) (leaf 1079557465668652625654730358836)))) (.fork (.fork (.fork (leaf 1079557465668639113206580805684) (leaf 1079557465668652625655670014004)) (.fork (leaf 1079540540559590555808458506292) (leaf 4473269))) (.fork (.fork (leaf 106115288703145) (leaf 136902151184553)) (.fork (leaf 105015911211163) (leaf 138001528610971)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138001260109979) (leaf 138001260044443)) (.fork (leaf 106115557187757) (leaf 139100906021037))) (.fork (.fork (leaf 106115557138605) (leaf 106115557073053)) (.fork (leaf 139101174472877) (leaf 139100905971885)))) (.fork (.fork (.fork (leaf 139100905906333) (leaf 106115691405487)) (.fork (leaf 106115691307167) (leaf 1104319288879598739917588643902))) (.fork (.fork (leaf 4407743) (leaf 4456895)) (.fork (leaf 4489663) (leaf 4522431))))) (.fork (.fork (.fork (.fork (leaf 4555199) (leaf 106115691421881)) (.fork (leaf 106115691389089) (leaf 1109271653573446052925511303232))) (.fork (.fork (leaf 1109271653573455060124766044224) (leaf 1109271653573455062323789299776)) (.fork (leaf 1109271653573455062324326170688) (leaf 1109271653573455062324326301760)))) (.fork (.fork (.fork (leaf 1109252612881106658073752371264) (leaf 4424129)) (.fork (leaf 4456897) (leaf 4489665))) (.fork (.fork (leaf 4522433) (leaf 4571585)) (.fork (leaf 4596271) (leaf 124808194449539)))))) (.fork (.fork (.fork (.fork (.fork (leaf 1119166711812874212685653246020) (leaf 4424133)) (.fork (leaf 4440517) (leaf 4473285))) (.fork (.fork (leaf 1134023806189555049689116655690) (leaf 4538827)) (.fork (leaf 131405532684431) (leaf 131406606491791)))) (.fork (.fork (.fork (leaf 1143928535577249675704961974350) (leaf 1143923699357457876775989264462)) (.fork (leaf 123710025113807) (leaf 132507191877839))) (.fork (.fork (leaf 132506252353743) (leaf 123709085573265)) (.fork (leaf 132505178595473) (leaf 132506252353741))))) (.fork (.fork (.fork (.fork (leaf 132506252353737) (leaf 132506252353681)) (.fork (leaf 141303419248849) (leaf 120410953392339))) (.fork (.fork (leaf 134704738771093) (leaf 1158785629363652716748094996564)) (.fork (leaf 1158785629363652716749034520660) (leaf 1158778375661147563935220793428)))) (.fork (.fork (.fork (leaf 123709890961621) (leaf 1163737993836125587323841855574)) (.fork (leaf 123710025179351) (leaf 123709622509781))) (.fork (.fork (leaf 123709622493385) (leaf 121510733373595)) (.fork (leaf 138003542139035) (leaf 138003676356763))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 139103322218715) (leaf 139103322218709)) (.fork (leaf 139103322218653) (leaf 1178595087880760525202285363292))) (.fork (.fork (leaf 4587997) (leaf 123710025195735)) (.fork (leaf 123710025195727) (leaf 123710025162959)))) (.fork (.fork (.fork (leaf 123710025162911) (leaf 123710025097375)) (.fork (leaf 123710025179297) (leaf 123709890961617))) (.fork (.fork (leaf 123709890896033) (leaf 123709622460577)) (.fork (leaf 1188499817268446144018875940960) (leaf 1188499817268455151218130681952))))) (.fork (.fork (.fork (.fork (leaf 1188499817268455153417153937504) (leaf 1188499817268455153417690808416)) (.fork (leaf 1188499817268455153417691201632) (leaf 4522465))) (.fork (.fork (leaf 4538849) (leaf 4563499)) (.fork (leaf 4588001) (leaf 133606166782051)))) (.fork (.fork (.fork (leaf 1193447346517305449837751713954) (leaf 4407779)) (.fork (leaf 4440547) (leaf 4473315))) (.fork (.fork (leaf 4506083) (leaf 4555235)) (.fork (leaf 4588003) (leaf 134705544192197)))))) (.fork (.fork (.fork (.fork (.fork (leaf 131407277777123) (leaf 131407143526567)) (.fork (leaf 132506789404841) (leaf 132506789388457))) (.fork (.fork (leaf 136905372803241) (leaf 132506789159081)) (.fork (leaf 138004750229731) (leaf 138004481728683)))) (.fork (.fork (.fork (leaf 132507057873069) (leaf 132507057823917)) (.fork (leaf 139104396091565) (leaf 139104127590573))) (.fork (.fork (leaf 132507192090831) (leaf 132507192090799)) (.fork (leaf 132507192058063) (leaf 132507192058031))))) (.fork (.fork (.fork (.fork (leaf 132507191861423) (leaf 1223161534422098876556561989742)) (.fork (leaf 4456943) (leaf 4506095))) (.fork (.fork (leaf 4588015) (leaf 132507192107217)) (.fork (leaf 132507057856721) (leaf 1228113899115946189564484649072)))) (.fork (.fork (.fork (leaf 1228113899115955196763739390064) (leaf 1228113899115955198962762645616)) (.fork (leaf 1228113899115955198964373258352) (leaf 1228113899115955198964373520496))) (.fork (.fork (leaf 4424177) (leaf 4456945)) (.fork (leaf 4489713) (leaf 4506097)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4530727) (leaf 4555249)) (.fork (leaf 4588017) (leaf 138005152948451))) (.fork (.fork (leaf 134706483716307) (leaf 134706483716275)) (.fork (leaf 138005018599603) (leaf 139104664576213)))) (.fork (.fork (.fork (leaf 139104664576181) (leaf 134706483601589)) (.fork (leaf 139104664461525) (leaf 139104664461493))) (.fork (.fork (leaf 139104664330421) (leaf 1238015001726190974494014079092)) (.fork (leaf 1238016210762704572061983604852) (leaf 4424181))))) (.fork (.fork (.fork (.fork (leaf 4473333) (leaf 4522485)) (.fork (leaf 4497955) (leaf 139105067229403))) (.fork (.fork (leaf 139105067229371) (leaf 139105067229307)) (.fork (leaf 139105067163867) (leaf 139105067163771)))) (.fork (.fork (.fork (leaf 139105067032699) (leaf 139105066770555)) (.fork (leaf 1257824460501553204927940493436) (leaf 4424189))) (.fork (.fork (leaf 4440573) (leaf 4465183)) (.fork (leaf 4522493) (leaf 4555261)))))) (.fork (.fork (.fork (.fork (.fork (leaf 4432411) (leaf 141304224751809)) (.fork (leaf 141304224686305) (leaf 141304224686273))) (.fork (.fork (leaf 141304224555201) (leaf 141303956250817)) (.fork (leaf 141303956119745) (leaf 141303419248833)))) (.fork (.fork (.fork (leaf 1089541) (leaf 1105927)) (.fork (leaf 1122313) (leaf 1155085))) (.fork (.fork (leaf 1171471) (leaf 1220629)) (.fork (leaf 1286173) (leaf 1302559))))) (.fork (.fork (.fork (.fork (leaf 1318945) (leaf 1351717)) (.fork (leaf 1368103) (leaf 1400875))) (.fork (.fork (leaf 1515577) (leaf 1531963)) (.fork (leaf 1548349) (leaf 1564735)))) (.fork (.fork (.fork (leaf 1613893) (leaf 1630279)) (.fork (leaf 1646665) (leaf 1663051))) (.fork (.fork (leaf 1679437) (leaf 1695823)) (.fork (leaf 1712209) (leaf 1728595))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1777753) (leaf 1810525)) (.fork (leaf 1826911) (leaf 1843297))) (.fork (.fork (leaf 1876069) (leaf 1892455)) (.fork (leaf 1908841) (leaf 1941613)))) (.fork (.fork (.fork (leaf 1957999) (leaf 1990771)) (.fork (leaf 2007157) (leaf 2023543))) (.fork (.fork (leaf 2039929) (leaf 2072701)) (.fork (leaf 2105473) (leaf 137998441078801))))) (.fork (.fork (.fork (.fork (leaf 138000454344751) (leaf 9663807499)) (.fork (leaf 9664815120) (leaf 1204363))) (.fork (.fork (leaf 11677319179) (leaf 12080021515)) (.fork (leaf 12080734260) (leaf 12214255627)))) (.fork (.fork (.fork (leaf 12214951990) (leaf 12885426187)) (.fork (leaf 12886040640) (leaf 13825064971))) (.fork (.fork (leaf 13825564750) (leaf 14227767307)) (.fork (leaf 16107044875) (leaf 16107266160)))))) (.fork (.fork (.fork (.fork (.fork (leaf 16912449547) (leaf 16912572540)) (.fork (leaf 9866182672) (leaf 9663963152))) (.fork (.fork (leaf 10939924496) (leaf 95667175669776)) (.fork (leaf 98965710602256) (leaf 100065222246416)))) (.fork (.fork (.fork (leaf 105562780467216) (leaf 9664225296)) (.fork (leaf 13087408144) (leaf 113259361976336))) (.fork (.fork (leaf 116557896908816) (leaf 131951059927056)) (.fork (leaf 138548129792016) (leaf 1335443))))) (.fork (.fork (.fork (.fork (leaf 11678146606) (leaf 12080799796)) (.fork (leaf 12215017526) (leaf 12886106176))) (.fork (.fork (leaf 1597587) (leaf 13825630286)) (.fork (leaf 14228283476) (leaf 14362501206)))) (.fork (.fork (.fork (leaf 16107331696) (leaf 16912638076)) (.fork (leaf 11677319203) (leaf 12080021539))) (.fork (.fork (leaf 12080930868) (leaf 12214255651)) (.fork (leaf 12215148598) (leaf 12885426211))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12886237248) (leaf 13825064995)) (.fork (leaf 13825761358) (leaf 14227767331))) (.fork (.fork (leaf 16107044899) (leaf 16107462768)) (.fork (leaf 16912449571) (leaf 16912769148)))) (.fork (.fork (.fork (leaf 98967723868206) (leaf 100067235512366)) (.fork (leaf 105564793733166) (leaf 11677491246))) (.fork (.fork (leaf 113261375242286) (leaf 116559910174766)) (.fork (leaf 131953073193006) (leaf 138550143057966))))) (.fork (.fork (.fork (.fork (leaf 100067638165556) (leaf 105565196386356)) (.fork (leaf 12080144436) (leaf 13087703092))) (.fork (.fork (leaf 113261777895476) (leaf 116560312827956)) (.fork (leaf 117659824472116) (leaf 131953475846196)))) (.fork (.fork (.fork (leaf 138550545711156) (leaf 105565330604086)) (.fork (leaf 12214362166) (leaf 13087719478))) (.fork (.fork (leaf 113261912113206) (leaf 116560447045686)) (.fork (leaf 131953610063926) (leaf 138550679928886)))))) (.fork (.fork (.fork (.fork (.fork (leaf 12885450816) (leaf 13087801408)) (.fork (leaf 113262583201856) (leaf 116561118134336))) (.fork (.fork (leaf 117660629778496) (leaf 131954281152576)) (.fork (leaf 138551351017536) (leaf 13825065027)))) (.fork (.fork (.fork (leaf 13826023502) (leaf 14227767363)) (.fork (leaf 14362001475) (leaf 16107044931))) (.fork (.fork (leaf 16107724912) (leaf 16912449603)) (.fork (leaf 16913031292) (leaf 116562057658446))))) (.fork (.fork (.fork (.fork (leaf 131955220676686) (leaf 138552290541646)) (.fork (leaf 131955623329876) (leaf 138552693194836))) (.fork (.fork (leaf 131955757547606) (leaf 138552827412566)) (.fork (leaf 138554572243056) (leaf 2236427)))) (.fork (.fork (.fork (leaf 2236555) (leaf 2301963)) (.fork (leaf 2531339) (leaf 2695179))) (.fork (.fork (leaf 2695307) (leaf 2727947)) (.fork (leaf 2744331) (leaf 3088395))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 3121163) (leaf 3285003)) (.fork (leaf 3285131) (leaf 3481611))) (.fork (.fork (leaf 3481739) (leaf 3678219)) (.fork (leaf 3678347) (leaf 4071435)))) (.fork (.fork (.fork (leaf 4071563) (leaf 4169739)) (.fork (leaf 18858770448) (leaf 20335165456))) (.fork (.fork (leaf 20737818640) (leaf 20872036368)) (.fork (leaf 22348431376) (leaf 25301221392))))) (.fork (.fork (.fork (.fork (leaf 28522446864) (leaf 28790882320)) (.fork (leaf 29327753232) (leaf 30133059600))) (.fork (.fork (leaf 33354285072) (leaf 34159591440)) (.fork (leaf 2236563) (leaf 2302099)))) (.fork (.fork (.fork (leaf 2482323) (leaf 2531475)) (.fork (leaf 2695315) (leaf 2728083))) (.fork (.fork (leaf 2793619) (leaf 2810003)) (.fork (leaf 3088531) (leaf 3121299)))))) (.fork (.fork (.fork (.fork (.fork (leaf 3481747) (leaf 3514515)) (.fork (leaf 3530899) (leaf 3580051))) (.fork (.fork (leaf 3678355) (leaf 3842195)) (.fork (leaf 3858579) (leaf 3940499)))) (.fork (.fork (.fork (leaf 4071571) (leaf 4169875)) (.fork (leaf 2236451) (leaf 2236579))) (.fork (.fork (leaf 2301987) (leaf 2531363)) (.fork (leaf 2547747) (leaf 2695203))))) (.fork (.fork (.fork (.fork (leaf 2695331) (leaf 2727971)) (.fork (leaf 3088419) (leaf 3285027))) (.fork (.fork (leaf 3285155) (leaf 3481635)) (.fork (leaf 3481763) (leaf 3579939)))) (.fork (.fork (.fork (leaf 3678243) (leaf 3678371)) (.fork (leaf 3940515) (leaf 4071459))) (.fork (.fork (leaf 4071587) (leaf 4169763)) (.fork (leaf 18322145326) (leaf 18859016238)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 20738064430) (leaf 22080241710)) (.fork (leaf 22348677166) (leaf 25301467182))) (.fork (.fork (leaf 26912079918) (leaf 28522692654)) (.fork (leaf 30133305390) (leaf 33354530862)))) (.fork (.fork (.fork (leaf 34159837230) (leaf 18322194484)) (.fork (leaf 20335460404) (leaf 22080290868))) (.fork (.fork (leaf 22348726324) (leaf 22482944052)) (.fork (leaf 25301516340) (leaf 25569951796))))) (.fork (.fork (.fork (.fork (leaf 25704169524) (leaf 26912129076)) (.fork (leaf 28522741812) (leaf 30133354548))) (.fork (.fork (leaf 32280838196) (leaf 33354580020)) (.fork (leaf 34159886388) (leaf 18322210870)))) (.fork (.fork (.fork (leaf 18859081782) (leaf 22080307254)) (.fork (leaf 25301532726) (leaf 26912145462))) (.fork (.fork (leaf 30133370934) (leaf 33354596406)) (.fork (leaf 34159902774) (leaf 17516986432)))))) (.fork (.fork (.fork (.fork (.fork (leaf 18322292800) (leaf 18859163712)) (.fork (leaf 22080389184) (leaf 22348824640))) (.fork (.fork (leaf 23019913280) (leaf 23959437376)) (.fork (leaf 25301614656) (leaf 26912227392)))) (.fork (.fork (.fork (leaf 28522840128) (leaf 28791275584)) (.fork (leaf 29328146496) (leaf 30133452864))) (.fork (.fork (leaf 31072976960) (leaf 32280936512)) (.fork (leaf 33354678336) (leaf 34159984704))))) (.fork (.fork (.fork (.fork (leaf 2236483) (leaf 2236611)) (.fork (leaf 2302019) (leaf 2695235))) (.fork (.fork (leaf 2695363) (leaf 2728003)) (.fork (leaf 2744387) (leaf 2793539)))) (.fork (.fork (.fork (leaf 2809923) (leaf 3088451)) (.fork (leaf 3285059) (leaf 3285187))) (.fork (.fork (leaf 3481795) (leaf 3678275)) (.fork (leaf 3678403) (leaf 3940419))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 3940547) (leaf 4071491)) (.fork (leaf 4071619) (leaf 18322407502))) (.fork (.fork (leaf 18859278414) (leaf 22080503886)) (.fork (leaf 22348939342) (leaf 25301729358)))) (.fork (.fork (.fork (leaf 26912342094) (leaf 28522954830)) (.fork (leaf 28791390286) (leaf 30133567566))) (.fork (.fork (leaf 33354793038) (leaf 34160099406)) (.fork (leaf 18322456660) (leaf 22080553044))))) (.fork (.fork (.fork (.fork (leaf 25301778516) (leaf 26912391252)) (.fork (leaf 28523003988) (leaf 30133616724))) (.fork (.fork (leaf 33354842196) (leaf 18322473046)) (.fork (leaf 26912407638) (leaf 34160164950)))) (.fork (.fork (.fork (leaf 17517379696) (leaf 18322686064)) (.fork (leaf 18859556976) (leaf 20738605168))) (.fork (.fork (leaf 20872822896) (leaf 22080782448)) (.fork (leaf 22349217904) (leaf 22483435632)))))) (.fork (.fork (.fork (.fork (.fork (leaf 22886088816) (leaf 23020306544)) (.fork (leaf 23959830640) (leaf 25302007920))) (.fork (.fork (leaf 26107314288) (leaf 26912620656)) (.fork (leaf 27717927024) (leaf 28523233392)))) (.fork (.fork (.fork (leaf 29328539760) (leaf 30133846128)) (.fork (leaf 32281329776) (leaf 33355071600))) (.fork (.fork (leaf 34160377968) (leaf 17517478012)) (.fork (leaf 18322784380) (leaf 18859655292))))) (.fork (.fork (.fork (.fork (leaf 20336050300) (leaf 20738703484)) (.fork (leaf 20872921212) (leaf 22080880764))) (.fork (.fork (leaf 22349316220) (leaf 22483533948)) (.fork (leaf 23020404860) (leaf 25302106236)))) (.fork (.fork (.fork (leaf 26912718972) (leaf 28523331708)) (.fork (leaf 28925984892) (leaf 29328638076))) (.fork (.fork (leaf 30133944444) (leaf 31476121724)) (.fork (leaf 32281428092) (leaf 33355169916)))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h sub fit,bLLLLLR h sub fit⟩,⟨bLLLLRL h sub fit,bLLLLRR h sub fit⟩⟩,⟨⟨bLLLRLL h sub fit,bLLLRLR h sub fit⟩,⟨bLLLRRL h sub fit,bLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h sub fit,bLLRLLR h sub fit⟩,⟨bLLRLRL h sub fit,bLLRLRR h sub fit⟩⟩,⟨⟨bLLRRLL h sub fit,bLLRRLR h sub fit⟩,⟨bLLRRRL h sub fit,bLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h sub fit,bLRLLLR h sub fit⟩,⟨bLRLLRL h sub fit,bLRLLRR h sub fit⟩⟩,⟨⟨bLRLRLL h sub fit,bLRLRLR h sub fit⟩,⟨bLRLRRL h sub fit,bLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h sub fit,bLRRLLR h sub fit⟩,⟨bLRRLRL h sub fit,bLRRLRR h sub fit⟩⟩,⟨⟨bLRRRLL h sub fit,bLRRRLR h sub fit⟩,⟨bLRRRRL h sub fit,bLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h sub fit,bRLLLLR h sub fit⟩,⟨bRLLLRL h sub fit,bRLLLRR h sub fit⟩⟩,⟨⟨bRLLRLL h sub fit,bRLLRLR h sub fit⟩,⟨bRLLRRL h sub fit,bRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h sub fit,bRLRLLR h sub fit⟩,⟨bRLRLRL h sub fit,bRLRLRR h sub fit⟩⟩,⟨⟨bRLRRLL h sub fit,bRLRRLR h sub fit⟩,⟨bRLRRRL h sub fit,bRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h sub fit,bRRLLLR h sub fit⟩,⟨bRRLLRL h sub fit,bRRLLRR h sub fit⟩⟩,⟨⟨bRRLRLL h sub fit,bRRLRLR h sub fit⟩,⟨bRRLRRL h sub fit,bRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h sub fit,bRRRLLR h sub fit⟩,⟨bRRRLRL h sub fit,bRRRLRR h sub fit⟩⟩,⟨⟨bRRRRLL h sub fit,bRRRRLR h sub fit⟩,⟨bRRRRRL h sub fit,bRRRRRR h sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [281815159094112616011870430550123876353,43893531317140859200334999466348547,186104251986542214742887145169368649737,297767599082865471574570125482344321036,249914984625695158228834904699001540622,337644682622688423273183280481670402080,337644439144631823594504201035474407494,26611551472501694385986224773140562,20771693305280312827445610525757524,200727545178449032575217684647669960799,1911588589766211018007340781670,2535586541190792238241093783655,186104251986542214890497141950568992872,186104251986539797038821883895200616553,180786690887054981592196098807461843051,22717804197570936019325552790081647,2795589178279578608743152335584827031729545696354209435763,227315350190570389196951895310477332596,42512821916204311943080085215842421,694494260031045305145744858446818013425355408697495792,93546453467526608187569197634639948362940459421944,30830520495764038548345119040770299,180786690887057399296261342489443832102,160190229730739128220425422012573552937,20161109711260945727245841511987968585144308059,8478123475053814009049413530403558848919037668003802989741483124756866317046443209420658528326050,16227383606804815303860664960029091,32886730854116157514563312765433374896712696566183,297767599241321796603098800669432222121,249914984625687904231195323970551976362,25151990491887668129870123727786412,329669314529127012267222960764056244653,20771524945435118148133764784984495,40161567950068951842328705229722034,69453521761348502002443377017150834997182833039357130323356412309642837346558275497935206235236307387,2177945403340812686520137377560824216293842,19148823191266106692505162491793880,8478123475053814009049413530403558848918890539452413804650013193998820275155972937698879358472683,9220235562615784261730175937934019115115461842405218357742,8478123475054724716618417237151143478656944788444580335847668752440732894166548131633408667390459,9220235562615427275569133194936557200213641572134654087679]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 750592928570785111530098308937191335039071527605350486083331392230894139409843990238871457268228725561394334797774281349915677336520345094184730993824035151158479292563269323684131259384695493062020005999109572572902068874826190940720829652450215020251923243862046256650304335440902292822489079075741425705422062269537477646006374796473450312658528275961636212008349737908416369084899381881060245955198221930159158100521596233731210969582997013836744405481227322128742309757871038571012386229135460008942074038858479023111014030596720277331138510505670621839791288565579117150275037593197471886542730750404788498261411095665606348045473362272290258806958786719128371911400347260612874369252063749992439759352472810229425325644063981888399957071401646769299622915311321553097188229035147757905927468094137674567072378793556256484131553121804285544721416284903070532658048872314628349596373924516492391484941283802119280829212374952346421363557358986642775522627990008142362196674039955586967173092383317144246084289713909880054224030661174125588664755856007983380863520220666207604644493433793659633243845583213712477782047996980735220179813309313415448239163308945808627275780240280539716612676877347066618759739058072983145724043143554698088166481856563304375635935747736928133428330842030390736145029046287992164840933218749479998134656459489615597157916795680400334105919754260417039376365450112199436601585157423321960380374350479019776716605340924828878275758873634340519247210260501304174265724251367371308351261211954270649448553557761789452018425937858660744906188480413104271284385704389212174221934049671667583081375366478855616580357359054958126080278063649719132229021602238810993190234440127135442468854522904221708036466925290857026771267188634054375552485005742232681325852529560581474003247345923723334011403851009648538553396033432539009660934051198172840971802232528344914495684874037301546952269440746888068768555046643886512655543125141891734684218441583360159923979572590010108763022123269297053102396372772198077441295283226063997654230495669830896702426982144844097387974282707937931942273804402592560925938655596682544454290287680979206620858130341458541680624677901454981779234372156714836094124463763253344259381438753712418706979297466457642514689337176096094076753976165155744669830263873015116632653509999833371810593021249770200404949072912581170933191930668897525126333865895115396560069772523395383173445596698204289426234188175158991287964300071595132577594661706392077658253498193748145628884436524254683425431246861753037731225118938022145890057026023305641793961815936277390024872297903603966403290685511789568248313526504535745173582381948225583842640034441292162398232366885758297396601101929534476087704833791667350722917161546293894523251827034442699125074617838671853802280505283019675617631818029599476607322080208269006217319583477754350433326722276129175269826137147396852237747356438074)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [22068687851214777970012097658524404,204715716399240931661029344854877541110,43567269502090665129625028923593464,206045106198743160584691743550461383418,4753999269073820604872522732283,22717804196366732980586532435137277,281811994949073091083036218040371122942,34400878286054996355003299541553921,140940972802,145237709571,19982861662626053416401790695795479808386798343,281815159004971260743622292214492959498,337644682622678749505226878858565653263,24989711405599679413259709092336401,42269670743487100654289191162680083,146314007318,139865002775,310727143239329597863498521,3288099320137791868688260272924,3288099321908733349556975440669,30506011848043778176203174583112479,1677031148742581720629928332301936687190817,2177964678688214697677821434983189379027752,26936109646286007343011323707790122,43162096766047774152942870219264811,186104251986539797038821883895201076012,751328401830199965595201289394025873053751355124290349,25152079700950013291950005302268718,2177966007916359039027399922791764577489711,43242750948432238402841872903017265,180786690857339584946068513693184037682,41216362200273177273388948142854965,20991059122413396394880622495019825286876602787495307253255376599743928248554658383108786700179993878227943403733276885619517,40242836246231324739646833957540670,2911758289621937579575088452415,36348583891762914624395108503524160,297766625527204496884829701561064100673,20991059103942353009541002968948684076640424305316057674147375353168287920406441146439449299509285779343364261463366104617795,149533594436,4952060006904763897976056320838,41657524977320113908159717963498964063937754141514,2795589178279578608735842149644263346977369473755260228427,7413156490676992773652318755940502629709407673698872793328829348663242544558809304645528569224917734754718540,329669314529129430118844100839923422030,83725506942147299769180255957277744220964241320049792995226109978623668024855592575679583492264535768970869969743,44542568424457712653901311507501905,206045106198739534249954757431967028051,27099339509208760423651869536490327,372204367044940739490769006057225261914,1408687486448392713068984534490515014759569891421060681697388272601024470626738814963516555237124495535694875185752110817388921983837,30506011848044368562085525836174174,82523053139767097156500841891721603662947891855008733221423977001199177003996913052626169605091534193018519262048,2562385144524212973544580221246659489316452256002836186443013230036712287992417486582938496568039768510334226555042108259,38944613459448024221507322953864038,30506011848043777671793419247850343,2373977959347879584934389398718513078211434,26611551472501694331934218119287659,5031294213457524220588436394861,220668398984582678007402633110841856880,220668398984575424452448907742681633649,3723869935167475475813290906485,26936099741556029352577140663915385,2351395859370680933709958417440638025932855043324723299176850608440637018291667941180607981554079448196681068702662465234058539537277,265862475865002157194043504385235358593,24503517952928574582014416839185282,380176407275923842260080016913644009504578146004177795,180786690877146625427060612515202601860,171958756179495754050479183790157481500717403420789269532614236269586515602902625687119921656796520515375071199565009825975866248,180786690887057403723516010550748517257,81921826238576995850258914575646939630273213409141219080824812671451006191495731766575010113755769686540945560459,206045106109543777467506061348937241485,34401264537855543892709526683784080,42837340469862738669863241236419477,43486615319706200879726026239841175,82372746414469571830013694850230492339529344458531616496000612537985190324317736587720040321445645277523077075868,82973973315659673136353401883008562618537519191052146382901679026697435834747076349246747265032146065499252429725,45110396607160740651623352146138016,45434994447018386152554990564086691,138791326628,138792375205,138791850919,138792244136,138793685929,41944676733798531495709248820712362,41944914447302065171209562179834795,139865789357,42269195287456958222492404841288623,145237447600,145236661169,145238234034,81320599337386894543821427826165463104931542389967673447621844023774685983138233529572755717918532617066168554419,81320599337386894543919207542868869351265038676620689193923746182738760681066392005048303170169268898564770206644,81921826238576995850161134858943533383939717122488203334522910512486931493567573291099462661505033405042343908278,140937827256,140939400121,140939727802,142011306940,142013141949,42918232394773811676058716882441150,143085310911,143086883776,143085048769,143087014851,143087080388,43242988661935772078342186262139845,144159052742,144159314888,147385390025,147384996810,147387487179,147384341452,148457952205,148461097934,148458738639,148461032400,83124280040957198462840548924499673941956066587529263108325043489911422514426252814152876548678034980994694616017,44867086978116139380684467528078290,44867007691916920606535985130705875,149531694036,149534315477,83725506942147299769278035673981150467297737606702808741528012137587742722783751051155130944515272050469471622102,150607008727,150605435864,150606222297,150605566938,84326733843337401075519962990055814499972416052570322882127176467335913535284932337206290435851036556947045323740,84326733843337401075617742706759220746305912339223338628429078626299988233213090812681837888101772838445646975965,42269848960903835281478738002482142,42594367514562262008261894023058399,42918886068220688735045050043634656,43243404621879115461828206064210913,159518069715737120298897820064782914530,127616597381139409817474135336864093155,167493437809288859307717168816780907492,41945350216704183943947613135672293,43567942984996317577863393238553574,43163225779453746131677400647472103,42270799756893072633023721590887400,159525858200692207160373819950410896361,151547569558994949788781544544769545194,159523262527675440884594720916302337003,44461220852975272587126889360790508,45515906152365159449172146427663341,159525209876696388606557190382930498542,44217990394058842542234905365320687,156864157617870763629943417648714355696,156864482255270293048355539223127790577,156865618070208097541899280269200266226,26936753373896771997326899487871987,5031294213900534324130001359860,37159692081219339868212979138925557,32291636424574613711617968346076150,3723878398533908730527935632375,3723878398533872701730916668408,3723878398533908756916214699001,4952064843050818288247934424058,3723869935610413541557664486395,3763492480381300689683561190396,3723878398533908756920510714877,4417277155518394959670354580478,2674044787859293618926168249343]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 206638315544352946175147364955396854417678364246580533146664184298870791125130294292619140822938679625314649756028162471208775574709808309164900185171833413661080910484849484491021988671839946182913749649554189188634948477907840682106863261852309886760337239370590082550025173220999649234134881925861249787107194906486884535816736800126315619984904430887719130575732571464180807350035019543277234892907662883998917819163504898097551314187637822269313321299523769631087939303734817829518244040855021214419296575034572217361260889907522924577037810049175768501593943036745582883748111091067804611805036133845105507871944759399014845073513786201106048525993603786838698411801362062748616070636211524116789129768898611060451303003926197427218329200435401964171464991834297396012979180375399084359049383344981864772180036160990157231914106488891976733534485686522357637830202825623212439736878906715636244675445246356224925448835187000294394125011375900199281303419161009248631001685752994496181094151366659853201774841368225154564571797368846616989390767673161621053277361243119200997528976267844004536075021762369851686963875600948092500382481992235100705996904546933068895912157076440679520945179403986833564341215381976931764239230828819094930690822577089129536135846876559375977611000953597385853957758442034359794921755879237762498599991125312362097876816653900955354686234662209108654691333626055492305723303679521116819465826485442562650891688332834877570281832111441330255861105231303619117620030015771024514279092629996849915593985339802033919169905410868152009206745994566049193240188167596993648856694735639143379735121793475967354407669865850019406847920406742732111703291461555061770109757576493713209270525031263064072627231435448726252269481341569762688228305408382020900707768185947264516222954698184262864322260010771268833293739273352749920535545906152312239668243486929650974837150729401556671427395526884615633384770135505398772512886867410023926908838713281573634982083350674453366471095572189621305362319340009993855421465013374657093140632460800956024197456609728889177383904822394018935861225672969691731940777848230530858730961294928189896502638513633845877280645303066338989854172550273691700402337123477938334460738824130417882010930102196557113020470770744554662653147581848270181781175290802959418545184705138985812642705862803546483978666156610582002077109558780338420174416779503574473662726342253248384035904527950990306379540616485072298078187075923291542265534892409627347906565418472929308813181857494650502608367706733818277943872629143884475831947842600936051026153739946149162781878214215497197395885494426021099824918636959149176257484665842972879965077509061238983192921925210937713941520288842832924615690568440789208774434883069482346487900945040351807814268762471493303392962153332390750497187036297765393677171931300116304759772541341704113795747028885744048874893302184846704547101309137008601500993714593563282090723723605241829964954051540305822102719407972033075173586160607089651358830321557178939619847331265035003504654154423253236574378708815475922755187486011560660158189561962416081895906183041436790004523744146941942959486292200443149202747634541252150170331224356926410235843262638033668116829750338734320390998141495020650615918252814271654273594825419382197166803149889210945833769471517226609680376609446166335405804380713374823711477146783487704176956845694299827084586088886189164282365632242417817062314919946618257453935015765270695659953905097952019705126043522950352224306941612610228043040172552568277271441802055725826488171759332)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [4753999269073784576075503768577,3307908780684086572792720856067,2852329916837526664636671726596,2733473164185317259833700914181,3248480404358026903089242706951,3248480404358026903088705836040,41216362200272439403626001102967818,5031297842006212819711761978379,4575694797429831507103957062668,3288099321908733349558586053645,3288099321908679299764377228302,4753999269073820613670764811279,4753999269073820613670763238416,4575714142308998702819847902225,4753999269073820613668615754770,4892646137688395506226247963667,3307908780684086572791647114262,3307908780684086572792722691095,3248480404358026903089244673048,3248461060364195340917863093273,3248480403177309174984658392090,3248480404357900795702069695515,3307929330356966659838521578524,26936277996459205673996728802874398,4753981135186526394226968138783,26611551472501989533895802172478500,81320599337386894543849952298259388102625490464554037447683731988031702085730577086653808476332496026387611751466,7602057936872654852432700430013319804888357645171176870959,372203474579307724337596985681841820721,3479275619725248328983523385117586881175983155,18912333322331181515754800965945748105815397433,26611719851690145441419647567270971,26611719851689850257485671195481149,82372746418955623133321765683315617287399772436307201874351828126251168006418506399813288108818774705701493249088,329669314529127012119054462652943701058,329669314529127012119036443856387707971,36348613544294680118112756166530116,82372746418955623667326692203054695812179316821356545763684928506778905334742433095260735912398349047068394361926,84326733843337401075519962990055814499972416052581842217620046682395407199212547723494495582701467637161591411784,204715715834672574343773432228915319881,265862475865002155865607695309296112714,2918337352985941592883281858904180409832523,3288099320875715681430851163212,34238985495089327422093531833013325,83124280040957198462840548924499673941956066587540782443817913704970916178353868200441081695528466061209240704079,27748455804794756830026510030836818,312791155337428346418355162959130924047088959096459237114491758640253285910388155980648091850508119087738038347994200,353595011675925481313622101479824364633,7413156490676992773652318755940502630261547381442117896323609817645404580754898022419159493637919672658662490,297767842749079284194486322639906280540,297767842749079285079930038177964758110,41216391921713714629284258033079392,171958756330810542966230256407258353567916395917849799079024114761256679283152094429418595970305494269102180980810227252937725025,1677031148742631301095789977472634523882595,22068687851214777970012093631698021,329669314529127008725411999445253887080,11330096293040006539402480719477573655202960492,3248480404358008888690196354159,81323296498485094913502734922044960919753676799335816373539695034311736727535610012549465094879637208220383155322,138253991962742876746046859520825103484,26449272401930184010181749831210109,269408099157023010857464874322448136472502234062623874,337644682622696886934710375181049500803,200727545634048443732645679314963469449,3044563283066340295854652872514287181408880999411533546146357949704943479830043401818383036089990704088016651674504274181774196708495,181245383063859461870383145730450198027520330601618,180786690857339584946068513695331816595,35374384433056663080426609337603221,5877887139399834095167569058277640282284994991622369881217373697217687,22717804237470210811408947867817114,3723877189608053087101741962405,2700651024622568841397317967286723029669033,370973870057689524152111469669818114557395929374648514961815205676627302438337322763669516146911652415541242062818826341964682414,289791500624486714044802218223879197872,353584951580955029456525739244800513203,353584951561122601090581810463697343671,206045106198746787804854419809362547897,30505942512518736502702754286441662,329669314529129430709572300759698511039,269408099157033899893044085076450046244453651451057345,22717804197571231167230731606037699,287035627364585074915766435255921340531836658839319764661681299104794053693399874708084351427978775396096603806549490205196391629,26611551472501694331934220267066574,350936555684355638941192705867319153872,26936099727048771907200412662764755,22717804197571378615075934646605017,36348613544294975356118543554843866,354245183993957794326849152608494523612,180789044280397931634582743388680099038,180789044448835153395172324861439907039,3307908780684068547398826661091,30505942510100884899502292956058853,186104251976621769614739479548425147624,227315350279731086245170045999448265962,354245183993957793293813470082250151148,41468604950067456087281,26611551472500956462171267321206006,305894392304739347474289911,36348583901434320983144962203849979,186104251986539796891247931305524663548,3723874771756449886640411514110,41216362200273177273388949485032704,30506011848043777960030392468411649,38944762012252738467188707616101634,206045106109543777467506034965490144516,30506011845625926320768148233295109,297767842154864438560044946779058640136,2562385144524212986983048674317560814331731251191932999083611106073885727251073776588038238521056218022226468740951807241,99637564528846697313837200830176748118300551903567103827055883,297767842154864438560044735667725440276,38944762031595994230822947792098581,40242836246230291289558373325346074,30505942512520360158487805540701467,329669314529127012267511116365095769373,2896650335486922270927977336381814061733150,281815889647099267244372945263656178975,20991059122413396394880622495019825286876602787498021903382929996485358904771849619389482152162775298121819394444224003937570,265862475835275876673440246468148991268,11062503686205093260427672151650747025093367077,4753999269073820598275452966188,204715716399240931513455381269547980079,373681720600139338772849033094368693819187398044126584253809508015950747714147835923968223308737443756667972907924913922362152242,679722789401884042333007096748586269201656316325202099311406777249873938737039414137433660370077454770101765214934324,186104251986504738041974677508349728053,343610791803286033674377261040223229239,2967421101444536439310473484624526974522687,265862476172035466043487901105787508034,1426203646406363384273394832708,21905774902143333542426947486848325,23853123972656866553195402505590086,36347989618887069755918813199603015,36348613544293647046421249882330440,40242806535670677038394628600501578,32453915507237153225034192329905484,5199430377267353556949168985422,5556140887739887628072771786064,5318275039185573230972252689746,5159874335076400882013458011475,3723877190198438934259764467031,19472262163277692097322184831276377,20445896999212123640973902074778970,15577564092362419610404890259658075,19472222495993072064118043697124700,15578039514540277747539672810263901,19473292221276414624823875779171678,19473054507772880967357754018108767,30506011848043777959997407119578464,180786690887050145741343654714395563361,20991059103942353009570121837981256172771944262467012047651060647424616932271370400388321409828061125360872349279189161055587,12163153803728328577565910284213934884717501319787528328548,1676260544721728072397509576487847205041532556463740261,1341079759840499971006083886958106937775303147144090983,379773847114225313501139136626333666601158882735362302870954285849319394828919825391606978272776552096910689398690005339330418024,4277164151736871524390077715798976034298617049206127077783896878895702725649084304966518662300559668807062279345263449449,41964343434077515671559410883274785456875522759202093493273469692433208682,48552154674371923907947,116206172975351285749495274169052813320841785852617940810313314369694837136306557541633003543595160940,55635704398676391728493,27422946905149825990960749471700335,44867176101329992963947234995574129,45110396607160740651623356712457586,13069576964273974769410437655799813804353867091960876078451,4753999269073820613670762747254,26611363294734209913816903898600825,43242939167307185580800907216590204,329669314529129429675545782333893776766,297767842471780716280275107762575250815,26611551472500956498200064340235648,186104251986503528821133269484504782210,186104252313359593744520944820638881156,41216362199064251453774320310326661,26611551490636024402067829469484422,102823138695,43242770778445114142980012639425928,297766625527204496294479848006830003593,30506011848043777960028198278010252,3723878398533908756912188167566,2703749302401941072917420938640,186104252313359596696414343177611482516,37159692092101738279995128829875606,4714380351523042100796253967767,13069576964274287034289060568319288050555597470766064571800,2177945402042579981707936028535229224818074,337644682622688423272246417401647568283,12533438077971378875272421178090791512704128415,25078420473557216935924106241356723845020308853349830582861096713677344986703975380182279118039563415028304564841891974791642066209314208,84326733843337401075617742706759220746306243609563073322172803252504913980160490279061704440861614099522807502242,346270140607149570930146650425288463779,297767842471780714951839303084682515876,12176773166748799625150492976980727700895405479,2052702877929124645903210152585007542146476,281815159004974887521045105129060308398,186104251986504738041974677510765647279,3288119873500074831258585699761,40242836246231324289218684319471026,30830530399284353119635293014463923,12176773166748799644962375064497673980281460150,40242806535668758018520627474339256,297766625527204495851613866253631886778,353584464634741726735062828236680893885,4413967334100946643809247234705998943927807307226825201091,3941850151993125098955074540998,329669071140206931710863664183571387847,343611846874858987872655140025574593994,32454083870705731396463146419361228,88324478413,297767842471780715985055144992405722574,42269215117469833962630544577697231,138253991913213185178547718289151759825,26611551472500808888218682208196051,186104251986525289929022537142123075028,2562387610757053458006655055005471933830448801083706604300394672029483917570864635451239576971810449002639893319326471637,5467050308832397432784811922902,38944762012252443229207136328717783,9119519460973605978293753684364025425070204665392439018291059977080575758070702410251734435630722647152760281,356903071761135192403415331643026675163,24989711411647997950219589423764958,25151990495518135063633940775212511,40567315194272303165123300609856992,16815752882973031264018844044219092818731308517,981857267761816041794479107467046047020689112090908135,40288013329350044784104,690804603644631188882217803169679537334445883736676034034508282501293177864957449423620831435218819486429281897256432,22717804237470505995342924239607281,3723877190198438932060203423220,30506011848043778176170189234279926,30506011848044368562052540487341559,2079974648880942740414072582413032609486328,186104251986542219170141813230673630713,30506011848043777617684252483950074,190364379786527528689797573576860951731489330009595,38944762012252443265240331392652796,30506001942105612037758934926005757,16771532548706926071782096388104492742973494783]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 681350394086821409138107573317697820520381247693304192117869690772624502910947950445117851997085337915916867626538416713209187938950388747790663903205332441426964174067185434901294303908876100641933808520565321034459476685985015408203004824354850084300378415923413837368663077608860880792778028792542911283798807521511191108783670856946245257533415344354923576682051022600646377601752695775075289212912885460897864192326097523969135269031143559078583796107550239879698985441803570561462235445873256171334317755897677851298651796956444236876160720288624033539152373485987259773595670035268135120747593314612872966363637185999814928386608362792358997164191626653070274287304708662855360512442598880753777187726499310973073403063684896967431581169084563833025569209568471286152320307529135044570762236803264298310401495995985042589602344058938183576815824026585082448385602066671105758489783208786768876849950836783718558823950073703914384693801230181013995431310478348143411314349658475351175326155150294203579670802007198397889545383115438448961071884260093087332073691938199684543350365470083288778646884058023534551953185617753774345210387938359996427021929751070138541142121917443351643162561058372042033301194036003010167186453996862923354354473014251845534273309780570493860427421454717303175084686691717037790341684206783782551272091344524932760505992031588952736010911524803982585709455164953924876723747540634166776665474733008992571533576211911933720591557958954845698484309800429235727835387166323239815656085208263281763538376579595609098815781935474640523414279435005652738984295789443770563668642491542163000963909348058019986621459874370268916046943076980431092994275717768452974921702270554612765792529507208704440248777513778143193043858251088161283603562621783686064986585283621608589532988355003020973327462718364917332220186379389560984073279844416344911545617407996511138975817235828307281826872309664129437776341650959097158759555157088294628190163669312480433294271320744385280058642830532659325307681185876539184036062640612962950960256750400767360824171595328276568802097233854054670060107129765628117984359550256658311117547147776134581197215244637468703496886504219397236507799437270521456161786134867853751876955075795680856448143243420495126495671542641807164662804005505061882789464221721514614449132704311237586794347643408895806528686433758037047045197326959324887119819250500619918465193242811144234756750520328861666465835595406888447835481807818525020358512580263323436477321265764999351837850436345786288149219727366731181205002050180342825344663430187720457675219166852610994303857339732433704099527642464382907455815007054141137411073570817293177932823581390198085228184967376124934610628436464390264436622146397234078368298388879829975881887005511007867307649520040250257036308161928815283100898634317859462173254445848591709752839657830313538218606652002182524536484176004562254045185587857747180291685763985738308762851636857930937326959269889352242061973100867249105383758976736694293428921594642915354096078922964211085342619335575444490283965317346573226243538461920335352496257154611391894609764644368397489220004760100831730722412044857525324208809938240976773113253405717551949432517626979638947623011434025043072712324562136576265446884483925375312106787147925941195904616313506907616644638242840870336443816527506773674324375916457070007487572151288974364639246032586791650036034476423420947810980539172307457716703886445130619473590666019421914708312655450329031966480721948209131354071097836449290702105512197114814347697886590151221180667543296736163151163013009383207736785905479423100798824603774003485121296110473874062969908029611210944002560960189470145405507637074694760804049689762084925156881577706753405459065039006690024847455615984075599049429777949961465477903030529412050108080252156883833814222535324028130120940591493055767469485076518234759734965421744704864130525263882112602732497439784345434179259326238163026130349477011498447067524204904883426602642575473875239017089636484897732794926030364609234)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [544820047530921246336941688427400880280833057664112138,167499928754901619193569540782799754765,22717804196366732980586532435432974,30506001942105612037725949577172498,289791419692923541869925797892537849363,42269215117471162128203851665413652,2052724147767557444167490197129870675383842,5877887139399834095167569058277644270212371261613661063773331877271076,159522126346279576664389773478849189415,30506001937267399659799836700087850,37930559479656249562668,4753999269073784573876480513581,227315350279694818322863526147483538991,1306826526676585515162572902202533158360625,19472915877828194795347680277337653,30506001937269170889504483959412278,2836678226773098446245709926353118872802871,10055266896845168839516816857113802047068941555473170372288494742200235523041219577891836626408234383271106104,3773350051625434138254670108222,350926495292236060458169623517155628608,122767925149700321522612780850405677416901294145297578119590626188924696133904685311303543074664322632,835967140690066842693339587155652469989094301820772304196784428617,353584464723875827563219733036420634187,5476950207681667727348360910416,330047521977629370054973009,45110396656728470197317215730112082,40242836246231619833434049112184404,250574081778457597195904783995239503445,3248457433439234608620227499608,297767842471780716280275101165505484378,30830530399284352705286530546439771,1486422505706640579242003248976725815694941,46359112196560707214494523513956746411274277677656531112177036846438889316395027279100647198474649798111712310389389723276895,99641144941285740409535997086775004332027092878841985665078880,2060145019191591904061881325153,2060145019929749903983484868194,5278679097571677947133996209763,181448059778641439907432735099429426788,14604483842678171126063670352778855,539746387153924150805006531880291308184850249113023757987965146731,12533438077971378964404104006638171305441072749,38944762031595994212804151236105838,26611719850481367213785215750379119,36663613475681846271812945831373013539505639246025000904132392460279191159,30507170559920549075934712162981496,2535573241235889011043306935930,980554908393378670689491457661,221991379800125964548475226141070136958,170161630516370148104082338084549236352,140912772126152476445967750501308438146,159524560086853817837866151363186267781,2297479706371015247882354832529979902781570971047400789317395991818802715894584970,43243127347495326209808013375739532,13143681514011552953858130199951982725437948920181880723087,127615705311688316764887603774697674386,329669071140206931710287196826682005139,19554471407518985271453898510112409,1377625206665916067359056995667181249959578,84326733847823452378925829454612936327386385740606173887416008787446014373908590738478580985584911123657676396188,27017427490277819836742790129194654,448743822662185165646205231283446763319567383137173070759065990378889896433315,1069699889406013868998261839526,760353910901306385837898070803620606136873871119292072,189999762744103641826122243552342881194195961353898,9119519460973605978281817683789879153992786740664704616379268943197488234043438701356154256567842778348885675,1372178693654796198923281008507583735666349,250567915559458273633900463311363872435,8010868146886651761029707500143984910150915297734660925401663296956396563838518100788580882421501,38944762046103104174284890556077822,48213658949334922403284808269940534622488623243998194091988739,694395242674679947148392369085445025499358011952282791766308335268141300587327141561382859544283775604490,253311981790635976141742887833915973087836778280460066741771564487224066152206,186104251986525289929022521747618109199,3039017943678098663672720313380637774539895436252792371958380251575787877861726930035508287071527571669453735029430231094139103057686,30921872737681517312216408271469517117265674722441001374629289798364403481,1011774209043315592602761645823507953860316814706317083,5716127465422800778849230044678859536672500696740063443786300272613151,3288099321908715335158465959713,26936109663210968817620531005495074,329669314647975300667681436734557001508,1860287681506903976133263956446111519114952424818305344641355326547682635553511291,186104252313359594039542738217725040508,3248480403915251002112605722493,2177945404801116462586411520497713007826816,4753999269073784576075235334029,278644593320595867425281739901218278747926050733860478624069801983688388482959,45284896247276553241224544637428969062182120284991273799049707724197668754679848970174501482777301320256499275244239201605521,2545508194359081508013948278674,312791155649377756825929474107956605644680789308479266832903463770891501713611926675126847777769097455599971609974690,774433390843638621351911055845999725376555007051962193493211670363353612479051812106537400022037501610077035925832623693020617929727159608383421,1991933631607146869545336186119631318557041601463443930327441051355840562367498465230021950498538786265278792266841356804042256255683242140351419450276317334591639729295188069154134015]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 27328090858508918522349300658609318719394623966354612021581829951537712501268870607832490378004587895218352920350675772827989853310610599525557907808742278163297565418021927897241621070456302399219206732525378194367426276209188401156472914882729790503745512358283890215244287301525379093955412906267979127956047059890894494076702665698586349296036934975409892100061754512205378893193077183864428150495397095599481869326413530510150733468315921658307984922086915378926086549938159065964818156202504689758060497648130836545506394812488626385889304317657346316232221169959767047287879005763593242220524582525963835514398195281465715986217228640800545122215460268656865462175723012769175258711837358267703704813553493170237572169666535672747402546443718671241648383561011223099905777934231512699201306100213916063976581760212719864200534076896952705781483013267421209166625345596746916046090977656097883632764993294745295151969599888105375389253825605405414115631704510876564251389061978916912105234512673570952385581469475771629550026594006511545324715781157283956572973001735115637864878733809623351111038696439551467258345312817322268572284490022800245521181231117013263374957646079985052359626732246053812314648273921314857909626122421071063995553875280599276063563132662943165046075170133697910346241428035555345099303146603641667450222769016813930508475436036044149868733005070837311847586672645291983327507014997426619705816707396766295845788898524850595201853762033005256267284104126303259850384259352172400427761755986723895420178889299070221095289099268244040268411122804059545951277624890656626406694790602677864185143287945647411748525946169811624184687614745165753397449155574656232316379808070005680606178877871872646888986597409206111942637944442197373672092730292770151076457292417640979966283263860293845329402734570430663557650856084064205246113750716070193852188261208746490314825238943043264804832477843733646659446200165969102204849309233083741118927634642737588476385854615392209658459786417924856823707178279148413861080427396028299948304723654287964188652072017951315151629474858370181724148366764447060586994172258282282730519955608703851471321752630124481267348690278179345042225074643769717579994956347729669168366728900778978407235595972753839884602157889163353147241109005746441139037158159588086907383334084600923725614061980070290031099618536805144987404732964839164152630632822305604347692535128528046452662375637825614212550749928836741299627021618472245542422114996046739411147877759496700489596467864001870602287339665464342794116398414542211132269759003337732824038566350811292917756424968763170480251107628887279080982844337797525643905225916528275711531595628911272876390688572151236856359803999410624567058042452318961409870825389563413814118143005939589666721342282795134352616653107666484968917078017368449814866747059605842371947059968361659519634542239837593165404423986838916107141442504465289152716908005211890987653643892148176224639758438648437920509403698185782946009845274604842186822926943201958605746541778102463500931784272878510793882155391639804033166298919496815289170568866090296241754264778972036943553495437)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [37272707658856088435561872771542259065653299353656,26937228762215408602984871358765220,27423036036831769076487460338374857,25513157709174282682218376104739414928141933905928956340705487,36348306535165232581810368572037334,1556484998800143189037115242980235967898655606693796174,22717893406630182488684620081797531,22068687851214777970012095779477923,568963797515528647426832455047263194192205232624069998391120623990178711523306034327552078223712691788196,26611719850481367339888204340009382,2562385146778979052109177514945104818487462086464921888142610326034405327461477135383069415488734030921532203410590374311,180788070724733333709302514495789767082,2700641055006952283004910642276899954891179,1372168057234364518427883374260598168394159,175401428183101427229673256049110113534677575178672,50621589134723390558642050883893726218864916970836373746588089,167492788306722134821266299056900184508,20445897010097916848299105818155453,37159692092102181001852897859115454,13070103765463135331502226614322835946057890073998031690176,43162166088271974506668072732367297,1484751216796856746489698829498650162331813920358537669,26611719851690145459447255248673222,6277856098601121607651014399287357550922914288303914621389,99641144869444530898834146744418913056486835716045420183951829,2700651024622608455476213934232889858726358,34014232647260450506971616765847073281657789413167633436292456676602255833,30921872737681517483879854822070529824324481022484722605762145268655036890,49476786744548233638206415397453607270119328976443376027144841817663740382,5877887139399834095167569058277644270212371261613808637725921553684960,310731128330524669939554785,304676610985093440596875746,167500983351056030724199572138435942889,167500983499626973458188425844754487787,38182532481019269972799189374444812289464170948822640015846490833826494850776005646200400645098146741926766942719]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 711436325194925413123678415250698077661376915543763262094508593312093673578209391180865430609078419093607891298584072856944312663938828835791338020876405324998712325196544044960738092387145471997707698581420088103311217973865933685439669587518250931730476791694258502837683405183020104253719665777115175759816829095366437421717680423390115288058591227238407685231419564552814481933408038785322754243070322384123116098977938872569793533975595306080292452752813132622507351403553982289520550050360351551661451274246865437291865560797165158803116771011003308014474693967608753973937289357141330828291835379241262447475048185215423850564072962677415823220790834516557141500390652318165328403993815626918332985921808506544702830457587908772513486874393718159382133824806604478514400406079099236954078995135848589580519968922662832292414895744631986303654740114456610903366313919112583371805641159495505301277087918270865634834222853240933893258188013621287702363034850492499612839110687128233011069992677873109169896525469657978362673380999533034966239116037414308269730978642043128914313438989013920577280737331734180875637241720569994192413167800903861462048355591177267929912185181211336496550716070727901221970893557790116232434188061495642003697050132246548362898584774606657654218155965462780305604522292560986020700218317262523428191212929474324308779836852110699586664031286691320668906018689319909478309827330025564510864256931344753271725630534402802811006137577427197460162395852365306869119165946360274452834990277031503669865732937045458883023393272720552970362959503511018562166925658813912954417431679643087004262430637513404179362199024262650476939957797669536210547227825889532725344236714024880854019621833232920704949842305507594559590385403169662203770015521026468670206239030546744388954705324566277013877560125885569032676897057535954093880222698850961763614407543148339109138296945914853870593320165164811785093432846926861912998409978590998120783650805918837992071297633093095637306522687768040830663093230502626096656315781566866009302435372088425663752886022683748483134245082324564542009704059534405213572460033832060448371542012476524013455862967395839415563290950268552458850052419802575530626617826106684893205640892755924878945618562747390095302120313023102497388049154407382851670972640432212879845536681584015099601446219070100708542063417163968896830290738848675835851598481183790148076988406839369776401067511188752370895760951200903510777650419083740693928209443970996709887941803646007670629514575419723571806268771049910279266009330595092288531428583580350086046373649496968342437854593844631821680371516385850699578843385057884560701044268976578099218372536597169122102212584684887089180046332868415509223947897397533636827738860603379343496045611667098095304739141040486530313786715656642381633791426985760877807153995634581167264697653788792)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [4660953671999422604095992323195862186067650901887619615843023848893277150026625786231068455405731802125539944,21156353387667399728118806222814914089563066245414355458152164267350707898744579471750481505681889417203263284133619287825006,5268819102129108300886286178927,1383005125890874026729080467310815207747940216016902770,25151990551133740730670292272978547,312791306084521058888762523090218064882968027490757857735077990718917569770425597166853343685879952286041511966120606,1336434866220553276592614698799483674222087685617110733610681527618282605102248011948661775017,750914176948484357746771725165772668113815153842408033921644703918981257717763554174387173009315525182799454632864667928266895524261659199878895940472511258,38182532481019269972754369111620584548611669345955396960343635140218553020363297123059426771414734033124352695111,312791306084509859616937327620777934638440708164708143959905495424963643636830218666466936706331364374241483612593115,171958839053580244383398451579728421567705090500518831539584692777682707095551200461808209173603583686338726346707383731552885759]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 16392017339464161757492885301991490783247710435361878560355029586323874676576973243177904938290674667512404793145816485001260953153787850174375548333423364809480843226033420000632565308358009876767783733552440352575085331382054967933444760766899333787549269393468491905121894876630573453514609470341852117383286615980607198303261875186872371698920175267113375898691812943379969540372406118198642945052674234052408497939974127430213120226934912687285433950091761130198060626454516677010036536858484402008061807669093126373644853823677399194476123997361827097301271026289688281374273909923625675136390008218364586188700622675351684552353437878544761467896186393388958167493997632713764741446469991256000720734649652119111112498967912004028064255394616124446172121712281115575872097654416685875388070579515989179377353219678431608886959096407539199999012875587148564982912237151542556554399181490353470508349834107551468156410533690451048097156938541789308136809229455590417510256431613446392600814939387992342634153146683930657579293654480586014829638341259105518010147498066737861960462972031726360432563538184206102842744961802836274803529571182309012550440504507081772223816090458403124568271775208250515886657340550029565960920877214341610483087584103142989215282208370571265790435646501836634211049020326106395926159967156231272149525698441767943620609573185230488269675370106703799226519746357167066392286130497111891538757079998315282950216197883746383326179775749693962003215995082580184473942906294083369141223583275076840201416834131529754093320008908719981232047533872141734483436500202567242820996168060354489543418670126654463856403685314152790633785758041357454634965390985375230393969067501948015710752710058127492845695811985881653954915036737084227591214561861738748396917628078229470688761736135963806380130481412787505088965436824673545744271917493299597544235887276780625478290708625634702785793848858090855599256921474813043814215565039324840302120788587605520255071639774648791860756239410125600158116758438187287021769731785063246557718766385062382522759320454547001688142524940728797929562266975206234581009916124435186203816103173042510162204644678901922508385549195930524562427745333845675876663792964088012635260251790984523416079011785670141641805234390812824089330142352780376823935825415641490842272401667365733679878250324401043320320307112056843891035248246722989224394423568033955217583209926161195177620190066328333911213407319616047112642226498999914654480677199776508126911970804661814964211124428848716674884426516931210945354747417124265866635551841864359224780825569210841756684825082023134023236616424527865630452327784472485403912292150589191014026915215788373988968812602883107354078631691853)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [2700651024622568861949056900735418999675963,568964071288992017101561562890119895760188253866983484593154496618055515474323848392948172618334082276570,4463082021023415746695284920643673435598809342889020202203,26936258217225494326579274665303261,898207095201810431806486671259237984049423000191002910072139979781455912568475926878333269305386395081951,2177973983284185192088931761632634967268577,43242859934308968200162970861477091,297766625527204495851613866249605356772,3723877190198438901274415635685,3248500954916242623680628399335,38633489352893529549346495343953309169140438812380370761023729529721574162679512064653310544000539204261666462952,353595011656118440685056017081438379241,25487001078328769431269083096751658573132658465663452047357118794357303118514389979206596468906865591076898957060087323866864418958712045,45617381099068037539698900657379824564067800641584817546423893030919383269253310267663169298276001531709965371159284704976114,4660951425692861371981052787849040455578947161261110200973805531432848756581973754836104234363641185804852467,186104251956814728986173395150039129332,329669071140206929054262294993610218741,674797538627334732430270642535981183831726757391981233413449737319451956351978828411297626048273232121622613003967734,4660951425692861486067003220254096166023634886141810920018446524344415137424410054126892849038797533087898871,4660951429520950776456908853397174604976591914421645213878336358284681949186265428899678095907265772976708856,4716002118272668675983073139567673409535311224945319232265980193989869452988935559096238439497137539304758524,194748527886597060954438363504550474099199276326345,38944762031595994302880543442181578,4660951425692861327158303347365144638042990308009917329387849403236513800281071112104805683672872372987338187,171958756320722397916916141693697953992485432572386972502647146253161652750967491422244881881250360532102486591173303505143307775]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 595808317572350864604917561333540656048092382190069053349065504923384468494584285312287746099030869851311826715110589203698709647818264017049768214553157820501104142568824980471419188008840460040979688263114057615070867135102823359645546844981303335903164660313364195776632616637718908675533922160935133485431307776733412554909498710862573881094310156119354946217824495713696089414258467551927028557270926552346313387619009212051253858867622782058047683464661282721415903172808031218787353794632261707853224008193567636384064976036966696277495027677862066809487606553591669123599646334537185498190743030632131073504966920791323638726367442210532836725706029464800412287843702260732838951959303096274355756750626071642535247550295022814813774392259319577569590118132443471232738793690265579929611840724625132354988390429515966001663902820927577825114644223884017154906748960193671017511679155514410453224844415803759966617479171052744973791235118885654803892623343690338996188467145919792244719433388174898594032053113293224634416250023321911853463277532336134781966657189070169983524374774026776339725785269514317137688662281230131228009274292478089662503165428821379502842821536306591781700544213832081468151429525590711040456391263575723893253965967410217727190627402911709993673846035532745039277832476778789717434200738159132853926755451093767242109528833550733435954594972603636169746880817787251022687512647828328097620119117698197477373015594485708130483561710368567688613954594740964574591236390729786324849382185348682310364894785891431935782786213970281902095272987299152260406316879892479478133535690448189357954665533615528224124147073299947316171311027084415202050010679446189570014020785717453486828583728375586340251455236489680327948097274310789364506059422758713321483987788511201071033059580252146347671438636924318199741714438569671923861885871765766128357663861333266101364599826004080385585907968924251936719307927480464579747045780089762959610691652486096941698458408306145321523488306428494639580115852138880899801916064375747535703460754134422828370846864151814573509065406310707595389741635346713775225606622987653970332231648670796164632140906456828218913735440487413610340848357069390035749161774035897854779827950452886605426877805732445194830756207879657079145960575494825602782970680477433514948315090834753609024151117796765124717280526686157536059316930819938594574970495731855206022822608645868541431793154791076593259238659997526628311092222013742527783801176006544394446933316052379350707476583921097755605005136270199574649807722337414152301822771789091320941390471059988763310049450806131046961563601536825318748114635150706361551046229491368479821052788572935914964851104243484203525571938734526488653943183548804715770145950393587629817439659158617746181909878004822853752424937334373805105123535907232)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [568963797081648111225378826582659257573607215333241861497540210356019751010793704280294302719127748451869,30505942508891959097928450569903646,319035490404372015081274804795230494240,297767842471780715394615212848554450466,4716002118272668675988544241573462441021226567693519869742452337444919892846564987265155059800091094977453609,5124464892984358601396311567706360341982413508409871692622329806172916904545322304029432841552391514991917655435709095466,5124464892984211797326638310269127456121014842624088979110494496314585347089992039331258513460651897515718250330616602155,5124464892984358612595035278595378908153442862318882306319316558241964076764513822109804995133311776098820059126867009112,5124464892984303537271277913109221529193482065239036384825967245032712802576545266949663289865266668977177603773661552218,122767925149700321522612780850405677416900691420907390293396967577683435134680267870635673547524120499,2052652364263082177601238731893233334460342,2052652364263082182445058595743188119560120,200602340649638467309850074452056441200032125427644,109644420801002249976377767487699949224782277559938303501036002550464978138708429771962464012526002109,1782773906576925186282236256190,4035078225666132099681057697585540091843945411985644308048000487737254364609587542829190873847465820144060148716862021567,2743953286622677804845989246339009188725167161143783538035284698713301359685313826558737249013052750211317809835579383744,492563259969010266074347863474797374492669117673907518208937152945299135617355344645435283234835601405637402445324225,334955235183432349224363921672242332608052631975559513920322839198400679508051827743028613475308415967851839110619074,40242806535669791468534312994348995,40888090232352581692427236532256144117193924801704042226601909081836020447760232878787672543372519294683190501316,5278669425574825219746456313797,33055360824656954160587224658720885125458416842930972843452743918364008650784672091209067019112934154627906966487759155470278,33055360824656954160587224658720885125458113278675435182749037903347971871083627164511591348957747094297446509423256737521607,33055360824656954160587224658720885125458416842930973064362546908996351128286193714247920758895695552925357876650741537546184,334955235183432349224363921672242332608052631975559513920322839198399948578778189408501636278437673229901713610219465,2743953286622677804845989246339009188725167161143783538035284698713298366529960572870890401589720498684270173686534873034,2743953286622677804845989246339009188725167161143783538035284698713301359685313826560066882736257901631894429036114452427,4035078225666132099673948932481210685200850299676345525625979629005324840022487043533059202592798773628309900961261920204,4035078225666132099681058531992144635862825418362422524263402339480927340456935436046738570896823276159779363206146924493,3248500958310695756813893377998,40888090232352581692427236532256144117193924801704042226601909081835931222995384449279984897270223782946986368975,379773847114225313501139136626333666601158882735362302870954164518039052748315123547830095684752842482100909450895463190716587984,312791155612668341321921083367322365538020274226580670420997548195698506918274605611886417168258818886333895022845905,5003421929948887968385788023149272315450754861050790018413353896424867309674540101420275376689531024044552475138622332882,3298025816684304179289891381205,544809817019459930016514262633569652330103257369255894,54778298664817525103296537021905122473538230828471323106775377514218299353,312791155594304672812638669797110978949485101521670898562453603916672960920040361000281039745798967177648191368699867,40888090232352581692427236532256188584070952621401308558491421447340146194145579587841510351093905340234081607644,5120215518397971807012783366110,195846304571209691234776208689040940844425784270815,506851563561863459750542385569008290795428885751933686323007823840,539746387423667312336533672536162762918607707192265370283100184545,546330414350060317990332125799216692402529003939438540164006256610,41216391921714895419078755432701923,33055360824656954160587224658720885125458416842930972843439263945030433330887338583665557203776115582416636680247207350345701,40888090232352581692472055799887567868554629039407167082263624936876971022824968769009506839691058923691634171878,817186953139509891532281859456800929152651764579803114,227315350190570389196951895302423683051,3111107355559733768201332045793660310614789302633571674573580011095987099488704032641625014296106546810403210309032022436379034230764,3111309755280172168043959239684082807219959718677797491116836054822872460038278084262438582052074633792758400629464244707870982119406,42269740080219444293412437196152816,13070103765463135331502226938910752933639117512372444569585,1524585311272286708493139991796397031825394,4716002118273135931316710189557043869642206142796800122445806026727605937700932742508275877878156510684618739,45615424231674233048614063195766072489636134607782696128784283704244650810291884360025406139589575827664570624584235366850548,5003421929948979708330427626066779226725938343975424262151158083216888584807189948019340921869095016577415037672380014581,610769278558225062052054153560170590900286034984852738334350654844900195404794236618058868810104938055358223524929526,42269215117471162128214846781693943,312791456391235157142497544282210218209666005116685288790433084847181367113382382957075830241208701531580042185908216,315254232085235109618591593660654115327123141694632332147590682159185534529590591299956158480063647582946467407568889,2582562669242246017995502335284375795763368997582004654897566192265164834457942863924620586479266485656080087565971070970,2582562669242246017995502335284374800752623525015765938486080517292969284106217146990013761835042134757919085966840143867,312791456391266514116768744922514043279903449409603062487196149941578396191941577611240963204654875676014874013573116,270789681169872258610083962922345085950532491783190946624818542674063430782630830736702757735217389017523624713208056138178863101,38483182627592176467113231647907642595935142310071767480281659232957241781475626228052749570938689309437161742334,2582562669543299824813061669547294084365760599271149890116745033238589883593860400958800595497405950763838291322605772799]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 5153145468752674527604461713525382234241916248779671863452306292438863000369968971911275020181291363573557989365359207348903490433142844184846363985295226699776863776947517463203030399173766303311415525068390084917814212044272305174614088318410325242215091514676069536152807314460825313769510974318522765578950004139005076034958248551857343798208841954784191523720748659127681201581187576929641623003536414911127636027913861442682044871586931122931109188740719765248396190356961150457212015730412887819784279619634872559089871650006542806258613570863913335217454178087157647724127847398786959883508049991293666054839613177675582495963405426708190921282147301636229466833092694079589291788191249423407019968656776094957334130180824844691443943026379134633894273744481638242992745607468357524535686615083812171785173612460075186393452776947617808813733643095666810374919650676583866178689517815225926718213767832455364005545566292679789476755083428839983616936869540684279817939340608288593719525186782261323573186716445348338413665556261022379050775174345844355963849299167523955716004240302445275335549545283727532167205815709617465128284874066950668556023360508381422764523036596367695150689845658960352213518029828718171082927202926020584536622292174132597375225563054602394169463783600636235893590619795496420179645281308027393999699756970752910669248207939117016246198171269301287083121986442886622407421900050191644088588931387571272454627033878448208876838060190084770060242048925782655881097840905364404458764521308835827597036444588188488006460020103634349539064738685634269514235983492801352132649252360672053390339585399486876386829858193712424841263630458270853909624136717797281016004432209869520328387975640207451625410301069454947520354849756983193146460877187682465742212784948441045463764669581178616190356716143079954938065115538134087234927936729434920230833676933674465519471692159377756351221299550447029829439642182315259958395291251641572671064582062575433156851875371593707669868344270627627884757343534492635373947630203753333702740344479375493682168856586162825331151534861054230297226892091832413901882514938335276123794397005730719506480274247938715260595848556070203670018818380820009142143085990989030571773164462194323937110295068629754631043244876773666952568075817136834527433694527143375585872953479511734195168120154954991924682599146050720881586095147685054831445667073512041999650893005203454864254083758487145025644047891075789026737727892146032687378812455423831241516703561310455254218973624221567740396459861037314309844640617790368083057653248458003591312088956551075595781726050349202851851235565580130710821850218815232693022305426124327293886217836406667469082478482800570916116145432876404292470293415294787728348624974060117213227363133349383562402432483154880534466923258010153160213552362164106907781929317267991472642082369789538306076026378202327090340541848854184925036622166857681356661353782646758823362069990383300278084699920503999123059867812523130406030469454030441862405203728523849520993488621872690244991673810259512519822688973039088043560648)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [38483182627592176467113227669260983625590764887515423304610395128900974302661518555839766923678367494999606665217,315254232085235109618591593662643408272762287711073701958400235316672594543203138626165306018220490864213964150120451,38483182627592176467113227669260983625590212707356241526880192214136384725817975003131397507883660712362847084548,38182514110632894630449053387596038430315655622478963350066396833412815251659903839639410317631067525278970519558,2750775372360507202112069292939278324770463288896465793822303653338793632796775119116107913650018573234988410719676587578580604657671,184599502406639360829471674037440138433415129136969729606479536814066162699961917628997973193975079733835386365068530082529364217060917354504,38182514110632894630449053387596038430315103442319781572336193918648225674816360286931040901836360742642210938889,315254232085235109618591569215227388590053240533488684693704516654700621396181344237576372894696350736526287736774666,186104251956814728986173456724032462860,22478465324012976577298343906009163274036569384089874743585052251859364738542091179483057486606693493751029053159324768116749,346270140607149572258312223732376182877,38182514128550852567871487071569879800889749372095218781270434563612887809976490440317854698248720728848074907785,287712548676620132616699632285139522196748106356540466013172513968146674079473210212027447436354265752796767168829238934167986355,38182514079275919992080821021615264863087600774362935917139057103999677593829035105026635285423098696002179276988,1069676919372557115727129190589,346273710737157687651634685515381776574,592299588153633791580429285584561047843941459171117836834730673359286284081745178265091398127577161529120418640797891,4660951425692861355681283653809880376882260512015872578446389356474563597091406873043663915437100890046177481,38182514119591873599241751668879186996039618382319700820371771993947949523958923654671585531316337696627864215754,4035078225666132099681057697597764297541310649771847217001168368442175571498963483985792166768562528770190710563380764891,171958756209760191904401101591535488334412031567475900329154289326496463074326975138259076299682536542223917422171558278076670324,656327848222774820299514842489038682705722494824464458998930778406073634546509888452166497113164586316333140087513461,30506001942105612253898731960377719,4660951425692861327158303347365144636607373141401725575822638806506764836373976096460115413581898450238284152,38182514079275920359240261458238636021737291867216060343121546809339419600649179159011618075698921398312319951226,312791155337428339582963008130893000010356334992883679766374159130747855318569939427778478443583425159285626504323451,38182514119592420478721446574901784968779229652297293505963524942123687428970463772572659782885228991535391023484,312791155337428336575126085809072249758413625543581171033203155795965358848647459569603696276129072525526757307163005,4660951425692861486069987159672554885876567179630691845059049261249199223729052837988251806020872733341098366,4660951425692861486051585653520113211277397895928843047918571221590975514634048930573984824910052281437757823,41979636580850028591405075826213755440648938978356725576835104639986996480462623523273351057382808920531613365710727978000768,312791155594304672812638653499827975395499982575285803649403412431210066875492546348547714994642016369427958735151489,568963797081648129626884979026143439528888415351221180581543586137500262092285272419061527998551185006978,4660951430067429701511257003968409702138720984174939062890330332001776159730232028327903591687379886402544003,568963797615653039734957256027963792786323570395466557647018347153349513252421482748377700926316693528964,312791155337428336575126085809072249758413625543581171033203155795965358848647459569928403002720018225612702527627653,312791155337428336575126085809072249758413625543581171032198549775141958399314854132690680168840399483868789535252870,312791155337428336575126085809072249758413625543581171033203155795964262543997164921329857549056674247111338155417991,5124464892984358612595035278623899898438307716459851322868288586600885136556590916357298163744157580092991835680312238472,625545030881872990389560292124606518573514626759908798972510590966255181115638322212371427738047828625528760781873545,312791155337428336575126085809072249758413625543581171033203155795967185725694119209025950864226919871450812105466250,36030112684215477800209658013564843065105988194080839651902850203934108416590849205679551482408069035362343572103926737117579,312791155337428336575126085809072249758413625543581171033203155792971838119984433678167498799574897822665978358636940,5366550819054694341215282155404568123591178264348773693775539794691197387997596780384429262116879595475357029845254119821,5527941436435419700382870090199039838098171976607559132545577674718772688047472134573929029247379874609877300196434616718,661253098997324130201049722501556634431357462233272639832424315081604349767903480312070563651863481689673552382501263,651402597448225510397979962476520730980087527415656278165437241730542919325029177659216997088142252779471895384924560,656327848222774820299514842489038682705722494824464458998930778406073634546466328985643780370002867234572723883712913,636626845124577580693375322438966875803182625189231735664956631703950773660717723679936647242560409414169409888559506,641552095899126890594910202451484827528817592598039916498450168379481488882154875006363430524421023869270238387347859,38182514079275919992080821021615264863087600774362935917139057102903417539575612182201265468062912104353295868308,2562385144524212933223432894947919870020924420453016953100709444302871574242027984304505088598158007082132797762916426133,2582562669242246017995502135011141275117106607509213238353061409174675449420669531824452174283033266358856466051316687254,2582562669242246017995502335259925892702426832042498191748572153178224420356866714359602907616132558293908030704012337559,141425282155735335565181479333778416734949361916938008193137597156099573530557934440202134680012871711133912125960691250747021300748368585112,79967838809709166604508193662830712252723846798371876683417659651590452974758493883854293015846696809936199983513,2562385144524212933223432894947919870020924420453016953100709444302871574242027984304505088598158007082132797762916426138,568963797081648113712541413912970890556656474652954297366946760622373303997438011837957623597483167949211,41979636580850028591405075826213751366576986309384553039943727821230674377525836191400849785101910211769013839037315611206044,204317183291587639602919456866151740243093571800042937206503511398056726414652904549668399545502186334220574578507929319349560331467726365085,2955837852688968136061032252736287414104882054244706929464826231377967023250165760721516395108735770886942757529126160582757589295518,312791155337428336575126085809072249758413625543581171033203155795964993473238125514646149570005020550964783043682719,80118145535006691931093120421025229822475890481502009155142917285897660467097940550005344283447615629221108490656,5003421929948979721770263177659522040199806415228130806815617992651463237797263426299049670195684456251192002677829640609,655096535529137492824131122485909194774313752972289377030041783653100321759620295199906863445119718169535380241621410,4660951425692861327158303347365144636607373141401725575807667914217156789948989173177757549198272564478189987,568963797348654660244843495728586079515129556070128492352436750909969312274644017025797632173446432661924,25077355767040583932146608134026444684609936112498167568394483928172861607468512952404502488299592070223571277250307902016718273375216037,5124464892984340264606107358023288508202462494556566710710643946097174678334552713465383489574731681747880240788252238246,74556796699002082603143994531028899618172016323540016677929173033927449789614302339585865568569937386105148121511,38182514079275919992080821021615264863087600774362935917139057103999632992338638043780352213986553399279167316392,43053832352609464219676707868529161888694875902469267422865848562162759778828990118107737496466021078476845755917921987699113,11539956782058939905039271088254531104898748222310670735104012997435802539011865083910853851820629655431675943421563174413499569371455914,362850814313194949367493009990374257363952719323359598256550268080545070099428751655516280775402069615746634425518773392463995307,379096925802206263917462104602941440707927447756443288727605276408854905239614255385326899727659964509563284380788654781187072428,5366550819054694341215282155404568123591178264348773693780476308363161005758061857733816726632943594781552860399149359533,5255594769605647487753504378482563707116073718563363878813160299439558221309447587307621650899337011178765707774596850094,5124467356060794487866333758905791610895657041483274011071574592242507770561888838562890626095449611469187067090743435695,171958756179495750442732439760186241640131894086460333095329888401236983285274159082885166578041736347785886755011068705934254512,5003424393025470658926303357108657033628482687641552995211976164281209887882287697286224563553160536108134609411213730225,312791155337428336575126085809072249758413625543581171033002288540432985153429475167508477255992135572483577812722098,38182514079275919992080821021615264863087600774362935917114537174980447962762575823041309130306128115134063813043,312791155337428336575126085809072249758413625543581171033203155792972203584618531252569976043904463322451077069119924,1708136490334601449250745998316785049760179557453991531164245970859441350928136625093647946742801126717420189100716974779521894031797,104211139471800262769056100369912584576042924216356227792689501905923696890347903792783970317442502986105574891078112435978009898507412021686,655096535529137492824131122485909194774313752972289377030041783653100321759620295199906863445119718169535380241621431,38182514079275919992080821021615264863087600774362935917016400586759252913858303582151714907122927783457545363896,5659071313056726954897084911419288734602482084930546204616624213872693109929741898494590237975659076502897732013353181625,41979636580850028591405075826213755443135555160405658787612015880721100680964904277260089644585128804997410850773394855666106,6110449276794632155042452243911342269539447492123475928966014752232102654495965878125081792363003155719496124,5376637732640971327893625589670204888725278677602012848119241941578292264027898602115696601419583186397246965123509232061,42269304273333688019813505215668671,493797428545525967735890778237482742580343789405742665857281040613513255981474852777994454804183443940147539453518305,2223854407531835198112936567044669660713969880233953946452968863371698650761162564541710156114408120934810254270997670444068971323899,189066062638603960231308677349144176284487467481949197671138863179476615212366795209807103868639013192822039504087016821614757285238845579775]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 13418930814412017633258069557412669540311698749670023850789245192421718993458921043073312613254859367065135112824781137687813198385498583101298056705919619690146435911954948954745784910884969109264869614192429010275082448426415865721792840885439370413726514898199060920285180456494784458250050383670267631793179270966874942166499744304534871684483820153350836140505514041596854510503376060188273623568688566661694088547324167261559410112473604364686034731049876662277610366203515502418388533512650004094159773020514907391274964458299518151389809756748046241074964496199466449511308245982856407937160839680059126096587564726340802941417477248499134911021293029437136329879010860802696236141732899287227991496365562488456054447142314479748588574343347132911324001818260822458372536021737052620671522600354373015588347917334705314338035148054473780065769952555251135793410009178391825482067570337295323303371744414657625624897391786435407013643082508706221546105049077728562733124533547845168828058175182421436642972306047350568136550036166354885644815989884022098029522223799390107490750353181703354552461156351658165306804441967229801977009319328691758733576461870911733968179229513013931291962793955736915352794842203755741015889302841670339642329669944566017553193474571675895293635650929902830074466291487783010458743271139488673419789900503227974316480912829530184367241254391317022232205239859735010982110914550995558197045660284749536903886023698523952968100249315392079307541039058838408836510397858562929765323871410032741613084713026646888533016729829342196919247025494436387042755125466671560629824184137698893951589294549762666204481749261385087571874940878229321016072812431337984139185648553644365060865320004574648849122078220081565073109867768328733359631939637610631061937300638974331185685931026421594533818140034502937403389806341702645798382944528479382528917283593298969005315565397826213404771948997466128028428667249202468788473212205828379493745563071386902149598193573081181172778233514766733117514684183413512633567379327780292250761133799370064219822488179664451239631817655523624623058990522501765740894341633931823402754798532289842364956838053066336459465976028497907809906847554429758027610897212563943927015206443339501190684243247584411094648410983677266627950980852440229220732823859307766947281465043369371386412090188211251548601072940176514214695027601885485327455525060582594956515104896969106669779532018911502415876867544873301948620462109841350158275832657114790940449712749299297200193454441746282760347073388862585166867082893841882844504794431527905858446976854457203886094325979886397023598445028297527986699559289465625463953769378413324450842087212744726829613102975221857026805944068492557214642466803569426621359409993433883231154128229801532870190785699685400107610989727165164889557434597424430158932276561577992574271032603685955946853455445384061872418979658153529555854457886681023864861354075875319699215398440286928729899066096632575658826016271713164481100744968099196552764517367020139341681665973744734416513924401248885246342485069761121738905545308443451528321528707323882919603382995248852269863275152378593764041363793685205800046443463286798990487613547630970)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [343897017576058180217457120577050564748517417602565632000913328369660839692951319958301631662881607172698990770819924392748884509,38182514079275919992080821021615264874848176603217242762345262314236702781533900871433666523347535699719122690633,22123733193708083800154681260653497764673921651,5003424393025470658924936258582727049993399234959080000457553275615885172060352395053675510434280475101811978312379114349,410065309495309325222770841863141096423974124384055417324253944653485309133066110044336380415619813286554000949355379,109644420801002249976377767487699949224781674835548115674842343939223717139484012331294594485385798516,1529960702877365596240735352364027015701366,312791155337428336575126085809072249758413625543581171033203155795965358937872220429051122581307410946706426648699768,330047522103732358644605818,5009569941119397829474729316172129569443186886307059829054945455367148204991565335062577346799572003722470314,5009569941119397829474729316172129569443186886307059829054945455367093757153671717654136543806042508078719979,41038433660353758905788900644777707588053420348573944954594014487984189686282482010650514296752906484798875345912,7304701201110388539514549768689087236343475889257660141628226833989710388026954560061536742608864168043307523988090452551468060685327936997542168234632232936447]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 279773844056783089377089496932758869862444844424398327174921275314661724795732440252951953082772311044075719650338534481244394294240745418804780172613194135329162914556365496431055407244215796784669700070125871086146219383673020512434487994852893212032967036395853196615647378541694430084851554886473703182256572790687035227987040063443080317152569954299730895247087554936655240964764231715782653025340982774097380271121441951178415252881046307996763810462677502533748780689915450270204799329885173781725852540199932538080928174120308827485374173828277282151110080089360220081113362752812100680511410012043460242306848452861327240100909467213983099685681358111534242833100407184477778008319805909772639556905094873803909187133211900951498157668677476596050105167189759222387851884902706229171173955912197973691094735146371809689066990145457331599002354292227069797446519423360643051138897587269536264570839279585385582404306772601730851472023998025076173787432336501983267594220727516858684442819965136453324764437602570782010003538823027469622570175448455877528983783718117165981574737955502603151730734129272648701230694512260427806315683862938405190945333244282774922910269655429713848376001045863028570543789643385071600324072735043616615064380900850005188051700584054846302261256847203842975709215721221538380371217624680781340205866186861508691042961673660616770156595513237997596973937219442147924373652587276477716566398091025676303785408021305683759111106913353155434086142446322212684518768361016213103447591093099235781487220532611436498788319732724890945386260052742667516378162401471679820367139812026262599560379943176379989689503210588161307251841740378418498524395536158840765775410454359124659275788987059913127032883209910829658334098568743696619242338466382712025724088250627331590462551685652981245191643008379395739806054394890678804114027279665502815433310321862182033451218426775924850078613475484344844897390171523803336082787274023651128163565990597773277299190753079697675384104259144388533084640508371175997387204199113208369871068053650575213360971519975544188267691843683226518262685770396967475534826778405118137999176599498266152628787365249261290526891431242931816247566020465622981744917736398338995225677178637028211401223006075212564705423202290406231920788601918597788174040073547244705778528775304874923277567108369938871472774431639886204206693632161597550744832882770315459499053630478084352245706673031850724877948229756679091325575829975846120656034604800020941623796957928565051216479003136880094936880688640659770665676797599713620556424400978636677837213122835858016888126900092979701034578456049090277622194140789405772202714710954417598278131212914162157823016719754921997962552788718819274112437576614531551900361562944196299165798219941352)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [38182514079275919992080821021615264863087600774362935917139057102903506764340460855127588589449341134538023216156,39665940690084158183132920000008741740260773911207611969650361941885632412534818899996461939376017072985020073433314048975968,2373976629551431589141508342992676754957409,89206238223505424333183399552172435011558553326640799450503339388289876485242335714525720579414426889749456195546004312162382702957718390321414766961762,2562385144524212991459257082333134038182694716911879220304154643719088969104799949606497127169912248346365236591240258659,312791155337428343683991330834038203780110689982569250095243142492455208273176220370009347250458525461442509444064356,2562385144524212991459257082333134037879130461374218516598139627682309268059873252130826971982851917885908172088822309989,2562385144524212991459257082333134038182694716912100130107145276061566470626422988460236909931310545797275399573622334566,312791155337428336575126085809072249854756262733555652709132388863261292420057264739061152906304310670689614535173223,38182514079275920859862223002201929172376793089434859583485392227613473640212002756955048774155895554552566490217,21156353386432479379452752122068036817933641021359205826396129666818692237703486705257139110008343950264267758488576755606634,312791155337428336575126085809072249854756262733555652709132388863261292420057266068694876111455731247308815070241899,38182514079275919992080821021615264874848176603217242762345262312044450325537546007350308786633020995501193012332,20991059103942352826034233198120476388283734221218483308788368617784426719765067057946464347937531238953081080538522657596525,312791155337428336575226226504631560684998380683786828074384410562930621172676924238338092583412009711194753843962990,312791155337428343684825737438582222660117066760785465497094886165431055621069437917706396607914541180656998728967279,4660951425692861327158303347365144638042990308009917329387849403325738565129094971600379490465712303266440304,4660951425692861327158303347365144638042990308009917329387849403236513800280665463912733388170200567062307953,2562385144524212991459257082333134038182694716912431360015189701503833995368311838453886964186445642869893750787779175538,4660951425692861371977570978788895998747228011134772991103704444276313629864985193434675809005341311710110835,2562385144524212991459257082333134038182694716911879206824181310143769071771292406096681790351340037076078996039435134068,312791155337428343683991343058243901145348476185478203263123847413662097649117376971302268347167151592004355962807413,568963797081648123161682905698917091508919189442525733357360106425163280203930798529174324750263546651898,38182514079275919992080821021615264863087600774362935917139057103999543767577778596354047035648132219610362651900,38182514079275920359240265437067420197108334938757244616211910157743021275430166557682623693576081206693523989763,2582562669242502894328731810680956134021115125847020146895221297885696452807707922183627586387385049049432640405683414510,20991059103942352348966362275413359581676857788934454534088397042219765721315072199183414553502799580466925175797482493421040,135891429498398393068847794213111405609019708006266664911951591216143153129876523409976752609662445041,39665940690084158440009247214511282593091026320165977237223273308552296691819442960823544413956540033902592714615331078907378,20991059107636742175830212596622984415821781197201647989398716958800837774633918076750454594220009416253140560244088745600499,15577653234929713199536579652265464,116206172975351285749495274169052813320843995515028440191213293236239568406909760260248584658431878650,925191127759923874443049814649171884907869897863139454653734305652852979459567048346694122534443811437874864340983502079401874175356901681906458557205816831]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 1282406100819718280052048544084519182300487382379173797853801460164076629260337707041696839510301243213357698287457933104700716825570607808458438258383146435790868718862253674842426230345619093397370715311886915404344030722681631429547441135366336391783765839717433838550773168261701138038029722081766345989000450178573138030027663493931501023129992715526147383204838650849616170704796676438686973783383592312489385144000347805672973247486894164969323608235951536881880229760358860650906804227506360084957620336478176028279995825212529453122196504521896735370921656129702344910623597134095039132514359292822055267100503579002742098039648278682982971812300911970347220241151935194692987922080114321325123315400708592817537615690668828390554818234047693567593334137242640257525508238926348339208725072443314487587246818192708880877653708073887212625096484568197094584648638295794006891265360755094512509814375591500015410725647859512281276141501665454874142768992580818769634177825829442500140686636721188587643973324064312187184288551823992101713033111413370784692155323224370152476130987796185720331662560432319046826002757559927541201959636317529695450197027759435995794808340396481580515490956757445224128229799181523644496847594633734953248636474589748240262123321563976229950384582949782266092355943081528486347097989930084652966018183882283708254046809505102242068605860786910568918037879942721246970223937987092509375174145708537283811007500703694065730129807219263897083920882513167439462242096148384780886505038104432251334100655319263817906401488673192373195960687398961715156139943740678523580241373775484188979070051386547996496457965638779679372720407661300671668754172737309040914014843393586251185771120788730030801137608152091604326585114974396011798056162394588834055656728691897318254567305952847795308736178247566486241958818463794120912741508209136109056728884428131762647699892633110331562212117096949175999763676358044006101546175122193085054777904475840326037113656381992529377408904709021414018567732350047724632849459535124677111820127393304705856186283427322445674914149540694433488939892923524471910376532959552031541022953534387630821400275228695774516390627043663359524636166224348444681665122109834629100881780958162645270268250821797954828121723285383963364010432539748075679283433688205957234748762157214894988153826251581178618691916739834262008708076650567248341110480259688503978504185339026171192591296724156006707986516345996463204186255615271745930431229837479004794308655673743098556001870851647296733182169547223202495614511507417230219446935488860660868560659371742626010480696485054723908637884777811948852042865353638483717861223002575295629735556026291014043482377024920046091906715559495730269334100670290994728704847040470186257474608025183071414751202326184216286591189604535032196567661372360036910992409356416996523667884377830378002540668527530245125328960970828252970636880)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [38182514079275919992080821021615264863087600774362935917016415553266948423262119306672195887956620951513068578371,951960969014134770864459652446661220467869810576046133816309469402377687906693959994652204663840595617427,2562385144524212991462264752340719502861355313610116499932573513233900011820858297103562390781016782851484032446910015125,2582562669242502918968932579269097373826461868065107289985083551799041474472382073351212806099007882215995416583797319318,38483182627596004289519327518114619906547300586607235450972808036419404739949194063498566637258903406790226060952,287035792658861410282422269339290961517710123655751253187909369089295453594501060453302794712111762376329445964244324238240097946,315254232085266467959961352821527114677714034932439102573660983705120224657882691286691572893487701072213714015463067,38182514110634261729032007944576921550076292638314981152107079091507946587472141137741859388745622855489675175583,315254232085266466592862826891543479594261352459444348150772318380404402722580458737638454013426694749582615180846752,312791155337428336575126085809072249854756262733555652709132388863262023349330905067673542402726405567928031021999786,2582562669242502914488349469551084515980971748368457297291455128842130204089867204442350241473998418124024015713300752043,312791155594315872084230253901241772761970921801136177308833462256143357887602820297136362894650493208043389150406322,173312846941672109755113229893785097266962871228929537560841143590223384099636871311287066202900725766098170225609215547172562618,38182514079275920359248414078295994551240050876893130275676956131773835817780428559944018111934631566051633112764,568963797081648111225803815058273571712812767549649101014747336855930125855704941595346381830116994033588,315254232085235109618591561066586038598893344488587258767977837128030141841574929509000206913738018605740213045143477,171958756209760191904401101591535488334412031385321033527522800322995586621737813380379191870852273739666652427578629440653076407,142242973697415079929322840031750825913,2562385146628543879680862376376324948357653374806287719134123570593032926546874884470559806637645384993468994861481961434,1377767843686479617838757924522679949278106805000014141801923444500516462362720739480321298661765583018598198856630937194409467299575201287610047453627576175452318021191830593222060003,66752032370580067161553179212228974185941416436718831856728258591466669517346968810937132312891993474085095945436312489747474908217900901082708321334515307863376855950295847560390658435735728820481796095]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 38540080896575498250483176884025219911850005751454330020076813619348936253347001151333605579212370129392870352869037716931927899936245360599182778564530007047662139129417453014464055077740108792661449153853584651085984231725361114533252954856739068835145823041397489446168125898598630939778069089415463543332081851524822263894030178942061157251281378782123280204270704931892586063807663808855307729010967331291369523224981407061823459965127398077167551522209654769032884896609112199521527053149374888708150411778531431091123152752219505903971548297431525881407444178411680359575940619990175965488709401938705633858252309605122332668328944968634389303991761807592019846899339607102039544185936611476166397321947520854897205456483927778327995929412949240539685835205387159644007051415909648137123252387749211575833231504600714843019912609152368439487124948604895137432679048956544893799665667387022807223818595178441657067123384003489385325737959578139167857603615758867368619094218308734839497839899177924101145744251700756655870293049676364672243366541642616642620912248709728083070718438934540743710518076766193481630442223549244218037040177409185861892590149658635658039552547712028837631298976769243713713103233345359724650583196185415868925805181666677919560329398745637336400432953559818432602451019924206903589895141250131544535291358176942583472034017327851813159127829705217516141173947565149225542119208334734214809585474869830361948170365825023427360599400773971099088932800493904645718413966794891963592085108095521647587384089031395359405368032633045898126519504998784311329070201098022931276254921615955978987734445912506266739417306756577484089021983977808748124312296275351949812029455504873555254028255502836620327170840991983302157219294145885209891443840714521117265572446809849154904035938316045042914494619356577218367530113694724555541938292179407279033898730195842072718477113514183266517230011299210178901033446366929978653092525569432510377194370496392995017102821623088743821051227090063926447670422907318759460304124482024792010479701154086155519622668289671134510386857684088605856107652239529388091303380824532363344316541815375947088300957851024583169934165989471670403777291400636553863443324160546715926740664250415575058703654694151507885081324234722171516082230257287751491224875394214354632169415537854287107359399211342963287516603935126678776537909003891241296620665086141804188342987292005502457303469837775895190179404281496284843395085616484210204645114481636251954871045696745504321948994973431765924482909451399440047305702602821242724666573105402053147199719595264664305897742627759715900240670613002371848059492015987742647737273418627912794245515374908495442502771361085303398015182004872481514606757140586970830193164738988159816489535792959240817634694432465285958146857227934281937868859683044901840323363115227746612955454745311749183249714920)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [568963797548903444862428815953119364468525066814107515405119428740240630788642168816527608551225157593215,312791155594304672812638677944259691409333017796634064561941345048830790866727553982233107247217613529468432935921795,1802583365057166528735990622340,625545030881872990389560292127590518700376228666874558694576079715907324533269685906941319553959040517006563131631750,208512755167798028472991454872654425019553168634520450581572994489677899283219802867876903064410730255795224703549456095322941579,312791155337428336575126085809072249758413625543581171032600554002428743011353049470395711602390135480159478785091737,30507051717676777895601103960844442,38182514110632894630404235114368327989414334201557978999371891622828857160089270603041986178366058485991333800095,69453588563907305594014232899865374793655494997978547026769620264870374226849445179743349995204618403,69453588510943372952316751291828522654673729085304831713241420642032417767042514220161692988241717607,4660951429520617020317990639057333078570092554077380784841611250129967982882726793175585146140503982632708522,2562385146628543879681135782684327264194552446100688842455827502977446370656214645632958718559867883338142526517809359310,2562385146628543879681135782692477398242775921019802672680192327769944627154922977174740880014435353323993944061884082639,774433390889066041618155059459609934021365915732087287732769155489160926583866773139583959179163899351357130925282011081970924215326400286140927]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 2259348418117320814367620272308513311722526933911514517064161584067647543559296355609311027226496238006570615580549929934120718182581244799222550092249175684546826638334273572183730010522999114473772545638415500379084454836096621569775125876520622978602614685752515086707851406493308414733193944877152144530165412443941767200982845678882705825464078575028758370896033205036533729559713706904159254250416306472010333101733733582463889795857100674295771185474400464432468602597271715945953640512195209322010850122391001343201761999917187264296281472482983274042029177257163160624792740202081936757023467541504316283190787639705500080923256191738143610592100401665175386513123891103827386730429615350109753888664292932200646831964779004360499416357124122065666940493120202009873725069328115612575822782388149342446602320222961849903632020064545022447027735788527585579995705374728435830424650711415607037576956756858718999570879231638019008105725081905297613691994665102626010803017136591012528655724989082438235584921211376327173384816657831659610013172619803693958998463679262666775462852614902468819751079838110987849850510882578770770647933788765632917504547146873450442523849784971337474472477497281448831835390136976799139034617859127811451993799966564791609818731388008736830626005818426875023859523476897479646991594743170853669709626506880810817930612771463242353756623305394048776196403166642262144777689298443599832971058303679989278173776996646347336353368551871534475261779141218361113841683847251784175750723465120957448187380715994729782087880036100272880867207713464368905017508635231465854141335064746132254339753698631538239811985811984513195348914320723404531805212862582886856030364359255908654165438351526163258248353805814214545326130918083081921761942480834457966185069640267519982804015024191470868604296868951335092038046730888435038113591572872620098723983237106030300927454711917796197081816191538560624249211983144442051553397914077645536864690437115339629889004149497982120107651693282305797638796635869932460713850657887610950499646291421250894851626874411856992618571860722149267340369602865769794452041281696382027857934329477840597662637574579057123069211433516829454221438572097768210981713384891836892751781572016623617398532943332208532275529464297399583837643603074953410042470982687839889577247019441146042327217778108503995055052852159656065228104107594031228361340050896993629387311892867545831679152846620470010402482552413195016878975141120327722757688090945573204048922896748724625849728129341261460551820748513772335098400776911972240172475621398423879666320153622556373861268893497204356945207543068028025878534818111804986479649701336240321254703452396526260611064338204530290706387809626367751060179295655733157386822595951223076886290000260068808141571486441211130021977082720539015637117338670490296660828045)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [8478221253777267206093353429178286454057112025842299000592292924823054615294179715996487105227439]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 176 s13 10752 (Replay.Compact.unpack 176 10752 72696529516690946326153850286594965798919339789327562141540149154215680354790393946405138207586568475210197680837663990378054867938807048820037354877086703844577156218863085727034397192298249547985732770593618506372199388380011617827740234162607875992968994598223223049203009354323978950047729461409757009907610465344285729764501190368641607526806974685784347125953141640068575123716355935914757942716337977558919025902924052070365968362960001188867165493359634986699856980705080905395932802691822273811783481438355961104807950078986961071053215388492561540999851745120350491970176799143227965386346412282823318762809867314195011658396465826515511368251086236973891955487704266761039091141023813239870351424517775710856125754684507454264224027596726149026098229780843074751581353093191421912027783258660685082676908583082713429881345193337820308441308673334649643270503149797891524145820673284887648429471530622183160678851226360139661417482836550141)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 32566525367594646634391880183488720757384035503998846449353602842840250187784 := by
  have h := step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c)))))))))))))) 10927
  rw [show get s14 10927 = 32566525367594646634391880183488720757384035503998846449353602842840250187784 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 32566525367594646634391880183488720757384035503998846449353602842840250187784)
    (b1 : f 1 = true)
    (b9 : f 9 = false)
    (b12 : f 12 = true)
    (b13 : f 13 = true)
    (b20 : f 20 = false)
    (b22 : f 22 = true)
    (b32 : f 32 = false)
    (b36 : f 36 = true)
    (b38 : f 38 = true)
    (b49 : f 49 = true)
    (b56 : f 56 = false)
    (b60 : f 60 = true)
    (b61 : f 61 = true)
    (b63 : f 63 = true)
    (b65 : f 65 = true)
    (b76 : f 76 = false)
    (b77 : f 77 = true)
    (b84 : f 84 = true)
    (b86 : f 86 = true)
    (b91 : f 91 = false)
    (b112 : f 112 = true)
    (b113 : f 113 = true)
    (b125 : f 125 = true)
    (b127 : f 127 = false) : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 255 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 32566525367594646634391880183488720757384035503998846449353602842840250187784 < 2^255 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 255, (32566525367594646634391880183488720757384035503998846449353602842840250187784 : Nat).testBit z.val → z.val=3 ∨ z.val=18 ∨ z.val=25 ∨ z.val=27 ∨ z.val=40 ∨ z.val=45 ∨ z.val=64 ∨ z.val=73 ∨ z.val=77 ∨ z.val=99 ∨ z.val=112 ∨ z.val=121 ∨ z.val=123 ∨ z.val=127 ∨ z.val=131 ∨ z.val=152 ∨ z.val=155 ∨ z.val=169 ∨ z.val=173 ∨ z.val=182 ∨ z.val=225 ∨ z.val=227 ∨ z.val=251 ∨ z.val=254 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b9,b12,b13,b20,b22,b32,b36,b38,b49,b56,b60,b61,b63,b65,b76,b77,b84,b86,b91,b112,b113,b125,b127] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H4_R1.H2 := by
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
    exact Bool.eq_false_iff.mpr (fun z => j3.mp (eq.mp z))
  have b12 : total t p u 12 = true := by
    have eq : total t p u 12 = true ↔ (∃ i, q i = (fun h : Fin 6 => (11 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 11 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 11 (by decide)]
    exact eq.mpr (j10.mpr trivial)
  have b13 : total t p u 13 = true := by
    exact unit27 (f:=total t p u) (x:=slot 12 0) (portPin (p:=p) (d:=u) (t:=t) hp 12 0 (incl (by decide)) (by decide))
  have b20 : total t p u 20 = false := by
    have eq : total t p u 20 = true ↔ (∃ i, q i = (fun h : Fin 6 => (19 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 19 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 19 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j4.mp (eq.mp z))
  have b22 : total t p u 22 = true := by
    exact unit27 (f:=total t p u) (x:=slot 21 0) (portPin (p:=p) (d:=u) (t:=t) hp 21 0 (incl (by decide)) (by decide))
  have b32 : total t p u 32 = false := by
    have eq : total t p u 32 = true ↔ (∃ i, q i = (fun h : Fin 6 => (31 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 31 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 31 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j7.mp (eq.mp z))
  have b36 : total t p u 36 = true := by
    have eq : total t p u 36 = true ↔ (∃ i, q i = (fun h : Fin 6 => (35 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 35 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 35 (by decide)]
    exact eq.mpr (j6.mpr trivial)
  have b38 : total t p u 38 = true := by
    have eq : total t p u 38 = true ↔ (∃ i, q i = (fun h : Fin 6 => (37 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 37 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 37 (by decide)]
    exact eq.mpr (j11.mpr trivial)
  have b49 : total t p u 49 = true := by
    exact unit27 (f:=total t p u) (x:=slot 48 0) (portPin (p:=p) (d:=u) (t:=t) hp 48 0 (incl (by decide)) (by decide))
  have b56 : total t p u 56 = false := by
    have eq : total t p u 56 = true ↔ (∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 55 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 55 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j12.mp (eq.mp z))
  have b60 : total t p u 60 = true := by
    have eq : total t p u 60 = true ↔ (∃ i, q i = (fun h : Fin 6 => (59 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 59 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 59 (by decide)]
    exact eq.mpr (j13.mpr trivial)
  have b61 : total t p u 61 = true := by
    exact unit27 (f:=total t p u) (x:=slot 60 0) (portPin (p:=p) (d:=u) (t:=t) hp 60 0 (incl (by decide)) (by decide))
  have b63 : total t p u 63 = true := by
    have eq : total t p u 63 = true ↔ (∃ i, q i = (fun h : Fin 6 => (62 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 62 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 62 (by decide)]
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
  have b84 : total t p u 84 = true := by
    have eq : total t p u 84 = true ↔ (∃ i, q i = (fun h : Fin 6 => (19 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 19 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 19 (by decide)]
    exact eq.mpr (j9.mpr trivial)
  have b86 : total t p u 86 = true := by
    exact unit27 (f:=total t p u) (x:=slot 21 1) (portPin (p:=p) (d:=u) (t:=t) hp 21 1 (incl (by decide)) (by decide))
  have b91 : total t p u 91 = false := by
    have eq : total t p u 91 = true ↔ (∃ i, q i = (fun h : Fin 6 => (26 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 26 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 26 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j8.mp (eq.mp z))
  have b112 : total t p u 112 = true := by
    have eq : total t p u 112 = true ↔ (∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 47 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 47 (by decide)]
    exact eq.mpr (j5.mpr trivial)
  have b113 : total t p u 113 = true := by
    exact unit27 (f:=total t p u) (x:=slot 48 1) (portPin (p:=p) (d:=u) (t:=t) hp 48 1 (incl (by decide)) (by decide))
  have b125 : total t p u 125 = true := by
    exact unit27 (f:=total t p u) (x:=slot 60 1) (portPin (p:=p) (d:=u) (t:=t) hp 60 1 (incl (by decide)) (by decide))
  have b127 : total t p u 127 = false := by
    have eq : total t p u 127 = true ↔ (∃ i, q i = (fun h : Fin 6 => (62 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 62 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 62 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j0.mp (eq.mp z))
  exact block27 (total t p u) result b1 b9 b12 b13 b20 b22 b32 b36 b38 b49 b56 b60 b61 b63 b65 b76 b77 b84 b86 b91 b112 b113 b125 b127
