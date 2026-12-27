import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H4_R1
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

theorem bLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 72018481422339) (leaf 72020360470531)) (.fork (leaf 72022507954179) (leaf 638797008801739530532833755139))) (.fork (.fork (leaf 4210947) (leaf 4243715)) (.fork (leaf 4268551) (.fork (leaf 4276483) (leaf 4309251))))) (.fork (.fork (.fork (leaf 4334095) (leaf 4342019)) (.fork (leaf 4366867) (.fork (leaf 4374787) (leaf 4399639)))) (.fork (.fork (leaf 37933755179011) (leaf 643768717489364360317315907589)) (.fork (leaf 4227333) (.fork (leaf 4243717) (leaf 4276485)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 17, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 33, 65] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4342021) (leaf 4374789)) (.fork (leaf 21441080778755) (leaf 21441483431939))) (.fork (.fork (leaf 39033669476355) (leaf 21442020302851)) (.fork (leaf 39035280089091) (.fork (leaf 648721082183211673325238550535) (leaf 4210951))))) (.fork (.fork (.fork (leaf 4374791) (leaf 13745036271623)) (.fork (leaf 22541129293831) (.fork (leaf 40133315338247) (leaf 22541666164743)))) (.fork (.fork (leaf 40133852209159) (leaf 40134925950983)) (.fork (leaf 13745036271621) (.fork (leaf 22541129293829) (leaf 40133315338245)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 19] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 19, 35] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 3 [4, 7, 11, 19, 35, 67] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 2 0 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 2 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 20] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 20, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 22541666164741) (leaf 40133852209157)) (.fork (leaf 40134925950981) (leaf 22541666230281))) (.fork (.fork (leaf 40133852274697) (leaf 40134926016521)) (.fork (leaf 40134926082057) (.fork (leaf 57729259741193) (leaf 14844279480323))))) (.fork (.fork (.fork (leaf 14844413698051) (leaf 23641312026627)) (.fork (leaf 41233498071043) (.fork (leaf 24740152582149) (leaf 24740957921293)))) (.fork (.fork (leaf 17043571204103) (leaf 25839664226311)) (.fork (leaf 43431850270727) (.fork (leaf 25840603766799) (leaf 43432789811215)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 20, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 20] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 20, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [12, 20, 36] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [4, 20, 36, 52] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 15] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 39] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 43433863553039) (leaf 43433863536647)) (.fork (leaf 668530540958600925356459376646) (leaf 668530540958528860065840054278))) (.fork (.fork (leaf 668530539777937239348428750854) (leaf 4210959)) (.fork (leaf 4260111) (.fork (leaf 4309263) (leaf 4342031))))) (.fork (.fork (.fork (leaf 9346855575561) (leaf 18143082831885)) (.fork (leaf 79715733987341) (.fork (leaf 79716807745551) (leaf 79716807745545)))) (.fork (.fork (leaf 79717881618449) (leaf 673482905652448238364382035976)) (.fork (leaf 673482905652448238364382052360) (.fork (leaf 673482905652448230117843501064) (leaf 673482905652376172523805573128)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [3, 23, 39] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 3, 15, 39, 71] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 3, 15, 23, 71] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 16, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [4, 16, 72] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [16, 24, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 673463561658670717739598970888) (leaf 4227345)) (.fork (leaf 4260113) (leaf 4292881))) (.fork (.fork (leaf 4309265) (leaf 4342033)) (.fork (leaf 4374801) (.fork (leaf 46730922074117) (leaf 46732801155093))))) (.fork (.fork (.fork (leaf 46732801122309) (leaf 683387635040142859982382211090)) (.fork (leaf 683387633859443150674689409028) (.fork (leaf 4243733) (leaf 4342037)))) (.fork (.fork (leaf 47832446984199) (leaf 688339998553290462583100424198)) (.fork (leaf 4210967) (.fork (leaf 4260119) (leaf 4276503)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 40] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 12, 14, 26, 42, 74] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 12, 14, 2, 26, 74] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 4 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [3, 27, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 15, 3, 27, 75] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4325655) (leaf 4342039)) (.fork (leaf 85214231765019) (leaf 85218258296859))) (.fork (.fork (leaf 85218258313243) (leaf 698225385127853240133640929290)) (.fork (leaf 4210971) (.fork (leaf 4243739) (leaf 4292891))))) (.fork (.fork (.fork (leaf 4325659) (leaf 4342043)) (.fork (leaf 4374811) (.fork (leaf 51129237069845) (leaf 34636831121435)))) (.fork (.fork (leaf 34636696870935) (leaf 34636696870927)) (.fork (leaf 52228882915343) (.fork (leaf 53328528793617) (leaf 53330676293663)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 10, 46] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 31] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 47] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 18143888220177) (leaf 53328528777233)) (.fork (leaf 53330676293661) (leaf 35736342700049))) (.fork (.fork (leaf 53328528744465) (leaf 53330676293657)) (.fork (leaf 53330676293649) (.fork (leaf 70925010083873) (leaf 54428308889603))))) (.fork (.fork (.fork (leaf 54428443107331) (leaf 54428711542787)) (.fork (leaf 29140078370853) (.fork (leaf 24741763391493) (leaf 55528357437477)))) (.fork (.fork (leaf 29140078338053) (leaf 30239724216359)) (.fork (leaf 25841275035655) (.fork (leaf 56628003282983) (leaf 30239321546759)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [18, 1, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [19, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [21, 1, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 50] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 51] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 3] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 56628540153895) (leaf 30239724199943)) (.fork (leaf 727958917284696619459446849542) (.fork (leaf 31339772715047) (leaf 4210983)))) (.fork (.fork (leaf 4260135) (leaf 4358439)) (.fork (leaf 31338833174537) (.fork (leaf 57728185999399) (leaf 57727112241161))))) (.fork (.fork (.fork (leaf 57728186064937) (leaf 732911281978543932467369508872)) (.fork (leaf 732911281978543932467369525256) (.fork (leaf 732911281978543928618877485064) (leaf 732911281978507899821858521096)))) (.fork (.fork (leaf 732911281978543932467369525284) (leaf 732911280207620468745741565960)) (.fork (leaf 4227369) (.fork (leaf 4260137) (leaf 4276521)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 51] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 3] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 19 [17, 23, 27, 3, 51, 83] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [19, 20, 27, 28] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 20 [19, 28, 4] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 20 [19, 28, 52] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 20 [19, 4, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 20 [24, 28, 52] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 24, 28, 4, 52, 84] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4309289) (leaf 4358441)) (.fork (leaf 32438747504683) (leaf 58827026571307))) (.fork (.fork (leaf 737863646672391243276268879882) (leaf 4292907)) (.fork (leaf 95111044505643) (.fork (leaf 95110776053797) (leaf 95111849812011))))) (.fork (.fork (.fork (leaf 95110776053773) (leaf 95111044505637)) (.fork (leaf 95111849844781) (.fork (leaf 95111044505613) (leaf 95111849812005)))) (.fork (.fork (leaf 95110776004621) (leaf 95115071037477)) (.fork (leaf 95111849811981) (.fork (leaf 95115071037453) (leaf 742796666782183246296282071052)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 53] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 20 0 2 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 18, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 30, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 30, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4309293) (leaf 4358445)) (.fork (leaf 25841409253391) (leaf 34637770711055))) (.fork (.fork (leaf 96210421866511) (leaf 96214716899367)) (.fork (leaf 747768376060085867642511212558) (.fork (leaf 747768376060085868192602570766) (leaf 747768376060085868192602603534))))) (.fork (.fork (.fork (leaf 747768376060022817247728025614) (leaf 747768376060085868192602603558)) (.fork (leaf 747768374289135386171611070478) (.fork (leaf 69826437963823) (leaf 4210991)))) (.fork (.fork (leaf 4358447) (leaf 4374831)) (.fork (leaf 26941189365801) (.fork (leaf 35737416622125) (leaf 26941189365777)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 7] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 7, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 55, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31, 7, 55, 87] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [23, 31, 55, 63] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 35737416605737) (leaf 26941055115281)) (.fork (leaf 35737416605713) (leaf 63225610018867))) (.fork (.fork (leaf 98410250543155) (leaf 31339638579221)) (.fork (leaf 762625470141591779518863147028) (.fork (leaf 762625470141591779518863261732) (leaf 4243765))))) (.fork (.fork (.fork (leaf 100609542250535) (leaf 35738356228151)) (.fork (leaf 35737953558581) (.fork (leaf 31339772813353) (leaf 35737953558569)))) (.fork (.fork (leaf 31339772715033) (leaf 35737953542185)) (.fork (leaf 35737953542169) (.fork (leaf 31339638497305) (leaf 35737953443865)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 57] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 29, 89] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 10] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 18, 10, 58, 90] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 58, 90] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [31, 19, 91] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [27, 28, 31, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 20] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 20, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 20, 12] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 772530199529286403885239795736) (leaf 4276537)) (.fork (leaf 4358457) (.fork (leaf 4374841) (leaf 67623924883483)))) (.fork (.fork (leaf 35738222026797) (leaf 35738221977645)) (.fork (leaf 35738221912093) (.fork (leaf 68723839311917) (leaf 68723570810925))))) (.fork (.fork (.fork (leaf 35738356244527) (leaf 69823350956091)) (.fork (leaf 35738356211759) (.fork (leaf 69823350956087) (leaf 69823350956079)))) (.fork (.fork (leaf 69823350956063) (leaf 69823216705583)) (.fork (leaf 69823216672815) (.fork (leaf 70927023349823) (leaf 792339658304644127970357018656)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32, 12, 60, 92] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 27 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 27 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 27 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 29 [21, 13, 61] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 32, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 14] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 63] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [29, 23, 63] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 63] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 792339658304644129069868646432) (leaf 792339658304644129070137081888)) (.fork (leaf 792339658304644129070137147424) (leaf 792339658304644129070137147440))) (.fork (.fork (leaf 792339655980340863884071403552) (leaf 4227393)) (.fork (leaf 4260161) (.fork (leaf 4292929) (leaf 4325697))))) (.fork (.fork (.fork (leaf 4358465) (leaf 4374849)) (.fork (leaf 4399639) (.fork (leaf 54430456635395) (leaf 54430590853123)))) (.fork (.fork (leaf 54430859288579) (leaf 55531042054213)) (.fork (leaf 46734143692805) (.fork (leaf 802244386511814693860875452420) (leaf 48933972287557)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [35, 49, 1] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 50] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 38, 42, 50, 2, 98] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 42, 44] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4227397) (leaf 4391237)) (.fork (leaf 47834058006599) (leaf 56630151028807))) (.fork (.fork (leaf 43435608825863) (leaf 56630687899719)) (.fork (leaf 47833655336967) (.fork (leaf 807196751205662006868798095366) (leaf 48934106505287))))) (.fork (.fork (.fork (leaf 4260167) (leaf 4391239)) (.fork (leaf 57729259987013) (.fork (leaf 57730333745223) (leaf 57730333745221)))) (.fork (.fork (leaf 812149115899509319876720754696) (leaf 812149115899509319876720771080)) (.fork (leaf 812149115899509316028228730888) (.fork (leaf 812149115899473287231209766920) (leaf 812149115309177476872504115208)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 51] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 3] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 35 [33, 39, 43, 51, 3, 99] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 43, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 52] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 36 [35, 44, 52] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 36 [34, 44, 52] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 812149115899509319876720771140) (leaf 4227401)) (.fork (leaf 4260169) (leaf 4276553))) (.fork (.fork (leaf 4309321) (leaf 4342089)) (.fork (leaf 4391241) (.fork (leaf 817101480593356629586108497930) (leaf 4211019))))) (.fork (.fork (.fork (leaf 4309323) (leaf 4391243)) (.fork (leaf 827006209981051255601953816590) (.fork (leaf 827006209981051255601953849358) (leaf 827006209980988204657079271438)))) (.fork (.fork (leaf 827006209390692394298373619726) (leaf 827006209981051255601953849414)) (.fork (leaf 69826438225999) (.fork (leaf 4211023) (leaf 4260175)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 5 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 5 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 55, 7, 103] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [39, 47, 55, 63] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4391247) (leaf 50033618231379)) (.fork (leaf 51132995625029) (.fork (leaf 841863304062557166928214392852) (leaf 841863304062557166928214507540)))) (.fork (.fork (leaf 841863304062557166928214507588) (leaf 53332555800661)) (.fork (leaf 4243797) (.fork (leaf 4342101) (leaf 846815668756404478836625424406))))) (.fork (.fork (.fork (leaf 846815668756377456688769843222) (leaf 846815668756404478836625522710)) (.fork (leaf 846815667870933741150711365654) (.fork (leaf 846815668756404478836625522758) (leaf 4211031)))) (.fork (.fork (leaf 4260183) (leaf 53332287348821)) (.fork (leaf 48934106603593) (.fork (leaf 53332287348809) (leaf 48934106505241)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 41 [42, 43, 45] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 46, 48] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 4 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 35, 59, 11, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 59, 11, 107] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 11, 107] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 107] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 42 0 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 42 0 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 53332287332425) (leaf 53332287234073)) (.fork (leaf 52233044189211) (leaf 51133398212635))) (.fork (.fork (leaf 52232909905947) (leaf 52232909840411)) (.fork (leaf 50033349713947) (.fork (leaf 67626072629275) (leaf 53332555817045))))) (.fork (.fork (.fork (leaf 68725987057755) (leaf 68725987057749)) (.fork (leaf 53332555767837) (.fork (leaf 68725987057693) (leaf 861672762837914890463374573596)))) (.fork (.fork (leaf 70926889394269) (leaf 4391261)) (.fork (leaf 53332690034767) (.fork (leaf 69825498701915) (leaf 53332690001999)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 47, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 37, 13] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 41, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 37, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [41, 37, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 46 [45, 42, 38, 62, 14, 110] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [46, 48, 62, 64] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 45 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 39] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 69825498701911) (leaf 53332690001951)) (.fork (leaf 69825498701903) (leaf 69825498701855))) (.fork (.fork (leaf 69825364418639) (leaf 70927023611999)) (.fork (leaf 53332555800609) (.fork (leaf 70925010280481) (leaf 871577492225609515379708264480))))) (.fork (.fork (.fork (leaf 871577492225609516479219892256) (leaf 871577492225609516479488327712)) (.fork (leaf 871577492225609516479488393248) (.fork (leaf 871577491081897872010833952800) (leaf 871577492225609516479488393296)))) (.fork (.fork (leaf 4227425) (leaf 4260193)) (.fork (leaf 4292961) (.fork (leaf 4325729) (leaf 4342113)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 63] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [47, 48, 63, 64] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 16] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 48 [44, 64, 16] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4366867) (leaf 4391265)) (.fork (leaf 124801482793059) (leaf 876496006111077417330701516834))) (.fork (.fork (leaf 4211043) (leaf 4243811)) (.fork (leaf 4276579) (.fork (leaf 4358499) (leaf 4391267))))) (.fork (.fork (.fork (leaf 59930162520133) (leaf 57731273482279)) (.fork (leaf 65427854876711) (.fork (leaf 56631493189671) (leaf 57731273269289)))) (.fork (.fork (leaf 57731139051561) (leaf 61030076801099)) (.fork (leaf 67627146567755) (.fork (leaf 67627146567723) (leaf 68726792478765)))))) :=
  ⟨⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 34] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 19] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 35, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 36, 20] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 37] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 37] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 21] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 62, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 68726792429613) (leaf 69826438324303)) (.fork (leaf 69826438324271) (leaf 69826438291503))) (.fork (.fork (leaf 69826438094895) (leaf 4334095)) (.fork (leaf 67627952005219) (.fork (leaf 67627683438675) (leaf 67627683438643))))) (.fork (.fork (.fork (leaf 68727329415221) (leaf 68727329300565)) (.fork (leaf 68727329300533) (.fork (leaf 68727329169461) (leaf 69826975162455)))) (.fork (.fork (leaf 69826975031351) (leaf 926053502751125314043747418166)) (.fork (leaf 4211063) (.fork (leaf 4301323) (leaf 69827377979507)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [53, 63, 39] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [53, 63, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [51, 63, 23] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [59, 61, 49] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 62, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 42] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [63, 51, 43] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [63, 43, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 51, 43, 27, 123] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 58 0 0 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 69827377979499) (leaf 69827377979483)) (.fork (leaf 69827377979451) (leaf 137997233135739))) (.fork (.fork (leaf 68727732068411) (leaf 68727732002875)) (.fork (leaf 137997098901595) (.fork (leaf 137997098901563) (leaf 69827243696219))))) (.fork (.fork (.fork (leaf 69827243696187) (leaf 137997233119347)) (.fork (leaf 69827243630683) (.fork (leaf 69827243630651) (leaf 137997233119339)))) (.fork (.fork (leaf 137997233119323) (leaf 137997233119291)) (.fork (leaf 70927023841403) (.fork (leaf 940910596906454227163330347068) (leaf 4227453)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 53] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 45] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 29] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 29, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 45] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 29, 125] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 63, 64] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4243837) (leaf 4268551)) (.fork (leaf 70927023825007) (leaf 70927023792239))) (.fork (.fork (leaf 69827243728959) (leaf 69827243663423)) (.fork (leaf 945862961526514563876414799934) (.fork (leaf 4211071) (leaf 4235779))))) (.fork (.fork (.fork (leaf 4358527) (leaf 70927023841377)) (.fork (leaf 70927023841345) (.fork (leaf 70927023611969) (leaf 70926889394241)))) (.fork (.fork (leaf 74225961426947) (leaf 955748349207967563039883952259)) (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 55] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 31] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 31] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 62 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 1] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4473219) (leaf 4497955)) (.fork (leaf 4505987) (leaf 4538755))) (.fork (.fork (leaf 4571523) (leaf 81922811273347)) (.fork (leaf 90718904295555) (.fork (leaf 108311090339971) (leaf 90719709601923))))) (.fork (.fork (.fork (leaf 108311895646339) (leaf 108312969388163)) (.fork (leaf 960700713901814876047806603268) (.fork (leaf 4473221) (leaf 4538757)))) (.fork (.fork (leaf 78624276406403) (leaf 83022322917507)) (.fork (leaf 91818415939715) (.fork (leaf 109410601984131) (leaf 965653078595662189055595044870)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 74] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 82] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 98] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 74, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 74, 98] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 82, 98] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 66 [68, 70, 74, 82, 98, 2] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 4 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4407687) (leaf 4571527)) (.fork (leaf 84122371432583) (.fork (leaf 84122371432581) (leaf 110511187435657)))) (.fork (.fork (leaf 970605443289473469417939566600) (leaf 4456841)) (.fork (leaf 85221614641283) (.fork (leaf 85221748859011) (leaf 111610833232003))))) (.fork (.fork (.fork (leaf 95117487743109) (leaf 95118293082253)) (.fork (leaf 112711552868493) (.fork (leaf 112711552835717) (leaf 112711552966797)))) (.fork (.fork (leaf 87420906365063) (leaf 96216999387271)) (.fork (leaf 113809185431687) (.fork (leaf 96217938927759) (leaf 113810124972175)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 2 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 84, 100, 4] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 3 1 1 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [66, 86, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 113811198713999) (leaf 96217938911367)) (.fork (leaf 985462537371051437238592258062) (leaf 114912857825423))) (.fork (.fork (leaf 131405532487823) (leaf 4456847)) (.fork (leaf 4489615) (.fork (leaf 114908697059469) (leaf 114908697059465))))) (.fork (.fork (.fork (leaf 990414902064898750246514917392) (leaf 990414902064898750246649135120)) (.fork (leaf 990414902064898750246649167888) (.fork (leaf 990414902064831194602836918288) (leaf 990414901474535384244131266576)))) (.fork (.fork (leaf 990405230067978467210733617168) (leaf 990414902064898750246649168008)) (.fork (leaf 4424081) (.fork (leaf 4456849) (leaf 4489617)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [71, 72, 103, 104] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [71, 87, 103, 119] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 2 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 104] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 104] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 104] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4506001) (leaf 4538769)) (.fork (leaf 4571537) (leaf 85222151577731))) (.fork (.fork (leaf 85222285795459) (leaf 98416693764227)) (.fork (leaf 99516339658901) (.fork (leaf 99516071190661) (leaf 117108257235077))))) (.fork (.fork (.fork (leaf 117110136316053) (leaf 117110136283269)) (.fork (leaf 1000319631452557347465475424276) (.fork (leaf 119311307055253) (leaf 4522389)))) (.fork (.fork (leaf 87421443301511) (leaf 100615985504407)) (.fork (leaf 100615582834823) (.fork (leaf 118207768879239) (leaf 118209782161559)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 66, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 66, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [66, 90, 106] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 78, 66, 90, 106, 10] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [74, 76, 106, 108] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 3 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 67] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 101717107744919) (leaf 119311441272983)) (.fork (leaf 119307280507029) (leaf 119307280490633))) (.fork (.fork (leaf 1010224360840251973481186525208) (leaf 1010224360840251973481320742936)) (.fork (leaf 1010224360840220446634527490072) (.fork (leaf 1010224360840251973481320841240) (leaf 1010224359954776731096469012504))))) (.fork (.fork (.fork (leaf 1010214688548219814063071363096) (leaf 136903761797273)) (.fork (leaf 4424089) (.fork (leaf 4473241) (leaf 4522393)))) (.fork (.fork (leaf 4538777) (leaf 1015176725534081272640691126410)) (.fork (leaf 4407707) (.fork (leaf 4440475) (leaf 4489627)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 91, 92] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 107, 108] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 108] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 76 [74, 68, 108] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [76, 92, 108, 124] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4522395) (leaf 4538779)) (.fork (leaf 4571547) (.fork (leaf 121506572230805) (leaf 1020129090227928585098253926428)))) (.fork (.fork (leaf 4489629) (leaf 105014032031895)) (.fork (leaf 105014032031887) (.fork (leaf 122608365592731) (leaf 124805644050563))))) (.fork (.fork (.fork (leaf 124805778268291) (leaf 124806583574659)) (.fork (leaf 99517413499013) (.fork (leaf 125906229502117) (leaf 125905692565637)))) (.fork (.fork (leaf 100617059360903) (leaf 1044890912811712427400822308902)) (.fork (leaf 1044890913106887354728030945318) (.fork (leaf 105015642808487) (leaf 4407719)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 74, 110] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 13 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 95] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 95] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 95, 111] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 66] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 66, 114] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 83 [84, 81, 87, 67, 115, 19] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 83 [84, 81, 87, 91, 115, 19] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [83, 87, 91, 95] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4456871) (leaf 129204361732267)) (.fork (leaf 1054795642494563965795006758954) (leaf 4407723))) (.fork (.fork (leaf 97318390292525) (leaf 95119232770093)) (.fork (leaf 103915460059181) (.fork (leaf 95119232573485) (leaf 130303739125805))))) (.fork (.fork (.fork (leaf 97318390243373) (leaf 103915728511021)) (.fork (leaf 97318390046765) (.fork (leaf 130304007577645) (leaf 103915460010029)))) (.fork (.fork (leaf 95118829920301) (leaf 130303739076653)) (.fork (leaf 103915459813421) (.fork (leaf 130304812884013) (leaf 130303738880045)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 117] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 85 [87, 81, 93, 69, 117, 21] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 20 1 0 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 94, 22] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1059748007188411278803332268172) (leaf 4489645)) (.fork (leaf 4506029) (leaf 131403384971311))) (.fork (.fork (leaf 131403384938639) (leaf 131403384938543)) (.fork (leaf 131404458745999) (.fork (leaf 131404458745903) (leaf 1064700371882245078263190896686))))) (.fork (.fork (.fork (leaf 1064700371882249584611597336622) (leaf 1064700371882249584611865772078)) (.fork (leaf 1064700371365736244199323451438) (.fork (leaf 1064700371882249584611865968686) (leaf 1064685864255900868649226977326)))) (.fork (.fork (leaf 4407727) (leaf 106114751783085)) (.fork (leaf 97318524526737) (.fork (leaf 132503030849709) (leaf 132503030833321)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [85, 119, 23] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 119] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 119, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 119] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 106114751766673) (leaf 132504104607917)) (.fork (leaf 132503030833297) (leaf 102816619602099))) (.fork (.fork (leaf 133602945179827) (leaf 1074605100974796305447552958514)) (.fork (leaf 101717107974323) (.fork (leaf 4407731) (leaf 134702322573461))))) (.fork (.fork (.fork (leaf 1079557465668652625654730358836) (leaf 1079557465668639113206580805684)) (.fork (leaf 1079557465521065160616904392756) (.fork (leaf 1079557465668652625655669882932) (leaf 1079557465668652625655670014004)))) (.fork (.fork (leaf 1079540540559590555808458506292) (leaf 1079557465668652625655670014100)) (.fork (leaf 136905640845493) (.fork (leaf 4440501) (leaf 4473269)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 121] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 89 [90, 93, 81, 73, 121, 25] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [89, 90, 91, 92] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 24 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 82, 74, 122, 26] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [90, 92, 122, 124] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4571573) (leaf 135801968418967)) (.fork (leaf 1084509830362490931463398277174) (.fork (leaf 1084509830141125496230477217846) (leaf 1084509830362490931464203583542)))) (.fork (.fork (leaf 1084509830362490931464203714614) (leaf 1084492905179650891422031331382)) (.fork (leaf 106115691389111) (.fork (leaf 136905775063223) (leaf 4407735))))) (.fork (.fork (.fork (leaf 106115288719541) (leaf 101717107974297)) (.fork (leaf 136901614297269) (.fork (leaf 106115288719513) (leaf 136902151184567)))) (.fork (.fork (leaf 136901614297241) (leaf 106115288703129)) (.fork (leaf 136902151184565) (.fork (leaf 136901614280857) (leaf 136902151184537)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 75, 123] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [91, 92, 95, 96] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [91, 92, 123, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 124] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 76, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [96, 76, 124] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 138001528610971) (leaf 138001260109979)) (.fork (leaf 138001260044443) (leaf 106115557187757))) (.fork (.fork (leaf 106115557138605) (leaf 106115557073053)) (.fork (leaf 139101174472877) (.fork (leaf 103915996946589) (leaf 139100905971885))))) (.fork (.fork (.fork (leaf 106115691405495) (leaf 106115691405487)) (.fork (leaf 106115691372719) (.fork (leaf 106115691372703) (leaf 106115691307167)))) (.fork (.fork (leaf 105015642808479) (leaf 1104319288879598739917588643902)) (.fork (leaf 4555199) (.fork (leaf 1109271653573446052925511303232) (leaf 1109271653573455060124766044224)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 93 [89, 77, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [85, 77, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 78] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 126] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 95 [93, 91, 87, 79, 127, 31] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 30 1 4 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 88, 80, 128, 32] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1109271653573455062323789299776) (leaf 1109271653573455062324326170688)) (.fork (leaf 1109271653573455062324326301760) (leaf 1109252612881106658073752371264))) (.fork (.fork (leaf 4424129) (leaf 4456897)) (.fork (leaf 4489665) (.fork (leaf 4522433) (leaf 4555201))))) (.fork (.fork (.fork (leaf 4571585) (leaf 4596271)) (.fork (leaf 124807791796355) (.fork (leaf 124807926014083) (leaf 124808194449539)))) (.fork (.fork (leaf 124808731320451) (leaf 117111747289221)) (.fork (leaf 1119166712108022117865006071876) (.fork (leaf 121510330736837) (leaf 4424133)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 66] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4473285) (leaf 4587973)) (.fork (leaf 118211393151111) (leaf 127008023044231))) (.fork (.fork (leaf 1124119076801887445821395845190) (leaf 4407751)) (.fork (leaf 120410416455883) (.fork (leaf 129206509478091) (leaf 1134023806189564056888371396682))))) (.fork (.fork (.fork (leaf 114912858317003) (leaf 4407755)) (.fork (leaf 4440523) (.fork (leaf 4489675) (leaf 4506059)))) (.fork (.fork (leaf 4587979) (leaf 1138976170883411369896294056012)) (.fork (leaf 1138976170883397857448144502860) (.fork (leaf 1138976170883411369896696709196) (leaf 1138976170440675999679115264076)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [103, 107, 67] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [107, 115, 67] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 107, 115, 35] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 109] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 117] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [101, 102, 103, 104] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1138971334737397541162416439372) (leaf 1138976170883411369896697167948)) (.fork (leaf 4424141) (leaf 4440525))) (.fork (.fork (leaf 4489677) (leaf 4506061)) (.fork (leaf 4587981) (.fork (leaf 131405532717255) (leaf 131405532717199))))) (.fork (.fork (.fork (leaf 1143928535577245169356555534414) (leaf 1143928535577249675704961974350)) (.fork (leaf 1143928535577249675705230409806) (.fork (leaf 132507191877839) (leaf 4407759)))) (.fork (.fork (leaf 132505178595533) (leaf 114912858316945)) (.fork (leaf 132505178595473) (.fork (leaf 132505178579145) (leaf 132505178579089)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 119] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 119, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 119, 120] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 132505178546321) (leaf 1148876064014398190837610709072)) (.fork (leaf 4506065) (leaf 120410953392339))) (.fork (.fork (leaf 1153833264669796396540917596242) (leaf 4407763)) (.fork (leaf 134704470319253) (.fork (leaf 121510599237781) (leaf 119311307415701))))) (.fork (.fork (.fork (leaf 134705007206549) (leaf 134704470204565)) (.fork (leaf 134704469811285) (.fork (leaf 1158785629363652716749034520660) (leaf 1158785629363652716749034913876)))) (.fork (.fork (leaf 136905641107669) (leaf 4473301)) (.fork (leaf 4587989) (.fork (leaf 135804116164759) (leaf 1163737994057491022556762914902)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100, 112, 72, 40] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 39 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 105 [106, 107, 109] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 105 [106, 109, 97, 121, 73, 41] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 106 [105, 122, 74] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 74] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 106 [108, 98, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 106 [110, 122, 74] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 106 [98, 122, 74] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 106 [122, 74, 42] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 122, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 107 [105, 123, 75] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1163737993836125587323841855574) (leaf 136905775325399)) (.fork (leaf 4407767) (leaf 136903762043093))) (.fork (.fork (leaf 119311441764505) (leaf 136903762043033)) (.fork (leaf 136903762026649) (.fork (leaf 136903761928345) (leaf 122610379350171))))) (.fork (.fork (.fork (leaf 121510733373595) (leaf 138003542139035)) (.fork (leaf 122610245066907) (.fork (leaf 138003407790235) (leaf 121510733455565)))) (.fork (.fork (leaf 139103053766861) (leaf 139103053717709)) (.fork (leaf 139103053652125) (.fork (leaf 1178595087991454503742496538716) (leaf 4424157)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 99, 123, 75, 43] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 111, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 101, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [111, 105, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 102, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 126, 78, 46] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4563499) (leaf 1193447346517305449837751713954)) (.fork (leaf 4407779) (leaf 4440547))) (.fork (.fork (leaf 4473315) (leaf 4506083)) (.fork (leaf 4555235) (.fork (leaf 4588003) (leaf 128108474425541))))) (.fork (.fork (.fork (leaf 125909316706469) (leaf 1198399711211152762293703704676)) (.fork (leaf 4588005) (.fork (leaf 131407277777123) (leaf 136905372803303)))) (.fork (.fork (leaf 136905372803301) (leaf 136905372803273)) (.fork (leaf 136905372803241) (.fork (leaf 141303956250857) (leaf 138004750229731)))))) :=
  ⟨⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 98, 82] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [116, 120, 124, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 131407411962059) (leaf 131407411962027)) (.fork (leaf 138004481728715) (.fork (leaf 129207851638955) (leaf 132507057873069)))) (.fork (.fork (leaf 132507057823917) (leaf 139104396091565)) (.fork (leaf 132507057627309) (.fork (leaf 139104127393965) (leaf 132507192090831))))) (.fork (.fork (.fork (leaf 132507192090799) (leaf 132507192058063)) (.fork (leaf 132507192058031) (.fork (leaf 132507191861423) (leaf 132507192074449)))) (.fork (.fork (leaf 141303419363537) (leaf 1228113899115946189564484649072)) (.fork (leaf 1228113899115955196763739390064) (.fork (leaf 1228113899115955198962762645616) (leaf 1228109365533442170262822191216)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 101] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 85] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 101, 85] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 103] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 104] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 128, 104] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1228113899115955198964373258352) (leaf 1228113899115955198964373520496)) (.fork (leaf 4424177) (leaf 4456945))) (.fork (.fork (leaf 4489713) (leaf 4506097)) (.fork (leaf 4530727) (.fork (leaf 4555249) (leaf 4588017))))) (.fork (.fork (.fork (leaf 134706483716307) (leaf 134706483716275)) (.fork (leaf 138005287166179) (.fork (leaf 135805995344051) (leaf 138005018599603)))) (.fork (.fork (leaf 139104933028083) (leaf 136905641320661)) (.fork (leaf 136905641320629) (.fork (leaf 139104664576181) (leaf 134706483601589)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 113, 105] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 113, 89] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [123, 113, 89] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 106] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 90] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 126, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 106, 90] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 139104933028069) (leaf 139104933028053)) (.fork (leaf 139104933028021) (leaf 136905641205973))) (.fork (.fork (leaf 136905641205941) (leaf 136905641074869)) (.fork (leaf 139104664330421) (.fork (leaf 1238016210652010589123188785268) (leaf 141304224751861))))) (.fork (.fork (.fork (leaf 4473333) (leaf 136905775538391)) (.fork (leaf 136905775538359) (.fork (leaf 136905775440087) (leaf 136905775440055)))) (.fork (.fork (leaf 136905775308983) (leaf 1242968575345848894931856703606)) (.fork (leaf 4407799) (.fork (leaf 136905775554793) (leaf 136905641238745)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 114] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 106] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 106] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 122 [121, 126, 114, 106, 90, 58] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [122, 124, 126, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 107] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 91] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 124 [122, 116, 108] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 136905641107641) (leaf 1247920940039696207939779362936)) (.fork (leaf 1247920940039705215139034103928) (leaf 1247918824308831417896466317432))) (.fork (.fork (leaf 1247920940039705221736103870584) (leaf 1247920940039705221737177612408)) (.fork (leaf 1247920940039705221737177874552) (.fork (leaf 4424185) (leaf 4456953))))) (.fork (.fork (.fork (leaf 4473337) (leaf 4497955)) (.fork (leaf 4522489) (.fork (leaf 4555257) (leaf 4588025)))) (.fork (.fork (leaf 139105067229403) (leaf 139105067229371)) (.fork (leaf 139105067229307) (.fork (leaf 139105067163771) (leaf 139105067032699)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [122, 108, 92] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 109] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 93] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 139105066770555) (leaf 141304224768221)) (.fork (leaf 1257824460501553204927940493436) (.fork (leaf 4424189) (leaf 4440573)))) (.fork (.fork (leaf 4465183) (leaf 4489725)) (.fork (leaf 4522493) (.fork (leaf 4588029) (leaf 4432411))))) (.fork (.fork (.fork (leaf 141304224751857) (leaf 141304224751809)) (.fork (leaf 141304224686273) (.fork (leaf 141303956250817) (leaf 1089541)))) (.fork (.fork (leaf 1105927) (leaf 1122313)) (.fork (leaf 1155085) (.fork (leaf 1171471) (leaf 1220629)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide))⟩⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)),(Wedge.Fifth.gone h fit 1 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 2 (by decide)),(Wedge.Fifth.gone h fit 3 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 5 (by decide)),⟨(Wedge.Fifth.gone h fit 6 (by decide)),(Wedge.Fifth.gone h fit 9 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1237015) (leaf 1286173)) (.fork (leaf 1302559) (leaf 1351717))) (.fork (.fork (leaf 1368103) (leaf 1384489)) (.fork (leaf 1400875) (.fork (leaf 1450033) (leaf 1515577))))) (.fork (.fork (.fork (leaf 1548349) (leaf 1564735)) (.fork (leaf 1581121) (.fork (leaf 1613893) (leaf 1630279)))) (.fork (.fork (leaf 1646665) (leaf 1663051)) (.fork (leaf 1695823) (.fork (leaf 1728595) (leaf 1777753)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 10 (by decide)),(Wedge.Fifth.gone h fit 13 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 14 (by decide)),(Wedge.Fifth.gone h fit 17 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 18 (by decide)),(Wedge.Fifth.gone h fit 19 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 20 (by decide)),⟨(Wedge.Fifth.gone h fit 23 (by decide)),(Wedge.Fifth.gone h fit 27 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 29 (by decide)),(Wedge.Fifth.gone h fit 30 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 31 (by decide)),⟨(Wedge.Fifth.gone h fit 33 (by decide)),(Wedge.Fifth.gone h fit 34 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 35 (by decide)),(Wedge.Fifth.gone h fit 36 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 38 (by decide)),⟨(Wedge.Fifth.gone h fit 40 (by decide)),(Wedge.Fifth.gone h fit 43 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1794139) (leaf 1810525)) (.fork (leaf 1826911) (leaf 1876069))) (.fork (.fork (leaf 1908841) (leaf 1941613)) (.fork (leaf 1957999) (.fork (leaf 2007157) (leaf 2023543))))) (.fork (.fork (.fork (leaf 2072701) (leaf 2105473)) (.fork (leaf 84122370514961) (.fork (leaf 96216998600721) (leaf 99515533533201)))) (.fork (.fork (leaf 117107719839761) (leaf 137998441078801)) (.fork (leaf 137998977949721) (.fork (leaf 118209513185331) (leaf 138000991215671)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 44 (by decide)),(Wedge.Fifth.gone h fit 45 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 46 (by decide)),(Wedge.Fifth.gone h fit 49 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 51 (by decide)),(Wedge.Fifth.gone h fit 53 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 54 (by decide)),⟨(Wedge.Fifth.gone h fit 57 (by decide)),(Wedge.Fifth.gone h fit 58 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 61 (by decide)),(Wedge.Fifth.gone h fit 63 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 7 11 (by decide)),⟨(uniqueC h sub rfl (by decide) 7 22 (by decide)),(uniqueC h sub rfl (by decide) 7 25 (by decide))⟩⟩⟩,⟨⟨(uniqueC h sub rfl (by decide) 7 41 (by decide)),(uniqueC h sub rfl (by decide) 7 60 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 11 60 (by decide)),⟨(uniqueC h sub rfl (by decide) 24 42 (by decide)),(uniqueC h sub rfl (by decide) 26 60 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 9663807499) (leaf 9664815120)) (.fork (leaf 11677319179) (leaf 12080021515))) (.fork (.fork (leaf 12080734260) (leaf 12214255627)) (.fork (leaf 12214951990) (.fork (leaf 12885426187) (leaf 12886040640))))) (.fork (.fork (.fork (leaf 13690830859) (leaf 13691347020)) (.fork (leaf 14362435670) (.fork (leaf 16107044875) (leaf 16107266160)))) (.fork (.fork (leaf 16912449547) (leaf 16912572540)) (.fork (leaf 9866182672) (.fork (leaf 9663963152) (leaf 10939924496)))))) :=
  ⟨⟨⟨⟨(jointC h 4 0 7 0 (by decide)),(jointC h 4 1 7 0 (by decide))⟩,⟨(jointC h 4 0 22 0 (by decide)),(jointC h 4 0 25 0 (by decide))⟩⟩,⟨⟨(jointC h 4 1 25 0 (by decide)),(jointC h 4 0 26 0 (by decide))⟩,⟨(jointC h 4 1 26 0 (by decide)),⟨(jointC h 4 0 31 0 (by decide)),(jointC h 4 1 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 4 0 37 0 (by decide)),(jointC h 4 1 37 0 (by decide))⟩,⟨(jointC h 4 1 42 0 (by decide)),⟨(jointC h 4 0 55 0 (by decide)),(jointC h 4 1 55 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 4 0 61 0 (by decide)),(jointC h 4 1 61 0 (by decide))⟩,⟨(jointC h 7 0 8 1 (by decide)),⟨(jointC h 7 0 16 0 (by decide)),(jointC h 7 0 16 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 95667175669776) (leaf 98965710602256)) (.fork (leaf 100065222246416) (.fork (leaf 105562780467216) (leaf 9664225296)))) (.fork (.fork (leaf 13087408144) (leaf 112159850332176)) (.fork (leaf 113259361976336) (.fork (leaf 116557896908816) (leaf 117657408552976))))) (.fork (.fork (.fork (leaf 131951059927056) (leaf 138548129792016)) (.fork (leaf 11678146606) (.fork (leaf 12080799796) (leaf 12215017526)))) (.fork (.fork (leaf 12886106176) (leaf 13691412556)) (.fork (leaf 13825630286) (.fork (leaf 14228283476) (leaf 14362501206)))))) :=
  ⟨⟨⟨⟨(jointC h 7 0 22 0 (by decide)),(jointC h 7 0 25 0 (by decide))⟩,⟨(jointC h 7 0 26 0 (by decide)),⟨(jointC h 7 0 31 0 (by decide)),(jointC h 7 0 32 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 7 0 32 1 (by decide)),(jointC h 7 0 37 0 (by decide))⟩,⟨(jointC h 7 0 38 0 (by decide)),⟨(jointC h 7 0 41 0 (by decide)),(jointC h 7 0 42 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 7 0 55 0 (by decide)),(jointC h 7 0 61 0 (by decide))⟩,⟨(jointC h 8 1 22 0 (by decide)),⟨(jointC h 8 1 25 0 (by decide)),(jointC h 8 1 26 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 8 1 31 0 (by decide)),(jointC h 8 1 37 0 (by decide))⟩,⟨(jointC h 8 1 38 0 (by decide)),⟨(jointC h 8 1 41 0 (by decide)),(jointC h 8 1 42 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 16107331696) (leaf 16912638076)) (.fork (leaf 12080021539) (leaf 12080930868))) (.fork (.fork (leaf 12214255651) (leaf 12215148598)) (.fork (leaf 12885426211) (.fork (leaf 12886237248) (leaf 13691543628))))) (.fork (.fork (.fork (leaf 13825761358) (leaf 16107044899)) (.fork (leaf 16107462768) (.fork (leaf 16912449571) (leaf 16912769148)))) (.fork (.fork (leaf 98967723868206) (leaf 100067235512366)) (.fork (leaf 105564793733166) (.fork (leaf 11677491246) (leaf 112161863598126)))))) :=
  ⟨⟨⟨⟨(jointC h 8 1 55 0 (by decide)),(jointC h 8 1 61 0 (by decide))⟩,⟨(jointC h 16 0 25 0 (by decide)),(jointC h 16 1 25 0 (by decide))⟩⟩,⟨⟨(jointC h 16 0 26 0 (by decide)),(jointC h 16 1 26 0 (by decide))⟩,⟨(jointC h 16 0 31 0 (by decide)),⟨(jointC h 16 1 31 0 (by decide)),(jointC h 16 1 37 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 16 1 38 0 (by decide)),(jointC h 16 0 55 0 (by decide))⟩,⟨(jointC h 16 1 55 0 (by decide)),⟨(jointC h 16 0 61 0 (by decide)),(jointC h 16 1 61 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 22 0 25 0 (by decide)),(jointC h 22 0 26 0 (by decide))⟩,⟨(jointC h 22 0 31 0 (by decide)),⟨(jointC h 22 0 32 0 (by decide)),(jointC h 22 0 37 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 113261375242286) (leaf 117659421818926)) (.fork (leaf 131953073193006) (leaf 138550143057966))) (.fork (.fork (leaf 100067638165556) (leaf 105565196386356)) (.fork (leaf 12080144436) (.fork (leaf 13087703092) (leaf 112162266251316))))) (.fork (.fork (.fork (leaf 113261777895476) (leaf 116560312827956)) (.fork (leaf 117659824472116) (.fork (leaf 131953475846196) (leaf 138550545711156)))) (.fork (.fork (leaf 105565330604086) (leaf 12214362166)) (.fork (leaf 13087719478) (.fork (leaf 112162400469046) (leaf 113261912113206)))))) :=
  ⟨⟨⟨⟨(jointC h 22 0 38 0 (by decide)),(jointC h 22 0 42 0 (by decide))⟩,⟨(jointC h 22 0 55 0 (by decide)),(jointC h 22 0 61 0 (by decide))⟩⟩,⟨⟨(jointC h 25 0 26 0 (by decide)),(jointC h 25 0 31 0 (by decide))⟩,⟨(jointC h 25 0 32 0 (by decide)),⟨(jointC h 25 0 32 1 (by decide)),(jointC h 25 0 37 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 25 0 38 0 (by decide)),(jointC h 25 0 41 0 (by decide))⟩,⟨(jointC h 25 0 42 0 (by decide)),⟨(jointC h 25 0 55 0 (by decide)),(jointC h 25 0 61 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 26 0 31 0 (by decide)),(jointC h 26 0 32 0 (by decide))⟩,⟨(jointC h 26 0 32 1 (by decide)),⟨(jointC h 26 0 37 0 (by decide)),(jointC h 26 0 38 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 116560447045686) (leaf 117659958689846)) (.fork (leaf 131953610063926) (leaf 138550679928886))) (.fork (.fork (leaf 12885450816) (leaf 13087801408)) (.fork (leaf 112163071557696) (.fork (leaf 113262583201856) (leaf 116561118134336))))) (.fork (.fork (.fork (leaf 117660629778496) (leaf 131954281152576)) (.fork (leaf 138551351017536) (.fork (leaf 13690830915) (leaf 13691805772)))) (.fork (.fork (leaf 13825065027) (leaf 13826023502)) (.fork (leaf 14227767363) (.fork (leaf 14362001475) (leaf 16107044931)))))) :=
  ⟨⟨⟨⟨(jointC h 26 0 41 0 (by decide)),(jointC h 26 0 42 0 (by decide))⟩,⟨(jointC h 26 0 55 0 (by decide)),(jointC h 26 0 61 0 (by decide))⟩⟩,⟨⟨(jointC h 31 0 32 0 (by decide)),(jointC h 31 0 32 1 (by decide))⟩,⟨(jointC h 31 0 37 0 (by decide)),⟨(jointC h 31 0 38 0 (by decide)),(jointC h 31 0 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 31 0 42 0 (by decide)),(jointC h 31 0 55 0 (by decide))⟩,⟨(jointC h 31 0 61 0 (by decide)),⟨(jointC h 32 0 37 0 (by decide)),(jointC h 32 1 37 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 32 0 38 0 (by decide)),(jointC h 32 1 38 0 (by decide))⟩,⟨(jointC h 32 0 41 0 (by decide)),⟨(jointC h 32 0 42 0 (by decide)),(jointC h 32 0 55 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 16107724912) (leaf 16912449603)) (.fork (leaf 16913031292) (.fork (leaf 113263388508236) (leaf 116561923440716)))) (.fork (.fork (leaf 117661435084876) (leaf 131955086458956)) (.fork (leaf 138552156323916) (.fork (leaf 116562057658446) (leaf 117661569302606))))) (.fork (.fork (.fork (leaf 131955220676686) (leaf 138552290541646)) (.fork (leaf 117661971955796) (.fork (leaf 131955623329876) (leaf 138552693194836)))) (.fork (.fork (leaf 131955757547606) (leaf 138552827412566)) (.fork (leaf 138554572243056) (.fork (leaf 2236427) (leaf 2236555)))))) :=
  ⟨⟨⟨⟨(jointC h 32 1 55 0 (by decide)),(jointC h 32 0 61 0 (by decide))⟩,⟨(jointC h 32 1 61 0 (by decide)),⟨(jointC h 37 0 38 0 (by decide)),(jointC h 37 0 41 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 37 0 42 0 (by decide)),(jointC h 37 0 55 0 (by decide))⟩,⟨(jointC h 37 0 61 0 (by decide)),⟨(jointC h 38 0 41 0 (by decide)),(jointC h 38 0 42 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 38 0 55 0 (by decide)),(jointC h 38 0 61 0 (by decide))⟩,⟨(jointC h 41 0 42 0 (by decide)),⟨(jointC h 41 0 55 0 (by decide)),(jointC h 41 0 61 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 42 0 55 0 (by decide)),(jointC h 42 0 61 0 (by decide))⟩,⟨(jointC h 55 0 61 0 (by decide)),⟨(endpointC h 4 0 7 0 (by decide)),(endpointC h 4 1 7 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2433035) (leaf 2433163)) (.fork (leaf 2465803) (leaf 2482187))) (.fork (.fork (leaf 2629643) (leaf 2629771)) (.fork (leaf 2695179) (.fork (leaf 2695307) (leaf 2744331))))) (.fork (.fork (.fork (leaf 2891787) (leaf 3285003)) (.fork (leaf 3285131) (.fork (leaf 3350667) (leaf 3678219)))) (.fork (.fork (leaf 3678347) (leaf 3776523)) (.fork (leaf 3776651) (.fork (leaf 4071563) (leaf 4137099)))))) :=
  ⟨⟨⟨⟨(endpointC h 4 0 19 0 (by decide)),(endpointC h 4 1 19 0 (by decide))⟩,⟨(endpointC h 4 0 21 0 (by decide)),(endpointC h 4 0 22 0 (by decide))⟩⟩,⟨⟨(endpointC h 4 0 31 0 (by decide)),(endpointC h 4 1 31 0 (by decide))⟩,⟨(endpointC h 4 0 35 0 (by decide)),⟨(endpointC h 4 1 35 0 (by decide)),(endpointC h 4 0 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 4 0 47 0 (by decide)),(endpointC h 4 0 7 1 (by decide))⟩,⟨(endpointC h 4 1 7 1 (by decide)),⟨(endpointC h 4 1 11 1 (by decide)),(endpointC h 4 0 31 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 1 31 1 (by decide)),(endpointC h 4 0 37 1 (by decide))⟩,⟨(endpointC h 4 1 37 1 (by decide)),⟨(endpointC h 4 1 55 1 (by decide)),(endpointC h 4 1 59 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4169867) (leaf 19932512272)) (.fork (leaf 21543125008) (leaf 22079995920))) (.fork (.fork (leaf 22482649104) (leaf 23019520016)) (.fork (leaf 23690608656) (.fork (leaf 27448705040) (leaf 28925100048))))) (.fork (.fork (.fork (leaf 29327753232) (leaf 29461970960)) (.fork (leaf 30133059600) (.fork (leaf 30938365968) (leaf 33354285072)))) (.fork (.fork (leaf 33891155984) (leaf 34159591440)) (.fork (leaf 2236563) (.fork (leaf 2433171) (leaf 2629779)))))) :=
  ⟨⟨⟨⟨(endpointC h 4 1 61 1 (by decide)),(endpointC h 7 0 19 0 (by decide))⟩,⟨(endpointC h 7 0 31 0 (by decide)),(endpointC h 7 0 35 0 (by decide))⟩⟩,⟨⟨(endpointC h 7 0 38 0 (by decide)),(endpointC h 7 0 42 0 (by decide))⟩,⟨(endpointC h 7 0 47 0 (by decide)),⟨(endpointC h 7 0 11 1 (by decide)),(endpointC h 7 0 22 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 7 0 25 1 (by decide)),(endpointC h 7 0 26 1 (by decide))⟩,⟨(endpointC h 7 0 31 1 (by decide)),⟨(endpointC h 7 0 37 1 (by decide)),(endpointC h 7 0 55 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 7 0 59 1 (by decide)),(endpointC h 7 0 61 1 (by decide))⟩,⟨(endpointC h 8 1 7 0 (by decide)),⟨(endpointC h 8 1 19 0 (by decide)),(endpointC h 8 1 31 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2891923) (leaf 3350675)) (.fork (leaf 3580051) (leaf 3678355))) (.fork (.fork (leaf 4071571) (leaf 2236451)) (.fork (leaf 2236579) (.fork (leaf 2433059) (leaf 2433187))))) (.fork (.fork (.fork (leaf 2465827) (leaf 2482211)) (.fork (leaf 2629667) (.fork (leaf 2629795) (leaf 2695203)))) (.fork (.fork (leaf 2695331) (leaf 2891811)) (.fork (leaf 3285027) (.fork (leaf 3285155) (leaf 3350691)))))) :=
  ⟨⟨⟨⟨(endpointC h 8 1 47 0 (by decide)),(endpointC h 8 1 11 1 (by decide))⟩,⟨(endpointC h 8 1 25 1 (by decide)),(endpointC h 8 1 31 1 (by decide))⟩⟩,⟨⟨(endpointC h 8 1 55 1 (by decide)),(endpointC h 16 0 7 0 (by decide))⟩,⟨(endpointC h 16 1 7 0 (by decide)),⟨(endpointC h 16 0 19 0 (by decide)),(endpointC h 16 1 19 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 16 0 21 0 (by decide)),(endpointC h 16 0 22 0 (by decide))⟩,⟨(endpointC h 16 0 31 0 (by decide)),⟨(endpointC h 16 1 31 0 (by decide)),(endpointC h 16 0 35 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 1 35 0 (by decide)),(endpointC h 16 0 47 0 (by decide))⟩,⟨(endpointC h 16 0 7 1 (by decide)),⟨(endpointC h 16 1 7 1 (by decide)),(endpointC h 16 1 11 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3580067) (leaf 3678243)) (.fork (leaf 3678371) (.fork (leaf 3776547) (leaf 3776675)))) (.fork (.fork (leaf 4071587) (leaf 4169891)) (.fork (leaf 18322145326) (.fork (leaf 19932758062) (leaf 21543370798))))) (.fork (.fork (.fork (leaf 22080241710) (leaf 23690854446)) (.fork (leaf 26912079918) (.fork (leaf 30133305390) (leaf 30938611758)))) (.fork (.fork (leaf 33354530862) (leaf 33891401774)) (.fork (leaf 18322194484) (.fork (leaf 19932807220) (leaf 20335460404)))))) :=
  ⟨⟨⟨⟨(endpointC h 16 1 25 1 (by decide)),(endpointC h 16 0 31 1 (by decide))⟩,⟨(endpointC h 16 1 31 1 (by decide)),⟨(endpointC h 16 0 37 1 (by decide)),(endpointC h 16 1 37 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 1 55 1 (by decide)),(endpointC h 16 1 61 1 (by decide))⟩,⟨(endpointC h 22 0 7 0 (by decide)),⟨(endpointC h 22 0 19 0 (by decide)),(endpointC h 22 0 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 22 0 35 0 (by decide)),(endpointC h 22 0 47 0 (by decide))⟩,⟨(endpointC h 22 0 7 1 (by decide)),⟨(endpointC h 22 0 31 1 (by decide)),(endpointC h 22 0 37 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 22 0 55 1 (by decide)),(endpointC h 22 0 59 1 (by decide))⟩,⟨(endpointC h 25 0 7 0 (by decide)),⟨(endpointC h 25 0 19 0 (by decide)),(endpointC h 25 0 22 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 21543419956) (leaf 22080290868)) (.fork (leaf 22482944052) (leaf 23690903604))) (.fork (.fork (leaf 25569951796) (leaf 25704169524)) (.fork (leaf 26912129076) (.fork (leaf 27448999988) (leaf 30133354548))))) (.fork (.fork (.fork (leaf 30938660916) (leaf 33354580020)) (.fork (leaf 33891450932) (.fork (leaf 18322210870) (leaf 19932823606)))) (.fork (.fork (leaf 20335476790) (leaf 21543436342)) (.fork (leaf 22080307254) (.fork (leaf 22482960438) (leaf 23690919990)))))) :=
  ⟨⟨⟨⟨(endpointC h 25 0 31 0 (by decide)),(endpointC h 25 0 35 0 (by decide))⟩,⟨(endpointC h 25 0 38 0 (by decide)),(endpointC h 25 0 47 0 (by decide))⟩⟩,⟨⟨(endpointC h 25 0 61 0 (by decide)),(endpointC h 25 0 62 0 (by decide))⟩,⟨(endpointC h 25 0 7 1 (by decide)),⟨(endpointC h 25 0 11 1 (by decide)),(endpointC h 25 0 31 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 25 0 37 1 (by decide)),(endpointC h 25 0 55 1 (by decide))⟩,⟨(endpointC h 25 0 59 1 (by decide)),⟨(endpointC h 26 0 7 0 (by decide)),(endpointC h 26 0 19 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 26 0 22 0 (by decide)),(endpointC h 26 0 31 0 (by decide))⟩,⟨(endpointC h 26 0 35 0 (by decide)),⟨(endpointC h 26 0 38 0 (by decide)),(endpointC h 26 0 47 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 26912145462) (leaf 30133370934)) (.fork (leaf 30938677302) (leaf 33354596406))) (.fork (.fork (leaf 33891467318) (leaf 34159902774)) (.fork (leaf 17516986432) (.fork (leaf 18322292800) (leaf 19932905536))))) (.fork (.fork (.fork (leaf 20335558720) (leaf 21543518272)) (.fork (leaf 22080389184) (.fork (leaf 22483042368) (leaf 22885695552)))) (.fork (.fork (leaf 23691001920) (leaf 26912227392)) (.fork (leaf 27449098304) (.fork (leaf 29328146496) (leaf 29462364224)))))) :=
  ⟨⟨⟨⟨(endpointC h 26 0 7 1 (by decide)),(endpointC h 26 0 31 1 (by decide))⟩,⟨(endpointC h 26 0 37 1 (by decide)),(endpointC h 26 0 55 1 (by decide))⟩⟩,⟨⟨(endpointC h 26 0 59 1 (by decide)),(endpointC h 26 0 61 1 (by decide))⟩,⟨(endpointC h 31 0 1 0 (by decide)),⟨(endpointC h 31 0 7 0 (by decide)),(endpointC h 31 0 19 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 31 0 22 0 (by decide)),(endpointC h 31 0 31 0 (by decide))⟩,⟨(endpointC h 31 0 35 0 (by decide)),⟨(endpointC h 31 0 38 0 (by decide)),(endpointC h 31 0 41 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 31 0 47 0 (by decide)),(endpointC h 31 0 7 1 (by decide))⟩,⟨(endpointC h 31 0 11 1 (by decide)),⟨(endpointC h 31 0 25 1 (by decide)),(endpointC h 31 0 26 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 30133452864) (leaf 30938759232)) (.fork (leaf 31609847872) (leaf 33354678336))) (.fork (.fork (leaf 33891549248) (leaf 34159984704)) (.fork (leaf 2236483) (.fork (leaf 2236611) (leaf 2433091))))) (.fork (.fork (.fork (leaf 2433219) (leaf 2482243)) (.fork (leaf 2629699) (.fork (leaf 2629827) (leaf 2695235)))) (.fork (.fork (leaf 2695363) (leaf 2744387)) (.fork (leaf 2891843) (.fork (leaf 3285059) (leaf 3285187)))))) :=
  ⟨⟨⟨⟨(endpointC h 31 0 31 1 (by decide)),(endpointC h 31 0 37 1 (by decide))⟩,⟨(endpointC h 31 0 42 1 (by decide)),(endpointC h 31 0 55 1 (by decide))⟩⟩,⟨⟨(endpointC h 31 0 59 1 (by decide)),(endpointC h 31 0 61 1 (by decide))⟩,⟨(endpointC h 32 0 7 0 (by decide)),⟨(endpointC h 32 1 7 0 (by decide)),(endpointC h 32 0 19 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 32 1 19 0 (by decide)),(endpointC h 32 0 22 0 (by decide))⟩,⟨(endpointC h 32 0 31 0 (by decide)),⟨(endpointC h 32 1 31 0 (by decide)),(endpointC h 32 0 35 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 1 35 0 (by decide)),(endpointC h 32 0 38 0 (by decide))⟩,⟨(endpointC h 32 0 47 0 (by decide)),⟨(endpointC h 32 0 7 1 (by decide)),(endpointC h 32 1 7 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3350723) (leaf 3678275)) (.fork (leaf 3678403) (.fork (leaf 3776579) (leaf 3776707)))) (.fork (.fork (leaf 4071491) (leaf 4071619)) (.fork (leaf 4137027) (.fork (leaf 4137155) (leaf 4169923))))) (.fork (.fork (.fork (leaf 19933003852) (leaf 21543616588)) (.fork (leaf 22483140684) (.fork (leaf 23691100236) (leaf 25570148428)))) (.fork (.fork (leaf 25704366156) (leaf 26912325708)) (.fork (leaf 27449196620) (.fork (leaf 28925591628) (leaf 29328244812)))))) :=
  ⟨⟨⟨⟨(endpointC h 32 1 11 1 (by decide)),(endpointC h 32 0 31 1 (by decide))⟩,⟨(endpointC h 32 1 31 1 (by decide)),⟨(endpointC h 32 0 37 1 (by decide)),(endpointC h 32 1 37 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 0 55 1 (by decide)),(endpointC h 32 1 55 1 (by decide))⟩,⟨(endpointC h 32 0 59 1 (by decide)),⟨(endpointC h 32 1 59 1 (by decide)),(endpointC h 32 1 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 37 0 19 0 (by decide)),(endpointC h 37 0 31 0 (by decide))⟩,⟨(endpointC h 37 0 38 0 (by decide)),⟨(endpointC h 37 0 47 0 (by decide)),(endpointC h 37 0 61 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 37 0 62 0 (by decide)),(endpointC h 37 0 7 1 (by decide))⟩,⟨(endpointC h 37 0 11 1 (by decide)),⟨(endpointC h 37 0 22 1 (by decide)),(endpointC h 37 0 25 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 29462462540) (leaf 30133551180)) (.fork (leaf 33354776652) (leaf 33891647564))) (.fork (.fork (leaf 34160083020) (leaf 18322407502)) (.fork (leaf 19933020238) (.fork (leaf 21543632974) (leaf 22080503886))))) (.fork (.fork (.fork (leaf 23691116622) (leaf 26912342094)) (.fork (leaf 27449213006) (.fork (leaf 29328261198) (leaf 30133567566)))) (.fork (.fork (leaf 30938873934) (leaf 33891663950)) (.fork (leaf 34160099406) (.fork (leaf 18322456660) (leaf 19933069396)))))) :=
  ⟨⟨⟨⟨(endpointC h 37 0 26 1 (by decide)),(endpointC h 37 0 31 1 (by decide))⟩,⟨(endpointC h 37 0 55 1 (by decide)),(endpointC h 37 0 59 1 (by decide))⟩⟩,⟨⟨(endpointC h 37 0 61 1 (by decide)),(endpointC h 38 0 7 0 (by decide))⟩,⟨(endpointC h 38 0 19 0 (by decide)),⟨(endpointC h 38 0 31 0 (by decide)),(endpointC h 38 0 35 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 38 0 47 0 (by decide)),(endpointC h 38 0 7 1 (by decide))⟩,⟨(endpointC h 38 0 11 1 (by decide)),⟨(endpointC h 38 0 25 1 (by decide)),(endpointC h 38 0 31 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 38 0 37 1 (by decide)),(endpointC h 38 0 59 1 (by decide))⟩,⟨(endpointC h 38 0 61 1 (by decide)),⟨(endpointC h 41 0 7 0 (by decide)),(endpointC h 41 0 19 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 21543682132) (leaf 22080553044)) (.fork (leaf 23691165780) (leaf 26912391252))) (.fork (.fork (leaf 30133616724) (leaf 30938923092)) (.fork (leaf 33354842196) (.fork (leaf 33891713108) (leaf 34160148564))))) (.fork (.fork (.fork (leaf 18322473046) (leaf 19933085782)) (.fork (leaf 21543698518) (.fork (leaf 22080569430) (leaf 26912407638)))) (.fork (.fork (leaf 30133633110) (leaf 30938939478)) (.fork (leaf 33354858582) (.fork (leaf 34160164950) (leaf 17517379696)))))) :=
  ⟨⟨⟨⟨(endpointC h 41 0 31 0 (by decide)),(endpointC h 41 0 35 0 (by decide))⟩,⟨(endpointC h 41 0 47 0 (by decide)),(endpointC h 41 0 7 1 (by decide))⟩⟩,⟨⟨(endpointC h 41 0 31 1 (by decide)),(endpointC h 41 0 37 1 (by decide))⟩,⟨(endpointC h 41 0 55 1 (by decide)),⟨(endpointC h 41 0 59 1 (by decide)),(endpointC h 41 0 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 42 0 7 0 (by decide)),(endpointC h 42 0 19 0 (by decide))⟩,⟨(endpointC h 42 0 31 0 (by decide)),⟨(endpointC h 42 0 35 0 (by decide)),(endpointC h 42 0 7 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 42 0 31 1 (by decide)),(endpointC h 42 0 37 1 (by decide))⟩,⟨(endpointC h 42 0 55 1 (by decide)),⟨(endpointC h 42 0 61 1 (by decide)),(endpointC h 55 0 1 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 18322686064) (leaf 19933298800)) (.fork (leaf 20335951984) (leaf 21543911536))) (.fork (.fork (leaf 22080782448) (leaf 22483435632)) (.fork (leaf 23020306544) (.fork (leaf 23691395184) (leaf 26912620656))))) (.fork (.fork (.fork (leaf 27449491568) (leaf 27717927024)) (.fork (leaf 29328539760) (.fork (leaf 29462757488) (leaf 30133846128)))) (.fork (.fork (leaf 30939152496) (leaf 31073370224)) (.fork (leaf 31610241136) (.fork (leaf 33355071600) (leaf 33891942512)))))) :=
  ⟨⟨⟨⟨(endpointC h 55 0 7 0 (by decide)),(endpointC h 55 0 19 0 (by decide))⟩,⟨(endpointC h 55 0 22 0 (by decide)),(endpointC h 55 0 31 0 (by decide))⟩⟩,⟨⟨(endpointC h 55 0 35 0 (by decide)),(endpointC h 55 0 38 0 (by decide))⟩,⟨(endpointC h 55 0 42 0 (by decide)),⟨(endpointC h 55 0 47 0 (by decide)),(endpointC h 55 0 7 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 55 0 11 1 (by decide)),(endpointC h 55 0 13 1 (by decide))⟩,⟨(endpointC h 55 0 25 1 (by decide)),⟨(endpointC h 55 0 26 1 (by decide)),(endpointC h 55 0 31 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 55 0 37 1 (by decide)),(endpointC h 55 0 38 1 (by decide))⟩,⟨(endpointC h 55 0 42 1 (by decide)),⟨(endpointC h 55 0 55 1 (by decide)),(endpointC h 55 0 59 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 34160377968) (leaf 17517478012)) (.fork (leaf 18322784380) (.fork (leaf 19933397116) (leaf 20201832572)))) (.fork (.fork (leaf 20336050300) (leaf 21544009852)) (.fork (leaf 22080880764) (.fork (leaf 22483533948) (leaf 23691493500))))) (.fork (.fork (.fork (leaf 26912718972) (leaf 27449589884)) (.fork (leaf 28925984892) (.fork (leaf 29328638076) (leaf 29462855804)))) (.fork (.fork (leaf 30133944444) (leaf 30939250812)) (.fork (leaf 31476121724) (.fork (leaf 33355169916) (leaf 33892040828)))))) :=
  ⟨⟨⟨⟨(endpointC h 55 0 61 1 (by decide)),(endpointC h 61 0 1 0 (by decide))⟩,⟨(endpointC h 61 0 7 0 (by decide)),⟨(endpointC h 61 0 19 0 (by decide)),(endpointC h 61 0 21 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 61 0 22 0 (by decide)),(endpointC h 61 0 31 0 (by decide))⟩,⟨(endpointC h 61 0 35 0 (by decide)),⟨(endpointC h 61 0 38 0 (by decide)),(endpointC h 61 0 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 61 0 7 1 (by decide)),(endpointC h 61 0 11 1 (by decide))⟩,⟨(endpointC h 61 0 22 1 (by decide)),⟨(endpointC h 61 0 25 1 (by decide)),(endpointC h 61 0 26 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 61 0 31 1 (by decide)),(endpointC h 61 0 37 1 (by decide))⟩,⟨(endpointC h 61 0 41 1 (by decide)),⟨(endpointC h 61 0 55 1 (by decide)),(endpointC h 61 0 59 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 72018481422339) (leaf 72020360470531)) (.fork (leaf 72022507954179) (leaf 638797008801739530532833755139))) (.fork (.fork (leaf 4210947) (leaf 4243715)) (.fork (leaf 4268551) (.fork (leaf 4276483) (leaf 4309251))))) (.fork (.fork (.fork (leaf 4334095) (leaf 4342019)) (.fork (leaf 4366867) (.fork (leaf 4374787) (leaf 4399639)))) (.fork (.fork (leaf 37933755179011) (leaf 643768717489364360317315907589)) (.fork (leaf 4227333) (.fork (leaf 4243717) (leaf 4276485)))))) (.fork (.fork (.fork (.fork (leaf 4342021) (leaf 4374789)) (.fork (leaf 21441080778755) (leaf 21441483431939))) (.fork (.fork (leaf 39033669476355) (leaf 21442020302851)) (.fork (leaf 39035280089091) (.fork (leaf 648721082183211673325238550535) (leaf 4210951))))) (.fork (.fork (.fork (leaf 4374791) (leaf 13745036271623)) (.fork (leaf 22541129293831) (.fork (leaf 40133315338247) (leaf 22541666164743)))) (.fork (.fork (leaf 40133852209159) (leaf 40134925950983)) (.fork (leaf 13745036271621) (.fork (leaf 22541129293829) (leaf 40133315338245))))))) (.fork (.fork (.fork (.fork (.fork (leaf 22541666164741) (leaf 40133852209157)) (.fork (leaf 40134925950981) (leaf 22541666230281))) (.fork (.fork (leaf 40133852274697) (leaf 40134926016521)) (.fork (leaf 40134926082057) (.fork (leaf 57729259741193) (leaf 14844279480323))))) (.fork (.fork (.fork (leaf 14844413698051) (leaf 23641312026627)) (.fork (leaf 41233498071043) (.fork (leaf 24740152582149) (leaf 24740957921293)))) (.fork (.fork (leaf 17043571204103) (leaf 25839664226311)) (.fork (leaf 43431850270727) (.fork (leaf 25840603766799) (leaf 43432789811215)))))) (.fork (.fork (.fork (.fork (leaf 43433863553039) (leaf 43433863536647)) (.fork (leaf 668530540958600925356459376646) (leaf 668530540958528860065840054278))) (.fork (.fork (leaf 668530539777937239348428750854) (leaf 4210959)) (.fork (leaf 4260111) (.fork (leaf 4309263) (leaf 4342031))))) (.fork (.fork (.fork (leaf 9346855575561) (leaf 18143082831885)) (.fork (leaf 79715733987341) (.fork (leaf 79716807745551) (leaf 79716807745545)))) (.fork (.fork (leaf 79717881618449) (leaf 673482905652448238364382035976)) (.fork (leaf 673482905652448238364382052360) (.fork (leaf 673482905652448230117843501064) (leaf 673482905652376172523805573128)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 673463561658670717739598970888) (leaf 4227345)) (.fork (leaf 4260113) (leaf 4292881))) (.fork (.fork (leaf 4309265) (leaf 4342033)) (.fork (leaf 4374801) (.fork (leaf 46730922074117) (leaf 46732801155093))))) (.fork (.fork (.fork (leaf 46732801122309) (leaf 683387635040142859982382211090)) (.fork (leaf 683387633859443150674689409028) (.fork (leaf 4243733) (leaf 4342037)))) (.fork (.fork (leaf 47832446984199) (leaf 688339998553290462583100424198)) (.fork (leaf 4210967) (.fork (leaf 4260119) (leaf 4276503)))))) (.fork (.fork (.fork (.fork (leaf 4325655) (leaf 4342039)) (.fork (leaf 85214231765019) (leaf 85218258296859))) (.fork (.fork (leaf 85218258313243) (leaf 698225385127853240133640929290)) (.fork (leaf 4210971) (.fork (leaf 4243739) (leaf 4292891))))) (.fork (.fork (.fork (leaf 4325659) (leaf 4342043)) (.fork (leaf 4374811) (.fork (leaf 51129237069845) (leaf 34636831121435)))) (.fork (.fork (leaf 34636696870935) (leaf 34636696870927)) (.fork (leaf 52228882915343) (.fork (leaf 53328528793617) (leaf 53330676293663))))))) (.fork (.fork (.fork (.fork (.fork (leaf 18143888220177) (leaf 53328528777233)) (.fork (leaf 53330676293661) (leaf 35736342700049))) (.fork (.fork (leaf 53328528744465) (leaf 53330676293657)) (.fork (leaf 53330676293649) (.fork (leaf 70925010083873) (leaf 54428308889603))))) (.fork (.fork (.fork (leaf 54428443107331) (leaf 54428711542787)) (.fork (leaf 29140078370853) (.fork (leaf 24741763391493) (leaf 55528357437477)))) (.fork (.fork (leaf 29140078338053) (leaf 30239724216359)) (.fork (leaf 25841275035655) (.fork (leaf 56628003282983) (leaf 30239321546759)))))) (.fork (.fork (.fork (.fork (leaf 56628540153895) (leaf 30239724199943)) (.fork (leaf 727958917284696619459446849542) (.fork (leaf 31339772715047) (leaf 4210983)))) (.fork (.fork (leaf 4260135) (leaf 4358439)) (.fork (leaf 31338833174537) (.fork (leaf 57728185999399) (leaf 57727112241161))))) (.fork (.fork (.fork (leaf 57728186064937) (leaf 732911281978543932467369508872)) (.fork (leaf 732911281978543932467369525256) (.fork (leaf 732911281978543928618877485064) (leaf 732911281978507899821858521096)))) (.fork (.fork (leaf 732911281978543932467369525284) (leaf 732911280207620468745741565960)) (.fork (leaf 4227369) (.fork (leaf 4260137) (leaf 4276521))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4309289) (leaf 4358441)) (.fork (leaf 32438747504683) (leaf 58827026571307))) (.fork (.fork (leaf 737863646672391243276268879882) (leaf 4292907)) (.fork (leaf 95111044505643) (.fork (leaf 95110776053797) (leaf 95111849812011))))) (.fork (.fork (.fork (leaf 95110776053773) (leaf 95111044505637)) (.fork (leaf 95111849844781) (.fork (leaf 95111044505613) (leaf 95111849812005)))) (.fork (.fork (leaf 95110776004621) (leaf 95115071037477)) (.fork (leaf 95111849811981) (.fork (leaf 95115071037453) (leaf 742796666782183246296282071052)))))) (.fork (.fork (.fork (.fork (leaf 4309293) (leaf 4358445)) (.fork (leaf 25841409253391) (leaf 34637770711055))) (.fork (.fork (leaf 96210421866511) (leaf 96214716899367)) (.fork (leaf 747768376060085867642511212558) (.fork (leaf 747768376060085868192602570766) (leaf 747768376060085868192602603534))))) (.fork (.fork (.fork (leaf 747768376060022817247728025614) (leaf 747768376060085868192602603558)) (.fork (leaf 747768374289135386171611070478) (.fork (leaf 69826437963823) (leaf 4210991)))) (.fork (.fork (leaf 4358447) (leaf 4374831)) (.fork (leaf 26941189365801) (.fork (leaf 35737416622125) (leaf 26941189365777))))))) (.fork (.fork (.fork (.fork (.fork (leaf 35737416605737) (leaf 26941055115281)) (.fork (leaf 35737416605713) (leaf 63225610018867))) (.fork (.fork (leaf 98410250543155) (leaf 31339638579221)) (.fork (leaf 762625470141591779518863147028) (.fork (leaf 762625470141591779518863261732) (leaf 4243765))))) (.fork (.fork (.fork (leaf 100609542250535) (leaf 35738356228151)) (.fork (leaf 35737953558581) (.fork (leaf 31339772813353) (leaf 35737953558569)))) (.fork (.fork (leaf 31339772715033) (leaf 35737953542185)) (.fork (leaf 35737953542169) (.fork (leaf 31339638497305) (leaf 35737953443865)))))) (.fork (.fork (.fork (.fork (leaf 772530199529286403885239795736) (leaf 4276537)) (.fork (leaf 4358457) (.fork (leaf 4374841) (leaf 67623924883483)))) (.fork (.fork (leaf 35738222026797) (leaf 35738221977645)) (.fork (leaf 35738221912093) (.fork (leaf 68723839311917) (leaf 68723570810925))))) (.fork (.fork (.fork (leaf 35738356244527) (leaf 69823350956091)) (.fork (leaf 35738356211759) (.fork (leaf 69823350956087) (leaf 69823350956079)))) (.fork (.fork (leaf 69823350956063) (leaf 69823216705583)) (.fork (leaf 69823216672815) (.fork (leaf 70927023349823) (leaf 792339658304644127970357018656)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644129069868646432) (leaf 792339658304644129070137081888)) (.fork (leaf 792339658304644129070137147424) (leaf 792339658304644129070137147440))) (.fork (.fork (leaf 792339655980340863884071403552) (leaf 4227393)) (.fork (leaf 4260161) (.fork (leaf 4292929) (leaf 4325697))))) (.fork (.fork (.fork (leaf 4358465) (leaf 4374849)) (.fork (leaf 4399639) (.fork (leaf 54430456635395) (leaf 54430590853123)))) (.fork (.fork (leaf 54430859288579) (leaf 55531042054213)) (.fork (leaf 46734143692805) (.fork (leaf 802244386511814693860875452420) (leaf 48933972287557)))))) (.fork (.fork (.fork (.fork (leaf 4227397) (leaf 4391237)) (.fork (leaf 47834058006599) (leaf 56630151028807))) (.fork (.fork (leaf 43435608825863) (leaf 56630687899719)) (.fork (leaf 47833655336967) (.fork (leaf 807196751205662006868798095366) (leaf 48934106505287))))) (.fork (.fork (.fork (leaf 4260167) (leaf 4391239)) (.fork (leaf 57729259987013) (.fork (leaf 57730333745223) (leaf 57730333745221)))) (.fork (.fork (leaf 812149115899509319876720754696) (leaf 812149115899509319876720771080)) (.fork (leaf 812149115899509316028228730888) (.fork (leaf 812149115899473287231209766920) (leaf 812149115309177476872504115208))))))) (.fork (.fork (.fork (.fork (.fork (leaf 812149115899509319876720771140) (leaf 4227401)) (.fork (leaf 4260169) (leaf 4276553))) (.fork (.fork (leaf 4309321) (leaf 4342089)) (.fork (leaf 4391241) (.fork (leaf 817101480593356629586108497930) (leaf 4211019))))) (.fork (.fork (.fork (leaf 4309323) (leaf 4391243)) (.fork (leaf 827006209981051255601953816590) (.fork (leaf 827006209981051255601953849358) (leaf 827006209980988204657079271438)))) (.fork (.fork (leaf 827006209390692394298373619726) (leaf 827006209981051255601953849414)) (.fork (leaf 69826438225999) (.fork (leaf 4211023) (leaf 4260175)))))) (.fork (.fork (.fork (.fork (leaf 4391247) (leaf 50033618231379)) (.fork (leaf 51132995625029) (.fork (leaf 841863304062557166928214392852) (leaf 841863304062557166928214507540)))) (.fork (.fork (leaf 841863304062557166928214507588) (leaf 53332555800661)) (.fork (leaf 4243797) (.fork (leaf 4342101) (leaf 846815668756404478836625424406))))) (.fork (.fork (.fork (leaf 846815668756377456688769843222) (leaf 846815668756404478836625522710)) (.fork (leaf 846815667870933741150711365654) (.fork (leaf 846815668756404478836625522758) (leaf 4211031)))) (.fork (.fork (leaf 4260183) (leaf 53332287348821)) (.fork (leaf 48934106603593) (.fork (leaf 53332287348809) (leaf 48934106505241)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 53332287332425) (leaf 53332287234073)) (.fork (leaf 52233044189211) (leaf 51133398212635))) (.fork (.fork (leaf 52232909905947) (leaf 52232909840411)) (.fork (leaf 50033349713947) (.fork (leaf 67626072629275) (leaf 53332555817045))))) (.fork (.fork (.fork (leaf 68725987057755) (leaf 68725987057749)) (.fork (leaf 53332555767837) (.fork (leaf 68725987057693) (leaf 861672762837914890463374573596)))) (.fork (.fork (leaf 70926889394269) (leaf 4391261)) (.fork (leaf 53332690034767) (.fork (leaf 69825498701915) (leaf 53332690001999)))))) (.fork (.fork (.fork (.fork (leaf 69825498701911) (leaf 53332690001951)) (.fork (leaf 69825498701903) (leaf 69825498701855))) (.fork (.fork (leaf 69825364418639) (leaf 70927023611999)) (.fork (leaf 53332555800609) (.fork (leaf 70925010280481) (leaf 871577492225609515379708264480))))) (.fork (.fork (.fork (leaf 871577492225609516479219892256) (leaf 871577492225609516479488327712)) (.fork (leaf 871577492225609516479488393248) (.fork (leaf 871577491081897872010833952800) (leaf 871577492225609516479488393296)))) (.fork (.fork (leaf 4227425) (leaf 4260193)) (.fork (leaf 4292961) (.fork (leaf 4325729) (leaf 4342113))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4366867) (leaf 4391265)) (.fork (leaf 124801482793059) (leaf 876496006111077417330701516834))) (.fork (.fork (leaf 4211043) (leaf 4243811)) (.fork (leaf 4276579) (.fork (leaf 4358499) (leaf 4391267))))) (.fork (.fork (.fork (leaf 59930162520133) (leaf 57731273482279)) (.fork (leaf 65427854876711) (.fork (leaf 56631493189671) (leaf 57731273269289)))) (.fork (.fork (leaf 57731139051561) (leaf 61030076801099)) (.fork (leaf 67627146567755) (.fork (leaf 67627146567723) (leaf 68726792478765)))))) (.fork (.fork (.fork (.fork (leaf 68726792429613) (leaf 69826438324303)) (.fork (leaf 69826438324271) (leaf 69826438291503))) (.fork (.fork (leaf 69826438094895) (leaf 4334095)) (.fork (leaf 67627952005219) (.fork (leaf 67627683438675) (leaf 67627683438643))))) (.fork (.fork (.fork (leaf 68727329415221) (leaf 68727329300565)) (.fork (leaf 68727329300533) (.fork (leaf 68727329169461) (leaf 69826975162455)))) (.fork (.fork (leaf 69826975031351) (leaf 926053502751125314043747418166)) (.fork (leaf 4211063) (.fork (leaf 4301323) (leaf 69827377979507)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 69827377979499) (leaf 69827377979483)) (.fork (leaf 69827377979451) (leaf 137997233135739))) (.fork (.fork (leaf 68727732068411) (leaf 68727732002875)) (.fork (leaf 137997098901595) (.fork (leaf 137997098901563) (leaf 69827243696219))))) (.fork (.fork (.fork (leaf 69827243696187) (leaf 137997233119347)) (.fork (leaf 69827243630683) (.fork (leaf 69827243630651) (leaf 137997233119339)))) (.fork (.fork (leaf 137997233119323) (leaf 137997233119291)) (.fork (leaf 70927023841403) (.fork (leaf 940910596906454227163330347068) (leaf 4227453)))))) (.fork (.fork (.fork (.fork (leaf 4243837) (leaf 4268551)) (.fork (leaf 70927023825007) (leaf 70927023792239))) (.fork (.fork (leaf 69827243728959) (leaf 69827243663423)) (.fork (leaf 945862961526514563876414799934) (.fork (leaf 4211071) (leaf 4235779))))) (.fork (.fork (.fork (leaf 4358527) (leaf 70927023841377)) (.fork (leaf 70927023841345) (.fork (leaf 70927023611969) (leaf 70926889394241)))) (.fork (.fork (leaf 74225961426947) (leaf 955748349207967563039883952259)) (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4473219) (leaf 4497955)) (.fork (leaf 4505987) (leaf 4538755))) (.fork (.fork (leaf 4571523) (leaf 81922811273347)) (.fork (leaf 90718904295555) (.fork (leaf 108311090339971) (leaf 90719709601923))))) (.fork (.fork (.fork (leaf 108311895646339) (leaf 108312969388163)) (.fork (leaf 960700713901814876047806603268) (.fork (leaf 4473221) (leaf 4538757)))) (.fork (.fork (leaf 78624276406403) (leaf 83022322917507)) (.fork (leaf 91818415939715) (.fork (leaf 109410601984131) (leaf 965653078595662189055595044870)))))) (.fork (.fork (.fork (.fork (leaf 4407687) (leaf 4571527)) (.fork (leaf 84122371432583) (.fork (leaf 84122371432581) (leaf 110511187435657)))) (.fork (.fork (leaf 970605443289473469417939566600) (leaf 4456841)) (.fork (leaf 85221614641283) (.fork (leaf 85221748859011) (leaf 111610833232003))))) (.fork (.fork (.fork (leaf 95117487743109) (leaf 95118293082253)) (.fork (leaf 112711552868493) (.fork (leaf 112711552835717) (leaf 112711552966797)))) (.fork (.fork (leaf 87420906365063) (leaf 96216999387271)) (.fork (leaf 113809185431687) (.fork (leaf 96217938927759) (leaf 113810124972175))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 113811198713999) (leaf 96217938911367)) (.fork (leaf 985462537371051437238592258062) (leaf 114912857825423))) (.fork (.fork (leaf 131405532487823) (leaf 4456847)) (.fork (leaf 4489615) (.fork (leaf 114908697059469) (leaf 114908697059465))))) (.fork (.fork (.fork (leaf 990414902064898750246514917392) (leaf 990414902064898750246649135120)) (.fork (leaf 990414902064898750246649167888) (.fork (leaf 990414902064831194602836918288) (leaf 990414901474535384244131266576)))) (.fork (.fork (leaf 990405230067978467210733617168) (leaf 990414902064898750246649168008)) (.fork (leaf 4424081) (.fork (leaf 4456849) (leaf 4489617)))))) (.fork (.fork (.fork (.fork (leaf 4506001) (leaf 4538769)) (.fork (leaf 4571537) (leaf 85222151577731))) (.fork (.fork (leaf 85222285795459) (leaf 98416693764227)) (.fork (leaf 99516339658901) (.fork (leaf 99516071190661) (leaf 117108257235077))))) (.fork (.fork (.fork (leaf 117110136316053) (leaf 117110136283269)) (.fork (leaf 1000319631452557347465475424276) (.fork (leaf 119311307055253) (leaf 4522389)))) (.fork (.fork (leaf 87421443301511) (leaf 100615985504407)) (.fork (leaf 100615582834823) (.fork (leaf 118207768879239) (leaf 118209782161559))))))) (.fork (.fork (.fork (.fork (.fork (leaf 101717107744919) (leaf 119311441272983)) (.fork (leaf 119307280507029) (leaf 119307280490633))) (.fork (.fork (leaf 1010224360840251973481186525208) (leaf 1010224360840251973481320742936)) (.fork (leaf 1010224360840220446634527490072) (.fork (leaf 1010224360840251973481320841240) (leaf 1010224359954776731096469012504))))) (.fork (.fork (.fork (leaf 1010214688548219814063071363096) (leaf 136903761797273)) (.fork (leaf 4424089) (.fork (leaf 4473241) (leaf 4522393)))) (.fork (.fork (leaf 4538777) (leaf 1015176725534081272640691126410)) (.fork (leaf 4407707) (.fork (leaf 4440475) (leaf 4489627)))))) (.fork (.fork (.fork (.fork (leaf 4522395) (leaf 4538779)) (.fork (leaf 4571547) (.fork (leaf 121506572230805) (leaf 1020129090227928585098253926428)))) (.fork (.fork (leaf 4489629) (leaf 105014032031895)) (.fork (leaf 105014032031887) (.fork (leaf 122608365592731) (leaf 124805644050563))))) (.fork (.fork (.fork (leaf 124805778268291) (leaf 124806583574659)) (.fork (leaf 99517413499013) (.fork (leaf 125906229502117) (leaf 125905692565637)))) (.fork (.fork (leaf 100617059360903) (leaf 1044890912811712427400822308902)) (.fork (leaf 1044890913106887354728030945318) (.fork (leaf 105015642808487) (leaf 4407719)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4456871) (leaf 129204361732267)) (.fork (leaf 1054795642494563965795006758954) (leaf 4407723))) (.fork (.fork (leaf 97318390292525) (leaf 95119232770093)) (.fork (leaf 103915460059181) (.fork (leaf 95119232573485) (leaf 130303739125805))))) (.fork (.fork (.fork (leaf 97318390243373) (leaf 103915728511021)) (.fork (leaf 97318390046765) (.fork (leaf 130304007577645) (leaf 103915460010029)))) (.fork (.fork (leaf 95118829920301) (leaf 130303739076653)) (.fork (leaf 103915459813421) (.fork (leaf 130304812884013) (leaf 130303738880045)))))) (.fork (.fork (.fork (.fork (leaf 1059748007188411278803332268172) (leaf 4489645)) (.fork (leaf 4506029) (leaf 131403384971311))) (.fork (.fork (leaf 131403384938639) (leaf 131403384938543)) (.fork (leaf 131404458745999) (.fork (leaf 131404458745903) (leaf 1064700371882245078263190896686))))) (.fork (.fork (.fork (leaf 1064700371882249584611597336622) (leaf 1064700371882249584611865772078)) (.fork (leaf 1064700371365736244199323451438) (.fork (leaf 1064700371882249584611865968686) (leaf 1064685864255900868649226977326)))) (.fork (.fork (leaf 4407727) (leaf 106114751783085)) (.fork (leaf 97318524526737) (.fork (leaf 132503030849709) (leaf 132503030833321))))))) (.fork (.fork (.fork (.fork (.fork (leaf 106114751766673) (leaf 132504104607917)) (.fork (leaf 132503030833297) (leaf 102816619602099))) (.fork (.fork (leaf 133602945179827) (leaf 1074605100974796305447552958514)) (.fork (leaf 101717107974323) (.fork (leaf 4407731) (leaf 134702322573461))))) (.fork (.fork (.fork (leaf 1079557465668652625654730358836) (leaf 1079557465668639113206580805684)) (.fork (leaf 1079557465521065160616904392756) (.fork (leaf 1079557465668652625655669882932) (leaf 1079557465668652625655670014004)))) (.fork (.fork (leaf 1079540540559590555808458506292) (leaf 1079557465668652625655670014100)) (.fork (leaf 136905640845493) (.fork (leaf 4440501) (leaf 4473269)))))) (.fork (.fork (.fork (.fork (leaf 4571573) (leaf 135801968418967)) (.fork (leaf 1084509830362490931463398277174) (.fork (leaf 1084509830141125496230477217846) (leaf 1084509830362490931464203583542)))) (.fork (.fork (leaf 1084509830362490931464203714614) (leaf 1084492905179650891422031331382)) (.fork (leaf 106115691389111) (.fork (leaf 136905775063223) (leaf 4407735))))) (.fork (.fork (.fork (leaf 106115288719541) (leaf 101717107974297)) (.fork (leaf 136901614297269) (.fork (leaf 106115288719513) (leaf 136902151184567)))) (.fork (.fork (leaf 136901614297241) (leaf 106115288703129)) (.fork (leaf 136902151184565) (.fork (leaf 136901614280857) (leaf 136902151184537))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138001528610971) (leaf 138001260109979)) (.fork (leaf 138001260044443) (leaf 106115557187757))) (.fork (.fork (leaf 106115557138605) (leaf 106115557073053)) (.fork (leaf 139101174472877) (.fork (leaf 103915996946589) (leaf 139100905971885))))) (.fork (.fork (.fork (leaf 106115691405495) (leaf 106115691405487)) (.fork (leaf 106115691372719) (.fork (leaf 106115691372703) (leaf 106115691307167)))) (.fork (.fork (leaf 105015642808479) (leaf 1104319288879598739917588643902)) (.fork (leaf 4555199) (.fork (leaf 1109271653573446052925511303232) (leaf 1109271653573455060124766044224)))))) (.fork (.fork (.fork (.fork (leaf 1109271653573455062323789299776) (leaf 1109271653573455062324326170688)) (.fork (leaf 1109271653573455062324326301760) (leaf 1109252612881106658073752371264))) (.fork (.fork (leaf 4424129) (leaf 4456897)) (.fork (leaf 4489665) (.fork (leaf 4522433) (leaf 4555201))))) (.fork (.fork (.fork (leaf 4571585) (leaf 4596271)) (.fork (leaf 124807791796355) (.fork (leaf 124807926014083) (leaf 124808194449539)))) (.fork (.fork (leaf 124808731320451) (leaf 117111747289221)) (.fork (leaf 1119166712108022117865006071876) (.fork (leaf 121510330736837) (leaf 4424133))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4473285) (leaf 4587973)) (.fork (leaf 118211393151111) (leaf 127008023044231))) (.fork (.fork (leaf 1124119076801887445821395845190) (leaf 4407751)) (.fork (leaf 120410416455883) (.fork (leaf 129206509478091) (leaf 1134023806189564056888371396682))))) (.fork (.fork (.fork (leaf 114912858317003) (leaf 4407755)) (.fork (leaf 4440523) (.fork (leaf 4489675) (leaf 4506059)))) (.fork (.fork (leaf 4587979) (leaf 1138976170883411369896294056012)) (.fork (leaf 1138976170883397857448144502860) (.fork (leaf 1138976170883411369896696709196) (leaf 1138976170440675999679115264076)))))) (.fork (.fork (.fork (.fork (leaf 1138971334737397541162416439372) (leaf 1138976170883411369896697167948)) (.fork (leaf 4424141) (leaf 4440525))) (.fork (.fork (leaf 4489677) (leaf 4506061)) (.fork (leaf 4587981) (.fork (leaf 131405532717255) (leaf 131405532717199))))) (.fork (.fork (.fork (leaf 1143928535577245169356555534414) (leaf 1143928535577249675704961974350)) (.fork (leaf 1143928535577249675705230409806) (.fork (leaf 132507191877839) (leaf 4407759)))) (.fork (.fork (leaf 132505178595533) (leaf 114912858316945)) (.fork (leaf 132505178595473) (.fork (leaf 132505178579145) (leaf 132505178579089)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 132505178546321) (leaf 1148876064014398190837610709072)) (.fork (leaf 4506065) (leaf 120410953392339))) (.fork (.fork (leaf 1153833264669796396540917596242) (leaf 4407763)) (.fork (leaf 134704470319253) (.fork (leaf 121510599237781) (leaf 119311307415701))))) (.fork (.fork (.fork (leaf 134705007206549) (leaf 134704470204565)) (.fork (leaf 134704469811285) (.fork (leaf 1158785629363652716749034520660) (leaf 1158785629363652716749034913876)))) (.fork (.fork (leaf 136905641107669) (leaf 4473301)) (.fork (leaf 4587989) (.fork (leaf 135804116164759) (leaf 1163737994057491022556762914902)))))) (.fork (.fork (.fork (.fork (leaf 1163737993836125587323841855574) (leaf 136905775325399)) (.fork (leaf 4407767) (leaf 136903762043093))) (.fork (.fork (leaf 119311441764505) (leaf 136903762043033)) (.fork (leaf 136903762026649) (.fork (leaf 136903761928345) (leaf 122610379350171))))) (.fork (.fork (.fork (leaf 121510733373595) (leaf 138003542139035)) (.fork (leaf 122610245066907) (.fork (leaf 138003407790235) (leaf 121510733455565)))) (.fork (.fork (leaf 139103053766861) (leaf 139103053717709)) (.fork (leaf 139103053652125) (.fork (leaf 1178595087991454503742496538716) (leaf 4424157))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4563499) (leaf 1193447346517305449837751713954)) (.fork (leaf 4407779) (leaf 4440547))) (.fork (.fork (leaf 4473315) (leaf 4506083)) (.fork (leaf 4555235) (.fork (leaf 4588003) (leaf 128108474425541))))) (.fork (.fork (.fork (leaf 125909316706469) (leaf 1198399711211152762293703704676)) (.fork (leaf 4588005) (.fork (leaf 131407277777123) (leaf 136905372803303)))) (.fork (.fork (leaf 136905372803301) (leaf 136905372803273)) (.fork (leaf 136905372803241) (.fork (leaf 141303956250857) (leaf 138004750229731)))))) (.fork (.fork (.fork (.fork (leaf 131407411962059) (leaf 131407411962027)) (.fork (leaf 138004481728715) (.fork (leaf 129207851638955) (leaf 132507057873069)))) (.fork (.fork (leaf 132507057823917) (leaf 139104396091565)) (.fork (leaf 132507057627309) (.fork (leaf 139104127393965) (leaf 132507192090831))))) (.fork (.fork (.fork (leaf 132507192090799) (leaf 132507192058063)) (.fork (leaf 132507192058031) (.fork (leaf 132507191861423) (leaf 132507192074449)))) (.fork (.fork (leaf 141303419363537) (leaf 1228113899115946189564484649072)) (.fork (leaf 1228113899115955196763739390064) (.fork (leaf 1228113899115955198962762645616) (leaf 1228109365533442170262822191216))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1228113899115955198964373258352) (leaf 1228113899115955198964373520496)) (.fork (leaf 4424177) (leaf 4456945))) (.fork (.fork (leaf 4489713) (leaf 4506097)) (.fork (leaf 4530727) (.fork (leaf 4555249) (leaf 4588017))))) (.fork (.fork (.fork (leaf 134706483716307) (leaf 134706483716275)) (.fork (leaf 138005287166179) (.fork (leaf 135805995344051) (leaf 138005018599603)))) (.fork (.fork (leaf 139104933028083) (leaf 136905641320661)) (.fork (leaf 136905641320629) (.fork (leaf 139104664576181) (leaf 134706483601589)))))) (.fork (.fork (.fork (.fork (leaf 139104933028069) (leaf 139104933028053)) (.fork (leaf 139104933028021) (leaf 136905641205973))) (.fork (.fork (leaf 136905641205941) (leaf 136905641074869)) (.fork (leaf 139104664330421) (.fork (leaf 1238016210652010589123188785268) (leaf 141304224751861))))) (.fork (.fork (.fork (leaf 4473333) (leaf 136905775538391)) (.fork (leaf 136905775538359) (.fork (leaf 136905775440087) (leaf 136905775440055)))) (.fork (.fork (leaf 136905775308983) (leaf 1242968575345848894931856703606)) (.fork (leaf 4407799) (.fork (leaf 136905775554793) (leaf 136905641238745))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136905641107641) (leaf 1247920940039696207939779362936)) (.fork (leaf 1247920940039705215139034103928) (leaf 1247918824308831417896466317432))) (.fork (.fork (leaf 1247920940039705221736103870584) (leaf 1247920940039705221737177612408)) (.fork (leaf 1247920940039705221737177874552) (.fork (leaf 4424185) (leaf 4456953))))) (.fork (.fork (.fork (leaf 4473337) (leaf 4497955)) (.fork (leaf 4522489) (.fork (leaf 4555257) (leaf 4588025)))) (.fork (.fork (leaf 139105067229403) (leaf 139105067229371)) (.fork (leaf 139105067229307) (.fork (leaf 139105067163771) (leaf 139105067032699)))))) (.fork (.fork (.fork (.fork (leaf 139105066770555) (leaf 141304224768221)) (.fork (leaf 1257824460501553204927940493436) (.fork (leaf 4424189) (leaf 4440573)))) (.fork (.fork (leaf 4465183) (leaf 4489725)) (.fork (leaf 4522493) (.fork (leaf 4588029) (leaf 4432411))))) (.fork (.fork (.fork (leaf 141304224751857) (leaf 141304224751809)) (.fork (leaf 141304224686273) (.fork (leaf 141303956250817) (leaf 1089541)))) (.fork (.fork (leaf 1105927) (leaf 1122313)) (.fork (leaf 1155085) (.fork (leaf 1171471) (leaf 1220629)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1237015) (leaf 1286173)) (.fork (leaf 1302559) (leaf 1351717))) (.fork (.fork (leaf 1368103) (leaf 1384489)) (.fork (leaf 1400875) (.fork (leaf 1450033) (leaf 1515577))))) (.fork (.fork (.fork (leaf 1548349) (leaf 1564735)) (.fork (leaf 1581121) (.fork (leaf 1613893) (leaf 1630279)))) (.fork (.fork (leaf 1646665) (leaf 1663051)) (.fork (leaf 1695823) (.fork (leaf 1728595) (leaf 1777753)))))) (.fork (.fork (.fork (.fork (leaf 1794139) (leaf 1810525)) (.fork (leaf 1826911) (leaf 1876069))) (.fork (.fork (leaf 1908841) (leaf 1941613)) (.fork (leaf 1957999) (.fork (leaf 2007157) (leaf 2023543))))) (.fork (.fork (.fork (leaf 2072701) (leaf 2105473)) (.fork (leaf 84122370514961) (.fork (leaf 96216998600721) (leaf 99515533533201)))) (.fork (.fork (leaf 117107719839761) (leaf 137998441078801)) (.fork (leaf 137998977949721) (.fork (leaf 118209513185331) (leaf 138000991215671))))))) (.fork (.fork (.fork (.fork (.fork (leaf 9663807499) (leaf 9664815120)) (.fork (leaf 11677319179) (leaf 12080021515))) (.fork (.fork (leaf 12080734260) (leaf 12214255627)) (.fork (leaf 12214951990) (.fork (leaf 12885426187) (leaf 12886040640))))) (.fork (.fork (.fork (leaf 13690830859) (leaf 13691347020)) (.fork (leaf 14362435670) (.fork (leaf 16107044875) (leaf 16107266160)))) (.fork (.fork (leaf 16912449547) (leaf 16912572540)) (.fork (leaf 9866182672) (.fork (leaf 9663963152) (leaf 10939924496)))))) (.fork (.fork (.fork (.fork (leaf 95667175669776) (leaf 98965710602256)) (.fork (leaf 100065222246416) (.fork (leaf 105562780467216) (leaf 9664225296)))) (.fork (.fork (leaf 13087408144) (leaf 112159850332176)) (.fork (leaf 113259361976336) (.fork (leaf 116557896908816) (leaf 117657408552976))))) (.fork (.fork (.fork (leaf 131951059927056) (leaf 138548129792016)) (.fork (leaf 11678146606) (.fork (leaf 12080799796) (leaf 12215017526)))) (.fork (.fork (leaf 12886106176) (leaf 13691412556)) (.fork (leaf 13825630286) (.fork (leaf 14228283476) (leaf 14362501206)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16107331696) (leaf 16912638076)) (.fork (leaf 12080021539) (leaf 12080930868))) (.fork (.fork (leaf 12214255651) (leaf 12215148598)) (.fork (leaf 12885426211) (.fork (leaf 12886237248) (leaf 13691543628))))) (.fork (.fork (.fork (leaf 13825761358) (leaf 16107044899)) (.fork (leaf 16107462768) (.fork (leaf 16912449571) (leaf 16912769148)))) (.fork (.fork (leaf 98967723868206) (leaf 100067235512366)) (.fork (leaf 105564793733166) (.fork (leaf 11677491246) (leaf 112161863598126)))))) (.fork (.fork (.fork (.fork (leaf 113261375242286) (leaf 117659421818926)) (.fork (leaf 131953073193006) (leaf 138550143057966))) (.fork (.fork (leaf 100067638165556) (leaf 105565196386356)) (.fork (leaf 12080144436) (.fork (leaf 13087703092) (leaf 112162266251316))))) (.fork (.fork (.fork (leaf 113261777895476) (leaf 116560312827956)) (.fork (leaf 117659824472116) (.fork (leaf 131953475846196) (leaf 138550545711156)))) (.fork (.fork (leaf 105565330604086) (leaf 12214362166)) (.fork (leaf 13087719478) (.fork (leaf 112162400469046) (leaf 113261912113206))))))) (.fork (.fork (.fork (.fork (.fork (leaf 116560447045686) (leaf 117659958689846)) (.fork (leaf 131953610063926) (leaf 138550679928886))) (.fork (.fork (leaf 12885450816) (leaf 13087801408)) (.fork (leaf 112163071557696) (.fork (leaf 113262583201856) (leaf 116561118134336))))) (.fork (.fork (.fork (leaf 117660629778496) (leaf 131954281152576)) (.fork (leaf 138551351017536) (.fork (leaf 13690830915) (leaf 13691805772)))) (.fork (.fork (leaf 13825065027) (leaf 13826023502)) (.fork (leaf 14227767363) (.fork (leaf 14362001475) (leaf 16107044931)))))) (.fork (.fork (.fork (.fork (leaf 16107724912) (leaf 16912449603)) (.fork (leaf 16913031292) (.fork (leaf 113263388508236) (leaf 116561923440716)))) (.fork (.fork (leaf 117661435084876) (leaf 131955086458956)) (.fork (leaf 138552156323916) (.fork (leaf 116562057658446) (leaf 117661569302606))))) (.fork (.fork (.fork (leaf 131955220676686) (leaf 138552290541646)) (.fork (leaf 117661971955796) (.fork (leaf 131955623329876) (leaf 138552693194836)))) (.fork (.fork (leaf 131955757547606) (leaf 138552827412566)) (.fork (leaf 138554572243056) (.fork (leaf 2236427) (leaf 2236555)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2433035) (leaf 2433163)) (.fork (leaf 2465803) (leaf 2482187))) (.fork (.fork (leaf 2629643) (leaf 2629771)) (.fork (leaf 2695179) (.fork (leaf 2695307) (leaf 2744331))))) (.fork (.fork (.fork (leaf 2891787) (leaf 3285003)) (.fork (leaf 3285131) (.fork (leaf 3350667) (leaf 3678219)))) (.fork (.fork (leaf 3678347) (leaf 3776523)) (.fork (leaf 3776651) (.fork (leaf 4071563) (leaf 4137099)))))) (.fork (.fork (.fork (.fork (leaf 4169867) (leaf 19932512272)) (.fork (leaf 21543125008) (leaf 22079995920))) (.fork (.fork (leaf 22482649104) (leaf 23019520016)) (.fork (leaf 23690608656) (.fork (leaf 27448705040) (leaf 28925100048))))) (.fork (.fork (.fork (leaf 29327753232) (leaf 29461970960)) (.fork (leaf 30133059600) (.fork (leaf 30938365968) (leaf 33354285072)))) (.fork (.fork (leaf 33891155984) (leaf 34159591440)) (.fork (leaf 2236563) (.fork (leaf 2433171) (leaf 2629779))))))) (.fork (.fork (.fork (.fork (.fork (leaf 2891923) (leaf 3350675)) (.fork (leaf 3580051) (leaf 3678355))) (.fork (.fork (leaf 4071571) (leaf 2236451)) (.fork (leaf 2236579) (.fork (leaf 2433059) (leaf 2433187))))) (.fork (.fork (.fork (leaf 2465827) (leaf 2482211)) (.fork (leaf 2629667) (.fork (leaf 2629795) (leaf 2695203)))) (.fork (.fork (leaf 2695331) (leaf 2891811)) (.fork (leaf 3285027) (.fork (leaf 3285155) (leaf 3350691)))))) (.fork (.fork (.fork (.fork (leaf 3580067) (leaf 3678243)) (.fork (leaf 3678371) (.fork (leaf 3776547) (leaf 3776675)))) (.fork (.fork (leaf 4071587) (leaf 4169891)) (.fork (leaf 18322145326) (.fork (leaf 19932758062) (leaf 21543370798))))) (.fork (.fork (.fork (leaf 22080241710) (leaf 23690854446)) (.fork (leaf 26912079918) (.fork (leaf 30133305390) (leaf 30938611758)))) (.fork (.fork (leaf 33354530862) (leaf 33891401774)) (.fork (leaf 18322194484) (.fork (leaf 19932807220) (leaf 20335460404))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 21543419956) (leaf 22080290868)) (.fork (leaf 22482944052) (leaf 23690903604))) (.fork (.fork (leaf 25569951796) (leaf 25704169524)) (.fork (leaf 26912129076) (.fork (leaf 27448999988) (leaf 30133354548))))) (.fork (.fork (.fork (leaf 30938660916) (leaf 33354580020)) (.fork (leaf 33891450932) (.fork (leaf 18322210870) (leaf 19932823606)))) (.fork (.fork (leaf 20335476790) (leaf 21543436342)) (.fork (leaf 22080307254) (.fork (leaf 22482960438) (leaf 23690919990)))))) (.fork (.fork (.fork (.fork (leaf 26912145462) (leaf 30133370934)) (.fork (leaf 30938677302) (leaf 33354596406))) (.fork (.fork (leaf 33891467318) (leaf 34159902774)) (.fork (leaf 17516986432) (.fork (leaf 18322292800) (leaf 19932905536))))) (.fork (.fork (.fork (leaf 20335558720) (leaf 21543518272)) (.fork (leaf 22080389184) (.fork (leaf 22483042368) (leaf 22885695552)))) (.fork (.fork (leaf 23691001920) (leaf 26912227392)) (.fork (leaf 27449098304) (.fork (leaf 29328146496) (leaf 29462364224))))))) (.fork (.fork (.fork (.fork (.fork (leaf 30133452864) (leaf 30938759232)) (.fork (leaf 31609847872) (leaf 33354678336))) (.fork (.fork (leaf 33891549248) (leaf 34159984704)) (.fork (leaf 2236483) (.fork (leaf 2236611) (leaf 2433091))))) (.fork (.fork (.fork (leaf 2433219) (leaf 2482243)) (.fork (leaf 2629699) (.fork (leaf 2629827) (leaf 2695235)))) (.fork (.fork (leaf 2695363) (leaf 2744387)) (.fork (leaf 2891843) (.fork (leaf 3285059) (leaf 3285187)))))) (.fork (.fork (.fork (.fork (leaf 3350723) (leaf 3678275)) (.fork (leaf 3678403) (.fork (leaf 3776579) (leaf 3776707)))) (.fork (.fork (leaf 4071491) (leaf 4071619)) (.fork (leaf 4137027) (.fork (leaf 4137155) (leaf 4169923))))) (.fork (.fork (.fork (leaf 19933003852) (leaf 21543616588)) (.fork (leaf 22483140684) (.fork (leaf 23691100236) (leaf 25570148428)))) (.fork (.fork (leaf 25704366156) (leaf 26912325708)) (.fork (leaf 27449196620) (.fork (leaf 28925591628) (leaf 29328244812)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 29462462540) (leaf 30133551180)) (.fork (leaf 33354776652) (leaf 33891647564))) (.fork (.fork (leaf 34160083020) (leaf 18322407502)) (.fork (leaf 19933020238) (.fork (leaf 21543632974) (leaf 22080503886))))) (.fork (.fork (.fork (leaf 23691116622) (leaf 26912342094)) (.fork (leaf 27449213006) (.fork (leaf 29328261198) (leaf 30133567566)))) (.fork (.fork (leaf 30938873934) (leaf 33891663950)) (.fork (leaf 34160099406) (.fork (leaf 18322456660) (leaf 19933069396)))))) (.fork (.fork (.fork (.fork (leaf 21543682132) (leaf 22080553044)) (.fork (leaf 23691165780) (leaf 26912391252))) (.fork (.fork (leaf 30133616724) (leaf 30938923092)) (.fork (leaf 33354842196) (.fork (leaf 33891713108) (leaf 34160148564))))) (.fork (.fork (.fork (leaf 18322473046) (leaf 19933085782)) (.fork (leaf 21543698518) (.fork (leaf 22080569430) (leaf 26912407638)))) (.fork (.fork (leaf 30133633110) (leaf 30938939478)) (.fork (leaf 33354858582) (.fork (leaf 34160164950) (leaf 17517379696))))))) (.fork (.fork (.fork (.fork (.fork (leaf 18322686064) (leaf 19933298800)) (.fork (leaf 20335951984) (leaf 21543911536))) (.fork (.fork (leaf 22080782448) (leaf 22483435632)) (.fork (leaf 23020306544) (.fork (leaf 23691395184) (leaf 26912620656))))) (.fork (.fork (.fork (leaf 27449491568) (leaf 27717927024)) (.fork (leaf 29328539760) (.fork (leaf 29462757488) (leaf 30133846128)))) (.fork (.fork (leaf 30939152496) (leaf 31073370224)) (.fork (leaf 31610241136) (.fork (leaf 33355071600) (leaf 33891942512)))))) (.fork (.fork (.fork (.fork (leaf 34160377968) (leaf 17517478012)) (.fork (leaf 18322784380) (.fork (leaf 19933397116) (leaf 20201832572)))) (.fork (.fork (leaf 20336050300) (leaf 21544009852)) (.fork (leaf 22080880764) (.fork (leaf 22483533948) (leaf 23691493500))))) (.fork (.fork (.fork (leaf 26912718972) (leaf 27449589884)) (.fork (leaf 28925984892) (.fork (leaf 29328638076) (leaf 29462855804)))) (.fork (.fork (leaf 30133944444) (leaf 30939250812)) (.fork (leaf 31476121724) (.fork (leaf 33355169916) (leaf 33892040828))))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h sub fit,bLLLLLR h sub fit⟩,⟨bLLLLRL h sub fit,bLLLLRR h sub fit⟩⟩,⟨⟨bLLLRLL h sub fit,bLLLRLR h sub fit⟩,⟨bLLLRRL h sub fit,bLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h sub fit,bLLRLLR h sub fit⟩,⟨bLLRLRL h sub fit,bLLRLRR h sub fit⟩⟩,⟨⟨bLLRRLL h sub fit,bLLRRLR h sub fit⟩,⟨bLLRRRL h sub fit,bLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h sub fit,bLRLLLR h sub fit⟩,⟨bLRLLRL h sub fit,bLRLLRR h sub fit⟩⟩,⟨⟨bLRLRLL h sub fit,bLRLRLR h sub fit⟩,⟨bLRLRRL h sub fit,bLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h sub fit,bLRRLLR h sub fit⟩,⟨bLRRLRL h sub fit,bLRRLRR h sub fit⟩⟩,⟨⟨bLRRRLL h sub fit,bLRRRLR h sub fit⟩,⟨bLRRRRL h sub fit,bLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h sub fit,bRLLLLR h sub fit⟩,⟨bRLLLRL h sub fit,bRLLLRR h sub fit⟩⟩,⟨⟨bRLLRLL h sub fit,bRLLRLR h sub fit⟩,⟨bRLLRRL h sub fit,bRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h sub fit,bRLRLLR h sub fit⟩,⟨bRLRLRL h sub fit,bRLRLRR h sub fit⟩⟩,⟨⟨bRLRRLL h sub fit,bRLRRLR h sub fit⟩,⟨bRLRRRL h sub fit,bRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h sub fit,bRRLLLR h sub fit⟩,⟨bRRLLRL h sub fit,bRRLLRR h sub fit⟩⟩,⟨⟨bRRLRLL h sub fit,bRRLRLR h sub fit⟩,⟨bRRLRRL h sub fit,bRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h sub fit,bRRRLLR h sub fit⟩,⟨bRRRLRL h sub fit,bRRRLRR h sub fit⟩⟩,⟨⟨bRRRRLL h sub fit,bRRRRLR h sub fit⟩,⟨bRRRRRL h sub fit,bRRRRRR h sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [290167876593017188353740800,256322381096642822933975041,31584537099585700466691,43893531317140859200334999466348549,200727545178449032575217684647669960722,233962301555048275485408928098232340501,43974660955555465882030788471492631,204715715923834479875035254791665913882,43567507215594198805125342282715168,42512821916204311943080085215842337,180786690887057399296261342489443831843,180786690887057399296261375476134842405,4536095224758256227553485590566,32886730854116157514563312765433374896712696565802,334986226631124635566015799560618381361,43567269502090665129625028923592762,196739373710084838569004015051107209288,180786691055418453712106339124923076681,3169205089899514502266808701002,334986226631124635566015735788138664011,145237708876,143085244493,159522937652551518301818529339929432146,120540926036,337644439194149424428049649083057311831,41216362200273177183272971102195802,233962301564954213651349202958898171995,337644682622678749505226878858565652573,147387617374,258740232771900878839222367,42269670743487100654289191162679393,2951377208353343733151826251874,146314006629,139865002086,146311647337,290167876863336524384538730,142011240557,42918648374063510722972253082226799,26854801702185222375792807223038065,304677643984648196863725683,28337441763843861024885,233962301564917945434128989302559871094,37930991825220477128824,2341300881777161219535163002824500014649465,212692057929625910616795628322530791556,2206991148294064896001969964121238533673771585601999573128,3169281252668872079474821173390,25962752021863400093065534578921624,36348613611995264012430942070116507,200727545010068634460472869235045372071,1644360053834124851057981014944967000494248,196739374185455023761037313553412001962,24016036828635119678110564402598060,209004190203027195483829063202642501465242642108880671530757198155,43162096766047774152942870219264351,751328401830199965595201289394025873053751355124289908,43242750948432238402841872903016832,144701559204,289792231345834419250932274953537065392,13484440880157950926646253783704551039499828761166593912116942161634120716778597688507855188660657,14485684803246970367954550242767496381370223289439365055467670903279994584693609709687992596337074,1670494343844669957439010875240523447359082201315008354361707074970098643335368888665391796659,1572716616980614603585673038680246944437369455735802399523814979247448798400758663113176551860,15553678321207425409181012652287124748775781256362534027856886530433205868932009194373372859158965,297767842154862020708585894520412967353,212690516010896621932307325074059301308,25962722349988821341376621411570111,265862395022569459364472591800288678339,32454242362093741088905258800255430,2911758290802637286683556647367,4605902983521010932999106294884057460125657362514631715948569304252009313633387088125762748332878506589721033,40242836246231324739646833957540298,233962301564954213651421275946368668108,148459852237,37321971159045143031472553543995855,4437082994599965164110731022800,562244015942280597996932139501937261162618380016990634795051711464177129433271109160002236825978335957458,289791500822561956476607493682885169619,2341300881777161219535163002771723456516564,34887794776707811614253449079099862,32453915510862602248077773164220888,42594189297145527381072347183256026,24015016763624158979734246875468253,212692057483966287548203083734434746847,1644360048722908113336188652890461175058912,329669314529129430118844100839923421666,2177964678688214697677821434996383518560739,2269382920887008845089481464116254275516971646369552597241375012926647202919819816627898454500,329669314529127012267078770800868200933,44542568424457712653901311507501543,41945152189828673927506035142103528,27099339509208760423651869536489962,334986226591504507170974256626002563563,24016036850396227171037260188619245,311559843047484854299952173408585359590192016566341845575444529372843583697395457897517367540971950684918858923676142,204715715923870748239973569215937516016,180789044280397931634780901772284400114,3268289863133308068728265839091,329668097554835392831448998308226798069,291121134486348403863161126539186868726,200727545010068633427437175704557556216,2236790345265657067709186333101704224940148152070897617231196765736977102123606429328964096506,305741993383089884747231710163694391804,24502874186638529578146048844829181,92408746237791256890575978594798821649819412615826650599789055]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 23016109042921652322879601005697122288165888268851231351566694781582410990580767818190031033093535759329336010727453196642244025670415965785659358356474580228910591829395888068212627622169583467391071411736442613541354295116464109887564909335690279790681120095855077381592093047795027859328403936580100448791898851549786608745051913790956246125672259111198957046657209822496000490580244787083130338351345698464825641297109608996313887432195361606140722463697490105731653090513300807462215897247324760104627091173143524253028587679507349631723532912428882861761914576382917117071902513058382619003890818148258030882165890021401731994577288216517523529365153499181437021052422291868152234312989989778700986499133745828739158817766768260231866184563611126844687613561799080831965565764391168748328930473607992752643186103953685731723448102884392816866421419062397781182909537894270720535450141456204785986517563395287119911094485504906030169635070963185909779442504299695573610732179014484567757956138118554750790075822785918192666255618621229749969809882198324508158231541172439666233860582068913522110049345411687544891967669112289473146943959654913532980512571488836524020918637414331934465181817041507894178950322419870362139317772679877372318766794286148852190071110089953739396182975553308334982668136600358333371488979711976738547056681586740453863836961863682643081193775217869604927801803815980592298428647907241528485836777680533020400919804555503504988241887200138047361730214621965025902272214709132224216809141341861388159892898624748197707437536669169307148673798342768899113499363522267669095020975439780146187467705967044861214714924759599361054447342917716223575252356155749859457064812624783373509535800595595997198698776345389427916662980637143741252079298044761652088440178209951202456999869878586488558297334800271496966760207140850632943228463272919169498393246326272740155455752125558945337069099763970171754050493414074892759768872584508208679924460010202191142446478866914572143379688362597219629068103735362088260563118330309507707134532460420212809020261579948003188467023286965415277931558811934177099483567852340446039141699077009714104906795057807008452432258523593045058574894843138995492445959842779872598566010844095157342365256398834145271543933417846750686955185043159856050539306434377246000218176508533354941418802930661804584741819069763587000955846563220020580799070176029643992192122819732659919645923295519092290583582012283006233603961940671954066729487561873184168785453270731331094730778737152724303687313768903123811271974160624608087810870187613335207586977475494508740787580102925699116284266789457255157041757586621160847213816905818882345504519602789512104824655181804474508023688257671289537072163532839119666674337886878008073634584968488984402022419503236507451821712049042460409765251697413439351196749078788650660948623918403072591115349030754911132521834786353803362751094043127746338866595649611203117630864765038103299500768256353673687861974427497119727081608579603522367371899056192970950913775114981938451147211212311916121532951633849554562617882851450079721647130021465704516611441624652797136696493600105047359719627837817449505750271850252866306545277790881651179162404876779825963888129752436510191986307108173450000266265423098281451510879758797386658361433069975766722278655402579126956076939530994830)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [11280364530980378038400388012060403033425221266563219853824,200727545010068635050768679594824765953,233962301564954213651421278145392120322,2373977959347879584934389398718513078211077,233962302485982816232872466982355046918,24503042583960572545713160042517000,4476666848432088471460024291849,200727545178486508832921899181491556875,904031575804392245143645056591249485087655456158093841,2177945402285968896952347396363626518450706,110356576607101797108096338200095887757124739273237,380176407275923842260080016913644009504578146004177437,289791419692923541869961864077247124003,2220494057454981200731491211111055550842978667604811142033464996295781594271469799334909088293,32453915510862602248077773164024359,25962752096817538833002882751959594,42837340469862738669863241236419121,5189572799381311270169442849331,43486615319706200879726026239840820,2232716273312988117249101885241511819809287477966806759537281838991907882070049819572009472569,2249012561123664005939249450748786845097699225116134249542370962586742932468156513221476651578,45110475893359959425771834543510079,45434994447018386152554990564086336,138791064129,138792374850,138790015556,138790277701,138790801990,138791981639,138792112712,138793423433,138793685578,41944676733798531495709248820712011,41944914447302065171209562179834444,139867361869,139863953999,139866051152,42269195287456958222492404841288273,42269433000960491897992718200410706,145238495827,145237447252,145239020117,145237840471,145237971544,145238626905,145238757978,145238889051,145240068700,2204197769644305290328891202087154174363324657772242637221018518547307001327393042030029738589,2204197769644305312041343645603780525554566920455483652028375872700946543873363105685441909342,146312368736,146312434273,2220494057454981179019038767594429199651736404921570127226107642142142051725499735679496917602,44218049870799285927118155486925411,140937761381,140938351206,140938875495,140939399784,42593713841115384949275560861864553,142011306602,142012093035,142013141612,42918232394773811676058716882440813,143087669870,143086883439,143085048432,143084982898,143085179507,143087276660,43242988661935772078342186262139509,144159773302,144158790263,144160100986,144160363131,147384472188,147385389693,147386438270,147385913983,147387486848,148457951874,148461097603,148459917957,148460049030,2253086633076332956399333898608979250228559899220225107236285889331812152521713122978431275655,44867086978116139380684467528077960,149531955849,149531693706,150607008397,150606615182,150605435535,2285679208697684733779629029623529300805383393518880087246464136521482253317926510277365633681,2285679208697684755492081473140155651996625656202121102053821490675121795863896573932777804434,41864200768830801872999792976761491,42269848960903835281478738002481812,42594367514562262008261894023058069,43243404621879115461828206064210582,43567923175537542188611362084786839,159518069715737120298897820064782914200,127616597381139409817474135336864092825,167493437809288859307717168816780907162,41945350216704183943947613135671963,43567942984996317577863393238553244,43162037289307330768059620097659549,8762595218031459531729805416698526,8762595218031459531729811590746783,167492788613715547790515867301322298016,44542112777886345611356556604084897,45191149885203199064922868645237410,43893095480028267547037878207058595,45515688248320401180953658309939876,44461220852975272587126889360790181,159525209876696388606557190382930498214,44461379309302662587322272380752551,44867027501375695995801217406472872,45435014256477161523720047385776809,37192095212952838640298,25963197756440607443559670334100139,1646049912128656118975372776331121953063943940572093983412712666215102626559887413147931546284,14485684803246970390221007815405673288676807699008158430762693957496003298170282309233060227617453,37159692081219635016118158491751086,15553678321207425431418522202615990705567063642089507501979402342369260673025310250843618894189231,5031294213900534324130001359536,2931508511770125558515583161009,2931520601028285667213412930226,37322020676646271670718814619046579,32291636424574613711617968346075828,3169281252668908119266956415669,3169281252668872081673844429494,2733434475017242671953838478007,4437086614293784211702045217464,4437010451524426632295009489593,4437086614293820249297304687290,3763492480381300689683561190075,2674044787859293618926168249021,216680227991626147812073671582868935358,3307889435804919377075756274367,3307908778618033211142551573184,3307908780684086572792720855745,4952064842608042356492755145410,2931567749578026538715247284931,2931509719957967308410813944516,3248480404358026903089242706629,3248480404358026903088705835718,2753243933792595895187973280455,3446574989898129970780940669640,4714380351965818014969986159305,5031297842006212819711761978058,3882421773157893877671758271179,3704061686203565761924177793740,215350837716757361802056450171237143245,280485769175771770241808299742280749776,280485769175762097949789580204547707601,4971874301383395579727426818770,3090043418600422826864724939475,2733473164185317266431576445652,4437086614293820240499064181461,4437086614293820249297305211606,4437086614293820249295157203671,3169281252668908119269104423640,3307908780684086572791647113945,3307908780684086572792722690778,2674006099871630507778622296795,2931567749577900431328611144412,2931567749578026538715785073373,2931567749578026538715784155870,2931567748397308810611199840991,3248480404358026903089244672736,3248461060364195340917863092961,3248480403177309174984658391778,3248480404357900795702069695203,4496476307207549783285583385316,41216362206317068411627154429088485,24014927634359034497631122274652902,28559851265248772635984480359682791,36348613611995264012428742509990632,36348613544294680262278551577203433,3307929330356966659838521578218,41216391921713714539212265485669099,2931530272877618485211369181932,25962752096817538851015082238055150,562244016075816469310838751290105156452577210097071043067499849841765681264050808403577283258606194823919,562244015942231709132771611001282170064500110819529536432932351900813608505436989008656453384772069561072,168823957093254055133703095283208956804547094123249,4549711394572603867728902718383357571207631605,26611551472501989533895802172478198,35374939035030261663501614721929976,354244615838900883189965544579389297402,3307948677597569300769808782076,28559851372847745428279746837877501,285803330275256584802972368094839116545,108163253709872121097190598311940256327146248868612,36347989610424589072672802137445125,350926495589385187084096343632295301895,354247131342993247830427383323773178634,265862395022569459069324686621476655884,265862395022569459364706811967606887181,305740289611161948329642283204863234831,305740289611161949215212099532488086289,372203474579307724337596985681841820435,21987023397308821474045466914394900,3479275619725248328983523385117586881175982870,12163171762660447947238513916862617852124649401321390510872,3114405128403832712753000328021233302698056496500839650074,212690516020836410021178806148493480731,212690516020761455292052988652118086428,351586728002396426389944414199244493598,25962752094399687247816819930993439,233962301564954213651421260552936100640,2232717268081063032549112659793320277652419852270445447715824619163565335114236214745113072418,2880193821469335973430541766318724724396839,25962752021863695313050305719440169,200727544564406592507241439458740343596,30994037667163149499325408216027949,204715715923870747649659740058528387890,334986226631124635566015755579347964725,60668581112232381681842144953609831217031139583101666813416247,233962301564917944991317059540984763193,41216391921715633288841700593537851,37159860451945310204367207345001278,11280538137644487117459915507465246349910508161107757503295,221990000596289842672208628019462869824,233962301564951795799655930503409701698,27098388731365070240011506680107843,233962301564954213651331188558778078020,212690516010896621932289288684243522373,372204042546194121397460360335843201863,233962301564917945138891016524679582537,32453905642403350847595833979310922,233962301564954217783582020451196474189,40891843652660117640549271938536271,4728248039213607473803321072649480717419746128,265862476172013705378482625205320029009,180786690887019922300633359198328099668,24014927634359181999515117696553814,5031294214637899650934769095512,196210475538831934647383962920441103879534943507294,1644360053834124851057981014944960557257567,269408099156990343750078204944663368059641247310123872,27098388731364037204309181976843105,4575714142308980684023291908963,568963797815889598655968386444191936203365095209123055188360284208434626760678693183386559201825688687461,353595011675925481313622101479824364390,25962752096817538850999688806536039,41216391921715633288755936536466280,2931567749430452586125570872170,2373973971095984761285114265297955621311339,24015403004543931401038843735184236,285803329839493228493781202322612228973,3248592836820578435619356939119,36348613616830967308897256181633905,36348613544294680244259755021210482,41216391921714895419063365491626867,233962301564917944548577176378059789172,2901980534962489597410538748409165874566005,36348613544294532688325962169226103,329669314529129426429441249515931177849,36348613611995264138558121526694778,1742442458414731581779862038066639269794688,233962301257902770029004739477326795649,108163253709872121097190618865302575331717933470594,2931567749430542671314674815875,2931530272730134617810258924422,334986226591506925170187438473491518343,27098388734991847698855393933857673,334986226591506925170187436274468262794,40242836246231619401088478442165133,2931567750906282192812317610894,265862475864986437616253205729169937296,13471261792859106092296916727057369904702591889,36348613611995263976402144514282387,3248480403915305045320213468053,1742442458415276322546730454003616658527130,334986226591469448026535107444248155035,1742442458415276285070030045950112242635680,233962301564917945138872986736766784417,348928272010818129802198241841128772515,200727545010089187232423986059018802084,112498021908509621564995761278184942437810991697582365762917286,25962128096456822748526503732974503,334986226591504507318584238012697940904,110356576607101798487359663146360226311469650940842,200727545178486508242608070025156170669,329669314529127008725411999445253886894,1484762178059136712309389044516303180361157172960596914,334986226591506929154738201590283113395,334986226591503298392206174830169166772,30830520495764334128664042811560885,200732819238771281090624943554426344377,334985983202585639082281626363433325498,329669071219445975590504187168913101756,334985658654310537019091836544430642109,329669071219445975590522201567422583743,27098557110553226165562958680626112,41945340308347576014570147870249921,36348613544294680208219958858781634,4605902978599162711757782846678543486558756604500639360961711731239080404760237092352619199459703047299830724,36348613544293647046401456796636103,265862476172014912385984982352971142089,22150193853620193253043289729536973,2814859607345103689718300023759741516878798,5358087406120805716087221326799,397739251164516792961962962,2814859607507293618933214021940750292456406,271182714529760371142857923549102609368,271182714529760371142984030935738749914,4446986516095056019600655913949,311059148814575586827084950650304992223,26611551472501694385977413647635425,1030085803425866628615685379044,11683460271360928952060639893885927,24015403025094932410672598896251881,26530045435023261973509337843340266,7405832655303098032840251780702353120066325889985880003563,233962301535207383458027994200604152812,52093929536524157817840,2204272368251368858570873197265503582641273169923806301905010989134049579742910352723748885489,138253991962742876746046859520825103347,2236790345265657067709186333101704224940169105620095037838320358197839112655985720048892548085,562244016276065253928788366401520786919188359260342135091870359642919250294797115113400212665747576755190,2204197769644305290328891202087154174363345611321440057828142111008169011859772332749958190072,19148843016445345784024781799429115,353588683574009687255113186076496532477,86177518590,1916619171904739492077606825798269928510463]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 8076406207891068130221707077129012971768449363070299091478027232643898014706000649186999890711625438501602121376361137387867423510995819375924172678970534095142260765186784293323812825489144013822044919396953787789657211525368282738627834467670642348286690486266411033189842038340251908111335558610046145728721058189865495322313170896357029204900180550230355663189177658660357242655441297351301385182816783564483017999554009662499005848544352322882147009820280101360961865693211015972090304926872146040292490111452251065250232253069346711973079120954113844862646044912813135680607543492220433234018590483870824699798507506115062891138113062654789135120703483705758487632139123192409198184692895135858938260050498467569279868794546017557576991873039567743465445206170908869857770628844963999422565895210182682649844393007563718423920497290090577494497197948578134693041293668725789447252530028701879864570004522974186258842404712652287383401828386925155185347318076277399551137006086669589441134145107596071794861853056319601904570263309536921571002511561471650210995637391129699774751213254408610696727245471671715357460244711775808181384549963229314037256129060262969779520976043170974569200191945229931516612433384402392264622832166259943050000899645637390425649410846304813793121847153851243282023817850656529761927132007865011140382495490052680280663870697694991377396418299934397683174619747677728763035762129731334001496430732222004690315872869698196828168606499307340827440474468138160123677715969965593480130909408209429823339359372191261180040703141819265711583198023410000807714180835639559445737506077709230213591182393499057969550263429608183204314376449550029170871072967763294825528697731548579012814924345637035199290483677614808399834457396332026495424512179126159363450471771960589489857023998796614392469493902179059235572326659676113068755755711992080760249392218317104077637338237926885674031469534678583989016308402810142818223620949065041924563023919180516947456076129899073170276910801236468080868876525225558641736357839312499521994219549862822582825303349679392607311462451060071178585045596014687219659620461929247025420504077486883670018037349655915720571487374174122978898923571504572332085492897081997040854182519039827876396141655520901459201000280194642614320154462640007595663595113613944103198226857157658710013389420855367734066778216395823066590036799242455523997373177816779999610086031991030116179004948929532172385876763916180744871740417797918627512208643552837015171085182173421766857909631981333746236217802406231249865899697787269607710577510854521538929694711353523073041306976148282357319489781850240652969639424204269353180838666106697693243440533742623241233878935325150798708867442703806214344308401951885367262483922431495833028514405083199764822274158822862849847846044903670856884214815209445204806769801864252002471010845636620703618245007253600492394054042258633452644077814400333186762564813615763846376969679271250240521647835506836636119986880600899317401664689961848360277984470016477744887654659421169726424725349012958480696382615586330257929905895093474625615110615348924924649160995201196800818489817102563094013095224361903214735019347924283546246552954327837253656871133750324723377696484586791429349681156086618202412084249155422958672561167998977953401612607057125042459784915500332324132470841553139328975154910112014250324856345383894368475677733783674793810464085321285599480110721825492027999837889973131355514615967317294057397893295798452415519785230257267125153540641139352480303724539871042238546545735158543937326049331923776138327479191665247610611740836695380439262297946638715057906045773783082205325637291397864811512456854770269292467273055072707228501325600407888722825831619015622000033561717309072371188888110825764870593562512699961772739233952140075747749922546880805805945096291998710888424294426097416161516700612191772165004918093615961023491171125889737008606818096566803099822872413287056695963542281755446512509522390287893930547909474589771193359689483988808490348902919982908470323993591736336381576583141292644679905020891080570780615957685616935804030218385183973011688204883338198586720673072196039078691176916135787635820793650658455661159408807630102758502888397454089461455911407893596907005391711196837072131589608)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [233962301257902770029004739477327877120,37731557200684340500814792362378815470367191198159684700717921800029934471404544931225211656144092061695519003650,1306833179225746435240682722673477965353987,37321971153000070040366024809944069,334986226591506924726925142144591860742,271182714559505990934601981783142306824,7131445678415403554862624919156131485453484871274688430202735602799629,354245183993966258135752028319805182991,289791500535351403848500148974770361361,2814898825899734948486219871193763530478610,196739779833637423912077283177338770451,218001829662727834747198721987784578068,334986226591504507170451836862151267349,26449272401930184010181749831210006,28559851264039846780347651235779608,7405832655303098032840251780702353120066379933179797804058,2253086633076332956399333898608979250228580852769422527843409481792674163054092413698359727183,233962301555014424824607958932323341392,289791500574969112473386972039515608156,289791500574969112473386983034631885917,12359444931795062369231551683891425975735448172709901112436,343615741612568149783125404800753407094,159521477319078196647846131822777865337,289791500535351403996074101564446774395,8544970859591817784504820013009701534300170135454060447037453973063781116923058833462726397891708,79197344893,66088858179353675268031404005543874539000007140844163016266883,128983942544662694295178733459481759675131256476808,180791640716103037802978328794078909578,26611551483382321910427464744834187,30173936541778899948854266919776116375966014355745093854766725994786765332410799527054,233962301564917944400877120798183134351,3971604240612295381216374363281,101247788698510399139044794251192142749042329349397871990674585,615378959296248039395660956,233962301555048275485372888305828664479,329669314608361218967827416766899295393,337644682622696886934710375181049500834,362234832558000212017263669949102101668,285803329829580036330057194135986017446,334986226591504509679803576414528869543,334986226631124635565997741180838483114,36348583901434321181318742463747244,25962752096817538851017280993006766,200727545634048443732645679314963469488,181245383063859461870383145730450198027520330601651,334986226591506925170187458264700818612,25962752096817538850997489246409910,24015403000916416018380011912565943,3169205089899388377286107468985,163138535295227924072664269394678732547133601201595165736556630141936761135245867232629950,904032306555553959089378864902298272805533182161327298,2700646372324623240917706738804126041773253,24016086405474498940258565040116935,372203474579310141894088338353777874121,24015403015424706445376282910921930,562244015942256153564851875251609715586598475797988055599260113118219574268473744180870478421543240373452,4437078158896686718790319641809,271180037271499730046202059479529034962,291121134486348403863161152928271242452,305742967166545125882749791263095395546,25962752021862366931282223063635165,212690516020836410021160769758677701854,1377018814961397298710094143134070100016189727008232671,265862475865004573717246933364547753184,27098388727737259745465289083917538,196739779833647096794409754901029819620,13046170502201543743410023302569245081415803335084165371111,353584951580955029456525739244800513259,24015095995414188626730668753360109,353584951561122601090581810463697343727,329669314529129430709572300759698511091,1898642373194265799733706323561522302925666948497254333737720012496247640454939973351957107956,350936555684355638941192705867319153910,329669314647975301553575556216891380983,24989711416483701102559725712348409,22554663466326436531393935880426746,27098557110553226165562959485932795,40891843652658051298895665718629630,3169280052597579692217973642497,36348613611995264102518327780742402,24015403004542750683297541253534980,41216391921714895004714603023602949,24014927634358739277657348667315462,24014927634359919941346655232824583,180789044280397931634582743388680099081,24502874167286566609022247913329931,289791906767859638938543304787067802893,24014897915335315691232747059418383,329669314529122172874523561740882941200,212690516020836410021178788556307436817,35537247862103076625400500556862739,181245382982185712283525437601411127642498677511444,25962752096817538760938691644265750,36348583891762914624417102766183706,180786690887050145888953636101090940188,37321971167507476194809173950993694,271182714549567412066571908728794912032,3049095516376232303599166139747339716334882,36348583901434320983125169118156068,18290411710979998656510977011791642503041366062735675569784230475120700283280080266366019001685286,11280538133259982205459231384879482356524236259778277807399,334986226631124637632033121417578681641,351586159847331051444157930458828608811,4642603442780447815357926091679690814508148534331269948701569655450887085200925532669971090877565024238605612,305742966938749651101484358611524523311,227315350279731086245170045999448266033,354245183993957793293813470082250151219,1481004573125988010289669883196221929264436,359053624936848659371365687,233962301564917944991317048532981880122,2703702151933648721566110946619,40242836246227044608562604036068668,24015403004542750683273349849847101,162184233775764140360870569237741704511,25962752021862366931282220647486785,196739779833645886687998519554443842887,337644682622688420911333418336500749640,2931567749135250637747737105737,233962301564954213651295159763369727306,36347989616469513300632327317919053,26367786158194048610117759833052494,233962301555048275485498989095393695055,265862475865002155865823887885035115856,334985658654325046490164494525854913873,181245383063859461870531700954049100557894309811538,1916619174420104918230672060990983731189075,334986226591490000208748862462601467220,1601235120649297408793431278317978238692090013247125507032720945538410136597445376999744116053,42188422254363880259164816829158742,180786690887019922300471196623978009943,24015403025095965428340726094665049,271179956122054274515806374113321948507,36348613544294975410161736666748253,28559851261621995177147189905331551,26286993318060046896767398479762784,289791500822568000662839593871653606754,68633302727323206681246534546054952400451673684024601615348187487892286194511351197345758469820814691,40891873363221060201375107441268068,297767842749079284046912370052380005733,233962301564954213651349202946281674086,112497825749077833014131803464053098886557636612058702289573224,329669314529122176121204561909292471657,40891873363221060489669272447751531,28559851264043978941089957041673580,24015403025095670316473141196264814,15700944332683322592430070646919886071205762415,11196329910209101139667271866268579536608564593,16949922198680068328986296004262221413019948405,334986226631124635566015729183552705910,116933333969600480352173641170382078465030152787319,227315350190566762419493051415436924281,289792230989302851790598324310127547770,24015403025097441311990608369849772,25962742190879372838667234101859757,119857585710319015125355296985217002404918193132974,27720770210704966427497791162425922234329556020380924512464487357368014259,6794624082069071378408971651600285636096213562630155426063444928632248,1595459957349382108992000183049648198050710214917854649,38133366589275865827034436898887098,149835052736348148994063807696786569588321421806646070577910346135273088174441811868698242277728097724,14274088619335996136739944808491782799710492095,301058983525672054853866953,334986226631124636893911086512998192608,27720770210704966427497791162425922234329556020380924512464465366060930529,40242806545342525758679089252144612,11330134409979579312911251796208659748551071208,30830530399281401352353118770599402,3169277630613869768457377846765,2091607114002450134901402458416874363833369603534752480122043203773439359485349139869931944994442103366074556654603248880541775319983168440677500503736653049798651430864482191168280063]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 2418492156787887240745493307112314336829291093447473212722701432882694553256103970070291766016192366582313593132480446792518045672928900356089602002579775320969661040580071355327528269010569991155391683635929144549575339679005416669940353537123588445808277098457506620045309768686245106971791258416529313127550150809197706304711874342557944862764804594258818673419272099710050094454647473391025738749852639897083010061177724016129210045365225168535479488447577942259729717477440414872876093842288807474243927412328040675641962118625335596891506596818848541938009595998145738479704659337892180948578239707261329935925133400928869278707294541964956476246145756465938399459733940772308764538989082109919805272289491595054232589731098038889475765066105522305442476282522449399803029212094753303864001710392157317071375951168914518528600335218660333657992752104845535923586215695172674280074279100958466891506879142923572343188231699775402413573079343668539615650271336302813112475451042609120695473778502487175871899793102664152142470161210715491251630071798733152569315586377617630906432634058964969994607631901817907892688358398903402797876133491470398324650093493865342724874162337799301458916054416251399297704495180681884955191732054579807488082096397095424665432516035145540375527936804420575727189203084137824051967567312168905734790436253339165020216325825725467299261811238622175780763566301534645963824594904398784320506780801419394795851835206841711027897866611656703088771453464035784919675974539729744635806289090151597816947161873679555265573823865345311313770337025922563670370598034119316982743117850432090213485369832946779546137356523901586702513069856826471320589142520570977423941829305817188365175737459667907108407591233567779649054474319953255481581992272983862290065615653410231816637211683012498480114246060978608223681298987535860412421451973205064913293909938975792634722068120567546824806253418847600122174059869935893383111885702612461223049373169360951160542534761428430690165731874565866222361527323243063428534131749721486820281680244862934584760505799615523287321611776589516645773915168813077757051941427649537743688554087467653789835089952797959733621774079467114515308150703622918310125106008132072452611626951099177172419132062022813219858511149607210528762683856126564607404205944255536979300348750413529614413227124875896851405115596045922151631489430255312044625507375704308250749264128080437244059940504698462802159203549708456615471066997342448431686546003360379044531088002845000339807738527725021830278946655829075513090295143656521965706395896456467789744585688557005687539364795799247244130136122119862969539117772659379106071154893244355162631915185247737728036221561651139008434608012409125337909799820314176908896461232773008360164239749473053315582344600542131480718189735430412293157002478180377762035274001939129788099320946529009690392704452053500045036470028361554561223653263804935225920535693487391358429287148575691310293031351982873522296553565979155169827662083834117056729580277674397890959596264879041600582981725358788827911931928485588721150301028431609782865104709617225090024967654400368248002313164434660061742404719744557417225891548237261060194711934140253522048210130914369385505385219032272033273924604761895360103700145166174307319200941332087617769942167049438996760188636085276954563102320025536161459788540070097024031834504255367954917784346118145477519090848038935963532566054616655226753086754803205)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [40242766921589419978316412020594300,271182714549567412066698020513477564030,181244044981035924937849545678570439377933604230904,34888101777375073651259213396514557,8478221264718500135191603372960895196491109451598247764532509825682100763432518170114732918413250,265862475835275876673440246468148991940,33103002145452433817909320525551558,271180036974392908297564157524103141319,289792231296310772607553017854593472456,33103021987555305858152680596969418,351586728002387962581041538487933835212,133425567693,108524213413721979672592350405842613943800015460310,18056788128926149094017843016825756043706705258097045934084512259062360737448981303948653014325208,218001829662727834746766376423557011417,366891024845137609633497809666715424734,10128663332046335573135819619488924623342362747555440235769968967020453506303344001460325492119907873114593249,36348613616838051020773140957501413,850780496270947030184693008998123726528879874283497432058440030183,18457473106467306756787382834076514750045602429220585180560300918417882600354798883510824827623408,200727545010051708318298544116743772145,5397724465529006885500142131186,233962301564917945434110974904051734515,33573947996896652979113634035965007502901832026603977721324598180804344104140890478582,38182550829014213367044549149350682778855258246481954054892893863241578217856290475701702280272661397287901173757,18423910900725055536660665868319399723535432536204298307557842052915040438451208010818039691122687]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 49976459371231722915070428795888137219561546660349162893624556239848507405768905026202929693188037382637618117448092887161913572076072827540708931183274091014875490234196012200490915883655445433802088395192864405410546839790573344238171546116726565844120671024736120948794851364957554869827049475371404680479425088301639151178707937005617505733301584126320530612835462710269140900583256499406431100073231751632844347655879223112226349507343860337509762660737360152781656087371005357164336048330207821895227794276138976871119119545211213980703349894873736221266511273300434629330538893657517389401652435897515895451373879853065959841769848554046629602191252288247748806068995806217703745787041430618576951273345138613535379496311489385508858597635076540383537579272631028523249461381690767040884940337538516764453788229217355027317809378157855561291924249760091112916460112433545157712479691237168651258067548939715828910160628816286578397865813506723770618106163158118351852050789882885221428705802062446000631439198637967677226688402183846858958013679007960239648988541249459801169578562312998522330519843003960443816962409138638120483371373098853353672445057743194844932580749430354298570447112979022025853398544816552181743728253869201076152611558663195011228792059512087419683578998622322859697411612982568863359201955450844963532555545243575376543213420178075127619063256924234998033380723228088142061078881901511391441469266082695474278994151569721869545539840529147356777279269271819430750403300959187493757693909462617910977285095771504561013257520580491656757000949053370569269193778907089438386822261008797647946473436042728148556270414181168294507639934117911839137306164628867731448405432828415472933457583157073602515083612433016216676248364543535822064015365304239247024827693525196494494379809692122720379534941635047840740141744945855998274330772379727760140547684860132034915768483473073469123967131930133353156437946518087115415303626759382333107999913317172021701112556503031773321863078371803813833704191459957795187269690990669420796817982777992915502082038802300112567300613022301811151721542762093864663724233424477402098554247049554414284522399198509896582882819563921668917643060852171042389504912415867954403322172052645501924652849434240466981026544906843134374377055902535982385555490325510651715659412438220372085635713765391005978717659496374392670797881864784737879252577150956797313167083080205822890848950711637447475672038364957262580020240179798024863001655996148428839838957414062832441761547611916746393942008601594456757399568249559024007459895185605288192109289778609754159494195988615507069659981747367888937184676683960578846659523189163135786101983342688424810669532266393301616810070877428488844577725035544089760748533965799189183639492028311947404726159727639464015335197076118606811674432680322468546841)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [233962301564954213651421278147269629952,199140794345482287699605245233434311203093951682565,23059329904700641910780984190823566856069158919,36348583901441404893166032957249620,200732819238884918937041060379077351522,566442021587299191989803014211559659315537863492923600677037222757022746869342052419380431165560845979760664961456279,566442021623999652889410941780635205354311853981303844901285896890357490021881048228427914222288975882689607536580896,877146333777121417525396601715293208506673229153810952042366376396,665273642082166178446395099418769211213642759964350833272394229123946613000907475208737737439981896571343,367552069099320913967103495404497476049,44867631694705819732042758803790291,4536115777825355249546074102228,3683341863010119588104667279182602708260695037911818911420032079205713497772300757,37159692092101738334143883918809558,484814970777868088527395287,1426203646406363384273394833880,21905774902143333542426947486849497,23853123972658047252902510973786586,34238985495089327422095739714640347,21905457970150020451226353882208732,36835133924361464179374987161999837,36672854840491326993900825301064158,26773830558788059699021958279698911,71783180026113715598324720848911571424,71786344200857757136093960369428601313,4437086614293694133112160033250,24016086405474351366305971874011619,3169281252668745956693143198180,2931508511770089520916028692965,4437082994599965161911707769318,36672854840491326993900826643241447,5159836853209985630387390552552,25962752096817538851015081432750569,5199430377267353556949168986602,5110298694438806177156432042475,32453905642403350847595833983244780,5546266388730122256313482353133,5427395123654208079483262867950,5516497788721093635854842370543,5318275039185573230972252690928,5358043881839388128300522248689,5556114288125048972284382124530,5437269626206829298261298420211,5159816296010221388152397011444,5318272621038750063339484912117,5278658539781617894542712936950,22068687852418981315028874801879543,24502874092334789106400322591857144,68633302768074371817479048632998142934471235261272231825990985252224849245404859936852565758978595321,22150193853620045643061903034161658,305742966998171982208312261200453179899,13247584645229733836846057142770467518093040124,20445896999212123640973902074780157,15577564092362419610404890259659262,19472222495993072064118043697125887]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 19501390498039890359266550976765458384181613626281183973248962338458409784422900844758750708334569139339160997464118489161160429303936691424764165544270348641660622477759336818028166303017028412501237932347737187312910182517169034548296123951886310756260264181426627814495043445925836105124592524545282819278166806716984740604662446556768303197595575328699952184848609324829324147355709434550048432507551692796647728942208482594348743642708776046152465918163393992955679774146606319868841248594181576063062223238417281770506998072866301391798754640554900440020764411358416172000846008882005138840365342391160865060510674892610815274403875524976140049726180545191219763659950425525794536495671734049311003930130801361777876779676325452530485553313451576900986549990391154505648328325991852456482799435321399916769856157862775720165849801822385381822429179153585625157182859886585158273354950017882957456246710570929417192734495767178463972160082730871026564110857089825755576671771962215075772378587448408566658028520881393620808730487790925000471462380233784740548502515139239130953258010404833458236347195245761718318948911718087991572200992993948413174129141848162083193769015051901056113880076701126384029744113376240196098872112349141991238923828459239451911615564668252566526259864351053651580937320781781186156830697614153358589725903680751599729926448745793217693223240928487379045311285118556946651165507190960275447554678689858527203905576307395983739518890469624268446262050387843612334189854525282829345910342583798513712897064955745751102871241282912028105895357477391213645198987975482662663337759010401399290188868508531315197398659941088449257319473888168015201613552121439542734711901452969938481829627160365887289279369771907682277702943915012408176273359650720835365578535172185804684764873696478268940057025531052499209585784210729752748517259016785053460118696695821727795939502770528673675660418571861040193781188499544485981057025005841821870574881497438081814716269050982366041441051077135234228052577328674639925333796839897925648272941350978998095100711315147985519570280122335502739400966362826345944378799742260023214237849105755642812329123898520292549110109395851476982226478121399547166910048133291938524956903320628096271792911545981707551460990088627725855811368441761402258058884245036477437785036994295472730393202192923305258452533301418379927351658831672564591873751319248514683119332746074313653965478294321500819141567199612073825240403952478946114072393212411610710192666559864712625296148438541254275944307162797897564797146198374188729825111321789722256401255672808167404254045770378009663644519971935825891548331034980078787502876348774792558373970443499566500281315596787419772376970547409813130504203572557990995860543907561930820533307191980632102571170510571458144729523489071192227640899246248341982138337146810326342738772456794379488515493942930527132966585978739144691441746015797780631260660322538301796278456406006916404917689790543047096441432176629776664452400522)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [19473292221276414624823875779172864,265862475855098635551324661907005348353,180786690887050145741343654714395564546,35374988619123491063346348387080707,180786691055418458287313218163601283588,1742442458415038590910637794005344580049413,562244015942280604462619976401189390449066968322831953242396183952880998202876835243516549033170971171334,14274088619335996136739946431877354068587584009,13731926382360396385415947527518626607452636124319827106319,7405832655301804404521746210157450099587636540951109179920,48552154674371923909139,330041766593454182076881428,26773830569670458128924066040617493,8762981469831269181649889574099479,15745110173908939150254142969809128699843418648,4728297049179121278206568344148675895746468377,984800728847886252752229897879882612347094704056277530,110355506171332270396355566094703185279812358085148,13046170502201543743410023302569245081415803335084165143069,870531370080891587672577445133199646812255966464110723176371165726,19914371984280752450276400072592618719132519677929097379901242913801724576020815780383,135576197664,1053717844979177208324426795761812552790788022872185410,25962752096817538832985289760184900,3169280043742926342063968492211,2221506863867792269269239825649769678379700,2373971973440353332822661843203198518172342,135573314234,81210161386983176079882214282308991899373634020505508439484737729611457776666313902764129957282159297,388070205934956382462778054,374179864719714405113499479396003912833749541619604168,27098557094836157474879251874781900,26611551472500956498200064340237005,568964344695422245558207408334417306311002168768583977054916216346755624020487064171912693184556649519824,343615579244335682777777638743204764370,297767842154864438412470994213272984275,2901971893439123215611988925883110001842900,233962301564954213651421278147271203541,25962752021863399894898354881600216,271180036964461581656322210144965106405,2204197769644305290328891202087154174363324657772198013949890625794796518772037605062409886438,2703749302401941072917420940009,76360514105272758267020817682215853134344916771151904757750303245596282712508060263289062539155491366869074549482,568963797815901823856858718687731129856816369735853854843441444497158614207152891266538748838728572181227,81323424927687809218131734201090319933028660015803540202052002765207808260360742784808881910526022303180831595246,3416556889407343073848759729722585768566760993242183051873121805651481647081888498,69453588600573953107259871565562588272156766145250232530924239723068817513837013693517681642956757773,334986226631124635565961692585094028046,20561984040458467506681897055743414843471928084,291121134763639718960558638954847083286,364892720582675183632174754867801299735,329669071219445976476470443409854176024,568963797815901823857101478192322234108316228978369322758025305946306807125604478781597856135787000732445,1595389806653605229285549031908659011341420797146274591,568963797815958862357076434422883515015010494881318537339267578871278539297448144053716564403091402758944,568963797815901823857587308486826776034553856044492166507922026396468653504519819976635016975754050247457,568964344695422245558207408339845060494001365429063866977198462027377654551688965611262267434927577471778,568964344695422245558207408298230842820660805260724298118481368890785197971352459835367865655389830880035,568963797815901823857587264008190497750470288965287550045679422259135793815338158319990559936123127307044,69453588600580916422179081403691779438290267772047664423859601325766745035386386702746038369259723557,69453655358327911441848378886331123048416536317490665293128785955101074988985487822792673678562794278,568963797815958862357076434392124805680705088750735421859373376528583306063705728740046477700672369302311,69145754588293358096807349626718095832577136376410810500795461355523247203523052750143158356329041018135771192105,566442021587299191989803014217527902402872595522988985053906602248023216130192547304826233603105585988464541444447018,568963797815901823857465802743691876737117976605332726700139901856642954020485230332019193630026947992363,568963797815934417925360405764842368501610437019313245324969885297298181389262426801315601849489322777388,69453588600573953107259871565562588265573140977921149372028821030747074331303548027989579396727020333,69453588600573953107259871565783471128364767795657587722771945017636730677952775528924002428517456686,566442021587299191989803014217527538152455303198788187654799072838228220678910225028665998888278759943911065467853615,566442021587299191989803014217527902447336757790118404096557860491359372745848221416432210194257298247503183226182448,60127351070441838968971132445771969339930069486710690267053645312476112246761975195060846731615171581821726071601,69145754588293358564066737939871670905754757398517404762957935706680430243380143939462423578773232623853645175603,566442021587299191989803014214046639792468251295030728359530114610656179690266787394348962356005181768415449597451060,38014753283664960975526412076807983459456268658591275578381956966302230752870452591566486199350566584540797659678550628866869,312775659443631716306602978962854373146986678406631002145728173285290268771490732015266052781867482085954732148532567003768134454,60127351070441838501711737667841376082434246910069907608854696586185398569572355096687308905983870724539857083191,69145754588293358096807349626718051362082489366826038412310679776704011587123238857764348858708945354061240179512,9321347339728346045431934325856712102500101895436259793555760143178325018463710771934393864273182588005358393,60127351070441838501711737667841376082434246910069906604420327235983163332553986746976183648022667351812317748026,74556833401701907468538318853488564539898117511499647163148635384541807791042974650066898260217481958333750549307,610769579226742025982265908047778320962823440833557139475114179768149463910464606115221948441592765993340682060798780,38483182627598191907366881829982982824811592121424139959736682348059285244103910858498138665328299951345128020797,60127351070441838501711737667841376082434246910069906604420327235983163332553986746976183648022667351812317748030,4660951431708168126441988768894743437343879173492128920262312444182344612111032385297047316888582158651857727,38674336559377374348289406599278152006071519260561850139972544262752471613177122164165667539724350749947208076001346152667968,334955235183481624156906256048474765552642327578455596710018432327440602217443975448364478924867470143683753955924801,8238815992981032291951626863125895098270784516456591872632361553677868873685812103391023734571009755635096386,566442021623999652889410941783619205562691086711340206200541047334380477708367197809328467659987499475980318196996931,38015338324652965040742555905252798378912129818349130058179029060777748958603645577003018406964236400154047953417280256318276,625545331550394435723434607713428101936022467438058138967717105523210545353915945288064458521237940555840733126433605,566442021587299191989803014217527841694469713468955518820722014013057383554978826925466194483967781647705628781681478,610769579226742025982265883603346604948990405612208878562576247150528739919229598481536556189017168833300207860030279,568904646974573847487383135420534445138053714659452188086673602346503562347838798186336046726209510176617982840642376,74556833401701907468538313382750712843616488526851954423813369157304904400691365575244394396004282634684334185289,38015338324652965040749275686292012987296783238316392170418735335561810630511454650748561385066026682834171391775389333429066,671103600546472027397419214483533648056959680889384759953212111702348871477948810401872916715939420317237314496600907,492563259969059541006022554975453876103711137329448075253916273570717696397786194381955639556386183477294953664715596,9119519460974340289026980955888693067123816741983070275640965674687134304223625925115402453052952429960731469,2582562669242649709599590337261396382012704962467661391969662719227133230827801036311733482292835835118994775592279317326,492563259969059544833811516997256731788229234554915568296192255158250312883308544803515332753904208597673350038395727,4437010450491282843585693621074,5538028350021806774994508676175354083840748831671698767871822652096307263306754613825313999102095871099082734341619555155,610769278558242982470815523530958331862529023810092901591812490196881962505886348854504168400634787901035615759735636,24015403004543193477223899436587862,99752125782009489842670684273282452564096319593309,116933333969616434252208668891460359412122296523614,23853123972658047252902511779093343,886073739766463936135585282934099888884527057478982497,960911027232220818239393647272359377425656651473591141,2700641055169211539279876315016958179711846,1644360053834293268934271925358578165554023,343610791872621556206735088097146542953,5120677323338031513768032312172,2814859607345034342104000622520375800077171,850780496270947030184113091622970377538553910440664842034571484021,610769579226742025982265883603346604719256185252651403952159975875743828138682467496083144543522958208525056082025335,233962301564954213651421284744609405816,26773998929515800940641452321512313,354247699230681711719838945666519899002,348930787247542048228223717425398520699,2836646320513669412425570823782266377968508,42594090240179210680047847661017981,92605297782311273855288350991319352620087365046243123173366657,180786690887019922300471196623978011522,107066489577455947733575308234805715739897082639289666769099651,334986226591506929302600382357087984516,2510157358833558414312078522347233103420295,23853123972660556154227125569821576,3179077174009660196687355943817,334986226591504511303081021705903938443,24015403003334267657609265698478990,38133366582022162164337222778854287,9101171472046419716934094388933805650146518663998878020127158248205385567305024393340993236620079427777305490,2510089576725306581150047481940719255427992,567673334280936520832218437186662736648640382219391325929392056306272134925910888696775567360615460871919242833927157,60854139145446744790903131153304459084637990209422969366658814958843319082767879215925159759366224211141320383267954493557718514589503459340498419378847552655956991]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 507002142872912659696323977611357015998460605030098524014721463119954300720066731805390697505474943688520586846875921786904924339458294244109466094204630641305849924599666502627076492076663959251798517037749631333683165842303123998336014155052438493248369408714080960247084834714638150568071490096100565107526482282105501466742893301849803623364373553467361966730306669119493366215502708678132937242652129061309683204100400806710778030398155535518295084022205370035757817366060438756686746977444773597714809702603393287592946995262378898274371398274164793010798439730406777624844815203393972591272024079993980839370960162104977897735460614722469292887093134499611008263274224891307328261225892475941631446557959666087605089787727233602594076379703146672150041150656833559692460337738108830047360159706322105720338561601353042983159125924804859429395778921978177334365238114215679054478826073028594390861867746611535579071374407722232952832956825900456680055151371281866949637556517089302478454301550066338053795060240097128385045316483566746505261241394147996804726100570092594800089918465801230748149082225686421944599254323660122428333231212846694952636381195374179860364173398067965218364363559073495054506986339224417315838543228955062248754180974742573046771288189302874523493046686253474340362975334144334790252588351428181965447230263036852151566892182923361231974098599327236525987309168506428287663657446870535812569594657781892884024607866703107679677020371308783305264418286946307470923234567569573700893043409413743296276217325466705940356392665877119405083999086268678793557430759428737357902292644130882738616723740090517320542302895293567664779065908935228464561758430248180905327988722919547553648428068052111218930465378751220232387818150691445710217952719431216074693376479230940389881103413626448740782613127318051041505395474914590667247810667986910362707274761487835878542505663324121915784062977172579173106007091199581081932707808418177280037022549851995520741631327852635802096273071306233278747367479464601394899258486283991782228056331328754058603859661324279513052937705745643422370459121608316910556950672368832760958230781977120958491155784077002141638676945430369230173459686539682616829438841241896259333134031631088396252974212718924264821044629857198440562284545429089480743689467883392066601127475693684391926398996473540474645868604399651858006805380944858724766769724976325175244166725110407218789428797589842915812525745193729055800920747432790952449097670227948057261055857158762927470480084717837604776700699962049049859435229861667868270163440650477014028728937940934804279670396379725144941245853490010198245560674383713287683461085024456674212117969392681081775324070144303771420215965893537535872516253287025436293561720479449751725151615681458003324601579840968744149318381817427619949239964274814271116698774780125809711868808894488840070548504435966365186104182354006403234426758008972761940181377958107162215377226685493113421037190196719252801636344804891904937582653579866881397925710103182643742670141154597798959094479108040056142987643530145452021762598557956009048767668012932828770204652064746652441618295058859154421268656894042271713081471371707225616400807172897196807481203014734826138641625602374123858230083317766269158120198990140666587769366261714556518028870481040702532305397176203733530733784141489455951475186087370906627975635833879139817205355958624633727443683994)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [33103358707245695955364507380620384,329668746621656897552262067939249232994,40891873363220765341770689896258660,329668746621656901094343174866144336997,116933333969617100732574493059120497116948065426535,3169280052597579674625787305065,566724053073736243852545106215495502974875646490452086195512513112720859918446540495539503694233600302189,27099032460184465602060925615185010,312791155741108742486530228184767426696081244019137128697897541554146542138582719755001915527470035553804158198979700,312791155741108742486530277076614798142206034314765944011854331829990727025836821327015483893980186855960306853715061,312791155741108742486530277073630858723747314461833650522973406789387990121052735022372700032621229873885106600516726,312791155741108742486530277076615162392623326638966741410961861239785722477119143603175718608807012900513782830308471,38182514128554680323515763864279611921720595713783966394691623093834088508636947500079044025290060962716392201336,312791155741108742486530248558111493709818118880727103679667606519228211154011634697209427647468816213799896262745209,33055360824660261202181037454529899094010987684704006264022941891770423562651292704824799812978331565536962057310768231193722,312758637222172162367551038044533959936580432657364968219158025920515346714452945759403147236758127037555384874858721666717031547,38182514128550852534606702509828310158500880098110821892371044727012456452070518229450937258648746823334664182908,312791456391284432074672898496570283375285849287969577241228479268677575432573754209316877870615476585203463742397565,37848016598389563452831280074453719276425608421047904761637539835215564928968229311612004662040797953281952870306096596753534,312791155741108742486530277076117474905796247672610561763707510989890270875039473609575019917087027358947773478182015,37848016598389563507879726347699791163506424792859128229311342866248781197740161435100081271906793668853159899935656288296064,312791456391284432074672874051640576332611324830097813743036041832362447738036387471983116244310200347701733618719873,196739779833645886687998519554444139650,1486468365370321746775119793369729260952707,247184888150252751031460012820282622971440149147042117890488922476507822060493439726034054,13732668690003615919140289511138450768788008045973467831432,10293795231850741189316441382788756800651986788855676153923609052343274030967331631100901380628513231874595980,252567355884477956602740941975022902415,2373971310124390039708249346681830655827089,2506665362241618054459581978900923458507214200430404943329106553157115053710622259451235384553157212074344210198843858867334934535317,2373971310124390039708249346692825772104854,289791906470760073696248072816679328919,312791155741108742486530224107710138219040522791579690209740868879304224683512420586585879775481426393684888726379672,40288013329350044785817,76360514105272758267020817682215905002868515208641725080325048895116381016735488183859533870245290286518403964064,312791155741108742486530277076116078516186418834876793583188085458587477656625753377776145864211727978462954504952993,44715231907040337173674,312791155741108742486530228184766030306471415181403360517378116022843748920168999523203041474594736173319339225750699,203420443346191526521786374983362389042600007876875518755728092509909786323390502679125165,190364379786527528689797573576860951731489330011310,1353055303008051119527581020855715185626376378377837748,196746189847706352221638819186394569910,2562386379444708430228244132913227990555912954922328950890058519889836041796632741685422128058054962656717297459042294967,89936665784,3248592836820578435619356941497,297767842709465203822978041957615836347,904032306555553959090758068755348800039694630576725180,315254232085284388378555836548599884124158860109406131787284699181955985297015381378537438182412368746298690922192062,99751278272011547761169113948451404512821512346815,850780496270947030184693009000118460968403774504092543313112046786,297767842154855974751142071091638738115,42593902055152119803351677825883337,26611551468874179039356176816118986,147921208352163013560311984230985793157842057128144429828501394320672129410050571374774373899501345995,271180037053621070811828468729099590861,40891843652658051316932061976861902,108163253709872121097190618865155001379128257060047,74556796699004270321124101234509986305103292121252567935341128533582490450788495291335458820462997304641325210832,289791500822561956476607513468725763281,10740632774292898974253094747830360768736470228404818877652,3179183572912907672899575454938,36749247195018736311516,26043871829302538359198280382487780,81210161378834036192464308740282411278122293648525443882532917452451968842789259222832274439573445863,47371563053654512606440,26773830569669425111255938305727721,18590784887906376614616598443368144072357381388686209126571272661017915668894141441454393536060650,117293223019939310667490138593108784160215018872043,2550371931711898486229430370194451577074126360962100468975,171152563114692036243418770301398226628950175732953320172392914161,285803330275239659693887766500092615922,30994037667179530226114644202691827,68633302788444731580823909495682599818565016871786915762650347758586253738948672934485932820812569855,36348613544294532688310568200707333,960902258222614629489396856794640301671396597836127497,22534540391916475215122374233079206829079948292540200547050528645910581354964967952555912307026509230238081626376719406682855112473419023,877118412492851883641114683423020594828583388294111904309652331795,1372167394162275419104699506406108848725270,312791155741108742486530277076613401752596205477032175831334906298687933807423101095216609841104887475475487880486167,180786690887019922300471214218579975450,1306811908900684379844034598877123499269412,3496096222969965023273751256362,76360514105272758267020817682215853128012536890986175320523765002933662751782357976886844193247654741436325272875,27098557094836157474879251874880813,2416733410593332912086616513840,1113222590450969273562863886216881477920387783074365589115387522489106102012529033466499204629071002705201,74556833401701907468538315869549146081178264579206158282223594781804903006956670007283036901260499883133497351474,279013575280479094472890993658608820514246601298781694511054733671298364626605899412446515,74556796699004270321144473087275186994032778248520469815016725722406817368490718551831338009608185700982710181172,1922010519275993548615007686744275989667126,40891873363216485354799449295822135,60127351070441838968971132445771969339930069486720564298831941898931277298875687647801868404770176433729357061432,34888131550802225155689387042217273,10055266896298289408725696331322790545685498671502971855177066134576844063913174892931502778376233953139989818,1372134160297512787608385098718728680676670,1131141095201072894545262893273122011531223930711444649574706193542650239170905977690555489596571072634176,167499441897775266683442361944012004674,4549891071638355204385110300131858758770990403,1592550110132024382740481360176909799977499658362658117,107069505615490646057029528997785546528875578533956164713028934,957920064176400335405481564922562188691585974896368967,82376122444438324855667145769474342465555747188352055542792414083041279032757375374934740231116096653410386091336,106261328512634464373907206300666037187152706140899306285145417,6344158341141041927711331596059419118174148961454916158390729803749185064461340160244065297600573361205649769021772195895175946940413204573961952586,6344161390468211413558932680284713174459887754283141748786331233095862011697318436461102196482181133041931549697007134916938950800279023874706873676,3031200816425554775479115491613668391878568372306599963201159813568359082765884749,2060145019929749903983484869966,14674674404379469239460428492884139133164952911,14318020414759203727827894992865140775942462800,1486422505706690100471238557561058570116433,234620424716309014562779574406723247442,38483182627598191940762051120590718276384740642425294777140686737077974782276222741511344409822610126879882059091,4415972265571236923769334239126186433024466260,4549891071638355204385111628441567045143862613,296747266472809071351199906348397485046820134239942442901265797927736967273814,38182514128550852534606702012504955170377853353612197794888369167095669665429129131446848708457126707261966753112,122074745670306196528874694772448658578789670801309702131060623755502112779559207793143396706443275466961526286024392147517687740867438288221,11419359161535729140109969975728502133705284959,348930787247542048227791371861170953568,22636060504625674927611778955550049,426761587546799704031468899,13731926382360396385415947527508707368446312877937839840612,980554908393378670689491459431,13470592097883467783105317977890454580750654824,1747759363501921314341154154637757568359787,4446975634582358083198315797869,159524641919735272673393884258544393582,8032388858218151860399957738626416,14986306764789840858002883122483357314381171062001794934600748430180882046293064196850882479660406,370205900027974678770231356408006352249,1005714022540561418720205268714581069265201895569857122946121164597507584934689595047478366126776515304829,32291636445128713828308099138690431,212690516020836410021016654571138719104,904041075565377933207963028057686032226135089380334977,38182550829014213333624935427026785268612199265523210351296843410840734383750482969762914601770626919026099592579,1852315314429105747598925869638044815083603878973112127352676507460645738061309788870623788791141935188309591275783478362316422094214,1408686809527151287637248946652600571418684378340190764477462790069968239917411482210446642365455507794579965317106701438731780464009,11539962343646423348324343370978103881061862427362842742606788583951927952143166911031684352030753213919816071557344650858957899825257867,20398320386677908840425488767919218919072983577764404598020433473001986273029460409584639143606942172742727436298059431183477290788035987,312791155741108742486530228170342867204294856613442132213363238549758966770188774322346315349693724755167485062389141,538814371838505351063757265406472882506863563642576278,310050951974007304256550718240356689199222416045095061936907887084584091914539964994459125368917736389763592137620623411378232727,37848016598389563507879726347699791158531796039151432970064206934606456226805686823589977139828630462825491258290005109480856,271180037271510610378578591142101392794,247184888150252748381014154606805945330960406047883257573585093334330566376494046417034651,921570136133305751600813874710610552516452740425705903163069570460,27098557110554701905088856518499741,233962302485982816232872464783331597726,67492380610020579504373148819251223850978684419868981547329505015566767151191022232068709514041024330061192469920,194757403643077101867310871854712102150582258802081,348932491227475346269392866984326143395,20892646864586795759316194190902671780450075600534528195665319,253152766987170185767743689356269034315217241549392270190593042113474624657390237870497193,27098388731364037204317985048862122,196734181541972067974628985725641661867,24015393153007870083274670648597933,14318020388172696730525442357800960131483147698,21905626349338176376777806958402995,334986226631124637632339300220736904628,74556796699004270321144473087275187010316040797518059796456395489253554410356810145437042327656908452095494036917,6794624082068899688024753666735433501049681592151480514940812948938166,233962301564954213651403263748223278519,1742442458415266419026415990804232861687224,76360514105272758267020817682215615978575337659442391099736538918527612973136913219479362568577718103157562777017,40891843652659379212262995627089338,291121297022968533017237208294028418492,212686783750385253642010752775200611775,2177945403665301513899371900727826154036672,3169243775968500065764688534978,28559851264043978941089957043248581,41216391921714895130745019278204360,25962742157029449853411226125114825,233962301564954213651403263748224851402,233962301555014424234168031186519072203,3169243775968500050368572726734,33716386530243367456007860704044326589921275858781818888705578106717196076658436540438895029685767264194014367796347515182545,492563259969059541006022559049525828772683309866339452071668161304304281494421677285886827139890821800595638492175826,2373975297808347677849115158994580443405780,10948041819568668418659565812798846891606825651020347424169588195146505209627900466939683953286619,27098557094836157474870455781858781,45367528243378641100755015075929408069622255026930486376409065742681079524263261941326858374334867030686979427749345070521823,11525767355005677210438090379543291297981116554858795245025,24015403004543045903271312713063906,380176407275727795746611374063621244163412610817039843,356243407552692432836389369606797598181,25513157709174282682218376104739414928141933905928956340706793,218001829811303610823643197290106330602,119370569277824984013116115433690735104645139039369926995496384444863426924083899464261119]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 28986271800869069761278800318245953028907084057615340358458881467645851371045734783430440975833163201958240044066129772764046316881045722125669662170013217277671292858793062382048520430204039922650748967204964280757120110535072740646332458297941809921098660331678264058237545749295644421243625517210754133109851820055028181169518075801742764374227784563014806702227283371470456324202515943633652537271342136629529093024266986245701837125926481499270708983531818718523244039634208681604908401842064344245710067049042823086136970996914418819007440261300882182718643824492667636770248032129458435225537436396556131029410581813894133069753573453070846970483806735441708243646675653560920746848395273031474816239404810836689942933045840761034746257449370930922513297494628875185657578281928159477022228500859384617238264275406791500028873204024048761125028210496459745282978148291034816860239413893702694308986064913147541267956229608200235828186319930481753366717701948263425027977542393205719817613025259083616974074185400101285404513777511855592633765487535121984886402172240409467357798965178755576600022416587517593436841437649181062617703498149457260980002699775247744119342080374949336462849839926488033501487285818219525204029950854990640702946987915799413468334496405803601258499912965715530319723531850806877356635581493610170322934633031189869603634756892399809087800504255686766290629765159899516869674906484296125760803290225234776575837428322570518507866485989663970173986467240081844474595230097048973279589834560979428973334080181350060111716798230820150279541856944466442518270431603565679890166700785521120264998048045717804406282250770980322991262580820233540025979595027705834538016515945227692350685386838604633258529542951101935569757359261817880726186081093224449327158287200838188507364700411145495832489010750288534135143753991372319826425220647445217832320593245360534701799268397942691274439491766165717218670284445022211934634544768327930191412285188071883352043993534573965595891515739823833728429732480839064844766190725984372271814052847367274281260136299074542289679355921755758504356689674888160886725531137701633047742003208430212862340886719815419441054560234604501598914087853345883843813736440290567723902149099786385282033768996305243674679248089090524244945646222467786887192071677614706659138591587689402248875004235926185272461463849745919349462132467202587971056331861423423298104567372213756126697065126796232532897061250248296506882671437012071495229394948768425504476616833777530782165470943275158138534873552015075108690832335557850408074251661178502236127196054342476072357141495870838227864352568000980381709828219543916518096125046615742315201586133766483777866393763444470585882194445563891076480282694491250285219005742756383150294681290634740884654712627581238924860219575135860439796063662901097255121461563715445867396922113143986932221471187554379331748955358969172004343165410973396623596893447922032595859659380838353563864719946806319022406464863693541223793922620314077292418594530899461102594311984248186062419677169476788125558206990329552721624988442701109261710439665926137245416157020791701715626534962889978638331169050086160991029723743238191895901284690295351355701936438682409064863821951608878855821254469782294919471177037499551863920249189295094622988245290813682310781594529343607202155307437153196614477672071814077034904774617834773182576769924147574177435088688153233189676829935815502472728793261775728380474693534984336649467166713438615643923125452647534641254098408555325339253823337951242283655842941241102305028449288314420664239019510948748925085717675177022703666954293858147754976725028085256369045974612111047006989856038783877460981236836468913682826585560245066639494381)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [999834467536740334612454053692984153587212779375402510,4605902978599162658790868208298195247847557519306602136318105688391008182308101267013044281888500380236815897,8190643958062047284141995540730335477333029005323231403602,290370052970161854091564477485846026588871671232437922,568963797815954788285123498623217979782945193360835949664571585774871343165992179092163866443222360366789,3248480404210452950499029425863,7405826668990339655455143555888901741899178205972399234761,4549891071639085450359005602841166739734109899,555406624712464991541471901739480915222222,233962301555014424086594065402703126223,25962742157029449853411226125377232,33103358709663842742498945082859217,312791155741119943670998372173120482445592278539387388497338041705997519960828930558096862819098612634404682104676051,25962742157029449979516414812233428,1393964073295465615570123244738213183921877,38182532481025285446427639976238079322740638883343534374159671651388677751641684871802534487735102625136121061079,27098557082746899278730761104563929,20991069220411051717308348637235810278531183815331173916074547061644367867230141215719658084360904331871513779164659570548467,271182714549602470620318939583949315828,14485684803247152515429653977506071988230572403905656156403855095576120655583695331509798215917301,167502930581200879143429508103073472248,334985658515640700436933500730859069178,92085710267900554552215074307901727699781731491581,14274088619337862504664399796668290998189956895,12163081962518817783158759987986129997195563074266295967522,24015016766041863045010915011600163,1219564036423598972642913063552309119987115348092651686889006233874047027911826770847027469943416668946902353245136193441606286494659895544094522,38182532481025284979168228288406688690447886798613426571236378007779346819753040445423273012529655746675400089488,2562386379444708430228244600123715503123441397766014685091276668692465876280226098854551609011484694168299294380024504308,12588134071841706139394391093691397761520273880328800393520795297458892913335355763301993798715658460707622543642820381570070687334231420525467148284,9990595390629024312317863248250346924419535609671685131982627161502714493208207235508222554411430285092419617977238906243354984560202832576182853631]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 22795325457482804658226621018715456177390378196190630727537560064813140138880592016559626576807564567906732780581472020819057648971794188721718772927602230843330691004186691473790535494004258884792317493556908728448799302545225520800227583205104643863569394019211712395970026030335257737959265509442359113521641375008491936037367547246288961647002735383958860786570003549585952531249933656583587870325008401434408620694752062028496674004703022926776553693673312103771994818064535215473403681943825389354424433659167104970538613384606946318220937747521192520842862007040067801239813279456495936794710341683322074925669684184842060561649892452857075076273265117835820698785862355952724965027771434614899159185145367461672631956972207153299752306055504369869108746685707806966380997607919408737282260788499759699939329522144606531699655208513163022952605839720063365158126405910829487439464303093192184985132986268061860122481746881228248746952001058967293218484913179463982998253663012664853253861379232735403780352705405265687765342207270945991939380065416950998460683830673863901082571230437053029049945013302356252982655884580657489900859451654091368492024588734166418354942391907460502773063838982230985981965675991716406275937796332810123569731543292183223741038436700880410109126303613834883761372192562991820670708121880185636133079550734881509380808949589551025237473208054591926785303920047333416590341226813334336150986676381043951015889439360909745042445092629457925480350038364980708965734902496713074691956133944532007440692565924162374373911407199777665465679441425623474060801070609693789820074249436205095207343793951238581334907313806430120906128904942408775221884330454585294395888904566209168420588522329002331707055600269876978731989099405941349468725259625804901178576337364421698048598710704356322101823433849478485024356637958185515980191861819425145046728562737017615708995025558580199376506546958523250704223654258428626149313070256623293867454639150467104627695925422478319878534090602265622700687554117356917162776438392031508646146244272542885594384369791247935844723925044565464686269640929679361702786494942633535711639270765033982553764170912874795552984286630188865890902468668962067275769405860526679611043805572798445115280356055945250038312864154740947716587312765908219923011268333573043219193414722673710187059596316266715101309650194548844558992273250455610792373240652485275110401966391706993754461684077076854849830422996670064889158933288778508315599812822675029008694620444042133455676565798216513888827052795529816689519398536543184931433819182463474246975786649965528694020596484631773348501530182627853032473811896409146516873325133005623552630549953730375649046281910656885318351969799531666420587763159240344383963861613212132944488581117716800881899325411566812262519108380464588773188762713306810832111662512039534412)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [26611551472500956498200073198608517,334986226591503298392764623382986367110,1508709613137665801481694178977664888156218617128165512,2285679208697684733779629029623529300805404347068077507853587728982344263850305800997294088330,7549614452527192630312284142347858955828114471591227438442941261815947,36348613611995264102502930590769292,289791906777793382988576456890967007373,297767274247393117280808023722584187022,4605902983521010932999106294884057460125657362514631715969522853449429920756979548987773280712169226518175887,40891804034950016671849786357063825,26611551471292030678585439728967826,334986226591490000060616461312054796436,568964071289081647681716506010393629825805734895272782981901021997292210315115391743714197068944777519608,7689257229931303837911218132384809290040106467471162227325793401033097134324331604310995594822046166038742568513093546672716463914935347473475925642925458956799]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 14837202584036207510244300865546217673645296094310845813948534056970746130824616943857943293514495657995891740461654266552595891958613269552608585780972551543111135019017489356184810875977561308824258067472754684884971229731091101800053652302244857961747633898954846792362462659572935005658941756079689481866113717120821442133952897181579545883474348846341146957609107809873824774211425869245894866243764664407209670483557225241544894430441021672744798914282603513765162980402070449093533174828099670182332311553344668282870935833371116646831086009751037356826983514008941678072957101188683903122685288158816842344883948239870475625217549426088127267076782948226217501303591130090523163255098913993248532553728043065446360039184020500527653126208705108610171560936340676864344486261483210391398092787636186494666702652991110653475138971070616016875616971297462793227057155733036730260365957668425776972414352111533161561733334373202916804651123820715767933205093142471986311574808504769085037107533180836003968811844403476225470755601675508218254667549684281475295102864778666512378068159890160306597211866402068430862196381089101353288004937022195896014584968169387979765877300661849651853679493821884168879541094381432382639775983198893792964123005599318354675878901337812095807918052157003666739057671518282359600726972356883926503073883888931711450837740518792081571900032869971024269062661542486601003966113224293470454465203820353932264868499366534295449271407204668751617049379864442914123886834310694919784725429896310508675211744881888382139908672542060281317129024860082059562850639232405603001829413699902609099085388008994724452556809941754327105622025797835533672337530019370394440080224006720935728234783348632523325617307280133915514381984606365942856091792489169011020391062807789720127273163728761108635991639030817349147179320918549059630257272282635628394816832400736184969191875339370824991424135423475093356587211833496114356742474791137712103334278578188600782200265039443915312802750580581706293437603488664330996109381933674995863700172807844658021554453948981719297547083404435310230471427994344399244423422729357174303252618801596724461858487580508075207195188141140479627885631369618781641993827955990895846251390757805229176264311262628418774750451418714096315713807838882496206943734238888551296922499657850198158978559886028399258582672024453865388858368560866933134150032890652941805116106622911597221379598418580160131538097493854941741986922786949983658222543362642400459638750284780589981392354821677133357648959456752158402022226760480254432650296656594650229230009638943037306521997937642906395763221434870994910738259770411532338628197909433854715251616564604317027673391567050406412541795247078760399561125300293993309789365541993998152148985728846829364328978324911818216566163196)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [36348613544294089822331010536088064,343615579333458902830439810956124037635,1486422505706690100470352123051400514085383,2814902813746090523622507485805807757533707,30830530399281401442425111318012428,81927092111405324628088326002900995371144595528924420890376846001671360206112718400419438170754767614322469544462,32291963279435481220114134627099151,1256566800763029930336479660984954891106036078556585023529105895428836094217225199543059256417294478516753,329668746621658106478640128922217882131,233962301555048275485372888304216711701,38182514128554680323515763862518971894599433846610025912826675452502181684230729472558035576519743770778809770518,335650272355074410770436624206739022359,38633489352895717267326606025170221266570498365048322437212555633094222786164568563823079662905223854500350108185,225985960004830868458990729612585247259,271180036964453118732646767208907842077,184770561632823630474783437441361715742,295158683109100584570730458037824983250071506583844336016533662251962590375333714267884382952006245704927801303707607600950518303,84329412649726892385220929717082535881633964896901718905163040985774607233029081866529641559682404008484405781027,289791906470745565996116862691509183014,334986226631124635565997719190605931047,148872563039990108965199348578162734373427166515216270372193143775311043765082919470778364462188232493531846991732523977421370347673408873000,38182514128550852534415197254048209455497080761943678639282065428106626789605999916222971095210301304178076656169,4660951431707867741017480133550806818297983491448202958896736502454422215528076131932914812259196469633983018,38182514128550852534415197254048209455497080761943678639282065428106626789600682760811298479864049975885643751979,38182514128550852534415197254048209455497080761943678639110375042427006390394302270125673634928444450961029702188,4660951431707867741017480133550806818297983491448202958875778203421265427850153219164413244911281640638095917,4660951431707867741017480133550806818297983491448202958875778203421265434496293178277115834863916257925767726,24957425206979715608114619276869395184163740088786368332906511728161463654722176227731046721917937447435026493914975618310703,394058244478073342975324816198690186260252889895898276738226344174695398775748325261880904822003861002120551297294898,568963797815901823854672867865088722936765562920923212753390893972322439923114406636280913685459184493109,4660951431707867741017480133550806818297983491448202958896736502454422215528806377911644932659112449952293430,38182514128550852534415197254048209455497080761943678639110375042427006390394302107826776678500523112347409162807,3046560694211391065443679110945971091816862803806929728138001919941584918789328152799199471389154321316875958857446302264,38182514128550852534415197254048209455497080761943678639282065428106626789605335302225078637273849400647936483897,4660951431707867741017480133550806818297983491448202958896736502454422215527427094825597958805630156787524154,4660951431707867741017480133550806818297983491448202958896736502454422215527995002294498582227993396900897340,4660951431707867741017480133550806818297983491448202958875778203421265428514767226960391495844405547469218365,38182514128550852534415197254048209455497080761943678639110375042427006374056096197636485644555143963158761284158,4660951431707867741017480133550806818297983491448202958875778203421265427850153199352534846869270684206473791,4660951431707867741017480133550806818297983491448202958896736502454422215527832743017669368864601821574963776,4660951431707867741017480133550806818297983491448202958896736502454422215527995002294499910429595503691932225,3228125138764376825653860894299670005843991673122131233653737194355796577007711994648336715230660089217193721514659258946,4660951431707867741017480133550806818297983491448202958896736502454422215528806377911644932659112452368212547,38182514128550852534415197254048209455497080761943678639282065428106626789605335221095440221338966102757240578628,44045416305798143902851173522475425623305254470140486529545189270343739750513966287274652417048643260390708665660197207908933,38182514128550852534415197254048209455497080761943678639282065428106626789605999916222971093882099702073164669511,48102813046639812374917580102379173127472276585133839155044215833482095256562709728435234131569107989383665001033,4660951431707867741017480133550806818297983491448202958896736502454422215527832762829547766780525182579745354,38182514128550852534415197254048209455497080761943678639282065428106626789614640466132757348014945268654789468747,312791155741088583961929295905162931859432085601842615412797861822259523225300153734500143303535088352010514034958924,38182514128550852534415197254048209455497080761943678639110375042427006439394963106740812373654387921135652151886,38182514128550852534415197254048209455497080761943678639282065428106626789605999835093332680603619608389071512143,394058244478073342975324816198690186260252889785416410358122216107885324341761718095341438011859057021112298774831696,297767274722768139061941833841035878994,610769278558242982471015808983716493185313874444636259433083436092561696476114438305593726206002675910674806177112660,568963797815901823854672867865088722936765562920923212753390893972322440734410788363905741560536652423766,329669071219445976476398262669708632663,4660951431707867741027428358956084952539951169670575712127679981684124999562237385706995997077465085734134360,4660951431707867741017480133550806818297983491448202958896736502454422215527832772733068081063567381772739161,48102813046639812374917580102379173127472276585133839155044215833482095256562709728435234131569107989381249081946,38182514128550852534415197254048209455497080761943678639282083393250306692703837149758353725285526583213234954843,76360477402574573772883830537881443326251790222786861886917313618890180751361578200713503245889980824378165797468,4660951431708335041171382557565280724242217972437929737867343384051483467124177323870114880869525047423902301,2923872924840597328651607569360796778832574,5871925420732398971547556164841207657162143137833720599980980819724494885227255539257070472258649505201758912,233962301535207383162880075824964313793,4716002118273402929695703647873357021676429064306351965740637855264016151694088935300620621329981026898911938,36348583901434321289405133520642759,289791906470760074139114065559625016010,334986307721145343909444280301251207883,40891873363220765035453339414569689,101247788698507841154367541994595316036013583491739690013041492,568963797815901823854672867865088723112011799079174262109076117063023886775116833755566602121943168688983,980516218044207988565208048472,5124467356060794516987663381801835329934784540266662485092354628630421317508666399069084268997114046547179477939729310553,66263965655385483387738,568963797815942566069265491706700369108814737091894169765253087245106091455761620239884456860631682884443,44047383257641707013278517561597937341275605043820663406972102050551323629088007455419265444100194349639000551432656120816479,190380615687367569059730248844073753887721306301284,1829383149998759872168722877191501072887781365421943352501478082893789716596901244922794124137,20398331479387614624667441877720374731488996780872840021179639524106714644205553882945358703937403356568378812080809854437178050451972997,4660951431708468499618913507585155399480034606486151429246790632344298125037054151461745110493496514260870032,40891873363220617479515155763831698,8238815992434152783754131758473573356713216329726413480239170602924124908967617236779634138794321037819487129,8238815992434152828568425732092691681857935763104582954518020469995474343525284321475361406164688102710420385,4660951431707867741041354866577228147817105062215116813289672735711580024755211315919311767172029924155433896,38182514128550852534415197254048209455497080761943678639282065428106626789606000484130439996128745449816938619817,23775039039284356883256604576380819632480691119,3531181046468350884009047113428967211189343464393881527219,2444823141139631960804042198555007243101124,2971915266736048883422247147289220183057694140157791994412957530556307560390239173,30902437376363548067351524579622684851470201335563424915199780470088369221609136104390,492563259969059541006022559048033069817161204215274033798236741118340201071822570187631076889144551594404145419887559,334955235183481624156906256048474765552645041455547096308348672278394265607172632911201876100912483842078450185774024,60127351070441838968971132445771969339930069365382701938522049379763571996240372954801200299050803659562004095945,334955235183481624156906256048474765552645041455547096308348672278394265607172632911201895918833444784694511144117194,40888090232358596698841095709042329779375615412054088904827718783983675000875565540918197766224668437751300989899,60127351070441838501711737667841376082434246910046868737050719524892796250977706383538842494100173375748704412620,60127351070441838501711737667841376082434246910046868737050719524892796250977706383538842494100173375748704412621,1747805223165612392653747998189517231203278,67798660243220823129543466655934424015,2743953286623081465093376049549105279407268179603841812957992323304605823853958208810559935620043828656272250305398285264,4035078225666535759921336803733715589305821674424500570783522330849946509532364252771153402946395400690586651991354745809,33055360824660260945275591096186598107593291156887318369032120643961985988730549546667965633190223174893826221639718431466450,4035078225666535759921336803733715589305821674424721480586512963192424011053987291624893185707793698141496814973736821715,2743953286623081465093376049549105279407268179603841812957992323304605823853958208810559935620037782698936546258399110100,2743953286623081465093376049549105279407268179603841812957992323304605823854092029631920243810152529160090883219274179541,4035078225666535759921335735727968947487143387421113579271742167620067749514824927925882613717427899764927524215386645462,33055360824660260945275591097221224982726892946164727004973356353578226506391957054589887106576331250416829845499973250163671,2743953286623081465093376049549105279407268179603841812957992323304605823854092029631920243810152528422058977490167243736,334955235183481624156906256048474765552645041455547096308348672278394265607172632911364175002703286714166089225446361,2743953286623081465093376049549105279407268179603841812957992323304605823854092029631920324939790943028866787262609859546,38483182627598191940762051120590718276384740642402256909771079025987607700699942378074003255900116150816268723163,2743953286623081465093376049549105279407268179603841812957992323304605823854092029631920243810152529160090883219274179548,2743953286623081465093376049549105279407268179603841812957992323304605823853958208810559935620043828656398364288298886109,25962742157029449907472015451136990,289791906470745566143690815281185596383,40891873363218994148022263297614816,4035078225666535759921336803733715589305821674424721480586512963192424011053987291624893185707793698141496814973736821729,233962301555014423053558382876458525666,289791419692917496797961727574533383139,63215610884475839720723060003612237041735158572004,45191149905758627779569257373934565,2743953286623081465093376049549105279407268179603841812957992323304605823853958208810559935620037783732026276378218439654,4035078225666535791281864923648669322999388145105469514628200156528149071459839536530318703500364650380474263643913036775,2743953286623081465093376049549105279407268179603841812957992323427211459645496205825676162053941411685721916055429948392,334955235183481624156906256048474765552645041455547096308348672293360773882506861062704609625725269981167226080830441,5003601702053354452003177207272848180387435055532785252071895519479688541707059391351365819127577215915213950428666504170,334955235183481624156906256048474765552645041455547096308348672293360773882506861062704599722204955698125026887836651,35537247895951966520913191889478636,200727545010089185018760643022959125485,24957606775118507691899896254320083621660070632319586358922076132784164733293639298645743532701377411212026166008151170720750,3046560694211391065443679110945971091816862803806929728138001919794444388567169665603802753900106109176542558613024121839,122767825017158376308544690326926098909645979809068579122153041280623823012036798168810418828561097712,3479275619725248328994404160306048305324991473,562244015942280597996932154333275787090766298743481706093518493175528431985575098751869220228092520604658,352713108083674427860940265836754869656328860600275437500511434745703686577376010071498212902786117287482316803745545193017943027,1674876638836906516578664039345275904234613134294729125497156793792658454649788013356394698863831449157374174172959994145347937084404,204452714701770815012043950115390125028639298619962051452289647679767877495141493134639751831946450637749513702794229898736149493,1676260544721728074391595157166590254883226663133914102,44045416305798143902851173522475425623305254470140486529545177748396997069324677316424577860556810639309798095335222373622775,1484751216127785373253618042256712306184869832057955320,204452714701770815012043950115390125028639298619962051452289647679767877495141493134505931009920311485367512057205832570565141497,11010214304339715011016534392315343143091150594872983331834,541415996762847074196395967788818394638829141438266812014998430715,65773238749817547737275056810247152632967624991740,829421885018176231448334187833250445959690543246081858101511463933,1406954022827841456352224805085009392392900396649686014,8192297505023167381207431424306902268637202572626401232599401308466205420266888082043387883310499421001461630162822657681600963128925762915995329535]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 77830503561293783579649156049003886847523757867504452869727086809767510844633663128972437354789506075812705533341911039794893651602889932098695099283556523986624646007496489646527911047144490961966098581368020902593209974327940385106992127911254992983062105705522330724753127224291030125126025904142951742253283690040148145123744495463325088201231735833958841141372266172214512061284681842172585594444938445706376346395308926298769500746195416129844706375496901536555812188031127335119922275201719362758223704802383129265255139904518502785381198906773748181345421799486986417394154882726951064012902187637865166433418474062403405554914496267591020765157536130632085794753656264702621768078609466563705742478040698581762607711459613285489272788626843024506302346135638438857753186784560704901706968413191979800474859939011172609297337475824223612480832124040685874708601398421819716059917086597789630729990031702643242878334323902799998013267681715288848581926464716647837942582780997911447251865415080205607015553138839134529987832892920738915516114733845549583721834336938969307737177034060795679711864405201474583800324677814960510715899751292824652787244168935391314595661143390130273632461966005235500605143141193838982528871282518575389827907692526684705171110648590925513405742928252693633154985565862168877033380058940530664328670863468652313663737285027749508365246896565056312619159283511585011178696689882208789950172696000999781845108085234885601977059308607710404639175229773001557764295212842685444038578901554108730904644946185027863971658395094088421723570461579147635061677266660418648001353858754010048626908864783893707724886205894927494703594237902961229255020620477163037586904987954428557167486397631595394304451605717451581666249899016102925705211543775868933597107133130761287701243366242725981000042714608821776851869517542437236806326025649535546401265260366785453350471299042660990521592454920470715308714895237065979948672956430697884962885167858831354195265273018901370734808202183285947956550908145506953601496712069222058656522192273095414978848729174206823074956572797943112670505226644077159484790445349723244478258208318844482046438757725897609615167836289987159731598705809148199222525260357281571968694813462556558571144396118890874652355694190631226880919076861135801703785187459649505040586903941419292068254551163337710207899212401731821558854924355009364493523786778771777283257876315958712365908718535737423460789063165105002050826333117068870460507387852439378994410863080608555943765963455288885018251413963074314689735434333284673727926638114599018625352294759719180537808096158438206291804061622352447291333587561999356860715488102875835202990228009383501032088868947212056702987163363621154102642948699287001752934256565331544972783828201111539932421687790909226637992029143242246918179118518850430569539537093530879399607531524091161484926308326685380549253487436987430118339244144095547073077823293536849709285784689442142080486295794710264445687718907681737465872215267771999313597899868456302177163477033150017238196128148156343519399797050719636278133995459341855832395272476835516212771653985604142834517980746308705461531880813856933305045711176548580682528259519066911597378602247156857263970751728542744972185273010551515159328131338592122980813966953396982261686933553702212833231683158417152833957519319452936787704693353853675977922339436711015534176266265134317391663333320773014156763818920921826)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [938630032950598613026271744675880040288098934017475857827581999785918654073486928513116862630124276367949467076688138622165128659137307796584325233804157952,3772270187544378426189969795669271002139496274166699573053688351219003112461476865,5516497791230301218431796683778,5467049107285401552826802381827,181244044937473800445988390233830422494896011617285,1000036316531148361963797781287463655839502267166308744213794105037378591341172861577561997474426198852614036981638638746745599905764691440411654,67492380614500616535667727264427264276510711413253555542940967723530504049814237120655228266846806707058392540170,2750798387685116603408492948373926614877915222435689607939088652093568661238738529997694981030221684176899499212873906563655368025099,1344008603278349564769283295119319891658772139160478739,4035078225666535759921336803733715589305821674424500557303548997274626612198856709261338066127823189420300411439549621269,23775039039285330508243431868796639360464299035,1005714842826434664493398843846797043464867945148362636679464506040144662551031008501446943697557877007388,4446986516095776685716294181921,40989999401986807243157268697775993163536583307786385878172002121904120692644975015861617193758021764801193444600803894600740,202839612117928654629383520776993129120872321839128021033406295784567201826638999896396449503716943643590482522409504046334230679809847043110,40891873363220765341768491141440551,40989999401986807243157268697775993163536583322607773300548475136121206773757027221080175230960013959433912558384426139100200,4529396094854359620024620403131130442072879601339610639902227982995095151065251642346722034805954151091977366252590048297,36429713539848189993225188093338668,36429673882246341224712476596773934,40891873363220617461566728757322799,691526884263385011609042752215977612813362,37105327241639814133562285857564340293624482233023399645665978202911360078248482142627614642479021446625551313721451266286645,625545331550389955686403243880733266325423519547399040271503994978344053989129321099188786170696440618967880140170326,5124585562079383700420652210832374563050057225581089088273068970035972258376770331211676733537250435143116344591556650098,8238815992434152771529925393123228546406416013893500631613404955640188624224405433401226252701686214504326273,67492380610020579504373141856725914113965694055783069673657657500182462060960719953563971454041003125844419388600,22478465324016283362044936597906270448904340927314672131751873113515716277415904918123933802796203806656745193189879369016565,167106947504445388412118337484239298989400785093075205020607478167842382155755075655145571858217717943822125625235409480740383705882186327324,27259933203440306207675340723787639042667061031345618005719370308660191025292788409652,552897581957288587299824835137253279761705861003801044370858093744983086031308937241879044749071844305913619108963655,37104348811021945265892563026978956764669470929593118889074275107018920686269885064032765322680253652567701783808623687869844,37104348811021945265854486545108122441553881255875463429998175661615368990974114262353758949024998246113549322911939572114857,1368908853077142233131796795906864610940067037790896275091090606541874696911788982039786866438180366632928463938367087237802178025019507453568511]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 387691053095549883908954990685176091202407829767402401864573075414681647525449345255873874773908312893138398452163223518694209643411539962839230214651104928459364065368964611944527934758002214951032137649233785572618145645500597568886396726965005867139449689340373699792265372332491863196131936754610129618485824326628598321571622301479155295536113984687957284927682454590542247588333523531075649307118587334801131159724135235722254675093168552142200109569825646710969679927022157955118389244703837393143216051399841298775960609847082795284168616528799236847245388645071628090088482157164532324890509466742402428511989288441233878062821925672936788780847955896221407237539064421724628889799768644950879829452757108948625064622661824292076390851517622424815944762034039455197828179864053294078249656816351120581653246722580261021191802379461298391967248057671822012757490803000156981025097244716460386139248380043913165627924922054751388006160512674140606524767763724160677432818151476566342147068718535561871829797586367477167971153638339910270271325812955092836045612448156000717273362070077586540236877445928908970310588789719363587765401960049636401451828255458776704728546737377009383349142455303064100847136534915846504694364496138797841885999077611549735245972817938977810023289723842116334008396615969955950479778378173204617284242432684826337647282573460124449022681295276319504107997997626864136050713186245909832548026093497304219027248967235701425804904237428876955968309985347445304296792237654581757536681698742813220958874973914418778146677886578226559745408155141644393284964883353241213774036255505519155820873439157032199683097128513775656631668411984008075564262092227496955649609850001546773363191384889714697178516197783615250412566408208331357044925173099796329489863988792499150733484265540620319424679025781678403223447448979185832722640473857831865847009387172943847169541192057537644056399090168991651071219700913292375417653391946057367773702120444889264383429549040800874523021301719362415624456593901160225799037507379495600072212029075249639211807364749578530296610191612055401724352492455299576802546831217276382510952473668368522709663292817254600930965541922106106036727813216516297020093796695073536917341586640996375147366011437327989003020756843322675539363196786344558133495286688141205852021886963819940446279503860375954582453477781316991428768518374966767135999701404425766215421976798200725756897745826114362326259112147397928270551480845948994766839252278244918117853261760251846974780083019346997950597360706487385721490627156087439963992119602002196374780446002727180269065064609943220443042963402852134378983466377706754328060744774143448051969174039229657835624782327196783637362286639952358626785457974114904744257334259380829312010637295563870242912627328300338934250654253534683164682131376126)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [81849756760457479837515589976768084621999512790708,552897581957288587299824867729828901113483241298932058920908670568477750061698280146099203972230211582342942494402250,8238815992434152771529924543057362562739952887668831747272663269065241950800869134956539484135864637505775367,67492380614500616535667727264366629980565769221709179822668214293014924604301083004722183177774240234128229377802,1368908853077142233131796795906862055358748083253186035807905234053441085870279977009282193703588939677189237022079451000811435345368835495667558,3105725831542438471588012399231895425242480413858433853220963120679916764322271138275107534276047897060990040382953035508081391413095,552897581957288587299824778090298688421606965704974910058215442848846743768136634074102651127202496926603721121572752,8238815992434152828568425732092691681857935786144659962028276005304449409743253341893664942107373988489570199,37104510201639325697641340040056372629796026862487515256494692462613109603518012778159635811797110909772154475334422159796208,752568874052520837766378799895302503219998975520853199426097891444450016659581589783911029889552838724196610175470901041400924036829706210870447823407654911]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 598518674367201498039854329853297933258288431898468727588254505585061774980881334848162019121086927206232655068696251721822495460451950775876679041856415500294991803906942327049895532825808961779467781236980645125168763576616928158111334026427268277626658946942384188587443557304591479003625157879453058444881602910440190263493236549147289564379174216063821198714188212791862001278101378685040277187748526554852894954146526298520590974109377306795087724719004088590608188683101198908056441976719408085123472546442361801839187222012506563331818035680763028629425539246547224450322367366392770461564960369652721784150406587807196860760263498603074252667390232341869043954683366426942083967325375493810685624023507839976400353046886576467243855757569299855623365880942979483125431338161329528069186291492762834083762394777721324099443886540646395351912164776118539994141900976464267703313194182946316228086446649558338121487369797844451131210899084668577153473879470157468342495992277777675452628530029861673944696678265226978999112582645892077964753784544240812072991266755635414547941625708033985922512423831563258474372987866770923147555947604182007557598175609061731589542121812882349324096227238269709965152876943407115648443848538777104188052921514675782989398273737157754489188474476639905996202582617856010704469066972587536749117929900747856721496893318744703291643638801285508076366772467883892596839675397649040636332853810278759200776531780813493013889615864769760688927384970761259779786741110938948437374069712578215336384589652674291530259625886961079186713210739112955315354250968576224057195832171881006933120730542043008912992430642615889057532803506373724861384735483055171093590444055233385840519678524093197795974853844255907000734404928392820335003022262152260844258552130033398317870045697279696705379046165297156031930295312120109011584218662552377893526057962397442118621874958529607918599656744927008170201934979324913008222148173049750866559397043026724604081316628870109347230107419432455766452295180612517008942265077975618574481857604166325136721020266717734495627551257858651822461371564452465429035714201377972804690430172671553088592686314182560361459791719158760998514834998498528821169775805473744492299718429736726929111365263621909289135225459156175558445775567604629139024103009023271860460786823142804878111102551842529377831394333480310433367849400380538797032346174668052661746037766521601271898172740232630889922322315035737431514391340817514354024009425703370985115543312273999679742944673281139011212191877666617622500916765146281050739238582890300993969988397744608847691258547012938840634597824945547468202443707326080022342451995106076785741974448840061913226010850833774660358280868)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [552897581957288591127613797160549319419854500831489388208886935055016369954350478728178262753455312129987434032244771,4660951431707867741017480133550806818297983491448202958896736502454422215527995081527498865842154562316773638,1486422506436856846202698692823159616416178,67492380612260871793489923052169890364465822480690755123369656312829425004382227132060788074293312796692448389575,67492380610020579504373141856725914113965694055783069673657657502009428403167264006276276278613489377611790526920,1921983935365441814892974800071802889546196,20398320386677908860588233524434698038863097585555415924561788846052050626385150259573781244880064736636936027828577711522269932552301055]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 366063100320208854251648014381235525052750718930285952555132181576422538932328258162097100752665069785016318633583865644403928196037793444708170501156325196590639364949091166570089046905037730990745095365824971772371604650872179958230908064443902224852497736334694874765453024184241916511885059966037216420550202616393983455744943990272928730717063350469228788619388791035722634924773876924721643090965221778409345498353901000015530062360951026335573846413716585028038913163026796502999285286383445767759414902580200604032515960443087867085213351808244453877592329463940638649728506516403612729602595314798259194129796597486784727360445269121533723093976070005059756523889071688925466592113524465763311981609137074895694273916867371865007876615641772585980389196609361871260904813270618091499923989216870020628956974760213118941416102816678310021205834768477432254802920996458693801094292079066460677608655546427891067784374445708623054685857913649715892412554680741296553302940927236858593228573722328751573591774949635885150739932841905524981708835728527411978455748975024652705202896061497741763417368001413880740113490969543345152824788462733374487551336575407546093381136473136773456255841540515720723860188584276249419775189453286502277782316385618559630449116410554989754850924649886552826353490838193515961840232954345010138575759433347585284605683722217243515577892672270878258105456509338089792243447462074817779191763597946486252119515778575120898227781780936097481447489607756409009090402329292181888408146452749629468919567834176146849815360003976313605569232901767165280683334392367992818929806271264304024103343397617065260299686781488103298418560246656967479456627969961010811741647647944162190617168046197150019440440462522719795618027556131609949719286072847442663140039786127151451726952065385948737394384213723849556446551470868235035829682176071051840393426644799921600778632251943642647561311702022297900775506345254104946459748268002194468477937867675405073382084683971242100901269184029244351270930677915291219002771889493693069976103240584467348085675488193586257598552734606031741816908495666555347960324927576320776786790225236235616823328795301030070465380044908680486314549672048564816806975577924266750661984790878807511393051252183646299369388404743637546661216692362132991446605385606994398184301705991308651819468637170245682274327101083029477359335498293300038297080125418868540248281191380975161835259473006845398537371133687699113826587729592913260249194525099775481639717324208340964018853280735164912193686047623762342632062900194092643346982873378132284889966461463874844547266181329636500065317151916561707183568631223560097390440604032898829160057783364486174090145340915805497712404156316280512944825775950044)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [2562385147830997679816398632288430641463403227389494898979709105692598283266537758642484399022171862032499278539279936041,1005714842826434664493398992072431953459466905233011687899495027962065667822371720572355175749108451355360,4660951431707867741017480133550806818297983491448202958896736502454422215528076230972954101089934747023551206,4660951431708068002049677851181139734882774729249433428845036940261967303272478195572516321887293904634620650,29171657008017550426433079091738077227166938342328019477008942165669074913686480476300948121379567023593635368842176212609771,4660951431708468499618915450254047625209105525948058252765697274751137177176575403274154849397781719469370103,67492380610020580105131733342360210407469066406949750927021495605821866698174794808343333736706669832079356832505,8238815992434152771529923328792961380064265613104876368168349519134541916273917998843572047191875177634966271,37159741609703309695206128017844993,334986226591503298244632217834930055938,1005733161151387273612257165790653116151993010060298843257035080197624969508407885863647380053238556502971,552912312071416197070683300445501308988629190253702726208827554364147182677105751606717613267635666723784249743354824,9780483813424491360173033696663920859466647891818303325872762671610331115569535538710485460908415200077655010,113149251183782947672901981304639841804359528966936548429101158690903113641227913146118217616749316454989537315696394486362399354521384914448922055912447]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 6601241043479058216803453831585859621781261295738636713177440041384253042736411389991620179688191278177747665697766623918835542333829121346940672885381548142969164335368210941983652422263516338485377018159359360848288519340202229198885798587577989391236629217815692927121431405626221754889874672866040747562250457385308387968521538148898321582124801613156317985438729688499996595569906730448577582029066142959693068816324241262235343347730403515641291530432619400260467326876639847586853339417822010313489755560477837324655741142301592219197148905972425893212826196268520751286172679477912338224254307057167994226033141956065044810577164865873029574323598523652466033508437957475741987255218895506122877429577130885954699814116303058528342291758494369765598897206412526573698400065555453750390225429516462162237110771614289978194660460296752898559125896002732776168321031958939817320660213078609017350558052446833178798989555428788749411103384139665058995115297848835328910959806868063086589148361711320059733021959259399491090196738944179898348630857367583438569532861718800073392157427087631141671118490777085553943499950287427970844411605767602785115612611611926078354157808162927247153003182779314379475840290705403122754282644695665536923201895065444038922459242688539516484642558459288359072337204873237284174054817468167557233340270056821190452792546993867899015630614656782469215931695730906662771513794048255849498705359208305644908856732910819913877499040639897563617196215188282397586201369192577720683278952734520895356263816441288974360020393445864986988290128447654208068831920806055287250221794747014827320953803710944746547609868226856464200191357301110300869438129087567593573858948399302214000185783378120661823622368578092215701725428733300199979230670202774123592191485957050752671649004431951131046887110037655113936731387293689084194760842318121678801255665776303875778579582019321842169470519239930876062354080932514367398426559346950313514444469470676912592456877574398663762345896883631593007385214194482031705419177725324242354281983260717786696634938081994148816765878853507713102718871064073105550647087981761665620463901886913104712106073145038434313223711272010458068260267237000036767460588605520474049917532986333024161388945755745670984024346269858754704784095307910862762087805192358834511132026676119647355591460216715027285272574634310723212972369123559655621453500200159546553910111006571750949585495324093024898060432900632099338970417636805831171116070302136454985931520155473156560724818052119657874520174891076921364469086404199672999911805106840431402073922812862557756577261214881403386360491312281044572595336562405630082222110676868732792687386781305533819930361478551467432067144043932198405716649977707591043846416161)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [2814864261346811340001456716493312160279683,343611360027686931152521571837562432644,2221528797671473080157210253108559722851485,625545331550389955686403243877252428629375187430545628166768366742401688960043929732625812166408954525192535150800078,395289557171710670450708670652659617897926253038318185347035140278470902723881802768703849280004614919789008696487123,4716002118273402986734204836908686140794411939742103172985995056194248544418504121847248427757972692706372820,3238212052651304008180317072025289743578446759396284121318874643880193415145316684761978155781345202250972591459064196311,312791456391284435902461811622048280067516143033539700900949775516380465492955056525290334725681330238480498592689369,620619780107341599813061331961231275136027422855895415992183823122150007513127042043382878874928800230333161136041178,10293784032579383183973107271328338717204636603451013375839958307304751978582280841786905572074336710094761179,171958756401427557860251523402175166767604657419388803530895404428923872367388323779373566830970009108827360527383424517120568541,3046560694211391065443679110945971091816862803806929728138001919794462353710849568707622243543656138988624618301008489695,388075961733464935182216419,82528319012595425934428033035679065650152770261444950777277912490383605716542058161946145114341268402298644901093,9119512741193134131155777933773521677627832126036565150981283356445213262792745753176460563340488326910356711,315254232085284388378722722779879164120143795342559288604844679380890482284133927961182432747577806752365800258120936,3179084425203376624231562456297,679722789401933321092136957481394060270099613195532678790376402736138378407036860767371233984042382724478605673475310,38182514128554680323515767343781626763105928934285762940572556155695237265664751555786061952304378315597353692400,3238212052350653812332204328565306770978188429012560375960735715767464157755619218720140653820222001995454589582268542195,3238212052350653812332204328565306770978092086375370388000731957467307428485676795427202195950730123132015462600323214580,64480939403810008169389178801941011169040745063814347930840320,315254232085284384550766817493768823363178420810798195705495486350572075415439994915016617591402234729152881358908673,38483182627598191473482277526216243873749286166420212629705775228150073356868959065044328431158141710416977440002,38182550829014213366999732864019587670010350243608407783524923170601424908630827764709842802887596438456084049155,38483182627598191473482277525791218357331507238028016360700765463087123377315136135805607738959367840065665477892,315254232121984847911132061132271806155008780002649968620578431997749156724855700672635341851147928941766376096378117,2582562669242649678239881768904880129463469715125719956684571799396790033430756626062888425090929449988910485137373900038,38483182627598191473482277525669808962261110359332057100067336087448075559153396016723467988636062828680636902663,38182550829014212899740331122895736614707658720950578364132517839878963349716855508199007370107409830425045085448,38483182627598191473482277525669786718419290564776755728019582030951665087452321829736272687132468311607765740809,4660955911744899035612833388943826366653033405958683329200200869999633776925829074020398829244332086925569290,315254232085284384550766817493768762647364845045576492965202355075050216737616995517055582373739145011887528399187211,2562387610757402098912967160807821002889996678600927533561629239685905865670025841239396516253394634640247391049260051724,315254232121984847911132061132271745446605897948616502387393843762783324149641980293275302732010124601007463433612557,38182514128550852534496692619852206726930881852919621616007841084442565639310625741452334659819885434504476732686,38182550829014213366999732864019580259316639055371900674981882614575322299351809163713744277602219932015787093263,315254232085284384550766817493271500126768634168642813457348665510471619264642647197576153614509075232140347983375632,38182514128550852534496692619427233073608395012314157193040404023097361276107864900233129514937215624135152086289,38483182627598191473482277526094767782435488593595689392184980848276102055196051536997301953266448141069276261650,315254232085284384550766817491779044728072376210997237754061099763742285647774434504100625651187493826835159244188947,38182514128554680323515753917086457010100902316755056375065039443399298733692250764289961486949261667251878210836,38182550829014212899740331123259987031999982921747977471661927634874414632039131668433722196933454383901021678869,625545030881890912175253277353642873891102058379649935885330151402412136261533989387405780064025400636343421709167955,5890273409660319543640442732003624352688596544169890072780955881109876400974646373952084318985240843605093831,217312732224360907002883526147283733811312489802475646962211803859595054664236170482700731701607278190587922685451451957940170188,3238212052350653812332205329943683185586161367240001101224854565409856237675282916694708540336430406498306309071927619054,373705270688761823565643590158467584385414733588966849456552459872422580384876191573173073487998907398115881440629041576774249977,60854015532145372318996586520086979839657131295153459979977090142797763027605177851964314657231929618900256538729825812141011527311766556813492067286928841213324799]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 36531984896493043648119449216373015041095803711781351259434117002850031683220345069336388193945246186628020582686206520343937530409391075236906943680711269411780023039543584819647943557829891316441700013865122372560820832956847360645010280402070944929112393811250111813055155464084928298038998641876029784021945691665703206563635850054314337799128384461012912466110259230108035580789032767314172748535673136422136342583375281005101240848370029412464744532745438710279400489037524921267822935863622004358105821592935176087917515112916621143253012253294883811706408785268507532600813450006605608953118172379078303407329370461666754959582930588562314059905405510537528799174509406605506664958270764246156478990446499475121627804830798804303107721549895721134218680368797738883506959821425268200673379970083079201401143740341980814955438771063938965357851206547439767468330245084026879272703584997709835701789644636799668940223549138304725198659861197379310282253864143557673135315491165556961306934314589792580984096564561745296943063303095759915905021289918764690931347885585381462383022315365362743847352674932241039393601062483622411058256895355135122232258405979914914342664602489334930448493152809577891463299968792264636667775724089238993256965896282922440850678127329672200443334823348794819672506182068923472921676157201578345895897475152995959002169050624122458548729125784685943005817822617777885173771919551843424727951658534192296044815753434325544283766248357689293050543948356797427585935353977755619340530159853808345590210412485260325562354836924055688372346144279483410128516494403301458394658552627088290042632926439110528007448578343706629202457001094321689013232460297425413516408858179789968749424033853959645757892545997570365086172906650746840446271432407926781198477261629980662621604030800081789288965795124862027470376572658369810904236168507007520591598349529837361288398263283421597333315758753985506754417083271594874883051303286492214215913619051632320743719362096789241287001773069053932288140818363570789399522196256202016739562201240283735278490200465296060980866864202577908140180081718212421604133598910343325315489831796680278894544796074688611047133315555435249809799806330696523297364029344877394094990756269473787769464588103998526959868436136568335616540261942638550031918551173305627456658064939630414619101868711119277170730870562137783602865753426555550384578351988850641165353797993488401732774634319472449354180036237697693260649948890579439070034833253652513847075399955913574409520221424274518303890720776711944059188443996895708573587423640512169571772076946751543597728683727364726416889015482879622027590366682148353559995397568472229162130360032051385334391175147651335555170579996675787985436260901438116179083675317946353615918567478072952776907191935224074921361963277328374372388624705549448641021497254105132056516971633498607761822385819373494819689435773008405132101697940)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [5003421929949126512400920768765611151941059339690814598880543935663904836787193910904044771039106581023239227788918632357,719027515827675725542046231934036175865297321502327496212265901116779303039970407492694624558792166191054,1780225902381964561249887100850324638794256515012794491125911873130171499069457028721697656519783803143897620438014765311837872435176,893367225943223957482980318912702729765074649835441970835873394822871618959539508415020555140123428252868218022420007725615463164531435251206271923445149695]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 305581830105849759660605527906095386093075465641651240214096567327186109497436383330448529671460861928163402483193279681161284941952388770146072739704275051507529775502323863194485452289205805337712399931701046705166227336191306447496280308989863480292429252883976585592593625048770131612387081763689140896935288582266768013171486003023129064996724907435040070887834753095714341633682457502117065513511288886964823592068828622063437301772840609414707091848967070074504757015239717622072729696373004382091698328010346016377435281780896598266933217025612457293877990486176356799598624112173686941077896875897062983120885829050713872103783651880397148012039557742202778737200700658083484875329016047828609476547752191035824449783233453814338963502609588014681927438199604208204600290266736117065874190249662098238840206359089950882485162786834670122118294122799026529343762565002172670907146480566427434194013956811352340682615359572179451195253031586859141993432271370257465773357510696973987384822294763434377615568644888259443703954199809000501243888093496561064364795917840457603908729760234852907925422301581675769579471514725298959724497518765004989992212867405877499592304197080499584568209062051349283336612191973209144563504348658826144765423985247127301893975207143928050608958891080494467272302057299361970524272620005104409319510841825645851444338371316400961626887187637598236561013799430731716423236433792887082510480040104318309412966171897623537002874816482570618578114587587828648194090454510505430372678074392923409959228213208999271487461599024462971337951612544040646029438278731109320428321020285589605479812748450965324769634325866700089435152289784169623336404937086809667260874876708798178529322707976906984721679957388200824559078150345808510279803103328620217717552293785191663744035963034590710322414767453903175010625314186900181939213940341758084283004017615645649202152728832925641108517596881687212125302096756952386320818558716300973334397494282895426651172310828104327864661113587358446376336670489698612421380390655767691643166654712906644740978433939287415068618896731950897759122430301395151578028418145305289997676783831068083196255622859159260009844705788959687022676791302450413776144230617766628268705568031415143338404174329841052199192498591725576154693245305527693572407276058453504925425336082636205380837466381883724655999034842851089292824127194823873719637855927481068866357276390781991587825407777317099706539674746606809902972347982555336339211596439739806883053167202362886890296725754997203070521237515754345660872672599180259341430624991627683293176912336659361099443740309780945901239789523443706504530230650138642472004539644014736907442069416996552935952018655167086247381677160241)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [11107034380588329374762305537542952442760278222,719027515827675725542046231934036175865297321502327496212265901116779303039970431671801564883105244885456,679722789401933321092136957481394060270099613195532678790376402736138378407036860767371233984042382724478605673476561,719027515827675725542046498730770464871680395323665196328714064787164605927248695968168880713387491832299,3238212052350653812332204361993069629364770667379049489586854567808972456787654771095967504799983582695271559014733951479,395289557171710670450708670662607054093966919142233657321978437911637514664972312429888043888877007002190134588322303]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 14789379999311813797500657952233077360121683433367721506304947641505884800479405097276210238274624055451168472773133839523777684897922356503857468011498386039963153023047958706508276343065194263012372201484082381902966460730354103081276625011235911249339550352341889141487563704724855576076755661390932159697411455445333447239165667634410025036019849180899469459522263354651195103364660130786879405564120313842005466222340546156040398449885461469144049077090112116545557162864607300914288880637796796518072932243138675315829431468342009318587739812838734611877622485287921822646956493917377661707606301277342839756476771318928834864422016323498262526596456588225598353657114238243248879665992440934468585426213603808130141361263066679543254041167530011877607066110183851951549321971102427519407058195405210952697742488537178858240491640407913897372706278808102395841451189490367038375412809204089499745305658210703064294859559449598162594954774295586440517799179419330938165544541277179721272909850334717430495954839656944612825856721177783031277054738197881032127555699236390918975797997339364221540972732509314911414218601148361043665129577825867756407777525776514252613042244043327977958151276259646259653788784220774157948583836198768988375577986500102842375310790348962235548435968102170493559621812253202506469731797542810107863707011745219274478804120686255491367773238241835854196071072358781564335262370024339509064938631756593771399143949906318876816587381712149418395605531617562393195149025401855659972735278064717396438469839865825871195493810972448203344083973015882139063025919870738559948737914652050467175139690264060869418641730847658701340299290416637557485918960494446576394013343477465695456692503719217071904742460358206026857151322778391807802352117934436632680465452241394328450653512690340247941934472556834714932952741475596008544969555416359499452713542517263162975875751679480029719391313585348815884205829540303034340205937230947229731452578224817449305388959227842926542372265844577120173581167791776891641169110387394152699412970873848618734135386256406455937647894637052311943341307039504464115258910304436478619284724641417005903708637462290675883444458269528622322958075442012191034147881738571883169143222277978850914758608574029001652864257117750016786773815516304725351556391476093411157338007843297263617359562106289986273090121517068513363902640047950753550230989111101072817057056809755360320930634510718716276274383753797055686790472228080124243114251123221093927117230369692947740864896334327942777367740950543932550978201501809890263586691512358124008903689320817661916958329076772785151562595473825671966833554189124353641561860496010386277926637389441756872140717253651884854220446194619172836293626296)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [2562385147831162818449655996457207319823095615518170877813675989040737690334970405211761171202961412270463372790662804282,87771913553183071965581815421635275374181801941202086939973864882419348515621387633385574286961521481,11419337370171560594005867631253250944797520715,4660951431707867741017480133550806818297983491448202958896736502454422215528806397718685561225196848069849932,138078580090649406911969274672449609022052897737464556049642330328210415494171850541258649840756503377,5124467356060794516985476131077036402756124538094590304145213439762535586887352471658070530216729258886791699403552961367,38182514128554680323515753916540029509306437697903407953969640858723403545255706316965199569712559291955834631002,4660951431707867741027427387525295298080519079799360863842305563622171434890757773248287094363738260560261979,4660951431707867741017480133550806818297983491448202958896736502454422215527345965187183056976029188966429536,397747367876048603838526324,405140058720809290253778296226855577642943327031063673185631569904706957512652039312945836769217780731258624708555728,26694136973138362909997292354876371,3318907361040869705758951802690400892050991735038473610736693820659359395943779326873677298131071632797422894642836386778,736945473765098159226505918404218640084869445564853743711496335846410643280752407126649876556515597464566,6037057321083684120383535269302957916899495817053836840890089774635761318458373006129035490481023514421867519]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 28401841244069673492163612233807258565622001447359560577520273225189656260166210843212410073602088880129394687344300682162726475794240183501888389744477717167882272487610759132509184643597814198018676673936337905350491815258885980443467341328574297726436396718588471001775934944813492132797930963420308273939223361205536411985594130212142378088378655196512719927940535557206224181161743842299514191164297732176823976154578338793129076911921952632302000613850104654540313329347869916993269208584190213464422374972110191401400420063251497182849916311528261593054469448974353121756845985003024941489689915825544367273019110044351894635720052726978551359352063571615644911670791620601791718347237131565343988278928586666145722146539328257724216737132553037574481055121918469553438894484488271545407534635326980953394846012576017966589916905545972652385269439024996027891776605155901445301681435211446342110325875148703992226613011455427866618707444252392721028844725847267114693406310829422908694889818412612368933787664366499248445259542916068792698690915579976053744265451181562197230758937426008531277979382925511287313174260752637366639350091654140455627926066308599962105359939135353440708119109159883729256170796428966193855878669534746634043507623759502197080493048863786549226726708873190719400322924056682471541678879646598708834722352567988279943870189753977389204463967764509812676506762028903730844871004893649681506988729132281540574599410308398971427055269441931918377762408546380511420011295862173460377916879097055612785357968203904501042614785406580110019191561504141466800755110746557362409317415042864976075643826117273532902323462551272998808680061111473229465079546286521880295526053534908089601449679291805310905353418758660739318498819955507579189861782343842253520506816683529165294959764920674893227896801060736112455028691886463674612275957446347425396913081289170046487289360330882479716051703956127973604039653946268385915375168535058296189345921675596097489803096971759013568718116394752303433714803580422390067748383661095541484305782359887066392046104687782376189314492610099538601807994458377011259870385901604012321642488502823719073124748476986225818670046738490487948890015708992066890686255357423958280974194431899243498981850703615059660921931249533938837056711271925280536067124032729649479096643244390744327581351658569183833433727063556066068802958530247739902479331914941120542962177735746455189850972331275996213189945107719076739115806231936090850513180165448597952167401458352880595584195952706761411565200072431004921607650185929764735179197014016065517237009506701288695260322287280852050962657791257342892896462943069485704298876743478372689497594700557015523800925844204406742506549958562458522391965711420564968557470180507083908698232912027451327237272657870073425989077112)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [40242766921588976751982916153127940,329669314608361218967845431165408785417,2700651025271695108202441393321888502428683,233962301564954213651421275944488285547,89959164277966083889954317648752896739534971372095299376399635488829301514820763556609087463984575882,289791906777763158809924283651164091787,4660951431707867741025438580343222749539061910812511722887551496479225845657595216846320924363343650929882508,434691563368105149662987576301963287996753131483912758186592789957891248841291282821070135498179266815995242342364562,568963797815901823854672867865088722936765562920923212754122403038106702294250978967877380284528822695369,38182550829014213366999732864019565437929216678898886457895801502523117080793771961721547227031466919135193183690,38182514128550852534415197254048209455497080761943678639159465784837355680943314329088897675872127270136599131596,74556796699004270321168917518991200827972625293947915129695991663511182883602023992423907491763608116518732281297,568963797815901823854672867865088722936765562920923212755949369380308593480991305671620169777515855984103,4660951431707867741021459508688377858374465766612107162862936759093947094722436613514977334982791838415566329,40989505224488168407763429447063013902498865045737666979104266477040618856370467968781422620743917741298193064618594622617087]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 1190041950365817033011680988448052906475710848744865862624216903219465827362584603064101671410195735193564599637616294086281937569758822934570230558407431272471251826359206129799769732584414869886592834212757188705974549251167098597604733707670804350476942470597829976689952911927618040090384235497741692288728620886929679620243139707407838549773206929749587539368057246329062567135012462621713692982039979389585523221687107831153787834292605849899702166556697082247117016429308646391754200343227994759412728619822870343411252217557808907280579995396041417101895702317916818536814979293067515008626451047380725998748893661381143035198365957258824643177017983025190938064027967835324947471745693411250051235383293449246051484456072488680084327110983268067065904392330787206341851825606400642339813706329200956513506683772871567577767191027979438713650260675515700698700728187690216382403756245275995390099021791596362753457902120739086402118115145982248050881747927993684229361690392267214012777620156234089042246387197213759583834587924398882504636745253645858136959016163240481759807347183030704623168642559925866390268571289729313262081797180884505273402582698040733052027476783623058542250145864786909539629895012659800165335690449050446204205739151230938127696784853554631536663788437709713525750323536807006879533988989511842276387421261426563537506262115957283692226932078277481573345328012222606796608720009042907389647795753862277243506153950477526417106965680329556047061122223322942687233899795460956211006073947634944386476501967461421024643292347011390302017091253303860889710542396503602323432675720960291132588880434656355669998500878537942933514851552893029183574380577465556136782661424700751146699117506315378472097539502847878934384517115874564980965636484589204522846813328306807555498988984351418058233920644426559689548748917678145253814606797844904831088742618728178767228505713494075068872617072346830060714757487730376430023049616935267876179887266978451412729715510603704721990816657788364405016908727454121988352398568431891417649124797309892415559524108158264572732009690581816511683841000163048520927295272119001858325827903846776644296442362806008432236260475005628540635833095138667843038622257357726968459248649576447108760803857169325322432839973838506639779650312100944907557776142525595772108472019780791886301295612109426133278895709057619240144666020516695208395270604974465408283130875372769964929902939649863440371807354127373479814418943150855217343153777237935613330825634201954903052260284686989047694043376054393656879809307169974521733151975947695579543117225229204546585850064917923781447664880122423890157211399060115927328666913530950980091857719709345259176448503152478835253460472444197018320868479497415890688726256169166943873052426644522273055284925352030401070085222886553506899247244652025959399557234)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [334985658634514376574805911455626180112,171958756401414012819394611606015815943410695714760518380571707416488605494186417751031801369453650997770907809326306734842689041,7405826668992391340346961985551715038307922560545332508179,38182514128550852534415197254048209455497080761943678639282071420629250511650374419428613573480556983222506993173,38182514128550852534415197254048209455497080761943678639282071420629250511650374419408806532851990898824121005590,4660951431707867741041352438144771133533227838696991984418849952246270271323731200922251208859964508320413207,4716002118273402929695705347708637719189366118835520436319681167370000322316170030636479142871230581456352792,38182514128550852534415197254048209455497080761943678639159465787760537377905580070692497267877868416749191411229,38182514128550852534415197254048209455497191243810058743410117272404294507773265332559113412944444905551516775966,312791155741088583961929295905162931859432085601842615412998729077794820503672082083041908925756262801235314028426783,5406898473400205948176042695677211274809680935821788572607898642710399895231636446682069221344909853431268367783799404064,5527941436435529824152901702899148126589429975085930926222614535982708801997138889648658208983272884099249668170054743585,661253098997373405133592056877789067375949871713260220575146458155783355833618495593627713294557388431164497014666786,651402597448274785330522296852753163924679936895643858908159384804721925390744192940774146730836159520962840017090083,646477346673725475428987416840235212199044969486835678074665848129191210169307041614347363448975545065862011518301732,656327848222824095232057176865271115650314904304452039741652921480252640612181344267200930012696773976063668515878437,568963797815967010500981505539735590457075649629826787385977078480113725141153872815481616901105883657767,2562385147830997679816124792055094737792467645250294705459994780406975083003637623496100388299080948395389525335814026792,312791155741088583961929295905162931859432990669292001226015803301171772145675593421625909351607476990063831905580585,5003421929949126512400920768765610654617822929904172443498295788843064736331043113556327330575129687863742215255543100970,79967838809715181610922052839616897914905537408721923160800733750017374572594613955513666214081905345092231738923,2562385147830997679816124792055094737792467645250294705459994780406975083003637623496100388299080948395389525335814026796,41649088418933492988540258245760690207506811781426164657647707362298879290848437860219804466893731560040137413648514396829229,5124467356060794516985476131077055798848108086371661717139106194827764047437269713854040878971918958110049740107695633966,568963797815901823855522881848979074490649177258445926360206033220396180003935193835650091009139366016559,4660951431707867741017480133550806818297983491448202958881770725688153769646400665031670823194011885539276336,41979636580850028683162940884477869626232372942825827445886647441620182247102843606714117639929872823188604844074270137103921,38182514128550852534415197254048209455497080761943678639282071420629205910161971443594633680616261611054509962802,38182514128550852534496690630134287434461826390785164605757043621272758086716995138377221942299227574001649956403,38182514128550852534415197254048209455497080761943678639282071420629116707179183235689764359170921093053471110708,312791155741088583961929295905162931859432085601842615412998729077794820414469099294833756463589190908735774582224438,312791155741088583961929295905162931859432990669292001226015680695535980607678589604324177850678378492032219554625079,312791155741088583961929295905162931859432990669292001226015680695535980607678589604324266984779649136581215931971128,38182514128550852534415197254048209455497080761943678639282071420629250511650374419408806532851990898824121005625,312791155741088583963464732168546836768119786153774668682245260030679196112018712519353719833130230960809391109027386,2562385147831254558394294731454777888138207396122881803614476307692995631783461857033916871475371035808862615460175263291,655096535529186767756673456862141627718906162452276959418067616733087330967661195589475101983080775555469393031968316,38182514128550852534415197254048209455497191243810058743410117272404294507773265332489776680895809523920127768125,315254232085284384550766817491281539270110401590961947420230082206667996195091854429212939374211018573153531638953534,41649108596454904383691460259188613271910321633907750673911282766863660214307875641928771559277556136938119755642088968009279,312791155741088583963264479304386743178415427268288091489797781737153122461910400281178477140307293346636217941341760,312791155741088583961929295905162931859432085822738951595940892849303412640533671453727901656995670671014465519072834,38182514128554680323515753916661424071228725970257535083753277933845273496257341115101968139783579805360177919555,5084119701715686570271008768652115243056574543098577667539457970383009420300440495493877931971409543894263946323607795268,610769278558242982470648637310120654113713118420196446401349548888966759327410561162240562990119175319235011834656325,25077355767040583982591027919757774264110868747346345570758264836078411838263172525176117732802510463554151496232354971469957504285390406,5084119701715686570271008768652113751268990522384813301791413083685194016429713744611863690696836277828795185461469492807,6344158341140769291092185309910474397099979724126312548788739506531587848045188967358402805997411820413053133236563159106236840023087736176144135752,43053832352612771004423300560426269063562647445694064700618207849909467069246275616285479252165090431403550667523174682441289,4660951431707867741017480133550806818297983491448202958881770725688153769646400645224630194627927487153288778,38182514128550852534415197254048209455497191243810058743410117272404294507773265332509583721524375608318513755723,20991059131031532993053694296515336091995894949890414227128275595187231196934175779390282579736695504819029233831738790229580,1419778842146258629504693256938611631308378335089828530479010308195337691282216524916287907419851942818291197087272951061939384071757,625545331550389955686403243877252003670555013052311364534476249097640860933547887077105538332444324139880146511443534,171958756401410318279095863677053633265630371429502273348303522879662651851599664202733040431734575048051299764681779918911157839,312791155741117701465498829387242374925991670004010217110631178430950671792091322187663103206994194873219212145440336,312791155741088583961929295905162931859432085601842615411994343709387617738287634972635031362069828734797093389055569,12357666999157757583451770968729097576555252924256359628285665902273290947614141436176413776677320949311457554475290071620881764407424595,660021786303736077658208336874659579444541129861058175366773147555673047720132228849994875561740719426934408728393300,171958756401410318279095863677053633265630371429502273348634847159041555496679828780483005488710214690857213882785703521023014485,20991059131031532993053694296515336091995894964714516410154580330262475213629454152902864224763019409470026237856673259697751,4660951431707867741017480133550806818297983491448202958881770725688153769646400734365985020190164258578871896,20991059131031532993053694296515336091995894949890414227087832380762598210922428546033880752310697032056202553624875854050905,171958756401410318279095863677053633265630371429502273348303522884600169957929643760807790856949837896025697960506952631229462106,38182514128550852534415197254048209455497080761943678639282071420629250511652368504840916752052806907777253488219,38182514128550852534415197254048209455497080761943678639159465784837355680943314653607451334298854053292619707996,312791155741088583961929295905162931859432085601842615412998729077791897009742904977325341120765054037975203934484061,4660951431707867741017480133550806818297983491448202958881770725688153769646400645224630194537835703128143454,38182514128550852534415197254048209455497080761943678639282071420629205910159977358162523461415445602101109044831,2562385147830997679816124792055094737792467645250294705459994579490628808219503928326080602570042990208162863930799142496,41649108596454904383660103832798123998042638224477547027255713585943985212908093544953685811786997219494589538083547214100065,646477346673725475428987416840235212199044969486835678074665848129191210169307041614347363448975545191971598519875170,312791155741088583961929295905162931859432990669292001226015680695535980607678589604243058115784086093378629742474851,38182514128550852534496693614073705893181679323078653486682084224009662870803299781161083301256209649201903154788,4660951431707867741017480133550806818297983491448202958881770725688153769646400665034089265291181089179678310,312791155741119941210241056084295739518686149864227689119104121212754570755647284973912276532603358606278884665177703,38182514128554680323515753916540007265464617903325068714576808002180123068816582395023729864174898287534852388456,36030112684216379640559203147342426829079766168829131211231060726170657687422216932094718690776077239346120734173921424815728,312791155741088583961929295905162931859432085601842615412998729077791897009742904978136677129873448269425298731284091,329669314529127008577261581697711355519,352696994632603820068235678191011996168705207875125778027464358706458354231265489848610656925431186301989039949310775191710840559,312791155741088583961929295905162931859432085601842615412998729077794820414469099294833756463589190908715983372924662,4660951431708335000429169179265137605647536365151985927069370006242263913705812654120869437091763653550651383,109644420801013191209306837692811489027713496250134211304231570946518878507615146865620706057192060920,75909557226681997793129050263297890616995659173396464471741513752355996618539573379568473038200105233396034287610,41038396957656122025426022467236847349126223478020904595869276977716518211692551292021902580228416806133549873149,1952132777507995343105564578889306138017369965708122076792782916427621510746555961640339003045035027141134255325889376261216187561983]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 239073681561452895236008276650063308759895483201846031471625903760560065786148359473054930846513320389946750312673447490272532364558862120908280416884743875899897013367441697975960176206735671968304919646355311803184496141436452445816761210630140930174330802624158089793926634169964828332960851580642503156962836479043021918574763441287044821509619473644455773972444522367299838168548135862313589052921288515740144953338329082061603009552136138849426595971011475298234703469847045164508858938642788042174345715181244597577867133963095094003953917485527131001155990218222195001281351411090028691429656681928794405201678722159556345925952909791080720167868896256569951354494295968834265398108894896379091816343832121629531508596479310504784750131652064713471886230460232495110281257896909575081735570224955535921638144306497075483726209003232441686866130913790486121931669640454190507372536512277696482925888384877963705504543541462435317744092524799429543499749619381845767793454350178528788032358505972136672295153670711789952847084274176803218481837348865636454576856006039029996857939047622630570799807364454302466659678945620711920279322592261651392725298621797006413596957715189427441612475591268922761991265490684761177042636685381425243568449090264949446881942119937904604164581525813672005042430711750780178501017666936176251154338014930905116082792529067417496644220420220648669637112356482830272491895400357704278620547734065928676406621572653643089004501515971118226529826458730976221688175941178947387114047141141052482323781343291369638256972721783610202615660950665534608526180987918135262511653921108686586606244162621811540463072655941016103343037568634530087593546026050676799140873751021333585959570350538060612054543383763177010066740099502322546652813885119896950611921994413777415237347407785485934958789347581447027060857093385943846680566487524335650377771434335879366262496479645873826412552266933175387855328167332010312459206852995546673274299634277244819762762556818546368112787966311213428043224212530250327600674635703759536992275583490066357267039472888603148792949884855971907185630314798861675349951952561404767583415024496615310258902957973588088626194761104374489336745066690444061612405618123234333051269948185307710705367474263538038335293129287453097527555763224475502758419927932350693932206576746524843489957406565307524668986372742070299862256657731241542009344779241832044908682921418868773971321664145753908396161769138755615777691948333611568483490399063391783677073778851917561968581231086619625398498643536284074284211605111213964488444631550571061259688386259774666310521648845379483252800959909474494177185644684697962861231886820834042330109214861274591343203190053001928829402240561575129870472157883743998795254097328344709927692873150611972622010691393427217054528235458947129600036834783490137072524623202173436768518027363126822163716383240287747938366518792768497873343368289163913827616869754730075052068983155134323578145410202558435281572534212148612633055963982458048281849307079656220018064940234907805909471762380384062412703777234912151571886026099502856970075795722038178366811796564036112835127049277574366340784847943121315625502662687966831555198096368329086948)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [4660951431707867741027427569746847485837516108639176065073124158206346634630556877158204540647599221118187574,173312846941681961609459626089224302884411545146134591546621426626814550128966324780146497526476347382791968526737502999140219024,233962301564954213651421260540050716904,312791155741119941210241117191395654415697699055809949880971402765111273992409287677194418143186171382886946461300973,233962301555014425119827921705714104577,312791155741119941210241056085290385991505723148538453615397762892955483057241980408793204486389677600303951416244524,101247788698507840752954128421044099488370654584069182905399614,38182514128550852534415197254048209455497080761943678639282065428106626789605999916222971095210301304180492581204,312791155741088583961929295905162931955774722791830575416756980167725461064439516561747759897382755625130084354079139,38182514128550852534557796237897253664463334455950448883073565268678928107437544952748703083106084321295541057956,312791155741088583963097479009535665656373129059741788607718597662101652672925016072321207578336522898108766318868901,312791155741088583961929295905162931955774722791830575416756980167725461064439516561747759891336798289426037354903975,38182514128550852534415197254048209467257656590799630788178342305630549446342714180612934390700895222112268171688,312791155741088583961929295905162931955774722791830575416756980167725461198260337922055950006083259443762998229973417,312791155741088583962029473262893846978086125451840473836923025305840113510561317061749217212538146328818007968692650,2562385147830997679825694548046116173057008675971281823774029082287881699837724571975470598082683516141699988395428788651,4660951431708335000429167964941439112596113329713248415400508539020953306396802130505940400724861944468715948,2562385147830997679825694548046116173057008675971281823774029082287881699837724571975470598082683516141699988393818175917,4660951431707867741017480133550806819733600658056595555197551550980291680461757102125602342614855371376933294,4660951431707867741034390034348181616773657993880046944070653668245208043730230868148135450094578131169032623,3046560694211391065443679110945971091816862815567505556993954068690721266091092322346500166962924367579306966484951087536,4660951431707867741034390034348181616773657993880046944070653668245208043730230868148135450094578131169032625,312791155741088583961929295905162931955774722791830575416756980167725461198260337922055950006082521411857269123037618,2562385147830997679825695582677065378611466922839129825927628015459717533648924939654355669827793756771230012721995037107,312791155741088583961929295905162931933542641658265865895431351046057382756611679505944771601806899495621758579489204,38182514128554680323515743968800269210388354396779386677600482973501488685400902618560286501470577976975638510005,24957425206979715608114619276869395184163740185129005522894471730714388611818228438483341424527161519805033524900227455236534,38182514128550852534415197254048209467257656590799630788178357272138824780570865683336555683172751268688970234295,1408686132440444113266234633020492543349792571952603500332516202423049686376739631165914543340334778494687168765046750793536720976312,312791155741088583963097479009535665656373129059741788607718597662101652672925016072321207578336522898108766318868921,40988032450143244389588342937727882482131882205365194015171383063346451009907408114270189203376414343933689394716605063215546,15992304249817780697832722699405737801415846453531626543950983116117559459024773574437276009454266687682566769210736633483934133127330235,24957425206979715608114619276869395184163740185129005522894471730714388611818228304662519398388009137803387936502899284228540,312791155741088583963097479009535665656373128838818505643752679864702797542342652517201627607827801701705232131668413,568963797815901823856676341503738101126507607765597861799981465193344822874501911259083104750357480323522,20991059131033336728915471490753074637809345009797567234377573058733677624171620823088522481857937048664047446140819827964355,1419778842146258633198631337823711652426572367057221589667495825687003031308310214821193750111860750079828259239565578992410943404484,30173936541778899665753434351063860432888059370022335858426887830237978358527368149448,536890516940003330119836369160751913285627251404561606806127981377310578425385217530214120537281661723869353852647882,312791155741088583961929295905162931955774722791830575416756980167725461064439515897133762004924819173237549061749196,74707103424301795180449626250548521028661818199115643546463759175817587086081992726766091634185074299824219732430,74707103424301795180449620282183920544624084981442450755561213427583741372265752964017390117060031878550649944531,13712256303568275628608622739254324958411187630185446026314597286825272138094737679170101877765497590754087028763250600894619431730606707023366175231]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 88190181497002205016544290778833021412637854182247192545201902099458377062308779963931425176530430634632578068800183918363849962248412630515855244911694355834247699836075548836800191298262556707754283239312849050141039194598266441378655695419012694515463045140954926677781007344869769167343388541824626726284322948759967623206923353293693660182521916616732755958360179279653951121529868989757206751939554511272828409395271948866167778805805673472752599078252682620963451222772342654164968253071980112840895671465208431747050500961206417531710168738965889993304224738412231339159736019854557765820158686991530034044581841186164717950853974416345327073621194465388437120493893950363167504493644398999078553044970087677703016722843183792476515605927346066650898750796848804638676531025934233296228785611801742876187605746493273859448780908332213862106530358749863366185680245580879395059545899730276768866132655882816709833215099544950503181607906109577111330159811541428974606433979345939930194972453069047921084212397751892319357324985233235197291048143568300197888023601211290137712743096649863269296082617606367817786825376320070952572008806356883849183319666816820403547789558155122879051271241716819170221337827956689687799980909726628077303862395444347403677317713080274365343689639023823540322204509154926903212734560348859887821687150762106261684407280478892389801080923356586202996378155586187589119345724759477180568599328246742055145249546960797035616421284006633107565198603730302852070914436894284331574062515326294068599309137834660351403084455136871415693387935179351533371871025836087915238517371798401962534909048657193722441723146568121110859504791030943867042802934576194011495722162722839589736792512594856269456281935084680489950754150100167085930333068236204653944123224491306715435398482098941388701820696152116344779556297226435825557554298336370315177967286235698203846153485485403663434751290760932209097266373322895052061478306144812731793134569313073060470687851710066064516484682349297104888890141656198519379433537378335635248321480125581419033785514934285929736989705122639829858517908044940703301449775461548802893073018993363116766732678079262879780868418931513056571132186198094846363435338045731292462428166145446096876598446525732671256182532645145851789317407089123734984128027981754227786745845431152264582323359992615454976004535469476445795814358826394972014141374361045341661903371763966436559357757207929659187851227139540030173418984474222968359206155392846878425352601036375160570784934802513912578985499542582222982821780768659064512696498841757386200354302461409891256752848290755951726900692707304646309368356085690200524561265860821898154513034757202942058017483398208082479292608724670578763367147938401175270032145212700116704350424736708708329617317470118416597310596492235743705474096335684733373939944851441903410961323718118800583725674787552589472821320574960231671100580957680994673496605776912157891756226562085339529177336381)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [568963797815958862357076167595390516674322012117158052601358917647372615446890887854763393116634727168604,312791155741108742486530203737350374874179660107122806115959258364620288024149914225181386231668428760317826892413533,38182514128550852534415197254048209455497080761943678639282065428106626789606000321900878565627707131188178172510,38182514128550852534415197254048209455497191243810058743410117272404294507773265332489776680895719432136102623840,2562385147831162818449656029669018003308223914443887853882893138206738364162056176660066279535392406895335679611866561123,4660951431707867741018475569269919138521533473123226237822334022189163009747265273750720849707539947537414758,4660951431707867741035384559307851884355005195769709972755001818537841259804835020332382796855260672090552935,4660951431707867741017480133550806818297983491448202958893743347101168526351595084435551153465679397443975791,2562385147830997679816124792055094738581706529110676073814073181534006978136148688256152789846357758277846850640386570864,38182514128554680323515743968800269210387360397010931018960965951659649486002603053302739006793313928014553266801,38182514128550852534415197254048209455497080761943678639282071420629250538875622472513886287059227405848313707123,20991059131031983986742506299562477532154625941743227341378382252989331722370301111759608597520571109888119176044417613150836,312791155741088583963464732151637057483894294375036529137697194667449417853718335731319889129105834057598938615233141,38182514128550852534415197254048209467257656590799630788178342305630549446342715803245327644424037833953668872824,312791155741119941210241007191951044836151572926254765347508659198646598998939668125422622445077668968509629098211961,38182514128554680323515753916964988329480815932167040246087285619551430041298361837239033534342944604344473991802,233962301555014424234258105368425577088,15700944332681375481074267654834738302412667523,315254232085284388378922991936351578978735118167045995762690813502837991070134325852912061414220523092932944069769860,38483182627598191940786495552306732109419961990686207315073304357801966028184190930886097671050513116283124431495,38483182627598191940741679267825636170315319756787286680572370833089392267802649984934442036521653780264270281353,312791155741119944218111438770005720994688725893714632650189760995615707274888625199797120926696088269324350830787210,38483182627598191940762051120590718276384740642425294777140686737077974793176557245493845095453353075808923662987,2562385147831254569593839696078012770791861579758419523157756333291953256104673108458156114066683383034249165156848351885,38182514128554680490401978732318009773047521053522499372244082156430271447124569003106298134832350012485769738895,38182514128554680690650763349903204015787715806897389271015941674922724271916403519505722496916000967653417138833,38182514128554680323515757894640134977159727982023048151001123158071869203796685319436039402982886732277984901779,312791155741119942577373009775645427254366084194042771141432366400069129564096309106899058839532616176832091720366740,315254232085284388378622598387572496372719784006133843699925946087150125175689518948093675231776142890832610958883477,38182514128554680590526371041171244895709416175429359975059361599261098285090188911882193463467439437799435123350,315254232085284388378689347982445024805383934723263405696398737562917744472141084979737123499681502531514388227144343,2582562669242649709599590170375178528335201597358280177459033909558498031122762169911910163289755425083920476555052169880,1073195599497202955196980613211473470517626385910766286961515736416084184558688735910894863094437185232120736032234679863822744529224140828293792,730777503527002170085902960238735469376101512768785948054501211357636134658076048532592254159548428514136025878667530114404361038560798152523763851953552037,38182514128554680323515753916175756848172293702527669607022869296141174698755741264612468842499393055936397556390,11630828274862150753441167958201116202333049024691257994136383245350254739111642713432855280555149969063526008815750669260986204725295788,4660951431708335000429170150540286408136336064008157206264275610155072866993676181518547492539691511209638578,38483182627598191940741679265882952444941482079525992642874530714886310473851840172560712251681004318955898256051,312791155741108742486530277070645522915678765771167588853573056217482459997854928486093331110612833002301779662191286,312791155741088583961929295905162931859432085822738951595940892849303412640533671454133579558420721109005378949069496,38182514128550852534496690132750342621793130201936683274347968554984032075648898337874125911335389802555611658939,15992304249817780697838880615689531919220407681594421005624759774966598437899041788303021345093303332808483855098477189856636679128988361,52380593884679410916683592069203912306901805518641684859819246513584432903782077861990888072998087759457334688406341949037636634348620267372497200069337,4660951431707867741020962185451968071732310384363960342022836302943149747004996119811807196981662528189873069,1408686132440444113266234632944337667666437310132692855073289937326844721586123148341571368576734666173583985040966989974937977076654,312791155741119943670998372166654005495804529056664628374553017850409105920975282264810009617593648017304582304676783,4660951431707867741020962185451968071732310384363960342022836302943149747004996000961100354299822004066434043,1073195599497202961289520832067325819913703633888335657543077788230174500134101855944700289132142655023420494206532058512055221682795203019258879]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 4669382884361912120885444804217464726209851563052894996601685705899937580648427796084270796705363930637008975423903857223477406763173899516349175182581563224923710346945782841041299635042541685839999628082519865511011325377418162860778791487963181703132738107167039517019124166619284321070642396357620664902194601007765259004146720851952795522132852126602542414795228542187241509971151215394486171174466020071241006581565712364394313858469867028923916572130464810761571704535095768227010657209531551928389710450429260687779284808844002291806214643450543109300101013406849415922725461895629057779595652231143120540340813667205026801326307144088283654137213323865639783884448459004693303585820979627696747874352022583599302059388265193364101834181389061555179565877037380816975604581103405412442376988412438682001387542237405488895959800930571109193005691694257007966755901165792341857250521099286718187938867189199295227754355566279595283153910601839130848653661542773989860749656368835243710455884695166834995561692884761713508768403145612049047543815288745091489891146389148970246432858332741718044639230101781862694699641221769945874326717350798694173456826135693034108344543295543594393780665180085864003674585572116935286381425101407855122859277049782244486754417302958785757008775685657164177102817500289480947203857377029327762046527482353169799235690203904953049957940906451849134199220727734874627490041257218524874264634438010956144246805692611191296588462166423047609529539416726843436246826926240378075367458336430567173266443049720237095302227494515623001987234726127003028703837547000163474780814439918315769287350169476759218450084751990564201459482618557564181253868407408869170844687752164212337302599981641890299415800983349745143250399469136172879098049607322490395960602094953071460201160170187595391919668142144454786982423330434970742723926853855154717862245750844036624302033712910127072222661203588878556277695383048936503321660888734074953466118150845527684217553597256264950729309880950012359257746869751709713921074244146118250606562616878770843018066674261126056033360877182789297016338672168470055389300899676231501005534094616053625359802468799793334791975446624813123934761123328578908803961463001474891974147677505894807567521033531599117470801475079492237753692772930145443273976799638093184535047156816289718382648929418034740852146029068881254532214907413097455442205090941166745594112965077109432036760402600162561769223066951455334333517085773059874023042029585062650107712951443839930980380195489596662265611941565514501569462095186808316963437196945839841840647174483208126334147074630203157779592557848571135978081250292290488013378235971700841794626086120281744301014453525322207159787508173148443421370283843698145750139163093500959559669336074600145342196857314534398835917184284816261394109467855413332074898919178479921291510583549527021499821108574861344705902706255422249036717399140503070503749368368960152581543967845591833279136586296566983262239749755646859284349)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [568963797815901823855097923028804696256385544966303752688334509636614959351195800898571820593239990320168,568963797815901823854672867865088722936765562920923212754853153856770159667791938803990446683242719460399,1952131423417455082543748780264962372444864298662000540126539746514475742551176207638351604440485077994725212878502263602345897212979,312791155741088583961929295905162931859432085601842615412998679987049486660408793176566137329124008240222631043906613,38182514128550852534415197254048209467257656590799630788178342305630549446342714424041474596848480911270762101815,341204372934844743830082226746397530510080000449714264853843765748117093078382580691759104668230080738571854306926091858339806264,1219712915979048743803635978132212076461117,660021786303736077658208336874659579444541129861058175367175127283985458292508728378493201976072286142808402555944405,568963797815958862357076167595390516674322012117158052601358917647372615446890896317834678450770413731298,315254232085284388378689347982445025042526133481286973923872114860710579755638013574968998652490634579720477729734119,312791155741119943670998372150739540417542050804728810789356768363630656719406199331570966745634018642635995803139560,1852315314429105747598925869638044815083603878973112127352676507460645738061309788868065804113889678591482878247037620704132833852909,65538393181152750258769103946965552260873834535423826153850063423537636270089206960180432221819970153606331612657,312791155741119942577373009775148043309553415497853922660100932796091797340997502444966090176066133168623001138216434,65538393181152750258769103946904843857991780501957592969261828457705061056368827600141313084015629394693668847091,4398207114772507318418181807370457889012659317568067753863330918952595788564591110668524856168121408994756855765447851508,65538393181152750258769084052943211218709564738038779329485695572482122926324429526262520700614970761818088259061,38182514128550852534415197254048209467257656590799630788178342305630549446342714342911836182241799215480414780918,4660951431707867741017480133550806818297983491448202958896736502454422215528076211165913472523850351321923063,4660951431708335000429169179317012461625854020701745728353262188960528866836019626810546434727308735629344248,36030112684216379952481745366112318737527836150461484121602065028768026732554546131978453207884654304391940209409740154977785,40891804032533493234227030160850426,2582562669242649709597129413120212222713136308739265628557147904290272374677594776651673190276294149505152341780021231099,11539956796952366162652439036654991555976543608613837527521988734955204913778399755782632990731489585268768962287490402895794769835965948,774433391252551955287644410579170843251178257962435534630405249917961807762911819209928006093848222036779075276060360168185410255484524362317309,89206238223511007090564326201017513351574891695408440924488214410551647616007948025558899767493949435285744752208529903298340124574439349826396975382014,131005322204248407616818922511166195131546189686372837763856901417979026435386808582872908092582664212905363285184897444314299860493426343423]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 282681852171116366511715923331568286308895641478309582238493440556864766357141265241549173287711171285946073283310482308448626093056933868022231048086803854926285310758893728030837604949849865373836957109571526378592287820231311999082932065188640949956897623757893391145054210467150056599843333824099263610983906439805588962443022160781661688152613029790421072435473157718679089220694658056764814849217885928224183514786454473265986731321871679792890878708193329184213125475316922173214767968628841828962005103639097744279268114243230198553403439503562337600537272617177361597528475851381717384905831213393667492635880597996217484422976007912470198270550868378240748914597694077252765513464451616028179950251684444958257630111013445455892028854452439494943426160226146501516371361832803218701482349501247416297709847199469823336263521049273475858289710888842705484698333397007272242683378345315639363740325785818863726040268052035335870718939825557847997579793078608515037710143831663058108344026382114289471929001804685964657283626308299437866982951022963575126000968552621084499458096661032018396009240762059719153538032900163631392912460793047796364086615162371181882820370346598858980368998182063915660746658280226474916552160486564960018712107003908259374638321785955874822187074834483657534067391138960238550023869165704552359079535889175728252549975601039056775985971521910659901504261325135695568822547279472171300358273242087339149117159686547119903870113407068782035807813956445443671723383113848837520361775118007954991513272827804975967865521897090935949585492469161217899966518942815207513620693078836124807212629604184065267525792193626507130080506523711403427819148797666288584199510805426880460556891270801561899330815888057150154071423536571329920535118791500043152186845654977183641459655326042316736515189525488767309652709389341213475901428449916184343329443577554319595010497215069193691439611629110310362407436045277301216317044728536824546995356500001992910637163377282398902661459217451092398037501294616213814706142483859141979352687726819427944405043164766799474423410076081559531829410243190988288732816449769791011771238560350705923857761272142235386622534778929077077765920364435767744701004798539474379998570740514322895651437202921247967173565239948956337729802743881373891718658359249951467987209151000979559165479544949474381738738956164333046768313264321798587137791127072084829475637284261129254451868687896638783113211380245521451785110139369253879224365460783920758553450409443742679645092693869390651473283492063485978158220642626955960385840716517334185101887225366603989304055993777471645929481866070097039871924363817157130112706001336054518340798228002440041124875391412369462302129910768953713361435611563073110766393659871542317411482120292865017268489788950041047002364362813318712365862111252927199072237321203642618088239382079736205)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [11539956796951374457588558358465932195529097861627667685611760847491374437781249333452168745339373282498591217181792420959816577978580481,38182514128550852534415197254048209468163607531117699464573877729694565565280804394685872544574939900348184247811,38182514128550852534415197254291057908316472582510792600629842358975719092442734208472768541361210074563602398724,38182514128554133510834563136305514671176232860486259485109911350164552181082322068300502727931041719824391716358,36672854840491326939714692990680584,68633302743629940101420743290565404226262901904084009448300221915751787459309877885143697259509366281,1408686132440353327349117741781873108876893934382031874774655348191069375104849888328545254098705605854461397052597996224083510017546,312791155741088583963264434478156040136003691199526319545122428878017502656227821509304489298293629098955275421990412,89206238223511007090564326201017513351572937561191180268415749820514607325079827975286529202163782890762412020428409938864132986270211229477746866503185,1952131423417455082543748780240318891501181963159405811419660275790818274186590022932107085153369734307096127888052895542624351534610,315254232085284388378689347982445024790550786614657063864267863241706183797186186309446001582306400786338285063618069,20991059131031532993060417085191179423289374898438623500266500493336901598264569605693718596047072712650625997679580353248794,38182514128550852534415197254048209467257656590799630788178342305630549462678263906481158582066860173309843193697,69453588600573953107326579569649512246498780680600613112792927253913051522372318202039699313589862268,127612784337651527384057209231939649408,142242973529066115066569713082400456578,312791155741088583962596885566993483521319535972109927135311737562328734612918427466424375489975870133169399460380547,38182514128550852534496690132750342621793130201936683274347968554984032075648898337874125911335389802555611660164,312791155741088583962263100925485154817493227417103945467628122400692398581230503917690823925757041138642991397846918,2562385147830997679827335520086462412227808638730851150763173887880343036496099946245114033043367339110596711479049830286,4660951431708335000429168086454588418299198212079881206275437302597806374095434851467862144953888480675610512,6344158341140905617716383011464567547913395392746088847727133079255804202870033040471816748364841072777232773849179360535996488298305888429958872986,20991059131031532993053694296515336091995894949890414227087832380762622730851083515298321589289011699621289116380258168323995,568963797815954788285123498623217979782945193360835949664571585774871343409410838747440257898535310180347,38182514128554406917175146092309722647608418500706042672350580168030175596914930427090968116075979960178494783486,94535326080625659557019423052776066774974730269410264389650279580992826861362232498404588429272092309026913994080487144978956622335622365183]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 187259467616260867608170595105774779398653319884808426763464805216258560632979740464792435833906239027706210673091527901981954929461770986406203391061682492441273491127343704075025548239429549057558474984819211386813116761390742014458297737948470476256397063837856647142796996444016274560419883552593149221724476133158331671536146652103646295750225610184375009581854469692654120917487899374438614578273771682504862817630026007767344594819362680518836326304743449198358446683924416279773506339815951103241441849731630232044408023551694056510245117627904512495535450496225441430828618822499449806808731478824549538573826524697326810188729867931299237628957439290551257836482859378376145196247551232582372942934665284387711945871837404190042629428684666121675686899114266685560544350876866205057610578755511065089536278304815111728976135450297768070789821728591563982815274947365227952494705872953250134219640580967482950453341532792757456126179489880815786275654009229168722593845758587550692018740473967707506515945977617141587435666757795328156479133538320028462481010065690872401114008294448968668314240736495857204516647039620499089516173669039325775096308736020965771268346937577148834223326964882083851129672905373725882812041453786228987008352005615895840948320886224518512276342875355842135186202368353246289932603016740567005718995401749983868159467634985539248700016771392775696581369188379943186729540077646345437625735004712026866533234296122675379560096796114650372505615790012899518741089223229428567541760721416905265031755999777778415902379388768191777007232987674261328529102362532521858855652548825649350084887884057732672596850358493427266469071967103935823631566019510429802671589116655025563329279408206409011936489468662445418252277848085995669210898535503946208791592187876271071843638368712758606613235246776115186862002887046532064617357203525532783606865831152432443193466660791196676464584845475756158312524059713528545909484169586645433555169056480239647892517754699244632337963576161729633836287091037236058758189058727238310510318040061651592624198308467241684967024999850212157755893037542108714510074713006195857890946704557501426936658087973984573184999438619216254898178844515793951363071395635342556798515948807739760660607046248432713350973500597230322290000808506409649281522074798771602892533091677438366285787971816273529346709088564483934486591408355935037323728979345683091142578092171801873871461067871350490651509708561256597824499895019055275243849866399371325850603603395048143212901182915009481744751154862747148489088657291451318894167003831167970834591699842017596524082922034807341181877929341445398136617978082611356510121137292123885237412789028718266106619106032168935849630388513468617711927827400178428209787876031650399946848745958429547270641856620818803587185402294619064450134664679380104982780515515242917705528187942244531846979479176576507730333188303663855432079645752045561405887531619057639762901226525706027333622)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [69453588600580418491836364578029538547722801923930169636788523654159099507567404674336409477932237093,2582562669242649678239881735517859979410803735195297753675594754379776361493300925943070278852462601500252694694479380868,568963797815958862357076167595390516674345049984527660312449284739849230314310729694316630041629261152682,20991059131033637342366059705646917995461792701793063943178442520573658687807248730926954464355304568535522831966370147713535]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 815546834292864884589141547428567169054725489280902115558658700303617756481193144336480401280836942151213435586190137610791715270569322555348604966782713326344808317536861268628363936651013871334940768939580711546376284625022363702425998111306621801275743675240374400346066192581264389505101097140753839337019941436892269406632391863654750233613026143698360369209232190264386346236782574150809132963375223280375137570142089420516785243571341823070970322874513507901656324549624860551517804408432102854272350639822962058614195926127147866920702974559734296410656504851924828808609337404623503730754152922201383055812581120037751108859017693231107303986917670948894580824333459995864913325114555616126311383054970353918835399162206213028664764702830841571914964204955604396482739008687944142107781877343372810650771646284935912836011812115413141552233604831045047522971780507074716378480362563522476332790172813955527116754011548253133576977011516886407597738212957789383323275603461641444806967755307338336525826934872488615832326799318883553419980908153116438912117040590131802560328794151581505063008804245766435945360640198985875795582979065259655961424036924544336098375487777402851584712267998942934547597319118123437581533270611339553909028648638374010340895971438060838435942573895137245152555110268275187513831234436439188354345178787777917757912042630820564776640158290788339581538545525067860274072433943909929634341477809674621889575320763559015388126516368680658148082694392034212295186708734933608752513179330230351193580630990795893003866266117212899782595997321129733132490220308972174254746631430273867632343452288617926514034817193027296785666893167184074259375289593457898640724022466066182476793903235048157506460813847152276702310510317035894889841221825309220911736270246226516628565945755516646977594586839219498113823997736812601196636234539210757566709511180678660101493034521717132036041527485099778000807442399656126746389878393651791602537158846066342906852283027285957927350864297685642312329035574112217362297681235270935263661348003766653559038555381275340813743250606798472065255897822546921349325873492070439101710516360503796680044073186659423304750246019481099921905850000739353277407917859341768557155624703903880385566328110705022726026792508953856033515101809772904134140989952992611015391708987521831442562832663546346284938152180212851743750848972505189157203640223674390205343557386228931927018578564787369899790067744566310229142369401599525342100592993856551766860734779144547091415435259629360151641253033237769513645941790804877265490429797626942491825144693808400014581450860108675903086741553950031275421928463041362631430152980905664491589746297646348304583350034182353003519600357)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [8478221264718500135163558540718089385878526611937928389819300219984422746428714042108058911490638]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 79 s25 16896 (Replay.Compact.unpack 79 16896 3691574993551839174283231800094394558884908013767961495238230200055378051226171481658402916864841977254095401141520661776237009347242886020103532247084725007641053128332584718302536916882801007272720813344828209608205452873136883852643369468667493558131253668183031375435479606470415887497230776469071942538573689894138432582551273363258086389047477864105979659616883365403195894662047441186227362364000881251487109976852332017)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 33471151037801232743981757980216988709712746607057373864999126730541155745800 := by
  have h := step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c)))))))))))))))))))))))))) 16974
  rw [show get s26 16974 = 33471151037801232743981757980216988709712746607057373864999126730541155745800 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 33471151037801232743981757980216988709712746607057373864999126730541155745800)
    (b1 : f 1 = true)
    (b9 : f 9 = false)
    (b13 : f 13 = true)
    (b20 : f 20 = true)
    (b22 : f 22 = true)
    (b36 : f 36 = true)
    (b38 : f 38 = false)
    (b40 : f 40 = false)
    (b48 : f 48 = true)
    (b49 : f 49 = true)
    (b56 : f 56 = false)
    (b60 : f 60 = false)
    (b61 : f 61 = true)
    (b63 : f 63 = true)
    (b65 : f 65 = true)
    (b76 : f 76 = true)
    (b77 : f 77 = true)
    (b80 : f 80 = false)
    (b86 : f 86 = true)
    (b112 : f 112 = false)
    (b113 : f 113 = true)
    (b124 : f 124 = true)
    (b125 : f 125 = true)
    (b127 : f 127 = false) : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 255 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 33471151037801232743981757980216988709712746607057373864999126730541155745800 < 2^255 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 255, (33471151037801232743981757980216988709712746607057373864999126730541155745800 : Nat).testBit z.val → z.val=3 ∨ z.val=18 ∨ z.val=27 ∨ z.val=41 ∨ z.val=45 ∨ z.val=73 ∨ z.val=76 ∨ z.val=80 ∨ z.val=97 ∨ z.val=99 ∨ z.val=112 ∨ z.val=120 ∨ z.val=123 ∨ z.val=127 ∨ z.val=131 ∨ z.val=153 ∨ z.val=155 ∨ z.val=160 ∨ z.val=173 ∨ z.val=224 ∨ z.val=227 ∨ z.val=249 ∨ z.val=251 ∨ z.val=254 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b9,b13,b20,b22,b36,b38,b40,b48,b49,b56,b60,b61,b63,b65,b76,b77,b80,b86,b112,b113,b124,b125,b127] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H4_R1.H1 := by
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
  have b13 : total t p u 13 = true := by
    exact unit27 (f:=total t p u) (x:=slot 12 0) (portPin (p:=p) (d:=u) (t:=t) hp 12 0 (incl (by decide)) (by decide))
  have b20 : total t p u 20 = true := by
    have eq : total t p u 20 = true ↔ (∃ i, q i = (fun h : Fin 6 => (19 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 19 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 19 (by decide)]
    exact eq.mpr (j4.mpr trivial)
  have b22 : total t p u 22 = true := by
    exact unit27 (f:=total t p u) (x:=slot 21 0) (portPin (p:=p) (d:=u) (t:=t) hp 21 0 (incl (by decide)) (by decide))
  have b36 : total t p u 36 = true := by
    have eq : total t p u 36 = true ↔ (∃ i, q i = (fun h : Fin 6 => (35 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 35 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 35 (by decide)]
    exact eq.mpr (j10.mpr trivial)
  have b38 : total t p u 38 = false := by
    have eq : total t p u 38 = true ↔ (∃ i, q i = (fun h : Fin 6 => (37 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 37 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 37 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j6.mp (eq.mp z))
  have b40 : total t p u 40 = false := by
    have eq : total t p u 40 = true ↔ (∃ i, q i = (fun h : Fin 6 => (39 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 39 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 39 (by decide)]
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
  have b56 : total t p u 56 = false := by
    have eq : total t p u 56 = true ↔ (∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 55 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 55 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j12.mp (eq.mp z))
  have b60 : total t p u 60 = false := by
    have eq : total t p u 60 = true ↔ (∃ i, q i = (fun h : Fin 6 => (59 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 59 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 59 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j8.mp (eq.mp z))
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
    exact Bool.eq_false_iff.mpr (fun z => j9.mp (eq.mp z))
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
    exact eq.mpr (j11.mpr trivial)
  have b125 : total t p u 125 = true := by
    exact unit27 (f:=total t p u) (x:=slot 60 1) (portPin (p:=p) (d:=u) (t:=t) hp 60 1 (incl (by decide)) (by decide))
  have b127 : total t p u 127 = false := by
    have eq : total t p u 127 = true ↔ (∃ i, q i = (fun h : Fin 6 => (62 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 62 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 62 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j0.mp (eq.mp z))
  exact block27 (total t p u) result b1 b9 b13 b20 b22 b36 b38 b40 b48 b49 b56 b60 b61 b63 b65 b76 b77 b80 b86 b112 b113 b124 b125 b127
