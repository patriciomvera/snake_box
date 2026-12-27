import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1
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

theorem bLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 72018481422339) (.fork (leaf 72022507954179) (leaf 72022507970563))) (.fork (.fork (leaf 638797008801739530532833755139) (leaf 4210947)) (.fork (leaf 4243715) (leaf 4276483)))) (.fork (.fork (.fork (leaf 4309251) (leaf 4334095)) (.fork (leaf 4342019) (leaf 4366867))) (.fork (.fork (leaf 4374787) (leaf 4399639)) (.fork (leaf 37933755179011) (leaf 37934560485379))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 33, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 1 [3, 33, 65] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 10, 34] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 37935634227203) (leaf 643768717489364360317315907589)) (.fork (leaf 4243717) (leaf 4309253))) (.fork (.fork (leaf 4342021) (leaf 8246941245443)) (.fork (leaf 21441080778755) (leaf 21441483431939)))) (.fork (.fork (.fork (leaf 648721082183211673325238550535) (leaf 4210951)) (.fork (leaf 13745036271623) (leaf 22541129293831))) (.fork (.fork (leaf 22541666164743) (leaf 13745036271621)) (.fork (leaf 22541129293829) (leaf 22541666164741))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 18, 34] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 3 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 7] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 3 [4, 7, 11, 19, 35, 67] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 2 0 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 20] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 20] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 22541666230281) (leaf 653673446877058986332691415044)) (.fork (leaf 18143619719177) (leaf 4227337))) (.fork (.fork (leaf 14844279480323) (leaf 14844413698051)) (.fork (leaf 23641312026627) (leaf 41233498071043)))) (.fork (.fork (.fork (leaf 24740152582149) (leaf 24740957921293)) (.fork (leaf 42334217707533) (leaf 42334217674757))) (.fork (.fork (leaf 25839664226311) (leaf 43431850270727)) (.fork (leaf 43432789811215) (leaf 43433863553039))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 4 [3, 2, 12, 20, 36, 68] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [4, 8, 12, 16] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 3 0 0 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 39] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 668530540958600925356459376646) (leaf 44535522664463)) (.fork (leaf 61028197326863) (leaf 4260111))) (.fork (.fork (leaf 18143082831881) (leaf 673482905652448238364382035976)) (.fork (leaf 673482905652448238364382052360) (leaf 673482905652448238364382052364)))) (.fork (.fork (.fork (leaf 673482905652448230117843501064) (leaf 673482904471784551806394269704)) (.fork (leaf 53331750035473) (leaf 4227345))) (.fork (.fork (leaf 4260113) (leaf 4292881)) (.fork (leaf 4309265) (leaf 4342033))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [7, 23, 39, 55] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 1 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [8, 16, 40, 48] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4374801) (leaf 29138736029701)) (.fork (leaf 46730922074117) (leaf 46732801155093))) (.fork (.fork (leaf 46732801122309) (leaf 64327134912533)) (.fork (leaf 30238247673863) (leaf 47832446984199)))) (.fork (.fork (.fork (leaf 65426780774423) (leaf 18143619768341)) (.fork (leaf 84114854322197) (leaf 84116465000473))) (.fork (.fork (leaf 693273020434023940974270644232) (leaf 4276505)) (.fork (leaf 85216110813211) (leaf 85216110829595))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 42, 58] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [3, 27, 43] (by decide))⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [11, 27, 43, 59] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [16, 28, 76] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 44] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [14, 29, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 13 [15, 29, 77] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 85218258313243) (leaf 698225385127853240133640929290)) (.fork (leaf 4210971) (leaf 4292891))) (.fork (.fork (leaf 4325659) (leaf 4342043)) (.fork (leaf 34636831121435) (leaf 52228882915343)))) (.fork (.fork (.fork (leaf 52231030431771) (leaf 53328528793625)) (.fork (leaf 53328528793617) (leaf 53328528777241))) (.fork (.fork (leaf 53328528777233) (leaf 35736342700049)) (.fork (leaf 53328528744465) (leaf 53330676293657))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 47] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 53330676293649) (leaf 70925010083873)) (.fork (leaf 54428308889603) (leaf 54428443107331))) (.fork (.fork (leaf 54428711542787) (leaf 54429248413699)) (.fork (leaf 29140078370853) (leaf 24741763391493)))) (.fork (.fork (.fork (leaf 55528357437477) (leaf 29140078338053)) (.fork (leaf 55528894341157) (leaf 30239724216359))) (.fork (.fork (leaf 25841275035655) (leaf 30239321546759)) (.fork (leaf 56628540153895) (leaf 30239724199943))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [18, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [19, 1, 49] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [21, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [25, 1, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 2] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 50] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 3] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 51] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 3] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 31339772715047) (leaf 34638307647527)) (.fork (leaf 22542605918217) (leaf 732911281978543932467369508872))) (.fork (.fork (leaf 732911281978543932467369525256) (leaf 732911281978507899821858521096)) (.fork (leaf 732911281978543932467369525284) (leaf 732911280207620468745741565960)))) (.fork (.fork (.fork (leaf 4227369) (leaf 4260137)) (.fork (leaf 4276521) (leaf 4358441))) (.fork (.fork (leaf 4374825) (leaf 32438747504683)) (.fork (leaf 58827026571307) (leaf 737863646672391243276268879882))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [19, 20, 27, 28] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [19, 23, 27, 31] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 4] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 24, 28, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 29] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 53] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4210987) (leaf 4292907)) (.fork (leaf 4358443) (leaf 95110776053797))) (.fork (.fork (leaf 95111849812011) (leaf 95110776053773)) (.fork (leaf 95115071037483) (leaf 95111849812005)))) (.fork (.fork (.fork (leaf 95110776004621) (leaf 95115071037477)) (.fork (leaf 95111849811981) (leaf 95115071168557))) (.fork (.fork (leaf 95115071037453) (leaf 742796666782183246296282071052)) (.fork (leaf 4227373) (leaf 4243757))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 20 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 18, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 30, 86] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4292909) (leaf 4309293)) (.fork (leaf 4358445) (leaf 25841409253391))) (.fork (.fork (leaf 96211495673871) (leaf 747768376060085868192602570766)) (.fork (leaf 747768376060085868192602603534) (leaf 747768376060022817247728025614)))) (.fork (.fork (.fork (leaf 747768376060085868192602603558) (leaf 747768374289135386171611070478)) (.fork (leaf 69826437963823) (leaf 4210991))) (.fork (.fork (leaf 4358447) (leaf 32439284441139)) (.fork (leaf 63225610018867) (leaf 31339772813363))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 7] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 7, 55, 87] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [23, 31, 55, 63] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 29] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 57] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 27, 28] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 762625470141591779518863147028) (leaf 762625470141591777869394378772)) (.fork (leaf 762625470141591779518863261732) (leaf 762625468075538427215415115796))) (.fork (.fork (leaf 4227381) (leaf 4243765)) (.fork (leaf 4325685) (leaf 4358453)))) (.fork (.fork (.fork (leaf 4374837) (leaf 767577832769376733023948816406)) (.fork (leaf 35738356228151) (leaf 4210999))) (.fork (.fork (leaf 35737953558581) (leaf 31339772813353)) (.fork (leaf 31339772813337) (leaf 35737953558569))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 18, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 30, 18, 10, 58, 90] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 90] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [27, 28, 31, 32] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 20] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 35737953558553) (leaf 31339772715033)) (.fork (leaf 35737953542185) (leaf 35737953542169))) (.fork (.fork (leaf 31339638497305) (leaf 35737953443865)) (.fork (leaf 67624193450011) (leaf 67623924949019)))) (.fork (.fork (.fork (leaf 35738222026797) (leaf 33539064504365)) (.fork (leaf 68723570860077) (leaf 35738221977645))) (.fork (.fork (leaf 35738221912093) (leaf 68723839311917)) (.fork (leaf 68723570810925) (leaf 68723570745373))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 20, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 20, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 13, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 29 [25, 13, 61] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 32, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 26, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 22, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 14] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 62] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [22, 14, 62] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 35738356244535) (leaf 35738356244527)) (.fork (leaf 35738356211759) (leaf 34638576148527))) (.fork (.fork (leaf 34638307647519) (leaf 787387293610801321311109300254)) (.fork (leaf 4358463) (leaf 792339658304644127970357018656)))) (.fork (.fork (.fork (leaf 792339658304644129070137081888) (leaf 792339658304644129070137147440)) (.fork (leaf 792339655980340863884071403552) (leaf 4227393))) (.fork (.fork (leaf 4260161) (leaf 4292929)) (.fork (leaf 4325697) (leaf 4358465))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 23] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 15] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 27, 15, 63, 95] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 30 0 4 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4374849) (leaf 4399639)) (.fork (leaf 54430456635395) (leaf 54430590853123))) (.fork (.fork (leaf 54430859288579) (leaf 54431396159491)) (.fork (leaf 55531042086981) (leaf 46734412128261)))) (.fork (.fork (.fork (leaf 55530505150469) (leaf 802244386511814691661852196868)) (.fork (leaf 51132995575877) (leaf 4243781))) (.fork (.fork (leaf 4342085) (leaf 4391237)) (.fork (leaf 47834057990151) (leaf 50033081294923))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [35, 49, 1] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 42, 50, 2, 98] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [34, 38, 42, 46] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [39, 43, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 37 [38, 39, 45] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 58829174317131) (leaf 817101480593356630685620125706)) (.fork (leaf 44535523156043) (leaf 4211019))) (.fork (.fork (leaf 4292939) (leaf 4309323)) (.fork (leaf 4391243) (leaf 822053845287203943693542785036)))) (.fork (.fork (.fork (leaf 822053845287203942044074016780) (leaf 822053845287203943693542834188)) (.fork (leaf 822053845287149898848545570828) (leaf 4227405))) (.fork (.fork (leaf 4243789) (leaf 4292941)) (.fork (leaf 4309325) (leaf 4342093))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 37 [38, 39, 53] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [37, 38, 39, 40] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 54, 6, 102] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4391245) (leaf 43435743043599)) (.fork (leaf 61029271330891) (leaf 52232104534031))) (.fork (.fork (leaf 827006209980988204657079271438) (leaf 53332689952847)) (.fork (leaf 53331750412365) (leaf 44535523155985)))) (.fork (.fork (.fork (leaf 53331750412305) (leaf 53331750395921)) (.fork (leaf 50033618231379) (leaf 836910939368709852820780105746))) (.fork (.fork (leaf 48934106603603) (leaf 4211027)) (.fork (leaf 64327403610181) (leaf 117103961743429))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 7] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 47, 55] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 47, 7] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 47, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 41 [42, 43, 45] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 41 [42, 45, 33, 57, 9, 105] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 42 [44, 34, 58] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 42 [44, 34, 106] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 841863304062557166928214392852) (.fork (leaf 841863304062557166928214507588) (leaf 53332555800661))) (.fork (.fork (leaf 4243797) (leaf 4325717)) (.fork (leaf 4342101) (leaf 846815668756404478286534066198)))) (.fork (.fork (.fork (leaf 846815668756404478836625424406) (leaf 846815667870933741150711365654)) (.fork (leaf 846815668756404478836625522758) (leaf 53332690018391))) (.fork (.fork (leaf 4211031) (leaf 53332287348821)) (.fork (leaf 53332287332377) (leaf 851768033450220264447797690392))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 46, 48] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 4 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 35, 59, 11, 107] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 11, 107] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 47, 48] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 42 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36, 60, 12, 108] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4276569) (leaf 4325721)) (.fork (leaf 51133398212635) (leaf 52232909840411))) (.fork (.fork (leaf 67626072694811) (leaf 67626072629275)) (.fork (leaf 68725987057755) (leaf 68725718605901)))) (.fork (.fork (.fork (leaf 53332555767885) (leaf 68725987057749)) (.fork (leaf 68725987057741) (leaf 68725718556749))) (.fork (.fork (leaf 70926889394269) (leaf 53332690034775)) (.fork (leaf 53332690034767) (leaf 53332690001999))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 43 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 43 0 3 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 37, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 37, 13] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 38, 62] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [46, 48, 62, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 43] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 53332690001951) (leaf 69825498701903)) (.fork (leaf 866625127531762202371785605150) (leaf 4211039))) (.fork (.fork (leaf 53332690051105) (leaf 70925010329633)) (.fork (leaf 53332555800609) (leaf 70925010280481)))) (.fork (.fork (.fork (leaf 871577492225609515379708264480) (leaf 871577492225609516479219892256)) (.fork (leaf 871577492225609516479488327712) (leaf 871577492225609516479488393248))) (.fork (.fork (leaf 871577491081897872010833952800) (leaf 871577492225609516479488393296)) (.fork (leaf 4227425) (leaf 4260193))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 47 [45, 43, 39, 63, 15, 111] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 46 0 0 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 16] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 48 [47, 64, 16] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 16] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 48 [44, 64, 16] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4325729) (leaf 4342113)) (.fork (leaf 4366867) (leaf 4391265))) (.fork (.fork (leaf 124801482793059) (leaf 124801751228515)) (.fork (leaf 124801348558915) (leaf 124801751244899)))) (.fork (.fork (.fork (leaf 876496006111077417330701516834) (leaf 4276579)) (.fork (leaf 4358499) (leaf 4391267))) (.fork (.fork (leaf 64328477483107) (leaf 57731139264581)) (.fork (leaf 64328209031237) (leaf 55531981545509))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 49 [50, 53, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [50, 33, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 49 [51, 53, 113] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 58, 34] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 34, 18] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 61029942616163) (leaf 57731273482311)) (.fork (leaf 57731273482279) (leaf 891386950410734484999132217384))) (.fork (.fork (leaf 891386950410734484999266435112) (leaf 891386950410734484999266664520)) (.fork (leaf 4276585) (leaf 4309353)))) (.fork (.fork (.fork (leaf 4358505) (leaf 4391273)) (.fork (leaf 61030076801099) (leaf 61030076801067))) (.fork (.fork (leaf 67627146567755) (leaf 58830516477995)) (.fork (leaf 59930564993069) (leaf 68726792429613))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 35] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60, 36, 20, 116] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60, 36, 20, 116] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 52 [51, 50, 56, 60, 36, 116] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 51 0 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 51 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 37] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 21] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 37] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 37, 21] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 38, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 68726792233005)) (.fork (leaf 61029808201775) (leaf 906244044492249402425136169038))) (.fork (.fork (leaf 4358511) (leaf 4334095)) (.fork (leaf 67627817787491) (leaf 67627683438675)))) (.fork (.fork (.fork (leaf 68727329415221) (leaf 68727329300533)) (.fork (leaf 68727329169461) (leaf 921101138131064978430174593076))) (.fork (.fork (leaf 4243829) (leaf 65427854778423)) (.fork (leaf 4301323) (leaf 69827377979483))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [51, 39, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 51, 63, 39, 119] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 0 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 62, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 50, 42, 26, 122] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 0 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [51, 43, 27] (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 45] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 69827377979451) (leaf 137997233135739)) (.fork (leaf 68727732068411) (leaf 68727732002907))) (.fork (.fork (leaf 68727732002875) (leaf 137997098901563)) (.fork (leaf 70926889607285) (leaf 940910596906454227163330347068)))) (.fork (.fork (.fork (leaf 4227453) (leaf 4243837)) (.fork (leaf 4268551) (leaf 4325757))) (.fork (.fork (leaf 4358525) (leaf 4235779)) (.fork (leaf 70926889394241) (leaf 74225961426947))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 45] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 29, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 58] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 1] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 80823165411331) (leaf 955748349207967563039883952259)) (.fork (leaf 4407683) (leaf 4432411))) (.fork (.fork (leaf 4440451) (leaf 4473219)) (.fork (leaf 4497955) (leaf 4505987)))) (.fork (.fork (.fork (leaf 4538755) (leaf 4563499)) (.fork (leaf 4571523) (leaf 108311895646339))) (.fork (.fork (leaf 960700713901814876047806603268) (leaf 4473221)) (.fork (leaf 91818415939715) (leaf 109410601984131))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 74, 98] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 66 [68, 70, 74, 82, 98, 2] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 2 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 91819355463811) (leaf 109411541508227)) (.fork (leaf 109412615250051) (leaf 92919001325703))) (.fork (.fork (leaf 110511187370119) (leaf 110512261111943)) (.fork (leaf 92919001325701) (leaf 110511187370117)))) (.fork (.fork (.fork (leaf 110512261111941) (leaf 110512261243017)) (.fork (leaf 128106594902153) (leaf 85221748859011))) (.fork (.fork (leaf 111610833232003) (leaf 112711552835717)) (.fork (leaf 985462536780692576485103419406) (leaf 4407695))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 76, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 76, 100] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 84, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [66, 86, 102] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 103, 7] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 85222151577731) (leaf 85222285795459)) (.fork (leaf 98416693764227) (leaf 116008879808643))) (.fork (.fork (leaf 99516339658901) (leaf 99516071190661)) (.fork (leaf 117108257235077) (leaf 117110136316053)))) (.fork (.fork (.fork (leaf 101716973527189) (leaf 119311307055253)) (.fork (leaf 118207768879239) (leaf 1005271996146404660473263865878))) (.fork (.fork (leaf 119311441272983) (leaf 4407703)) (.fork (leaf 4473239) (leaf 4522391))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 66, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 66, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide))⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [74, 76, 90, 92] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [74, 76, 106, 108] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 75 [73, 79, 67, 91, 107, 11] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 107, 108] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 88520954912793) (leaf 119307817394201)) (.fork (leaf 1010224360840251973481186525208) (leaf 1010224360840251973481320742936))) (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 1010224360840251973481320841240)) (.fork (leaf 1010224359954776731096469012504) (leaf 1010214688548219814063071363096)))) (.fork (.fork (.fork (leaf 106115288539289) (leaf 4473241)) (.fork (leaf 4538777) (leaf 1015176725534081272640691126410))) (.fork (.fork (leaf 4407707) (leaf 4440475)) (.fork (leaf 4489627) (leaf 4571547))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 76 [80, 108, 12] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide))⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [76, 80, 92, 96] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 103914654638235) (leaf 121506840682651)) (.fork (leaf 88521357615255) (leaf 106113677910169))) (.fork (.fork (leaf 106113677893785) (leaf 1030033819615609698666218127392)) (.fork (leaf 4538785) (leaf 124805644050563)))) (.fork (.fork (.fork (leaf 124805778268291) (leaf 124806583574659)) (.fork (leaf 99517413531813) (leaf 95119098552453))) (.fork (.fork (leaf 125905692598437) (leaf 99517413499013)) (.fork (leaf 96218610196615) (leaf 127005338443943))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 94] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 75] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 96] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 72, 96, 112, 16] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 66] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 114] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 66] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 127004935774343) (leaf 1044890913106887354177939357734)) (.fork (leaf 1044890913106860332580175134758) (leaf 4407719))) (.fork (.fork (leaf 4456871) (leaf 4473255)) (.fork (leaf 4555175) (leaf 1049843277800734667185862017064)))) (.fork (.fork (.fork (leaf 1049843277800734667185996234792) (leaf 1049843277800703140339202981928)) (.fork (leaf 1049843277800734667185996464168) (leaf 1049828770395719859609753681960))) (.fork (.fork (leaf 4424105) (leaf 4473257)) (.fork (leaf 4506025) (leaf 4555177))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 83 [81, 87, 91, 67, 115, 19] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 83 [84, 81, 91, 67, 115, 19] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 4 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 88, 92, 68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4571561) (leaf 97318390292525)) (.fork (leaf 103915460059181) (leaf 130303739125805))) (.fork (.fork (leaf 97318390243373) (leaf 103915728511021)) (.fork (leaf 97318390046765) (leaf 130304007577645)))) (.fork (.fork (.fork (leaf 103915460010029) (leaf 95118829920301)) (.fork (leaf 130303739076653) (leaf 103915459813421))) (.fork (.fork (leaf 130304812884013) (leaf 105015105904807)) (.fork (leaf 131404458745903) (leaf 1064700371882245078263190896686))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1064700371882249584611597336622) (leaf 1064700371882249584611865772078)) (.fork (leaf 1064700371365736244199323451438) (leaf 1064700371882249584611865968686))) (.fork (.fork (leaf 4407727) (leaf 97318524526761)) (.fork (leaf 106114751783085) (leaf 132503030849709)))) (.fork (.fork (.fork (leaf 106114751766697) (leaf 132503030833321)) (.fork (leaf 132504104607917) (leaf 1074605100974805312646807699506))) (.fork (.fork (leaf 4407731) (leaf 134702322327605)) (.fork (leaf 1079557465668652625654730358836) (leaf 1079557465668639113206580805684))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 24 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1079557465668652625655669882932) (leaf 1079540540559590555808458506292)) (.fork (leaf 136905640845493) (leaf 4440501))) (.fork (.fork (leaf 4473269) (leaf 4555189)) (.fork (leaf 106115288703145) (leaf 106115288703129)))) (.fork (.fork (.fork (leaf 136902151184565) (leaf 101716973658265)) (.fork (leaf 136901614280873) (leaf 136901614280857))) (.fork (.fork (leaf 106115288604825) (leaf 136902151184553)) (.fork (leaf 136902151184537) (leaf 136901614182553))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [90, 92, 122, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [96, 84, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [96, 84, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [96, 76, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [84, 76, 124] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 106115557187757) (.fork (leaf 106115557138605) (leaf 106115557073053))) (.fork (.fork (leaf 140200686117051) (leaf 140200686117039)) (.fork (leaf 140200686117023) (leaf 140200551768223)))) (.fork (.fork (.fork (leaf 141304358510783) (leaf 106115557171361)) (.fork (leaf 1109271653573446052925511303232) (leaf 1109271653573455060124766044224))) (.fork (.fork (leaf 1109271653573455062323789299776) (leaf 1109271653573455062324326170688)) (.fork (leaf 1109271653573455062324326301760) (leaf 1109252612881106658073752371264))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 96, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 78] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 80] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 88, 80, 128, 32] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4424129) (leaf 4456897)) (.fork (leaf 4489665) (leaf 4522433))) (.fork (.fork (leaf 4555201) (leaf 4571585)) (.fork (leaf 4596271) (leaf 124807791796355)))) (.fork (.fork (.fork (leaf 124807926014083) (leaf 124808194449539)) (.fork (leaf 117111747322053) (leaf 125907840344261))) (.fork (.fork (leaf 112713432342661) (leaf 117111478853765)) (.fork (leaf 1119166712108040132263515553860) (leaf 114912724066501))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 66] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 102, 106, 114, 66, 34] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 119311307448517) (leaf 121510330736837)) (.fork (leaf 4473285) (leaf 4587973))) (.fork (.fork (leaf 127007486189767) (leaf 113812943986823)) (.fork (leaf 127008023060679) (leaf 118210990497927)))) (.fork (.fork (.fork (leaf 1124119076801887445271303995462) (leaf 1124119076506712518494186946630)) (.fork (leaf 114912858284231) (leaf 119311441666247))) (.fork (.fork (leaf 4407751) (leaf 4506055)) (.fork (leaf 4538823) (leaf 1129071441495734758279226654792))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 106, 108] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 115] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 99 [97, 103, 107, 115, 67, 35] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 115, 67, 35] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 103, 104] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 107, 108] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 4 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 1129071441495703231432567619656)) (.fork (leaf 1129071441200555326253214793800) (leaf 1129071441495734758279361364040))) (.fork (.fork (leaf 132506789224649) (leaf 4424137)) (.fork (leaf 4473289) (leaf 4506057)))) (.fork (.fork (.fork (leaf 4587977) (leaf 1134023806189564056888371396682)) (.fork (leaf 4407755) (leaf 4489675))) (.fork (.fork (leaf 1138976170883411369896294056012) (leaf 1138976170440675999679115264076)) (.fork (leaf 4424141) (leaf 4440525))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [100, 104, 116, 120] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 2 (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4489677) (leaf 4587981)) (.fork (leaf 131405666967751) (leaf 131405532717255))) (.fork (.fork (leaf 132507191877839) (leaf 132505178595533)) (.fork (leaf 132505178595529) (leaf 132505178579145)))) (.fork (.fork (.fork (leaf 1148880900271092483464258256976) (leaf 1148876064014398190837610709072)) (.fork (leaf 4424145) (leaf 4506065))) (.fork (.fork (leaf 4538833) (leaf 134704470204565)) (.fork (leaf 1158785629363652716748094996564) (leaf 1158785629216065251710269030484))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 119] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 119] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 119, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112, 120, 72, 40] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100, 112, 72, 40] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 39 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 39 1 3 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 39 1 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 106 [98, 122, 74] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 136905641107669) (leaf 4538837)) (.fork (leaf 4587989) (leaf 1163737994057486516208356474966))) (.fork (.fork (leaf 136903762043081) (leaf 119311441666201)) (.fork (leaf 136903762043033) (leaf 136903762026697)))) (.fork (.fork (.fork (leaf 119311307448473) (leaf 136903762026649)) (.fork (leaf 136903761928345) (leaf 121510733439131))) (.fork (.fork (leaf 121510733373595) (leaf 1178595087991454503741959667804)) (.fork (leaf 4587997) (leaf 140202699579599))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 122, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 105, 77] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 101, 77] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 102, 126, 78, 46] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [107, 103, 127] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 140202699579551) (leaf 4563499)) (.fork (leaf 127008828317795) (leaf 127008828055651))) (.fork (.fork (leaf 1193447346517305449837751713954) (leaf 4407779)) (.fork (leaf 4440547) (leaf 4473315)))) (.fork (.fork (.fork (leaf 4588003) (leaf 134705544192197)) (.fork (leaf 135805726941411) (leaf 135805190037703))) (.fork (.fork (leaf 135805190037671) (leaf 127008828350631)) (.fork (leaf 136905372803303) (leaf 132506789404841))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [107, 127, 79] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 122, 98] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 99, 83] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 136904835915977) (leaf 136905372803301)) (.fork (leaf 132506789388457) (leaf 136904835899593))) (.fork (.fork (leaf 136904835899561) (leaf 136905372803273)) (.fork (leaf 136905372803241) (leaf 132506789159081)))) (.fork (.fork (.fork (leaf 136904835670185) (leaf 141303956250857)) (.fork (leaf 131407411962059) (leaf 132507057873069))) (.fork (.fork (leaf 132507057823917) (leaf 132507057627309)) (.fork (leaf 140203907735787) (leaf 132507192090799))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [116, 120, 124, 128] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 101] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 87] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 140203907735783) (leaf 140203907735759)) (.fork (leaf 140203907735727) (leaf 132507191861423))) (.fork (.fork (leaf 140203773255855) (leaf 141304358904047)) (.fork (leaf 1228113899115946189564484649072) (leaf 1228113899115955196763739390064)))) (.fork (.fork (.fork (leaf 1228113899115955198962762645616) (leaf 1228109365533442170262822191216)) (.fork (leaf 1228113899115955198964373258352) (leaf 1228113899115955198964373520496))) (.fork (.fork (leaf 4424177) (leaf 4456945)) (.fork (leaf 4489713) (leaf 4506097))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 103] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [119, 120, 127, 128] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4530727) (leaf 4555249)) (.fork (leaf 4588017) (leaf 135806129692899))) (.fork (.fork (leaf 134706483716275) (leaf 136905641320661)) (.fork (leaf 136905641320629) (leaf 136905641205973)))) (.fork (.fork (.fork (leaf 136905641205941) (leaf 136905641074869)) (.fork (leaf 1238016210652010589123188785268) (leaf 4473333))) (.fork (.fork (leaf 140204444672243) (leaf 136905775538391)) (.fork (leaf 140204444672231) (leaf 140204444672215))))) :=
  ⟨⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 123, 113] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 113, 89] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 106] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 106] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 122 [121, 126, 114, 106, 90, 58] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 2 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 107] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 136905775440087) (leaf 141304358969591)) (.fork (leaf 1247920940039696207939779362936) (leaf 1247920940039705215139034103928))) (.fork (.fork (leaf 1247918824308831417896466317432) (leaf 1247920940039705221736103870584)) (.fork (leaf 1247920940039705221737177612408) (leaf 1247920940039705221737177874552)))) (.fork (.fork (.fork (leaf 4424185) (leaf 4456953)) (.fork (leaf 4473337) (leaf 4497955))) (.fork (.fork (leaf 4522489) (leaf 4555257)) (.fork (leaf 4588025) (leaf 140204578857083))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 107] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [123, 124, 127, 128] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 140204578791547) (leaf 140204578660475)) (.fork (leaf 140204578398331) (leaf 4465183))) (.fork (.fork (leaf 140204578889967) (leaf 140204578889919)) (.fork (leaf 140204578824383) (leaf 140204310388927)))) (.fork (.fork (.fork (leaf 140203773386943) (leaf 1262776220732490710621275799678)) (.fork (leaf 4407807) (leaf 4432411))) (.fork (.fork (leaf 141304358969585) (leaf 141304358969537)) (.fork (leaf 141304358904001) (leaf 141303956250817))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 95] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 95] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 127 [123, 119, 95] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [119, 111, 95] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1089541) (leaf 1105927)) (.fork (leaf 1122313) (leaf 1171471))) (.fork (.fork (leaf 1220629) (leaf 1237015)) (.fork (leaf 1318945) (leaf 1351717)))) (.fork (.fork (.fork (leaf 1368103) (leaf 1384489)) (.fork (leaf 1400875) (leaf 1515577))) (.fork (.fork (leaf 1548349) (leaf 1564735)) (.fork (leaf 1581121) (leaf 1613893))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 1 (by decide)),(Wedge.Fifth.gone h fit 2 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 3 (by decide)),(Wedge.Fifth.gone h fit 6 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 9 (by decide)),(Wedge.Fifth.gone h fit 10 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 15 (by decide)),(Wedge.Fifth.gone h fit 17 (by decide))⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 18 (by decide)),(Wedge.Fifth.gone h fit 19 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 20 (by decide)),(Wedge.Fifth.gone h fit 27 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 29 (by decide)),(Wedge.Fifth.gone h fit 30 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 31 (by decide)),(Wedge.Fifth.gone h fit 33 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1630279) (leaf 1663051)) (.fork (leaf 1679437) (leaf 1695823))) (.fork (.fork (leaf 1712209) (leaf 1728595)) (.fork (leaf 1777753) (leaf 1794139)))) (.fork (.fork (.fork (leaf 1810525) (leaf 1826911)) (.fork (leaf 1876069) (leaf 1908841))) (.fork (.fork (leaf 1925227) (leaf 1941613)) (.fork (leaf 1957999) (leaf 2007157))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 34 (by decide)),(Wedge.Fifth.gone h fit 36 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 37 (by decide)),(Wedge.Fifth.gone h fit 38 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 39 (by decide)),(Wedge.Fifth.gone h fit 40 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 43 (by decide)),(Wedge.Fifth.gone h fit 44 (by decide))⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 45 (by decide)),(Wedge.Fifth.gone h fit 46 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 49 (by decide)),(Wedge.Fifth.gone h fit 51 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 52 (by decide)),(Wedge.Fifth.gone h fit 53 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 54 (by decide)),(Wedge.Fifth.gone h fit 57 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2023543) (leaf 2072701)) (.fork (leaf 2089087) (leaf 2105473))) (.fork (.fork (leaf 98416558759961) (leaf 99516070404121)) (.fork (leaf 117108256710681) (leaf 137998977949721)))) (.fork (.fork (.fork (leaf 11678081070) (leaf 12885426187)) (.fork (leaf 548875) (leaf 13422362635))) (.fork (.fork (leaf 13422911560) (leaf 13691347020)) (.fork (leaf 16107044875) (leaf 16107266160))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 58 (by decide)),(Wedge.Fifth.gone h fit 61 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 62 (by decide)),(Wedge.Fifth.gone h fit 63 (by decide))⟩⟩,⟨⟨(uniqueC h sub rfl (by decide) 11 24 (by decide)),(uniqueC h sub rfl (by decide) 11 25 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 11 41 (by decide)),(uniqueC h sub rfl (by decide) 11 60 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 4 1 22 0 (by decide)),(jointC h 4 0 31 0 (by decide))⟩,⟨(jointC h 4 0 32 0 (by decide)),(jointC h 4 0 35 0 (by decide))⟩⟩,⟨⟨(jointC h 4 1 35 0 (by decide)),(jointC h 4 1 37 0 (by decide))⟩,⟨(jointC h 4 0 55 0 (by decide)),(jointC h 4 1 55 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1335443) (leaf 11275493416)) (.fork (leaf 11678146606) (leaf 12080799796))) (.fork (.fork (leaf 12215017526) (leaf 12886106176)) (.fork (leaf 1597587) (leaf 13422977096)))) (.fork (.fork (.fork (leaf 13691412556) (leaf 13825630286)) (.fork (leaf 14228283476) (leaf 14362501206))) (.fork (.fork (leaf 16107331696) (leaf 11677319203)) (.fork (leaf 11678277678) (leaf 12214255651))))) :=
  ⟨⟨⟨⟨(jointC h 8 1 16 1 (by decide)),(jointC h 8 1 19 0 (by decide))⟩,⟨(jointC h 8 1 22 0 (by decide)),(jointC h 8 1 25 0 (by decide))⟩⟩,⟨⟨(jointC h 8 1 26 0 (by decide)),(jointC h 8 1 31 0 (by decide))⟩,⟨(jointC h 8 1 32 1 (by decide)),(jointC h 8 1 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 8 1 37 0 (by decide)),(jointC h 8 1 38 0 (by decide))⟩,⟨(jointC h 8 1 41 0 (by decide)),(jointC h 8 1 42 0 (by decide))⟩⟩,⟨⟨(jointC h 8 1 55 0 (by decide)),(jointC h 16 0 22 0 (by decide))⟩,⟨(jointC h 16 1 22 0 (by decide)),(jointC h 16 0 26 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 12885426211) (.fork (leaf 12886237248) (leaf 548899))) (.fork (.fork (leaf 13422362659) (leaf 13423108168)) (.fork (leaf 13691543628) (leaf 13825064995)))) (.fork (.fork (.fork (leaf 16107044899) (leaf 16107462768)) (.fork (leaf 95668786282536) (leaf 98967321215016))) (.fork (.fork (leaf 100066832859176) (leaf 105564391079976)) (.fork (leaf 109962437656616) (leaf 112161460944936))))) :=
  ⟨⟨⟨(jointC h 16 0 31 0 (by decide)),⟨(jointC h 16 1 31 0 (by decide)),(jointC h 16 0 32 0 (by decide))⟩⟩,⟨⟨(jointC h 16 0 35 0 (by decide)),(jointC h 16 1 35 0 (by decide))⟩,⟨(jointC h 16 1 37 0 (by decide)),(jointC h 16 0 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 16 0 55 0 (by decide)),(jointC h 16 1 55 0 (by decide))⟩,⟨(jointC h 19 0 22 0 (by decide)),(jointC h 19 0 25 0 (by decide))⟩⟩,⟨⟨(jointC h 19 0 26 0 (by decide)),(jointC h 19 0 31 0 (by decide))⟩,⟨(jointC h 19 0 35 0 (by decide)),(jointC h 19 0 37 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 113260972589096) (leaf 116559507521576)) (.fork (leaf 117659019165736) (leaf 131952670539816))) (.fork (.fork (leaf 98967723868206) (leaf 100067235512366)) (.fork (leaf 105564793733166) (leaf 11677491246)))) (.fork (.fork (.fork (leaf 13087653934) (leaf 109962840309806)) (.fork (leaf 112161863598126) (leaf 113261375242286))) (.fork (.fork (leaf 116559910174766) (leaf 117659421818926)) (.fork (leaf 131953073193006) (leaf 100067638165556))))) :=
  ⟨⟨⟨⟨(jointC h 19 0 38 0 (by decide)),(jointC h 19 0 41 0 (by decide))⟩,⟨(jointC h 19 0 42 0 (by decide)),(jointC h 19 0 55 0 (by decide))⟩⟩,⟨⟨(jointC h 22 0 25 0 (by decide)),(jointC h 22 0 26 0 (by decide))⟩,⟨(jointC h 22 0 31 0 (by decide)),(jointC h 22 0 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 22 0 32 1 (by decide)),(jointC h 22 0 35 0 (by decide))⟩,⟨(jointC h 22 0 37 0 (by decide)),(jointC h 22 0 38 0 (by decide))⟩⟩,⟨⟨(jointC h 22 0 41 0 (by decide)),(jointC h 22 0 42 0 (by decide))⟩,⟨(jointC h 22 0 55 0 (by decide)),(jointC h 25 0 26 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 105565196386356) (leaf 109963242962996)) (.fork (leaf 112162266251316) (leaf 113261777895476))) (.fork (.fork (leaf 131953475846196) (leaf 105565330604086)) (.fork (leaf 109963377180726) (leaf 112162400469046)))) (.fork (.fork (.fork (leaf 113261912113206) (leaf 116560447045686)) (.fork (leaf 117659958689846) (leaf 131953610063926))) (.fork (.fork (leaf 12885450816) (leaf 109964048269376)) (.fork (leaf 112163071557696) (leaf 113262583201856))))) :=
  ⟨⟨⟨⟨(jointC h 25 0 31 0 (by decide)),(jointC h 25 0 35 0 (by decide))⟩,⟨(jointC h 25 0 37 0 (by decide)),(jointC h 25 0 38 0 (by decide))⟩⟩,⟨⟨(jointC h 25 0 55 0 (by decide)),(jointC h 26 0 31 0 (by decide))⟩,⟨(jointC h 26 0 35 0 (by decide)),(jointC h 26 0 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 26 0 38 0 (by decide)),(jointC h 26 0 41 0 (by decide))⟩,⟨(jointC h 26 0 42 0 (by decide)),(jointC h 26 0 55 0 (by decide))⟩⟩,⟨⟨(jointC h 31 0 32 0 (by decide)),(jointC h 31 0 35 0 (by decide))⟩,⟨(jointC h 31 0 37 0 (by decide)),(jointC h 31 0 38 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 116561118134336) (leaf 117660629778496)) (.fork (leaf 131954281152576) (leaf 13422362691))) (.fork (.fork (leaf 13423370312) (leaf 13691805772)) (.fork (leaf 13825065027) (leaf 16107044931)))) (.fork (.fork (.fork (leaf 16107724912) (leaf 112163608428616)) (.fork (leaf 113263120072776) (leaf 116561655005256))) (.fork (.fork (leaf 117661166649416) (leaf 131954818023496)) (.fork (leaf 113263388508236) (leaf 131955086458956))))) :=
  ⟨⟨⟨⟨(jointC h 31 0 41 0 (by decide)),(jointC h 31 0 42 0 (by decide))⟩,⟨(jointC h 31 0 55 0 (by decide)),(jointC h 32 0 35 0 (by decide))⟩⟩,⟨⟨(jointC h 32 1 35 0 (by decide)),(jointC h 32 1 37 0 (by decide))⟩,⟨(jointC h 32 0 38 0 (by decide)),(jointC h 32 0 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 32 1 55 0 (by decide)),(jointC h 35 0 37 0 (by decide))⟩,⟨(jointC h 35 0 38 0 (by decide)),(jointC h 35 0 41 0 (by decide))⟩⟩,⟨⟨(jointC h 35 0 42 0 (by decide)),(jointC h 35 0 55 0 (by decide))⟩,⟨(jointC h 37 0 38 0 (by decide)),(jointC h 37 0 55 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 117661569302606) (leaf 131955220676686)) (.fork (leaf 131955623329876) (leaf 2236427))) (.fork (.fork (leaf 2236555) (leaf 2433035)) (.fork (leaf 2433163) (leaf 2465803)))) (.fork (.fork (.fork (leaf 2482187) (leaf 2531339)) (.fork (leaf 2629643) (leaf 2629771))) (.fork (.fork (leaf 2727947) (leaf 2891787)) (.fork (leaf 3121163) (leaf 3678347))))) :=
  ⟨⟨⟨⟨(jointC h 38 0 42 0 (by decide)),(jointC h 38 0 55 0 (by decide))⟩,⟨(jointC h 41 0 55 0 (by decide)),(endpointC h 4 0 7 0 (by decide))⟩⟩,⟨⟨(endpointC h 4 1 7 0 (by decide)),(endpointC h 4 0 19 0 (by decide))⟩,⟨(endpointC h 4 1 19 0 (by decide)),(endpointC h 4 0 21 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 4 0 22 0 (by decide)),(endpointC h 4 0 25 0 (by decide))⟩,⟨(endpointC h 4 0 31 0 (by decide)),(endpointC h 4 1 31 0 (by decide))⟩⟩,⟨⟨(endpointC h 4 0 37 0 (by decide)),(endpointC h 4 0 47 0 (by decide))⟩,⟨(endpointC h 4 0 61 0 (by decide)),(endpointC h 4 1 31 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3776523) (leaf 3776651)) (.fork (leaf 4071435) (leaf 4071563))) (.fork (.fork (leaf 4137099) (leaf 2236563)) (.fork (leaf 2433171) (leaf 2629779)))) (.fork (.fork (.fork (leaf 2891923) (leaf 3350675)) (.fork (leaf 3481747) (leaf 3580051))) (.fork (.fork (leaf 3678355) (leaf 3858579)) (.fork (leaf 4071571) (leaf 4137107))))) :=
  ⟨⟨⟨⟨(endpointC h 4 0 37 1 (by decide)),(endpointC h 4 1 37 1 (by decide))⟩,⟨(endpointC h 4 0 55 1 (by decide)),(endpointC h 4 1 55 1 (by decide))⟩⟩,⟨⟨(endpointC h 4 1 59 1 (by decide)),(endpointC h 8 1 7 0 (by decide))⟩,⟨(endpointC h 8 1 19 0 (by decide)),(endpointC h 8 1 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 8 1 47 0 (by decide)),(endpointC h 8 1 11 1 (by decide))⟩,⟨(endpointC h 8 1 19 1 (by decide)),(endpointC h 8 1 25 1 (by decide))⟩⟩,⟨⟨(endpointC h 8 1 31 1 (by decide)),(endpointC h 8 1 42 1 (by decide))⟩,⟨(endpointC h 8 1 55 1 (by decide)),(endpointC h 8 1 59 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2236451) (leaf 2236579)) (.fork (leaf 2433059) (leaf 2433187))) (.fork (.fork (leaf 2465827) (leaf 2482211)) (.fork (leaf 2531363) (leaf 2629667)))) (.fork (.fork (.fork (leaf 2629795) (leaf 2727971)) (.fork (leaf 2891811) (leaf 3121187))) (.fork (.fork (leaf 3481763) (leaf 3678371)) (.fork (leaf 3776547) (leaf 3776675))))) :=
  ⟨⟨⟨⟨(endpointC h 16 0 7 0 (by decide)),(endpointC h 16 1 7 0 (by decide))⟩,⟨(endpointC h 16 0 19 0 (by decide)),(endpointC h 16 1 19 0 (by decide))⟩⟩,⟨⟨(endpointC h 16 0 21 0 (by decide)),(endpointC h 16 0 22 0 (by decide))⟩,⟨(endpointC h 16 0 25 0 (by decide)),(endpointC h 16 0 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 16 1 31 0 (by decide)),(endpointC h 16 0 37 0 (by decide))⟩,⟨(endpointC h 16 0 47 0 (by decide)),(endpointC h 16 0 61 0 (by decide))⟩⟩,⟨⟨(endpointC h 16 1 19 1 (by decide)),(endpointC h 16 1 31 1 (by decide))⟩,⟨(endpointC h 16 0 37 1 (by decide)),(endpointC h 16 1 37 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4071459) (leaf 4071587)) (.fork (leaf 4137123) (leaf 18322096168))) (.fork (.fork (leaf 19932708904) (leaf 21543321640)) (.fork (leaf 22348628008) (leaf 23690805288)))) (.fork (.fork (.fork (leaf 25569853480) (leaf 30133256232)) (.fork (leaf 30938562600) (leaf 33354481704))) (.fork (.fork (leaf 33891352616) (leaf 18322145326)) (.fork (leaf 19932758062) (leaf 21543370798))))) :=
  ⟨⟨⟨⟨(endpointC h 16 0 55 1 (by decide)),(endpointC h 16 1 55 1 (by decide))⟩,⟨(endpointC h 16 1 59 1 (by decide)),(endpointC h 19 0 7 0 (by decide))⟩⟩,⟨⟨(endpointC h 19 0 19 0 (by decide)),(endpointC h 19 0 31 0 (by decide))⟩,⟨(endpointC h 19 0 37 0 (by decide)),(endpointC h 19 0 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 19 0 61 0 (by decide)),(endpointC h 19 0 31 1 (by decide))⟩,⟨(endpointC h 19 0 37 1 (by decide)),(endpointC h 19 0 55 1 (by decide))⟩⟩,⟨⟨(endpointC h 19 0 59 1 (by decide)),(endpointC h 22 0 7 0 (by decide))⟩,⟨(endpointC h 22 0 19 0 (by decide)),(endpointC h 22 0 31 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 22348677166) (leaf 23690854446)) (.fork (leaf 28522692654) (leaf 30133305390))) (.fork (.fork (leaf 30670176302) (leaf 30938611758)) (.fork (leaf 33354530862) (leaf 33891401774)))) (.fork (.fork (.fork (leaf 18322194484) (leaf 19932807220)) (.fork (leaf 20335460404) (leaf 21543419956))) (.fork (.fork (leaf 28925394996) (leaf 30938660916)) (.fork (leaf 33354580020) (leaf 33891450932))))) :=
  ⟨⟨⟨⟨(endpointC h 22 0 37 0 (by decide)),(endpointC h 22 0 47 0 (by decide))⟩,⟨(endpointC h 22 0 19 1 (by decide)),(endpointC h 22 0 31 1 (by decide))⟩⟩,⟨⟨(endpointC h 22 0 35 1 (by decide)),(endpointC h 22 0 37 1 (by decide))⟩,⟨(endpointC h 22 0 55 1 (by decide)),(endpointC h 22 0 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 25 0 7 0 (by decide)),(endpointC h 25 0 19 0 (by decide))⟩,⟨(endpointC h 25 0 22 0 (by decide)),(endpointC h 25 0 31 0 (by decide))⟩⟩,⟨⟨(endpointC h 25 0 22 1 (by decide)),(endpointC h 25 0 37 1 (by decide))⟩,⟨(endpointC h 25 0 55 1 (by decide)),(endpointC h 25 0 59 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 18322210870) (leaf 19932823606)) (.fork (leaf 21543436342) (leaf 23690919990))) (.fork (.fork (leaf 25569968182) (leaf 30133370934)) (.fork (leaf 30670241846) (leaf 30938677302)))) (.fork (.fork (.fork (leaf 33354596406) (leaf 33891467318)) (.fork (leaf 18322292800) (leaf 19932905536))) (.fork (.fork (leaf 20201340992) (leaf 20335558720)) (.fork (leaf 20738211904) (leaf 21543518272))))) :=
  ⟨⟨⟨⟨(endpointC h 26 0 7 0 (by decide)),(endpointC h 26 0 19 0 (by decide))⟩,⟨(endpointC h 26 0 31 0 (by decide)),(endpointC h 26 0 47 0 (by decide))⟩⟩,⟨⟨(endpointC h 26 0 61 0 (by decide)),(endpointC h 26 0 31 1 (by decide))⟩,⟨(endpointC h 26 0 35 1 (by decide)),(endpointC h 26 0 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 26 0 55 1 (by decide)),(endpointC h 26 0 59 1 (by decide))⟩,⟨(endpointC h 31 0 7 0 (by decide)),(endpointC h 31 0 19 0 (by decide))⟩⟩,⟨⟨(endpointC h 31 0 21 0 (by decide)),(endpointC h 31 0 22 0 (by decide))⟩,⟨(endpointC h 31 0 25 0 (by decide)),(endpointC h 31 0 31 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 22348824640) (leaf 22885695552)) (.fork (leaf 23019913280) (leaf 23691001920))) (.fork (.fork (leaf 27449098304) (leaf 28522840128)) (.fork (leaf 28925493312) (leaf 29328146496)))) (.fork (.fork (.fork (leaf 30133452864) (leaf 30670323776)) (.fork (leaf 30938759232) (leaf 33354678336))) (.fork (.fork (leaf 33891549248) (leaf 2236483)) (.fork (leaf 2236611) (leaf 2433091))))) :=
  ⟨⟨⟨⟨(endpointC h 31 0 37 0 (by decide)),(endpointC h 31 0 41 0 (by decide))⟩,⟨(endpointC h 31 0 42 0 (by decide)),(endpointC h 31 0 47 0 (by decide))⟩⟩,⟨⟨(endpointC h 31 0 11 1 (by decide)),(endpointC h 31 0 19 1 (by decide))⟩,⟨(endpointC h 31 0 22 1 (by decide)),(endpointC h 31 0 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 31 0 31 1 (by decide)),(endpointC h 31 0 35 1 (by decide))⟩,⟨(endpointC h 31 0 37 1 (by decide)),(endpointC h 31 0 55 1 (by decide))⟩⟩,⟨⟨(endpointC h 31 0 59 1 (by decide)),(endpointC h 32 0 7 0 (by decide))⟩,⟨(endpointC h 32 1 7 0 (by decide)),(endpointC h 32 0 19 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2433219) (leaf 2465859)) (.fork (leaf 2482243) (leaf 2531395))) (.fork (.fork (leaf 2629699) (leaf 2629827)) (.fork (leaf 2728003) (leaf 2744387)))) (.fork (.fork (.fork (leaf 2891843) (leaf 3678403)) (.fork (leaf 3743939) (leaf 3776579))) (.fork (.fork (leaf 3776707) (leaf 4071491)) (.fork (leaf 4071619) (leaf 4137155))))) :=
  ⟨⟨⟨⟨(endpointC h 32 1 19 0 (by decide)),(endpointC h 32 0 21 0 (by decide))⟩,⟨(endpointC h 32 0 22 0 (by decide)),(endpointC h 32 0 25 0 (by decide))⟩⟩,⟨⟨(endpointC h 32 0 31 0 (by decide)),(endpointC h 32 1 31 0 (by decide))⟩,⟨(endpointC h 32 0 37 0 (by decide)),(endpointC h 32 0 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 32 0 47 0 (by decide)),(endpointC h 32 1 31 1 (by decide))⟩,⟨(endpointC h 32 1 35 1 (by decide)),(endpointC h 32 0 37 1 (by decide))⟩⟩,⟨⟨(endpointC h 32 1 37 1 (by decide)),(endpointC h 32 0 55 1 (by decide))⟩,⟨(endpointC h 32 1 55 1 (by decide)),(endpointC h 32 1 59 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 18322358344) (leaf 19932971080)) (.fork (leaf 20201406536) (leaf 20335624264))) (.fork (.fork (leaf 21543583816) (leaf 22348890184)) (.fork (leaf 23019978824) (leaf 23691067464)))) (.fork (.fork (.fork (leaf 28522905672) (leaf 28925558856)) (.fork (leaf 29328212040) (leaf 30133518408))) (.fork (.fork (leaf 30938824776) (leaf 33354743880)) (.fork (leaf 33891614792) (leaf 34294267976))))) :=
  ⟨⟨⟨⟨(endpointC h 35 0 7 0 (by decide)),(endpointC h 35 0 19 0 (by decide))⟩,⟨(endpointC h 35 0 21 0 (by decide)),(endpointC h 35 0 22 0 (by decide))⟩⟩,⟨⟨(endpointC h 35 0 31 0 (by decide)),(endpointC h 35 0 37 0 (by decide))⟩,⟨(endpointC h 35 0 42 0 (by decide)),(endpointC h 35 0 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 35 0 19 1 (by decide)),(endpointC h 35 0 22 1 (by decide))⟩,⟨(endpointC h 35 0 25 1 (by decide)),(endpointC h 35 0 31 1 (by decide))⟩⟩,⟨⟨(endpointC h 35 0 37 1 (by decide)),(endpointC h 35 0 55 1 (by decide))⟩,⟨(endpointC h 35 0 59 1 (by decide)),(endpointC h 35 0 62 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 18322391116) (leaf 19933003852)) (.fork (leaf 20335657036) (leaf 21543616588))) (.fork (.fork (leaf 28522938444) (leaf 28925591628)) (.fork (leaf 30133551180) (leaf 33354776652)))) (.fork (.fork (.fork (leaf 33891647564) (leaf 18322407502)) (.fork (leaf 19933020238) (leaf 21543632974))) (.fork (.fork (leaf 23691116622) (leaf 25570164814)) (.fork (leaf 28522954830) (leaf 30133567566))))) :=
  ⟨⟨⟨⟨(endpointC h 37 0 7 0 (by decide)),(endpointC h 37 0 19 0 (by decide))⟩,⟨(endpointC h 37 0 22 0 (by decide)),(endpointC h 37 0 31 0 (by decide))⟩⟩,⟨⟨(endpointC h 37 0 19 1 (by decide)),(endpointC h 37 0 22 1 (by decide))⟩,⟨(endpointC h 37 0 31 1 (by decide)),(endpointC h 37 0 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 37 0 59 1 (by decide)),(endpointC h 38 0 7 0 (by decide))⟩,⟨(endpointC h 38 0 19 0 (by decide)),(endpointC h 38 0 31 0 (by decide))⟩⟩,⟨⟨(endpointC h 38 0 47 0 (by decide)),(endpointC h 38 0 61 0 (by decide))⟩,⟨(endpointC h 38 0 19 1 (by decide)),(endpointC h 38 0 31 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 30938873934) (leaf 33354793038)) (.fork (leaf 33891663950) (leaf 18322456660))) (.fork (.fork (leaf 19933069396) (leaf 21543682132)) (.fork (leaf 30133616724) (leaf 30938923092)))) (.fork (.fork (.fork (leaf 33354842196) (leaf 18322473046)) (.fork (leaf 19933085782) (leaf 30133633110))) (.fork (.fork (leaf 30938939478) (leaf 33354858582)) (.fork (leaf 18322686064) (leaf 19933298800))))) :=
  ⟨⟨⟨⟨(endpointC h 38 0 37 1 (by decide)),(endpointC h 38 0 55 1 (by decide))⟩,⟨(endpointC h 38 0 59 1 (by decide)),(endpointC h 41 0 7 0 (by decide))⟩⟩,⟨⟨(endpointC h 41 0 19 0 (by decide)),(endpointC h 41 0 31 0 (by decide))⟩,⟨(endpointC h 41 0 31 1 (by decide)),(endpointC h 41 0 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 41 0 55 1 (by decide)),(endpointC h 42 0 7 0 (by decide))⟩,⟨(endpointC h 42 0 19 0 (by decide)),(endpointC h 42 0 31 1 (by decide))⟩⟩,⟨⟨(endpointC h 42 0 37 1 (by decide)),(endpointC h 42 0 55 1 (by decide))⟩,⟨(endpointC h 55 0 7 0 (by decide)),(endpointC h 55 0 19 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 20201734256) (leaf 20335951984)) (.fork (leaf 20738605168) (leaf 21543911536))) (.fork (.fork (leaf 22349217904) (leaf 23691395184)) (.fork (leaf 25570443376) (leaf 27449491568)))) (.fork (.fork (.fork (leaf 28523233392) (leaf 28925886576)) (.fork (leaf 29328539760) (leaf 30133846128))) (.fork (.fork (leaf 30670717040) (leaf 30939152496)) (.fork (leaf 33355071600) (leaf 33891942512))))) :=
  ⟨⟨⟨⟨(endpointC h 55 0 21 0 (by decide)),(endpointC h 55 0 22 0 (by decide))⟩,⟨(endpointC h 55 0 25 0 (by decide)),(endpointC h 55 0 31 0 (by decide))⟩⟩,⟨⟨(endpointC h 55 0 37 0 (by decide)),(endpointC h 55 0 47 0 (by decide))⟩,⟨(endpointC h 55 0 61 0 (by decide)),(endpointC h 55 0 11 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 55 0 19 1 (by decide)),(endpointC h 55 0 22 1 (by decide))⟩,⟨(endpointC h 55 0 25 1 (by decide)),(endpointC h 55 0 31 1 (by decide))⟩⟩,⟨⟨(endpointC h 55 0 35 1 (by decide)),(endpointC h 55 0 37 1 (by decide))⟩,⟨(endpointC h 55 0 55 1 (by decide)),(endpointC h 55 0 59 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 72018481422339) (.fork (leaf 72022507954179) (leaf 72022507970563))) (.fork (.fork (leaf 638797008801739530532833755139) (leaf 4210947)) (.fork (leaf 4243715) (leaf 4276483)))) (.fork (.fork (.fork (leaf 4309251) (leaf 4334095)) (.fork (leaf 4342019) (leaf 4366867))) (.fork (.fork (leaf 4374787) (leaf 4399639)) (.fork (leaf 37933755179011) (leaf 37934560485379))))) (.fork (.fork (.fork (.fork (leaf 37935634227203) (leaf 643768717489364360317315907589)) (.fork (leaf 4243717) (leaf 4309253))) (.fork (.fork (leaf 4342021) (leaf 8246941245443)) (.fork (leaf 21441080778755) (leaf 21441483431939)))) (.fork (.fork (.fork (leaf 648721082183211673325238550535) (leaf 4210951)) (.fork (leaf 13745036271623) (leaf 22541129293831))) (.fork (.fork (leaf 22541666164743) (leaf 13745036271621)) (.fork (leaf 22541129293829) (leaf 22541666164741)))))) (.fork (.fork (.fork (.fork (.fork (leaf 22541666230281) (leaf 653673446877058986332691415044)) (.fork (leaf 18143619719177) (leaf 4227337))) (.fork (.fork (leaf 14844279480323) (leaf 14844413698051)) (.fork (leaf 23641312026627) (leaf 41233498071043)))) (.fork (.fork (.fork (leaf 24740152582149) (leaf 24740957921293)) (.fork (leaf 42334217707533) (leaf 42334217674757))) (.fork (.fork (leaf 25839664226311) (leaf 43431850270727)) (.fork (leaf 43432789811215) (leaf 43433863553039))))) (.fork (.fork (.fork (.fork (leaf 668530540958600925356459376646) (leaf 44535522664463)) (.fork (leaf 61028197326863) (leaf 4260111))) (.fork (.fork (leaf 18143082831881) (leaf 673482905652448238364382035976)) (.fork (leaf 673482905652448238364382052360) (leaf 673482905652448238364382052364)))) (.fork (.fork (.fork (leaf 673482905652448230117843501064) (leaf 673482904471784551806394269704)) (.fork (leaf 53331750035473) (leaf 4227345))) (.fork (.fork (leaf 4260113) (leaf 4292881)) (.fork (leaf 4309265) (leaf 4342033))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4374801) (leaf 29138736029701)) (.fork (leaf 46730922074117) (leaf 46732801155093))) (.fork (.fork (leaf 46732801122309) (leaf 64327134912533)) (.fork (leaf 30238247673863) (leaf 47832446984199)))) (.fork (.fork (.fork (leaf 65426780774423) (leaf 18143619768341)) (.fork (leaf 84114854322197) (leaf 84116465000473))) (.fork (.fork (leaf 693273020434023940974270644232) (leaf 4276505)) (.fork (leaf 85216110813211) (leaf 85216110829595))))) (.fork (.fork (.fork (.fork (leaf 85218258313243) (leaf 698225385127853240133640929290)) (.fork (leaf 4210971) (leaf 4292891))) (.fork (.fork (leaf 4325659) (leaf 4342043)) (.fork (leaf 34636831121435) (leaf 52228882915343)))) (.fork (.fork (.fork (leaf 52231030431771) (leaf 53328528793625)) (.fork (leaf 53328528793617) (leaf 53328528777241))) (.fork (.fork (leaf 53328528777233) (leaf 35736342700049)) (.fork (leaf 53328528744465) (leaf 53330676293657)))))) (.fork (.fork (.fork (.fork (.fork (leaf 53330676293649) (leaf 70925010083873)) (.fork (leaf 54428308889603) (leaf 54428443107331))) (.fork (.fork (leaf 54428711542787) (leaf 54429248413699)) (.fork (leaf 29140078370853) (leaf 24741763391493)))) (.fork (.fork (.fork (leaf 55528357437477) (leaf 29140078338053)) (.fork (leaf 55528894341157) (leaf 30239724216359))) (.fork (.fork (leaf 25841275035655) (leaf 30239321546759)) (.fork (leaf 56628540153895) (leaf 30239724199943))))) (.fork (.fork (.fork (.fork (leaf 31339772715047) (leaf 34638307647527)) (.fork (leaf 22542605918217) (leaf 732911281978543932467369508872))) (.fork (.fork (leaf 732911281978543932467369525256) (leaf 732911281978507899821858521096)) (.fork (leaf 732911281978543932467369525284) (leaf 732911280207620468745741565960)))) (.fork (.fork (.fork (leaf 4227369) (leaf 4260137)) (.fork (leaf 4276521) (leaf 4358441))) (.fork (.fork (leaf 4374825) (leaf 32438747504683)) (.fork (leaf 58827026571307) (leaf 737863646672391243276268879882)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4210987) (leaf 4292907)) (.fork (leaf 4358443) (leaf 95110776053797))) (.fork (.fork (leaf 95111849812011) (leaf 95110776053773)) (.fork (leaf 95115071037483) (leaf 95111849812005)))) (.fork (.fork (.fork (leaf 95110776004621) (leaf 95115071037477)) (.fork (leaf 95111849811981) (leaf 95115071168557))) (.fork (.fork (leaf 95115071037453) (leaf 742796666782183246296282071052)) (.fork (leaf 4227373) (leaf 4243757))))) (.fork (.fork (.fork (.fork (leaf 4292909) (leaf 4309293)) (.fork (leaf 4358445) (leaf 25841409253391))) (.fork (.fork (leaf 96211495673871) (leaf 747768376060085868192602570766)) (.fork (leaf 747768376060085868192602603534) (leaf 747768376060022817247728025614)))) (.fork (.fork (.fork (leaf 747768376060085868192602603558) (leaf 747768374289135386171611070478)) (.fork (leaf 69826437963823) (leaf 4210991))) (.fork (.fork (leaf 4358447) (leaf 32439284441139)) (.fork (leaf 63225610018867) (leaf 31339772813363)))))) (.fork (.fork (.fork (.fork (.fork (leaf 762625470141591779518863147028) (leaf 762625470141591777869394378772)) (.fork (leaf 762625470141591779518863261732) (leaf 762625468075538427215415115796))) (.fork (.fork (leaf 4227381) (leaf 4243765)) (.fork (leaf 4325685) (leaf 4358453)))) (.fork (.fork (.fork (leaf 4374837) (leaf 767577832769376733023948816406)) (.fork (leaf 35738356228151) (leaf 4210999))) (.fork (.fork (leaf 35737953558581) (leaf 31339772813353)) (.fork (leaf 31339772813337) (leaf 35737953558569))))) (.fork (.fork (.fork (.fork (leaf 35737953558553) (leaf 31339772715033)) (.fork (leaf 35737953542185) (leaf 35737953542169))) (.fork (.fork (leaf 31339638497305) (leaf 35737953443865)) (.fork (leaf 67624193450011) (leaf 67623924949019)))) (.fork (.fork (.fork (leaf 35738222026797) (leaf 33539064504365)) (.fork (leaf 68723570860077) (leaf 35738221977645))) (.fork (.fork (leaf 35738221912093) (leaf 68723839311917)) (.fork (leaf 68723570810925) (leaf 68723570745373))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 35738356244535) (leaf 35738356244527)) (.fork (leaf 35738356211759) (leaf 34638576148527))) (.fork (.fork (leaf 34638307647519) (leaf 787387293610801321311109300254)) (.fork (leaf 4358463) (leaf 792339658304644127970357018656)))) (.fork (.fork (.fork (leaf 792339658304644129070137081888) (leaf 792339658304644129070137147440)) (.fork (leaf 792339655980340863884071403552) (leaf 4227393))) (.fork (.fork (leaf 4260161) (leaf 4292929)) (.fork (leaf 4325697) (leaf 4358465))))) (.fork (.fork (.fork (.fork (leaf 4374849) (leaf 4399639)) (.fork (leaf 54430456635395) (leaf 54430590853123))) (.fork (.fork (leaf 54430859288579) (leaf 54431396159491)) (.fork (leaf 55531042086981) (leaf 46734412128261)))) (.fork (.fork (.fork (leaf 55530505150469) (leaf 802244386511814691661852196868)) (.fork (leaf 51132995575877) (leaf 4243781))) (.fork (.fork (leaf 4342085) (leaf 4391237)) (.fork (leaf 47834057990151) (leaf 50033081294923)))))) (.fork (.fork (.fork (.fork (.fork (leaf 58829174317131) (leaf 817101480593356630685620125706)) (.fork (leaf 44535523156043) (leaf 4211019))) (.fork (.fork (leaf 4292939) (leaf 4309323)) (.fork (leaf 4391243) (leaf 822053845287203943693542785036)))) (.fork (.fork (.fork (leaf 822053845287203942044074016780) (leaf 822053845287203943693542834188)) (.fork (leaf 822053845287149898848545570828) (leaf 4227405))) (.fork (.fork (leaf 4243789) (leaf 4292941)) (.fork (leaf 4309325) (leaf 4342093))))) (.fork (.fork (.fork (.fork (leaf 4391245) (leaf 43435743043599)) (.fork (leaf 61029271330891) (leaf 52232104534031))) (.fork (.fork (leaf 827006209980988204657079271438) (leaf 53332689952847)) (.fork (leaf 53331750412365) (leaf 44535523155985)))) (.fork (.fork (.fork (leaf 53331750412305) (leaf 53331750395921)) (.fork (leaf 50033618231379) (leaf 836910939368709852820780105746))) (.fork (.fork (leaf 48934106603603) (leaf 4211027)) (.fork (leaf 64327403610181) (leaf 117103961743429))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557166928214392852) (.fork (leaf 841863304062557166928214507588) (leaf 53332555800661))) (.fork (.fork (leaf 4243797) (leaf 4325717)) (.fork (leaf 4342101) (leaf 846815668756404478286534066198)))) (.fork (.fork (.fork (leaf 846815668756404478836625424406) (leaf 846815667870933741150711365654)) (.fork (leaf 846815668756404478836625522758) (leaf 53332690018391))) (.fork (.fork (leaf 4211031) (leaf 53332287348821)) (.fork (leaf 53332287332377) (leaf 851768033450220264447797690392))))) (.fork (.fork (.fork (.fork (leaf 4276569) (leaf 4325721)) (.fork (leaf 51133398212635) (leaf 52232909840411))) (.fork (.fork (leaf 67626072694811) (leaf 67626072629275)) (.fork (leaf 68725987057755) (leaf 68725718605901)))) (.fork (.fork (.fork (leaf 53332555767885) (leaf 68725987057749)) (.fork (leaf 68725987057741) (leaf 68725718556749))) (.fork (.fork (leaf 70926889394269) (leaf 53332690034775)) (.fork (leaf 53332690034767) (leaf 53332690001999)))))) (.fork (.fork (.fork (.fork (.fork (leaf 53332690001951) (leaf 69825498701903)) (.fork (leaf 866625127531762202371785605150) (leaf 4211039))) (.fork (.fork (leaf 53332690051105) (leaf 70925010329633)) (.fork (leaf 53332555800609) (leaf 70925010280481)))) (.fork (.fork (.fork (leaf 871577492225609515379708264480) (leaf 871577492225609516479219892256)) (.fork (leaf 871577492225609516479488327712) (leaf 871577492225609516479488393248))) (.fork (.fork (leaf 871577491081897872010833952800) (leaf 871577492225609516479488393296)) (.fork (leaf 4227425) (leaf 4260193))))) (.fork (.fork (.fork (.fork (leaf 4325729) (leaf 4342113)) (.fork (leaf 4366867) (leaf 4391265))) (.fork (.fork (leaf 124801482793059) (leaf 124801751228515)) (.fork (leaf 124801348558915) (leaf 124801751244899)))) (.fork (.fork (.fork (leaf 876496006111077417330701516834) (leaf 4276579)) (.fork (leaf 4358499) (leaf 4391267))) (.fork (.fork (leaf 64328477483107) (leaf 57731139264581)) (.fork (leaf 64328209031237) (leaf 55531981545509))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 61029942616163) (leaf 57731273482311)) (.fork (leaf 57731273482279) (leaf 891386950410734484999132217384))) (.fork (.fork (leaf 891386950410734484999266435112) (leaf 891386950410734484999266664520)) (.fork (leaf 4276585) (leaf 4309353)))) (.fork (.fork (.fork (leaf 4358505) (leaf 4391273)) (.fork (leaf 61030076801099) (leaf 61030076801067))) (.fork (.fork (leaf 67627146567755) (leaf 58830516477995)) (.fork (leaf 59930564993069) (leaf 68726792429613))))) (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 68726792233005)) (.fork (leaf 61029808201775) (leaf 906244044492249402425136169038))) (.fork (.fork (leaf 4358511) (leaf 4334095)) (.fork (leaf 67627817787491) (leaf 67627683438675)))) (.fork (.fork (.fork (leaf 68727329415221) (leaf 68727329300533)) (.fork (leaf 68727329169461) (leaf 921101138131064978430174593076))) (.fork (.fork (leaf 4243829) (leaf 65427854778423)) (.fork (leaf 4301323) (leaf 69827377979483)))))) (.fork (.fork (.fork (.fork (.fork (leaf 69827377979451) (leaf 137997233135739)) (.fork (leaf 68727732068411) (leaf 68727732002907))) (.fork (.fork (leaf 68727732002875) (leaf 137997098901563)) (.fork (leaf 70926889607285) (leaf 940910596906454227163330347068)))) (.fork (.fork (.fork (leaf 4227453) (leaf 4243837)) (.fork (leaf 4268551) (leaf 4325757))) (.fork (.fork (leaf 4358525) (leaf 4235779)) (.fork (leaf 70926889394241) (leaf 74225961426947))))) (.fork (.fork (.fork (.fork (leaf 80823165411331) (leaf 955748349207967563039883952259)) (.fork (leaf 4407683) (leaf 4432411))) (.fork (.fork (leaf 4440451) (leaf 4473219)) (.fork (leaf 4497955) (leaf 4505987)))) (.fork (.fork (.fork (leaf 4538755) (leaf 4563499)) (.fork (leaf 4571523) (leaf 108311895646339))) (.fork (.fork (leaf 960700713901814876047806603268) (leaf 4473221)) (.fork (leaf 91818415939715) (leaf 109410601984131)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 91819355463811) (leaf 109411541508227)) (.fork (leaf 109412615250051) (leaf 92919001325703))) (.fork (.fork (leaf 110511187370119) (leaf 110512261111943)) (.fork (leaf 92919001325701) (leaf 110511187370117)))) (.fork (.fork (.fork (leaf 110512261111941) (leaf 110512261243017)) (.fork (leaf 128106594902153) (leaf 85221748859011))) (.fork (.fork (leaf 111610833232003) (leaf 112711552835717)) (.fork (leaf 985462536780692576485103419406) (leaf 4407695))))) (.fork (.fork (.fork (.fork (leaf 85222151577731) (leaf 85222285795459)) (.fork (leaf 98416693764227) (leaf 116008879808643))) (.fork (.fork (leaf 99516339658901) (leaf 99516071190661)) (.fork (leaf 117108257235077) (leaf 117110136316053)))) (.fork (.fork (.fork (leaf 101716973527189) (leaf 119311307055253)) (.fork (leaf 118207768879239) (leaf 1005271996146404660473263865878))) (.fork (.fork (leaf 119311441272983) (leaf 4407703)) (.fork (leaf 4473239) (leaf 4522391)))))) (.fork (.fork (.fork (.fork (.fork (leaf 88520954912793) (leaf 119307817394201)) (.fork (leaf 1010224360840251973481186525208) (leaf 1010224360840251973481320742936))) (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 1010224360840251973481320841240)) (.fork (leaf 1010224359954776731096469012504) (leaf 1010214688548219814063071363096)))) (.fork (.fork (.fork (leaf 106115288539289) (leaf 4473241)) (.fork (leaf 4538777) (leaf 1015176725534081272640691126410))) (.fork (.fork (leaf 4407707) (leaf 4440475)) (.fork (leaf 4489627) (leaf 4571547))))) (.fork (.fork (.fork (.fork (leaf 103914654638235) (leaf 121506840682651)) (.fork (leaf 88521357615255) (leaf 106113677910169))) (.fork (.fork (leaf 106113677893785) (leaf 1030033819615609698666218127392)) (.fork (leaf 4538785) (leaf 124805644050563)))) (.fork (.fork (.fork (leaf 124805778268291) (leaf 124806583574659)) (.fork (leaf 99517413531813) (leaf 95119098552453))) (.fork (.fork (leaf 125905692598437) (leaf 99517413499013)) (.fork (leaf 96218610196615) (leaf 127005338443943))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 127004935774343) (leaf 1044890913106887354177939357734)) (.fork (leaf 1044890913106860332580175134758) (leaf 4407719))) (.fork (.fork (leaf 4456871) (leaf 4473255)) (.fork (leaf 4555175) (leaf 1049843277800734667185862017064)))) (.fork (.fork (.fork (leaf 1049843277800734667185996234792) (leaf 1049843277800703140339202981928)) (.fork (leaf 1049843277800734667185996464168) (leaf 1049828770395719859609753681960))) (.fork (.fork (leaf 4424105) (leaf 4473257)) (.fork (leaf 4506025) (leaf 4555177))))) (.fork (.fork (.fork (.fork (leaf 4571561) (leaf 97318390292525)) (.fork (leaf 103915460059181) (leaf 130303739125805))) (.fork (.fork (leaf 97318390243373) (leaf 103915728511021)) (.fork (leaf 97318390046765) (leaf 130304007577645)))) (.fork (.fork (.fork (leaf 103915460010029) (leaf 95118829920301)) (.fork (leaf 130303739076653) (leaf 103915459813421))) (.fork (.fork (leaf 130304812884013) (leaf 105015105904807)) (.fork (leaf 131404458745903) (leaf 1064700371882245078263190896686)))))) (.fork (.fork (.fork (.fork (.fork (leaf 1064700371882249584611597336622) (leaf 1064700371882249584611865772078)) (.fork (leaf 1064700371365736244199323451438) (leaf 1064700371882249584611865968686))) (.fork (.fork (leaf 4407727) (leaf 97318524526761)) (.fork (leaf 106114751783085) (leaf 132503030849709)))) (.fork (.fork (.fork (leaf 106114751766697) (leaf 132503030833321)) (.fork (leaf 132504104607917) (leaf 1074605100974805312646807699506))) (.fork (.fork (leaf 4407731) (leaf 134702322327605)) (.fork (leaf 1079557465668652625654730358836) (leaf 1079557465668639113206580805684))))) (.fork (.fork (.fork (.fork (leaf 1079557465668652625655669882932) (leaf 1079540540559590555808458506292)) (.fork (leaf 136905640845493) (leaf 4440501))) (.fork (.fork (leaf 4473269) (leaf 4555189)) (.fork (leaf 106115288703145) (leaf 106115288703129)))) (.fork (.fork (.fork (leaf 136902151184565) (leaf 101716973658265)) (.fork (leaf 136901614280873) (leaf 136901614280857))) (.fork (.fork (leaf 106115288604825) (leaf 136902151184553)) (.fork (leaf 136902151184537) (leaf 136901614182553)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 106115557187757) (.fork (leaf 106115557138605) (leaf 106115557073053))) (.fork (.fork (leaf 140200686117051) (leaf 140200686117039)) (.fork (leaf 140200686117023) (leaf 140200551768223)))) (.fork (.fork (.fork (leaf 141304358510783) (leaf 106115557171361)) (.fork (leaf 1109271653573446052925511303232) (leaf 1109271653573455060124766044224))) (.fork (.fork (leaf 1109271653573455062323789299776) (leaf 1109271653573455062324326170688)) (.fork (leaf 1109271653573455062324326301760) (leaf 1109252612881106658073752371264))))) (.fork (.fork (.fork (.fork (leaf 4424129) (leaf 4456897)) (.fork (leaf 4489665) (leaf 4522433))) (.fork (.fork (leaf 4555201) (leaf 4571585)) (.fork (leaf 4596271) (leaf 124807791796355)))) (.fork (.fork (.fork (leaf 124807926014083) (leaf 124808194449539)) (.fork (leaf 117111747322053) (leaf 125907840344261))) (.fork (.fork (leaf 112713432342661) (leaf 117111478853765)) (.fork (leaf 1119166712108040132263515553860) (leaf 114912724066501)))))) (.fork (.fork (.fork (.fork (.fork (leaf 119311307448517) (leaf 121510330736837)) (.fork (leaf 4473285) (leaf 4587973))) (.fork (.fork (leaf 127007486189767) (leaf 113812943986823)) (.fork (leaf 127008023060679) (leaf 118210990497927)))) (.fork (.fork (.fork (leaf 1124119076801887445271303995462) (leaf 1124119076506712518494186946630)) (.fork (leaf 114912858284231) (leaf 119311441666247))) (.fork (.fork (leaf 4407751) (leaf 4506055)) (.fork (leaf 4538823) (leaf 1129071441495734758279226654792))))) (.fork (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 1129071441495703231432567619656)) (.fork (leaf 1129071441200555326253214793800) (leaf 1129071441495734758279361364040))) (.fork (.fork (leaf 132506789224649) (leaf 4424137)) (.fork (leaf 4473289) (leaf 4506057)))) (.fork (.fork (.fork (leaf 4587977) (leaf 1134023806189564056888371396682)) (.fork (leaf 4407755) (leaf 4489675))) (.fork (.fork (leaf 1138976170883411369896294056012) (leaf 1138976170440675999679115264076)) (.fork (leaf 4424141) (leaf 4440525))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489677) (leaf 4587981)) (.fork (leaf 131405666967751) (leaf 131405532717255))) (.fork (.fork (leaf 132507191877839) (leaf 132505178595533)) (.fork (leaf 132505178595529) (leaf 132505178579145)))) (.fork (.fork (.fork (leaf 1148880900271092483464258256976) (leaf 1148876064014398190837610709072)) (.fork (leaf 4424145) (leaf 4506065))) (.fork (.fork (leaf 4538833) (leaf 134704470204565)) (.fork (leaf 1158785629363652716748094996564) (leaf 1158785629216065251710269030484))))) (.fork (.fork (.fork (.fork (leaf 136905641107669) (leaf 4538837)) (.fork (leaf 4587989) (leaf 1163737994057486516208356474966))) (.fork (.fork (leaf 136903762043081) (leaf 119311441666201)) (.fork (leaf 136903762043033) (leaf 136903762026697)))) (.fork (.fork (.fork (leaf 119311307448473) (leaf 136903762026649)) (.fork (leaf 136903761928345) (leaf 121510733439131))) (.fork (.fork (leaf 121510733373595) (leaf 1178595087991454503741959667804)) (.fork (leaf 4587997) (leaf 140202699579599)))))) (.fork (.fork (.fork (.fork (.fork (leaf 140202699579551) (leaf 4563499)) (.fork (leaf 127008828317795) (leaf 127008828055651))) (.fork (.fork (leaf 1193447346517305449837751713954) (leaf 4407779)) (.fork (leaf 4440547) (leaf 4473315)))) (.fork (.fork (.fork (leaf 4588003) (leaf 134705544192197)) (.fork (leaf 135805726941411) (leaf 135805190037703))) (.fork (.fork (leaf 135805190037671) (leaf 127008828350631)) (.fork (leaf 136905372803303) (leaf 132506789404841))))) (.fork (.fork (.fork (.fork (leaf 136904835915977) (leaf 136905372803301)) (.fork (leaf 132506789388457) (leaf 136904835899593))) (.fork (.fork (leaf 136904835899561) (leaf 136905372803273)) (.fork (leaf 136905372803241) (leaf 132506789159081)))) (.fork (.fork (.fork (leaf 136904835670185) (leaf 141303956250857)) (.fork (leaf 131407411962059) (leaf 132507057873069))) (.fork (.fork (leaf 132507057823917) (leaf 132507057627309)) (.fork (leaf 140203907735787) (leaf 132507192090799)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 140203907735783) (leaf 140203907735759)) (.fork (leaf 140203907735727) (leaf 132507191861423))) (.fork (.fork (leaf 140203773255855) (leaf 141304358904047)) (.fork (leaf 1228113899115946189564484649072) (leaf 1228113899115955196763739390064)))) (.fork (.fork (.fork (leaf 1228113899115955198962762645616) (leaf 1228109365533442170262822191216)) (.fork (leaf 1228113899115955198964373258352) (leaf 1228113899115955198964373520496))) (.fork (.fork (leaf 4424177) (leaf 4456945)) (.fork (leaf 4489713) (leaf 4506097))))) (.fork (.fork (.fork (.fork (leaf 4530727) (leaf 4555249)) (.fork (leaf 4588017) (leaf 135806129692899))) (.fork (.fork (leaf 134706483716275) (leaf 136905641320661)) (.fork (leaf 136905641320629) (leaf 136905641205973)))) (.fork (.fork (.fork (leaf 136905641205941) (leaf 136905641074869)) (.fork (leaf 1238016210652010589123188785268) (leaf 4473333))) (.fork (.fork (leaf 140204444672243) (leaf 136905775538391)) (.fork (leaf 140204444672231) (leaf 140204444672215)))))) (.fork (.fork (.fork (.fork (.fork (leaf 136905775440087) (leaf 141304358969591)) (.fork (leaf 1247920940039696207939779362936) (leaf 1247920940039705215139034103928))) (.fork (.fork (leaf 1247918824308831417896466317432) (leaf 1247920940039705221736103870584)) (.fork (leaf 1247920940039705221737177612408) (leaf 1247920940039705221737177874552)))) (.fork (.fork (.fork (leaf 4424185) (leaf 4456953)) (.fork (leaf 4473337) (leaf 4497955))) (.fork (.fork (leaf 4522489) (leaf 4555257)) (.fork (leaf 4588025) (leaf 140204578857083))))) (.fork (.fork (.fork (.fork (leaf 140204578791547) (leaf 140204578660475)) (.fork (leaf 140204578398331) (leaf 4465183))) (.fork (.fork (leaf 140204578889967) (leaf 140204578889919)) (.fork (leaf 140204578824383) (leaf 140204310388927)))) (.fork (.fork (.fork (leaf 140203773386943) (leaf 1262776220732490710621275799678)) (.fork (leaf 4407807) (leaf 4432411))) (.fork (.fork (leaf 141304358969585) (leaf 141304358969537)) (.fork (leaf 141304358904001) (leaf 141303956250817))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1089541) (leaf 1105927)) (.fork (leaf 1122313) (leaf 1171471))) (.fork (.fork (leaf 1220629) (leaf 1237015)) (.fork (leaf 1318945) (leaf 1351717)))) (.fork (.fork (.fork (leaf 1368103) (leaf 1384489)) (.fork (leaf 1400875) (leaf 1515577))) (.fork (.fork (leaf 1548349) (leaf 1564735)) (.fork (leaf 1581121) (leaf 1613893))))) (.fork (.fork (.fork (.fork (leaf 1630279) (leaf 1663051)) (.fork (leaf 1679437) (leaf 1695823))) (.fork (.fork (leaf 1712209) (leaf 1728595)) (.fork (leaf 1777753) (leaf 1794139)))) (.fork (.fork (.fork (leaf 1810525) (leaf 1826911)) (.fork (leaf 1876069) (leaf 1908841))) (.fork (.fork (leaf 1925227) (leaf 1941613)) (.fork (leaf 1957999) (leaf 2007157)))))) (.fork (.fork (.fork (.fork (.fork (leaf 2023543) (leaf 2072701)) (.fork (leaf 2089087) (leaf 2105473))) (.fork (.fork (leaf 98416558759961) (leaf 99516070404121)) (.fork (leaf 117108256710681) (leaf 137998977949721)))) (.fork (.fork (.fork (leaf 11678081070) (leaf 12885426187)) (.fork (leaf 548875) (leaf 13422362635))) (.fork (.fork (leaf 13422911560) (leaf 13691347020)) (.fork (leaf 16107044875) (leaf 16107266160))))) (.fork (.fork (.fork (.fork (leaf 1335443) (leaf 11275493416)) (.fork (leaf 11678146606) (leaf 12080799796))) (.fork (.fork (leaf 12215017526) (leaf 12886106176)) (.fork (leaf 1597587) (leaf 13422977096)))) (.fork (.fork (.fork (leaf 13691412556) (leaf 13825630286)) (.fork (leaf 14228283476) (leaf 14362501206))) (.fork (.fork (leaf 16107331696) (leaf 11677319203)) (.fork (leaf 11678277678) (leaf 12214255651))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12885426211) (.fork (leaf 12886237248) (leaf 548899))) (.fork (.fork (leaf 13422362659) (leaf 13423108168)) (.fork (leaf 13691543628) (leaf 13825064995)))) (.fork (.fork (.fork (leaf 16107044899) (leaf 16107462768)) (.fork (leaf 95668786282536) (leaf 98967321215016))) (.fork (.fork (leaf 100066832859176) (leaf 105564391079976)) (.fork (leaf 109962437656616) (leaf 112161460944936))))) (.fork (.fork (.fork (.fork (leaf 113260972589096) (leaf 116559507521576)) (.fork (leaf 117659019165736) (leaf 131952670539816))) (.fork (.fork (leaf 98967723868206) (leaf 100067235512366)) (.fork (leaf 105564793733166) (leaf 11677491246)))) (.fork (.fork (.fork (leaf 13087653934) (leaf 109962840309806)) (.fork (leaf 112161863598126) (leaf 113261375242286))) (.fork (.fork (leaf 116559910174766) (leaf 117659421818926)) (.fork (leaf 131953073193006) (leaf 100067638165556)))))) (.fork (.fork (.fork (.fork (.fork (leaf 105565196386356) (leaf 109963242962996)) (.fork (leaf 112162266251316) (leaf 113261777895476))) (.fork (.fork (leaf 131953475846196) (leaf 105565330604086)) (.fork (leaf 109963377180726) (leaf 112162400469046)))) (.fork (.fork (.fork (leaf 113261912113206) (leaf 116560447045686)) (.fork (leaf 117659958689846) (leaf 131953610063926))) (.fork (.fork (leaf 12885450816) (leaf 109964048269376)) (.fork (leaf 112163071557696) (leaf 113262583201856))))) (.fork (.fork (.fork (.fork (leaf 116561118134336) (leaf 117660629778496)) (.fork (leaf 131954281152576) (leaf 13422362691))) (.fork (.fork (leaf 13423370312) (leaf 13691805772)) (.fork (leaf 13825065027) (leaf 16107044931)))) (.fork (.fork (.fork (leaf 16107724912) (leaf 112163608428616)) (.fork (leaf 113263120072776) (leaf 116561655005256))) (.fork (.fork (leaf 117661166649416) (leaf 131954818023496)) (.fork (leaf 113263388508236) (leaf 131955086458956))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 117661569302606) (leaf 131955220676686)) (.fork (leaf 131955623329876) (leaf 2236427))) (.fork (.fork (leaf 2236555) (leaf 2433035)) (.fork (leaf 2433163) (leaf 2465803)))) (.fork (.fork (.fork (leaf 2482187) (leaf 2531339)) (.fork (leaf 2629643) (leaf 2629771))) (.fork (.fork (leaf 2727947) (leaf 2891787)) (.fork (leaf 3121163) (leaf 3678347))))) (.fork (.fork (.fork (.fork (leaf 3776523) (leaf 3776651)) (.fork (leaf 4071435) (leaf 4071563))) (.fork (.fork (leaf 4137099) (leaf 2236563)) (.fork (leaf 2433171) (leaf 2629779)))) (.fork (.fork (.fork (leaf 2891923) (leaf 3350675)) (.fork (leaf 3481747) (leaf 3580051))) (.fork (.fork (leaf 3678355) (leaf 3858579)) (.fork (leaf 4071571) (leaf 4137107)))))) (.fork (.fork (.fork (.fork (.fork (leaf 2236451) (leaf 2236579)) (.fork (leaf 2433059) (leaf 2433187))) (.fork (.fork (leaf 2465827) (leaf 2482211)) (.fork (leaf 2531363) (leaf 2629667)))) (.fork (.fork (.fork (leaf 2629795) (leaf 2727971)) (.fork (leaf 2891811) (leaf 3121187))) (.fork (.fork (leaf 3481763) (leaf 3678371)) (.fork (leaf 3776547) (leaf 3776675))))) (.fork (.fork (.fork (.fork (leaf 4071459) (leaf 4071587)) (.fork (leaf 4137123) (leaf 18322096168))) (.fork (.fork (leaf 19932708904) (leaf 21543321640)) (.fork (leaf 22348628008) (leaf 23690805288)))) (.fork (.fork (.fork (leaf 25569853480) (leaf 30133256232)) (.fork (leaf 30938562600) (leaf 33354481704))) (.fork (.fork (leaf 33891352616) (leaf 18322145326)) (.fork (leaf 19932758062) (leaf 21543370798)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 22348677166) (leaf 23690854446)) (.fork (leaf 28522692654) (leaf 30133305390))) (.fork (.fork (leaf 30670176302) (leaf 30938611758)) (.fork (leaf 33354530862) (leaf 33891401774)))) (.fork (.fork (.fork (leaf 18322194484) (leaf 19932807220)) (.fork (leaf 20335460404) (leaf 21543419956))) (.fork (.fork (leaf 28925394996) (leaf 30938660916)) (.fork (leaf 33354580020) (leaf 33891450932))))) (.fork (.fork (.fork (.fork (leaf 18322210870) (leaf 19932823606)) (.fork (leaf 21543436342) (leaf 23690919990))) (.fork (.fork (leaf 25569968182) (leaf 30133370934)) (.fork (leaf 30670241846) (leaf 30938677302)))) (.fork (.fork (.fork (leaf 33354596406) (leaf 33891467318)) (.fork (leaf 18322292800) (leaf 19932905536))) (.fork (.fork (leaf 20201340992) (leaf 20335558720)) (.fork (leaf 20738211904) (leaf 21543518272)))))) (.fork (.fork (.fork (.fork (.fork (leaf 22348824640) (leaf 22885695552)) (.fork (leaf 23019913280) (leaf 23691001920))) (.fork (.fork (leaf 27449098304) (leaf 28522840128)) (.fork (leaf 28925493312) (leaf 29328146496)))) (.fork (.fork (.fork (leaf 30133452864) (leaf 30670323776)) (.fork (leaf 30938759232) (leaf 33354678336))) (.fork (.fork (leaf 33891549248) (leaf 2236483)) (.fork (leaf 2236611) (leaf 2433091))))) (.fork (.fork (.fork (.fork (leaf 2433219) (leaf 2465859)) (.fork (leaf 2482243) (leaf 2531395))) (.fork (.fork (leaf 2629699) (leaf 2629827)) (.fork (leaf 2728003) (leaf 2744387)))) (.fork (.fork (.fork (leaf 2891843) (leaf 3678403)) (.fork (leaf 3743939) (leaf 3776579))) (.fork (.fork (leaf 3776707) (leaf 4071491)) (.fork (leaf 4071619) (leaf 4137155))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 18322358344) (leaf 19932971080)) (.fork (leaf 20201406536) (leaf 20335624264))) (.fork (.fork (leaf 21543583816) (leaf 22348890184)) (.fork (leaf 23019978824) (leaf 23691067464)))) (.fork (.fork (.fork (leaf 28522905672) (leaf 28925558856)) (.fork (leaf 29328212040) (leaf 30133518408))) (.fork (.fork (leaf 30938824776) (leaf 33354743880)) (.fork (leaf 33891614792) (leaf 34294267976))))) (.fork (.fork (.fork (.fork (leaf 18322391116) (leaf 19933003852)) (.fork (leaf 20335657036) (leaf 21543616588))) (.fork (.fork (leaf 28522938444) (leaf 28925591628)) (.fork (leaf 30133551180) (leaf 33354776652)))) (.fork (.fork (.fork (leaf 33891647564) (leaf 18322407502)) (.fork (leaf 19933020238) (leaf 21543632974))) (.fork (.fork (leaf 23691116622) (leaf 25570164814)) (.fork (leaf 28522954830) (leaf 30133567566)))))) (.fork (.fork (.fork (.fork (.fork (leaf 30938873934) (leaf 33354793038)) (.fork (leaf 33891663950) (leaf 18322456660))) (.fork (.fork (leaf 19933069396) (leaf 21543682132)) (.fork (leaf 30133616724) (leaf 30938923092)))) (.fork (.fork (.fork (leaf 33354842196) (leaf 18322473046)) (.fork (leaf 19933085782) (leaf 30133633110))) (.fork (.fork (leaf 30938939478) (leaf 33354858582)) (.fork (leaf 18322686064) (leaf 19933298800))))) (.fork (.fork (.fork (.fork (leaf 20201734256) (leaf 20335951984)) (.fork (leaf 20738605168) (leaf 21543911536))) (.fork (.fork (leaf 22349217904) (leaf 23691395184)) (.fork (leaf 25570443376) (leaf 27449491568)))) (.fork (.fork (.fork (leaf 28523233392) (leaf 28925886576)) (.fork (leaf 29328539760) (leaf 30133846128))) (.fork (.fork (leaf 30670717040) (leaf 30939152496)) (.fork (leaf 33355071600) (leaf 33891942512)))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h sub fit,bLLLLLR h sub fit⟩,⟨bLLLLRL h sub fit,bLLLLRR h sub fit⟩⟩,⟨⟨bLLLRLL h sub fit,bLLLRLR h sub fit⟩,⟨bLLLRRL h sub fit,bLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h sub fit,bLLRLLR h sub fit⟩,⟨bLLRLRL h sub fit,bLLRLRR h sub fit⟩⟩,⟨⟨bLLRRLL h sub fit,bLLRRLR h sub fit⟩,⟨bLLRRRL h sub fit,bLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h sub fit,bLRLLLR h sub fit⟩,⟨bLRLLRL h sub fit,bLRLLRR h sub fit⟩⟩,⟨⟨bLRLRLL h sub fit,bLRLRLR h sub fit⟩,⟨bLRLRRL h sub fit,bLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h sub fit,bLRRLLR h sub fit⟩,⟨bLRRLRL h sub fit,bLRRLRR h sub fit⟩⟩,⟨⟨bLRRRLL h sub fit,bLRRRLR h sub fit⟩,⟨bLRRRRL h sub fit,bLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h sub fit,bRLLLLR h sub fit⟩,⟨bRLLLRL h sub fit,bRLLLRR h sub fit⟩⟩,⟨⟨bRLLRLL h sub fit,bRLLRLR h sub fit⟩,⟨bRLLRRL h sub fit,bRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h sub fit,bRLRLLR h sub fit⟩,⟨bRLRLRL h sub fit,bRLRLRR h sub fit⟩⟩,⟨⟨bRLRRLL h sub fit,bRLRRLR h sub fit⟩,⟨bRLRRRL h sub fit,bRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h sub fit,bRRLLLR h sub fit⟩,⟨bRRLLRL h sub fit,bRRLLRR h sub fit⟩⟩,⟨⟨bRRLRLL h sub fit,bRRLRLR h sub fit⟩,⟨bRRLRRL h sub fit,bRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h sub fit,bRRRLLR h sub fit⟩,⟨bRRRLRL h sub fit,bRRRLRR h sub fit⟩⟩,⟨⟨bRRRRLL h sub fit,bRRRRLR h sub fit⟩,⟨bRRRRRL h sub fit,bRRRRRR h sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [43893531317140859200334999466348545,200727545010089187232423986057945059335,43974660955555465882030788471492618,4714380351965818014967838674956,204715715923834479875035254791665913871,2795589178279578608743152335584827031729545696354209435667,42512821916204311943080085215842324,180786690887057399443871323876139208725,180786690887057399443871356862830219286,4536095224758256227553485590551,32886730854116157514563312765433374896712696565787,180786690877151461277949113996616962092,281815159094122286975633414628268478512,334986226591506927531424742891830644798,43567269502090665129625028923592846,252573765581478272060221599536183152801,196739373710084838716613996437802586343,180786691055414826934773596026428461294,180786691055414826935007800800579948784,3169205089899514502266808701169,34400878286054996355003299541553396,139864740085,145237709047,281815159004971260743622292214492958969,271179793743935201530920368754601496826,24989711405599679413259709092335868,147387617533,2951377208353343733151826252031,139865002241,146311647490,142013272323,42918648374063510722972253082226951,159516447083345077272912675471578501384,3288099320137791868688260272393,3288099321908733349556975440138,1484759985806680735895459857299617038740705919328588044,16552427071220186437709225433370894,3268289863133344097525284802831,28337441763843861025041,233962301564917945434128989302559871250,3169281252668872079474821173523,212686865157322237048527551546085904667,200727545010068634460472869235045372190,196739374185455023761055332349967995167,196739373700178900550691733777695379745,25962128087993308903481781278216514,26936109646286007343011323707789645,43162096766047774152942870219264334,24989711368122979023220606944547183,24990355211791360284353322327609718,43242750948432238402841872903016843,329669314608361220000863092695000158642,271179793743935201531046476141237637556,3149471794041146863022618120629,4199373111202938668743448072630,34401432955729768821830085427597752,13551206771318290057432985033331701305303539540102391129600726042970156598961938881035536556986809,14485701099534781043843240611188886753693430293465833619511557888965189420902299923943979634233786,13684705961063346967229068231562588946968554354192070097066610734783127388535292713938107171443131,12883710822593005508470666526442906020653463187875240062540624064103976722150469065321756596736444,25962722349988821341376621411570111,289791500535351403257753963260164870593,40242836246231324739646833957540290,34888101785837554388561591848636867,40891863459700451058728490971697605,289791500822561956476607493682885169606,311059148824479106845913790120268009927,36348603640774365979220955191316937,7405832655303098032840251780702353120066325922972034339275,329669314529129430118844100839923421645,18590801184194187134869865147614678076857564333546921682242875860003970051970618034914358422770126,44542568424457712653901311507501520,200727545010123037155373195676716569041,329669314667782341886975683652945973715,204715715923870748239973569215937515989,1481023850745188219424541034165966853116376,329668097554835392831448998308226798042,40242826342711010456606833787802076,18323802804704073374570487434343484062532226268252340085999495659026192586248037966161488161903071,24502874109260193320881697697501665,24502874146735860711267074377716194,4679294935951483239532301651893425728302890255754867444912193277720370346370247939144996091711882261405209062,220668398984582678007402633110841856489,200734117808355358642840545602935656939,17956680032905167132019111643901693176173963398905375636960693950427566840096573813984031345316332,26936099741556029352577140663914991,1644360053834124834132871930343372253204976,1481004571746774251303190768474693575119345,18190303614959016672281067143013987938708634206038134533673651626283122122603831374142792823575027,4199373112531194322840518398454,42350324925871564904188193846432247,42674843479529991630971349867008504,41701287818554711450621881805279737,42025806372213138177405037825855994,41701525532058245126122195164402171,42837340469862738669863241236419068,42999599746691952033254819246707197,5268800961895575607762986799614,5189572799381311270169442849279]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 41503458231058998615866068137061410624482312641529612602614247284421652954464498541036169803565412946831043713819817619083911466392257533889740291468704070562610523449446731300924484412864190605768674981841887342145424737942113926787916034969183479605457226216416103838604790894895490534124444100874033560429130392543480489913482541908993765006293817865364573246348481838091009440686419338228876503807309999011592718700438528418702982089790577247209343096947628803025873108895308602454451862179804449244185469215572937639577026992919229634969166678533634509051301815883101001854861758789464192361200589114638269176462283045770447821078538110089268822227764685796525480638174820543518776298687346735575638962092780074962393152015564476847558409049125060642317545382613716807506555038757550079297380644967309838191009658220736184311748123350703768431319527639399491297377675166583683864960570974962016198989587857271842338205346054433951432301012527564430885686326115803909011559413067224981691844667577374194135161863508265040538269196401259559427844048577831198570453015357849458147244756583275185528806207417903036459663621902491015895664227658893332757016242703220169490590051468349717821407333672935868764048514806612913971600388990946494326735466559263139134536139053674746209591290376543483455036469024188528484149695948728041419123609031800114540531654283897429799111433167856932410251333284957312268587006349704081844761171554753011750837534024251998392941846589483566940281124836121010955847478694149733980412185383315181488739934409912051329234987998170762069782370229138561981266764853366035734874800095351214396445483561784809550461153168827530789771306965241351863499448044155324551220940974600934547363024345214161510786871809086419663766324907437253561131842144196697032891310673036107737642029603639150704390731206052100625016148727507796575794649942239744811281906932840504566361915543050381807188368052550972618021703864301157481624116991449451914657141482919605834134504022004077411555507844018461059435469145601319303415737273818277124830187073515521232661862764477889057438396751659806364075199489619387715348621596459506019309144482551087882724327496742928293081208096759265640398496005094752015688941521136933480563828167593936791149341290821916418965194151514802145568970518046383673036264647574843641805292510336077331567427316211181929566437598356702919975769154131102850615645480394825175547236905818137518603508035503965120843359219041800648235554017028836975689798051330337938182951039573854693027347720955630012782772459400530042021847815809937772035264480803286614345922656624886832183744909235309606311707157356910903138964067336928245405618071053803732246245043966150625012880088407290536841553798100992077787473349638532837914072138382588105095047549442515390772221082561640528236574629363209342400666286753063795858207606585164139500081897473734517164105819252488223716083038782599773800249658363306099344720385739811887499190764401439801738562718334763751095343761648212025558844954441067646519266866853631859616801294151734823561329875945621274109433652691976775330383109162968330556458986809289115803796308515802499278780202619304871176879484212531361639238916604246711524581452976227778520497822687483382449501942000873637500610553459114598)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [43486615319706200879726026239840769,18290428007267809332393333785490685694080635980523602632264919201649788672249798899925119171400198,45434994447018386152554990564086280,138791064073,138791326218,138792374795,138791981581,138792243726,138792636943,41944676733798531495709248820711952,41944914447302065171209562179834385,5120248157181329974775091892754,139867361811,139865526805,139865788950,139866051095,139867099672,145238495770,145237447195,145240330780,145236660765,145236922910,145237840415,145238626848,18056804425213959614271109721072290048206888202957758489756115458048415120525457897408617901036065,18056804425213959792131378286378390931545965173390843735551961525794233389742541339766357693141538,146312434211,18190303614959016494420798577707887055369557235605049287877805558537303853386747931785053031469604,44218049870799285927118155486925349,140937826854,140938351143,140939924008,140940448297,42593713841115384949275560861864490,142011306540,142013207085,142014190126,143087669808,143085048369,143086752307,143087014452,143087276597,43242988661935772078342186262139446,144159969847,144158790200,144159576633,144160363066,147384930875,147384472124,147385389629,147384996414,147386044991,147385913920,147387486785,147384406595,148459721284,148461097541,148458738246,148459786823,148460048968,18457301994449130254720176290979081069694895300899630884121185759515081319109328000537923292336713,149531955786,149532217932,149533790797,150607008334,150606221903,18724300373939244015019554004250275084020233366194212480364565960492858784831908069290793553203792,18724300373939244192879822569556375967359310336627297726160412028238677054048991511648533345309265,42918886068220688735045050043634259,43243404621879115461828206064210516,41945350216704183943947613135671893,41863963074673623860926996015354454,43162037289307330768059620097659479,42513000181990477314493308056506968,8762595218031459531729805416698457,8762595218031459531729811590746714,8762664557181212124314915003830875,42269611266746657269405941041074780,132931562292566370073920231939003257437,127614650230198544068040666104337928798,44542112777886345611356556604084831,34401264526974030852492955592594016,1654200045326939704276487430826623694495060979016405167187588628292255444209221054812565639777,14485701099534781066109697962998140510369124144917106417028786095419348169349143330769375714185826,30830976061325863755319075576124004,24014917728421016185349848862823013,3169281252668908119266956415590,3169281252668872081673844429415,4437086614293784211702045217385,4437086614293820249297304687210,3763492480381300689683561189995,3624840776211147409582807519852,3941850147122770305940413682286,3307908778618033211142551573103,3466384448673483194015612342896,4952064842608042356492755145329,2931567749578026538715247284850,2931509719957967308410813944435,3347527697054273456135469601396,3684254645279851767947855532661,3565412400770423373424914338424,3288099321908733349558586053241,3288099321908679299764377227898,4555904681762703998716461060731,4555904683533645479585176228476,3565412400770423369019350585981,4199373111202938668743985861246,4120135278462438794664872514175,3565412400770423373417397097089,4595504256057592763350442840706,4595523601084369933857033032323,3406956072347351475513652417156,4437086614293820240499064181381,4437086614293820249297305211526,4437086614293820249295157203591,3169281252668908119269104423560,2931567749578026538715785073289,2931567749578026538715784155786,2931567748397308810611199840907,4496476307207549781085215986316,4476666848432160529054062219917,24014927634359182107612508970029711,28559851265248772635984480359682704,34401432955729768767786889899152017,4437085405367964597072870511250,26936278003712760627722096963097236,329669314667782341886975677055876207253,354244615838900883189965544579389297305,36997412994931202370416971840918172,34238985495089327314007140776120989,147921341851352757585156687476782863766896973717193927858464345121132166329668056472047420871230460575,666203901988615251419360451367577211490537442715865858610042305514641558466983824264245676662232283268204159352017571,354247131342993247830427383323773178533,18290428008263973559745501190925182102478409031117761104886693160167621028837089218389942363853479,372203474579307724337596985681841820329,3479275619725248328983523385117586881175982763,2700651025758472939899007879572004011414189,2700651025758472939898860197533023278109358,233962301564954213651421258353375974064,26773880095735248403402004212552372,40891863459698679306395162180883126,30830530399283615249887734573470391,571202995011140654066772498548602889889401458891310460820452000723006780822813549184148015835594788803258,571202995111265043888220416490896695349473908173201592396507968471724895797149406633910655726542490014395,233962301564917945138872997732151694015,334986226650931676194563843172215820993,34401264526975211570229864594412227,3211666673355196804509224523548354820213674693,2945653665003042088581688901435088437088966,28559851265248772599960081387229897,22068687921332918247471179847045834,26286993318060046824709804441834187,204715715834672574343773432228915319500,24015403003335005581424214561460943,204715715923870747649659740058528387795,24015403003335005581428613681812181,174443973988401363246565036099699655027577094983116954663274222294,36997412994932088985341109347816152,43486476661956663344217073532375770,34238985495089327422093531833012955,34401264526974473646414915732411102,303084186616800300898129499820508058335,27748455804794756830026510030836450,36348613619248819002193903611187940,34401264547527393225536329593557733,180786690887019922300633359198328099561,36348613619248819020208301852234476,7405832655303098032860191660972618321080153553078332101359,7405832655303098032860191661111268814701209764465127920368,37321971167507623768772758745551603,2931567749430452586125570872053,334986226650931676047007904981048890103,36348603708474949747400941826478842,45369566012941067295329236077933130336220864181907315371950356183889980536189106856676118967402379933021876869011999868162813,2901980534962489597410538748409165874565886,2700651025271695116664775025046064295482114,297767842768954025997386648549674226438,3049099504547007381474554782094345973371656,36348613611995263976402144514282253,180786690877151461277949113992590136078,5716005690453829319751669583890992020991286702870476554593956040053519,329669314667782341886561350289278374672,30830530399283615051696364278158098,334986226591506929154738201590283113235,3049094187148236516265884678856758157972244,200732819238771281090642962350982337303,862311080207371770828475226045567417779263266879826537581291836186,204715715527663444600999124053932512027,18323802804704073374570487434437855394801109964358995824636354340005972090638566006819056966013726,2814859607507293618933214021940750292456223,1030085803425866628615685378850,52093929536524157817639,4679294937045208848556180566210933211393489934490905010826945226533327557114794762197816191847733135560250152,2337505251030925999026462626603,125910553389,236968727547448260767086522290024252662352056466834517009813836594,7405832655303098032851550218666524904986062293192180732724,289791500574969112473386983034631885622,128983942544662694295178733459481759675131256476475,14274088619335996136731482770584468542482027324,180786690877151461277913056608269046590,362234832558000212017263669949102101312,285803329829580036330057194135986017090,121319087369427989526499044688662689905019254313796,4437085413632196007489959269189,676054403537713871222663957201798898376603206561783160125519102523532131411082818477867654686604229711823811515618121,18724300373939244066905266484933694190545364796231793626693326247048981063158877982359881739506507,676054403537713871222430239916090137449981282714169201824004257846789862911725560688985942085148193857969224459326285,41378651200962255659665772335010638,36348613544293647100473241506714447,993845963730354090201080174089524756296421469681980240,334986226591506925170187458264700818257,2989209807968922211905000851186354768155474,303083537579696611560004540344373089108,329668097554835392536229035534836044630,24015403000916416018380011912565591,34401264547528721391100839246730073,34401432955731096933360196986868570,196730206031224964590385961888771511131,2700646372324623240917706738804126041772894,1644360053833817841928238240636792017687391,904041075565377901303083763644125965554756691874288481,4437078158896686718790319641447,30830530399283615249872344632398696,2700651024622568841397317967286723029668713,24014927634359181999515119844037483,25962752021862366931282223063634797,24015403004544226548935222699987828,289791500624483086086589599843102626678,329669314667782341886993698053066068856,329669314667782341886993695853505942393,24503042583960572545713158968775546,22124778546456907211651537655579851583191946112,329669314529129430709572300759698510721,329669314667782341887047811617607127938,522114914886346645244319221954640389460030252509711884810450434841035591311543299722471491641850887083080584859325318,24989711416483701102559725712348040,2700650360008570947728389912633887377757067,2700651025758472939898860269590617316037516,196730287180676464602305767809564775310,329669314667782337606862684192157209487,24502874167286566609022247913329553,24014897915335315691232747059418005,41378651200962255605622568215614358,329669314529122172874523561740882940823,24014917722376239405217926751720344,334986226591504509679515244874985903002,1256612733161749571786807640473962587088766604976146953633372402382908300477840714415052738430023334204318,163707095806951563424863613256766459896982276576161,348267877318712142683245419468543038371,1377018815095212671564847581162046186099149934054970276,351586159847331051444157930458828608421,4679294940052678595125858890471064578803048635714819427681612875388663393726354070961614010484775085804721064,84329853010420141714725934012471553968664523480898200156003782527242014898410921754640473086957386070498014761899,38332820853849198213741139103270344247451116762343613113603172299232482847232860610270763386035919285005179786156,34401432944848993723449451261203373,212686864563100137711684613937781183406,229281494473111956154418974833417636604073476965374564453650045962501280967959326440395702,303083537579696610674488624275496637368,346274602856122751956330644648507904953,251163716875142570507508009519635622901286116679182749777710555787208084498190783723180989,359053624936848659371365312,25962128092829455029901055595910083,2703702151933648721566110946244,196734181413217840965418184187691832261,334986226650931677965757552016664302534,24014917728421016149312254945530824,281815159173344404860799690075618579401,301058098604420250374247371,24015403003334267693638067280942029,24015403000916416018380011912860622,204715715834672573900997489475398570959,40891804028902583452531050313159635,329669314529122173021520912824122381268,22068687851210498055109441380160469,334986226591490000208712833665045631958,41378651200962697913131583367779287,40242836246231619959596413208761313,19983809010063978008470333803460376989959361513,334986226591506927531406708697816896500,763345602656369542632843662784233343898267500649288699,22124778550444591446594294754788921208657581052,204715715923871956427869355706405229565,181246185890695916327758966361804713454756364194815]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 514666669177039338592829129538467945978877641803164031797731017861025175064591865878405074612244897760896185567237856771571522679625612390316921565335351221336094994674351509013874077135450455064530533304117196220734018388291879287915528622500947825539877727578273575393735300934031949376743076390521704011848274009478144287415223411299450247496336227572635671576004222587144649110841001763140969608971406063447755942185423550124806229848877032920050822284821090412947561022883295181563339399739671671446393179282383367800863482143952181037890474367544007941751607672686335458255350023660277842657636523185898131866123770766978182144389619091786902947689540316934676767290985965420761942629438324699101779644546010017151409010568459221205939478671827880055215243228332513839737940880138800397183696123245802644870187739150549621415837853610751598287770575750236428530232511674790387101170222905777912223533113473103385623764781712355099480807228318122509182901961139027101572600709349605028922436351175033169673245285218877989869144921712046088586319160075326864362686723637406832163035450420036060782940024041191490912178186734653409093544970349358755897306733588824245134192792849269244805945840987232819322491420591279400120074030179256135101127381196835086249563107535174940226596721056276705072237697485027803396624392942051998395900432165905668731095450058449525475500900259731662256670576184976592556085884561704226817303585511520764410644567413389829692578521861938312883464388126469851142792332121655631684244163180199385044703202359121759087267149839879916188251730102803312926042738387390757150655158034467950946318909949470783840750783507467037769406766397460863505867912531833547322754530281065346179263734852618982223565539079819058134885559765936579230153181416767093510907628654132742613927981638922617956791304775317225642806840693977846723626889619643920835982237415244881565658175990459712529576346989623182780011258241481524960438221553048218573524008373787259545019291099199092828666769824978760495124615099459331720289293214032365383660450389674119938734427374965030054807975738381960698799239392701722348818653392500702836145667137993291234897833668277282855734951966863871279725785562316997345945687315739271198476178096279034436173607595745043841085618370025731772093314777343728349445347360326161348096639497058667650866685089878188322910313046723909680853523745305120918526365145023131601224245646584308499227601403463199593342882548671269214886003974960675589529075023631456518743286347151291770379259200904881390389332152781020940999361828185070580575751951553329632062028733837457362300022207941303890193640470046512972885419912894976333798058215979809294151907057004834983748454711731280091557439915397325174957066852830791600490490315044365138053148916986466907626750947488018023821971890904978008266755554774099509102061983961883634302318100484986082929402697333133356276512966357716082654194436083398787703244561884145655553616069755116561792416205936047088095189173365621871238044263730198963832894552384177033076782587168880910212506436242422835382372489630626173303072764637343153932776829957689657050426592454565928817769636731420215634819632310484498215828447659231476398224678337751254395397479760157756756842107336584681877089995207005253970462168033574712536966300615297908196558397328984275386571515801663172667315903256490391585611858927596760637051018214906347760245463022125009474405432750374627989053080126569686548387689887352463024534533225316781384685206888013741045194331781106260123132726180950365141298681479519240856510680225228099704276816879419174614134144632112766751388190844509638577572286030960266697491078629325753037083369520645237770298829158409766748019445035147221214242414549543766626936662821402405139365999219236859771785970839977497077933975519447051368158983677621683569363339357352378937218601818685812237516641821146517971056377625646515825465583847863412873890931103116332476563800304499333573751180976473926131149771875151861461813198825539991725793419487355583371759873388703276406321360313307587330924805578198431556501181530388444341895051241125846438189826866663121374987610993572840424866648094991483726159430654)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [22124778550444591446594293426587290517248578560,36348613544294975410161736666747966,4437086614293820249295156974657,28559851261621995177147189905331267,289791500822568000662839593871653606469,21073691127132568779013284438789364089086393011083646701271514381863908511832303333952304369307151644295023206174711886222407,40891873363221060489669272447751243,34401264523347696187571032771794000,40242836246230291289558373325345873,27748455833809861944499745350947923,25962445012732919394957818661868630,271180036964461581656322212317681587287,3050580465614582504431130121305,1508662845040669714879603694980540945149434010251957338,334986226591506928859320080425771865186,25962722349988821341376621411341412,25962722349988821197254835191977061,27748455873704414009801307895043174,33103002145452433817909320525550696,372204529363633854591404245344308794473,29208918073457376189238369511019627,28559851265248772599962280142050414,25962128094038380849515685307487343,204715716399240931513455381269547979891,42269383506330724808859309045879932,180786691055414826935007816193742738557,42269383506330724898931301593289855,1131152304994536601205382257494257655358693468055073579300456601528799217218464287222674783787666162947209,26936109651121710621469832621757580,135574623373,147921341851352757160108930835797330480296457979552197584488308657798235312442665262471401716056167566,18190303614959016672287400516866972048557583832052275213955369179818158224424820234034630275208338,1030352308396731113161930642596186798431180911607831002524243496832372037075349683993555466656550632920211,271182714549567408672370972777689912469,2482854357028740152473468802026570443396246,32291636405231357677767748917236887,36835133924361464179372770690438296,24014917728421016149312249308353697,5239044458524485725745940960419,5120204632899912386988392813732,5278658539781617894542712935590,36348603708474949819458535864702121,571202995244776470771018135523795558031431876768909303077999496377546383560718535483103782400334732825770,34401264547528721337057643718284459,40891873363220764783220973956240556,2931508511032147689380639904941,571202995111277281024504075822053196924774355268943089802364902040633120727957563892448236461401516905648,181245115454917082018488752111769658049402578048177,19983776343622017019636671540078572498660529330,153389468663318743287400175704736328405154054012610817452308063855831190881713369065667367808262050995,110356576607101794592691301592698589229676423812277,81323718504469635183027398848581202573623649818295550721498450083680965752225811191992070654771063317509185836214,82523071483277902591074042775577802801011315637648985982007457971456441677458004457646241765938045004768480433335,10293792991558618958748125048448425055130280122011954240823882717550128168213179869468989284859254591885251769,904032306555553959088324001302066028440681432274408634,43829788191502278694077,330041766593454182076880062,27422946905149825990960749471700159,26773830569670458164952863059580096,8762595218031459423623622881809601,8762981469831269181649889574098114,42512980422099431470921939364713667,43162017529416284924488251405866180,41945072953197184699051416328705221,8511587903069565505773483789377857201625768652308131745406776931713342315628480737345364385961159,4199335635830786269336103490760,105262583033126436868710354741890553928132723007791325388051658,676029001590994657881124087754281434451132771169414754042878066194355373920955554296028365822987886463170586035197131,13247426711676105536546806583214362573616026835,26773880087272767395863820668867799,36348603708474949585266953704740058,388070205934956382462776541,34401264581377316174745946485429473,3495972896744041673226151105762,180786690887057399443330880924664698083,2703710616775713404783830340849,5457522664087637924467650190924825964880246438305476648905252770736970934567161031879042841383132111775593714355017979126,135618056532608894925427311100931841153656898875889912330690781982056363512651076004829002231657370871,1039013191180979266174320968679746188061920875068748553474328035877517210501303387788941563131,1039013191180979273412651681310592190282294911237299983190572690402709177185993592934481630460,126832664939099764365352483049116142868846473294998785424992021684958587932507184304329981,1039013191181105257919177314984510103972813089781011625655208649237404767053795888261891200254,1030352308396731113161930731529939086873018193570827379118838973824342290818504767736329558984205124343039,4714380351965818014954951185664,4595504256057592754539315238145,4595523601084369933840924710146,36672854840491326939714692990801155,1039013191180979255318370688700745110714389509293926388566317667812432149886696393053346829572,1039013191181016329593759578694142274990255179383378681009810348061495809069072045670460921093,16226997374348261615735405216666886,1021393329428019894330407964893663314961054812479907131464239176490848416535469615503378555398185086457096,1110983119115132067229464842262484145684051229894511736976065564633869201980256275840054871230226110715145,135618089923703614132529976087073405832401356190078489673323184822743085996791315156848546646117684490,8367254154674339011025328876172645832020718731008418017546519245362993975202331693348798748524051621593847051,135618089923703614132529983325956595180196970240371975901475179415911352733958609716909246704781464844,1110983392654980006973685623406236427716178520338458856586195290336273961185357827064332655871963579913485,566472684232656325912275957490142181373033988024790243647374502899749161812178912279756116531816308300906632734414094,571202995611899242568649501591126730842375291951255926980209402735924059572782595219343859112994366657807,1030352308396731113161930731529939639012725936815930373896750328121049406800366092910000476701745146336528,36673023200336669751432079271695633,1021393329428019894330407987119411737361773958421247918021373475060738052398825028554772200490910485681427,16554938541578234243819336516449346705400352078671878431435659201804812823859511360082466566149396,1021393329428019898806802841326953478183659153355707259813194135479328471766917028955179208028439141520661,329669314667792014031492556575431202071,2700651025758552178941706838402279394415896,34401264526974473574346326309704986,1481004571746467187767210688394810408146203,1110983119115132067229100532544261396913759806876544360530569597269573362665103429598455233818638581601564,3288119873500074831258585699614,26936278024267008336379222115620127,36997412991305459100454209546622241,82523071487762039983219815096910554710207917896530314678118860065548164350233593790950342273594816499597082465570,886073736688699761215382103300870712336771518491104548,117298709003229570717674614004361880059130310399272,147921341851352757463739881712674769874483937390084201526075823208757466382870001140066938327234876713,36997412993723310739679069849523510,2700650360008570948939381839642366060172604,13069936163378012610050340541493081863370829399430420075837,13069553015743260726737387837074363559025573793081759733057,180786690877116401986188154424785016130,329669314667782341887047864394165261635,334986145461866095072833575474259825989,334986226591489999765774803113902609781,329669314667782341738987399898625217914,34238985495091836323404952289514875,334986226650931677818183529049116906886,6214687360461852702110298899492569262032987160112020803881526528349575,334986145461851585602031137876040488328,45369565804848620843737622782233259770563076028739728497196285447142728498164076719668919632566047080442547415740763735168393,68036078259096839787929,8458994099313941871487275095691501876161785302268434523450484305200821379237374181490217774841619567284950450,1032610098090895721576060670166933447835621386595860636191481417794466942989347059574405791632876848125377,126048834611683216906320649961474726789176915699759021537175039353759534907129293058518495004972914123,84330531886011022156015398622219907311498205763002508701400343459539380641834946746635180495756001576158933128703]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 2572894585220622595543766074698150942528825932999635282730848609500712230053588990555608491553126829776274585546839098005940498203776893311765917766565075912941880790693182971639119828011170690686669026993225347386037567024432065011108223111797977076146179473062804677058356656330511380524800186474521904165231420574187162179711724716147895896375721286873928219449609049669452283016220603083528799946420248788866233407011464377746780944256514238890030869352786323376126407921320533803330461893944865503212214972747629835152101263692217633388707949272195306946933373433734079263967634170520106341772341542467015963343746200290302069866795610365244403248523276049446662457368544880548451254565929732657443346175356760451811593337729530353524095974759348021493397888653803984487304121023253826203140583691218579039037416324010313506931879647129897533569172924497151332720171452260217749095892804951476789853146236911020382100759519210516248320359163635052989034052448880968346064160111671931741614845958577444852159999931443860636978695425760557163895444947157582495663952776818804954193551320573309714100062489787408750784298520707279295225534105935755148361433350043589844721589368317634636348650252577486416326347777075681731499112293192092511461033359580525014229190915337402743463558546728214254055045873095398274785000168213703447546132860938176237318150098941141701236280471429158972267697918259679411908663511779988894315983898199197033671160256418991887053512669597477928155349866330326166906441512680848911138491473600726785864053139840914653158150797177724278635850319160729999999676151848925189010786616002520056557411185638058353408689485368156509342893401223798032241175995051012907186665947201211817045448359748169964818570700348699128820409028062876700190984400650621489541345319826255646650529355578083342395733872692581270765760531825862259456032044286625059351476729890404179936606965539053186102462126435547673005545415094111955565870553913834808543035263711923394385372487368860357441508620808721132385053346231673783606210384900069744339050869010645946168739811211825195266009826924162969354301931432048374107353569009033556310976878660962883249827733833306219545078004849961830023618927746385107993798378792264142334499449080096774776617885343489029362976100827609435945984111896600248453815615977396026266331921279125391811611109864387555148931938469872410318885214310453040576525344024019722444722362294978619486423742603229642888536850961737685106323065462562141651076490888768961124122418497230275287619831467851095945897069302938882666726602610825688893153870811851629794412226985843329730981493390339422834153322512766062205391063126105007977484016439097760784930362575507260061796652639326852427341538144258360403119194604014747989810284912331764270826174412481096190790287209443733962813331089749601957471446494079663874081471259961639379489570952166629247719552799806141170321071885749385075432422121073619176645601392370262886685850101795054961856384894782263354386052334716621859889747732878865925637924363063924823361055326449705786008537300857240060673823687864348969062337337498925139594147077528162720429454190368753261416090442969526767307316761085690732250686237840020142694268084045591092416110430458459719606831682344809664465555633236355744262234789864369727997879553572542031744440516950969779431594062911069878633243528734258678284554068755877917800063924446435923676686507268148741800729201067027718812689074888965177869904508124287619363075244141179699265649614458430469908989908)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [200727545010072261237931713122569492003,1921986594551649649267268345641602916652582,16554938541578234243819336516597641222414165510526421546907891232834943264067376707838702977652268,8367254154674338974354702230526687828611873186027844442619389536454516946119355601775135737741563933520664109,329668746621656901094343174866144335406,73348740552325189604918,18056804426210124019483545691812887339943738223985002208173735484312065746329831658231180885595704,314022468434746069961913948187896914694197989406096473980171652186515956019433318773898416773174717677053496069822009,314022468434746069961913997079744286140322779701725289294128442462360140906687420345911985139684868979209644724557370,37848026685303149784866404691134056800271558959980385003222989934912619148131670013877308981248760344631092455906552552986171,314022468434746069961913997079744589682337189971892620458645312848462687291656805411913663458166963063444264307496508,24015403003334267693638067281237565,1486465042300332288112805288506324789859903,289791906470760073696248072816679327298,40288013329350044784195,2941563158437869562961677030982,10293792991558618970985261635679428775715005733273256198893455519169717397838796783909813398084429116529022545,84326752186848206610311263319485813834413374133138209367199194417596931688025033824716859236049109688004483585628,112498021908509621698800235128068180631269600057280823090222687,24503042583960572545713160043304544,44715231907040337172065,18323802804704073426456199915026903169057357698289921232328255945582314864575007879230576348206691,2236792334558602724949262897711705848555780939604862934869524796807608495941535352781017290340,829419474954409802416448413734490844494884033455875334750361884266,122767958516352100437109333111533888687153797407120286839104238409684740213282032660749750658066912875,135618056532608894925427311100931989443236595548336019252203575685369171546841815171779127481605396076,45600675622578395649649,9927211731502640980949135217719245106723338384452478637787111479857240405419181091763628284277089139341497971,10073617124970952146389137585072089198023427477603798178481305429460579098960787816127445518681179610910135929,350923493178663382704348382329758357115,690834965676575805875144835476315204147007024052947428662059930284291730331073563857295712425364552074024930850739838,47371563053654512604808,3773350051625434138254670108298,350926332983410195683655685715863606924,14317644713116546094325340235775747834618418834,21073691127132117968923084864837800697006699737690759760772139892920965729203998089125321412498798560765855261097379231798931,25962128094038233149460105430832788,5051626174938281057210809622975869715398162889423957628575,4199383994044162475220502615714,8367254154674338974354702230482206477462565249084592360747978038265205243650879317579372490978062146042173091,8367254154674338974354702230585973378301379078084712786943838476026209843719622672405754378895125283862582948,5538277075787185161589065381191322331936237566979187839355846841911775576640934354768824251040264435557840551855486244520,278657403824591404755767164319552176126073564177270366707200958000808681641647,14767376979867085314798589668497073,204715715834702797636819731746838976178,33103031852386599208192030580414132,40972993098104874074722926619268791,3049090863185692273556871445893619108615864,36750111991715876574908,212691489576494967449575789174528186048,27259962846215150933661421486423817010510561561655513983960013041268641211886468175556,107070118712495735469067574332265460867419842099536808995034825,330042799611146500409759434,34401264547526950503678560564975307,1095605210425814134547837443707516274482794018720126670,16554938541578234243819337179165290514308289104262984325502334668141404592424486003441028462384847,426754503997075399563646672,1922026475204566645936130542418872405956312,690849545428929665831823573371860072351272972290211051511817281146643002284701475346512735068746524718133353103070938,4277165382748951717842284286587395979414744595254537779510212002424562528265952361359490515528833319980197789539242186459,13247426711676105536546807911632139661275666145,82523071487762040550717682665514234499550714136132284910539614520827841045489395425988929862561700842200931342051,290172598959570435332151012,3268295909090913988742438033125,135618056532608894925427311101594408801303288442162442851314407242934319468996697248491024693793494758,138080115355778393701828888854279485461887864734922169369343881090424094092604666265037915579931006695,40242826352383154955394987140323048,82523071483277902691292142221151602997388849935576619706495994951460195156737014540136738405289607324075957524201,1131141095334572084290319773422811530774931541328208411329108887329841029689599738287938768833178973083370,12848960464113831284714535611809212740503681601742701696747,676029001627746633730655317029315267720991723908095211632363957557904044959022289897980658106830696986398553886791405,14318200083846341834907335207573727594965735153,10073617124423572105870622404697491366363074538085786303750811186659296514656407261332442177566722063740278514,13144250228509732085025277803941118475626628276869793126131,44708510044150818696395241735841561735827804204415133125506776678572738146358851050025108400971141800285250298597409703433972,571203542558099998427422346876716135091966386975439271575712982014739627587952716929021285054211969619704,25800473008111846123168991139436281,271180036964453118732862843232924767994,204715715834671364975213941032007898875,21294430418506025786934206514259845263562551551954648928950013,8762912169371864912962428359251713,36835133924361464179372775253841666,4179560028158991884237173528323,36541956938209240966662420811063165305217582470916,1069699889406013868998261839623,34888101768912445249696905690584844,26936278010966315509361283783071501,220660610242190475263288186011679856398,200727544960600605341167975760772142865,26286993318060046824709805784012562,2024940593019816153884830602781538069246268863623962579820788304446406886029239753084944619283,30830500677841159234456969133725461,30830500677841159234443774994192151,24015393153007870083274670648596249,180786691055414826935007835987099817755,26309973458911816350915357375796114938979361593117,4040897443360881755720910542623,311059148824475478297567515156626937632,8367254154674338974354702230571158325357350703990244364331880941915214110193403443193442903642492965260203809,177735384003760520365056612203318711447033788479850412985051879206,3288099321908715335158465959720,3466384448673411112218627905325,334986226650931676194563805780498978612,8511596062154764355209123932385321802608468131951081147632149192746701443014983836340134147626921,135618056532608894925427311101594557092528489671929755814982170128804478008170172281074729807090128810,153389468663318743287400175704736328401861638778112880853143836155490572629881563745211684980367923115,3169243775968500065764688533421,159522126326456816457547036866193954736,8386803419080318700619971285855252697840704640773022390193,121319087369427323371008308165183199401885728610227,204715715527662235232439632857025091508,36348613611995264138558119378982838,107068917050398891174205446395851270747823985072817909027411895,18290428008263973678354595843271637421893303063277357482007600840570090955578305983119467122628536,30830530399282434243902862874023866,571203542558132593987893883980033997268573712254041131159847843469232509614954166770647424105853868939197,106868932620058592285278143606612802948402671092047824969373630,27423036036831769076487460338374592,180786690877151461277949113994737915842,3763492480381030438511077398469,233962301564951795799691952692352554950,26936753373896624423361109497649096,329669233478722805394613746869342836681,329669314529127012266934655603933943754,33716426877900869207038341883531495425802232378125540539627976433962486866807306212246042254536172042170229345886550569883595,44706482361501978998992526011974056338491257545734802653301221185884579232208400226813647039560806424924851280666169895393229,2700650360008570947729570576312198826989519,28559851265248772509883690526349265,334986226591503298392764623382986364882,36348613611995264102502930590767059,112498021908509621475820009055347863115289884623480265897678806,289791906777793382988576456890967005143,1677031144685535290778904084764570642159577,26936109651121710567420040023545820,1644360053833817841930156720039256246130653,121319354978374359577964099074269142554329829447647,16554938541578234243826576062206348730225666951642290964703224523600107568979879114015837178140640,233962301257905187880734042928320616418,2700651024622568840187506703956555796486115,61846441990025262051561823238542164794096663125356203369710350406073620453,181245115449477881303185212725553022899297581438951,180786691055414826935007816193742936042,34401432941222658986463332766324715,135618089923703614132529976084312612928934478506879558372256891544337062581668212944382222107498616814,181245115449477881302561277646978591439092643698671,5716005690453829319751669583890992020991286682318737621145256043419636,334986145461851585454241032296264898549,334986145461851585454096897308658243574,297767842768886324823052404841415874551,36348613544294089822331009730648057,200727544703063131495157404947856005114,252563705030939839641123597313348868091,89995936263297871674459762064464101332647941742262871388526589,233962301564917945138836955728106526718,303082807254490927408365843099301451775]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 501040884334751416444245813593274687751035495101784615459758742570989609091616498776778020444368391636184808819395324279023118519439041773401174500784156222729104664999363351489119102779433914234785653473735575875262866137878688262024043876705140289537627902179813581947305997094107389258502479959379053972406174080441437285071733020884389231284660992255446279135661892114197699991782669379627021177898287140784858664885777618196699729720446739764980486034980249883287756611635538903242715294325422306026229812193454581505498708452311273542405431899917745939245248438950746872362317134856991599521061055163400767164909012569395837248817448582245411831026757726301816511723142713046960982586045501115687181414936693587854636953328861646257241609602199052434280024057009672620500677989207486364935155214427424571371492496443044506540338154624167764311529955201316292121193574355690985944611284251987337345911534514834302728049354578419778248470812146607790614121194982540828125149297609465086476341245432589949183552443818692991024560172312572041679099414416360286962184696242270692727630862751518047655199398952082410074975483417932616297608315144850347745270890782921157334099205983289967574091980531443872898853714676564569762009818746174266464500285788724572040017543875891034481880303305972579339044480594751633684294864534764576929027125334834413192834879558478485617207408638183714044298804889368204535447441844373993785339767736641014497185802082803870731791872314188201683934187598823654825926108053663918965232075587691742606106126791549079268011614835670861918066415089061791395637704004335795605851661704570091576620995363687946104632245147624058437925428800557790445714386538582238031210411209902339127606928145134817160687570437024657115758378147044892485670758100740557029627143516705481283520879486120284203130630519769354646612881122564469773923378410148538102471524433282654486289176942001718084869565977855314473635476598873812320396830111332024050689313492351809116626184962936032759238437558211901012758267219451363639289057314160640055610214600795301481068500909100632997020604879752366895300733883947571550056730873620557916445907212975430505341941136577601378888455790924181151405930139685982639907992108139101642507472817755216555425785673570127259365130646446911850930656142843527438518711753393994333950082538573726053409364837457908834289829979962380918846524329593446724343195094730829879273414871216371521728791775694191601361038190972672144171545443264906265034331989570236705697501058869139248525477250147775682661303079334789978865854943348815617536788844214883919119798835253163496622971389763309795370801969943104867209600521507116113289724289136377255662934491035549806583498967427804234065468126963853764547296110056696188618318636143031782611240469562404936547625475799984626086685349037842397870153588918913343928106146191149121248022915401102213001830030267187927944441453842657328804402360755617803980320849819657323282954463128865273579851770937745205839743311898323334283771570259886763097796589936085121525448654697500633566539700080211022964936127601402501105787542151662205643218338526315828215980627712577482361394423890797164330539561877259040976175327701910959068901380180121816817501457231453363560941244347989101569629081819465412260636702959184116631528535842346882366171632439664093455604683516274815360821476756363577574494899934172933136209792432456238888023886588887147219366575063648489967399064854651583528799788068512269312149428443963958293141833615793863956185693490848515088159199001577509)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [180786690887019920381739585985157634048,43242770768774445365753935076431873,13247426722974381241441763617951108095648307214,43833950016765241333857,5449923914587421052238392551750300436223384713372575528288223432265004134508331103631757951312710113442240758,3268310416200443119517873314040,13247312395411635120301056317601410335591471359,612000741521871550127111788912940559321354882357737314509190099218050536669205432376678292480817474891612969769212162,138080115355778393215991227984342113034064515327381731053673308103776731072700550971381879005398538565,43833950016765241334124,2996127357592699769379437957495614797430566945844411021790620697712687268249122706324488260109917556127146397533779106195,24544275313399396510756355747804076420551204420357415090508764754858546314305584257774648085669515609753027476885941052873126,201066703347166939712813083535870911282559453461643861029594000619350392082351234515635342018398256928757906473169481371511527900,33407950128310455315891025150621224575207378400058761859839284466657867810093766001720330009349946442553058848621038875678446040494393356265195946532546607453411839]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 1015644293832063142572931774747005661051034087345251579647686262130743744511192208860596521366526617682341933052320404230039046761178426440165109246461859834241926154655253609036355266540564746008719400357719503627088349699134956506074594258301571565776966997443584435778568974375905980905183424375931493043370869338999881712628310906531179558355060358397597494235349169466241380353327689387336626369012607789010077435833467896634314289003825406547073511563458587514361324503370409926858064127768433592504269742758885338040250180252341357468074359576643870879100965420362757299699204725759073506883344519751595793657356099064080670300518534822260705188452203875173241657524190736434091413918823542153146151029206220581516194045521784654359122683960918917314912635590440857856009408227722923777737293647306236557579226770868920128916814646424705167173256586962556363909767772112724893058681687416461912805456978770712160306557397236590815645907921458995880710329977504968259723045765680458021217576967809655572940076372737493107254863526564284645023895035082940901388465305075361085595811300740383405249392922435169208672667327944261177436307013513112032704894721641796835578556653050785512818880909127876770147390126610750779039714115261732387503568259276409763504510394422844323437395073773838799634961001496830403423490689706013286200245190287541686645039519481859320974594927260768054353914292715029984210791575145616609872617662941335338143071247012411504135788920434619626492868109817378964128488768174564572626916228850681392102186668084221215597776963669793159126274121104636361208841128091469093973851643477615293953996318290560340125083888357910722776919196137369130618730343143925635700591241549393130840349450366774877426469184196521973361259906351548869554554979862627597794664278154658644439185385512846578035971519128322923610455253513614033507327923988921211965621146550116759544447987813343126869068857921985644366941440738988367946414323708917383287857909660391999128987116127101243602790674732456644780001433681783437213426823925321705228776001439774199939126541307763327812148236151951297665838940074563226000707817419291035975836190288584150099241022406600912858808968237735504888631807481283444989201278833303256896151294493347211227285585000316150985499781156808334289825303179653496605315934332698600677244880194390592219668348259686063750843342293930351870960155735398850693561665560804134783561275796750586893668679843494728076822074389201690731134862493182203969149075638559013851124324633445944794669956388597211142847895959211862788770685882346920875796197139032435709276097761118225647273176406923409679877016966445870238074946987814178285734184787316579850914918834906893411272726890012625024678549760011373038397725172561017187733501432031064716872386)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [28559851227770596326262297649486482,204715715834672573900997509266607872659,28559851261621995051022207056124620,334986145461862468295626939762938223369,30830500654868174100515509490850572,2221506864030051546098453189045745735179034,271180036964453118732646767208907840305,2700650360657697224210527417536525614095208,289791906470745565996116862691509181291,314022468434725911437613442048154182564158507330194729437780638405966383068126494146750001841814784052341047040252780,314022468434725911437613442048154182564158507330194729437780515800327667991609724492674401118010246929708544535141229,314022468434725911437613442048154182564158507330194729437780638405966383068082936009617579776898293170969436689111918,314022468434725911437613442048154182564158507330194729437780515800327667947035458679295670750564158878260227655965551,314022468434725911437613442048154182564158507330194729437780638405966383068121052952192684824060382069079373575723888,314022468434725911437613442048154182564158507330194729437780638405966383068121052952192704635937156635480057689774961,314022468434725911437613442048154182564158507330194729437780515800327667947035458679295670750564159004363218661514098,26444811223671361232743109250628100072199752905063297726609506109966053326062548326699145786578921852636737805933313362336627,314022468434725911437613442048154182564158507330194729437780638405966383068126494146750001844233964019275400501894004,2572472061417274666496929317258479063565586492048955223554297985436284255821891464602957405258334642095977483540791139189,314022468434725911437613442048154182564158507330194729437780515800327667857805253301490662257915309769381533574077302,38332820853848377861036797125018821113788880289330411308322816870157186028690851889542647930020434414610027748215,314022468434725911437613442048154182564158507330194729437780515800327667947008234095613135017017554293890580943575928,314022468434725911437613442048154182564158507330194729437780515800327667947035458679133371856026910923855965349583737,38332820853848377861036797125018821113788880289330411308322831836665818245618916088029516209068348943694760614778,314022468434725911437613442048154182564158507330194729437780638405966383068121049629041565723354469778358650410212219,114631144850737244061954426184623929492094746728732032215973257217706502897350784502230130220843075748357367099184921605349625494068525112188,314022468434725911437613442048154182564158507330194729437780613886037729213904760413197567436867846152515092102617981,314022468434725911437613442048154182564158507330194729437780638405966383068110160593137796784687914546747480240921470,14318200099804866259329524569989793177101507455,16554938541578234243819334418224097467733933459224761746415352949309955278583106586991239895292800,334986145461866096400999148781347543937,1508731535617624273299908129223384502210182256942128006,1021393329428019894330407964893663315176749198973787807057311702880395047118322487367287557466438357851017,21696115886713367581569410883856090192613504910596813965335438,158194359307965938592297879484937706384,329669314529129430709013854405904571281,40891863459698679865002054337174418,1069691426925276478632840240020,3763492480380742175149576854421,329669233478722801114410671000509651862,5159836853800137316764074810263,36175377190621843296873086366920133368953507519384,3479275619725248328994404160306048305324989338,4460688102808745235149595802857950492928088987,21696213849686153918137350046019997587559733114065427449879452,13731926387110321368124134350590634615138937980970755169181,121319087723320984968784310167092935301088325770142,21294430418506025786934206514259845258726553107556761010805663,34401432955731096933360189470579616,22068856289640741796490969813883809,1829385139291764805010035572270818837803148347993217412264436461007708984203075056798703655886,66265190775222689864660,90195651061226311002367529070514063702449769558276018077441014,1005715116232775266846284585556072290269905386818637974108298366552728954336496642319292164165188324531194,20717410439799667130672028112245192250767268731346682044164545239768963340826458842742322502905782692207960480486670922136271284556897279]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 284015522734297044334346863293133503889873648498082617914828427063406346356956105118748828097486363379273823740409244217868223657628496845998188738150153519817118719428928040588591286529551471587637208275977805937428731617346452277146167568162815947431398125344907546728253331293772550638344368779639564714484514740199620098869278404164072331375472690876439199933071405549566450196111814723949185949813041946644569469983397775572287543802929701832247062050196500462820792651281849703692561541233432736532420028190342567914054178133713693732330885666716596043280863729416879195775707209339938844536213804250378251310346868224921260530451479274602679843726391424343873343142479500268053449289732664992765264194307763907191347321508858726970580960382139333815490519156069983219987993680710407435345769607073800648073320076949554337613874607979815910519831115911994946016584035961072084370175773115947465544521978486387071297912696140315427455432901003489604547773179819403696848608810926014848203607888110541492295828056224568267318368713659640961931173269000903569921359178863308818429155535573316591492591386467191511714748358546856484508461419835409561873494299663818925349642863987911914276885956917556999659042570152339727399080801231181985108868801954621148862830023736203721988718390533906600812671836529831601048797644774397059067338008071599656126366339629245343407867137706246457063738534901022084685870275051843694421391365126631373873055525021503331643389985080457060247596609893341387468981326817500530600739093793597364176032105968163858480079060025474385768964919751144642441521769215775475415174673340994231499424209803374950109661799917388381975490919644629838879165557183523123626026044360308655610708159325540720903351887482644313651590613950814312653285828369591206718500841112921298668576952088530209144824535774940813510333052631443856429541157566531458747765000476213910940217595322251219377175304774066994774404353015911643213892817561974310683062061849668097385540450161983857599570791405420287375363821542975613362459478328512018010898430756201151320214186837327571795650501382390469635820326879394164700408156716191858498585805171637722215954567034957451396464536620321569186569328117952889787980310273439942916585468926317688123509759850716587077382708667875967341419197316669710359072176710699422490563871324306663426423818072381297088674610212344875069695199731102621228517217451590170254059357626526098337621940098834166048167752675826373640416746810679834872317089706757161276139957470932343394182274812978367653060477319295833886519632988246003702062454944616782075241882338754760405876366906929258971608687126420380650504897950682662735822386196111405042651597531621415449438749998529259853280924930600510225809256693391115922347989093282390424488980985845850825376774378575379412326018747044079019543362318017378725910829966898610426570444187340452505415155317200831050231741900924518611472376042730412018750028741056022236960192559498911209758821586564310280706619213253690921582005256512405505400)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [8367254154674339011025328876172645832020718731008418017546518879987584642476602142427590569453296707610713153,1211817838318193479119767482629933763024923331445099360545201224777919067820736460131002979958831689342021,281816538684193284142797183596667247692,334986226650931677965757549800998050893,334986226591503298244632217834930052220,223313615651038524483304893912278592066312454085674439144948348858984690634560571076353171,14318200083850317216905048909522183458692111511,48253156476874720058353934909267535969699277703492555877291106557766308479816968121614487608983585424031692725423,180786690877151461277913023620504067319,395289707478435967976035170028383504704005928289115900259336021356468391340936676445592565156242214874352768975478097,74708332748519492374450415330794216463808332020786681573997919631441317791874537686132877377023350119886361828753,48253138119926266089334011436672242078456787482941461888015085687760869980141677619960213559832778782197084691902,41071340274377857557368755439560011533471289999141609255247095936457761233374304163822015027269064957103228574076681649757677,41071340274377857557368755439559978932441052167125213803456809426058596710604363798066504243014710410164545479217170662661628,3044667529113658658490817749496859948640754631256144051457038121958858823158382227701598046379316322025154302345020668513666321194495]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 9427853288526392963314869789446228614626576432628622565299288734329142969477873661023946907372535235633171496108863226257336421308160787354757019704094933341016778940637500759327207039250942055669138481128822486580316281017889355580965473278403954125383523511638203060817688213000578906363682578213687882764424106715020132881753206942365456994225811023582902794509401733092693882884174568911195930073591067214312141087746329734599202200681773792098604656983240364045648815937284001029719057854570634872097986005881587528044067125698649161934373551256858553607318601270177506732915842413406149728854227256296351353135076032283200026992076952585072610541574939521887472455890543931624819759345933449880106915877444798734844351043750324399888875100637734931030295034710076244664256511258916547884192929305503778435012680636245958745857103444680780516281789654044934635074516646958728086999269688871627600934151920764842467453618318472256477627288543998229912124600891953755331336366559318269896976662396836188315562123077086884929953537259793622122519914984772467614351580271945567118465204639404823404231034086447498511859272451918607961086495922095422184592356299856017139478403534187189742174193732875705681779924041263063057645263455588813065974300287349797437195557064068085506025881660706261772554746358509698427801390498589428443835682919285500897964909953132561361663430302981491826800474738803316029251305575309323919948449171929052982865298562530900174119260448347278546439628209436606051620392060825673409373461278049899282187027233740533344102431545510354286156351969819909546625072099574096667390176191068731005528793902795474667575370963264529150707283356109035975852511172999223430648810837530728331902075149256197114055935728581051541188712816675340129348477033891887225306540533340399884348269991126151549931955455042048869801999908708938605814623523137748779104770319061165208883496081130873534407720614737004715959983270382873149690410092265412755144920696801690760886927681452121572800068918652729947898460952936793200301685460031199749484044676225886375798101493412524317088830196001260352145531263070062325825659233514378921132235084275732895651570299774925613091854277703462221497663194554657161458533342991030916289662649435467098693798150630408275318057631339513750659717253783551416158648941765847683896962073607015044051437627248357401985965795943186682625507220911779334712991562487676170689744025338520361083922705050018065352478774150540582890523395653489455549617411978149893656616962864131753909030564934858115615924955690501099452008551371928183582384971857128648282461170372598655630213530600248332417335956494770839466609786466680592764331524710955284782229528833876032256400429737775074687370655971837443419656941038797428128394454590317499868793072)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [30830530399283614961624373072928269,74707121772290723568301491239399320872444442613365396380825750167568649409907978526141739595937190598510651743867,12359181533758600569914420111623316561777439782639687343742,26936278010966315509361283783237247,4697656369090224535407027638264403014260754740749789592228568573568253684879236576721535113744568772227866243,573444380992459049732303178500881884971080414117607705301495086948040093766771074715475062275066994728580,4697656369090224535407027638279228020406856647771538104305797321571381767046021672906238085795362614502596229,571203542558079628066444685728959509389642933149850813986630503835634650019689794137116975031366163996294,69726994941171829597954669932174638697059531989097251293485751304158420230856327359080862526847688327,69726994941171829597954673550677427363192446780990324179042856426199324840051791070498368416072703624,573444380992459049732303178498168007879585754912314045879339626770965150607074301301977040786509933944457,8511596062154764355219075698585548879692910777570458021726423437193384909950021258231022834785931,573444380992459049732303178493644548029043665955120802486169658148930110051026442016832598030098851012236,9101173711791161894738304946420550381851952941316674639411028096296967974417345847839160715265958569444482701,69726994941178792305619355238888542183117671724578174691233736891443052633330961752092412846119427726,63734749182519828696564724355728765616343378446136213925268099023932338743775446984390929045982724663049030049423,9101173711791161894740791744853789754536007484610746577332025619809280804019469492140837353181649419215412880,9101173711791161894740791744853789754315057238406493119930499154155917367318920875831335780280708016363380369,7890206442548404136607791513597288813499066888297697188877499531549229358758846096124360129803024658732261010,573444380992459049732303178500882326682851547838636386664855935340905122743649470926391358313245721075347,8511596062154764355219075698504665746071069893853513468771311030417074282112088408730946949455508,573444380992459049732303178499072412639984411264621291364545700261959379799971898182367054880857359752854,70000534789118536344275290343683338599957925059658312627454657354073163620451757617955814400380214935,573444380992459049732303178495453909851318279555032931485902849813308908151234654610307882712062761213592,233962301564917945138746848550918659740,219335195448358231547054783704747581085,69726994941171829597954668122150221806624749971683299040527200496280309968264064945271109133134831262,233962301564951795799655928293380365985,1021393329428019894330407979708716259205146330907968130267311066355291913150994052357454521138935272414886,348265605361961126402360251552511631075,314022468434725911437613442048154182564158507661505518968515657009935679046783125094538621985613389251031560766988004,314022468434725911437613442048154182564158507661505518968515657009935679046783123764986107647039089620441344466067173,4952056379684330959547406393062,314022468434725911437613442048154182564158507661505518968515657009935679046783123764904978008624482938745555460923111,4679299420635788313114843399050149061741806675943653724160500106220359629289309623887508371293621921706516200,9853441257835905293508152342999876111561181597602182662035445760695988128429700200105196534463926206860467945,9633265390700858428393513537050875765244711358642027674156637232114843532325205658530474753365354140951224042,9780049302124223005136606074350209329455691517948797666075842917835606596394868686246955940764402184890719979,9486481479277493851650420999751542201033731199335257682237431546394080468255542630813993565966306097011728108,9780049302124223005136606074350209329455691517948797666075842917835606596394868755590941101559593822714961645,172635677713451532844587785969512124323670298975128178120020247850282564914469545789348407921659766772840860638073953632236183278,2572472061417274666496929317258479063565586492048955223554298989821676610094493691577368990310458733089324932379030167279,38332820853848377861036797125018821113788880329773622920961383912345663946140517713120245268257794137850472668912,314022468434725911437613442048154182564158507661505518968515657009935679046783119112039055577120034875965207165902577,314022468434725911437613442048154182564158507330194729437780515800327668393083035074693593636148737521815311370788594,9706657346412540716765059805700542547350201438295412670116240074975225064360037241732700507860069800745213683,38332820853848377861036797125018821113788880289330411308322816870157186083137360230566496890220943982473343246068,4679299420635788313114843399050149061741806675943653724160500106220359629288660557064794133806678749986529013,2572472061417274666496929317258479063565586492048955223554297985436284259476180819373116730463723374709826014464490708727,13993059674162261238031546165115225768077972012784671901363923000208313341961765686307388942483380983336426566330026972313452552170610424,38332820853848377861049023817878721799793732259393308395183203547323212726231894887076318432887922519245802544889,21073691127130314067942844966981460488729284542862326430666534163419971306258472955122838317330407261775554078790318437801722,1414231471828594957062863142662243322459507089204250035165538802679022271751585498541529439642498261399141467011027742345279219801851,38332820853848377861036797125018821113788880289330411308322816870157186083142013096538442369462963129930079117052,38332820853848377861036797125018821113788880289325473187394043925094401489511568050710077656928715537916872466173,314022468434725911437613442048154182564158507330154276351132007834371509991200406068389793955853953372645148617449214,2572472061417274666496929317258479063565586492048623831868473408326362818595911042291789302058944991484345573168386252543,656327998529549392757383798465142086261973196103979421536201156058395456356421694847547488060979750158400803875954432,91052823015155026116360614327592704060393386114829001845355343443401604811151218934020261138950889217,314022468434725911437613442048154182564158507330194729437780638405966383068126494146750001830933123492201886856093442,42723485937587751482369947633351523697181310513130062176407087321306806555073094276925184875894446860182393562879487868247812,9456147589401617529967387095253642149936406278,32298552723571063886619654483269459165114004944555566603837765884761462484148645109516,69726994941178792305619355238005105157588498251575059410917224974855115437229955497811833248521756429,610769579245090014910186480140664888080791353944656017471980438288971633640124979686875427638780343004591519814491920,1414231471828594957062863142662243322459507089204432219665163071022478251381026590255226954459455461603516029216943158099744175267605,23594858167529844208449983543747379276386770711,2754042663435972658976480793556934680135785749943944023589953892954327941973593976015925229507080619017792541321427263268,40891863459698679828946869039144742,1131145743242370408768495460579859870036383653920274730058567178110723607588761946980938465444342695829289,1021393329428019894330407987124839822828597801028789604810840983810583623394604830548139210277702206594858,330042799737249488999391021,5009572180864874260986098612121868492598836340478773002285394086269162163870086916110850497243446533542748116,40292175172237674160088,5659094708599573370803652028683760265230839667833163641447569763771120759560341257912267012933958964566556837285642477533,612003447153057400316122099082397683782507773324252954830286815802989979758008237490619932020476146116390966737870826,22578941923720956716070472270655227757696422063091426361846838136428771690166133712382085643139923768047996746604026395059759394353946623]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 473637846460090736701565810884942445800244886503235185306921730084554647210942748893923834887908205240700383424060627806184946433858267532601422273507515600627779575513020751736358582986767070349586202854895971431758800294851118686493896645399406719318992589976606749551281496900433738354685728171992818623715886323093494185907217468731032553531918030598793196656726295441100027825031778196803588683892512722612536492952705882130978721106541037117461737130833936333052029713253186356079355186235041425820367819219043714485422132092176222012671458629622465349739026278650376942846896733189059161302039806405815524075997979587816886298365458680207141818310263558800234450785595081236437167965438063690637370214833140049747225688199491153245008948970067958104486761329855685935357804206916271525616288125498251904822626524658265396823197624549038503398523956822770436836209848715826273482971371165049174548312044780250934169860810010416410573584114603160248203384333642072098791218211469584571575810383307663608868524887595637862480830961589017780165732940321395175502769905797389719142472671438621328904394718477468918332784649325247955509903558968646748000399878291919638732320571258297651199928559994516757392829085420778065988192932948146449728727876972882974217086517561699356091007203239574709182065548932705714516073933523444293567631862733144228606428221070628557059929599216705990911573490543738320145936733935545507414113889208723263229414229519907895275162046276050688216802033060925603378068170576388799581489286320123588615777527851557540712525396572633860955299729755148976725059278638908485526826529289297333819219635536132410634165569120269275705264298694276843202977393231679363248812497906159944854484716549152517682041141756087796303483534019461731369807801405221938220028625444950092108453486169874627475113796146023485539892632553788009121409086096026044881536169944085421464117699911383829390255655520904204660372712003189193496642705265714409973004547102161766846844032882219164220178672210404367741843043234900444974114921506056195087346894527584967762449014197193575875114694854480865058888064546177854067745904194915405923998414380933468158476025290752283583335054153390373848294100441250464203237315116581096628462541327920135919995989301900888024518080931072014888300897816613987889742837231732356037093799804041331083658434155281519345831006269749211170389077365941618260042921397776549794594120800192001193715933118381510966116051917984594315497897189000434200651723244123168690326470436745653058732978732374969649769984542186461657110283392286914545816476359949439464873902989520583494608971875681373518224180999346474623028851454196563380380804923771563888039829336749095854302176628991288824978385048509304845859977468114829583482420139195830418036389077746468204899183468821525188211303912497569715042133994578683754623458914610502196938723061707914720707380424334740930900528658419930558113747570972683600563139025278863882766175736497856371370287767101507857488273112079738910463371087433895848147764493808846702659845195402299052313811989697835710984748640576412201431960854435999949812323063611304220224276888186980605499025684037)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [38332820853848377861036797125018821113788880289330411308322816870157186083142013096459210578252778564783217680495,38332820853848377861036797125018821113788880329773622920961383912345663946140517631990606853651112442061467525558,349989392016435060588003522239980232113964795683297056780238706217729315363688083633866084833451041048754122813403936004247757240,1039013191180979259841057462767214398365235286089593604619978263499007648270726641841348911548,271182714410918124272408408377535504829,38332820853852205650100687139997306560801714176855138693849872330238621895513030408270600286839613008418827248098,38332820853848377861036797125018821113788880289330411308322816870157542933167508868501034339673047652718960812515,38332820853848377861036797125018821113788880289330411308322816870157542933167508868451505857621627914275218629092,38332820853848377861036797125018821113788880289330411308322816870157542933167508868501034339673047657117007323621,38332820853848377861036797125018821113788880289330411308322816870157542933167508868501034339673047657118081065446,314022468434725911437613442048154182564158507330194729437780515800330592020849335854145954195956602035548486772040167,314022468434725911437613442048154182564158507330194729437780515800330592020849335854145954189910644753876640185033192,4679299420635788313114843399050149061741806675943653724160500106220386856530312217372151502189985023620391401,204451309927573929042749848023759367080447570532107475784180522000152530045856223037532703102441999211792848190921862031404540394,4679299420635788313114843399050149061741806675943653724160500106220359617989979184153798475728844870083781099,38332820853848377861036797125018821113788880289330411308322816870157542933167508868590172068458876704357479457260,204451309927573929042749848023759367080447570532107475784180522000154739634757823021324695273477668157227185149177967989410079213,204451309927573929042749848023759367080447570532107475784180522000154739634757823021324619049562701540517440003469312770829296110,38332820853848377861036797125018821113788880289330411308322816870157498358915652140396914389644322943065491874287,3046561925524084702771154761668434248573296823085955914619274765255339891401414187853457837557294573247565375260055413232,38332820853848377861036797125018821113788880289330411308322816870157498358915652140416737146308544017641538429425,4679299420635788313114843399050149061741806675943653724160500106220386856530312217378196426435963348846748146,38332820853848377861036797125018821113788880289330411308322816870157498358915652140416737147046575912377945006579,38332820853848377861036797125018821113788880289330411308322816870157498358915652140416737146308670120632543977972,4679299420635788313114843399050149061741806675943653724160500106220386856530312217389076758938598002424652277,38332820853848377861036797125018821113788880289330411308322816870157542933167508868501034339673047652718692377078,157801685475037260064276120624710707297819807854403928612485741633522116307682095835006155875326516921257216234569441412912416038371215909367,4679299420635788313114843399050149061741806675943653724160500106220386856530312217378196426435963350457360888,38332820853848377861036797125383086360611693785222883674290455824036565263338227328070468267971033224508229132793,38332820853848377861036797125018821113788880289330411308322816870157498358915652140396908343687041262420932796922,4679299420635788313114843399050149061741806675943653724160500106220386856530312217372151502189985023620391419,34401432907374064148775029999182332,4716004358018145107499914994591583060357899561865686179955634455526612427342984474577510960831882029598614015]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 1974206521996685181600086398175780861330934340616056836031830552158474058008301098774515007357420569596301018166427276235415781047197028205219665488064651883582759921453095774949773478589454994485695868831622956639959499279681764873319925406514157911718110978194129359237476489621756548535899929436793623604283760287010703092532321633167437922252481267659682432182827795428297276182478082320817250568710239490900840033045765569646252380711414874800549980116363729183609904604434343497851915936002006999251407851373604930946056726918038204345674511097876866411015725928487013908851447746445252269394240732117526209042842257866138965112473097245722418174178084691111765492255170457929866578058152603387841681858039496873920315034982679928099443734751648172999105445547700466167053127200376845726809046328318503856666332286934744695527619874572922216638857172663825600341280529982866914476017931399264381062852954554737882334394242375936742020474290356088849347356119798071477808765611303777534056696362920359461829915948047929157642899628867209979313484534993220814641883002244945213567843755835804408906101560726178610592510061864473709386404485266763442277941794089590455533292594124349169570334518658177563842786003250024371105909124314473598163122536458801227594126530939897479728778280062373703677964525109432149233725774573509543973174820380915954347376070919782186044204624218999248269941966269905073058194479931069459263843422270840934433904075066545542731472855024904037627749846769960032046607935869004437106343573418802881811261023591312952836083480946278119154757481267091204469196640389465397921770296057593632377654486893293176731739886910918279305901049646130180516717230693473556008202178594293699999213518161270410413792671726564365809075665103578324170403649257243593534600915893652153755982889399004838973654427426564883786799465486993398402403299751622389990905368761172282469925658556460627009251997326211751169667550265333197424014382283875019961821330602814749054785385496205408274060231861667701863396580695867018100648446388237081034574143495383891377789817588818920496751276978939585893131287559141315860298021327908963020767377417140419610103285030946122629692602089477474325393095521579139084057104150955405599252959833189805541132278932290907908597785970879418463768027526595017300574263633582971647164563257777027760342232711793795531764504267459711237783929741180080525484105494534694280982785801853478623855668133262377336518882936259680391626182460205123524939869059299189256780423974203479210614142215586948908104001977663746277569469749169573800589984491745548097610320491255124408899900980479725733698262443503753344830482392669491413970261181170110886394892716923986210811874794434732915358222754446751552197311012653678367069653112199171487312490946266983995317489927487836918059833919852183774229360026996169406514138534385027540335857222317351257113604)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [571203542558079628067233850492310080161944135700189551151801747098994105059709185552815637463618042307121,38332820853848377861036797125018821113788880329773622920961383912345663946140517469731330026503820415535945982570,3288119874385482498208415916773,4679299420635788313114843399094615034254357151516465292271784158207588531128500209456228274136847175169188688,124681802908693835303505504464771775292420003713013471344674484829857975471431817483194587153105527685,135891462873206770565996909983503942050133359448139857888566751576222895947400421116470214353448182780,2572472061417531545072638699786432359250414320693528159091524363163096496736181605157950208100099072931914840475751785469,38332820853848377861138662353870062728214114365547576590457698290802452787098995361020767312103802451106570806271]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 743079306051098523619017795292488113467780697508884957647375240691122635009638679057543272462623833778950189783838928621787488310510883126079122131463963436515570175532693050359349123269178871389528091611266914481259765755769479999835296372240267242849282743980001196837771653246737487572733240863870007758068774346816951753883299403585585611046976568143177470683521148380998511193216780526033080468266373655070807127283464419269364376811789037874456608292515807847116856172540337846656777656130863501803921318155607767722423883143634778434423227388147587378469450587805964383918446055396349804373961423705699365654511554315275910175609114818042493605717234241433123407260739976259208174465815338645222943530683753113815494272058106472187555160787582669125010318405071725270133051766313707887154983156572507780020830134037494201816607588855017507812216100536343772321484986453383205656140034544597236084157000377208868305809461474419539081790949021515918489292394800969115708687661641319717234523357447117737713585988444548690918977082130257587451728876254248102080655039648482604620767031834256508048893515838312076737983292444414585177022927947341390634197582640913172244896768353057191147075624701484712498731091469672016683717459261532918436731121402680408186357262570630240324845946314748770173353395211327190452654472106256430363667603648767751702933465363067370557271774853341475845044005708805320259184972772108104875438174629462006548756969283745527079493955161100442786433343855145760588976855515969311663683832774698771432484129883308098131792356438937257032897127513176391761268255868035179028822678871402498458918705321141589407098874043479420005468552187424365801632553655410232436764610382482732049844913238925564197330661061551233180195409166266937640568920790652348473402750721863369501384422593835509949837073965848571518856908238703432779400981118190797962628669648984684181886550230582808187203852254582691699653843620766280362865030949374596243769756583979753543267996207232989402401448677158336255805014134929675126546639389784150035021680868665102004454101178462930790961510350247570618465212659263864593518373208451491224810321712580662285121821574064166209085102818184132711697237445183238035081981296505379095380166314950441957931741001614651139689018161799660526933610310446392154557272583476733338617904221418670870554212752135362218586345078382249615641795947019988709568179415963130919966558288415460261615380325746281937638541620343461940028728308204599724556956507186349958040482356667601080394627437136174523057949684762367848711248640391674434835645732624050383500806953731187878779700095501041342428397310184502863389806528318754319487074630948506921582849761448760265602673568136817951405350514399997877306549113390401362191188269781071712577537378755304886293292225645484435128914362119710367804182789206)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [38332820853848377861036797125018821113788880289330411308322816870157542933178807549982867132498454648687868093616,571203542558136666567633676583964041727914979957626105467728272120556464769904815576999128069572002948316,41649098505847079100383836692644765757818932874143829809534718051495271605985452412255791762924256806925059038256820662674660,4679299420636255572522055078635123504640801163168127092317019040162170472095721410975765715015724572273124582,571203542558136666567633758115165686102367035550759855405483444234837154460658101017583335055480741536999,233962301564951795799764016896077210857,38332820853848377861036797125018821113788880289330411308322816870157498331688410488756412863683412098389100307691,315254382392009685904249576863109773496313013277566864825201898798395693657914863447311670300504269376886001310475500,2582563900555343346927065720981399511439994679046859139262715310209203553569338042462934953921132409814948802222704665837,314022468434757270052756729771315552373560897620063383075572928414057188511779462004479851011762003803664292725761262,2582563900555343346927612667182156862243146416568601925758637979762324946997507377291835919769150167724422184343512917232,314022468434757270052756729771315430904878466846721221861453189577163360540905566662211733238555877488046223128634610,38332820853852205650100684653381124524533484137499606898915583013960341151947106970981476853639233435787071694067,314022468434757270052756729775294016803567453142985833851671608365613330945217758006158356235745055928184687877530868,2572472061417531569712018715307128644662021997288087355352174566354449745117250868149687875360288388350047837219759170805,38332820853852205650100684654048983656097981988422867013260125923875089106797134361177941723288419842036320019702,4679299420636255572522056596493416667220979881402126632188848419588939892657040229433412403476154305457792248,38332820853852205950506467088334422915885814751178063774871455406932799074353319840795114990971607451879352673530,21156363473349372698031000508632059313828990667559793955092371716759594284391608283888981122878715983478988055595863456720123,2572472061417549899781895073094392859787683125507261930834943799085499550652441674016081079020918769351055114083770672380,38332820853852205650100684156057888102081861244561649812924831727501717111425396537481050491695444083959100712256,4679299420636255572522056171393785168711164702705279518179300747986049452078295475747386540189570713681765713,571203542558079628066869600075017755961146736592660141356806295816671828412627315596149521440013683893589,4679299420635788313123795763814545456833714066167071877994957175330175618354863735795211919920178572355020159,73659531081671686010714507043735629414966439398556365028039188845327672353395628888138965865399230140856718860452812039751481637539209865388802531501478,223405106664727936871899163735400971239303239751832771947099281796396375305721472822831239899953109345134039471693818449526629828,64636589534304980656110951552469891777170693994362237339643552637026846954388659164316107276443643668652720498122,172635677713468772575885009972937965794439687330754681255759157534747034057795664192877413214172486027153077882700583274335544823,37344485962236118550989794711275050247496160379081359022713087375046812811676167082178246633721387293926011266128552105744005549394361933906746400553634007816971775]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 457672392814132693171230240203040002358354323134855921864433839862765487204076114720275922924956885986583995064351979280924638459269664898937446498413540856526427155401557440247443027106300672851807008294254569912397000260356833579388863175630038244253218193056904821457573823210066580199594295968342327565337878892506358237245546797595341176971937735081053874112743207743732386078871487645173582216059855217030840278246726078784047327833597566760324385532477758288726053155191212285364048550560486479395323687080589326207568957635096456427918819527119648742978076612019054427241720917083179888450539194524905889134309755410986711417698791077417196553241553725867308396683144129495517225693321943000805568141672418582776977113782772893657940865247822075830233981088646616426083319843485115557592244432481731068150060634495277754362078393672269003505925830969073051716882695315802624537628008748681633916203711557161331593378188961512936395605719585096596876260743532669463785356360641218348486498943670206490395608950916741538755505476015884664221064488224599448415817606185750522940836956209725914233299686654227667814377711189868855784870402798272069855701769438702477185629117870445594305445705238414645820899178965525507839846189419530334570801651293489835343076824839303709757409445448779077824495964047949430954675458402482176823605325103949072864936204349949089528846230578867370621490792894940240378879388972451303463196134686533200220920178248378640624226817703755678934053689845696500393652762121048223489452744961314829164936643177730848390083783324460535780835880309845831587998923140452423356005070801955530817541000544862807757484074472720099783284514787970008508738407301298773747257913069717769843578588165789308129745359654041641160662809612401163872785991171048093354705605063292486213382439299841575239336086526759738535083054254636439199171040206847447172105278486032534260024407804752035417505922426444101195727102945884442544978267093563983886498440730535498717042762006380349950069125485665116350910779308256618550151480259624919662914147868842521625308843498470907460211776015707219691905497182903837665681609420299730215255992789195403333781884216027001818897138035381789398228226536465076056238449849915353836304362381962694170190456666633728867337387506598526577877043950234137987805128230089920389798035251728101082640085464522499761656193356365341341387383788056750009450717345181991004009433956371342736393058274585768445048346417361443307191153053870133077678660147365523654302096536615661187789020662366128921370204429344027090451256355206343550401614207587566727261924458669608963205779098458236488889794795743165272670001065796215641971333873519199016515142042526863047082084368191313380519367868832253826998243956880634066627134910417457123046496782044695783107761819042761241278647207449431006634054257927509128329710169833323298063026466045761509682766643751864629949591738677782)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [69726994941171829598006542977907440913225919994221208661719518532308572804255243178878510449259816570,1677031144848210519088537696811544634074747,763345603905336504308212092074094550014838223057725056,38332820853848377861036797125018821113788880289330411308322831836665818245620909930023193582877578551293370279589,101246415124550455868733485038575744935639506256483805342115495,571203542558079628065776834001753360982281525052985830859767736751146962729802228301014955218115651282614,200728194681059286360636526046059013821,1414231471828716014809167117361150316042471113959653972671649345547507500663635803678485810760868559632036803816137603998923945518786,11585384217220841593316697025422550108254149898977080088271750392581180348553418460943748117659056356140623263907351171783373922079188675,172635677713451532844587785973066473537710679021077360467493093271678256965059389368463468335428288707831885283118657757511788235,27436395176856734131170982212677256631942359929509719224144793477296215753957370336526527571701035636059406853264022832260812,172635677713468771673989589584083486985953566381934156490579931261930660882157871908527124677277074222349035434583886594723391190,172635677713468772425578284678693515329288974583886532152551253187794135804083735930944844048502168121795936447069271187504867198,4679299420636255572522056232102188050765198168938464106414266580561263172457817774143353557893721204354820019,571203542558136666567633676583962495709758540051749741953179199553021897307411282495239884570701343074280,94907467507465010284617522091533085061843206756443883831494365114827303161619427062025691954928233465307615087577899029059732854295859668969,285804709538512620672153285104282052587,38332820853852205650100680177471996823788724001503664638358110923852510732640997908582098245276349521236500522988,2285681197990748971167439829916840736625060183925294453983892811020300975222656170395231692782,571203542558079628065776782123278879875959845391548612439636542970732886289412771660696263006413337503727,4679299420635788313114843520600349122896682922068136985228388136589327316786713253924911462707649407812216818,18086377491833174566745348103001079198327454049638267320222623230845127078052762977899283842887593509621915873832553194901473389494995457627252503123403994569188501117071231934055260989439]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 30794408612389809941703457332929708495110727604142771939926709557729783760733431396765003782049215956878568498347231618010891751086584924721214124154512951261491173760260097522363085977459273742229343003135917617874823035879160608432156026331701362085612040322462552628868340306544752408901943609060284895045695438897642412298796089584895179643486389871283890645150169570649520557620871835574243638036578215287883799321807211702809998863768625154381684117608403992255311657566139688349884320307824484891896434850871417491423894000978144099311151013149617980021760259762016322331609775412325328644158169451297245266690361667705843352641722432264240377979631457894363439349137797639585047401482455325582204121343018940403927504942034883999361030382027816981758970797493231491564237361488686976103125972206351511401250638950764124544426561618794133494527508560787099019093881133085505897001654738725558088241240495462753206249750308787977791693962607625710973813155777546503089742512994428877137039616646331728473712220713045100085847481016641435321730655158891789882116938235802020850393689403411194657609754091602527977680835786980162503301984189395799075316419272780878044161259331718965093221160762100712152510598439127440672298115560587689479320330943675194886377234768732983571974654790747316118633010588192778346066334759999688918926749515684562651784561357375168586862396043728785505074232774179659542163410938040248631485609672736633242370552831324613847676972735723060280886499994099637546674664764711382508931383757607494865974498448579203296194633372598234646671853880589776380746001101556295883832362673957478586346780814542427802601694949389582475454607285290146001544453422588643441104529971455809480854836553759577654063448467493606075861656088000499567858550684582901049581913041695703867187183303003580167959245750096300772065449300261489539509340600174843260408811186964669207589714709811262029889163442452689344379364624036794714964547411301860802537576624757642238138084137727846201884483561221930996477741830707612118851136391867031891556275731682147091027676172456127298873928363614931945513301135332485304974571661071209118066555489085979326063385049527650826713059633373241168964252594074993092959442521669056687356670205991018522760213098227641233831844290546707037993421093645134304396516288370620532062201431407541150351040063893073692826742200138912815565459003285959683490469682816680158327750817879516263153344127590155438243642237858194611396093061471726105960855561711477213037255400583948530740311216639217591278983382993277464565109913984242377620971015462284430085828702609857222816336494183849310100066929629680993895253756002175547105506278018623138157956214886878065958262355846265250427130533805593287815277573247286417479344238115085881768495834050870950294796603281032014626336711280246243252542468869733502028905857692473894634237149397205832128644985989155676041)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [14767317536989552161659943726983290,279013818114105099019462869862895426087061115606081557758192524340330228466383207104882811,38332820853848377861077542321608246402180591341805994072630698608203937439531282201418441147038868656285083085091,104176327363853097662595627690298432252512402700188276463909967081861322806347474473361340201089214848,4679299420635788313114843399050149061741806675943653724160500106220359629289228543770324031947364681983830401,571203542558136669551755531508607999652805456537925785028857766386084691402419243475118837469109431675266,38332820853848377861036797125808045180786072019486515966408100584864591715820087990156856101622123243941836990851,63734730825571374427208290603843904204872166460510467854952669238903544682032313288698757791253415698486219876771,69726994941171829597873142347487048234668473540896977844245733413404030450140121838035441475425249779,69726994941171829598132524770997640933846765225910661105463876275624789737930173030279119934308067828,571203542558104074986841234092081135900261913900065601132734508216683643393373665801684636031676995185141,36835133924361464053129043805448694,620620080794188634712922447375054214470549007168204163294983311404617943639949952378353828757396523449568812618328567,4277165383049877088728599073769171797000482009712317774305204472127317179278059393533800550112352098195579463179081722360,4679299420636255572522056717769411107197465898803940812293993241162972935492535827819626779256400927646657017,4679299420636255572522055078575833429835079515812873055991630005211598559395385005448552260617852075794082298,38332820853852205816986905488994691288954571533293681930713219893527107708812793379249550962807966734403898550779,4599946617810740662435588970399926541313135304550769186833125937652683765589124237501600279904261578046726092276950477308,676029001627746632363523367408554327137825289646943322738137126429220131203872944622935465067940133366363250193705469,4679299420636255572522055746434964994332930439072987400534539919959553409422775201913421909804258325042407934,571203542558104073992012324806582200578743990001172918458880544573011719060181994685671210407769730558463]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 772544745710453471020514504149987654905008157076815611011952718445046091658043183246326311539494951982957073821731703744093415405117720040129629456824919382216227757502402692728751354810431298549517375201452473958226186143939777984139134968922957127357816612080798558658903148210479417791171573847414990218887979370078895764556157672910916238557924945657571921275440390753809437547491623522890068760590852342370785158181902697989476416257576497068380347551740643973580443485836676104796235359766267090496326752334192457740896490302392787543398885450317169017688974206822604817903600863157339578768583963524876287335866726706682850644856730564570066155519911835183214041614577492977883912822553364970791399319621174869659048710185554278591576142516518927615459714718183585618218103392698564853028971161545332560476626745129337477934360187259982078374566100932958638038468554698746664564558438152869071607968909038784667940701042801348089841900178937685179340183557680963101908775357646808958293691260029556503436176278935426058172383243145386555683479602577002129095666811111562176675493876928698701247301261727460065295106291436041852071130738790148454711693133811866781978483343930140416838015179236615771927660544091947760702751338701758272495482979338996605431462397684114225051142452076799668110610690587661381601777554506583469315522136722009230985274133723108046595081311891029617099141409816687768371135802044686982523206340673933533009374829152682939324168524970187978086040762989201787217380409315097752767853108114983204615392130210019422878523847020872540887476081686763591436226753538432334997770863227955173948718170585083792281664888744340570046379444877503393724312476301838792357208347738039792832304833361398849417019040205514712153249429047964016535898281648566954465026169963938984731936780360677631208344329994692237852566556495912324457855764329792437892577466698039136625238305506687868646103898338985960636117062315881037098499424261500653786914792195273180277549623367143353993195855826613381874408634698374134337175133019243728324732857674376608447497168648101624322293233606012308881892676330840787807721185924305890423536582944705762893033732021182952777251449217866226608305230185296555831239341862268494287749075769937172036583436770137789486317292909800824794215884438971890691674390130988462615387790413986986681819946961485360314872215890206975761942998510706757972180308600383902096240106344706314137809010415293866283695547413472399426150936744503581851966126487181770002968642262461447277337721876757997222247084523520807169561856866969632306062580334355740891721823584245748697839528722472906879549504013817595866717999255295315315816222010078106115338939804344605228287417461753642153287539474112029268405295206839609481591860072489744151446136551123191646387045215763594014174255064175184825865733820260235037025182771050985124089343491447439526445542108984428725664)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [8511596062154764355209123821714727567708553899035275615752653004565872139191886209458230890965769]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 266 s13 10752 (Replay.Compact.unpack 266 10752 172447040351655592357295986740454183523212285491402853491636387566460155508684228805820686659107163055680434993079050385652847129231805780574519284245361566632764375966857031420244494199253169276431683198448935333736063692328593128897313520055261443621492138681343350787476223517551904427076816273069428662272403647591797513100204946970394646233368508885778785408142618452774743316350236213345814601396992581061986395456250962543160966614249059040887868708297853350521319338587490091836910701954255336513706598115196834043147151153646203126103438251437459243061885317513752864885646890031276030598360215587928332232399031077521155649494198940531387384566646338204082350256707789076807032118985300088089057639818120668496243974907168669149347538341265325677017691174839311869223500166981680781374644333442912776649248387281767694025411281779849002564558417029593184654207033705116412119424061730953366633744502401921365703300792658407909599588163235969491039292162262720901002610684546284967985237377439257205961962347679627198920322332004133754238039075269170666725522642684904534611546898942968851686009652065077429679886009033837145754390022656703207820634609058754826902770772985042962269723007451989638921107856293524759839191077545788307652762636635173931819315030979902077593175338373464992110393155503607580878026678590021451785780188857584823929650051024887511713854610781834105552163525939979478682762688910259042976730378071316283659690738039527595255241831944040220397412590964658575850)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 62419173347130281599880634213090949891750365886400219601595172295789643169800 := by
  have h := step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c)))))))))))))) 11017
  rw [show get s14 11017 = 62419173347130281599880634213090949891750365886400219601595172295789643169800 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 62419173347130281599880634213090949891750365886400219601595172295789643169800)
    (b1 : f 1 = true)
    (b8 : f 8 = true)
    (b9 : f 9 = false)
    (b13 : f 13 = true)
    (b22 : f 22 = true)
    (b24 : f 24 = false)
    (b36 : f 36 = false)
    (b48 : f 48 = true)
    (b49 : f 49 = true)
    (b56 : f 56 = false)
    (b60 : f 60 = false)
    (b61 : f 61 = true)
    (b62 : f 62 = true)
    (b65 : f 65 = true)
    (b72 : f 72 = false)
    (b76 : f 76 = true)
    (b77 : f 77 = true)
    (b86 : f 86 = true)
    (b91 : f 91 = false)
    (b112 : f 112 = false)
    (b113 : f 113 = true)
    (b124 : f 124 = true)
    (b125 : f 125 = true)
    (b127 : f 127 = true) : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 256 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 62419173347130281599880634213090949891750365886400219601595172295789643169800 < 2^256 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 256, (62419173347130281599880634213090949891750365886400219601595172295789643169800 : Nat).testBit z.val → z.val=3 ∨ z.val=17 ∨ z.val=18 ∨ z.val=27 ∨ z.val=45 ∨ z.val=48 ∨ z.val=72 ∨ z.val=97 ∨ z.val=99 ∨ z.val=112 ∨ z.val=120 ∨ z.val=123 ∨ z.val=125 ∨ z.val=131 ∨ z.val=144 ∨ z.val=153 ∨ z.val=155 ∨ z.val=173 ∨ z.val=182 ∨ z.val=224 ∨ z.val=227 ∨ z.val=249 ∨ z.val=251 ∨ z.val=255 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b8,b9,b13,b22,b24,b36,b48,b49,b56,b60,b61,b62,b65,b72,b76,b77,b86,b91,b112,b113,b124,b125,b127] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have b8 : total t p u 8 = true := by
    have eq : total t p u 8 = true ↔ (∃ i, q i = (fun h : Fin 6 => (7 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 7 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 7 (by decide)]
    exact eq.mpr (j11.mpr trivial)
  have b9 : total t p u 9 = false := by
    have eq : total t p u 9 = true ↔ (∃ i, q i = (fun h : Fin 6 => (8 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 8 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 8 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j7.mp (eq.mp z))
  have b13 : total t p u 13 = true := by
    exact unit27 (f:=total t p u) (x:=slot 12 0) (portPin (p:=p) (d:=u) (t:=t) hp 12 0 (incl (by decide)) (by decide))
  have b22 : total t p u 22 = true := by
    exact unit27 (f:=total t p u) (x:=slot 21 0) (portPin (p:=p) (d:=u) (t:=t) hp 21 0 (incl (by decide)) (by decide))
  have b24 : total t p u 24 = false := by
    have eq : total t p u 24 = true ↔ (∃ i, q i = (fun h : Fin 6 => (23 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 23 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 23 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j13.mp (eq.mp z))
  have b36 : total t p u 36 = false := by
    have eq : total t p u 36 = true ↔ (∃ i, q i = (fun h : Fin 6 => (35 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 35 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 35 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j8.mp (eq.mp z))
  have b48 : total t p u 48 = true := by
    have eq : total t p u 48 = true ↔ (∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 47 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 47 (by decide)]
    exact eq.mpr (j9.mpr trivial)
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
  have b72 : total t p u 72 = false := by
    have eq : total t p u 72 = true ↔ (∃ i, q i = (fun h : Fin 6 => (7 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 7 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 7 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j10.mp (eq.mp z))
  have b76 : total t p u 76 = true := by
    have eq : total t p u 76 = true ↔ (∃ i, q i = (fun h : Fin 6 => (11 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 11 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 11 (by decide)]
    exact eq.mpr (j1.mpr trivial)
  have b77 : total t p u 77 = true := by
    exact unit27 (f:=total t p u) (x:=slot 12 1) (portPin (p:=p) (d:=u) (t:=t) hp 12 1 (incl (by decide)) (by decide))
  have b86 : total t p u 86 = true := by
    exact unit27 (f:=total t p u) (x:=slot 21 1) (portPin (p:=p) (d:=u) (t:=t) hp 21 1 (incl (by decide)) (by decide))
  have b91 : total t p u 91 = false := by
    have eq : total t p u 91 = true ↔ (∃ i, q i = (fun h : Fin 6 => (26 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 26 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 26 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j6.mp (eq.mp z))
  have b112 : total t p u 112 = false := by
    have eq : total t p u 112 = true ↔ (∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 47 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 47 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j3.mp (eq.mp z))
  have b113 : total t p u 113 = true := by
    exact unit27 (f:=total t p u) (x:=slot 48 1) (portPin (p:=p) (d:=u) (t:=t) hp 48 1 (incl (by decide)) (by decide))
  have b124 : total t p u 124 = true := by
    have eq : total t p u 124 = true ↔ (∃ i, q i = (fun h : Fin 6 => (59 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 59 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 59 (by decide)]
    exact eq.mpr (j4.mpr trivial)
  have b125 : total t p u 125 = true := by
    exact unit27 (f:=total t p u) (x:=slot 60 1) (portPin (p:=p) (d:=u) (t:=t) hp 60 1 (incl (by decide)) (by decide))
  have b127 : total t p u 127 = true := by
    have eq : total t p u 127 = true ↔ (∃ i, q i = (fun h : Fin 6 => (62 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 62 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 62 (by decide)]
    exact eq.mpr (j0.mpr trivial)
  exact block27 (total t p u) result b1 b8 b9 b13 b22 b24 b36 b48 b49 b56 b60 b61 b62 b65 b72 b76 b77 b86 b91 b112 b113 b124 b125 b127
