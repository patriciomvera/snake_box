import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1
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

theorem bLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 72018481422339) (.fork (leaf 638797008801739530532833755139) (leaf 4210947))) (.fork (.fork (leaf 4243715) (leaf 4276483)) (.fork (leaf 4301323) (leaf 4309251)))) (.fork (.fork (.fork (leaf 4334095) (leaf 4342019)) (.fork (leaf 4366867) (leaf 4374787))) (.fork (.fork (leaf 4399639) (leaf 37934560485379)) (.fork (leaf 643768717489364360317315907589) (leaf 4243717))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 3 (by decide))⟩⟩⟩,⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 5 (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 10, 34] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 8246941245443) (leaf 12644987756547)) (.fork (leaf 12645390409731) (leaf 21441483431939))) (.fork (.fork (leaf 39033669476355) (leaf 21442020302851)) (.fork (leaf 39034206347267) (leaf 39035280089091)))) (.fork (.fork (.fork (leaf 13745036271623) (leaf 22541129293831)) (.fork (leaf 40133315338247) (leaf 22541666164743))) (.fork (.fork (leaf 40133852209159) (leaf 40134925950983)) (.fork (leaf 13745036271621) (leaf 22541129293829))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 11] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 11] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 19] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 19, 35] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 20] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 20, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 40133315338245) (.fork (leaf 22541666164741) (leaf 40133852209157))) (.fork (.fork (leaf 40134925950981) (leaf 22541666230281)) (.fork (leaf 40133852274697) (leaf 40134926016521)))) (.fork (.fork (.fork (leaf 40134926082057) (leaf 57729259741193)) (.fork (leaf 14844279480323) (leaf 14844413698051))) (.fork (.fork (leaf 41233498071043) (leaf 24740152582149)) (.fork (leaf 24740957921293) (leaf 17043571204103))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 36] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 20, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 20, 36] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [12, 20, 36] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [4, 20, 36, 52] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 15] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 25839664226311) (leaf 43431850270727)) (.fork (leaf 43432789811215) (leaf 43433863553039))) (.fork (.fork (leaf 43433863536647) (leaf 668530539777937239348428750854)) (.fork (leaf 44535522664463) (leaf 4210959)))) (.fork (.fork (.fork (leaf 4309263) (leaf 79716807745551)) (.fork (leaf 79720028971023) (leaf 79716807745545))) (.fork (.fork (leaf 673482905652448238364382035976) (leaf 673482905652448238364382052360)) (.fork (leaf 673482905652448238364382052364) (leaf 673482905652448230117843501064))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 39] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [3, 23, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 3, 15, 23, 71] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 16, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 40, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [4, 16, 72] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 673482905652376172523805573128) (.fork (leaf 673482904471784551806394269704) (leaf 673463561658670717739598970888))) (.fork (.fork (leaf 53331750035473) (leaf 4227345)) (.fork (leaf 4260113) (leaf 4292881)))) (.fork (.fork (.fork (leaf 4309265) (leaf 4342033)) (.fork (leaf 4374801) (leaf 46731190542357))) (.fork (.fork (leaf 29138736029701) (leaf 46730922074117)) (.fork (leaf 46732801155093) (leaf 46732801122309))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 40] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [8, 16, 40, 48] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 42] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 42] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 31339638366229) (leaf 48933971894293)) (.fork (leaf 64327134912533) (leaf 30238650343447))) (.fork (.fork (leaf 47830836387863) (leaf 30238247673863)) (.fork (leaf 47830433718279) (leaf 47832447000599)))) (.fork (.fork (.fork (leaf 688339999733990172990103502854) (leaf 31339772583959)) (.fork (leaf 48934106112023) (leaf 4210967))) (.fork (.fork (leaf 4342039) (leaf 48929945346057)) (.fork (leaf 693292364427837485998026162184) (leaf 693292364427837485998026178568))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [10, 12, 26, 28] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [10, 12, 42, 44] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 42, 58] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 27, 28] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [11, 4, 44] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 693292364427837482149534138376) (leaf 693292364427837485998026178580)) (.fork (leaf 693292364427729395758477246472) (leaf 693292363247137775041065943048))) (.fork (.fork (leaf 53332286906393) (leaf 4227353)) (.fork (leaf 4260121) (leaf 4276505)))) (.fork (.fork (.fork (leaf 4325657) (leaf 4342041)) (.fork (leaf 4374809) (leaf 698225385127853240133640929290))) (.fork (.fork (leaf 4210971) (leaf 4243739)) (.fork (leaf 4292891) (leaf 4325659))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 44, 48] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 51129237069845) (leaf 18144022454295)) (.fork (leaf 17044242358287) (leaf 35736342749209))) (.fork (.fork (leaf 53328528793625) (leaf 53328528793617)) (.fork (leaf 53330676293663) (leaf 53328528777241)))) (.fork (.fork (.fork (leaf 53328528777233) (leaf 53330676293661)) (.fork (leaf 35736342700049) (leaf 53328528744465))) (.fork (.fork (leaf 53330676293657) (leaf 53330676293649)) (.fork (leaf 70925010083873) (leaf 54428308889603))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 10, 46] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 11] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [18, 1, 49] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 54428443107331) (.fork (leaf 54429248413699) (leaf 29140078370853))) (.fork (.fork (leaf 24741763391493) (leaf 55528357437477)) (.fork (leaf 29140078338053) (leaf 30239724216359)))) (.fork (.fork (.fork (leaf 25841275035655) (leaf 56628003282983)) (.fork (leaf 30239321546759) (leaf 56628540153895))) (.fork (.fork (leaf 727958917284696619459446849542) (leaf 31339772715047)) (.fork (leaf 4210983) (leaf 4260135))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [19, 1, 49] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [25, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 50] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 51] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 51] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 19 [17, 23, 27, 3, 51, 83] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [19, 20, 27, 28] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4358439) (leaf 57728185999399)) (.fork (leaf 57727112241161) (leaf 732911281978543932467369508872))) (.fork (.fork (leaf 732911281978543932467369525256) (leaf 732911281978543928618877485064)) (.fork (leaf 732911281978507899821858521096) (leaf 732911281978543932467369525284)))) (.fork (.fork (.fork (leaf 732911280207620468745741565960) (leaf 4227369)) (.fork (leaf 4276521) (leaf 4309289))) (.fork (.fork (leaf 4358441) (leaf 95111044505643)) (.fork (leaf 95110776053797) (leaf 95110776053773))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 20 [19, 28, 52] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 20 [19, 4, 52] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 24, 28, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 18, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 95111044505637) (leaf 95111849844781)) (.fork (leaf 95111044505613) (leaf 95111849812005))) (.fork (.fork (leaf 95110776004621) (leaf 95111849811981)) (.fork (leaf 34637770711055) (leaf 96210421866511)))) (.fork (.fork (.fork (leaf 96214716899367) (leaf 747768376060085867642511212558)) (.fork (leaf 747768376060085868192602570766) (leaf 747768376060085868192602603534))) (.fork (.fork (leaf 747768376060022817247728025614) (leaf 747768376060085868192602603558)) (.fork (leaf 747768374289135386171611070478) (leaf 4210991))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 30, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 7, 87] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31, 7, 55, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4358447) (leaf 26941189365801)) (.fork (leaf 35737416622125) (leaf 26941189365777))) (.fork (.fork (leaf 35737416605737) (leaf 26941055115281)) (.fork (leaf 35737416605713) (leaf 32439284441139)))) (.fork (.fork (.fork (leaf 63225610018867) (leaf 757673105447744466510940487698)) (.fork (leaf 31339772813363) (leaf 4325683))) (.fork (.fork (leaf 4374835) (leaf 762625470141591779518863147028)) (.fork (leaf 762625470141591777869394378772) (leaf 762625470141573763470884896788))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 29] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 57] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 27, 28] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 24 0 3 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 24 0 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 18, 10, 58, 90] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 30, 18, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 18, 10, 58, 90] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 762625470141591779518863261716) (.fork (leaf 762625470141591779518863261732) (leaf 762625468075538427215415115796))) (.fork (.fork (leaf 4243765) (leaf 4358453)) (.fork (leaf 30239992635415) (leaf 100609542250535)))) (.fork (.fork (.fork (leaf 767577834835439090877182820374) (leaf 767577834835439091427274178582)) (.fork (leaf 767577834835439091427274276886) (leaf 4210999))) (.fork (.fork (leaf 31339772813353) (leaf 31339772813337)) (.fork (leaf 35737953558569) (leaf 35737953558553))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 10, 58, 90] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 90] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 19, 11] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 27 [31, 19, 91] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 11, 59, 91] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 12] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 31339772715033) (leaf 35737953542185)) (.fork (leaf 35737953542169) (leaf 31339638497305))) (.fork (.fork (leaf 35737953443865) (leaf 67623924949019)) (.fork (leaf 35738222026797) (leaf 33539064504365)))) (.fork (.fork (.fork (leaf 35738221977645) (leaf 35738221912093)) (.fork (leaf 33538661785629) (leaf 69823350956091))) (.fork (.fork (leaf 35738356211759) (leaf 69823350956087)) (.fork (leaf 69823350956079) (leaf 69823350956063))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 20, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 20, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 29 [25, 13, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 32, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 26, 22] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 14] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 63] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 69823216705591) (leaf 69823216672815)) (.fork (leaf 70927023349823) (leaf 792339658304644127970357018656))) (.fork (.fork (leaf 792339658304644129069868646432) (leaf 792339658304644129070137081888)) (.fork (leaf 792339658304644129070137147424) (leaf 792339658304644129070137147440)))) (.fork (.fork (.fork (leaf 792339655980340863884071403552) (leaf 4227393)) (.fork (leaf 4260161) (leaf 4292929))) (.fork (.fork (leaf 4325697) (leaf 4358465)) (.fork (leaf 4399639) (leaf 54430456635395))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 63] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 54430590853123) (leaf 54430859288579)) (.fork (leaf 54431396159491) (leaf 55531042054213))) (.fork (.fork (leaf 46734143692805) (leaf 55530236715013)) (.fork (leaf 55531042021381) (leaf 47834058006599)))) (.fork (.fork (.fork (leaf 56630151028807) (leaf 43435608825863)) (.fork (leaf 44535523123271) (leaf 57729259987013))) (.fork (.fork (leaf 44535120437257) (leaf 57730333745221)) (.fork (leaf 812149115899509319876720754696) (leaf 812149115899509319876720771080))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [35, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 50] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 50, 2] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [42, 50, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 39, 40] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 52] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 4] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 36 [34, 44, 52] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 812149115899509316028228730888) (.fork (leaf 812149115899473287231209766920) (leaf 812149115309177476872504115208))) (.fork (.fork (leaf 4227401) (leaf 4260169)) (.fork (leaf 4276553) (leaf 4309321)))) (.fork (.fork (.fork (leaf 4342089) (leaf 4391241)) (.fork (leaf 817101480593356629586108497930) (leaf 4211019))) (.fork (.fork (leaf 4309323) (leaf 52232104501263)) (.fork (leaf 827006209981051255051862458382) (leaf 827006209981051255601953816590))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 5 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 39 [35, 47, 7] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47, 55, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 827006209981051255601953849358) (leaf 827006209980988204657079271438)) (.fork (leaf 827006209390692394298373619726) (leaf 827006209981051255601953849414))) (.fork (.fork (leaf 53332689952847) (leaf 69826438225999)) (.fork (leaf 4211023) (leaf 4260175)))) (.fork (.fork (.fork (leaf 4391247) (leaf 53331750412361)) (.fork (leaf 44535523123217) (leaf 53331750412305))) (.fork (.fork (leaf 53331750363153) (leaf 50033618231379)) (.fork (leaf 836910939368709853920291733522) (leaf 4325715))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 55, 7, 103] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 47, 48] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [39, 47, 55, 63] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 41 [42, 43, 45] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 841863304062557166928214392852) (leaf 841863303177095435342177665044)) (.fork (leaf 53332555800661) (leaf 4342101))) (.fork (.fork (leaf 846815668756404478836625424406) (leaf 846815668756404478836625522710)) (.fork (leaf 53332287348821) (leaf 48934106603545)))) (.fork (.fork (.fork (leaf 53332287348809) (leaf 53332287348761)) (.fork (leaf 48934106505241) (leaf 53332287332425))) (.fork (.fork (leaf 53332287332377) (leaf 48933972287513)) (.fork (leaf 53332287234073) (leaf 52233044189211))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 46, 48] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 4 (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 59, 11, 107] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 47, 13] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 67626072694811) (leaf 67626072629275)) (.fork (leaf 53332555817045) (leaf 53332555767837))) (.fork (.fork (leaf 861672762837914890463374573596) (leaf 4342109)) (.fork (leaf 69825498701915) (leaf 69825498701911)))) (.fork (.fork (.fork (leaf 69825498701903) (leaf 69825498701855)) (.fork (leaf 69825364418639) (leaf 70927023611999))) (.fork (.fork (leaf 871577492225609515379708264480) (leaf 871577492225609516479219892256)) (.fork (leaf 871577492225609516479488327712) (leaf 871577492225609516479488393248))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 46 [45, 42, 38, 62, 14, 110] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 45 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 63] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [47, 48, 63, 64] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 871577491081897872010833952800) (.fork (leaf 871577492225609516479488393296) (leaf 4227425))) (.fork (.fork (leaf 4260193) (leaf 4292961)) (.fork (leaf 4325729) (leaf 4342113)))) (.fork (.fork (.fork (leaf 4366867) (leaf 4391265)) (.fork (leaf 876496006111077417330701516834) (leaf 4276579))) (.fork (.fork (leaf 4309347) (leaf 4358499)) (.fork (leaf 4391267) (leaf 57731139264581))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide))⟩⟩⟩,⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 57731273482279) (leaf 57731273269289)) (.fork (leaf 57731139051561) (leaf 891386950410734484999266664520))) (.fork (.fork (leaf 4358505) (leaf 4391273)) (.fork (leaf 67627146567755) (leaf 69826438094895)))) (.fork (.fork (.fork (leaf 4334095) (leaf 64329148555347)) (.fork (leaf 67627952005219) (leaf 64329148440629))) (.fork (.fork (leaf 921101138278652443468940214356) (leaf 4325749)) (.fork (leaf 69826975031351) (leaf 926053502751125314043747418166))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 36, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 52 [51, 50, 56, 60, 36, 116] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 51 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 37] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide))⟩⟩⟩,⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 49, 41] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [59, 61, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 42, 26] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 62, 50, 42, 122] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 57 0 3 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [63, 43, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 51, 43, 27, 123] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4211063) (leaf 4301323)) (.fork (leaf 69827243696219) (leaf 69827243696187))) (.fork (.fork (leaf 137997233119347) (leaf 69827243630683)) (.fork (leaf 69827243630651) (leaf 137997233119339)))) (.fork (.fork (.fork (leaf 137997233119323) (leaf 137997233119291)) (.fork (leaf 4268551) (leaf 945862961526514563876414799934))) (.fork (.fork (leaf 4211071) (leaf 4235779)) (.fork (leaf 70927023611969) (leaf 74225961426947))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 58 0 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 45] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 29] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 45] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 29, 125] (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 1] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 955748349207967563039883952259) (leaf 4407683)) (.fork (leaf 4432411) (leaf 4440451))) (.fork (.fork (leaf 4473219) (leaf 4497955)) (.fork (leaf 4538755) (leaf 4571523)))) (.fork (.fork (.fork (leaf 77524764762243) (leaf 81922811273347)) (.fork (leaf 90718904295555) (leaf 108311090339971))) (.fork (.fork (leaf 108311895646339) (leaf 960700713901814876047806603268)) (.fork (leaf 4473221) (leaf 78624276406403))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 70] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 74] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 82] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 98] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 74, 98] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 66 [68, 70, 74, 82, 98, 2] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 92918464454791) (.fork (leaf 110510650499207) (leaf 92918464454789))) (.fork (.fork (leaf 110510650499205) (leaf 970605443289509502063450554376)) (.fork (leaf 970605443289509502063450570760) (leaf 970605443289509498214958530568)))) (.fork (.fork (.fork (leaf 114912455172233) (leaf 4424073)) (.fork (leaf 4456841) (leaf 4473225))) (.fork (.fork (leaf 85221614641283) (leaf 85221748859011)) (.fork (leaf 94018647187587) (leaf 111610833232003))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 84] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 76, 84, 100, 4] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76, 84, 100, 4] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 76, 84, 100, 4] (by decide))⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 100, 104] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 3 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 3 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 3 1 2 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 95117487743109) (leaf 95118293082253)) (.fork (leaf 112711552868493) (leaf 112711552835717))) (.fork (.fork (leaf 96216999387271) (leaf 113809185431687)) (.fork (leaf 96217938927759) (leaf 113811198713999)))) (.fork (.fork (.fork (leaf 985462537371051437238592258062) (leaf 4456847)) (.fork (leaf 79724190736521) (leaf 97316510965777))) (.fork (.fork (leaf 114908697010193) (leaf 990414902064898750246514917392)) (.fork (leaf 990414902064898750246649135120) (leaf 990414902064898750246649167888))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [66, 86, 102] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 1 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 72 [68, 88, 8] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [68, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 990414902064831194602836918288) (leaf 990414901474535384244131266576)) (.fork (leaf 990414902064898750246649168008) (leaf 4424081))) (.fork (.fork (leaf 4456849) (leaf 4506001)) (.fork (leaf 4538769) (leaf 4571537)))) (.fork (.fork (.fork (leaf 85222151577731) (leaf 85222285795459)) (.fork (leaf 98416693764227) (leaf 116008879808643))) (.fork (.fork (leaf 117110136283269) (leaf 1000319631452539333066965942292)) (.fork (leaf 1000319630567095617528907464724) (leaf 1000309959160538700495509815316))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 104] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [66, 90, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 66, 90, 106, 10] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 90, 10] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4424085) (leaf 4473237)) (.fork (leaf 1015176725534081272640691126410) (leaf 4407707))) (.fork (.fork (leaf 4489627) (leaf 4522395)) (.fork (leaf 86322065875085) (leaf 1020129090227928585098253926428)))) (.fork (.fork (.fork (leaf 4489629) (leaf 105014032031887)) (.fork (leaf 124805644050563) (leaf 124806046703747))) (.fork (.fork (leaf 99517413499013) (leaf 125906229502117)) (.fork (leaf 100617059360903) (leaf 129204361732267))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 2 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 74, 70] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 13 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 95] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 117] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1054795642494563965795006758954) (.fork (leaf 4407723) (leaf 4489643))) (.fork (.fork (leaf 95119232770093) (leaf 103915460059181)) (.fork (leaf 130303739125805) (leaf 97318390243373)))) (.fork (.fork (.fork (leaf 103915728511021) (leaf 97318390046765)) (.fork (leaf 130304007577645) (leaf 103915460010029))) (.fork (.fork (leaf 130303739076653) (leaf 103915459813421)) (.fork (leaf 130304812884013) (leaf 130303738880045))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 85 [87, 81, 93, 69, 117, 21] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 20 1 2 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 94, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1059748007188411278803332268172) (leaf 4440493)) (.fork (leaf 131403384971407) (leaf 131404458745999))) (.fork (.fork (leaf 1064700371882249584611865772078) (leaf 1064700371882249584611865968686)) (.fork (leaf 1064685864255900868649226977326) (leaf 4407727)))) (.fork (.fork (.fork (leaf 106114751783085) (leaf 97318524526737)) (.fork (leaf 132503030849709) (leaf 106114751766673))) (.fork (.fork (leaf 132504104607917) (leaf 132503030833297)) (.fork (leaf 101717107974323) (leaf 1079557465668652625654730358836))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [85, 71, 119] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 119] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [89, 90, 91, 92] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1079557465668639113206580805684) (leaf 1079557465521065160616904392756)) (.fork (leaf 1079557465668652625655669882932) (leaf 1079540540559590555808458506292))) (.fork (.fork (leaf 1079557465668652625655670014100) (leaf 136905640845493)) (.fork (leaf 4473269) (leaf 1084509830362490931463398277174)))) (.fork (.fork (.fork (leaf 106115691389111) (leaf 136905775063223)) (.fork (leaf 106115288719541) (leaf 136901614297269))) (.fork (.fork (leaf 136902151184567) (leaf 136902151184565)) (.fork (leaf 141303955857593) (leaf 138001528610971))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [90, 92, 122, 124] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [91, 92, 95, 96] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [91, 92, 123, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [92, 96, 124, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 138001260109979) (leaf 138001260044443)) (.fork (leaf 106115557187757) (leaf 106115557138605))) (.fork (.fork (leaf 106115557073053) (leaf 139101174472877)) (.fork (leaf 139100905971885) (leaf 106115691405487)))) (.fork (.fork (.fork (leaf 106115691372719) (leaf 106115691307167)) (.fork (leaf 141300197744829) (leaf 1109271653573446052925511303232))) (.fork (.fork (leaf 1109271653573455060124766044224) (leaf 1109271653573455062323789299776)) (.fork (leaf 1109271653573455062324326170688) (leaf 1109271653573455062324326301760))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [89, 77, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 93 [85, 77, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 96, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 78] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 126] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 87] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 128] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 88, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4424129) (.fork (leaf 4456897) (leaf 4489665))) (.fork (.fork (leaf 4522433) (leaf 4555201)) (.fork (leaf 4571585) (leaf 4596271)))) (.fork (.fork (.fork (leaf 124807791796355) (leaf 124808194449539)) (.fork (leaf 124808731320451) (leaf 117111747322053))) (.fork (.fork (leaf 125907840344261) (leaf 112713432342661)) (.fork (leaf 117111747289221) (leaf 1119166712108022117865006071876))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 66] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 66] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 114912724066501) (leaf 121510330736837)) (.fork (leaf 4424133) (leaf 4473285))) (.fork (.fork (leaf 4587973) (leaf 127008023109831)) (.fork (leaf 128106595131529) (leaf 1129071441495734758279226654792)))) (.fork (.fork (.fork (leaf 136904835801289) (leaf 4473289)) (.fork (leaf 1134023806189564056888371396682) (leaf 4407755))) (.fork (.fork (leaf 4440523) (leaf 4489675)) (.fork (leaf 4587979) (leaf 1138976170883411369896294056012))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [103, 107, 115] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [98, 116, 68] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide))⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1138976170883397857448144502860) (.fork (leaf 1138976170883411369896696709196) (leaf 1138976170440675999679115264076))) (.fork (.fork (leaf 4440525) (leaf 4506061)) (.fork (leaf 4587981) (leaf 132507191877839)))) (.fork (.fork (.fork (leaf 132505178595533) (leaf 114912858316945)) (.fork (leaf 132505178595473) (leaf 132505178579145))) (.fork (.fork (leaf 114912724066449) (leaf 132505178579089)) (.fork (leaf 132505178546321) (leaf 120410953392339))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 119, 120] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 105 [106, 107, 109] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 133605092925651) (leaf 1153833264669796396540917596242)) (.fork (leaf 4407763) (leaf 1158785629363652716748094996564))) (.fork (.fork (leaf 1158785629216065251710269030484) (leaf 1158785629363652716749034520660)) (.fork (leaf 136905641107669) (leaf 4473301)))) (.fork (.fork (.fork (leaf 1163737994057491022556762914902) (leaf 1163737993836125587323841855574)) (.fork (leaf 1163737994057491022557568221270) (leaf 136905775325399))) (.fork (.fork (leaf 4407767) (leaf 136903762043093)) (.fork (leaf 136903762043081) (leaf 136903762026697))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 105 [106, 107, 121] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 105 [106, 109, 97, 121, 73, 41] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 122, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99, 123, 75, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 123, 75, 43] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 121510733373595) (.fork (leaf 138003542139035) (leaf 122610245066907))) (.fork (.fork (leaf 138003407790235) (leaf 139103053766861)) (.fork (leaf 139103053717709) (leaf 139103053652125)))) (.fork (.fork (.fork (leaf 1183547452611514839355532492894) (leaf 4407775)) (.fork (leaf 4563499) (leaf 1193447346517305449837751713954))) (.fork (.fork (leaf 4407779) (leaf 4473315)) (.fork (leaf 4506083) (leaf 4588003))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 101, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [111, 105, 77] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 102, 126] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 103, 127, 79, 47] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 131407277777123) (leaf 136905372803303)) (.fork (leaf 136905372803301) (leaf 136905372803273))) (.fork (.fork (leaf 136905372803241) (leaf 141303956250857)) (.fork (leaf 138004750229731) (leaf 131407411962059)))) (.fork (.fork (.fork (leaf 138004481728715) (leaf 138004481728683)) (.fork (leaf 132507057873069) (leaf 132507057823917))) (.fork (.fork (leaf 139104396091565) (leaf 132507057627309)) (.fork (leaf 139104127393965) (leaf 132507192090799))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [116, 120, 124, 128] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 101] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 87] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 132507192058031) (leaf 132507191861423)) (.fork (leaf 1223161534422098876556561989742) (leaf 4456943))) (.fork (.fork (leaf 132507192074449) (leaf 1228113899115946189564484649072)) (.fork (leaf 1228113899115955196763739390064) (leaf 1228113899115955198962762645616)))) (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 1228113899115955198964373258352)) (.fork (leaf 1228113899115955198964373520496) (leaf 4424177))) (.fork (.fork (leaf 4456945) (leaf 4489713)) (.fork (leaf 4506097) (leaf 4530727))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 119 [117, 115, 127, 103, 87, 55] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 1 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 104] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4555249) (leaf 4588017)) (.fork (leaf 134706483716307) (leaf 138005018599603))) (.fork (.fork (leaf 139104933028083) (leaf 139104933028069)) (.fork (leaf 139104933028053) (leaf 139104933028021)))) (.fork (.fork (.fork (leaf 136905641074869) (leaf 136905775538359)) (.fork (leaf 136905775440055) (leaf 136905775308983))) (.fork (.fork (leaf 136905775554745) (leaf 136905775456441)) (.fork (leaf 141303956283609) (leaf 136905641238713))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 113, 105] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 114] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 91] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 92] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 124 [123, 116, 92] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 108] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 124 [122, 116, 92] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 136905641107641) (.fork (leaf 136904835801273) (leaf 1247920940039696207939779362936))) (.fork (.fork (leaf 1247920940039705215139034103928) (leaf 1247918824308831417896466317432)) (.fork (leaf 1247920940039705221736103870584) (leaf 1247920940039705221737177612408)))) (.fork (.fork (.fork (leaf 1247920940039705221737177874552) (leaf 4456953)) (.fork (leaf 4473337) (leaf 4497955))) (.fork (.fork (leaf 139105067229307) (leaf 139105067163771)) (.fork (leaf 139105067032699) (leaf 139105066770555))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [122, 108, 92] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [116, 108, 92] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1257824460501553204927940493436) (leaf 4440573)) (.fork (leaf 4465183) (leaf 4489725))) (.fork (.fork (leaf 4522493) (leaf 4432411)) (.fork (leaf 141304224751857) (leaf 141304224751809)))) (.fork (.fork (.fork (leaf 141304224686273) (leaf 141303956250817)) (.fork (leaf 1089541) (leaf 1105927))) (.fork (.fork (leaf 1122313) (leaf 1155085)) (.fork (leaf 1171471) (leaf 1220629))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide))⟩,⟨(Wedge.Fifth.gone h fit 1 (by decide)),(Wedge.Fifth.gone h fit 2 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 3 (by decide)),(Wedge.Fifth.gone h fit 5 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 6 (by decide)),(Wedge.Fifth.gone h fit 9 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1237015) (leaf 1286173)) (.fork (leaf 1351717) (leaf 1368103))) (.fork (.fork (leaf 1384489) (leaf 1400875)) (.fork (leaf 1450033) (leaf 1515577)))) (.fork (.fork (.fork (leaf 1548349) (leaf 1564735)) (.fork (leaf 1581121) (leaf 1613893))) (.fork (.fork (leaf 1630279) (leaf 1646665)) (.fork (leaf 1663051) (leaf 1695823))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 10 (by decide)),(Wedge.Fifth.gone h fit 13 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 17 (by decide)),(Wedge.Fifth.gone h fit 18 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 19 (by decide)),(Wedge.Fifth.gone h fit 20 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 23 (by decide)),(Wedge.Fifth.gone h fit 27 (by decide))⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 29 (by decide)),(Wedge.Fifth.gone h fit 30 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 31 (by decide)),(Wedge.Fifth.gone h fit 33 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 34 (by decide)),(Wedge.Fifth.gone h fit 35 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 36 (by decide)),(Wedge.Fifth.gone h fit 38 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1712209) (leaf 1728595)) (.fork (leaf 1777753) (leaf 1794139))) (.fork (.fork (leaf 1810525) (leaf 1826911)) (.fork (leaf 1908841) (leaf 1957999)))) (.fork (.fork (.fork (leaf 2007157) (leaf 2023543)) (.fork (leaf 2105473) (leaf 99515533533201))) (.fork (.fork (leaf 117107719839761) (leaf 137998441078801)) (.fork (leaf 138000722780211) (leaf 138000856997941))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 39 (by decide)),(Wedge.Fifth.gone h fit 40 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 43 (by decide)),(Wedge.Fifth.gone h fit 44 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 45 (by decide)),(Wedge.Fifth.gone h fit 46 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 51 (by decide)),(Wedge.Fifth.gone h fit 54 (by decide))⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 57 (by decide)),(Wedge.Fifth.gone h fit 58 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 63 (by decide)),(uniqueC h sub rfl (by decide) 7 25 (by decide))⟩⟩,⟨⟨(uniqueC h sub rfl (by decide) 7 41 (by decide)),(uniqueC h sub rfl (by decide) 7 60 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 24 60 (by decide)),(uniqueC h sub rfl (by decide) 25 60 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 138000991215671) (.fork (leaf 9663807499) (leaf 9664815120))) (.fork (.fork (leaf 1204235) (leaf 10200743947)) (.fork (leaf 10201686040) (leaf 12080021515)))) (.fork (.fork (.fork (leaf 12214255627) (leaf 12886040640)) (.fork (leaf 13422362635) (leaf 13422911560))) (.fork (.fork (leaf 13690830859) (leaf 16107044875)) (.fork (leaf 16107266160) (leaf 16912449547))))) :=
  ⟨⟨⟨(uniqueC h sub rfl (by decide) 26 60 (by decide)),⟨(jointC h 4 0 7 0 (by decide)),(jointC h 4 1 7 0 (by decide))⟩⟩,⟨⟨(jointC h 4 0 8 1 (by decide)),(jointC h 4 0 11 0 (by decide))⟩,⟨(jointC h 4 1 11 0 (by decide)),(jointC h 4 0 25 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 4 0 26 0 (by decide)),(jointC h 4 1 31 0 (by decide))⟩,⟨(jointC h 4 0 35 0 (by decide)),(jointC h 4 1 35 0 (by decide))⟩⟩,⟨⟨(jointC h 4 0 37 0 (by decide)),(jointC h 4 0 55 0 (by decide))⟩,⟨(jointC h 4 1 55 0 (by decide)),(jointC h 4 0 61 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 16912572540) (leaf 9866182672)) (.fork (leaf 83572547584016) (leaf 10939924496))) (.fork (.fork (leaf 95667175669776) (leaf 98965710602256)) (.fork (leaf 100065222246416) (leaf 105562780467216)))) (.fork (.fork (.fork (leaf 13087408144) (leaf 109960827043856)) (.fork (leaf 112159850332176) (leaf 116557896908816))) (.fork (.fork (leaf 117657408552976) (leaf 131951059927056)) (.fork (leaf 138548129792016) (leaf 10201751576))))) :=
  ⟨⟨⟨⟨(jointC h 4 1 61 0 (by decide)),(jointC h 7 0 8 1 (by decide))⟩,⟨(jointC h 7 0 11 0 (by decide)),(jointC h 7 0 16 1 (by decide))⟩⟩,⟨⟨(jointC h 7 0 22 0 (by decide)),(jointC h 7 0 25 0 (by decide))⟩,⟨(jointC h 7 0 26 0 (by decide)),(jointC h 7 0 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 7 0 32 1 (by decide)),(jointC h 7 0 35 0 (by decide))⟩,⟨(jointC h 7 0 37 0 (by decide)),(jointC h 7 0 41 0 (by decide))⟩⟩,⟨⟨(jointC h 7 0 42 0 (by decide)),(jointC h 7 0 55 0 (by decide))⟩,⟨(jointC h 7 0 61 0 (by decide)),(jointC h 8 1 11 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1204259) (leaf 11678146606)) (.fork (leaf 12080799796) (leaf 12215017526))) (.fork (.fork (leaf 12886106176) (leaf 1204291)) (.fork (leaf 13422977096) (leaf 13691412556)))) (.fork (.fork (.fork (leaf 14228283476) (leaf 14362501206)) (.fork (leaf 16107331696) (leaf 16912638076))) (.fork (.fork (leaf 10200834072) (leaf 10939990040)) (.fork (leaf 95667712540696) (leaf 98966247473176))))) :=
  ⟨⟨⟨⟨(jointC h 8 1 16 0 (by decide)),(jointC h 8 1 22 0 (by decide))⟩,⟨(jointC h 8 1 25 0 (by decide)),(jointC h 8 1 26 0 (by decide))⟩⟩,⟨⟨(jointC h 8 1 31 0 (by decide)),(jointC h 8 1 32 0 (by decide))⟩,⟨(jointC h 8 1 35 0 (by decide)),(jointC h 8 1 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 8 1 41 0 (by decide)),(jointC h 8 1 42 0 (by decide))⟩,⟨(jointC h 8 1 55 0 (by decide)),(jointC h 8 1 61 0 (by decide))⟩⟩,⟨⟨(jointC h 11 0 16 0 (by decide)),(jointC h 11 0 16 1 (by decide))⟩,⟨(jointC h 11 0 22 0 (by decide)),(jointC h 11 0 25 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 100065759117336) (leaf 105563317338136)) (.fork (leaf 10201096216) (leaf 13087473688))) (.fork (.fork (leaf 109961363914776) (leaf 112160387203096)) (.fork (leaf 116558433779736) (leaf 117657945423896)))) (.fork (.fork (.fork (leaf 131951596797976) (leaf 138548666662936)) (.fork (leaf 11678277678) (leaf 12080021539))) (.fork (.fork (leaf 12214255651) (leaf 12215148598)) (.fork (leaf 12886237248) (leaf 13422362659))))) :=
  ⟨⟨⟨⟨(jointC h 11 0 26 0 (by decide)),(jointC h 11 0 31 0 (by decide))⟩,⟨(jointC h 11 0 32 0 (by decide)),(jointC h 11 0 32 1 (by decide))⟩⟩,⟨⟨(jointC h 11 0 35 0 (by decide)),(jointC h 11 0 37 0 (by decide))⟩,⟨(jointC h 11 0 41 0 (by decide)),(jointC h 11 0 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 11 0 55 0 (by decide)),(jointC h 11 0 61 0 (by decide))⟩,⟨(jointC h 16 1 22 0 (by decide)),(jointC h 16 0 25 0 (by decide))⟩⟩,⟨⟨(jointC h 16 0 26 0 (by decide)),(jointC h 16 1 26 0 (by decide))⟩,⟨(jointC h 16 1 31 0 (by decide)),(jointC h 16 0 35 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 13423108168) (.fork (leaf 13690830883) (leaf 16107044899))) (.fork (.fork (leaf 16107462768) (leaf 16912449571)) (.fork (leaf 16912769148) (leaf 98967723868206)))) (.fork (.fork (.fork (leaf 100067235512366) (leaf 105564793733166)) (.fork (leaf 11677491246) (leaf 109962840309806))) (.fork (.fork (leaf 112161863598126) (leaf 131953073193006)) (.fork (leaf 138550143057966) (leaf 100067638165556))))) :=
  ⟨⟨⟨(jointC h 16 1 35 0 (by decide)),⟨(jointC h 16 0 37 0 (by decide)),(jointC h 16 0 55 0 (by decide))⟩⟩,⟨⟨(jointC h 16 1 55 0 (by decide)),(jointC h 16 0 61 0 (by decide))⟩,⟨(jointC h 16 1 61 0 (by decide)),(jointC h 22 0 25 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 22 0 26 0 (by decide)),(jointC h 22 0 31 0 (by decide))⟩,⟨(jointC h 22 0 32 0 (by decide)),(jointC h 22 0 35 0 (by decide))⟩⟩,⟨⟨(jointC h 22 0 37 0 (by decide)),(jointC h 22 0 55 0 (by decide))⟩,⟨(jointC h 22 0 61 0 (by decide)),(jointC h 25 0 26 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 105565196386356) (leaf 109963242962996)) (.fork (leaf 112162266251316) (leaf 116560312827956))) (.fork (.fork (leaf 131953475846196) (leaf 138550545711156)) (.fork (leaf 105565330604086) (leaf 109963377180726)))) (.fork (.fork (.fork (leaf 112162400469046) (leaf 131953610063926)) (.fork (leaf 138550679928886) (leaf 13087801408))) (.fork (.fork (leaf 109964048269376) (leaf 112163071557696)) (.fork (leaf 116561118134336) (leaf 131954281152576))))) :=
  ⟨⟨⟨⟨(jointC h 25 0 31 0 (by decide)),(jointC h 25 0 35 0 (by decide))⟩,⟨(jointC h 25 0 37 0 (by decide)),(jointC h 25 0 41 0 (by decide))⟩⟩,⟨⟨(jointC h 25 0 55 0 (by decide)),(jointC h 25 0 61 0 (by decide))⟩,⟨(jointC h 26 0 31 0 (by decide)),(jointC h 26 0 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 26 0 37 0 (by decide)),(jointC h 26 0 55 0 (by decide))⟩,⟨(jointC h 26 0 61 0 (by decide)),(jointC h 31 0 32 1 (by decide))⟩⟩,⟨⟨(jointC h 31 0 35 0 (by decide)),(jointC h 31 0 37 0 (by decide))⟩,⟨(jointC h 31 0 41 0 (by decide)),(jointC h 31 0 55 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 138551351017536) (leaf 13422362691)) (.fork (leaf 13423370312) (leaf 13690830915))) (.fork (.fork (leaf 16107044931) (leaf 16912449603)) (.fork (leaf 16913031292) (leaf 112163608428616)))) (.fork (.fork (.fork (leaf 116561655005256) (leaf 117661166649416)) (.fork (leaf 131954818023496) (leaf 138551887888456))) (.fork (.fork (leaf 116561923440716) (leaf 117661435084876)) (.fork (leaf 131955086458956) (leaf 138552156323916))))) :=
  ⟨⟨⟨⟨(jointC h 31 0 61 0 (by decide)),(jointC h 32 0 35 0 (by decide))⟩,⟨(jointC h 32 1 35 0 (by decide)),(jointC h 32 0 37 0 (by decide))⟩⟩,⟨⟨(jointC h 32 0 55 0 (by decide)),(jointC h 32 0 61 0 (by decide))⟩,⟨(jointC h 32 1 61 0 (by decide)),(jointC h 35 0 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 35 0 41 0 (by decide)),(jointC h 35 0 42 0 (by decide))⟩,⟨(jointC h 35 0 55 0 (by decide)),(jointC h 35 0 61 0 (by decide))⟩⟩,⟨⟨(jointC h 37 0 41 0 (by decide)),(jointC h 37 0 42 0 (by decide))⟩,⟨(jointC h 37 0 55 0 (by decide)),(jointC h 37 0 61 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 131955623329876) (leaf 138552693194836)) (.fork (leaf 138552827412566) (leaf 138554572243056))) (.fork (.fork (leaf 2236427) (leaf 2236555)) (.fork (leaf 2301963) (leaf 2302091)))) (.fork (.fork (.fork (leaf 2433035) (leaf 2482187)) (.fork (leaf 2629643) (leaf 2629771))) (.fork (.fork (leaf 2695179) (leaf 2695307)) (.fork (leaf 2891787) (leaf 3285131))))) :=
  ⟨⟨⟨⟨(jointC h 41 0 55 0 (by decide)),(jointC h 41 0 61 0 (by decide))⟩,⟨(jointC h 42 0 61 0 (by decide)),(jointC h 55 0 61 0 (by decide))⟩⟩,⟨⟨(endpointC h 4 0 7 0 (by decide)),(endpointC h 4 1 7 0 (by decide))⟩,⟨(endpointC h 4 0 11 0 (by decide)),(endpointC h 4 1 11 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 4 0 19 0 (by decide)),(endpointC h 4 0 22 0 (by decide))⟩,⟨(endpointC h 4 0 31 0 (by decide)),(endpointC h 4 1 31 0 (by decide))⟩⟩,⟨⟨(endpointC h 4 0 35 0 (by decide)),(endpointC h 4 1 35 0 (by decide))⟩,⟨(endpointC h 4 0 47 0 (by decide)),(endpointC h 4 1 7 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3678219) (.fork (leaf 3678347) (leaf 3776523))) (.fork (.fork (leaf 3776651) (leaf 4071435)) (.fork (leaf 4071563) (leaf 18858770448)))) (.fork (.fork (.fork (leaf 19932512272) (leaf 20737818640)) (.fork (leaf 21543125008) (leaf 22482649104))) (.fork (.fork (leaf 23690608656) (leaf 30133059600)) (.fork (leaf 30938365968) (leaf 33354285072))))) :=
  ⟨⟨⟨(endpointC h 4 0 31 1 (by decide)),⟨(endpointC h 4 1 31 1 (by decide)),(endpointC h 4 0 37 1 (by decide))⟩⟩,⟨⟨(endpointC h 4 1 37 1 (by decide)),(endpointC h 4 0 55 1 (by decide))⟩,⟨(endpointC h 4 1 55 1 (by decide)),(endpointC h 7 0 11 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 7 0 19 0 (by decide)),(endpointC h 7 0 25 0 (by decide))⟩,⟨(endpointC h 7 0 31 0 (by decide)),(endpointC h 7 0 38 0 (by decide))⟩⟩,⟨⟨(endpointC h 7 0 47 0 (by decide)),(endpointC h 7 0 31 1 (by decide))⟩,⟨(endpointC h 7 0 37 1 (by decide)),(endpointC h 7 0 55 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 33891155984) (leaf 34159591440)) (.fork (leaf 2236563) (leaf 2302099))) (.fork (.fork (leaf 2433171) (leaf 2531475)) (.fork (leaf 2547859) (leaf 2629779)))) (.fork (.fork (.fork (leaf 2695315) (leaf 2810003)) (.fork (leaf 2891923) (leaf 3285139))) (.fork (.fork (leaf 3580051) (leaf 3678355)) (.fork (leaf 3842195) (leaf 3858579))))) :=
  ⟨⟨⟨⟨(endpointC h 7 0 59 1 (by decide)),(endpointC h 7 0 61 1 (by decide))⟩,⟨(endpointC h 8 1 7 0 (by decide)),(endpointC h 8 1 11 0 (by decide))⟩⟩,⟨⟨(endpointC h 8 1 19 0 (by decide)),(endpointC h 8 1 25 0 (by decide))⟩,⟨(endpointC h 8 1 26 0 (by decide)),(endpointC h 8 1 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 8 1 35 0 (by decide)),(endpointC h 8 1 42 0 (by decide))⟩,⟨(endpointC h 8 1 47 0 (by decide)),(endpointC h 8 1 7 1 (by decide))⟩⟩,⟨⟨(endpointC h 8 1 25 1 (by decide)),(endpointC h 8 1 31 1 (by decide))⟩,⟨(endpointC h 8 1 41 1 (by decide)),(endpointC h 8 1 42 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4071571) (leaf 4169875)) (.fork (leaf 18321965080) (leaf 19932577816))) (.fork (.fork (leaf 20737884184) (leaf 21543190552)) (.fork (leaf 23690674200) (leaf 26911899672)))) (.fork (.fork (.fork (leaf 29327818776) (leaf 30133125144)) (.fork (leaf 30938431512) (leaf 33354350616))) (.fork (.fork (leaf 33891221528) (leaf 34159656984)) (.fork (leaf 2236451) (leaf 2236579))))) :=
  ⟨⟨⟨⟨(endpointC h 8 1 55 1 (by decide)),(endpointC h 8 1 61 1 (by decide))⟩,⟨(endpointC h 11 0 7 0 (by decide)),(endpointC h 11 0 19 0 (by decide))⟩⟩,⟨⟨(endpointC h 11 0 25 0 (by decide)),(endpointC h 11 0 31 0 (by decide))⟩,⟨(endpointC h 11 0 47 0 (by decide)),(endpointC h 11 0 7 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 11 0 25 1 (by decide)),(endpointC h 11 0 31 1 (by decide))⟩,⟨(endpointC h 11 0 37 1 (by decide)),(endpointC h 11 0 55 1 (by decide))⟩⟩,⟨⟨(endpointC h 11 0 59 1 (by decide)),(endpointC h 11 0 61 1 (by decide))⟩,⟨(endpointC h 16 0 7 0 (by decide)),(endpointC h 16 1 7 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2301987) (leaf 2433059)) (.fork (leaf 2482211) (leaf 2629667))) (.fork (.fork (leaf 2629795) (leaf 2695203)) (.fork (leaf 2695331) (leaf 2891811)))) (.fork (.fork (.fork (leaf 3514531) (leaf 3678243)) (.fork (leaf 3678371) (leaf 3776547))) (.fork (.fork (leaf 4071459) (leaf 4071587)) (.fork (leaf 18322145326) (leaf 19932758062))))) :=
  ⟨⟨⟨⟨(endpointC h 16 0 11 0 (by decide)),(endpointC h 16 0 19 0 (by decide))⟩,⟨(endpointC h 16 0 22 0 (by decide)),(endpointC h 16 0 31 0 (by decide))⟩⟩,⟨⟨(endpointC h 16 1 31 0 (by decide)),(endpointC h 16 0 35 0 (by decide))⟩,⟨(endpointC h 16 1 35 0 (by decide)),(endpointC h 16 0 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 16 1 21 1 (by decide)),(endpointC h 16 0 31 1 (by decide))⟩,⟨(endpointC h 16 1 31 1 (by decide)),(endpointC h 16 0 37 1 (by decide))⟩⟩,⟨⟨(endpointC h 16 0 55 1 (by decide)),(endpointC h 16 1 55 1 (by decide))⟩,⟨(endpointC h 22 0 7 0 (by decide)),(endpointC h 22 0 19 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 21543370798) (.fork (leaf 22080241710) (leaf 26912079918))) (.fork (.fork (leaf 30133305390) (leaf 30938611758)) (.fork (leaf 33354530862) (leaf 18322194484)))) (.fork (.fork (.fork (leaf 18859065396) (leaf 19932807220)) (.fork (leaf 20335460404) (leaf 21543419956))) (.fork (.fork (leaf 22080290868) (leaf 23690903604)) (.fork (leaf 26912129076) (leaf 30133354548))))) :=
  ⟨⟨⟨(endpointC h 22 0 31 0 (by decide)),⟨(endpointC h 22 0 35 0 (by decide)),(endpointC h 22 0 7 1 (by decide))⟩⟩,⟨⟨(endpointC h 22 0 31 1 (by decide)),(endpointC h 22 0 37 1 (by decide))⟩,⟨(endpointC h 22 0 55 1 (by decide)),(endpointC h 25 0 7 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 25 0 11 0 (by decide)),(endpointC h 25 0 19 0 (by decide))⟩,⟨(endpointC h 25 0 22 0 (by decide)),(endpointC h 25 0 31 0 (by decide))⟩⟩,⟨⟨(endpointC h 25 0 35 0 (by decide)),(endpointC h 25 0 47 0 (by decide))⟩,⟨(endpointC h 25 0 7 1 (by decide)),(endpointC h 25 0 31 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 30938660916) (leaf 33354580020)) (.fork (leaf 34159886388) (leaf 18322210870))) (.fork (.fork (leaf 19932823606) (leaf 21543436342)) (.fork (leaf 22080307254) (leaf 26912145462)))) (.fork (.fork (.fork (leaf 30938677302) (leaf 33354596406)) (.fork (leaf 34159902774) (leaf 18322292800))) (.fork (.fork (leaf 19932905536) (leaf 21543518272)) (.fork (leaf 22080389184) (leaf 22483042368))))) :=
  ⟨⟨⟨⟨(endpointC h 25 0 37 1 (by decide)),(endpointC h 25 0 55 1 (by decide))⟩,⟨(endpointC h 25 0 61 1 (by decide)),(endpointC h 26 0 7 0 (by decide))⟩⟩,⟨⟨(endpointC h 26 0 19 0 (by decide)),(endpointC h 26 0 31 0 (by decide))⟩,⟨(endpointC h 26 0 35 0 (by decide)),(endpointC h 26 0 7 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 26 0 37 1 (by decide)),(endpointC h 26 0 55 1 (by decide))⟩,⟨(endpointC h 26 0 61 1 (by decide)),(endpointC h 31 0 7 0 (by decide))⟩⟩,⟨⟨(endpointC h 31 0 19 0 (by decide)),(endpointC h 31 0 31 0 (by decide))⟩,⟨(endpointC h 31 0 35 0 (by decide)),(endpointC h 31 0 38 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 23691001920) (leaf 26912227392)) (.fork (leaf 28791275584) (leaf 29328146496))) (.fork (.fork (leaf 30133452864) (leaf 30938759232)) (.fork (leaf 33354678336) (leaf 34159984704)))) (.fork (.fork (.fork (leaf 2236483) (leaf 2236611)) (.fork (leaf 2302019) (leaf 2433091))) (.fork (.fork (leaf 2433219) (leaf 2482243)) (.fork (leaf 2629699) (leaf 2629827))))) :=
  ⟨⟨⟨⟨(endpointC h 31 0 47 0 (by decide)),(endpointC h 31 0 7 1 (by decide))⟩,⟨(endpointC h 31 0 21 1 (by decide)),(endpointC h 31 0 25 1 (by decide))⟩⟩,⟨⟨(endpointC h 31 0 31 1 (by decide)),(endpointC h 31 0 37 1 (by decide))⟩,⟨(endpointC h 31 0 55 1 (by decide)),(endpointC h 31 0 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 32 0 7 0 (by decide)),(endpointC h 32 1 7 0 (by decide))⟩,⟨(endpointC h 32 0 11 0 (by decide)),(endpointC h 32 0 19 0 (by decide))⟩⟩,⟨⟨(endpointC h 32 1 19 0 (by decide)),(endpointC h 32 0 22 0 (by decide))⟩,⟨(endpointC h 32 0 31 0 (by decide)),(endpointC h 32 1 31 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2695235) (leaf 2695363)) (.fork (leaf 2744387) (leaf 2891843))) (.fork (.fork (leaf 3285059) (leaf 3678275)) (.fork (leaf 3678403) (leaf 3776579)))) (.fork (.fork (.fork (leaf 3776707) (leaf 4071491)) (.fork (leaf 4071619) (leaf 18322358344))) (.fork (.fork (leaf 18859229256) (leaf 19932971080)) (.fork (leaf 21543583816) (leaf 22080454728))))) :=
  ⟨⟨⟨⟨(endpointC h 32 0 35 0 (by decide)),(endpointC h 32 1 35 0 (by decide))⟩,⟨(endpointC h 32 0 38 0 (by decide)),(endpointC h 32 0 47 0 (by decide))⟩⟩,⟨⟨(endpointC h 32 0 7 1 (by decide)),(endpointC h 32 0 31 1 (by decide))⟩,⟨(endpointC h 32 1 31 1 (by decide)),(endpointC h 32 0 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 32 1 37 1 (by decide)),(endpointC h 32 0 55 1 (by decide))⟩,⟨(endpointC h 32 1 55 1 (by decide)),(endpointC h 35 0 7 0 (by decide))⟩⟩,⟨⟨(endpointC h 35 0 11 0 (by decide)),(endpointC h 35 0 19 0 (by decide))⟩,⟨(endpointC h 35 0 31 0 (by decide)),(endpointC h 35 0 35 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 23691067464) (.fork (leaf 26912292936) (leaf 30133518408))) (.fork (.fork (leaf 30938824776) (leaf 33354743880)) (.fork (leaf 33891614792) (leaf 34160050248)))) (.fork (.fork (.fork (leaf 18322391116) (leaf 18859262028)) (.fork (leaf 19933003852) (leaf 21543616588))) (.fork (.fork (leaf 22080487500) (leaf 23020011596)) (.fork (leaf 23691100236) (leaf 30133551180))))) :=
  ⟨⟨⟨(endpointC h 35 0 47 0 (by decide)),⟨(endpointC h 35 0 7 1 (by decide)),(endpointC h 35 0 31 1 (by decide))⟩⟩,⟨⟨(endpointC h 35 0 37 1 (by decide)),(endpointC h 35 0 55 1 (by decide))⟩,⟨(endpointC h 35 0 59 1 (by decide)),(endpointC h 35 0 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 37 0 7 0 (by decide)),(endpointC h 37 0 11 0 (by decide))⟩,⟨(endpointC h 37 0 19 0 (by decide)),(endpointC h 37 0 31 0 (by decide))⟩⟩,⟨⟨(endpointC h 37 0 35 0 (by decide)),(endpointC h 37 0 42 0 (by decide))⟩,⟨(endpointC h 37 0 47 0 (by decide)),(endpointC h 37 0 31 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 33354776652) (leaf 33891647564)) (.fork (leaf 34160083020) (leaf 18322456660))) (.fork (.fork (leaf 19933069396) (leaf 20335722580)) (.fork (leaf 21543682132) (leaf 22080553044)))) (.fork (.fork (.fork (leaf 23691165780) (leaf 26912391252)) (.fork (leaf 30133616724) (leaf 30938923092))) (.fork (.fork (leaf 33354842196) (leaf 18322473046)) (.fork (leaf 19933085782) (leaf 21543698518))))) :=
  ⟨⟨⟨⟨(endpointC h 37 0 55 1 (by decide)),(endpointC h 37 0 59 1 (by decide))⟩,⟨(endpointC h 37 0 61 1 (by decide)),(endpointC h 41 0 7 0 (by decide))⟩⟩,⟨⟨(endpointC h 41 0 19 0 (by decide)),(endpointC h 41 0 22 0 (by decide))⟩,⟨(endpointC h 41 0 31 0 (by decide)),(endpointC h 41 0 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 41 0 47 0 (by decide)),(endpointC h 41 0 7 1 (by decide))⟩,⟨(endpointC h 41 0 31 1 (by decide)),(endpointC h 41 0 37 1 (by decide))⟩⟩,⟨⟨(endpointC h 41 0 55 1 (by decide)),(endpointC h 42 0 7 0 (by decide))⟩,⟨(endpointC h 42 0 19 0 (by decide)),(endpointC h 42 0 31 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 22080569430) (leaf 33354858582)) (.fork (leaf 18322686064) (leaf 18859556976))) (.fork (.fork (leaf 19933298800) (leaf 20335951984)) (.fork (leaf 20738605168) (leaf 21543911536)))) (.fork (.fork (.fork (leaf 22080782448) (leaf 22886088816)) (.fork (leaf 23691395184) (leaf 26912620656))) (.fork (.fork (leaf 30133846128) (leaf 30939152496)) (.fork (leaf 33355071600) (leaf 34160377968))))) :=
  ⟨⟨⟨⟨(endpointC h 42 0 35 0 (by decide)),(endpointC h 42 0 55 1 (by decide))⟩,⟨(endpointC h 55 0 7 0 (by decide)),(endpointC h 55 0 11 0 (by decide))⟩⟩,⟨⟨(endpointC h 55 0 19 0 (by decide)),(endpointC h 55 0 22 0 (by decide))⟩,⟨(endpointC h 55 0 25 0 (by decide)),(endpointC h 55 0 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 55 0 35 0 (by decide)),(endpointC h 55 0 41 0 (by decide))⟩,⟨(endpointC h 55 0 47 0 (by decide)),(endpointC h 55 0 7 1 (by decide))⟩⟩,⟨⟨(endpointC h 55 0 31 1 (by decide)),(endpointC h 55 0 37 1 (by decide))⟩,⟨(endpointC h 55 0 55 1 (by decide)),(endpointC h 55 0 61 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 18322784380) (leaf 18859655292)) (.fork (leaf 19933397116) (leaf 20738703484))) (.fork (.fork (leaf 21544009852) (leaf 22080880764)) (.fork (leaf 23691493500) (leaf 26912718972)))) (.fork (.fork (.fork (leaf 28925984892) (leaf 29462855804)) (.fork (leaf 30133944444) (leaf 30670815356))) (.fork (.fork (leaf 30939250812) (leaf 31476121724)) (.fork (leaf 33355169916) (leaf 33892040828))))) :=
  ⟨⟨⟨⟨(endpointC h 61 0 7 0 (by decide)),(endpointC h 61 0 11 0 (by decide))⟩,⟨(endpointC h 61 0 19 0 (by decide)),(endpointC h 61 0 25 0 (by decide))⟩⟩,⟨⟨(endpointC h 61 0 31 0 (by decide)),(endpointC h 61 0 35 0 (by decide))⟩,⟨(endpointC h 61 0 47 0 (by decide)),(endpointC h 61 0 7 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 61 0 22 1 (by decide)),(endpointC h 61 0 26 1 (by decide))⟩,⟨(endpointC h 61 0 31 1 (by decide)),(endpointC h 61 0 35 1 (by decide))⟩⟩,⟨⟨(endpointC h 61 0 37 1 (by decide)),(endpointC h 61 0 41 1 (by decide))⟩,⟨(endpointC h 61 0 55 1 (by decide)),(endpointC h 61 0 59 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 72018481422339) (.fork (leaf 638797008801739530532833755139) (leaf 4210947))) (.fork (.fork (leaf 4243715) (leaf 4276483)) (.fork (leaf 4301323) (leaf 4309251)))) (.fork (.fork (.fork (leaf 4334095) (leaf 4342019)) (.fork (leaf 4366867) (leaf 4374787))) (.fork (.fork (leaf 4399639) (leaf 37934560485379)) (.fork (leaf 643768717489364360317315907589) (leaf 4243717))))) (.fork (.fork (.fork (.fork (leaf 8246941245443) (leaf 12644987756547)) (.fork (leaf 12645390409731) (leaf 21441483431939))) (.fork (.fork (leaf 39033669476355) (leaf 21442020302851)) (.fork (leaf 39034206347267) (leaf 39035280089091)))) (.fork (.fork (.fork (leaf 13745036271623) (leaf 22541129293831)) (.fork (leaf 40133315338247) (leaf 22541666164743))) (.fork (.fork (leaf 40133852209159) (leaf 40134925950983)) (.fork (leaf 13745036271621) (leaf 22541129293829)))))) (.fork (.fork (.fork (.fork (leaf 40133315338245) (.fork (leaf 22541666164741) (leaf 40133852209157))) (.fork (.fork (leaf 40134925950981) (leaf 22541666230281)) (.fork (leaf 40133852274697) (leaf 40134926016521)))) (.fork (.fork (.fork (leaf 40134926082057) (leaf 57729259741193)) (.fork (leaf 14844279480323) (leaf 14844413698051))) (.fork (.fork (leaf 41233498071043) (leaf 24740152582149)) (.fork (leaf 24740957921293) (leaf 17043571204103))))) (.fork (.fork (.fork (.fork (leaf 25839664226311) (leaf 43431850270727)) (.fork (leaf 43432789811215) (leaf 43433863553039))) (.fork (.fork (leaf 43433863536647) (leaf 668530539777937239348428750854)) (.fork (leaf 44535522664463) (leaf 4210959)))) (.fork (.fork (.fork (leaf 4309263) (leaf 79716807745551)) (.fork (leaf 79720028971023) (leaf 79716807745545))) (.fork (.fork (leaf 673482905652448238364382035976) (leaf 673482905652448238364382052360)) (.fork (leaf 673482905652448238364382052364) (leaf 673482905652448230117843501064))))))) (.fork (.fork (.fork (.fork (.fork (leaf 673482905652376172523805573128) (.fork (leaf 673482904471784551806394269704) (leaf 673463561658670717739598970888))) (.fork (.fork (leaf 53331750035473) (leaf 4227345)) (.fork (leaf 4260113) (leaf 4292881)))) (.fork (.fork (.fork (leaf 4309265) (leaf 4342033)) (.fork (leaf 4374801) (leaf 46731190542357))) (.fork (.fork (leaf 29138736029701) (leaf 46730922074117)) (.fork (leaf 46732801155093) (leaf 46732801122309))))) (.fork (.fork (.fork (.fork (leaf 31339638366229) (leaf 48933971894293)) (.fork (leaf 64327134912533) (leaf 30238650343447))) (.fork (.fork (leaf 47830836387863) (leaf 30238247673863)) (.fork (leaf 47830433718279) (leaf 47832447000599)))) (.fork (.fork (.fork (leaf 688339999733990172990103502854) (leaf 31339772583959)) (.fork (leaf 48934106112023) (leaf 4210967))) (.fork (.fork (leaf 4342039) (leaf 48929945346057)) (.fork (leaf 693292364427837485998026162184) (leaf 693292364427837485998026178568)))))) (.fork (.fork (.fork (.fork (.fork (leaf 693292364427837482149534138376) (leaf 693292364427837485998026178580)) (.fork (leaf 693292364427729395758477246472) (leaf 693292363247137775041065943048))) (.fork (.fork (leaf 53332286906393) (leaf 4227353)) (.fork (leaf 4260121) (leaf 4276505)))) (.fork (.fork (.fork (leaf 4325657) (leaf 4342041)) (.fork (leaf 4374809) (leaf 698225385127853240133640929290))) (.fork (.fork (leaf 4210971) (leaf 4243739)) (.fork (leaf 4292891) (leaf 4325659))))) (.fork (.fork (.fork (.fork (leaf 51129237069845) (leaf 18144022454295)) (.fork (leaf 17044242358287) (leaf 35736342749209))) (.fork (.fork (leaf 53328528793625) (leaf 53328528793617)) (.fork (leaf 53330676293663) (leaf 53328528777241)))) (.fork (.fork (.fork (leaf 53328528777233) (leaf 53330676293661)) (.fork (leaf 35736342700049) (leaf 53328528744465))) (.fork (.fork (leaf 53330676293657) (leaf 53330676293649)) (.fork (leaf 70925010083873) (leaf 54428308889603)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 54428443107331) (.fork (leaf 54429248413699) (leaf 29140078370853))) (.fork (.fork (leaf 24741763391493) (leaf 55528357437477)) (.fork (leaf 29140078338053) (leaf 30239724216359)))) (.fork (.fork (.fork (leaf 25841275035655) (leaf 56628003282983)) (.fork (leaf 30239321546759) (leaf 56628540153895))) (.fork (.fork (leaf 727958917284696619459446849542) (leaf 31339772715047)) (.fork (leaf 4210983) (leaf 4260135))))) (.fork (.fork (.fork (.fork (leaf 4358439) (leaf 57728185999399)) (.fork (leaf 57727112241161) (leaf 732911281978543932467369508872))) (.fork (.fork (leaf 732911281978543932467369525256) (leaf 732911281978543928618877485064)) (.fork (leaf 732911281978507899821858521096) (leaf 732911281978543932467369525284)))) (.fork (.fork (.fork (leaf 732911280207620468745741565960) (leaf 4227369)) (.fork (leaf 4276521) (leaf 4309289))) (.fork (.fork (leaf 4358441) (leaf 95111044505643)) (.fork (leaf 95110776053797) (leaf 95110776053773)))))) (.fork (.fork (.fork (.fork (.fork (leaf 95111044505637) (leaf 95111849844781)) (.fork (leaf 95111044505613) (leaf 95111849812005))) (.fork (.fork (leaf 95110776004621) (leaf 95111849811981)) (.fork (leaf 34637770711055) (leaf 96210421866511)))) (.fork (.fork (.fork (leaf 96214716899367) (leaf 747768376060085867642511212558)) (.fork (leaf 747768376060085868192602570766) (leaf 747768376060085868192602603534))) (.fork (.fork (leaf 747768376060022817247728025614) (leaf 747768376060085868192602603558)) (.fork (leaf 747768374289135386171611070478) (leaf 4210991))))) (.fork (.fork (.fork (.fork (leaf 4358447) (leaf 26941189365801)) (.fork (leaf 35737416622125) (leaf 26941189365777))) (.fork (.fork (leaf 35737416605737) (leaf 26941055115281)) (.fork (leaf 35737416605713) (leaf 32439284441139)))) (.fork (.fork (.fork (leaf 63225610018867) (leaf 757673105447744466510940487698)) (.fork (leaf 31339772813363) (leaf 4325683))) (.fork (.fork (leaf 4374835) (leaf 762625470141591779518863147028)) (.fork (leaf 762625470141591777869394378772) (leaf 762625470141573763470884896788))))))) (.fork (.fork (.fork (.fork (.fork (leaf 762625470141591779518863261716) (.fork (leaf 762625470141591779518863261732) (leaf 762625468075538427215415115796))) (.fork (.fork (leaf 4243765) (leaf 4358453)) (.fork (leaf 30239992635415) (leaf 100609542250535)))) (.fork (.fork (.fork (leaf 767577834835439090877182820374) (leaf 767577834835439091427274178582)) (.fork (leaf 767577834835439091427274276886) (leaf 4210999))) (.fork (.fork (leaf 31339772813353) (leaf 31339772813337)) (.fork (leaf 35737953558569) (leaf 35737953558553))))) (.fork (.fork (.fork (.fork (leaf 31339772715033) (leaf 35737953542185)) (.fork (leaf 35737953542169) (leaf 31339638497305))) (.fork (.fork (leaf 35737953443865) (leaf 67623924949019)) (.fork (leaf 35738222026797) (leaf 33539064504365)))) (.fork (.fork (.fork (leaf 35738221977645) (leaf 35738221912093)) (.fork (leaf 33538661785629) (leaf 69823350956091))) (.fork (.fork (leaf 35738356211759) (leaf 69823350956087)) (.fork (leaf 69823350956079) (leaf 69823350956063)))))) (.fork (.fork (.fork (.fork (.fork (leaf 69823216705591) (leaf 69823216672815)) (.fork (leaf 70927023349823) (leaf 792339658304644127970357018656))) (.fork (.fork (leaf 792339658304644129069868646432) (leaf 792339658304644129070137081888)) (.fork (leaf 792339658304644129070137147424) (leaf 792339658304644129070137147440)))) (.fork (.fork (.fork (leaf 792339655980340863884071403552) (leaf 4227393)) (.fork (leaf 4260161) (leaf 4292929))) (.fork (.fork (leaf 4325697) (leaf 4358465)) (.fork (leaf 4399639) (leaf 54430456635395))))) (.fork (.fork (.fork (.fork (leaf 54430590853123) (leaf 54430859288579)) (.fork (leaf 54431396159491) (leaf 55531042054213))) (.fork (.fork (leaf 46734143692805) (leaf 55530236715013)) (.fork (leaf 55531042021381) (leaf 47834058006599)))) (.fork (.fork (.fork (leaf 56630151028807) (leaf 43435608825863)) (.fork (leaf 44535523123271) (leaf 57729259987013))) (.fork (.fork (leaf 44535120437257) (leaf 57730333745221)) (.fork (leaf 812149115899509319876720754696) (leaf 812149115899509319876720771080))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 812149115899509316028228730888) (.fork (leaf 812149115899473287231209766920) (leaf 812149115309177476872504115208))) (.fork (.fork (leaf 4227401) (leaf 4260169)) (.fork (leaf 4276553) (leaf 4309321)))) (.fork (.fork (.fork (leaf 4342089) (leaf 4391241)) (.fork (leaf 817101480593356629586108497930) (leaf 4211019))) (.fork (.fork (leaf 4309323) (leaf 52232104501263)) (.fork (leaf 827006209981051255051862458382) (leaf 827006209981051255601953816590))))) (.fork (.fork (.fork (.fork (leaf 827006209981051255601953849358) (leaf 827006209980988204657079271438)) (.fork (leaf 827006209390692394298373619726) (leaf 827006209981051255601953849414))) (.fork (.fork (leaf 53332689952847) (leaf 69826438225999)) (.fork (leaf 4211023) (leaf 4260175)))) (.fork (.fork (.fork (leaf 4391247) (leaf 53331750412361)) (.fork (leaf 44535523123217) (leaf 53331750412305))) (.fork (.fork (leaf 53331750363153) (leaf 50033618231379)) (.fork (leaf 836910939368709853920291733522) (leaf 4325715)))))) (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557166928214392852) (leaf 841863303177095435342177665044)) (.fork (leaf 53332555800661) (leaf 4342101))) (.fork (.fork (leaf 846815668756404478836625424406) (leaf 846815668756404478836625522710)) (.fork (leaf 53332287348821) (leaf 48934106603545)))) (.fork (.fork (.fork (leaf 53332287348809) (leaf 53332287348761)) (.fork (leaf 48934106505241) (leaf 53332287332425))) (.fork (.fork (leaf 53332287332377) (leaf 48933972287513)) (.fork (leaf 53332287234073) (leaf 52233044189211))))) (.fork (.fork (.fork (.fork (leaf 67626072694811) (leaf 67626072629275)) (.fork (leaf 53332555817045) (leaf 53332555767837))) (.fork (.fork (leaf 861672762837914890463374573596) (leaf 4342109)) (.fork (leaf 69825498701915) (leaf 69825498701911)))) (.fork (.fork (.fork (leaf 69825498701903) (leaf 69825498701855)) (.fork (leaf 69825364418639) (leaf 70927023611999))) (.fork (.fork (leaf 871577492225609515379708264480) (leaf 871577492225609516479219892256)) (.fork (leaf 871577492225609516479488327712) (leaf 871577492225609516479488393248))))))) (.fork (.fork (.fork (.fork (.fork (leaf 871577491081897872010833952800) (.fork (leaf 871577492225609516479488393296) (leaf 4227425))) (.fork (.fork (leaf 4260193) (leaf 4292961)) (.fork (leaf 4325729) (leaf 4342113)))) (.fork (.fork (.fork (leaf 4366867) (leaf 4391265)) (.fork (leaf 876496006111077417330701516834) (leaf 4276579))) (.fork (.fork (leaf 4309347) (leaf 4358499)) (.fork (leaf 4391267) (leaf 57731139264581))))) (.fork (.fork (.fork (.fork (leaf 57731273482279) (leaf 57731273269289)) (.fork (leaf 57731139051561) (leaf 891386950410734484999266664520))) (.fork (.fork (leaf 4358505) (leaf 4391273)) (.fork (leaf 67627146567755) (leaf 69826438094895)))) (.fork (.fork (.fork (leaf 4334095) (leaf 64329148555347)) (.fork (leaf 67627952005219) (leaf 64329148440629))) (.fork (.fork (leaf 921101138278652443468940214356) (leaf 4325749)) (.fork (leaf 69826975031351) (leaf 926053502751125314043747418166)))))) (.fork (.fork (.fork (.fork (.fork (leaf 4211063) (leaf 4301323)) (.fork (leaf 69827243696219) (leaf 69827243696187))) (.fork (.fork (leaf 137997233119347) (leaf 69827243630683)) (.fork (leaf 69827243630651) (leaf 137997233119339)))) (.fork (.fork (.fork (leaf 137997233119323) (leaf 137997233119291)) (.fork (leaf 4268551) (leaf 945862961526514563876414799934))) (.fork (.fork (leaf 4211071) (leaf 4235779)) (.fork (leaf 70927023611969) (leaf 74225961426947))))) (.fork (.fork (.fork (.fork (leaf 955748349207967563039883952259) (leaf 4407683)) (.fork (leaf 4432411) (leaf 4440451))) (.fork (.fork (leaf 4473219) (leaf 4497955)) (.fork (leaf 4538755) (leaf 4571523)))) (.fork (.fork (.fork (leaf 77524764762243) (leaf 81922811273347)) (.fork (leaf 90718904295555) (leaf 108311090339971))) (.fork (.fork (leaf 108311895646339) (leaf 960700713901814876047806603268)) (.fork (leaf 4473221) (leaf 78624276406403)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 92918464454791) (.fork (leaf 110510650499207) (leaf 92918464454789))) (.fork (.fork (leaf 110510650499205) (leaf 970605443289509502063450554376)) (.fork (leaf 970605443289509502063450570760) (leaf 970605443289509498214958530568)))) (.fork (.fork (.fork (leaf 114912455172233) (leaf 4424073)) (.fork (leaf 4456841) (leaf 4473225))) (.fork (.fork (leaf 85221614641283) (leaf 85221748859011)) (.fork (leaf 94018647187587) (leaf 111610833232003))))) (.fork (.fork (.fork (.fork (leaf 95117487743109) (leaf 95118293082253)) (.fork (leaf 112711552868493) (leaf 112711552835717))) (.fork (.fork (leaf 96216999387271) (leaf 113809185431687)) (.fork (leaf 96217938927759) (leaf 113811198713999)))) (.fork (.fork (.fork (leaf 985462537371051437238592258062) (leaf 4456847)) (.fork (leaf 79724190736521) (leaf 97316510965777))) (.fork (.fork (leaf 114908697010193) (leaf 990414902064898750246514917392)) (.fork (leaf 990414902064898750246649135120) (leaf 990414902064898750246649167888)))))) (.fork (.fork (.fork (.fork (.fork (leaf 990414902064831194602836918288) (leaf 990414901474535384244131266576)) (.fork (leaf 990414902064898750246649168008) (leaf 4424081))) (.fork (.fork (leaf 4456849) (leaf 4506001)) (.fork (leaf 4538769) (leaf 4571537)))) (.fork (.fork (.fork (leaf 85222151577731) (leaf 85222285795459)) (.fork (leaf 98416693764227) (leaf 116008879808643))) (.fork (.fork (leaf 117110136283269) (leaf 1000319631452539333066965942292)) (.fork (leaf 1000319630567095617528907464724) (leaf 1000309959160538700495509815316))))) (.fork (.fork (.fork (.fork (leaf 4424085) (leaf 4473237)) (.fork (leaf 1015176725534081272640691126410) (leaf 4407707))) (.fork (.fork (leaf 4489627) (leaf 4522395)) (.fork (leaf 86322065875085) (leaf 1020129090227928585098253926428)))) (.fork (.fork (.fork (leaf 4489629) (leaf 105014032031887)) (.fork (leaf 124805644050563) (leaf 124806046703747))) (.fork (.fork (leaf 99517413499013) (leaf 125906229502117)) (.fork (leaf 100617059360903) (leaf 129204361732267))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1054795642494563965795006758954) (.fork (leaf 4407723) (leaf 4489643))) (.fork (.fork (leaf 95119232770093) (leaf 103915460059181)) (.fork (leaf 130303739125805) (leaf 97318390243373)))) (.fork (.fork (.fork (leaf 103915728511021) (leaf 97318390046765)) (.fork (leaf 130304007577645) (leaf 103915460010029))) (.fork (.fork (leaf 130303739076653) (leaf 103915459813421)) (.fork (leaf 130304812884013) (leaf 130303738880045))))) (.fork (.fork (.fork (.fork (leaf 1059748007188411278803332268172) (leaf 4440493)) (.fork (leaf 131403384971407) (leaf 131404458745999))) (.fork (.fork (leaf 1064700371882249584611865772078) (leaf 1064700371882249584611865968686)) (.fork (leaf 1064685864255900868649226977326) (leaf 4407727)))) (.fork (.fork (.fork (leaf 106114751783085) (leaf 97318524526737)) (.fork (leaf 132503030849709) (leaf 106114751766673))) (.fork (.fork (leaf 132504104607917) (leaf 132503030833297)) (.fork (leaf 101717107974323) (leaf 1079557465668652625654730358836)))))) (.fork (.fork (.fork (.fork (.fork (leaf 1079557465668639113206580805684) (leaf 1079557465521065160616904392756)) (.fork (leaf 1079557465668652625655669882932) (leaf 1079540540559590555808458506292))) (.fork (.fork (leaf 1079557465668652625655670014100) (leaf 136905640845493)) (.fork (leaf 4473269) (leaf 1084509830362490931463398277174)))) (.fork (.fork (.fork (leaf 106115691389111) (leaf 136905775063223)) (.fork (leaf 106115288719541) (leaf 136901614297269))) (.fork (.fork (leaf 136902151184567) (leaf 136902151184565)) (.fork (leaf 141303955857593) (leaf 138001528610971))))) (.fork (.fork (.fork (.fork (leaf 138001260109979) (leaf 138001260044443)) (.fork (leaf 106115557187757) (leaf 106115557138605))) (.fork (.fork (leaf 106115557073053) (leaf 139101174472877)) (.fork (leaf 139100905971885) (leaf 106115691405487)))) (.fork (.fork (.fork (leaf 106115691372719) (leaf 106115691307167)) (.fork (leaf 141300197744829) (leaf 1109271653573446052925511303232))) (.fork (.fork (leaf 1109271653573455060124766044224) (leaf 1109271653573455062323789299776)) (.fork (leaf 1109271653573455062324326170688) (leaf 1109271653573455062324326301760)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4424129) (.fork (leaf 4456897) (leaf 4489665))) (.fork (.fork (leaf 4522433) (leaf 4555201)) (.fork (leaf 4571585) (leaf 4596271)))) (.fork (.fork (.fork (leaf 124807791796355) (leaf 124808194449539)) (.fork (leaf 124808731320451) (leaf 117111747322053))) (.fork (.fork (leaf 125907840344261) (leaf 112713432342661)) (.fork (leaf 117111747289221) (leaf 1119166712108022117865006071876))))) (.fork (.fork (.fork (.fork (leaf 114912724066501) (leaf 121510330736837)) (.fork (leaf 4424133) (leaf 4473285))) (.fork (.fork (leaf 4587973) (leaf 127008023109831)) (.fork (leaf 128106595131529) (leaf 1129071441495734758279226654792)))) (.fork (.fork (.fork (leaf 136904835801289) (leaf 4473289)) (.fork (leaf 1134023806189564056888371396682) (leaf 4407755))) (.fork (.fork (leaf 4440523) (leaf 4489675)) (.fork (leaf 4587979) (leaf 1138976170883411369896294056012)))))) (.fork (.fork (.fork (.fork (leaf 1138976170883397857448144502860) (.fork (leaf 1138976170883411369896696709196) (leaf 1138976170440675999679115264076))) (.fork (.fork (leaf 4440525) (leaf 4506061)) (.fork (leaf 4587981) (leaf 132507191877839)))) (.fork (.fork (.fork (leaf 132505178595533) (leaf 114912858316945)) (.fork (leaf 132505178595473) (leaf 132505178579145))) (.fork (.fork (leaf 114912724066449) (leaf 132505178579089)) (.fork (leaf 132505178546321) (leaf 120410953392339))))) (.fork (.fork (.fork (.fork (leaf 133605092925651) (leaf 1153833264669796396540917596242)) (.fork (leaf 4407763) (leaf 1158785629363652716748094996564))) (.fork (.fork (leaf 1158785629216065251710269030484) (leaf 1158785629363652716749034520660)) (.fork (leaf 136905641107669) (leaf 4473301)))) (.fork (.fork (.fork (leaf 1163737994057491022556762914902) (leaf 1163737993836125587323841855574)) (.fork (leaf 1163737994057491022557568221270) (leaf 136905775325399))) (.fork (.fork (leaf 4407767) (leaf 136903762043093)) (.fork (leaf 136903762043081) (leaf 136903762026697))))))) (.fork (.fork (.fork (.fork (.fork (leaf 121510733373595) (.fork (leaf 138003542139035) (leaf 122610245066907))) (.fork (.fork (leaf 138003407790235) (leaf 139103053766861)) (.fork (leaf 139103053717709) (leaf 139103053652125)))) (.fork (.fork (.fork (leaf 1183547452611514839355532492894) (leaf 4407775)) (.fork (leaf 4563499) (leaf 1193447346517305449837751713954))) (.fork (.fork (leaf 4407779) (leaf 4473315)) (.fork (leaf 4506083) (leaf 4588003))))) (.fork (.fork (.fork (.fork (leaf 131407277777123) (leaf 136905372803303)) (.fork (leaf 136905372803301) (leaf 136905372803273))) (.fork (.fork (leaf 136905372803241) (leaf 141303956250857)) (.fork (leaf 138004750229731) (leaf 131407411962059)))) (.fork (.fork (.fork (leaf 138004481728715) (leaf 138004481728683)) (.fork (leaf 132507057873069) (leaf 132507057823917))) (.fork (.fork (leaf 139104396091565) (leaf 132507057627309)) (.fork (leaf 139104127393965) (leaf 132507192090799)))))) (.fork (.fork (.fork (.fork (.fork (leaf 132507192058031) (leaf 132507191861423)) (.fork (leaf 1223161534422098876556561989742) (leaf 4456943))) (.fork (.fork (leaf 132507192074449) (leaf 1228113899115946189564484649072)) (.fork (leaf 1228113899115955196763739390064) (leaf 1228113899115955198962762645616)))) (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 1228113899115955198964373258352)) (.fork (leaf 1228113899115955198964373520496) (leaf 4424177))) (.fork (.fork (leaf 4456945) (leaf 4489713)) (.fork (leaf 4506097) (leaf 4530727))))) (.fork (.fork (.fork (.fork (leaf 4555249) (leaf 4588017)) (.fork (leaf 134706483716307) (leaf 138005018599603))) (.fork (.fork (leaf 139104933028083) (leaf 139104933028069)) (.fork (leaf 139104933028053) (leaf 139104933028021)))) (.fork (.fork (.fork (leaf 136905641074869) (leaf 136905775538359)) (.fork (leaf 136905775440055) (leaf 136905775308983))) (.fork (.fork (leaf 136905775554745) (leaf 136905775456441)) (.fork (leaf 141303956283609) (leaf 136905641238713)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136905641107641) (.fork (leaf 136904835801273) (leaf 1247920940039696207939779362936))) (.fork (.fork (leaf 1247920940039705215139034103928) (leaf 1247918824308831417896466317432)) (.fork (leaf 1247920940039705221736103870584) (leaf 1247920940039705221737177612408)))) (.fork (.fork (.fork (leaf 1247920940039705221737177874552) (leaf 4456953)) (.fork (leaf 4473337) (leaf 4497955))) (.fork (.fork (leaf 139105067229307) (leaf 139105067163771)) (.fork (leaf 139105067032699) (leaf 139105066770555))))) (.fork (.fork (.fork (.fork (leaf 1257824460501553204927940493436) (leaf 4440573)) (.fork (leaf 4465183) (leaf 4489725))) (.fork (.fork (leaf 4522493) (leaf 4432411)) (.fork (leaf 141304224751857) (leaf 141304224751809)))) (.fork (.fork (.fork (leaf 141304224686273) (leaf 141303956250817)) (.fork (leaf 1089541) (leaf 1105927))) (.fork (.fork (leaf 1122313) (leaf 1155085)) (.fork (leaf 1171471) (leaf 1220629)))))) (.fork (.fork (.fork (.fork (.fork (leaf 1237015) (leaf 1286173)) (.fork (leaf 1351717) (leaf 1368103))) (.fork (.fork (leaf 1384489) (leaf 1400875)) (.fork (leaf 1450033) (leaf 1515577)))) (.fork (.fork (.fork (leaf 1548349) (leaf 1564735)) (.fork (leaf 1581121) (leaf 1613893))) (.fork (.fork (leaf 1630279) (leaf 1646665)) (.fork (leaf 1663051) (leaf 1695823))))) (.fork (.fork (.fork (.fork (leaf 1712209) (leaf 1728595)) (.fork (leaf 1777753) (leaf 1794139))) (.fork (.fork (leaf 1810525) (leaf 1826911)) (.fork (leaf 1908841) (leaf 1957999)))) (.fork (.fork (.fork (leaf 2007157) (leaf 2023543)) (.fork (leaf 2105473) (leaf 99515533533201))) (.fork (.fork (leaf 117107719839761) (leaf 137998441078801)) (.fork (leaf 138000722780211) (leaf 138000856997941))))))) (.fork (.fork (.fork (.fork (.fork (leaf 138000991215671) (.fork (leaf 9663807499) (leaf 9664815120))) (.fork (.fork (leaf 1204235) (leaf 10200743947)) (.fork (leaf 10201686040) (leaf 12080021515)))) (.fork (.fork (.fork (leaf 12214255627) (leaf 12886040640)) (.fork (leaf 13422362635) (leaf 13422911560))) (.fork (.fork (leaf 13690830859) (leaf 16107044875)) (.fork (leaf 16107266160) (leaf 16912449547))))) (.fork (.fork (.fork (.fork (leaf 16912572540) (leaf 9866182672)) (.fork (leaf 83572547584016) (leaf 10939924496))) (.fork (.fork (leaf 95667175669776) (leaf 98965710602256)) (.fork (leaf 100065222246416) (leaf 105562780467216)))) (.fork (.fork (.fork (leaf 13087408144) (leaf 109960827043856)) (.fork (leaf 112159850332176) (leaf 116557896908816))) (.fork (.fork (leaf 117657408552976) (leaf 131951059927056)) (.fork (leaf 138548129792016) (leaf 10201751576)))))) (.fork (.fork (.fork (.fork (.fork (leaf 1204259) (leaf 11678146606)) (.fork (leaf 12080799796) (leaf 12215017526))) (.fork (.fork (leaf 12886106176) (leaf 1204291)) (.fork (leaf 13422977096) (leaf 13691412556)))) (.fork (.fork (.fork (leaf 14228283476) (leaf 14362501206)) (.fork (leaf 16107331696) (leaf 16912638076))) (.fork (.fork (leaf 10200834072) (leaf 10939990040)) (.fork (leaf 95667712540696) (leaf 98966247473176))))) (.fork (.fork (.fork (.fork (leaf 100065759117336) (leaf 105563317338136)) (.fork (leaf 10201096216) (leaf 13087473688))) (.fork (.fork (leaf 109961363914776) (leaf 112160387203096)) (.fork (leaf 116558433779736) (leaf 117657945423896)))) (.fork (.fork (.fork (leaf 131951596797976) (leaf 138548666662936)) (.fork (leaf 11678277678) (leaf 12080021539))) (.fork (.fork (leaf 12214255651) (leaf 12215148598)) (.fork (leaf 12886237248) (leaf 13422362659))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13423108168) (.fork (leaf 13690830883) (leaf 16107044899))) (.fork (.fork (leaf 16107462768) (leaf 16912449571)) (.fork (leaf 16912769148) (leaf 98967723868206)))) (.fork (.fork (.fork (leaf 100067235512366) (leaf 105564793733166)) (.fork (leaf 11677491246) (leaf 109962840309806))) (.fork (.fork (leaf 112161863598126) (leaf 131953073193006)) (.fork (leaf 138550143057966) (leaf 100067638165556))))) (.fork (.fork (.fork (.fork (leaf 105565196386356) (leaf 109963242962996)) (.fork (leaf 112162266251316) (leaf 116560312827956))) (.fork (.fork (leaf 131953475846196) (leaf 138550545711156)) (.fork (leaf 105565330604086) (leaf 109963377180726)))) (.fork (.fork (.fork (leaf 112162400469046) (leaf 131953610063926)) (.fork (leaf 138550679928886) (leaf 13087801408))) (.fork (.fork (leaf 109964048269376) (leaf 112163071557696)) (.fork (leaf 116561118134336) (leaf 131954281152576)))))) (.fork (.fork (.fork (.fork (.fork (leaf 138551351017536) (leaf 13422362691)) (.fork (leaf 13423370312) (leaf 13690830915))) (.fork (.fork (leaf 16107044931) (leaf 16912449603)) (.fork (leaf 16913031292) (leaf 112163608428616)))) (.fork (.fork (.fork (leaf 116561655005256) (leaf 117661166649416)) (.fork (leaf 131954818023496) (leaf 138551887888456))) (.fork (.fork (leaf 116561923440716) (leaf 117661435084876)) (.fork (leaf 131955086458956) (leaf 138552156323916))))) (.fork (.fork (.fork (.fork (leaf 131955623329876) (leaf 138552693194836)) (.fork (leaf 138552827412566) (leaf 138554572243056))) (.fork (.fork (leaf 2236427) (leaf 2236555)) (.fork (leaf 2301963) (leaf 2302091)))) (.fork (.fork (.fork (leaf 2433035) (leaf 2482187)) (.fork (leaf 2629643) (leaf 2629771))) (.fork (.fork (leaf 2695179) (leaf 2695307)) (.fork (leaf 2891787) (leaf 3285131))))))) (.fork (.fork (.fork (.fork (.fork (leaf 3678219) (.fork (leaf 3678347) (leaf 3776523))) (.fork (.fork (leaf 3776651) (leaf 4071435)) (.fork (leaf 4071563) (leaf 18858770448)))) (.fork (.fork (.fork (leaf 19932512272) (leaf 20737818640)) (.fork (leaf 21543125008) (leaf 22482649104))) (.fork (.fork (leaf 23690608656) (leaf 30133059600)) (.fork (leaf 30938365968) (leaf 33354285072))))) (.fork (.fork (.fork (.fork (leaf 33891155984) (leaf 34159591440)) (.fork (leaf 2236563) (leaf 2302099))) (.fork (.fork (leaf 2433171) (leaf 2531475)) (.fork (leaf 2547859) (leaf 2629779)))) (.fork (.fork (.fork (leaf 2695315) (leaf 2810003)) (.fork (leaf 2891923) (leaf 3285139))) (.fork (.fork (leaf 3580051) (leaf 3678355)) (.fork (leaf 3842195) (leaf 3858579)))))) (.fork (.fork (.fork (.fork (.fork (leaf 4071571) (leaf 4169875)) (.fork (leaf 18321965080) (leaf 19932577816))) (.fork (.fork (leaf 20737884184) (leaf 21543190552)) (.fork (leaf 23690674200) (leaf 26911899672)))) (.fork (.fork (.fork (leaf 29327818776) (leaf 30133125144)) (.fork (leaf 30938431512) (leaf 33354350616))) (.fork (.fork (leaf 33891221528) (leaf 34159656984)) (.fork (leaf 2236451) (leaf 2236579))))) (.fork (.fork (.fork (.fork (leaf 2301987) (leaf 2433059)) (.fork (leaf 2482211) (leaf 2629667))) (.fork (.fork (leaf 2629795) (leaf 2695203)) (.fork (leaf 2695331) (leaf 2891811)))) (.fork (.fork (.fork (leaf 3514531) (leaf 3678243)) (.fork (leaf 3678371) (leaf 3776547))) (.fork (.fork (leaf 4071459) (leaf 4071587)) (.fork (leaf 18322145326) (leaf 19932758062)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 21543370798) (.fork (leaf 22080241710) (leaf 26912079918))) (.fork (.fork (leaf 30133305390) (leaf 30938611758)) (.fork (leaf 33354530862) (leaf 18322194484)))) (.fork (.fork (.fork (leaf 18859065396) (leaf 19932807220)) (.fork (leaf 20335460404) (leaf 21543419956))) (.fork (.fork (leaf 22080290868) (leaf 23690903604)) (.fork (leaf 26912129076) (leaf 30133354548))))) (.fork (.fork (.fork (.fork (leaf 30938660916) (leaf 33354580020)) (.fork (leaf 34159886388) (leaf 18322210870))) (.fork (.fork (leaf 19932823606) (leaf 21543436342)) (.fork (leaf 22080307254) (leaf 26912145462)))) (.fork (.fork (.fork (leaf 30938677302) (leaf 33354596406)) (.fork (leaf 34159902774) (leaf 18322292800))) (.fork (.fork (leaf 19932905536) (leaf 21543518272)) (.fork (leaf 22080389184) (leaf 22483042368)))))) (.fork (.fork (.fork (.fork (.fork (leaf 23691001920) (leaf 26912227392)) (.fork (leaf 28791275584) (leaf 29328146496))) (.fork (.fork (leaf 30133452864) (leaf 30938759232)) (.fork (leaf 33354678336) (leaf 34159984704)))) (.fork (.fork (.fork (leaf 2236483) (leaf 2236611)) (.fork (leaf 2302019) (leaf 2433091))) (.fork (.fork (leaf 2433219) (leaf 2482243)) (.fork (leaf 2629699) (leaf 2629827))))) (.fork (.fork (.fork (.fork (leaf 2695235) (leaf 2695363)) (.fork (leaf 2744387) (leaf 2891843))) (.fork (.fork (leaf 3285059) (leaf 3678275)) (.fork (leaf 3678403) (leaf 3776579)))) (.fork (.fork (.fork (leaf 3776707) (leaf 4071491)) (.fork (leaf 4071619) (leaf 18322358344))) (.fork (.fork (leaf 18859229256) (leaf 19932971080)) (.fork (leaf 21543583816) (leaf 22080454728))))))) (.fork (.fork (.fork (.fork (.fork (leaf 23691067464) (.fork (leaf 26912292936) (leaf 30133518408))) (.fork (.fork (leaf 30938824776) (leaf 33354743880)) (.fork (leaf 33891614792) (leaf 34160050248)))) (.fork (.fork (.fork (leaf 18322391116) (leaf 18859262028)) (.fork (leaf 19933003852) (leaf 21543616588))) (.fork (.fork (leaf 22080487500) (leaf 23020011596)) (.fork (leaf 23691100236) (leaf 30133551180))))) (.fork (.fork (.fork (.fork (leaf 33354776652) (leaf 33891647564)) (.fork (leaf 34160083020) (leaf 18322456660))) (.fork (.fork (leaf 19933069396) (leaf 20335722580)) (.fork (leaf 21543682132) (leaf 22080553044)))) (.fork (.fork (.fork (leaf 23691165780) (leaf 26912391252)) (.fork (leaf 30133616724) (leaf 30938923092))) (.fork (.fork (leaf 33354842196) (leaf 18322473046)) (.fork (leaf 19933085782) (leaf 21543698518)))))) (.fork (.fork (.fork (.fork (.fork (leaf 22080569430) (leaf 33354858582)) (.fork (leaf 18322686064) (leaf 18859556976))) (.fork (.fork (leaf 19933298800) (leaf 20335951984)) (.fork (leaf 20738605168) (leaf 21543911536)))) (.fork (.fork (.fork (leaf 22080782448) (leaf 22886088816)) (.fork (leaf 23691395184) (leaf 26912620656))) (.fork (.fork (leaf 30133846128) (leaf 30939152496)) (.fork (leaf 33355071600) (leaf 34160377968))))) (.fork (.fork (.fork (.fork (leaf 18322784380) (leaf 18859655292)) (.fork (leaf 19933397116) (leaf 20738703484))) (.fork (.fork (leaf 21544009852) (leaf 22080880764)) (.fork (leaf 23691493500) (leaf 26912718972)))) (.fork (.fork (.fork (leaf 28925984892) (leaf 29462855804)) (.fork (leaf 30133944444) (leaf 30670815356))) (.fork (.fork (leaf 30939250812) (leaf 31476121724)) (.fork (leaf 33355169916) (leaf 33892040828)))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h sub fit,bLLLLLR h sub fit⟩,⟨bLLLLRL h sub fit,bLLLLRR h sub fit⟩⟩,⟨⟨bLLLRLL h sub fit,bLLLRLR h sub fit⟩,⟨bLLLRRL h sub fit,bLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h sub fit,bLLRLLR h sub fit⟩,⟨bLLRLRL h sub fit,bLLRLRR h sub fit⟩⟩,⟨⟨bLLRRLL h sub fit,bLLRRLR h sub fit⟩,⟨bLLRRRL h sub fit,bLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h sub fit,bLRLLLR h sub fit⟩,⟨bLRLLRL h sub fit,bLRLLRR h sub fit⟩⟩,⟨⟨bLRLRLL h sub fit,bLRLRLR h sub fit⟩,⟨bLRLRRL h sub fit,bLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h sub fit,bLRRLLR h sub fit⟩,⟨bLRRLRL h sub fit,bLRRLRR h sub fit⟩⟩,⟨⟨bLRRRLL h sub fit,bLRRRLR h sub fit⟩,⟨bLRRRRL h sub fit,bLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h sub fit,bRLLLLR h sub fit⟩,⟨bRLLLRL h sub fit,bRLLLRR h sub fit⟩⟩,⟨⟨bRLLRLL h sub fit,bRLLRLR h sub fit⟩,⟨bRLLRRL h sub fit,bRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h sub fit,bRLRLLR h sub fit⟩,⟨bRLRLRL h sub fit,bRLRLRR h sub fit⟩⟩,⟨⟨bRLRRLL h sub fit,bRLRRLR h sub fit⟩,⟨bRLRRRL h sub fit,bRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h sub fit,bRRLLLR h sub fit⟩,⟨bRRLLRL h sub fit,bRRLLRR h sub fit⟩⟩,⟨⟨bRRLRLL h sub fit,bRRLRLR h sub fit⟩,⟨bRRLRRL h sub fit,bRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h sub fit,bRRRLLR h sub fit⟩,⟨bRRRLRL h sub fit,bRRRLRR h sub fit⟩⟩,⟨⟨bRRRRLL h sub fit,bRRRRLR h sub fit⟩,⟨bRRRRRL h sub fit,bRRRRRR h sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [43893531317140859200334999466348545,20771693305280312827445610525757459,200727545178449032575217684647669960726,186104251986539797038821883895200616472,22717804197570936019325552790081562,42512821916204311943080085215842335,180786690887057399296261375476134842401,4536095224758256227553485590562,32886730854116157514563312765433374896712696565798,36348583891762914624401709066096681,25151990491887668129870123727786027,329669314529127012267222960764056244268,334986226631124635566015799560618381357,2177945403340812686520137377560824216293422,22717804196366732980586534314741810,20771485298707993333381199440646201,204715716399240931661029344854877540411,43567269502090665129625028923592766,20771653696034759424101890259423433,37930991825226651144398,196739373710084838569004015051107209423,180786691055417244786286724495748370641,3169205089899514502266808701138,334986226631124635566015735788138664147,145237709012,143085244629,110339657943,337644439194149424428049649083057311962,41216362200273177183272971102195933,24989711405599679413259709092335840,147387617505,258732558926366215664046306,149531234531,146314006756,139865002213,3347527697054309484932488564966,129667797224,142011240681,15578396065443909484708332898619627,310730685032267724477960429,26854801702185222375792807223038191,232140323415797669238149361,233962301564917945434128989302559871218,37930991825220477128948,212692057929625910616795628322530791676,329668097554835392535778668967513035005,233962301564954213651349200758264303870,148885462852561673071014973146926158079,25962752021863400093065534578921744,36348613611995264012430942070116640,15239654588789769631832896763437084032504395334712915521887551332780002011602774757755,20771574415884892637034747332006271,1644360053834124851057981014944967000494464,186104252075675106644611919399380095362,20528096378630978767029331365859718,196739374185455023761037313553412002184,24016036828635119678110564402598282,265862232723678548598829126245079847308,20528264717921630841987060077302162,11106734903522168657075622219490917734616961454,2177964678688214697677821434983189379027375,25680515988141875892656,90986193825685377104644462215445135714122268971455,186104252075671479867369263687937561024,11927483071150050250929978864832963,43162096766047774152942870219264452,24989711368122979023220606944547270,186104251986539797038821883895201075655,90986193825688701472747756850853966601736454181320,1022715907206001878570603245494975468006550029091437440057268001024511822304075097009861792232,291381968131423621033005548,751328401830199965595201289394025873053751355124290035,3550902679286399264070675000331371713867395695320440757453203394790086862065884704639312697362128116443023343305185628671]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 27464456724000483576716011922614673122924858006445864276104369598384286094104411983403698668173544986287707332183432097463380643732965086756786482544225769268548002824332465071871412703097684228778141563022774959612242213820312029534363484065000959834598425948387777911871804685998613999336459065644537204199932050252729977146591923929090251960062474023599718655777122903721712425892162734635021618629804595682718489335111800958444864676763388700589060618420013654455064631295605603158814706279550210270208963577287885200372664896745628441546371017635857966481803222637482250274440542103160062859743630743676476823255342206265063417611973967308044038798379763853746885125308302920577425820413082770123770564612719848368974007266534764064424600411524734047957558727480540712161445134686142525056760766190296016578205522244689154566629625193872299853583836159323352969773335262477278895584268702966411809068744700948083745005301623903180012484682956729181144893381573101315897605325833283441382513292937372896651654186455950041634854067196891145584301950471751797791587137851084808603457476796872905032858678534396117529843914442886377870435997313024426575965956139374612698693100642125549095412615873721631352906360538316727987265438183783713279598653435799230059711537226585230736556902409777329095766851794652189677798930410328530205982566207547364204001524612315964515063738138333414473487392810214329449848258065473096653860225744456053908487065417028879471638397323940814988706143751513039457498776250729234131589179062064075403272881525074688237479744423109771957393258293025326476138047374954789928189427364438006135090202903162077534128090080920527149279757670221904125150133134964156293375891066111058573159527992559388012663837488102996220126115941253539856437297058835201685110317220605392201894768934664943633883862463527100736116796034134094176222842201345636470015105396303703857467436934737275515600351712933429933677316355134659333173868420213139671945836144918357529233265697538842573185345358273746156906523633143412443617430634034207473594661038060537725930988233512735192680791087000721656024562486068137199449611886440850195938380183017248720874607922340542622259466037441349070930585328305739043935837097470241648666282787684646472127909513311543500419446354522041188989622181537047272471267700835167108649295355430666197572074506812139149229782264454743732053507871337224943588214253819659086992242009704874192871058708235834126891390795461316043758922716531876180961910682801284964251870168361102363769570694655571516213442787568692614072151343711355583080866345516708207319378698416410940444610243400282200690597604946599802879209313181269651298717819687567240378967596671437331278429323435848940503115943886521564065511967288918430043026233024982771000694295783807701553087822959991168508076699873850955458042660713185164418508327036403106204593038658174885163583657810569077331456391503755330465987196054272104284289382479264268932980084379760299208868957187642488045629126973069456657517781208288567079992843365139765242423471423790895449045032002225839227362075447263094457799665749578006175194905621985215473031459632005319599721766)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [2852987183987613459930882397916924739916300,43242750948432238402841872903017119,61873980822817709363727590869100337615408095113630253840601761,212690516010896621932307325074059301631,1392048759854650998855532852623983596555601809208061859809435977869012297134617283210870757894674438008711205651385380350367964959490,32454242362093741088905258800255749,2911758290802637286683556647686,40242836246231324739646833957540615,37321971159045143031472553543996169,4437082994599965164110731023114,2532121940688946113598871723040707985106279470099458307906714422404208267140311933349623186231519392158755532248300229388,2341300881777161219535163002771723456516877,311059879228909325849004238567654429454,41657524977320113908159717963498964063937754141458,122047429718497046194311240301905140033911867413271,32453915510862602248077773164221209,1393962082617527843616429619147690730066722,904925509142560227254977421280114021422464582273673712766495155690146578028243731694289570866547457626918,904925509142560227254552366117302894952460226463509947495806298153061993674219349274716241470187672539943,329669314529129430118844100839923421993,10220392076867700838547642732487649164274176541272779887587515768320783998471181202699099135769707565245633322,329669314529127012267078770800868201259,44542568424457712653901311507501869,914780032049367663205597321200357838721841,334986226591504507170974256626002563899,1403140793052263008723134902859459424487236880053282737857826971261047158318897200238627359390966712410045016910907904381541255582526,180789044280418483373714350468254405442,3268289863133308068728265839427,10073608165444336261804550195188315600063196381966009895668310082600020934401518174982617948370659521306137413,8422289161931484773444759150570813002689669589764847486577246118241436463617809113172204590131369026986808134,233962301564954213651421278145123488590,4476666848432088471460024292175,54640601848978628977417969761551445214360679917802768776303440,1481004570367263352856031381048371540398930,32453915510862602248077773164024668,25962752096817538833002882751959903,42837340469862738669863241236419430,43486615319706200879726026239841128,10128652132228098075867402630596659470789127538107023852708368386430874922896497293935080946328366159134561132,44461359499843887198057040104985453,45434994447018386152554990564086640,138791064433,138791326578,138790015859,138790278004,138790802293,138791981942,138792113015,138793423736,138793685881,41944676733798531495709248820712314,41944914447302065171209562179834747,42269195287456958222492404841288573,42269433000960491897992718200411006,145239020415,145238627200,145238889345,145239282562,9926824254020971685061457657888982035852216222659239903749104396879257870331855147266136760971611477366641539,9926824254020971782845650391810075819999029819060215113819460568564825709800710630824919313654675098717754244,43893452030941640426186517068977029,146312369031,146312434568,140937827209,140938351498,140939400075,42593713841115384949275560861864844,142011306893,142012093326,142013141903,42918232394773811676058716882441104,42918707850803954107855503203832721,143087670162,143085310867,143086883732,143085048725,143087276950,143087539095,144159052696,144159904665,144158790554,147385389979,147386438556,147386045341,147385914270,147383948192,147384341409,148457952162,148461097891,148459918244,44867086978116139380684467528078245,149531693990,150607008679,150605435816,10293784032579383126919189001137315946379666620926164883547118611181165530506012716557339729469231587215381417,42269848960903835281478738002482090,44542112777886345611356556604085163,44461220852975272587126889360790444,19148456740462739700920832449975213,44217990394058842542234905365320622,156864482255270293048355539223127790511,25963197756440607443559670334100400,904925509142560211340208801004130345980228285765243064281209472637935035579372088693612337069119655482289,37159692081219635016118158491751346,70047539891630322965860836965231430967807708734447696793110414113363486215631658611264440796250544861169145975731,2931508511770125558515583161268,2931520601028285667213412930485,37322020676646271670718814619046838,3169281252668908119266956415927,3169281252668872081673844429752,4437086614293784211702045217721,4437086614293820249297304687546,3307908780684068547398021354428,3307908778618033211142551573437,3307908780684086572792720855998,2753282622960706511864854680511,2931567749578026538715247285184,2931509719957967308410813944769,3248480404358026903089242706882,3248480404358026903088705835971,3446574989898129970780940669892,3882421773158038008253802222533,3882421773158038008253802288070,3704061686203565761924177793991,3565412400770423373424914338760,3684259481425906158219733636041,4892646137688395506226247963594,3882421773158037992859834127307,4437086614293820240499064181709,4437086614293820249297305211854,4437086614293820249295157203919,3169281252668908119269104423888,3307908780684086572791647114193,3307908780684086572792722691026,2931567749577900431328611144659,2931567749578026538715785073620,2931567749578026538715784156117,2931567748397308810611199841238,3248461060364195340917863093207,3248480403177309174984658392024,3248480404357900795702069695449,24014927634359034497631122274653146,28559851265248772635984480359683035,36348613611995264012428742509990876,36348613544294680262278551577203677,4605902978598561826872551717274285098750180370277064051411238482980722404570778290484150512360701473304187870,3307929330356966659838521578463,2931530272877618485211369182176,24015403004544226530929624579445729,2532121941290338213888776045981051865388582166626813401441869043721669399801224602081256502942957478381377299963134972898,2532121940688725937728455800088418828413764303003883220486496688920347289706231491929459280621032385796489332881159721955,2532121942192123508267035452776091325500920470720524300476335077880697987116296621602439853737682367257117006487758148581,4549711394572603867728902718383357571207631847,26611551472501989533895802172478440,169927827070160905860699482294252520636491213762823000631193453758611807550791431770603208530631994901572403729291896461893669871,35374939035030261663501614721930225,354244615838900883189965544579389297651,2896650335649181557428597256690425469670388,36997412994932974555177245632369653,28559851377683448706738262461387766,305741587804228498985678562294759822327,285803330275256584802972368094839116792,1430899996627767868591858276044089805040776347854246905,676028400364093463678255253377149537836217381196301118080594813445757607848645354338152590626075557346253568900961274,108163253709872121097190598311940256327146248868861,82372691366022478131194582773467439494318766678782150075189388761801506258331181399499352833408586185398363984895]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 23382643333417985391107421401919236002245822945778372292067941679932940406140593978559693764263704625524675306864422976052451923249992156274802452076420951483993804440947764533263996997776931129306824281332279826866653208751398868966596882507829743138162906628510254494624497415169672234867822579326531472332684346801388379135657293072699209315524906544048149816377748174537403974318998522757710200688984399896910416454437594529642935427511034323940240423873884052958829462780174778304007786994175739675097039217291207530983056365688662878472915591717423062445997409281806826531168325147098129672001899926652158407371244595184493643776978319100597902863644798570799094928335199474236011012975484235767868235498015103509992034638729853397870367658069985278448698863157773497962556745690287519552130105814001636626610383136543951134259049920051150331326915446013043205955514243969787065090324733005427107608517295781948648136501240074967388237619640810624763112208500449625520671558996689147027210441880495811511588645713888903747260047676213492933870234642591080335665932500791525900698495654304014497909802755746399402926676710757730836393253310011001890257527934495768150000084594633470997597920078428155180603312824941410796856126051955851645174713248166748923585790974642055235547186194941345666896107705464277456591128912195959936185468210690880727657390060163146470196330236777154354622688481584623142633943684661880577060248065439725922846079551583125534461813137866671530299868419544618344626882016251560192454530810805874925465619026901224115912669527841759160536068922607401837053417358222348023788692071522551379276371853336553751106123266543595268247681258189503647019474378209132601218364621564472458112844898043224479140861787837947412388595620343907738123506827070900248912012920608257386037245382388463626370865003037129642057513739107973584046354950826177698806026398244388733705103322034800874159143496101749244889316891812552801409938675236320612946582467985595994672382898406733111570871308779220187982392977418713587916105155948625544984742692529541667019657587530964651378581743829382273726922793269551630368128074825112573784414336720225685341160696676819883084475146255474814506861424770654086901809157569455053143038906049077888553394909383465932025875181997523160556101116253493800673452837869596142546358751969878594195216906477407938673962370180476672407821019396507213760936838266568569116295712732970277429369346194363718315268004655697435986253548644920989099617926059381890382486279519633840126040961290579371942303919117047905734229885251847250595289394272004740161222007824007007049782650708264472651224373592994010612123456922499729282011075825483286651792138387465182743259505013690189229838215190187613601986495433030808061374088894286768731108303607364335044530396878982170289791008058677472478961360666738162625477312425206997683640329156684337426458908048525815712087982966518437602216889284878253426295747676173095399136296070839494180357839358754709852575661501317064303177488961257298941652507832692942766382210345014451484330441833797728000620131972350598171619895826646406615974106182474002052656594724167832155817378937752546852236574040912246451748063079744167823946073781112748915414685942555267631080857411275909259407138211683854968067543458921643162312253460356845928938724931205641268139851097715629020985759095153782051956366968950553674874341689697096328740076751247863140416959777880609685862959202000852691247589496649753693294873342594926636999770355324977705000001183752784765184805116679556157143431767528887763301550880563760575485709460624001165292477091272)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [265862395022569459364706811967606887426,305740289611161948329642283204863235076,3308021213146746178520289317893,2504635087292160627064355110713220795864071,297767842154864437379453350276672951305,212690516020836410021178806148493480970,212690516020761455292052988652118086667,1341079759840499971006083916684386130050996685400183820,82522998091320002890412018234515324442897629540564101328173077160831394863459240656316600806756872257452768334861,13470597561009150779875443102776468853170017294,84326678794890306809431139332849535279922153738125690988876276626968131394747259940896721637516374621381294396432,285799435537612702230394078295844394001,2880193821469335973430541766318724724397074,84326678794890306575721999778701000963196811285388741984157947419850662169871996424612647543030766270826611315736,334986226631124635565961729976810869785,204715715834672574343773432228915319847,337644682622694467902191211262225814577,37159860451945310204367207345001523,27098388731365070240011506680108084,233962301564954213651331188558778078261,36997581374121130480728698708562998,212690516010896621932289288684243522615,372204042546194121397460360335843202105,24014927625896553688260121381278778,4728248039213607473803321072649480717419746363,305742966938750860027394045231904461885,1481023850745019875295676635358312045745214,180786690887019922300633359198328099904,24014927634359181999515117696554050,41216362206313673940457628393935940,7405832655303098032860191661111268814701209764465127920710,353595011675925481313622101479824364615,337644682622694467901488632115015619656,305741587804222453913786439643521487945,2931567749430452586125570872395,24015403004543931401038843735184460,3248592836820578435619356939344,36348613616830967308897256181634130,36348613616830967416983647238526036,36348613544294680244259755021210709,337644682622688423272967090107370574934,37322139518890043049210806425490520,108163253709872121097190618865302575331717933470810,2931567749430542671314674816091,2931530272730134617810258924638,180786690877146625427060645501893612644,40242836246231619401088478442165351,2931567750906282192812317611112,36348613611995263976402144514282625,348928272010818129802198241841128772747,88431287059663199561875624992787363496949429113996,25962128096456822748526503732974740,341258444614200919313745958197302217302307576102360225,200727545178486508242608070025156170916,329669314529127008725411999445253887187,329669071219445975590522201567422584221,334985658634503496390561780943600489919,1022715907205742492530025413870077712244234494335270185475868672168408927757638449642294318530,204715715527663444600999124053932512707,3248480404358008888690196354501,2814859607345103689718300023759741516879302,5358087406120805716087221327304,19148842992262549350840910433326537,36429713539850698912568583945590220,26611551472501694385977413647635918,1030085803425866628615685379537,11683460271360928952060639893886420,24015403025094932410672598896252374,52093929536524157818331,138253991962742876746046859520825103837,2532121942192178565675568643807428722800301019377920017903102033082605633857100613222858028707769293235757721937061713374,19148843016445345784024781799429601,169927826949110551040835237497481559496139413449571391281033021557200060086435285660051600274918034316050068497472898824522536418,354245183993966258135752028319805183460,289791500535351403848500148974770361830,218001829662727834747198721987784578535,28559851264039846780347651235780073,7405832655303098032851550218666524904986062293192180733419,233962301555014424824607943530302182892,289791500574969112473386972039515608557,180791640716103037802978328794078909935,26611551483382321910427464744834544,329669314608361218967827416766899295730,2765985240045132897769147393483157471630835,25962128096455789640779783964759541,334986226591504509679803576414528869878,334986226631124635565997741180838483449,329669314647975300667573350337057658362,186104251986539796595883853344057595388,186104251956814728543199351196382139901,36348583901434321181318742463747583]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 36835377541376956140174289686159745868853038619801282069709470120454844299106015695348061418964248924850743365258819464864465095170492178807732351221558569218633385380271224927344028475679970463783320911489374788914672200191252949045085922800328658208144577106028415638907691613698855797957412764488761387294036187628598067925173861938516693432853935191073249000817519821633703188132683074661646065396418923734477022714674408349644185766324670007461419459970657889482477771764971674565974237392476658016872817717962611889616878999286884025464786966678776473881883413013646878488526145332358841390365716115143462786482667897486524838570983775469235315282160220870859998257890029573197869103729550271583576765290268802766363533618415957563602503249388773297145850442060176777297913437952229633378837493878775966819589998429664935372901696903301818511684109784261701597543871015210325846716659376611947388517400426419555011808971831914695828287189772567702897904053956803284735007710529722565748044347436797441922703929512950437128512169647676591987317618977651245491882210698669098573711693046026692785007644042146694889682094862657711073875259175749454883198317261367902362478614090735490371464015072553815188222895658948462874071166712643851087031667233975015623943442489579904649141135515729265600684902791342428040533056224045421743842242197928015519986405243884186887921744632583390373031643971067900062622230961028483525118698310150973433979571106958972053114800961218197876589697903556114274695894342058809880499076330953482970834914603978868740250769588848074860530598526305596831564746481630210993936723889843263598617797625197354247933194212625146574408834262072502770086525076221302848302476463480345531443510340138492250932354327643537343438368721965494078149641944729021488516160278110645838192575584003919522170706884670363184863823883781672165338421878581287821191476392575619851936038329441345294520794179034886916757961538536713647704162121327867408217879208603212661532401803376660986516699536159063003344764411168524945651867855799369904992399906201258351496780428394253487562708886060017810931798238985572376144911748827849886169511733625697994609223036274500585204127358984424303374731659870621236430194744593508708896996565747474950238649558906490807910757333183322032753689997522882328869278686138694476100065897476678598897440205562238862322287786146588159398201009835314841517237003054989967587903067253618742838984697846891721358295318247820442541628289800675782658758310981375800267143952496758976902137623868201948757715467126268808188272414158994804062660883269330031503301317868954853938215732633669664417704688051818247241909642743777265517332953899471843882071146387744520589550746660723915448604999879807672210521825589012840186024748066497493276198757978669830532404854883762902216268366460951805398587348742388764906870471268088766391103713261877657395056005126015094187954581438085215202935877209621134821525348168230450550760796918876275008203751804729178422592210161963175864528527042512468376683798719794813052737426574769144084858468751419449803857933449464792819330599608231825508574718718463719769767418307002137474669886933562338260950134798040579358746636112232832573408872805565530)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [200727545634048443732645679314963469825,329668097554835392536229035534836045315,42090488986285689104433864665975637737479292632550756579398120796012439677144601467573746303410842511765814744582,24015403000916416018380011912566279,3169205089899388377286107469321,31804799165710647363615147497199115,10794834846150292915268020629002363708123715084,24014917728420868575359661779752461,2955855452643303118505963149516153520554070806526719833695123967632999022877934053154673210593671858239449936726237011191086486492690,354244615769565360657607717522465986068,42090488986285689104433864665975637737479292632550756579398120796377815086477327197124667511589949295476816844309,24016086405474498940258565040117271,24014927634359181999515119844038175,25962752021862366931282223063635490,212690516020836410021160769758677702179,5137999143833702283256086995358354216000890213934418527758559667526588755674232021863487986737772049094252071,1377018814961397298710094143134070100016189727008233000,196739779833647096794409754901029819946,329668746621658105445370254809787536940,24014927625896258540359344638301742,353584951561122601090581810463697344049,297767842590622959166011719239675057714,186104251956814728986137381747525162549,329669314529129430709572300759698511414,42090488986285689104433864665975637737479292632550756579398120796377815086476662583126775053653461363149657708089,8550725084427529658918559199857352413062464445123009862440236097822691188431598921856174012963463691646375482,350936555684355638941192705867319154236,36348613611995264102518327780742717,24015403004542750683297541253535295,337644682622688419878622027969315345984,24014927634359919941346655232824898,354245183993957794326849152608494523972,180789044280397931634582743388680099398,24014897915335315691232747059418696,329669314529122172874523561740882941513,212690516020836410021178788556307437131,181245382982185712283525437601411127642498677511756,36348583891762914624417102766184016,1611636444846032052761212015524481206031954,11280538133259982205459231384879482356524236259778277807699,305741993452420571576293064305409398359,3307908780684068547398826661465,334986226631124637632033121417578681947,351586159847331051444157930458828609116,20908427134935006629275305611781073540957182655686915034784294780012713023590261021644085158612600660611015498681678336988765,344805285775652365143522219343672424345430365245855797898429405560933905835261139338056545497135534472159187192354400,354245183993957793293813470082250151524,180786691055417244786286724494137726653,344805285775652365143522219343672424345430365245855797898429405536987566749106592442142565805479931956030378566850238,359053624936848659371366081,41468604950067456087750,233962301564917944991317048532981880520,2703702151933648721566110947017,24015403004542750683273349849847498,562244015942097247848189881684896812519845154833454117943470340523620199101922238220041124137574804330190,2703962104782417766923493152464,25962752021862366931282220647487186,24014917728420573355390289171453653,5137999143833702283256086995358354216000890213934418527758559667392784284483697399354590814349773131403597581,7552976174660364912564403182263224806568370985550567708475,196739779833645886687998519554443843389,344805285775652365143522219343672424345430365245855797898429405563929253574791628948934684287961696318568343424571199,42090488986285689104433864665975637737479292632550756579398120796012707302433830538629582244941253502722679871296,2931567749135250637747737106241,5137999143833702283256086995358354216000890213934418527758559667392784284482074727353299134917396147529160515,233962301564954213651295159763369727866,200727545336963393126781705927613781883,233962301564954213651421278132237014972,6154882267792998118155891478051568291361669257871873087421,22068687851210498055109441380161474,233962301564954213651187057966533351363,2986071226823763709154800064847826152118067753324035542508349314791032200881483591314680676402644229368166776197200582598,35537218121318102841946314344470472,24015403025095965428340726094665674,36348613544294975410161736666748876,309096916587979240445368139659230814015352087769028713438293052846722081262967711417170322341434617406798014267365325,180786690877146625427060645504041392078,329669314529122176121204561909292472272,24015403025095670316473141196265426,8378088711831324703864488480969025060208438649404733128141326897868629697890613812776711795873747,24014927624687332720740317417150421,904041075565377933208449875214025093337189220350171095,116933333969600480352173641170382078465030152787928,957909102869360940312429130533429382574964507863979995,1595459957349382108992000183049648198050710214917855196,14274088619335996136739944808491782799710492639,40242806545342525758679089252145123,40242766921589419978316412020594661,265862475835275876673440246468148991975,289792231296310772607553017854593472488,24015403025097441221909818387503082,354244615838900884223001227105633671147,46360584885947610384158118284390193939108711655887367252099454118881749715686158020396626139801565569752948940248897680414704,334985658634503496242735626774791329777,252670803502875054829226486221940709059306373049741495218880009685929095402790820695021567]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 17844628540707567699529811319541195344851006131210804767145749250225374594475495270929445841194238118415307093461913753829187076820974583282213673413789380655006696483455491829411578550531507435611447081157601461460270305691108101428744506047053315315342942125795981465415478859879245551061007136502292708579324078299775930747262276963959555786520021131469338472210801672881960690987300642906963764596177181295226977051078718121117547370986140811681897779290074394367468711209825418738546988347037904760197845822107157881218646906495272171595062618593838403669548126128154463706189496554260213646656405201703324757374149960557844929238823180978565478352336825667590839386133026704444302973582384649039771886072694984027018285308178145404760887118920268078668452359569477444339908668498595955770158738790235716463127765209776088146411208164255324219226092019808608783561459318897546703492102516428165756813418228382949358433814821676730146610391493846977464599275139028105431035100317481745632289241478120304247888731742151202252567676434291731660636077135657867323910591648694290915763137988838951834937414376923447268047387434108831824474537829139928207287442072279380486024344406221945466881918028692070182432379517436879342779958177073570329342644623821296361503599477864420761735865963167345849417118052090272868002260247294656629171999366582613623761161560242101250688855185154733506392321157336278022211555594917416374372839162814487728997411057851796651747074161227231142979104926469887326399365659967758042504132418226436187230373465117096766123066944057883776778912133293406551907232145025328512826829023972908226363864617007436926207762909397242223094811946079026766336074508025005271142764894268718857285874451919838532404918848262762905864823131746954132121290361642158922429199227978140566327655973426131399436258040688777247752016334202690717198981957237658011467386554791379828408845359061715031235909420504089903092249489147162702913647000135369837339641923188138086071167211309056984622375624533919444270097241992142745474005686799677340224763757795767520306195512680293598547320167501850593487765100652020870772580356568207710899108118869646405444397691540611845082621981633338946715829475264489026976616934469096512192123651849164787702066615857245922610786213229782336938991775730226793245367106360392355915994945874658949215035584961524646909446767699309995269265844292945330327713813877237464479765025639826521047846603770909015257748230533734615509889578368516782185376521457544824515137812775728737618775851644248425266002695897831454313772477935894185488681325590643137913375581266276504811141404640297009163970334555584591308371510464379863750516110623695872235423677607109935238081853855477539046987224139889517274583832321014268596935071612278307933568620373061268752498396924265325514982297752459981922323481662493486391785800830558364432310557642745012172093841391211932536308678386817596979867204406209096299887983095640123529443128746622657219045557234626056718954102100688145429823882837688550801815418467700011073560560017211965567777251940051175824387499613087686285665171753833178646558309969998811278190789381591982855754570870436424121365268410385418018097490)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [25962762000337853134059480454010890,28559851265248772599962280142051340,351586728002387962581041538487933835278,1022715907205972235795758492548943819860204605152612660445364575998017233076591064663004911631,45615444407965083283761147603174131490057948980439227836152723037762162813558115847238998014258375395657710725074105883793441,10128755161580764863098503399054934842079601619381055710875686958047650597140868346781091209346792220730169383,850780496270947030184693008998123726528879874283497432058440030253,305741587804222453913786512211288922158,200727545010051708318298544116743772207,44218158821613624406017164292528176,36348613616830967290882857672153138,233962301564917945434110974904051734579,82973918267212579437534289806245509773326941411302679962090455250513751768760521161026059776995086973374539339840,186104251986504738041974677508349728840,233962301564954213651421278147269630025,344805285775652365143522219343672424345430365245855797898429405554947595128753760320317995253043227404217117294303308,69145699539843530468118103738942283884777025263020724787126243697371001559651830128906233771569836305260063332513,665273368609067826612177218863250033482304475002608778731351812789451537894911492367871678098455845247271,367552069099320913967103495404497475881,4536115777825355249546074102058,27422946905149826026989546490665259,1426203646406363384273394833708,23853123972658047252902510973786413,203386325559850936588295129537867520302,36672854840491326993900825301063983,40242687689799242252896064964663601,4437086614293694133112160033074,24016086405474351366305971874011444,3169281252668745956693143198005,2931508511770089520916028692790,4437082994599965161911707769143,36672854840491326993900826643241272,5159836853209985630387390552377,42090488986285689104433864665975637737479292632550756579398120796377815086477327197124667511589949299877547710778,42090488986285689104433864665975637737479292632550756579398120796377815086477327197124667511589913266679797881147,42090488986285689104433864665975637737479292632550756579398120796377815086477327197124661466222945430585542285628,42090488986285689104433864665975637737479292632550756579398120793089302489113935954142710691465553266244531099965,42090488986285689104433864665975637737479292632550756579398120796377815086475333355130990137780593584886396328254,32453905642403350847595833983244607,5427395123654208079483262867776,5437269626206829298261298420033,5159816296010221388152397011266,22068687852418981315028874801879363,3248480405686318590380841638212,309096916771506172567818437964774014013708620529531245603017271569987720412308754097119186209313702778751513612360005,2931508511032147689380639906118,24015403025097441167866622859057479,42090488986285689104433864665975637737479292632550756579398120795281688858479150657548636166233659132447182395720,5137999143833702283256086995358354216000890213934418527758559667526588755673501855117756526638538745066920265,344805285775652365143522219343672424345430365245855797898429405554947595128753760984931993145501163856120647434475850,22068687872975737888951016173574475,1742442458415038590910637794005344580049228,1377018814961397311337922372282001047773227418799970637,1377018815095212671564847581162046185396555404418619727,364510647805635218402685554790994403334725067544437932435101234715702172959165477455405356006182156905278399806806352,14274088619335996136739946431877354068587583825,163706025371154781616953599482190788302644208736595,41657524977319448158416254658033963592196535982420,110356576607101798487359603907814437536325272082773,116932263533857536659232071598319016421005533419862,5659067618817977510270601508892290328423429550918253613323507124992996908358923437792808114492556498666682973383165057367,904032306555553959089378864881746533872071292051986776,330041766593454182076881242,26773830569670458128924066040617307,43893452080509369971880380652951900,10794834846150292915268020629002363706244438365,4728297049179121278206568344148675895746468190,110355506171332270396523925940045996997198638979423,360819802460905480401299822308958749659308634124286827435247230502039614284312647046117105786105905906940991862550472882634463584,2901984522646476960621228546986305709513069,212690516010896621932307325074059073902,25962752096817538832985289760184721,665273368609067826612177070637615123474227187088966254736821599016551246602038967840691957132868018346459,3169280043742926342063968491997,2373971973440353332822661843203198518172127,24989711405600417246976269611571682,81210128004036599928244271318068252377224998423946076017678417848700103344975459941490706425913121254,388070205934956382462777833,27098557094836009810795287969995244,265865153430275555696502343447651555822,4650382417355469417807996945105153558411872986931684928947088555928957222718405500096711427375139517336252659928657926643,5279133646005376947520297605622,69180182259974584465175310290218078360460500551452787710923955581433772816374002567079411256356084215,2824644901074144175255734020863364500237765552094050696383933690379690485255510632023745593922187793352107954394328308216,5568287859467944090974352437115449584527377448414405657884034948191958130524784688288785833879627654958020488502341376505,25962752021863399894898354881599994,23139763378732602553518934828299318484964133468475430247350397778768138721601947307353438221659962446488050175767199736764924,337644682622694464507720101115188877821,2703749302401941072917420939775]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 19831990001512788184557460979710753199821191684177347207210813071083077695177875195127528157034416545023061756676382741703299145762822519690634273616359215967178342266870865776801322948223494963322590179247195816640006501264136398232631387764811431037671744164441137295151540808577074848582007797900405858357237044227043857660315940716125458777234796459589068663058021592089607514696250380358730526914943695819418722361088387252970053923974103557465607588106629516256325357566238313078336616408342100856774110287824841117337777236209108985575463091338840419911307781978548736981987098823796081716817224382611092443153528922505308680830086953601756900206764210187191703983336038504196733792788103538752130312169311835330483434398199645164436709465784770121667422482267288530238023028541846210188566033954621047088771720089526222064021281247643946114193702682634526694839392473782338773193859198280968856386258253370759662389751108157384441877584281108292635052230925946047021509430611768137414854856677178594769375140470216822174175657206959530597354706683092760194398662172099438234454607517010180213022452532668803649233143761546481356571325054785150464461093816864753120533929765681188812039764523482338045835656161692352518818826553382215200516741017855318763556644127301218420959499797249359529373059869016228237562328715584302710201566501015874388144136579697888008331587448404714674528351644705945701888912872935856649519702434477989680295087479884446967947115881198116348429998798272146493905237518644033314849214124503878696592459404574926717147114147523652446024282709222904525960015621398150266329402946839886489338503144472009520598320679536688429030427618258102087333450456044586006191010373649743250007891970462861577281437321002060381818096030999761000536916933895057197889792187991537776606342759692462244076706494578424404442133535820111884123848480733569505411914897315291645495179885000958270758875914467596487847705367997455760000891591521610196142965295801895384594716515632008102897909161372788354872601281175095265680653320155487503939498723666780447747980477660662918187593473158426728130893385081772867577414999493655022270236458316576701968719033967219376831553955067365394974161596561758692861582114239324642656005393079423342979019111819613880958384741920032753820479349464691384318150619791805787303593297868278578006408722409040832146010462817811554113383825773251545391740711423170396761801650658103580176737891429318860009589070695688406539270201402326422125583671367458673330937096788325690558357865735542796208883406297938510498871799443997033750305903112242708200799949361415153038844049339623842847556104011033192326626757072917200492597716446968752366929533900971123376666482139114634046346227014007541262266779444454338449935858030035245229256012233087516505996370011841744439013240199954590205148356227768967050563490410226049683150201795755358127218147419195449308979374800992220982427345060829388085482884798845076636889223985208740455391026233119684200202185799142367423788374330448228449168170097888813137409696131858218929725393728906472150852038424451028921175340501608570504242315462689080456638018125574936463723539803899859557373739736100419326577144182755520498799934519911186893375336)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [9321351819217830401038862803054326740138543975144496826709655838235315142076491982156340902418507269209692672,5376634038402221804876622890069466079165170105163556746173608757365189048293541380528979571046364115389611566589425064450,8378088711829442498805968190612419283844794833459666021812557234315251078949509209199661134486020,329669071219445976476470443409854175749,68633302727326688126019189244093785601685401813651663014238519896268915395660488039663283251829643782,68633302796591382605745033761799693192227709965326740510245251755938866486516821780694811851865823759,69180182259974584465219774452485207779503151809696123867539611255545378792965154279338449898137819664,69180182259974584464878870781305201910604114061605513440564645851239262137649027339960476678058252817,8378088720287823329857474227550240694160638942221771854636660189868687290905715178733546256833042,8444846467282842999154956866893850820429184385222641123821289524198640890006835225368855559903763,68633302796591382605493058414933049826878144065316755913301318078030062306677761025775934441332513300,68633302796591382605700569599532563773185058707083404353629596081827260509925670068435773210084088341,68633302727324699075907161625741297957371607571085597025795815577604799756022297006641227129161882134,68633302727324699076085030035496058957650088040690021361713656465327593974876104907795040136725633559,8378088711829442498805968190558486226474034984221994751885057514163936928217502995598547125115417,68633302747702518687976037697812846575466071963806212140634979187450605428073315297883595199192603165,9101164752265113491726490379721142147372022622591746189488651410389251013918451820707243226400556894296054302,60127296021988729229184597968262711188790142492854904099111352911840032559228862665596154844834979977896803801631,7339757815184738513743026638344167373067011336395579196307043875750560397873204324849106499661003463963286048,7339757815184171072928382386950117485492052069686718272313574090086535384431486952884588058370422957657922084,68544472638652335536436378544208332688648099276319684882757175894108363502383618836332997057535508678067383015976,1137859509208584513547160038402129255331696365448186725669722733349844297432103210647910589793125529655849,9101175951535904072547986059211345161549696190116999949874336699937843454802759228765183447224749854201846314,74556741650555809724223409192375550339352647380474496598054250919164467128283580072179456985471171719576686795307,4605902981880339241375413378275521701962660713898962995824606432505981931614697125567327834839561211704613420,334954784226553745340452459318637128007834739800886938825350155186722564184584044497278093683779600690645221305850413,1005714569420094065123056627565315052245117329505935179799441658345672698944496747698439405145251939195438,76360514103032466645391850993747845850536458684675404731509995827802078934255642069772676095218859653470909209136,2177945402042579981707936028535229224819257,1481004571746467187767210688394810408147515,24015403004543193477223899436587587,343610791872621557239770770623390915140,116933333969616434252208668891460359412122296523339,343610791872621556206735088097146542684,26773998929515800940641452321512050,2836646320513669412425570823782266377968244,334986226591506929302600382357087984251,68544472638652335536436375061245746195902385940497703109658911167746054513842949072078287927949630396720851556991,204715715834702798374653448307358866048,13993198307646967248459605215345902705803294114316170829094993064869647846120163920035219383269930226301689167451321152149210886442162857,1110982025422987479818611345222941772738487429342043048539878801090127411677588013274265934313103535741631,2814900152450046574232880324222248418614046,329668746621656897552262067939249232672,40891873363220765341770689896258338,25962742118342052648240021454494501,116933333969617100732574493059120497116948065426214,344805285775652365143522219343672424345430365245855797898429405563927061188514828514537692034539220092278274720373545,2552298234244775746078310166755173480490243573775963401971963034698053672065756856136430356990656464335115313218223971114,156867321842132405853503949265734343474,27099032460184465602060925615184692,37731557227563739065347389877492118260813559804165797724387341043043906144491304650912675261013286506638872779573,37731557227563739065396281724863564385603855432981111681177616887228793398592876664481041771164588662787527514934,37731557227563739065396278740924145926884002500687622800252576284491888614506572021697180412207606587587274316599,37731557227563739065396281725227814802896179633778510788707026682224244680915152824715756597990633216263504108344,4605902983247370944367282872149204701500185250345242898584157524827417254650392868699047542892531319604091705,37731557227563739065367763221559131997688421394140779494452306124712921573406246858424795259793946502376936545082,309096916808202150423726311371578650764061575948809038901411545931253393202498553990245094292031960164675520248781627,4642603442779947168944488985022698574505074432582914708521275350086366834282143946030296720380034138163485501,38032207403253327207993257248268533215091283087556029409863028158357757618195849120248051004031113311994238835518,4620115519431668116510750167767146336796805646465745064703264097001392360117762267773640757728551531777098818765463853887,4620115519431723164957023413839033417613177457689212738506295130217661132049885755850250623724267102984128448325155396416,1113221770165096021821123222248991847758622917831002684251270536287449356807458631544831283069015291960133,20445897042735962354718315838479175,45367497980171498737272971556239426787816798646299400257067627712846370503849245083430134362702472488427854795464228101790536,74707048375848685640940410310827831044049267938278054132477914037403887876100957316049096309711819537105039760205,40288013329350044785486,9321351819217830401038863227961272058538460583227029143070524483543546231601805283300628535168274575770360660,44715231907040337173333,190364379786527528689797573576860951731489330010966,310328530353813929011829441489646494407988599473318811840040551563273233001697381916084209691902354588530423311211353,42090488986285689104433864665975637737479292632550756579398120795281688858479150008471903887052737030734867438429,99751278272011547761169113948451404512821512346462,42269215117471162128203851665415007,850780496270947030184693009000118460968403774504092543313112046439,20446451664059604868956127637314408,289791500822561956476607513468725762921,48253064723484227494415861751950858097313083640886187920134052305313223784334563175328733831763769814063710837629,5486560503535783591158812091441884316251036543,9913337554477861596772713749550755567372661394684514151022676835976025760102982195920515367017352,47371563053654512606089,1742442458415276322546730273846432054680459,1392048759358859018568306967147510890513605038995756901881868389035741877217505767235309298774460810791050465221218550082905237986189,14274088619338024991769347297057752874228423568,388068877769407265973050258,304686056654878271126117267,4605902979419582035308415340452921965200272189713614516099837311081023700389124819596305507278148371335977877,388071239078751689385286551,42090488986285689104433864665975637737479292632550756579398120796378082711766556349230908868181207492221091290010,1335389331659981161343645071387066722297106459940466009701506664928816981571449522531604850975831694920940523215430017154595814781865269993249692,960902258222614629489396856794640301671396597836127135,167497332061711025497335213353482361761,2218305683123600985902449202144649883919996891600926549580488396311728038856554809972990809776091058165589368216705403287278855494565,310050704057832867162860544781315729719943423434973042514451141900366989676926087050116855389212557291311495080876001339814026150,2750798387685086340203906184576753268159519636878203350428144544317360239484243491717270079828694153084837853684961205024592951876519,877118411683607419385992169095189061104055598009443464970898611115,1372167394161502943310816401213818531257262,37731557227563739065347375452932626473521528425482753947853844506497977403895627711159713933346823531861010127792,180786690877116401986188172019386981298,42090488986285689104433864665975637737479292632550756579398120796378082711766556105841993624361162404857297083316,74556833394982126162288657367407655997546342298198482817962266437861740809065785050766240455543245569611758934972,238297044981460427947217235464261638882251257119984272024590994920929849787564067790170197741569958234237408894083736555625749437,2824644901074144175255734020863364500237765552094050696383933690379708445284693029788873567831169000131411396361797606335,363527487709070338662606867410660979838445779705708523309437151967484785682339493730217645063291802579743471464432620695594310592,74556778351015342400572378707341918330167438979841343671685886940734144240594482766896131948271926373119305030595,3307929332865723853856846683076,25963197755236404044468907309571015,9101175951535904072545002119792886441696763896628119024833733963033059368498116444903824490242674653948648392,186768216868048416360783676347496111049,7339757815184738513743026638344167373067092224463906977417367796107467942391973329502571750839498130401106891,34888131550802225155689387042216908,886037200932087470627067274175925021106451420717095885,625545331532041966758482671784367075842527317584342922288562293980363035276326576935801609152857965273420990123187150,690804152687741395296704285753453409231375677602325877240641129335103292340011045172463808704786058138896213529959375,4549891071638355204385110300131858758770990032,110356576607101797107680383093341082296983585299410,2060145019929749903983484869588,181448059778648693757498328056246410197,234620424716309014562779574406723247062,373125477729310897077347779415650646767831427846502837691017241448228673711685891172263866741609384506410192093682647,4549891071638355204385111628441567045143862232,360819802460905480401299822308958749659308634124286827435909825126089524600455100231644558544213191539782469602239933031320230873,132938378182530959275584872833445010395,329669071140206929201836254181430139868,204715715834671364975213941032007900125,1747759363501921314341154154637757568359391,4446975634582358083198315797473,8032388858218151860399957738626019,233962301564954213651421284744607833061,1113221770165096009884576242833103696851157303101334490591331376466234559384157000037385480876946310142950,194755084605172463030075587484423256098856353045483,360819802460905480401299822308958749659308634124286827435247230502039614284333602787388587322348608729249179259154990188529294316,344805285775652365143522219343672424345430365245855797898429405563927061188514828514537692034538482096414536771935214,27098388731364037204317985048861679,34645700647522044550950746723286633710226060823944292612621402975084312444909344471528575040225075696698750828487162301543138859715120862140551055966313559424605183]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 143134256339890682921789450413408051925782235185065728336854686700163967297464306386589842092698393247240545267740887756479883734816273540479828003617115666840059449673156902101530235054377252559851018145542331970997057695079751676652528309056565714185154278291169675740953180304189321782942285091370670608973449583910546687007189785713867304771601887790547918238918172914279411988397455533290141310814251092675796854518524456255441056511002194544964245908867950088959347827854049288246108067468362692767301536919746327059212766978930547473958298527462399302267174948574624378666715659863572895356508763093989714517157317901792413239426732244669834947537421576179345375492815197540817828038652184909426410454653855637580907127829276504858732599451417628939739958405190866749681607561937606953927079010006202641853448276509305991114429328604900791027506398110615792100903688286850507362113279056282299304675525244833249785185067111063494485410624805412110211614697841636870082479450951213479921246303860201470567007022616012460569515938093250894674048628062806511744164141458328612456994726781220497531249896877993120512114818330594060399330370587461331727604659888645933463558628937588948284600175678497131908074659988564930955549662332887396541965699505082959872771654198263846497816792848061104099285625358322147269663361395785763004779281494901255086715904973441345958174077303484849598888614618265342773904401566259682267807905691249919782864784325802878631876937969330045525246095295373765126315600543761577119212738941026843735560423448813455402111916341107371535099142433422511794273802755999601192816479360809150303281818396986778950675708836226974712057401156495418120371849480332664336274118106924549120237876420367241786019182617434939014687751133856595380228712608575868165531511596327366840301664096862327655104457475296966762793795705063761743101807502149557879203373139348237883639063834477424156678445104109408827722406068359503127942833043892848133043005387226864408928646225591740328997783818643976907461995116758079634601735584674747757525661283288463645643065196932298958783137434571606693647868885469563704950198266221267230339735703562519860621875565520131986636489327695664697656339212216230243242369493293129583046892115413878286036096264508009035786381340692927137848309633721470245482262564077731699820307512148557592567032860080892258588026847371380065632117313454722537927040275801286313196526342830393474866602040615143567414223088130978423531103388329342057247400174868585811029331945344513392122896910494304560826476641038077100179660575824682915428465226927266565734708516027533005183421720751346206447842315321303576458607343048825242613430243298069347510175347804968554922664352353437121705315937137205409155624735982389771358657846647790559556024120399409071935929950977773754971397563903558543835445315306478810079208893882389064772468068830918304453056378785382193352854892205438521850736747373488390562214449698234533644497860725701583179296874609890316937161675241077649777560431959103600611284053289085023726314342754563406753708380793169844526293110152830910022432156986571245521733075315859094671890041643378557882010384053973485034924205144584434969779306759992999970398750350443945335859205033568249163615538803534584890998003111540715979686170074615033130433766192618727661966432341329843460121891952368290661579604922273047407751927051598896845416524863021488297107728147622792438846489302168400534256760830241588746618247791280257016989591587030117788550171526798017773637921375008432126316839669651210713099702680826787621630985789502)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [24015393153007870083274670648597513,353595012795028115630153512276848647179,4642603442779947168947472924441157294358006717844272846955847876216305007800034204977976349194210021673638928,334986226631124637632339300220736904209,9101164752265113467278079045921407459004870431979941987598008114920407749744512286073886439119301884199934994,1742442458415266419026415990804232861686804,35339273541604490807566324430217932508003237424806448085807211201796611097,212686783750385253642010752775200611356,204715715527662235232439632857025092639,25962742157029449853411226125114400,3169243775968500050368572726307,233962301555014424677034017337763699748,25513157709174282682218376104739414928141933905928956340706349,36348613544294680118145767288314926,25962742157029449979536206826609712,20743142938123846562601957702329291930681080743355882724735476263904888916802813324537899738149624793611752137010807935441969,8190643958062047284141995540730335477333029005323231403060,25962752060549764190503218990455862,290370052970161854091564477485846026588871671232437304,8378088711829442498805968190423676618704768977594533359418316162403883239597143472489221723364409,309096916587965801976881677666171441774535595648015929578993757805268388343486091467278615203004271009383970691456059,4549891071639085450359005602841166739734109244,25962742157029449853411226125376575,1017796326450663813898155357799849828476367701811502146,42090488986285689104433864665975637737479292632550756579398120793089302581684032361203513298854762586128320142406,24032658186980037424163519168864328506790537706895059362560082993054368183261316473555542751598953934783758120305926557759581841554250923,14274088619337862504664399796668290998189956271,26611551472500956498200073198607544,289791500535351403258168309819045747898,24015403000916268444427422236155067,233962301564917945434038917296322026685,549620619848534085873694751242061972731918870867650743377076526271,233962301564954213651421275933482196281,233962302485982816232872464770445122874,68906775919378200126166746008783169450843131441563014268989178107902520044331961001011870395028053377,68906775919378200126240864706581295140022092308599654239470489089364900317806414906894593238434422241,68906775919378200126374257193382683397150046083329662709317456111699718247579870043671709163779628524,1677031148742571843706129654745170036006381,27830173542624431157824803237311782184273451471772110162137090177934401023]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 1864871023698953208525341509215671675208362388845314471871746803004323348426935137080461752358150496244309704759696337495978289954898056709368409171415051573732852683655518889810953440638196364078195572111531000583879706191590664367067452324554461327826342397088595155175916720120166324694871253362197801153365517851609974886885032886396201168090108187806688746368022659148982453997334996552660693402121989510916190187970439710789643083826610821568066288575789830797038500839296714083045898169252469916133747253831675852021805160275354981312514944160728471792075667194235651680375996058493381646785043731414669647604206124825172372447898992957668006868789518881895664262922508159723409043914217966844980225363099718807709760049569762207939311102883232486240401537748782966783141341479285324066416361812292574868072422580037341957459556436039065618050098956461026345246826455920300641606581426553010678121121016529791748783144374269686919485748412326215851029185609864408613750612151092184173689848440030084096376916670015767791492159006536196716191590635275333141689521082017497833516526641883142220991134688045231241690702813014334268034278498786445294427924680994130230539378845232173224098812244854342205572778923112708880391818822056118983215826014329478362070199706982291216656770367872077264577902864064120066890226542152342223948235232803790510976850689683040798856736639490412126183568230001981864121800993772614153554043941999179488217819034856741326341286436895580793801426020386072360099643087327201163624139917786601711516289223893165473989662682639248529184604927587503303725868966339280741480349485268047864589104214254184076732444081718804747497323911852375596662239173341027318651590565070931443712040216702325930828268232490906259445865236101882982047181135184638076977946585724949293816553889860558753958629385670894244147964748320858244616275885814865924297150758518413734817943351714132688768036129989468402628779455341869111521298144750720929606597023976709789918234510744917156027103447660547533291049770781078138700094706807567408406278255377847153439897932599551002406293980078751181249401252685735680492188740286837568629250058526101720411005100870647108276815848240428979450948178351127813652902228323309758696058363404187577654966412036344965325078370703997528988606630321114032045253942380916857210701372412315399572500337614605991363846982862279788940135487272676042981250302958686875718196735162161721112317722455069201396761409810495920559406895181127541768763674459486977625757008489680167720878362833211823436910880418598362224559233915635584442837570927124635933919228824297369254324087927496071734383837350642738415468313662241802849555766251712854935318468764464356586639211470343720312506844218939096608260251862616600572227424899903974890056135449202918540250437299845950898402499611133701419804605101707730968867405055728840649843637795404662732399799518842600881949659506518581576393705697922549539704337366466838324370920641457331830620844655664884)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [8411471669845971695088714112400289236792634777402492672153663205476027515413469309185620149640713,46362087836071965655173193370574287307152729016426516134716463718888382340170527720225255311585193379525793672835263245688331,200727545178449031542200016520740281869,329668746621658106478640128922217881103,5013505149296250362858536194405027398877402067127196354423222588878910675972423366202782787774001591449511748693280267794,74556741650555809523954254215027011235749768170215512917671876716735354940985384151286488810389887397347205422611,575683032042492274988748642662730759503284263188953734214299088267393032067821218177214541913780805279252,24989711405599531839307121832533526,4398203420533721177819583195756746249845509694448513543121473648681540760194246597943146051066270418868036169146646502935,344805285775652365143522219343672424345430365245855797898429405563929253574791629612899605444513674443560670476738072,5137999143833702283256086995358354216000890213934418527758559667125158995253166010021140996700421878190284315,334985983202591685039833437221043314204,334986226631124635565997719190605930013,37731557207405214464415110272936573208773198958060887267827724816861201023936727878187502872845857836489431424542,37731557207405214464415110272936573208773198958060887267705119180704332126533778267954991447102075010936054324767,4605902979419581843800672640739327784274072138435166902811001564558252078117276322602413320271349366644645408,37731557207405214464415110272936573208773198958060887267827724816861201023931410722775830257499606508196998520353,37731557207405214464415110272936573208773198958060887267705119180704332126538430728239133189905192739909341912610,4605902979419581843800672640739327784274072138435166902796035056238321792125559525086466413243404234503855651,4605902979419581843800672640739327784274072138435166902796035056238321798771699484199169003196038851791527460,37731557207405214464415110272936573208773198958060887267705119180704332219095899225861926124781529615229272563237,4605902979419581843800672640739327784274072138435166902796035056238321804088773805851078810626573540276674087,4605902979419581843800672640739327784274072138435166902811001564558252078118006568581143440671265346962955816,4605902979419581843800672640739327784274072138435166902811001564558252078117195272199415816041568446992981545,37731557207405214464415110272936573208773198958060887267827724816861201023948026316151674658060688101680361872938,37731557207405214464415110272936573208773198958060887267705119180704332121092583629508332857290093611839079423531,4605902979419581843800672640739327784274072138435166902811001564558252078117195192963997090240146293911559724,4605902979419581843800672640739327784274072138435166902796035056238321792125559505274588015201393278072233518,37731557207405214464415110272936573208773198958060887267705119180704332126533778267954991445773873408831142338095,37731557207405214464415110272936573208773198958060887267705119180704332121089260397219973612508240460665038413360,37731557207405214464415110272936573208773198958060887267827724816861201023936063183059971998974522635066179427889,4605902979419581843800672640739327784274072138435166902811001564558252078117032933687167876876754718585626162,37731557207405214464415110272936573208773198958060887267827724816861201023948026884059143560012312067027266281011,344805285775659098321906015986529557367656491815530719231815395011966927103054289997845433783480020799548272198917684,37731557207405214464415110272936573208773198958060887267705119180704332126533113653957096569985782276043189624373,3046556999972293040376883477038995367839418318025840754603855085494936940342980659551558257139948301459643977690568039990,24957394943773024586767429443903450053340514861267687461714780860374523415289697563084482849273881533424080082105689803169335,37731557207405214464415110272936573208773198958060887267827724816861201023936727878187502871517656234384519437881,48102757998187524089020363294886361648438252673780826118988130098544199086425298928625903630077120142280675663418,37731557207405214464415110272936573208773198958060887267827724816861201023948026721819678607868662996706154094139,37731557207405214464415110272936573208773198958060887267803204888207346802202994325753097925907958010534493789756,394057793521152197337254816111709074624006165903612527566750761767274078915996048823303402543636692577644610129600062,37731557207405214464415110272936573208773198958060887267827724816861201023934734036193825497708300523794904227391,37731557207405214464415110272936573208773198958060887267827724816861201023934733955064187083101618828005899083328,37731557207405214464415110272936573208773198958060887267827724816861201023948026884078955437082026388284164382273,329669071219445976476398262669708631619,68633302739554374296911584746617290199906214269396163696548650189722355348914485381092125550781242954,37731557207405214464415110272936573208773198958060887267827724816861201023948026721829582128182946038905347087947,48102757998187524089020363294886361648438252673780826118988130098544199086425298928625903630077120142278259744332,344805285775652365143522219343672424345430365245855797898429405554947595128753760985094252422329639223648487227891278,37731557207405214464415110272936573208773198958060887267827736790214167700532878905607632948260763145827734625871,1137858962329064093338691787813932235998266510935408221433646926651319654519637451596095179911541639192146,68633302796597848900695594658210515574271786456166883870303821986410290156035843183690244698725785171,38032207403257154996930837106024385949086497983699399882016198572531005892277224196868880412256558712583289413205,70273807622367582579047785535641690858438908633313472273262688508557130903291277712674353377043390038,206045106109543777319896060175864536683,40242836246231324739578647055736517,68633302739554373082528600703766041172294132577210199428586073552077328948294073037827731076442857208,980516218044207988565208047353,76360514098552430181411800415135395449798592775188597633870932720394854805042201452773589319671802370079290662650,562244016042429444187492931274606332826894506313714076395539167234933079050694496579168885139748576927483,8378088718297923300189507118594049369727473232161621499310065526506440191955033783094286127046396,76360422354124746244384174545164937350691742165862847252953627493790131471281637320048589747800353131577529704189,68633302812889163296563517006193332690560122420728819837985498355387086161507961302614759343680233214,1005714022540585869121803793187912006188607860403883114845199402381085508395986711892167418203313906228997,37731557207405214464415110272936573208773198958060887267827724816861201023936728446094971773764301982128293388044,60127296021989550215957102934296818847357086495783256978240372697339012045743339544609084787854092207873182506765,334954784226560478518836255961493654012729194077447407845747811065487319605473217262245383882814369458973069988175630,7339757815184738525990606770654276659336073295513151771855967253125534556993985978672166284866388867846086415,40888035183906308412943878901549518312100731698907154278045387092954995069027492341582688462257613459344882507536,37731557207405214464415110272936669551410278491111168187317144365192823059375150752794263070225229596789007556369,2743949592383983440026306608836556013672277557882449165072366068248472122208036595814308351369384075629872975726682152722,492562809012138395369120599466440903642048534634633419506823621722061899755149820640412171546215340328251471383600915,4035074531427437734863835950829083882635661597536610146105608547455003366931129630776877270341307766370023910384989216532,492562809012138395369120599466440903642048534855543222497455964199563421378188674380194932944512791238414453765676821,2743949592383983440026306608836556013672277557882449165072366068248472121842527229561896890897813260527376623625327189782,2743949592383983440026306608836556013672277557882449165072366068248472122208036595814308351369384075629872980125802405655,334954784226560478518836255961493654012729194077447407845747811065487319605473217262407682784605910362966438403219224,334954784226560478518836255961493654012729194077447407845747811065487319560855374702379991564674470279216380130729753,40888035183906308412943878901549518312100731698907154278045387092954995063580978357224120063309270756009162415898,334954784226560478518836255961493654012729194077447407845747811065487319560855391317892237777914422480817795943735067,60127296021989550215928585923387091565159494469450921887256364299229219319421018028235593528542822058714114137884,334954784226560478518836255961493654012729194077447407845747811065487319560855374702379991564674470405330363031330590,25962742157029449907472015451135775,28559851265248772635984466669248288,28559851264039846546127481236922145,297767842154862019380240144239126159139,334954784226560478518836255961493654012729194077447407845747811065487319560855374702379991558629546033242452950884132,2743949592383983440026306608836556013672277557882449165072366068371077757999440788360228615370906426961278878112536436517,5659067618818032590077129468351111531514218193964917597500360108145753974885644521974658914900458127888578537715839115046,200727545010089185018760643022959124263,5137999143833702283256086995358354216000890213934418527758559667392784284482318116268542954962483513739288360,216637298288249470496904303639918003397835649811489842958753990058348381155939630035791047417141074826553750696990700941862870825,2532121940688946113598871789835118643881967864179184902921809862143137163737761141056585633842724375008947573526750142250,43055799326619962600322539156455740837863720076328712863661961286630545839995398977715182993795671840463311604839591444586283,1674876638588990327365817163166164247212101436898320982751340264572426566848276684242468238321503276008924727845252724469674723614508,44045386042591452881501740664158222031939555606710957684627093739592487519571787912625671926410655074433883360322450513567533,44045386042591001025549294715449066120521073501499856864735086074962100170953991727495673650416649357883307008370214067871534,18172360156148787333894240964674743051833124745897989536658434954549209842138078450075967098717481361480373165019998435250619751038295855,2332246036804215900374415359562191453559487294068923375087175944216368,2933674095090336599629335836043008850926579309923713301093760130988082053620766171088323089794794181492157973670157050492366144773937,5467049107285401552826802380594,334985983202585639082263545993420873524,337644682622688423273093164504631353174,492562809012138395369120599466440903642048534634619939533490046402164566247606310825075352974004070042010919578476376,40891873363220765341768491141439325,4529458891350778202580226902847122527387542387988486114870372628986365227605814952050024051575372441376637501722335485792,9321351818670950880618654759710683861519127153372516364566288407736847706958892817541576719758392991879896960,625559760940970065829469532208378107068891460197448640331117015737128545821273185063435483811827455733580091420155801,318191525701674821680656288284155086459788904214920379163208029878346185976172144951255984629076678268314832970281377452987097019,1921983935365441814892974800071802889543624,1005714022540573644914588376977118032911687474993156675563365851647148055626353082385870278814237919911934,2743949592383983440026306608836556013672277557882449165072366068248472122208036595814308351369390120997002954601394184191]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 483556558509259399309982774537874964260288911807350470660931515600177354019172216465357077882901914432830076565617699852195292304680806197265341479294182810546667106796950005073399300131922602957733027733519089521024432361324740847984349034627089550496133469013316759136841477125305562609098658276747098569711854271341586629515902042014528645396343571049062085979231208212920446208885092848101387103592873518210108344202440254116525837476749674020923880057007024310987716341974709447248395138753224525963208869991593393531315631005236807320670329637120222832345896694172060609458027205478065305324298364645459121419927111763988214649351920398309965225979068510904898349692963943993355235375741734778409687956714226122472176891388201604679470060963376973197966643780803400860659840227456152471327133784247874036412580036173956905263269700350859533120587085052147576630178722151046951864598091376903800593860745512766771498804139613853784412375967092946141161761206374724448492312899800194522454253739576207760367753099556244466230094217689562743330599525649478868693000014552274672622060676949884054764240971757236417924401743036088122070226731663902852985453675269776347770255593205736604556701022860060786943558827076917615298858862861746770740733084393037864635496236486766071090669332579048193882517996718159643606322177381502705037656376933142263605407474010257128525523161865798242136474075643539324437416101545508392423500551809973707813525418945411577888040384176007532688742156000964551823241904677403322573121828501014652768793878006903169892978904138435837121603329850552879622785882498181424180129914610883522464189166826639178307934522219536506780174770145076748657952041093186646946087001354974609116929657550709628006830840041649682889858191233075255158915431062143718716748199675352411304656658921407598380751856738394854041925678678114697265605074598026035030622255270432205488568886972082309227321763073198037743383421700134167907300984076277130329461431761160100815153437291095373912757222360500950581980664112016270245559703219871643888356739502320531127797335976403187465936433130015220650727578177627255905747314759817820118464189936664643859734444551404825518845048176945767028991358271876013501790311071282332882675710819738205653113418799796198212809985200004419761454214477723257278680697561771962428276520795741703314577262550509915869823919171660137916943722896352570005918944032976642953983027042031971380289386135176366097660362582018837161939120566302808522104310489386188055612938654041011541928885132669654043094563259921472060966735379634144232304260272656901762937506351887369214537802351690766609634288527090774555280547867714742495637096920712065885706535534135235503180077258966082742034119217728787710626269087961340193962845539068057402627550814882310549898737710634326717361441028350882044205159538606626508042482254951097733053666875221261531721336193145799003200894464965471711001865799175110635273539677777863195932287199908726730671767100880867257838919137474762566947552574172424691848924178273266493121875454729285772526983494683717247803236667616545507472370855949817096569808666870459501205304718244619598697492507833478636363901595821531936423467115727354276984206433578355069837380072049158086429408934559469786140724377578307540177107106234431523009428195253)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [2834731814660476320131397517227286899879181277161601554195318936251854265169566169067659362234426332969040480278644105219,5137999143833702283256086995358354216000890213934418527758559667125158993259324016343767630102597853012664326,37731557207405214464415110272936573208773198958060887267827724816861201023948026965287822014202972406270597898252,309096916643063516892488583355896407726270045864434788497040336328329889181978125144638506482303127523381445214183437,343611360027686931152521571837562429564,9321351818670950880618654334803738543119210545289984048205419762428616617433579516397289087008625685319229636,5890266689878546071240880133432724515374862325718218431711847116660156563273973441885532241574928125056360689,70273807622374545286712462699840801940332882724037012966280380187316008395379479205326505231494783218,48253064723485049415605290053080879218190296356910958590713381754214208159036535269247369476351300091566199251197,48253064723486416547640469805743656652139174578608971712896399524733661580976379211873607360640834226517100831005,10714332692948020374505060770420529902516434104439421819451106432905489221046282897145364956160290,388068582621497687231537443,42269215117471162128214846781694244,48253064723484227494415861751950858097313083640886187920134052305678331568389359002152827576211348686739093954858,43893620448823244052956347889721644,38483127579145903187666546136301957680010734440880981348032331638867047612732729319300041210103137359624327504173,4697647409563708885213201554070850617156030144481055978181540197472275365267479141148577319225307731543040302,38483127579145903187666547131191264111112234885510410380026951703109650062309681640384471547639494420341729632559,4642603442780414428336282612124952991254728553114460749882925583516391575788643813087300545080667747752452400,4697647409563708885213201129045334199377101752284786973171775134522295811444549902427885120451437380231078193,38483164279609263552910184639284749510369926279175568601959980124657004454111228951710711480392697312430608458034,38483164279609263552910184639648999927662250479972967709489389919652455736433505111945426307218741865906585051443,4697647409563708885213201007635939128980223056325526339742399495474477649704430820288134797146425995202502964,4642603442779947168934541488273897688563205895285041357477594861054832661816387302251867764894059716713488693,38483127579145903187666546136241241866434969219178241054901056117008369789733331358264823547013420094271367782710,311559843047482613734857336082658828491712278182329423313904810913841409872613650831003344893295412721478386353021239,38483164279609263552910184639224041107487872245709335417371745158824429240390849591671592342588356553517945692472,4642603442780414428336282612117542297543540316607352206842369557413782296770042816988775259704161307455496505,315253781128363238913364345944109545965411287727053942182885247426042829958857625717996132910798204760964296029086010,719026695541814705963721432287413597579846716823827414822827848433545730995605400629039188505427034874219,9321340619400160312022358452687035910426825746160120377885255389062160813540550615637318624110983080688329112,395289106214789524812638536114838562555414907755814572775124145936156757721355341973444713897019060949264297822888363,5890266689878546071250330064170804111594786750410095102167417963525984262994751744592242411982291157674729912,26527402869651668745137758093831611579273137547361679830794791004865571725974362225693677441972380791379933616666821674508778,217312897488353106669547612080932966885636494621234418352137804585492263447823594297881584703390732033787026727454229544321524223]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 35083188050168806201664428186378075898703020108914569136668687746810696728007578617816240832459251389441279997468106071743366311352081561506431313899121055033786351117926064245207099793812887177346393524649000859596917613225516387189683381512797319555523675102317879419819526251049852727002979993711873273387450620188157048994457970400675740068760489030918303514028208481086248935737979363680352980289200078672232151149585205365979778429381742176451566854778586884410078031362789725796646093483539710455468498601622775367012673579794901893650873624073573751852876711294526687071719054384731164415050214209742756368124294136380646851011701204399210494971832504365474784155980677807636790225187410197792400567589952679566734820340834339003066505274625582285836533131795720051218952863711912093659823512376908283082279774009086546705597500899898845468076203951222829924275617978595936135455337791569115136722869360826503551382000467882847282270580792913413221336581022848229761811793980785366506739298026252276258206946910086602919114018304553296452823139845597697764167004831056744476097261773164282162613571759643456888468727340748654036755392052342869144045609405987409031556568361668061482783764594914056169926667559240128776068209524552539551318483329905671558322040718604910502462972652620406281869621464173101483246556170599796982402255300364225887136394781603557215538746634762026405721172338628860315441854583584706765920778875362323050022678884520136821572669364236189247437987845960828331982253375841025667338744835768394915134586741237256579018200239190576975337958250276173530975124466190499654916535539917493851932769652355993145571675537122367736703914370932387359229338512106007794514546998108205489540688375257129964421481402368685516007630635578005697528942678196079541342975566617114159488875340436762277504177799041205337152578124281763057744971417080456540558087209269430191173587921461245226751376199525465685091477514031656643115524696744856169209040774395726677677268100387850143156649386532398976971386803270843456262186521763001280559837753362990083010631687656298390242313693541184091392494533372853037487595887705576838246252414258086852089583931451636742511337843501988302062949230990282476619457319892345891502219726466438228992767454173040425951039899773938567130117725861595009900197557187612944895082952883376249018720388591344003381710527398319654742441683142844002028609663224724348431589908114982974054849850271377266862770000415079261070660018910332996049536942358576758544884443089742418879166070624492077762268963865669130520507514727141630428896544070396985684423427249854317568466342758613385274142800947364131935911368995979285070214784961703388111637159694211758350606406717929068742676708206602253380389382892049558874838574584223218627875090087560791002284931544442727807963523568832103281904677806298384212987906859640858125186224629551247866872009157277889)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [74556741650555809523954254215451844074131056204458524364557832025119637079284723454626647845168872100250796532361,10128652132228665484109366193687544953640112007204989197863238087329911095392299473990784924120088389991113492,10714332692948202877670846889364337610348675590568258939752817438909358157270722402179126149620624,37731557207405214464415110272936573208773198958060887267705119180704332126538430728239133188576865015024630997905,2824644901074144175255734020863364500237765552094050696383933690306130699294750809989892764920462728625332540395711734674,37731557207405214464415110272936573208773198958060887267827724816861201023948027695454567745663107668371644195731,42090488986285689104433864665975637737479292632550756579398120796377815086488626446424848404903917148779256587168,76360514098552429914413420923078855086028796366180369030782027304771150996104663801696965129327249759710837056417,397742645635668722782938021,4605902983247370944357335132566792287342182848114631194600613705495028200667196068444067370043521247503033284,4642603442779947168934541852502071139067598659054947821134642068743068955760374236181917682691435431362405367,6037050601301910647993919924706547462448030131751680517485902773457892753304549784864516437535922508190032892,37731557207405214464415110272936573208773198958060887267827724816861201023948026235022036243158858500712540775423]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 36750142812172217668242716965321562228021206107764147244813905164032080788996924492799384462752275192691792002074325009351548848627155763269674275947491903022466301386218581478967610947707239255616498790758201444686041577345965024128886965077745345083339442989393757370122990372812199251649947383443791177571783686117448749837790985304036827564119717760615084237885093241102071996415806719528100440393982049327826204924058742654350154789584111290376968459070149036042655276559247548623561931256635889964468719731109162588218851992527004399933746835751316678792647219762385910965818742014703865789907298167490625605628448176080678777533151660128736917155024202019216532229431026016998160457586279723826501758696345170534078852015020252607760679035593115719095145915069776325950034747432693025577707943812674320247308335617940024439181430885264160275396518712746103680448095960413589811835789368273653382089832908576127929837096010649224777288277967192665315360770565047413737062436294079623001634204697048525875597268584268118106047490226256404135744883924667468273300341410738909090535293217044373449707320159309744972805619758215248453645211679439303925305938633677799801283243256705252448655258490444549838330551275885079067107820839403348292937879859257299973943918805903773354928369623612284178523848692123212132362032835615012658461247755231051382899437633026501660254443951138802831421260262868431758348234682033313945917637768690993146192560343949082298723330975527702347355343176351678666545182619676448321403159604040801241451386585483045072821382015497222760596178239553515388903290408236422690084153324789852948161151267421034475315470656642459072856322560313165858406609818724617392027861477591621762221194959958091954445980146851662711420190799557462955894057422310199995143933589433378901195845253710727382793098525390046728059081269410049013433033101286737567715335133942466832191947393476836530300789153097877277490594899922348987946494818908230446664805834521407667744641024575324919958445663182817474143619271767170299944074915478871265834752726047416222322369188140308621957777710756751891602534735621504037355988353340476292586447458204440078953661602850813597380865164253634185924293401417884408929911798840980879919637769385327371823052400194522624544855844387801853753100174477550310918068408426637958855367868718067384048596013661313081779804545603447509193697947857223818875486371258739802809720063933215355464929585281186359316397573960887175435479514399183035933892064636002041458162781370811237144158774736263781755116171947280522748602763696429753556635907890057841536844881566080111486970146713819484861038653698817550847420647465527392492290987535746148067930483787664514321629137105087151839034633356648305769224159556545423150980415442547972727760304419941709083004478102370805832)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [329669314608361218967845431165408781362,4536115777825301100790985237729,344805285775652365143522219343672424345430365245855797898429405554947595128753760985094331655329922927881642506822882,37731557207405214464415110272936573208773198958060887267705119180704332175542415365040195347157618429684812457188,68633302739554374054018687668711650442916607572131852157426921076056107223649731880717038377754535141,4605902979419581843800672640739327784274072138435166902796035056238321798771942892926289597897618689362076972,2532121941590970019195269521997017602777257627298629077303029693372533714334210630731943809346361917093825855016333845805,309096916643063516892488583355896407726270045864434788497040336328329889182054358365255808707292611807846441905399086,37731557207405214464415110272936573209678155952536977446017657209204046368157548097494759960352110033548160902447,68633302812897120650789942068211013375035692669619233756536096077804056534732252538779013548446164272,68633302739554375996969186255465874349648639031191887791732912730902466327206102463928568314247357745,68633302739554375996628282584285868480749601283101277364757947326596349671889975524550595094167790898,625545331495341508046425854405403893892575434699296234482948432558967476620633403073718187072112352473005011652158771,562244016509688835981120033529023082481015037859755438045772597259674585550561553582993585773358165894452,8378088713324508773829525978998645653162784923479431752649032121016702572983598908160012898641205,68633302812890158125480205055220838023561637177857827370424933209759890039055748305820838081188701494,2562385147830997679816124792055094240469231236368609638925166870654029082219322094785907919012654486345054800661740365111,76360422354126933962368345870364301752668415541740806640093448944758975970740741108984221963305650345036751152440,620620080720792194863714501815245048175276906015186283967736233447885535836811367062727116422178922146300996532413753,4605902979419581843800672640739327784274072138435166902796035056238321798771942972154452112161956282906027322,651402597448274785330522296852753163917269243184469107312505345857005371863297311473244896650367628091347879915005243,656327848222824095232057176865271115642904210593277288145998882532536087084734462799671679932228242546448708413793596,37731557207405214464415110272936573209678155952536977446017657209204046368157547854105848343899981730013960578365,4697647409563708885213201553989321225646716218794986568104344200888355104786497871575598127966078447839716671,2562385147830997679816124792055094240469231236368609638925167473329388396222505837441560354192176572147145074859395097920,76360514098552429914413420925446542095739279420602665840849228294458566792751525788297267884724483384515590464833,562244016042429424292074296965249973666268571586324084813969123075967016451643279232909830458461290341698,562244016042429434239996182473720390958357208440363032715050135700760613294050718150213399165327126930755,2955837852689190050628868616160204281463132755285846482009858951064886340949503086549815674421811318557661953570080809106563108283716,312791155741088583961929295905162871151029203658277543814107406621017278163712806377450774090238600384223705538078021,37731557238762462776175290898381845300589575211985595438616186523672116713829434509302315611548436350983804659014,620620080720792198691403270185020353156661677529403521371314604606584066420138308619948523794765810301964311058294087,22478435060809592340695503739589066864003297754173023560272822831091483625128235793046940255170287695062340631046892724266312,4697647409563708885213201129030501051268481955162694450459583372861859062130977597741633497580766059200357705,562244016509688835981120026118329371292778530751212397489746494650395566949565455057708209266917868938570,9101164752265113446907718918177903669086204696237006550231328951302359149458557323355539855793594100013442379,8378088717303276827369933834283284873433831551960709197715370091625512238168714789069219375981900,562244016042429424292074296965249973666268571586324084813969123075967016451643279232909740382070696420685,37731557207405214464415110272936573208773198958060887267705119180704332175537762417988125426774618303849830655310,352696994632603820068235678191011996164631135922464219263399345841080984980415808716546170417381948894703757242603789571315574095,562244016042429424292074296965249973666268571586324084813969123075967016451623472192281264374062904354128,4605902979419581843800672640739327784384540521549924004640827296045415816425481876157024841017662423733216593,2978019210242156569505495929633348951090624251888853014611222787709803311412095220092832207561148313334221863214088257235793328842066,76360514098552429614028016311926601714058252970309557796650346453205766251555910699950287686324299901286301672787,20991059131031532993053694296515332017923942288331650162074971941313433392587192861413304780592810863993043825255884569814356,171958756401410318279095863677053599890832935226012878127718129700027230440683454680831138709006142490133266982538282129254622549,11539956796951374457588558358465929955784355683823457128169480279047096332590998539246285051746296957302341042049771966918956476868437334,4605902979419581843800672640739327784274072138435166902796035056238321798771942952349829925693041088160441687,4605902979419581843800672640739327784274072138435166902811001564558252078118006489348143157057104186647356760,171958756401410318279095863677053599890832935226012878127718170144885553085274257984071781757274607444208946817008970706773452121,562244016042429447171432349733326185759179767671852510968065297173106596940953444258797699315632087082330,562244016042429424292074296965249973666268571586324084813969123075967016451712613547106826610834329937243,24032658189010966876518700589336133720994791783319599051351743306693160351208418843622041900344862294837279522020883850910819904265495900,171958756401410318279095863677053599890832935226012878127718129700027833189578609768706767561670562054082345443726186205142951261,37731557207405214464415110272936573208773198958060887267705119180704332175542415365040195347157528353294218536286,562244016042429424292074296965249973666268571586324084813969123075967016451623472192281174282278879208800,2562385147830997679816124792055094240469231236368609638925167473304862474681053865096469054822986759638584566985504433505,620620080720792194863714501814747664230464237318997435486404824372819247110800298965926613326147958308529550494115170,37731557207405214464415110272936573209678155952536977446017657209204046368157547854026616554017800608587601519971,562244016042429424292074296965249973666268571586324084813969123075967016451623472192281174297672310433124,4605902983247370944367282811440801819446151775884535523743161481477357621484280304666230410383873090198283621,37731557207405214464415110272936573209678155952536977446017657209204046368157547610637701310197701478025057641830,625545331495341508046425854405403893929628903255237417018491147761747607133679798166723167564738779355537213136938343,562244016042429434240360410647170895351120978346826689762257823937054557280984648200131196541041775846760,349989061468249748960034079113975234169100754709858413696981600345356086357757104991682663641596598852981918282960639144497358185,536890065983082184482100170013555869887356260618855055137682839976322435503638718091967643498000657686791714179753322,285799435537612702230394084892914165100,37731557207405214464415110272936573208773198958060887267827724816861201023948027695355527705488833229952043296109,38483127579145903187666544146341101021778046143348831794075688195937924332482027510136429624249229564323121177967,109644420801013191209306837692811489026067991692815999513912966154554614556750562265904971835995432434,20743142941818686116876825938684312111006346166857185028414167168653689833330857969935289939240224952122035323964851092563448,562244016509688835981120011296941948916305516534126316377694289431837529747573258007137456254037275026937,44706442011384557693663040155847639672689691773904082323051271135864324253060851376032577498378307661580614490870162298873339,1131139728102530680707019460972226903163901574443704272828946959348428278906096968759952547431726817846781,330047522103732358644606463]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 6195614648435166713880159892032740373188182484647388842732172545245899555138462952273411373236765908282312969579072320704599938118689949926952729313071697744043428687929696272567840326121960281156890046192573450058426752739657484458510903351909273314872087541228582561172780213364150816730038879486766886776889794793336775514521379241101852372714508123033936535432350510873332951024302031322774226236887269995462834969114471400727867038678093740283261929034717288076673564766518293061733493106690213840569669668351852587871488273667051337216555867722427910753746640999530977185260371873168715422999378436647866970619348466865971071949604214231683443680181650232553004557110014578971336855633868507874726998676650341287514804566876256592561658751640153777484601138332155964668034593102040989593281710422778016846362076607363515010178831038607223377049775627207204419734541080636993675383254290137516626657861657329412828440073350018366504363328263634880586379739824779012533755081022135710378531903382782795248801431496452318026517299934091333720149088687172308186421915227739950753345465632196264153138657178441438430836436664510246716896355487689547982632580342076062031565208970252250988233775720209651592811792291673663279293334229522756606162768186158439682653533115468557203873079135509307542168699059983382690714336208032086944403112300395727813198720301094708735015296550919833807968946009788933309375698465745214971118268893320771263598462388162206917805015820624377567074608478955511203859980004171690842608384957715070091299539318106846539151117460778099443912767813192326773943228449376588295640995082603303594592779140951435093895170664778871068155909699176709876163684899178514116811131036032737402981245068042022330590963741815591904824053213936166438642191423468073170150289782382857584430966905406031173892878405125728278554015223816383611037488930478513019119757072868038248780474037527727050101686734052632035254873202830525203799027594181714830565528568044835412036234565276196209583099038662332786148875705972432947845069609308210867990536580243219659849941218242155124499746123710412148196829811475932628679879780065031063615917415183593049134658980643245845018124116986930375176701741736797285230163540194588198156509295576866371647006203205226351333829516013740808237368369152931379197084517360041659365872602929451408137366166606215542543420479911556026216872555349407967885739541628295490449507313116036983840588697393000805148565582898249005440610349696962398389510121251114173460896138963219908471854958970075566876835856435101286709028068683330426899408351040325143824001941922946994870789725522187018748287185869572487944387731410741888257389973221189690001355575029794978414767939365306818722731493703855024557118783687154316252392070391142664735120820074380375068316829179874618282626295104700838034469332974594180143215926605361166103538491675790783636725357309249488966690605176558391898960726989190914527430465787706441737484321174533030006150800872644291580285570398037165977514002910220970901547172990936024023823092171009068591711557826279530253421533749487056143599696948950884611765695594358386299634462)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [8378088711829442498805968190423676618704768977594533359418316162403605936191459677228412356896256,2562385147830997679816124792055094240469231236368609638925166870654026089063968841096731275379054449186207359583255635523,4605902979419581843800672640739327784274072138435166902796035056238321798771699484199167379846531570747942636,2562385147830997679816124792055094241258470119324144386826460332241707836284977449316911412466874384357036033947348346605,312791155741088583963097479009535665656372224213134819084309533065190794172693797225834581758302912717071231177828078,2562385147830997679825694548046116173057001262563693611444373133177915269999649886964657654798729159379235382619281663728,312791155741088583963097479009535665656372224434044622074941875542692315795732650965617343156600363627234213559903985,312791155741088583961929295905162871247371840737810594095026896025599101109006036293324859114441604411019341743630066,2562385147830997679816124792055094241258470119324144386826460332241707836284977449316911412466874384357036038346468599540,312791155741088583961929295905162871247371840737810594095026896025599101109006036293487158016233145315012710158673653,2562385147830997679825694548046116173057001265277570635537522174685680412139764717021352540739820899394695652194027415286,4660951431708335000429167964941439112485685388164599419330463488721608637722635722846384614833762065950287607,2562385147830997679825694548046116173057001265277570635537522174685680412139764717021352540739820899394695652192416802553,2562385147830997679816124792055094241258470119324144386826460332364313472076381641862831676468396735688441936333202630394,38182514128550852534415197254048202056563945402564769786990587893749890272095463414712507216118359913452093417211,1674864454005373585503641281463206587176295319743204585119906409925832069000732616551741988433976451176794417044032679239134459569916,38182514128550852534415197254048202056563945402564769786990587893749890266648949430353938817170017210116373325566,312791155741088583961929295905162871247371840737810594095026896025599101064388210348971713009541657432864067699189503,38182514128550852534529279226987526381361116732451581015367437461232258188750116732510790087635543297583713724162,312791155741088583963097466780854302011875656029049340341561284424691222219113725150125653556786368584855214696277763,11539956796951374457631661217696701675856147329626212236589836887025876338103322399724473760954388825738415155362819561607116511177189124,312791155741088583961929295905162871247371840737810594095026896025599101064388193733459466796301705357376634786785029,312791155741088583963097479009535665656372224213121339110975957745293460665150287410497763186091642430830679372703494,774433391252485403091103254887297329628219413512204703261100579822935184893419690651940045051827799021802347912467696025841142864764673628153613,6459054346643983473943919831052356293899711647695348455031410839191911296545015568586184197673302919835920142,20991059131033336728915471490753074637809345009797567123949631510084681554126570523743853807691529389108261555040941309536015,627197161112512485749034057050580348632921168693166324189277303148533237851815762616369433213562184115986,312791155741119941210240986821093169008587273249534805254658072072135408465122842596154520752201746113500990744405781,190235879742712324389812972088878185416408866482091638552658865310480344064096018428388184427314453946575954563163927573977736986,135891329365856445244140506827872745370517829725930785470105527185485943173783283146584150679033587483,9119512741192466435567081480578314207176861387923334692967392587778549520658335670769172388892996197603714852,612000591251880306118243256752609550112189503914003660644557052452759650091800114155165392408039159007407556243072872,562244016042429424292074296965249973666268571586324084813969123075967016451643279232909740366677265196905,74707103424301795180449630228830870292544685261362489464513985252970409852752020032334066614048881427840623552367,2756205634712491380739223620668922149608719014617573651424833173759174663273341950889082859686916338213673826931831748263879511222139,1113221770165108247021345665741713734010765661471545890560782310954962133523920116137394194230017142138749,612000591251880306118243370837069105618574994871858424934032671392835878267731287356940687408423502889176281064253364,2562385147830997679816124792055094241258470119324144386826460332241707836284977449333528385135715607089499571181777430464,5013508843535403467720649026368722346815976251210928578717834408913720417802470614778724049075648206573628368234817365956,612000591251880306118243289351650677101559600094473022630074730827701886567318893304364014550269720158478313866766327,5013505149296562321231749725239448733422557883231240424782557144307100495026007612523375222162087182268971286013040240636,612000591251880306118243256752609550112189503914003660644557052452759650091800114155327641776510288737933365872797695]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 2360001492364254301194034645784682051250347922411471611643022633200209911724515995451250273779616332905213888026559562613360552181732251503511864646849468922774862579556458275810005055236715793858202311591590124420040533486866583171524808606786808987310478292259895903417044668457281703192349398061343764937100259768818264951270956011443210241706771750126062534724808157064532600502246467641835979761432710501550529859831833000556574035721969348693884904526662838441507012203079917402106383955962883422917465015569524861831495112077369001040246843293214642900235797627495651059616372989306429734211475052358708012520179718267812224557315452633978298496039292956416042172256267831950861971630313159300364948312875088767270059590782603580855652411749633530476185532055804376234705702405190996896264331241690663312828978966287988043452541386148736767138251553919521125358101991752426451916625860595814576720868247900072654012114382601234359393869264315890602107398739681696327704109737336515805794875725161391582879555647788697053790171888409228061536108371061074964748699850572241482076866728580857710388632807416328912190314127583796973091556858593108224568314723460260983164937912791979041706302787688255066031680267015120496697035447491127303054165049835068095725845144075258051890414022561493677900075253558555632403306660389601352480637096428954728610607315740777951989148260165331020408850539346457588768287172112059471765843856866859830472088571570088224163904815669527648317675895130160553421308596487262457503939809009595869021189314137463137948043287977137036353114950786279076830243450524426910572894181499485039982533464321683137058893657109833362791566309395704377147540111624978344460979928503703702542359156074179234124778117655675535353097376988057071150022643127198284373292161967584559171468554085016067995057611979247276474312758445965852527561871198466421493431719231096800883345460054238606358712739504520207130510447148292367457236734411874751824293744894053776578573870628829456097984967063829100838158993807668152698702723320225100931555955711412980679796973722231885190779356520132370530709172285246838660326322823861297883768596429003361936384678881924263165447147996986833156959808882518777437435405624503316098384364710346461516829016485115835359704598351815302305254666315172745089817285836581542523698092684646032881734465100443836852708256999877028252896278990688575670718299981996848911458609355278076797228485180201762260347215376009606969168359439308027529096558130021048337749452256487709072671986345596232460546382310896132583406994244847316172026207702289541670954901029507528796137572654097940349165966423101975476458852333481950205102805778201263757090887871611348843112970920308603717461414501188732397539466144911137115644370883923294893421047961331689764941452270470879803528405964374351152467822858243851836855452310424623337066175405756018547985236600036594311955333686256941717277244026871239850076619707173593965877442936840167110151287651086255346298648559376138)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [4660951431708335000429167964941439112485617981715310687150644487713598383402256340290810639302167265135405275,344805285775652365143522219343672424345430365245855797898429405563927061188514827849761434865252070276983166569916737,37731557207405214464415110272936573208773198958060887267803204888207346802214293412853417067265072580315928701250,2562385147830997679816124792055094241258470119324144386826460332241707836284977449314917245865505623335124490760338123075,434691112411177270846533779572125043338268520456605098109686449892362613979742839557050229759208284082573286941239623,312791155741088583961929295905162871247371840737810594095026896025599101109006036293324859114441604537128928476768586,37731557207405215098625900595332054489510651312226589276148706073614223823986537088507356406806854725007646501198,2582562669242649709599590337261396382012727206309481186523318586717569075533892914121177909311667237653616507372995455311,38483182627598191940786495552306732109419961977206233981497987454720294849064968680621643611046144721373471287632,312791155741119944218111438770005720994688725893714631004685203677403916956283833235533170062111488553590129634158929,38483182627598191940762051120590718276384740628945321443565369833996303614057334995229391035448984680899270519122,4660951431708335000429169665021288986614062931457260592117557189756680232999640969391690696620178017219619155,38182514128554680490401978731953759355755196852723454760157354149644501560010328578920718723406589724788596517204,4660951431708335000429169664873063351704054877207214294675356958249276461351250734931983936972390770843691349,38182514128554680490401978732378592194136484886966466207043309458028783698309667882260877758185574427692187625814,315254232085284388378622598387572496372719784006133842054421388768938334857084726983829724367191543175098389762255191,57140434335159059620572000266860186793239008654378822100881397529291353597471493064654074639754943609856528618349798029596168358188552226835653039378956844114487725,568963797815901823856312091086445776912230235324517661018696003455251296266495530792303733324033996990915,1677031148742571843706129690780564124740036,312791155741088583962162976533176362157380056148930081179479373977886550108353688152049066093018960139047634089388494,4660951431707867741037373852253491030813198783213648260045358592841685982000268179591800566920078122310281679,38182514128550852534443722223222522442728007016651187587662180678577139772004211657479421378981920751901388941804,12687639806138745538095716250716458038261853377357352967574855766854293892839761670309301326071179407138335951155725250929374457162082495956005267967]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 739691974427210332812924466633861069469383605690230880362585685760934954646950004094904925963436992116495541539534013436243441520909671441250331881669027545797693941619378538506745721442891733088096233693819345224562633365963374263315195859553704141582479266644043639597410184305592029895075609618529399771079064977084590345530006981527788801685891507028964724988769616600400411625964682943318446024178100180533014305724829992241928730738458658578620955141176573533279476891308383995206232725430895908102649497005679168914824616458463298679909778932747260264791725294185360255994136541585644385266682740274216496156512803894454275831918429839002112038908596654212780503211276300924253411979037497212510693041401578497529395495826379661066116165538914093086880310483671889265277078983202421744017335996340429740167244772862233817374259631790022151373610886582119920150500521506862978030015949812580082340017960018678930021310981714871127894284067126991714365620372847549361076842754406183683277287880560785945475937232122179892092113473636478125839185879050625393864844139088924560813743244352923271766361497270508063302817500636166887702202062227459861235050302019541948785324570156566454928253666822881077047717424136541720727440090776754373755849051387925352369646075752154576795020877782913009338930056189711051089050347058257018018210363271916116109070852519181757781242170223281446640571093746575211167715722079965152637448202860260407166692695054982314366333006397221581163786509900595382209348288911312979866993102440274908802775867086864960134046104142057578735953620258754496372983900764479174539805926736413251464068837163790755268436602842890883744438904786754908275278812465321957465355043972453911715069183038734117772183081886530847898649977980872701449634939364825122535848243291199222707499189053371733334913281310060400333307575348590777239049067514807104835029838776466841338600114352983442798584624722478289591493465884586255054353985440283646926332211795522016345607020342606645104226699249871358256253392552109983446551411617007546785570508894953846877748263844193393416067279468162465537312852722429164470992499248258686103460169755452722088152238343669388715173635252408643098221740943542199389292604670746817484463851239561986413747189013861567059413959994336181889183802133008398044139246956891967260374605617054263607149812739321600061219264233445437156726505287496606618864751194698717540562465620564546675274739145712993384208754708029802205854346554408781665141111969602365630474386348019678810010455592738314097428251141432428393645122083409936766465878910466588038003458545049440429586084613436394281884316299515284392911811305158797278865409124015928323464152279931406907503117394151366921758968133168884980226832831554233786421208268179274624808881567267804623341129916561308829231586374588469617732573363803440671142779127857828325268421)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [1952131423417455082543748780267195828407315613189318287649027240675784490083553716191461725146577610327373018223770538033606855600655,568963797815901823855097923028804696242905571632752961702044499180843709065713123857700525853197247556141,4605902979419581843800672640739327784274072138435166902802022098498491010589212185883292079818150010261973563,312791155741088583961929295905162871247371840737810594095026896025599101064388210349052842647956264114544461930932799,312791155741088583961929295905162871247371840737810594095026896025599101109006036293568287654647751996708499969125036,568963797815958862357076167595390516660842038783607261615068907191601365161408219276963383710727670966991,37731557207405214464415110272936573208773198958060887267705119180704332175532444938028186173469246029404200610520,2965861691282077146949862162680564845833247766498175812804957395113478333298746656838155894818885577144091631525172456154,37731557207405214464415110272936573209678155952536977446017657209204046368157547610607985912075798333818950232798,4660951431708335024875094746889392034094638985189570874135698901216449952219635780823229679975280427971750623,4660951431707867741035384559307851884244577254221060976684956768238496591130506323684227928932027988808149731,4660951431708335000429170150540286408136322584034823655473289320144617095743228409852907539212818663702899428,4660951431708335000429169179205840295271787124303870243713835998941197569673467783946702669760676061098650341,309096916587952357766728559852893808491934962948176837080172833306476026820744204157035285868470491754660506324019946,4660951431708335000429167964941439112485806707924601597209539490289500226060667090028927635087553749498047211,1952131423417455082543748780267195828407315613188893328829757819435996947969626003822976811652694829654244357531318234579475535866605,20991059131033336894060815506313260354848167947620424423764516663113198302445271468458981306993880541959072999467941298809584,8403941173003664447989716940931809838284762945960692828370354856988151914958110028023664566177141069638118137,1408686132440494547834165192218227628412017246953656552411020678217693342836789488093168047788821754131129260346922820320188835146582,568963797815901823855219339834568804309861075869274513428008355977413110688429418490658085307014510128104,38182514128554680323515748445498643191213416413092575421474503398308631719940156240987654535773735332677744176114,562244016042429424292074296965249973666268571586324084813969123075967016451643279232909740366677265198067,38182514128554406917175150569129609777740840277172297512263975553278952250833797727612136904062262657378662067199]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 7616200263777387543159620271941089234340470516935520416976455013263536321943061923768805588006335801944047319391832743546558234491374431121149450646374686238146065872103517066963066339160772818742789013187627693496163246802049342187001283380947927511354324844954080841165772917651408066241861595007837933761866434939086084559485805838092945756130295813507627721966270772313067120203458293889599962397148678660302965739790775168961169980787369201534814261946951685872752779831477051896457131746332951051852265729894648300992558068775316520322590769675697339097430158367778404815619038102186330995754665262157102370820541896953714949069928855523040748952025593797793122216752397523070461172170130757868939955491753506673909720187239195965390825821445711411174685935084398272639697117609255833758566795277140065005638927502576556061974577756520472989492696399712442654408148746234201807814202322694011226040682678380174065093206998702976607123653583131654725656185131175167941739246161779757522123562846642406480813134057208869175975331994452190716014041375069341022690108102728369869028944720385384250369031311734608543595642309280266541216956764713311543452953848300570823939218571588294597050780586794731034490116047792360694291200818052918534287110994307370363524542129983787051369252989558529688260061015547706606133724505929234116077334047974790038391956087764299677878955281557944518822461226711155611587485872340896523192847779058554658848855995073418537067663681119339890039372629058502519161935217366459150524176296969994835148890284115648201292569203710358935192352498634060332350244728416437550929539843346430251917890079213911540960432823641958671805503527807384256397231191291618945843306638486100555730440149934100230242250790092567642482263960720401489352719678452747047704844941983195284404118686977422389301285223928510009221513677562589823050831691642534118555036922228170774231922319860374111049437368749585866620730918115762179541400342307732529380489469352709517251984370681491231483256461257702595757401864787164421229187523409695315499862378300805242022409753449266235514648963388982038776386113566738610384142237577679414074396063152636945178983004794309122709477569173647457809310152401567211949990524972408361427424014868554112034717513482707525438376611162253901332205629091794145743701291723360919256982375990030625181572404477343678028872548565817445123159081701858967526626575681883673892183993091975880629571966585652249726849822552167187584397495348828185547830507971131908901922032293925032459252498602841938065066042804382227200680392136082605039459306736915881973193726102777421332357340871399916358298324459424728623568249083601055206624909661422799939642376052789890750589831499687371048204724998650428540570565092021412012608946195748603238287150153058064977732732479116542453991726086240766903903270958763980426844998227626558897054240555189459399684418749968795511515200963069985219593203099184631749031073395574319516849883282322942922357729)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [8478221264718500135163558540718087740373969293726138071214508255720471881844114326373837714861320]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 265 s14 11264 (Replay.Compact.unpack 265 11264 1515194082568129182518770164047820685856138327595087992825634270475782070357369980861632994614749984688132016988379132041495193238189120783044553499835204084816425425446658716028542681079537264683760832064661196220801934035344945306280078526778750685049690502292170123612221465679077048377292194959490386001577931824224027814263812045435102502261020315389867028517562822548017168791326628264127929878308837538830068546793713509232246265297705524085627689171956251236014902795083748553891155492564025901396030396825723110921604848191917243153792244568790253617646422871872296093041548460819950101122495702065070808735262895735196941351561564646174311387390799622835739693303027923767893868994871877530484161949510240334407829958768278682249155411721146844281052175117981620471920745702750084258492863447409089749709109016297161310535736277733044400889681273108781388718210127289845992320494462653766577599637463008147869716495643744717181144465776015519398327308739405030261076812869746770093234947757339718136562185009134017854453039093122421995566978251495158954216766890436741393983418000750381051637227911765091427563295892238622323344542806621505655441798046789661138240022742293022444046165887603089062473741493659292584020950225883394164780769699006362451249978547379508605651333435685761606719164221055745416690603669333253230097057053859433414270233186023975980997183770417235568337283941574135834477915420881485478337063064732543255145696215252201088151956487807727489966305106634807568543688)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 33471151037801232743981757980211279718963190415465698761180146889906232492040 := by
  have h := step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c))))))))))))))) 11528
  rw [show get s15 11528 = 33471151037801232743981757980211279718963190415465698761180146889906232492040 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 33471151037801232743981757980211279718963190415465698761180146889906232492040)
    (b1 : f 1 = true)
    (b9 : f 9 = false)
    (b13 : f 13 = true)
    (b20 : f 20 = true)
    (b22 : f 22 = true)
    (b38 : f 38 = false)
    (b39 : f 39 = true)
    (b48 : f 48 = true)
    (b49 : f 49 = true)
    (b56 : f 56 = false)
    (b60 : f 60 = false)
    (b61 : f 61 = true)
    (b62 : f 62 = false)
    (b63 : f 63 = true)
    (b65 : f 65 = true)
    (b76 : f 76 = false)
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
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 33471151037801232743981757980211279718963190415465698761180146889906232492040 < 2^255 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 255, (33471151037801232743981757980211279718963190415465698761180146889906232492040 : Nat).testBit z.val → z.val=3 ∨ z.val=18 ∨ z.val=27 ∨ z.val=41 ∨ z.val=45 ∨ z.val=76 ∨ z.val=79 ∨ z.val=97 ∨ z.val=99 ∨ z.val=112 ∨ z.val=120 ∨ z.val=123 ∨ z.val=124 ∨ z.val=127 ∨ z.val=131 ∨ z.val=152 ∨ z.val=155 ∨ z.val=160 ∨ z.val=173 ∨ z.val=224 ∨ z.val=227 ∨ z.val=249 ∨ z.val=251 ∨ z.val=254 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b9,b13,b20,b22,b38,b39,b48,b49,b56,b60,b61,b62,b63,b65,b76,b77,b80,b86,b112,b113,b124,b125,b127] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1.H3 := by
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
  have b38 : total t p u 38 = false := by
    have eq : total t p u 38 = true ↔ (∃ i, q i = (fun h : Fin 6 => (37 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 37 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 37 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j6.mp (eq.mp z))
  have b39 : total t p u 39 = true := by
    have eq : total t p u 39 = true ↔ (∃ i, q i = (fun h : Fin 6 => (38 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 38 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 38 (by decide)]
    exact eq.mpr (j12.mpr trivial)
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
    exact Bool.eq_false_iff.mpr (fun z => j13.mp (eq.mp z))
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
    exact eq.mpr (j10.mpr trivial)
  have b125 : total t p u 125 = true := by
    exact unit27 (f:=total t p u) (x:=slot 60 1) (portPin (p:=p) (d:=u) (t:=t) hp 60 1 (incl (by decide)) (by decide))
  have b127 : total t p u 127 = false := by
    have eq : total t p u 127 = true ↔ (∃ i, q i = (fun h : Fin 6 => (62 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 62 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 62 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j0.mp (eq.mp z))
  exact block27 (total t p u) result b1 b9 b13 b20 b22 b38 b39 b48 b49 b56 b60 b61 b62 b63 b65 b76 b77 b80 b86 b112 b113 b124 b125 b127
