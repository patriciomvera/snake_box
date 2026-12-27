import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1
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

theorem bLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 72020360470531) (leaf 72022507954179)) (.fork (leaf 638797008801739530532833755139) (leaf 4210947))) (.fork (.fork (leaf 4243715) (leaf 4268551)) (.fork (leaf 4276483) (.fork (leaf 4309251) (leaf 4334095))))) (.fork (.fork (.fork (leaf 4342019) (leaf 4366867)) (.fork (leaf 4374787) (.fork (leaf 4399639) (leaf 11545476112387)))) (.fork (.fork (leaf 11545744547843) (leaf 643768717489364360317315907589)) (.fork (leaf 4243717) (.fork (leaf 4276485) (leaf 4342021)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 17, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 33, 65] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 5 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 6, 10] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4374789) (leaf 21441080778755)) (.fork (leaf 39033266823171) (.fork (leaf 21441483431939) (leaf 39033669476355)))) (.fork (.fork (leaf 39035280089091) (leaf 648721082183211673325238550535)) (.fork (leaf 4342023) (.fork (leaf 22541129293831) (leaf 40133315338247))))) (.fork (.fork (.fork (leaf 40134925950983) (leaf 22541129293829)) (.fork (leaf 40133315338245) (.fork (leaf 40134925950981) (leaf 40134926016521)))) (.fork (.fork (leaf 653673445696395303623195672580) (leaf 44535120011273)) (.fork (leaf 57729259741193) (.fork (leaf 4227337) (leaf 14844279480323)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 19] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 35] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 35] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 19, 35] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 3 [4, 7, 11, 19, 35, 67] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 2 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 20, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 20, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 20, 36] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 4 [3, 2, 8, 12, 20, 68] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [4, 8, 36, 40] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [4, 20, 36, 52] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 3 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 14844413698051) (leaf 23641312026627)) (.fork (leaf 41233498071043) (.fork (leaf 24740152582149) (leaf 24740957921293)))) (.fork (.fork (leaf 42334217707533) (leaf 42334217674757)) (.fork (leaf 42334217805837) (.fork (leaf 25839664226311) (leaf 43431850270727))))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 43432789811215)) (.fork (leaf 43433863553039) (.fork (leaf 43433863536647) (leaf 668530540958600925356459376646)))) (.fork (.fork (leaf 668530539777937239348428750854) (leaf 44535522664463)) (.fork (leaf 61028197326863) (.fork (leaf 4210959) (leaf 4260111)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [3, 23, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 3, 15, 23, 71] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [7, 23, 39, 55] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 18143082831881) (leaf 79716807745551)) (.fork (leaf 79716807745545) (.fork (leaf 673482905652448238364382035976) (leaf 673482905652448238364382052360)))) (.fork (.fork (leaf 673482905652448238364382052364) (leaf 673482905652448230117843501064)) (.fork (leaf 673482905652376172523805573128) (.fork (leaf 673482904471784551806394269704) (leaf 673463561658670717739598970888))))) (.fork (.fork (.fork (leaf 4227345) (leaf 4260113)) (.fork (leaf 4292881) (.fork (leaf 4342033) (leaf 4374801)))) (.fork (.fork (leaf 29139004465157) (leaf 46732801122309)) (.fork (leaf 683387635040142859982382211090) (.fork (leaf 683387635040034771392100712452) (leaf 64327134912533)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 16, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [4, 16, 72] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 12, 14, 26, 42, 74] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 12, 14, 2, 42, 74] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 42, 58] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4227349) (leaf 4325653)) (.fork (leaf 4342037) (leaf 47830836371463))) (.fork (.fork (leaf 47832446984199) (leaf 688339999733882083300511727622)) (.fork (leaf 688339998553290462583100424198) (.fork (leaf 65426780774423) (leaf 4210967))))) (.fork (.fork (.fork (leaf 4260119) (leaf 85216110813211)) (.fork (leaf 85216110829595) (.fork (leaf 698225385127853240133640929290) (leaf 4210971)))) (.fork (.fork (leaf 4292891) (leaf 4325659)) (.fork (leaf 4342043) (.fork (leaf 4374811) (leaf 18143888236565)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [15, 3, 43] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [3, 27, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 15, 3, 43, 75] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 15, 3, 27, 75] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [11, 27, 43, 59] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 13 [14, 29, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [15, 29, 77] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 18143888236557) (leaf 51129505521691)) (.fork (leaf 18144022454287) (.fork (leaf 34636831121435) (leaf 52229017165851)))) (.fork (.fork (leaf 34636696870927) (leaf 35736342749201)) (.fork (leaf 53330676293663) (.fork (leaf 35736342732817) (leaf 53330676293661))))) (.fork (.fork (.fork (leaf 713101823203087120943374598160) (leaf 4227361)) (.fork (leaf 4292897) (.fork (leaf 4342049) (leaf 4374817)))) (.fork (.fork (leaf 54428308889603) (leaf 54428443107331)) (.fork (leaf 54428711542787) (.fork (leaf 54429248413699) (leaf 29140078370853)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 6] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 8, 48, 80] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 15 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 15 0 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [18, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [19, 1, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [21, 1, 49] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [25, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 24741763391493) (leaf 55528357437477)) (.fork (leaf 29140078338053) (.fork (leaf 55528894341157) (leaf 30239724216359)))) (.fork (.fork (leaf 25841275035655) (leaf 30239321546759)) (.fork (leaf 56628540153895) (.fork (leaf 30239724199943) (leaf 727958917284696619459446849542))))) (.fork (.fork (.fork (leaf 31339772715047) (leaf 4210983)) (.fork (leaf 4260135) (.fork (leaf 732911281978543932467369508872) (leaf 732911281978543932467369525256)))) (.fork (.fork (leaf 732911281978543928618877485064) (leaf 732911281978507899821858521096)) (.fork (leaf 732911281978543932467369525284) (.fork (leaf 732911280207620468745741565960) (leaf 4227369)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 50] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 3] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 51] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 3] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 19 [17, 23, 27, 3, 51, 83] (by decide))⟩⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [19, 20, 27, 28] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 1 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 24, 28, 4, 52, 84] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4260137) (leaf 4276521)) (.fork (leaf 4358441) (.fork (leaf 32438747504683) (leaf 58827026571307)))) (.fork (.fork (leaf 737863646672391243276268879882) (leaf 4292907)) (.fork (leaf 4309291) (.fork (leaf 4358443) (leaf 4374827))))) (.fork (.fork (.fork (leaf 95111044505643) (leaf 95110776053797)) (.fork (leaf 95110776053773) (.fork (leaf 95115071037483) (leaf 95111044505637)))) (.fork (.fork (leaf 95111044505613) (leaf 95111849812005)) (.fork (leaf 95110776004621) (.fork (leaf 95115071037477) (leaf 95111849811981)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 53] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 20 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 20 0 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 18, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 30, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 95115071168557) (leaf 95115071037453)) (.fork (leaf 742796666782183246296282071052) (leaf 4227373))) (.fork (.fork (leaf 4243757) (leaf 4292909)) (.fork (leaf 4309293) (.fork (leaf 4358445) (leaf 4374829))))) (.fork (.fork (.fork (leaf 61026049810471) (leaf 96210421899303)) (.fork (leaf 96214716899371) (.fork (leaf 747768376060085867642511212558) (leaf 747768376060085868192602570766)))) (.fork (.fork (leaf 747768376060085868192602603534) (leaf 747768376060085868192602603558)) (.fork (leaf 747768374289135386171611070478) (.fork (leaf 4210991) (leaf 4292911)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 55] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [21, 55, 87] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4358447) (leaf 26941189365801)) (.fork (leaf 35737416622125) (.fork (leaf 26941189365777) (leaf 62125695688749)))) (.fork (.fork (leaf 35737416605737) (leaf 26941055115281)) (.fork (leaf 62125695672361) (.fork (leaf 35737416605713) (leaf 62126769446957))))) (.fork (.fork (.fork (leaf 62125695672337) (leaf 32439284441139)) (.fork (leaf 63225610018867) (.fork (leaf 31339772813363) (leaf 64324987412501)))) (.fork (.fork (leaf 64325255864341) (leaf 762625470141591779518863147028)) (.fork (leaf 762625470141591777869394378772) (.fork (leaf 762625470141573763470884896788) (leaf 762625470141591779518863261716)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 29] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 57] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 27, 28] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 26 [25, 10, 58] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 58] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 18, 10, 58, 90] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 30, 18, 10, 58, 90] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 18, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 10, 58, 90] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 762625470141591779518863261732) (leaf 762625468075538427215415115796)) (.fork (leaf 4227381) (.fork (leaf 4243765) (leaf 4374837)))) (.fork (.fork (leaf 34638307680295) (leaf 767577834835439090877182820374)) (.fork (leaf 767577834835439091427274178582) (.fork (leaf 767577834835439091427274276902) (leaf 767577832769376733023948816406))))) (.fork (.fork (.fork (leaf 35738356228151) (leaf 4210999)) (.fork (leaf 4358455) (.fork (leaf 35737953558581) (leaf 31339772813353)))) (.fork (.fork (leaf 35737953558569) (leaf 35737953542185)) (.fork (leaf 34638576050203) (.fork (leaf 67624193450011) (leaf 32439015923739)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 90] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [27, 28, 31, 32] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 21, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 13, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 29 [25, 21, 13] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 67623924949019) (leaf 67623924883483)) (.fork (leaf 35738222026797) (.fork (leaf 33539064504365) (leaf 35738221977645)))) (.fork (.fork (leaf 68723839311917) (leaf 68723570810925)) (.fork (leaf 68723570745373) (.fork (leaf 35738356244535) (leaf 35738356244527))))) (.fork (.fork (.fork (leaf 35738356211759) (leaf 35738356211743)) (.fork (leaf 69823350956087) (.fork (leaf 35738356146207) (leaf 787387293610796814962434359326)))) (.fork (.fork (leaf 4211007) (leaf 35738356260897)) (.fork (leaf 35738356228129) (.fork (leaf 70922862534689) (leaf 792339658304644127970357018656)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [25, 13, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 29 [21, 13, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 32, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 26, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [22, 14, 62] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 23, 15, 63, 95] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 30 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 16] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 16] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [28, 16, 64] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 792339658304644129070137081888) (leaf 792339658304644129070137147440)) (.fork (leaf 792339655980340863884071403552) (.fork (leaf 4227393) (leaf 4260161)))) (.fork (.fork (leaf 4292929) (leaf 4325697)) (.fork (leaf 4358465) (.fork (leaf 4399639) (leaf 54430456635395))))) (.fork (.fork (.fork (leaf 54430590853123) (leaf 54430859288579)) (.fork (leaf 54431396159491) (.fork (leaf 46734412161093) (leaf 55530505183301)))) (.fork (.fork (leaf 42336097181701) (leaf 55531042054213)) (.fork (leaf 46734143692805) (.fork (leaf 46734412128261) (leaf 44535388905541)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [35, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 50] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 38, 40] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 48933972287557) (leaf 51132995575877)) (.fork (leaf 47834058006599) (.fork (leaf 56630151028807) (leaf 43435608825863)))) (.fork (.fork (leaf 807196751205662006868798095366) (leaf 44535523123271)) (.fork (leaf 48934106505287) (.fork (leaf 52232641437767) (leaf 4211015))))) (.fork (.fork (.fork (leaf 40136939708425) (leaf 48933166964745)) (.fork (leaf 57729259986953) (.fork (leaf 57730333745221) (leaf 48933166948361)))) (.fork (.fork (leaf 57729259970569) (leaf 48933703852041)) (.fork (leaf 57730333745161) (.fork (leaf 812149115899509319876720754696) (leaf 812149115899509319876720771080)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 42, 44] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [34, 38, 42, 46] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 35 [33, 39, 43, 51, 3, 99] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 39, 40] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 43, 44] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [35, 39, 43, 47] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 4] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 36 [35, 44, 4] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 36 [35, 52, 4] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 36 [34, 44, 52] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 36 [34, 44, 4] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 36 [34, 52, 4] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 36 [40, 44, 4] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 36 [44, 52, 4] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 812149115899509316028228730888) (leaf 812149115899473287231209766920)) (.fork (leaf 812149115309177476872504115208) (.fork (leaf 812149115899509319876720771140) (leaf 62129454063689)))) (.fork (.fork (leaf 4227401) (leaf 4260169)) (.fork (leaf 4276553) (.fork (leaf 4309321) (leaf 4342089))))) (.fork (.fork (.fork (leaf 4391241) (leaf 50033081294923)) (.fork (leaf 58829174317131) (.fork (leaf 817101480593356630685620125706) (leaf 44535523156043)))) (.fork (.fork (leaf 4211019) (leaf 4292939)) (.fork (leaf 42336231399437) (.fork (leaf 822053845287203943693542785036) (leaf 822053845287203942044074016780)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 52, 56] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 37 [38, 39, 45] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 37 [38, 39, 53] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [37, 38, 39, 40] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 2 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 6] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 822053845287203943693542834188) (leaf 822053845287149898848545570828)) (.fork (leaf 822053844696854088489839919116) (.fork (leaf 822053845287203943693542834244) (leaf 4227405)))) (.fork (.fork (leaf 4243789) (leaf 4292941)) (.fork (leaf 4309325) (.fork (leaf 4342093) (leaf 4391245))))) (.fork (.fork (.fork (leaf 43435743043599) (leaf 61029271330891)) (.fork (leaf 52232104534031) (.fork (leaf 61028197556239) (leaf 61028197523471)))) (.fork (.fork (leaf 827006209981051255051862458382) (leaf 827006209981051255601953816590)) (.fork (leaf 827006209981051255601953849358) (.fork (leaf 827006209980988204657079271438) (leaf 827006209390692394298373619726)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 54, 6, 102] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 47, 55] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 47, 7] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 55, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 39 [35, 55, 7] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47, 55, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 55, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 827006209981051255601953849414) (leaf 62129856716879)) (.fork (leaf 4211023) (leaf 4292943))) (.fork (.fork (leaf 44535523156041) (leaf 62127843434573)) (.fork (leaf 44535523155985) (.fork (leaf 62127843434569) (leaf 44535523123217))))) (.fork (.fork (.fork (leaf 62127843418185) (leaf 44535388905489)) (.fork (leaf 62127843418129) (.fork (leaf 62127843385361) (leaf 836910939368709853920291733522)))) (.fork (.fork (leaf 836910939368709852820780105746) (leaf 4211027)) (.fork (leaf 4325715) (.fork (leaf 4342099) (leaf 4391251)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 55, 56] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 2 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 41 [42, 45, 33, 57, 9, 105] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 117103961743381) (leaf 841863304062557166928214392852)) (.fork (leaf 841863304062557165278745624596) (.fork (leaf 841863303177095435342177665044) (leaf 841863304062557166928214507588)))) (.fork (.fork (leaf 4342101) (leaf 52232775720983)) (.fork (leaf 846815668756404478286534066198) (.fork (leaf 846815668756404478836625424406) (leaf 846815668756377456688769843222))))) (.fork (.fork (.fork (leaf 846815668756404478836625522710) (leaf 846815667870933741150711365654)) (.fork (leaf 846815668756404478836625522758) (.fork (leaf 846786653651262990050518417430) (leaf 4211031)))) (.fork (.fork (leaf 4260183) (leaf 4342103)) (.fork (leaf 48934106603593) (.fork (leaf 851768033450251791294591041560) (leaf 4342105)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 42 [44, 10, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 11] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 35, 59, 11, 107] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 35, 59, 11, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 59, 11, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 11, 107] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 107] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 11] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 42 0 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 42 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 42 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 60, 12, 108] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 43 0 4 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 51133398212635) (leaf 67626206978075)) (.fork (leaf 52232909905947) (.fork (leaf 52232909840411) (leaf 67626072694811)))) (.fork (.fork (leaf 67626072629275) (leaf 68725987057755)) (.fork (leaf 51133398294605) (.fork (leaf 68725718605909) (leaf 68725718605901))))) (.fork (.fork (.fork (leaf 68725987057741) (leaf 68725718556749)) (.fork (leaf 51132995575837) (.fork (leaf 68725718556701) (leaf 68725718491165)))) (.fork (.fork (leaf 52232909938767) (leaf 4366867)) (.fork (leaf 124801751244899) (.fork (leaf 876496006111077417330701516834) (leaf 4211043)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 37, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 41, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 37, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 62] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 42, 38] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 42, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 38, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [42, 62, 14] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [45, 43, 39] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [51, 53, 113] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4243811) (leaf 4276579)) (.fork (leaf 4309347) (.fork (leaf 4358499) (leaf 4391267)))) (.fork (.fork (leaf 59930430972003) (leaf 64328477483107)) (.fork (leaf 57731139264549) (.fork (leaf 881482221023039860632889884708) (leaf 4358501))))) (.fork (.fork (.fork (leaf 61029942616163) (leaf 57731273482279)) (.fork (leaf 61029808365639) (.fork (leaf 61029808365607) (leaf 886434585716887172541300916262)))) (.fork (.fork (leaf 4358503) (leaf 62129454243913)) (.fork (leaf 62129454243881) (.fork (leaf 57731273269289) (leaf 62129454227529)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 54] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 18] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 49 0 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 35] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 19] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 51 [52, 55, 59, 35, 19, 115] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 50 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 36, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 36] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 62129454227497) (leaf 57731139051561)) (.fork (leaf 62129453998121) (leaf 67627415068771))) (.fork (.fork (leaf 61030076801099) (leaf 67627146567755)) (.fork (leaf 67627146567723) (.fork (leaf 58830516477995) (leaf 62129722712109))))) (.fork (.fork (.fork (leaf 59930564993069) (leaf 68727060930605)) (.fork (leaf 62129722466349) (.fork (leaf 68726792429613) (leaf 68726792233005)))) (.fork (.fork (leaf 62129856929871) (leaf 62129856929839)) (.fork (leaf 62129856897103) (.fork (leaf 62129856897071) (leaf 62129856700463)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [56, 36, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 61] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 37] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 37] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 21] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 37, 21] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 38, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 39] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 61029808201775) (leaf 906244044492244896076461097006)) (.fork (leaf 906244044492249402425136169006) (.fork (leaf 4211055) (leaf 4260207)))) (.fork (.fork (leaf 4309359) (leaf 4358511)) (.fork (leaf 4391279) (.fork (leaf 911196409186092209084383756336) (leaf 911196409186092210184163819568))))) (.fork (.fork (.fork (leaf 911196408632676376074215096368) (leaf 911196409186092210184164016176)) (.fork (leaf 4227441) (.fork (leaf 4260209) (leaf 4292977)))) (.fork (.fork (leaf 4309361) (leaf 4334095)) (.fork (leaf 4358513) (.fork (leaf 67627817787491) (leaf 64329148555315)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [51, 39, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 55 [53, 51, 63, 39, 23, 119] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 51, 63, 23, 119] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 54 0 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 54 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 0 5 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 49, 25] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 67627952005219) (leaf 67627683438675)) (.fork (leaf 67627683438643) (.fork (leaf 68727329415221) (leaf 68727329300565)))) (.fork (.fork (leaf 68727329300533) (leaf 68727329169461)) (.fork (leaf 921101138131064978430174593076) (.fork (leaf 4325749) (leaf 4301323))))) (.fork (.fork (.fork (leaf 137997233135739) (leaf 68727732068443)) (.fork (leaf 68727732068411) (.fork (leaf 137997098901619) (leaf 68727732002907)))) (.fork (.fork (leaf 68727732002875) (leaf 137997098901611)) (.fork (leaf 137997098901595) (.fork (leaf 137997098901563) (leaf 70926889607285)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [59, 61, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 62, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 42] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 50, 42, 26, 122] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 0 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 45] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 29] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 45] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 29, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 58] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 70926889607261) (leaf 70926889558109)) (.fork (leaf 940910596906454227163330347068) (.fork (leaf 4227453) (leaf 4243837)))) (.fork (.fork (leaf 4268551) (leaf 4325757)) (.fork (leaf 4358525) (.fork (leaf 4391293) (leaf 4235779))))) (.fork (.fork (.fork (leaf 70927023841345) (leaf 70927023743041)) (.fork (leaf 70926889525313) (.fork (leaf 70926889394241) (leaf 74225961426947)))) (.fork (.fork (leaf 955748349207967563039883952259) (leaf 4407683)) (.fork (leaf 4432411) (.fork (leaf 4440451) (leaf 4473219)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 46] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide))⟩⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 1] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4497955) (leaf 4505987)) (.fork (leaf 4538755) (leaf 4571523))) (.fork (.fork (leaf 108311090339971) (leaf 108311895646339)) (.fork (leaf 960700713901814876047806603268) (.fork (leaf 4424069) (leaf 4440453))))) (.fork (.fork (.fork (leaf 4473221) (leaf 4505989)) (.fork (leaf 78624276406403) (.fork (leaf 83022322917507) (leaf 91818415939715)))) (.fork (.fork (leaf 83022725570691) (leaf 91818818592899)) (.fork (leaf 91819355463811) (.fork (leaf 109411541508227) (leaf 109412615250051)))))) :=
  ⟨⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 98] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 74, 98] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 66 [68, 70, 74, 82, 98, 2] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 3 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 84122371432583) (leaf 92918464454791)) (.fork (leaf 92919001325703) (.fork (leaf 110511187370119) (leaf 84122371432581)))) (.fork (.fork (leaf 92918464454789) (leaf 92919001325701)) (.fork (leaf 110511187370117) (.fork (leaf 92919001391241) (leaf 110511187435657))))) (.fork (.fork (.fork (leaf 110512261243017) (leaf 970605443289473469417939566600)) (.fork (leaf 101716168220809) (.fork (leaf 4456841) (leaf 85221614641283)))) (.fork (.fork (leaf 85221748859011) (leaf 111610833232003)) (.fork (leaf 95117487743109) (.fork (leaf 95118293082253) (leaf 96216999387271)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 76] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 76, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 76, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 84, 100, 4] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [68, 76, 84, 92] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 3 1 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 113809185431687) (leaf 96217938927759)) (.fork (leaf 113811198713999) (.fork (leaf 113811198697607) (leaf 985462537371051437238592258062)))) (.fork (.fork (leaf 985462536780692576485103419406) (leaf 114912857825423)) (.fork (leaf 131405532487823) (.fork (leaf 4407695) (leaf 4456847))))) (.fork (.fork (.fork (leaf 4489615) (leaf 4505999)) (.fork (leaf 4538767) (.fork (leaf 990414902064898750246514917392) (leaf 990414902064898750246649135120)))) (.fork (.fork (leaf 990414902064898750246649167888) (leaf 990414902064831194602836918288)) (.fork (leaf 990414901474535384244131266576) (.fork (leaf 990405230067978467210733617168) (leaf 990414902064898750246649168008)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 103, 7] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [71, 72, 103, 104] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [71, 87, 103, 119] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 4 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 104] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4424081) (leaf 4456849)) (.fork (leaf 4489617) (.fork (leaf 4506001) (leaf 4538769)))) (.fork (.fork (leaf 4571537) (leaf 85222151577731)) (.fork (leaf 85222285795459) (.fork (leaf 116008879808643) (leaf 86321931657349))))) (.fork (.fork (.fork (leaf 99516339658901) (leaf 117108525703317)) (.fork (leaf 99516071190661) (.fork (leaf 117108257235077) (leaf 117110136316053)))) (.fork (.fork (leaf 117110136283269) (leaf 1000319631452557347465475424276)) (.fork (leaf 101716973527189) (.fork (leaf 119311307055253) (leaf 134704470073493)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 66] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 106] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 66, 90] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 66, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [66, 90, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 78, 66, 90, 106, 10] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [74, 76, 90, 92] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [74, 76, 106, 108] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [74, 90, 106, 122] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4473237) (leaf 87421443301511)) (.fork (leaf 118208171548823) (.fork (leaf 118207768879239) (leaf 1005271996146404660473263865878)))) (.fork (.fork (leaf 119311441272983) (leaf 4407703)) (.fork (leaf 4456855) (.fork (leaf 4522391) (leaf 1010224360840251973481186525208))))) (.fork (.fork (.fork (leaf 1010224360840251973481320742936) (leaf 1010224360840220446634527490072)) (.fork (leaf 1010224360840251973481320841240) (.fork (leaf 1010224359954776731096469012504) (leaf 1010214688548219814063071363096)))) (.fork (.fork (leaf 1010224360840251973481320841352) (leaf 4424089)) (.fork (leaf 4456857) (.fork (leaf 4473241) (leaf 4522393)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 67] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 107] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 75 [73, 79, 67, 91, 107, 11] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 107, 108] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 3 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 108] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4538777) (leaf 4571545)) (.fork (leaf 87421711769627) (.fork (leaf 120407060602907) (leaf 120407194820635)))) (.fork (.fork (leaf 1015176725534081272640691126410) (leaf 4407707)) (.fork (leaf 4489627) (.fork (leaf 4522395) (leaf 4538779))))) (.fork (.fork (.fork (leaf 4571547) (leaf 121506572230805)) (.fork (leaf 1020129090227928585098253926428) (.fork (leaf 4440477) (leaf 87421577519247)))) (.fork (.fork (leaf 105014032031895) (leaf 122606218076311)) (.fork (leaf 122606218076303) (.fork (leaf 124805644050563) (leaf 124805778268291)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 74, 110] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 71] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 95] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 111] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 111] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 124806583574659) (leaf 99517413531813)) (.fork (leaf 95119098552453) (.fork (leaf 125905692598437) (leaf 99517413499013)))) (.fork (.fork (leaf 96218610196615) (leaf 127005338443943)) (.fork (leaf 1044890913106887354177939357734) (.fork (leaf 1044890913106860332580175134758) (leaf 4407719))))) (.fork (.fork (.fork (leaf 4456871) (leaf 4473255)) (.fork (leaf 4506023) (.fork (leaf 4555175) (leaf 4571559)))) (.fork (.fork (leaf 128104447402121) (leaf 1049843277800734667185862017064)) (.fork (leaf 1049843277800734667185996234792) (.fork (leaf 1049843277800703140339202981928) (leaf 1049843277505555235159850156072)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 66] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 114] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 66] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 83 [81, 87, 91, 67, 115, 19] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 83 [84, 81, 91, 67, 115, 19] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 84 [83, 68, 116] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 88, 92, 68, 116, 20] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1049843277800734667185996464168) (leaf 1049828770395719859609753681960)) (.fork (leaf 136904835539113) (.fork (leaf 4424105) (leaf 4456873)))) (.fork (.fork (leaf 4473257) (leaf 4506025)) (.fork (leaf 4555177) (.fork (leaf 4571561) (leaf 102816082665643))))) (.fork (.fork (.fork (leaf 129204361732267) (leaf 97318390292525)) (.fork (leaf 95119232770093) (.fork (leaf 103915460059181) (leaf 95119232573485)))) (.fork (.fork (leaf 130303739125805) (leaf 97318390243373)) (.fork (leaf 103915728511021) (.fork (leaf 97318390046765) (leaf 130304007577645)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [84, 92, 116, 124] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 93] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 117] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 103915460010029) (leaf 95118829920301)) (.fork (leaf 130303739076653) (leaf 103915459813421))) (.fork (.fork (leaf 130304812884013) (leaf 130303738880045)) (.fork (leaf 105015105871919) (.fork (leaf 131403384938543) (leaf 1064700371882245078263190896686))))) (.fork (.fork (.fork (leaf 1064700371882249584611597336622) (leaf 1064700371882249584611865772078)) (.fork (leaf 1064700371365736244199323451438) (.fork (leaf 1064700371882249584611865968686) (leaf 1064685864255900868649226977326)))) (.fork (.fork (leaf 140203773124783) (leaf 4407727)) (.fork (leaf 4489647) (.fork (leaf 97318524526761) (leaf 97318524526737)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [87, 95, 119, 127] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 2 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 132503030849709) (leaf 97318390276241)) (.fork (leaf 132503030833321) (.fork (leaf 132503030833297) (leaf 1074605100974805312646807699506)))) (.fork (.fork (leaf 4407731) (leaf 4555187)) (.fork (leaf 134702322327605) (.fork (leaf 1079557465668652625654730358836) (leaf 1079557465521065160616904392756))))) (.fork (.fork (.fork (leaf 1079557465668652625655669882932) (leaf 1079557465668652625655670014004)) (.fork (leaf 1079540540559590555808458506292) (.fork (leaf 136905640845493) (leaf 4424117)))) (.fork (.fork (leaf 4440501) (leaf 4473269)) (.fork (leaf 4555189) (.fork (leaf 4571573) (leaf 101716973658265)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 24 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 24 1 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 26] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [90, 92, 122, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 136901614280873) (leaf 136901614280857)) (.fork (leaf 136901614182553) (.fork (leaf 103916399665325) (leaf 103915996946589)))) (.fork (.fork (leaf 139100905971885) (leaf 140200551866543)) (.fork (leaf 140200551768223) (.fork (leaf 4596271) (leaf 124807791796355))))) (.fork (.fork (.fork (leaf 124807926014083) (leaf 124808194449539)) (.fork (leaf 124808731320451) (.fork (leaf 1119166712108022117865006071876) (leaf 1119166711812874212685653246020)))) (.fork (.fork (leaf 4440517) (leaf 4473285)) (.fork (leaf 4587973) (.fork (leaf 1124119076801860423673539772486) (leaf 1124119076506712518494186946630)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [84, 76, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 90, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [93, 87, 127] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 114, 66, 34] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 107, 115, 67, 35] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 115, 67, 35] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4407751) (leaf 4456903)) (.fork (leaf 4587975) (.fork (leaf 131406606491791) (leaf 1143928535577245169356555534414)))) (.fork (.fork (leaf 1143928535577249675704961974350) (leaf 1143928535577249675705230409806)) (.fork (leaf 1143928535577249675705230868558) (.fork (leaf 123710025113807) (leaf 132507191877839))))) (.fork (.fork (.fork (leaf 4407759) (leaf 132506252353743)) (.fork (leaf 123709085573265) (.fork (leaf 132505178595473) (leaf 132505178546321)))) (.fork (.fork (leaf 132506252353681) (leaf 1148880899717676649354309533776)) (.fork (leaf 141303419248849) (.fork (leaf 4456913) (leaf 4489681)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [111, 119, 71] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 111, 112] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 119, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100, 120, 72, 40] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [104, 112, 120, 128] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 39 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 39 1 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4587985) (leaf 1153833264669805403740172337234)) (.fork (leaf 1153833264669796396540917596242) (leaf 4407763))) (.fork (.fork (leaf 4522451) (leaf 4587987)) (.fork (leaf 134705007206611) (.fork (leaf 121510330785877) (leaf 134705007206597))))) (.fork (.fork (.fork (leaf 134705007206549) (leaf 1158785629363652716748094996564)) (.fork (leaf 1158785629216065251710269030484) (.fork (leaf 1158785629363652716749034520660) (leaf 1158778375661147563935220793428)))) (.fork (.fork (leaf 123709890961621) (leaf 4440533)) (.fork (leaf 4473301) (.fork (leaf 135804653068439) (leaf 135804653068375)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 39 1 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 105 [106, 109, 97, 121, 73, 41] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 122] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 106 [110, 98, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 106 [110, 122, 74] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 110, 112] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 107 [111, 123, 75] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 107 [111, 123, 43] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1163737994057491022557568221270) (leaf 1163737994057491022557568614486)) (.fork (leaf 4407767) (.fork (leaf 123709622509781) (leaf 136903762043093)))) (.fork (.fork (leaf 119311441764505) (leaf 136904298930391)) (.fork (leaf 123709622509721) (.fork (leaf 136903762043033) (leaf 136904298930389))))) (.fork (.fork (.fork (leaf 123709622493337) (leaf 136903762026649)) (.fork (leaf 136904298930377) (.fork (leaf 136904298930329) (leaf 122610379350171)))) (.fork (.fork (leaf 121510733439131) (leaf 123709890978005)) (.fork (leaf 123709890928797) (.fork (leaf 1178595087880760525202285363292) (leaf 4424157)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 123, 75, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 111, 77] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 105, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102, 126, 78, 46] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4440541) (leaf 4489693)) (.fork (leaf 140202833862875) (.fork (leaf 123710025162959) (leaf 140202833862871)))) (.fork (.fork (leaf 140202833862863) (leaf 140202833862815)) (.fork (leaf 140202699579551) (.fork (leaf 141304358772959) (leaf 123710025212113))))) (.fork (.fork (.fork (leaf 1188499817268446144018875940960) (leaf 1188499817268455151218130681952)) (.fork (leaf 1188499817268455153417153937504) (.fork (leaf 1188499817268455153417690808416) (leaf 1188490447982663666200514658400)))) (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 4424161)) (.fork (leaf 4489697) (.fork (leaf 4522465) (leaf 4538849)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 2 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 127] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [107, 127, 79] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [111, 112, 127, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4563499) (leaf 4588001)) (.fork (leaf 127008962797667) (.fork (leaf 129208120270947) (leaf 1193447346517305449837751713954)))) (.fork (.fork (leaf 4407779) (leaf 4440547)) (.fork (leaf 4473315) (.fork (leaf 4506083) (leaf 4555235))))) (.fork (.fork (.fork (leaf 4588003) (leaf 128108474425541)) (.fork (leaf 135805726941411) (.fork (leaf 131407143526567) (leaf 135805190037671)))) (.fork (.fork (leaf 127008828350631) (leaf 136905372803303)) (.fork (leaf 132506789404873) (.fork (leaf 132506789404841) (leaf 136904835915945)))))) :=
  ⟨⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 117, 49] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 83] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 99, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 136905372803301) (leaf 132506789388489)) (.fork (leaf 132506789388457) (leaf 136904835899561))) (.fork (.fork (leaf 136905372803273) (leaf 136905372803241)) (.fork (leaf 136904835670185) (.fork (leaf 141303956250857) (leaf 138004750229731))))) (.fork (.fork (.fork (leaf 132507057873069) (leaf 132507057823917)) (.fork (leaf 139104396091565) (.fork (leaf 140203907735787) (leaf 132507192090831)))) (.fork (.fork (leaf 132507192090799) (leaf 140203907735783)) (.fork (leaf 132507192058063) (.fork (leaf 132507192058031) (leaf 140203907735759)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [116, 120, 124, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 103] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 127] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 103] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 103] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 140203907735727) (leaf 132507191861423)) (.fork (leaf 140203773485231) (.fork (leaf 140203773452495) (leaf 140203773255855)))) (.fork (.fork (leaf 141304358904047) (leaf 132507192107241)) (.fork (leaf 141303419363565) (.fork (leaf 132507192074449) (leaf 1228113899115946189564484649072))))) (.fork (.fork (.fork (leaf 1228113899115955196763739390064) (leaf 1228113899115955198962762645616)) (.fork (leaf 1228109365533442170262822191216) (.fork (leaf 1228113899115955198964373258352) (leaf 1228113899115955198964373520496)))) (.fork (.fork (leaf 4424177) (leaf 4456945)) (.fork (leaf 4489713) (.fork (leaf 4506097) (leaf 4530727)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [117, 127, 87] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [115, 127, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [119, 120, 127, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 104] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4555249) (leaf 4588017)) (.fork (leaf 135806129692899) (.fork (leaf 138005152948451) (leaf 134706483716307)))) (.fork (.fork (leaf 138005287166179) (leaf 135805995344083)) (.fork (leaf 138005018599635) (.fork (leaf 138005018599603) (leaf 133605898215603))))) (.fork (.fork (.fork (leaf 136905641320661) (leaf 136905641320629)) (.fork (leaf 139104664576181) (.fork (leaf 139104933028021) (leaf 136905641205973)))) (.fork (.fork (leaf 136905641205941) (leaf 136905641074869)) (.fork (leaf 140204444672243) (.fork (leaf 136905775538391) (leaf 140204444672231)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 123, 113] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 113, 105] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [123, 113, 105] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [113, 105, 89] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 126, 90] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 106] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 140204444672215) (leaf 141304358969591)) (.fork (leaf 136905641238713) (.fork (leaf 1247920940039696207939779362936) (leaf 1247920940039705215139034103928)))) (.fork (.fork (leaf 1247918824308831417896466317432) (leaf 1247920940039705221736103870584)) (.fork (leaf 1247920940039705221737177874552) (.fork (leaf 4424185) (leaf 4456953))))) (.fork (.fork (.fork (leaf 4473337) (leaf 4497955)) (.fork (leaf 4522489) (.fork (leaf 4555257) (leaf 4588025)))) (.fork (.fork (leaf 140204578857179) (leaf 140204578857147)) (.fork (leaf 140204578857083) (.fork (leaf 140204578791643) (leaf 140204578791611)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [123, 124, 127, 128] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [122, 116, 92] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 109] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 93] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 109] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 93] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 140204578791547) (leaf 140204578660475)) (.fork (leaf 140204578398331) (.fork (leaf 4465183) (leaf 140204578889967)))) (.fork (.fork (leaf 140204578889951) (leaf 140204578889919)) (.fork (leaf 140204578824415) (.fork (leaf 140204578693311) (leaf 140204310388959))))) (.fork (.fork (.fork (leaf 140204310257855) (leaf 1262776220732490710621275799678)) (.fork (leaf 4407807) (.fork (leaf 4432411) (leaf 4489727)))) (.fork (.fork (leaf 4555263) (leaf 141304358969585)) (.fork (leaf 141304358969569) (.fork (leaf 141304358904033) (leaf 141303956250849)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 95] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [125, 111, 95] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 127 [123, 119, 111] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [123, 111, 95] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 62 1 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 62 1 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1089541) (leaf 1105927)) (.fork (leaf 1122313) (.fork (leaf 1155085) (leaf 1171471)))) (.fork (.fork (leaf 1220629) (leaf 1237015)) (.fork (leaf 1286173) (.fork (leaf 1351717) (leaf 1368103))))) (.fork (.fork (.fork (leaf 1384489) (leaf 1400875)) (.fork (leaf 1515577) (.fork (leaf 1531963) (leaf 1564735)))) (.fork (.fork (leaf 1613893) (leaf 1630279)) (.fork (leaf 1646665) (.fork (leaf 1663051) (leaf 1679437)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 1 (by decide)),(Wedge.Fifth.gone h fit 2 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 3 (by decide)),⟨(Wedge.Fifth.gone h fit 5 (by decide)),(Wedge.Fifth.gone h fit 6 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 9 (by decide)),(Wedge.Fifth.gone h fit 10 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 13 (by decide)),⟨(Wedge.Fifth.gone h fit 17 (by decide)),(Wedge.Fifth.gone h fit 18 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 19 (by decide)),(Wedge.Fifth.gone h fit 20 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 27 (by decide)),⟨(Wedge.Fifth.gone h fit 28 (by decide)),(Wedge.Fifth.gone h fit 30 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 33 (by decide)),(Wedge.Fifth.gone h fit 34 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 35 (by decide)),⟨(Wedge.Fifth.gone h fit 36 (by decide)),(Wedge.Fifth.gone h fit 37 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1695823) (leaf 1712209)) (.fork (leaf 1728595) (.fork (leaf 1777753) (leaf 1810525)))) (.fork (.fork (leaf 1826911) (leaf 1843297)) (.fork (leaf 1876069) (.fork (leaf 1892455) (leaf 1908841))))) (.fork (.fork (.fork (leaf 1941613) (leaf 1957999)) (.fork (leaf 1974385) (.fork (leaf 1990771) (leaf 2007157)))) (.fork (.fork (leaf 2023543) (leaf 2072701)) (.fork (leaf 2089087) (.fork (leaf 2105473) (leaf 96216998600721)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 38 (by decide)),(Wedge.Fifth.gone h fit 39 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 40 (by decide)),⟨(Wedge.Fifth.gone h fit 43 (by decide)),(Wedge.Fifth.gone h fit 45 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 46 (by decide)),(Wedge.Fifth.gone h fit 47 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 49 (by decide)),⟨(Wedge.Fifth.gone h fit 50 (by decide)),(Wedge.Fifth.gone h fit 51 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 53 (by decide)),(Wedge.Fifth.gone h fit 54 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 55 (by decide)),⟨(Wedge.Fifth.gone h fit 56 (by decide)),(Wedge.Fifth.gone h fit 57 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 58 (by decide)),(Wedge.Fifth.gone h fit 61 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 62 (by decide)),⟨(Wedge.Fifth.gone h fit 63 (by decide)),(uniqueC h sub rfl (by decide) 7 22 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 98416021889041) (leaf 99515533533201)) (.fork (leaf 118207231483921) (.fork (leaf 137998441078801) (leaf 98418035154991)))) (.fork (.fork (leaf 138000454344751) (leaf 138003004481621)) (.fork (leaf 9663807499) (.fork (leaf 9664815120) (leaf 11274616843))))) (.fork (.fork (.fork (leaf 11275427880) (leaf 11678081070)) (.fork (leaf 12080021515) (.fork (leaf 12080734260) (leaf 12214951990)))) (.fork (.fork (leaf 13825064971) (leaf 13825564750)) (.fork (leaf 14227767307) (.fork (leaf 16107044875) (leaf 16107266160)))))) :=
  ⟨⟨⟨⟨(uniqueC h sub rfl (by decide) 7 24 (by decide)),(uniqueC h sub rfl (by decide) 7 25 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 7 42 (by decide)),⟨(uniqueC h sub rfl (by decide) 7 60 (by decide)),(uniqueC h sub rfl (by decide) 22 24 (by decide))⟩⟩⟩,⟨⟨(uniqueC h sub rfl (by decide) 22 60 (by decide)),(uniqueC h sub rfl (by decide) 41 60 (by decide))⟩,⟨(jointC h 4 0 7 0 (by decide)),⟨(jointC h 4 1 7 0 (by decide)),(jointC h 4 0 19 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 4 1 19 0 (by decide)),(jointC h 4 1 22 0 (by decide))⟩,⟨(jointC h 4 0 25 0 (by decide)),⟨(jointC h 4 1 25 0 (by decide)),(jointC h 4 1 26 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 4 0 38 0 (by decide)),(jointC h 4 1 38 0 (by decide))⟩,⟨(jointC h 4 0 41 0 (by decide)),⟨(jointC h 4 0 55 0 (by decide)),(jointC h 4 1 55 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 9866182672) (leaf 9663963152)) (.fork (leaf 10939924496) (leaf 92368640737296))) (.fork (.fork (leaf 95667175669776) (leaf 98965710602256)) (.fork (leaf 100065222246416) (.fork (leaf 9664225296) (leaf 13087408144))))) (.fork (.fork (.fork (leaf 113259361976336) (leaf 116557896908816)) (.fork (leaf 117657408552976) (.fork (leaf 131951059927056) (leaf 11275493416)))) (.fork (.fork (leaf 11678146606) (leaf 12080799796)) (.fork (leaf 12215017526) (.fork (leaf 13825630286) (leaf 14362501206)))))) :=
  ⟨⟨⟨⟨(jointC h 7 0 8 1 (by decide)),(jointC h 7 0 16 0 (by decide))⟩,⟨(jointC h 7 0 16 1 (by decide)),(jointC h 7 0 19 0 (by decide))⟩⟩,⟨⟨(jointC h 7 0 22 0 (by decide)),(jointC h 7 0 25 0 (by decide))⟩,⟨(jointC h 7 0 26 0 (by decide)),⟨(jointC h 7 0 32 0 (by decide)),(jointC h 7 0 32 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 7 0 38 0 (by decide)),(jointC h 7 0 41 0 (by decide))⟩,⟨(jointC h 7 0 42 0 (by decide)),⟨(jointC h 7 0 55 0 (by decide)),(jointC h 8 1 19 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 8 1 22 0 (by decide)),(jointC h 8 1 25 0 (by decide))⟩,⟨(jointC h 8 1 26 0 (by decide)),⟨(jointC h 8 1 38 0 (by decide)),(jointC h 8 1 42 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 16107331696) (leaf 11274616867)) (.fork (leaf 11275624488) (.fork (leaf 11678277678) (leaf 12080021539)))) (.fork (.fork (leaf 12080930868) (leaf 12215148598)) (.fork (leaf 13825064995) (.fork (leaf 13825761358) (leaf 14227767331))))) (.fork (.fork (.fork (leaf 14228414548) (leaf 16107044899)) (.fork (leaf 16107462768) (.fork (leaf 95668786282536) (leaf 98967321215016)))) (.fork (.fork (leaf 100066832859176) (leaf 11274838056)) (.fork (leaf 13087604776) (.fork (leaf 113260972589096) (leaf 116559507521576)))))) :=
  ⟨⟨⟨⟨(jointC h 8 1 55 0 (by decide)),(jointC h 16 0 19 0 (by decide))⟩,⟨(jointC h 16 1 19 0 (by decide)),⟨(jointC h 16 1 22 0 (by decide)),(jointC h 16 0 25 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 16 1 25 0 (by decide)),(jointC h 16 1 26 0 (by decide))⟩,⟨(jointC h 16 0 38 0 (by decide)),⟨(jointC h 16 1 38 0 (by decide)),(jointC h 16 0 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 16 1 41 0 (by decide)),(jointC h 16 0 55 0 (by decide))⟩,⟨(jointC h 16 1 55 0 (by decide)),⟨(jointC h 19 0 22 0 (by decide)),(jointC h 19 0 25 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 19 0 26 0 (by decide)),(jointC h 19 0 32 0 (by decide))⟩,⟨(jointC h 19 0 32 1 (by decide)),⟨(jointC h 19 0 38 0 (by decide)),(jointC h 19 0 41 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 117659019165736) (leaf 131952670539816)) (.fork (leaf 98967723868206) (.fork (leaf 100067235512366) (leaf 11677491246)))) (.fork (.fork (leaf 13087653934) (leaf 113261375242286)) (.fork (leaf 116559910174766) (.fork (leaf 117659421818926) (leaf 131953073193006))))) (.fork (.fork (.fork (leaf 100067638165556) (leaf 13087703092)) (.fork (leaf 113261777895476) (.fork (leaf 116560312827956) (leaf 117659824472116)))) (.fork (.fork (leaf 131953475846196) (leaf 12214362166)) (.fork (leaf 13087719478) (.fork (leaf 113261912113206) (leaf 116560447045686)))))) :=
  ⟨⟨⟨⟨(jointC h 19 0 42 0 (by decide)),(jointC h 19 0 55 0 (by decide))⟩,⟨(jointC h 22 0 25 0 (by decide)),⟨(jointC h 22 0 26 0 (by decide)),(jointC h 22 0 32 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 22 0 32 1 (by decide)),(jointC h 22 0 38 0 (by decide))⟩,⟨(jointC h 22 0 41 0 (by decide)),⟨(jointC h 22 0 42 0 (by decide)),(jointC h 22 0 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 25 0 26 0 (by decide)),(jointC h 25 0 32 1 (by decide))⟩,⟨(jointC h 25 0 38 0 (by decide)),⟨(jointC h 25 0 41 0 (by decide)),(jointC h 25 0 42 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 25 0 55 0 (by decide)),(jointC h 26 0 32 0 (by decide))⟩,⟨(jointC h 26 0 32 1 (by decide)),⟨(jointC h 26 0 38 0 (by decide)),(jointC h 26 0 41 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 117659958689846) (leaf 131953610063926)) (.fork (leaf 13825065027) (.fork (leaf 13826023502) (leaf 14227767363)))) (.fork (.fork (leaf 14228676692) (leaf 16107044931)) (.fork (leaf 16107724912) (.fork (leaf 116562057658446) (leaf 131955220676686))))) (.fork (.fork (.fork (leaf 117661971955796) (leaf 131955623329876)) (.fork (leaf 131955757547606) (.fork (leaf 2236427) (leaf 2236555)))) (.fork (.fork (leaf 2433035) (leaf 2433163)) (.fork (leaf 2465803) (.fork (leaf 2482187) (leaf 2531339)))))) :=
  ⟨⟨⟨⟨(jointC h 26 0 42 0 (by decide)),(jointC h 26 0 55 0 (by decide))⟩,⟨(jointC h 32 0 38 0 (by decide)),⟨(jointC h 32 1 38 0 (by decide)),(jointC h 32 0 41 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 32 1 41 0 (by decide)),(jointC h 32 0 55 0 (by decide))⟩,⟨(jointC h 32 1 55 0 (by decide)),⟨(jointC h 38 0 41 0 (by decide)),(jointC h 38 0 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 41 0 42 0 (by decide)),(jointC h 41 0 55 0 (by decide))⟩,⟨(jointC h 42 0 55 0 (by decide)),⟨(endpointC h 4 0 7 0 (by decide)),(endpointC h 4 1 7 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 0 19 0 (by decide)),(endpointC h 4 1 19 0 (by decide))⟩,⟨(endpointC h 4 0 21 0 (by decide)),⟨(endpointC h 4 0 22 0 (by decide)),(endpointC h 4 0 25 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2629643) (leaf 2629771)) (.fork (leaf 2695179) (leaf 2695307))) (.fork (.fork (leaf 2727947) (leaf 2728075)) (.fork (leaf 3022859) (.fork (leaf 3022987) (leaf 3121163))))) (.fork (.fork (.fork (leaf 3285003) (leaf 3285131)) (.fork (leaf 3350667) (.fork (leaf 3481611) (leaf 3481739)))) (.fork (.fork (leaf 3530891) (leaf 3580043)) (.fork (leaf 3793035) (.fork (leaf 3842059) (leaf 3940363)))))) :=
  ⟨⟨⟨⟨(endpointC h 4 0 31 0 (by decide)),(endpointC h 4 1 31 0 (by decide))⟩,⟨(endpointC h 4 0 35 0 (by decide)),(endpointC h 4 1 35 0 (by decide))⟩⟩,⟨⟨(endpointC h 4 0 37 0 (by decide)),(endpointC h 4 1 37 0 (by decide))⟩,⟨(endpointC h 4 0 55 0 (by decide)),⟨(endpointC h 4 1 55 0 (by decide)),(endpointC h 4 0 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 4 0 7 1 (by decide)),(endpointC h 4 1 7 1 (by decide))⟩,⟨(endpointC h 4 1 11 1 (by decide)),⟨(endpointC h 4 0 19 1 (by decide)),(endpointC h 4 1 19 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 1 22 1 (by decide)),(endpointC h 4 1 25 1 (by decide))⟩,⟨(endpointC h 4 1 38 1 (by decide)),⟨(endpointC h 4 0 41 1 (by decide)),(endpointC h 4 0 47 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3940491) (leaf 4071435)) (.fork (leaf 4071563) (.fork (leaf 4137099) (leaf 19932512272)))) (.fork (.fork (leaf 20200947728) (leaf 20335165456)) (.fork (leaf 20737818640) (.fork (leaf 21543125008) (leaf 22079995920))))) (.fork (.fork (.fork (leaf 22348431376) (leaf 22482649104)) (.fork (leaf 22885302288) (.fork (leaf 24764350480) (leaf 25569656848)))) (.fork (.fork (leaf 27448705040) (leaf 28522446864)) (.fork (leaf 28925100048) (.fork (leaf 29327753232) (leaf 32280543248)))))) :=
  ⟨⟨⟨⟨(endpointC h 4 1 47 1 (by decide)),(endpointC h 4 0 55 1 (by decide))⟩,⟨(endpointC h 4 1 55 1 (by decide)),⟨(endpointC h 4 1 59 1 (by decide)),(endpointC h 7 0 19 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 7 0 21 0 (by decide)),(endpointC h 7 0 22 0 (by decide))⟩,⟨(endpointC h 7 0 25 0 (by decide)),⟨(endpointC h 7 0 31 0 (by decide)),(endpointC h 7 0 35 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 7 0 37 0 (by decide)),(endpointC h 7 0 38 0 (by decide))⟩,⟨(endpointC h 7 0 41 0 (by decide)),⟨(endpointC h 7 0 55 0 (by decide)),(endpointC h 7 0 61 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 7 0 11 1 (by decide)),(endpointC h 7 0 19 1 (by decide))⟩,⟨(endpointC h 7 0 22 1 (by decide)),⟨(endpointC h 7 0 25 1 (by decide)),(endpointC h 7 0 47 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 33354285072) (leaf 33891155984)) (.fork (leaf 34293809168) (.fork (leaf 2236563) (leaf 2433171)))) (.fork (.fork (leaf 2744467) (leaf 3285139)) (.fork (leaf 3350675) (.fork (leaf 3481747) (leaf 3530899))))) (.fork (.fork (.fork (leaf 3858579) (leaf 3940499)) (.fork (leaf 4071571) (.fork (leaf 2236451) (leaf 2236579)))) (.fork (.fork (leaf 2433059) (leaf 2433187)) (.fork (leaf 2465827) (.fork (leaf 2482211) (leaf 2531363)))))) :=
  ⟨⟨⟨⟨(endpointC h 7 0 55 1 (by decide)),(endpointC h 7 0 59 1 (by decide))⟩,⟨(endpointC h 7 0 62 1 (by decide)),⟨(endpointC h 8 1 7 0 (by decide)),(endpointC h 8 1 19 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 8 1 38 0 (by decide)),(endpointC h 8 1 7 1 (by decide))⟩,⟨(endpointC h 8 1 11 1 (by decide)),⟨(endpointC h 8 1 19 1 (by decide)),(endpointC h 8 1 22 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 8 1 42 1 (by decide)),(endpointC h 8 1 47 1 (by decide))⟩,⟨(endpointC h 8 1 55 1 (by decide)),⟨(endpointC h 16 0 7 0 (by decide)),(endpointC h 16 1 7 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 0 19 0 (by decide)),(endpointC h 16 1 19 0 (by decide))⟩,⟨(endpointC h 16 0 21 0 (by decide)),⟨(endpointC h 16 0 22 0 (by decide)),(endpointC h 16 0 25 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2629667) (leaf 2629795)) (.fork (leaf 2695203) (.fork (leaf 2695331) (leaf 2727971)))) (.fork (.fork (leaf 3022883) (leaf 3023011)) (.fork (leaf 3121187) (.fork (leaf 3285027) (leaf 3285155))))) (.fork (.fork (.fork (leaf 3350691) (leaf 3481635)) (.fork (leaf 3481763) (.fork (leaf 3530915) (leaf 3580067)))) (.fork (.fork (leaf 3940387) (leaf 3940515)) (.fork (leaf 4071459) (.fork (leaf 4071587) (leaf 4136995)))))) :=
  ⟨⟨⟨⟨(endpointC h 16 0 31 0 (by decide)),(endpointC h 16 1 31 0 (by decide))⟩,⟨(endpointC h 16 0 35 0 (by decide)),⟨(endpointC h 16 1 35 0 (by decide)),(endpointC h 16 0 37 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 0 55 0 (by decide)),(endpointC h 16 1 55 0 (by decide))⟩,⟨(endpointC h 16 0 61 0 (by decide)),⟨(endpointC h 16 0 7 1 (by decide)),(endpointC h 16 1 7 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 16 1 11 1 (by decide)),(endpointC h 16 0 19 1 (by decide))⟩,⟨(endpointC h 16 1 19 1 (by decide)),⟨(endpointC h 16 1 22 1 (by decide)),(endpointC h 16 1 25 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 0 47 1 (by decide)),(endpointC h 16 1 47 1 (by decide))⟩,⟨(endpointC h 16 0 55 1 (by decide)),⟨(endpointC h 16 1 55 1 (by decide)),(endpointC h 16 0 59 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4137123) (leaf 18322096168)) (.fork (leaf 19932708904) (leaf 20335362088))) (.fork (.fork (leaf 20738015272) (leaf 21543321640)) (.fork (leaf 22080192552) (.fork (leaf 22348628008) (leaf 22482845736))))) (.fork (.fork (.fork (leaf 23019716648) (leaf 24764547112)) (.fork (leaf 25569853480) (.fork (leaf 26912030760) (leaf 27448901672)))) (.fork (.fork (leaf 28925296680) (leaf 29327949864)) (.fork (leaf 31475433512) (.fork (leaf 32280739880) (leaf 33354481704)))))) :=
  ⟨⟨⟨⟨(endpointC h 16 1 59 1 (by decide)),(endpointC h 19 0 7 0 (by decide))⟩,⟨(endpointC h 19 0 19 0 (by decide)),(endpointC h 19 0 22 0 (by decide))⟩⟩,⟨⟨(endpointC h 19 0 25 0 (by decide)),(endpointC h 19 0 31 0 (by decide))⟩,⟨(endpointC h 19 0 35 0 (by decide)),⟨(endpointC h 19 0 37 0 (by decide)),(endpointC h 19 0 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 19 0 42 0 (by decide)),(endpointC h 19 0 55 0 (by decide))⟩,⟨(endpointC h 19 0 61 0 (by decide)),⟨(endpointC h 19 0 7 1 (by decide)),(endpointC h 19 0 11 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 19 0 22 1 (by decide)),(endpointC h 19 0 25 1 (by decide))⟩,⟨(endpointC h 19 0 41 1 (by decide)),⟨(endpointC h 19 0 47 1 (by decide)),(endpointC h 19 0 55 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 33891352616) (leaf 34294005800)) (.fork (leaf 18322145326) (.fork (leaf 19932758062) (leaf 20738064430)))) (.fork (.fork (leaf 21543370798) (leaf 22080241710)) (.fork (leaf 22348677166) (.fork (leaf 22482894894) (leaf 24764596270))))) (.fork (.fork (.fork (leaf 25569902638) (leaf 26912079918)) (.fork (leaf 27448950830) (.fork (leaf 28522692654) (leaf 32280789038)))) (.fork (.fork (leaf 33354530862) (leaf 33891401774)) (.fork (leaf 18322194484) (.fork (leaf 19932807220) (leaf 21543419956)))))) :=
  ⟨⟨⟨⟨(endpointC h 19 0 59 1 (by decide)),(endpointC h 19 0 62 1 (by decide))⟩,⟨(endpointC h 22 0 7 0 (by decide)),⟨(endpointC h 22 0 19 0 (by decide)),(endpointC h 22 0 25 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 22 0 31 0 (by decide)),(endpointC h 22 0 35 0 (by decide))⟩,⟨(endpointC h 22 0 37 0 (by decide)),⟨(endpointC h 22 0 38 0 (by decide)),(endpointC h 22 0 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 22 0 61 0 (by decide)),(endpointC h 22 0 7 1 (by decide))⟩,⟨(endpointC h 22 0 11 1 (by decide)),⟨(endpointC h 22 0 19 1 (by decide)),(endpointC h 22 0 47 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 22 0 55 1 (by decide)),(endpointC h 22 0 59 1 (by decide))⟩,⟨(endpointC h 25 0 7 0 (by decide)),⟨(endpointC h 25 0 19 0 (by decide)),(endpointC h 25 0 31 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 22080290868) (leaf 22348726324)) (.fork (leaf 22482944052) (.fork (leaf 24764645428) (leaf 25569951796)))) (.fork (.fork (leaf 26912129076) (leaf 27448999988)) (.fork (leaf 28522741812) (.fork (leaf 28925394996) (leaf 32280838196))))) (.fork (.fork (.fork (leaf 33354580020) (leaf 33891450932)) (.fork (leaf 18322210870) (.fork (leaf 19932823606) (leaf 21543436342)))) (.fork (.fork (leaf 22080307254) (leaf 22348742710)) (.fork (leaf 24764661814) (.fork (leaf 25569968182) (leaf 26912145462)))))) :=
  ⟨⟨⟨⟨(endpointC h 25 0 35 0 (by decide)),(endpointC h 25 0 37 0 (by decide))⟩,⟨(endpointC h 25 0 38 0 (by decide)),⟨(endpointC h 25 0 55 0 (by decide)),(endpointC h 25 0 61 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 25 0 7 1 (by decide)),(endpointC h 25 0 11 1 (by decide))⟩,⟨(endpointC h 25 0 19 1 (by decide)),⟨(endpointC h 25 0 22 1 (by decide)),(endpointC h 25 0 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 25 0 55 1 (by decide)),(endpointC h 25 0 59 1 (by decide))⟩,⟨(endpointC h 26 0 7 0 (by decide)),⟨(endpointC h 26 0 19 0 (by decide)),(endpointC h 26 0 31 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 26 0 35 0 (by decide)),(endpointC h 26 0 37 0 (by decide))⟩,⟨(endpointC h 26 0 55 0 (by decide)),⟨(endpointC h 26 0 61 0 (by decide)),(endpointC h 26 0 7 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 27449016374) (leaf 28522758198)) (.fork (leaf 28925411382) (.fork (leaf 29328064566) (leaf 32280854582)))) (.fork (.fork (leaf 33354596406) (leaf 33891467318)) (.fork (leaf 2236483) (.fork (leaf 2236611) (leaf 2433091))))) (.fork (.fork (.fork (leaf 2433219) (leaf 2482243)) (.fork (leaf 2531395) (.fork (leaf 2531523) (leaf 2629699)))) (.fork (.fork (leaf 2629827) (leaf 2695235)) (.fork (leaf 2695363) (.fork (leaf 2728003) (leaf 2728131)))))) :=
  ⟨⟨⟨⟨(endpointC h 26 0 11 1 (by decide)),(endpointC h 26 0 19 1 (by decide))⟩,⟨(endpointC h 26 0 22 1 (by decide)),⟨(endpointC h 26 0 25 1 (by decide)),(endpointC h 26 0 47 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 26 0 55 1 (by decide)),(endpointC h 26 0 59 1 (by decide))⟩,⟨(endpointC h 32 0 7 0 (by decide)),⟨(endpointC h 32 1 7 0 (by decide)),(endpointC h 32 0 19 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 32 1 19 0 (by decide)),(endpointC h 32 0 22 0 (by decide))⟩,⟨(endpointC h 32 0 25 0 (by decide)),⟨(endpointC h 32 1 25 0 (by decide)),(endpointC h 32 0 31 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 1 31 0 (by decide)),(endpointC h 32 0 35 0 (by decide))⟩,⟨(endpointC h 32 1 35 0 (by decide)),⟨(endpointC h 32 0 37 0 (by decide)),(endpointC h 32 1 37 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2744387) (leaf 3022915)) (.fork (leaf 3023043) (.fork (leaf 3121219) (leaf 3285059)))) (.fork (.fork (leaf 3285187) (leaf 3350723)) (.fork (leaf 3481795) (.fork (leaf 3530947) (leaf 3580099))))) (.fork (.fork (.fork (leaf 3793091) (leaf 3940419)) (.fork (leaf 3940547) (.fork (leaf 4071491) (leaf 4071619)))) (.fork (.fork (leaf 4137155) (leaf 18322407502)) (.fork (leaf 19933020238) (.fork (leaf 20335673422) (leaf 20738326606)))))) :=
  ⟨⟨⟨⟨(endpointC h 32 0 38 0 (by decide)),(endpointC h 32 0 55 0 (by decide))⟩,⟨(endpointC h 32 1 55 0 (by decide)),⟨(endpointC h 32 0 61 0 (by decide)),(endpointC h 32 0 7 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 1 7 1 (by decide)),(endpointC h 32 1 11 1 (by decide))⟩,⟨(endpointC h 32 1 19 1 (by decide)),⟨(endpointC h 32 1 22 1 (by decide)),(endpointC h 32 1 25 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 32 1 38 1 (by decide)),(endpointC h 32 0 47 1 (by decide))⟩,⟨(endpointC h 32 1 47 1 (by decide)),⟨(endpointC h 32 0 55 1 (by decide)),(endpointC h 32 1 55 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 1 59 1 (by decide)),(endpointC h 38 0 7 0 (by decide))⟩,⟨(endpointC h 38 0 19 0 (by decide)),⟨(endpointC h 38 0 22 0 (by decide)),(endpointC h 38 0 25 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 21543632974) (leaf 22080503886)) (.fork (leaf 22348939342) (.fork (leaf 24764858446) (leaf 25570164814)))) (.fork (.fork (leaf 26912342094) (leaf 27449213006)) (.fork (leaf 28522954830) (.fork (leaf 28925608014) (leaf 33354793038))))) (.fork (.fork (.fork (leaf 33891663950) (leaf 18322456660)) (.fork (leaf 19933069396) (.fork (leaf 20738375764) (leaf 21543682132)))) (.fork (.fork (leaf 22080553044) (leaf 22348988500)) (.fork (leaf 22483206228) (.fork (leaf 24764907604) (leaf 25570213972)))))) :=
  ⟨⟨⟨⟨(endpointC h 38 0 31 0 (by decide)),(endpointC h 38 0 35 0 (by decide))⟩,⟨(endpointC h 38 0 37 0 (by decide)),⟨(endpointC h 38 0 55 0 (by decide)),(endpointC h 38 0 61 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 38 0 7 1 (by decide)),(endpointC h 38 0 11 1 (by decide))⟩,⟨(endpointC h 38 0 19 1 (by decide)),⟨(endpointC h 38 0 22 1 (by decide)),(endpointC h 38 0 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 38 0 59 1 (by decide)),(endpointC h 41 0 7 0 (by decide))⟩,⟨(endpointC h 41 0 19 0 (by decide)),⟨(endpointC h 41 0 25 0 (by decide)),(endpointC h 41 0 31 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 41 0 35 0 (by decide)),(endpointC h 41 0 37 0 (by decide))⟩,⟨(endpointC h 41 0 38 0 (by decide)),⟨(endpointC h 41 0 55 0 (by decide)),(endpointC h 41 0 61 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 26912391252) (leaf 27449262164)) (.fork (leaf 28523003988) (.fork (leaf 28925657172) (leaf 32281100372)))) (.fork (.fork (leaf 33354842196) (leaf 33891713108)) (.fork (leaf 34294366292) (.fork (leaf 19933085782) (leaf 21543698518))))) (.fork (.fork (.fork (leaf 22080569430) (leaf 22349004886)) (.fork (leaf 24764923990) (.fork (leaf 26912407638) (leaf 28523020374)))) (.fork (.fork (leaf 33354858582) (leaf 33891729494)) (.fork (leaf 18322686064) (.fork (leaf 19933298800) (leaf 20335951984)))))) :=
  ⟨⟨⟨⟨(endpointC h 41 0 7 1 (by decide)),(endpointC h 41 0 11 1 (by decide))⟩,⟨(endpointC h 41 0 19 1 (by decide)),⟨(endpointC h 41 0 22 1 (by decide)),(endpointC h 41 0 47 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 41 0 55 1 (by decide)),(endpointC h 41 0 59 1 (by decide))⟩,⟨(endpointC h 41 0 62 1 (by decide)),⟨(endpointC h 42 0 19 0 (by decide)),(endpointC h 42 0 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 42 0 35 0 (by decide)),(endpointC h 42 0 37 0 (by decide))⟩,⟨(endpointC h 42 0 55 0 (by decide)),⟨(endpointC h 42 0 7 1 (by decide)),(endpointC h 42 0 19 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 42 0 55 1 (by decide)),(endpointC h 42 0 59 1 (by decide))⟩,⟨(endpointC h 55 0 7 0 (by decide)),⟨(endpointC h 55 0 19 0 (by decide)),(endpointC h 55 0 22 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 20738605168) (leaf 20872822896)) (.fork (leaf 21543911536) (.fork (leaf 22080782448) (leaf 22349217904)))) (.fork (.fork (leaf 22483435632) (leaf 22886088816)) (.fork (leaf 25570443376) (.fork (leaf 26912620656) (leaf 27449491568))))) (.fork (.fork (.fork (leaf 28523233392) (leaf 28925886576)) (.fork (leaf 29328539760) (.fork (leaf 31073370224) (leaf 31476023408)))) (.fork (.fork (leaf 31610241136) (leaf 32281329776)) (.fork (leaf 33355071600) (.fork (leaf 33891942512) (leaf 34294595696)))))) :=
  ⟨⟨⟨⟨(endpointC h 55 0 25 0 (by decide)),(endpointC h 55 0 26 0 (by decide))⟩,⟨(endpointC h 55 0 31 0 (by decide)),⟨(endpointC h 55 0 35 0 (by decide)),(endpointC h 55 0 37 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 55 0 38 0 (by decide)),(endpointC h 55 0 41 0 (by decide))⟩,⟨(endpointC h 55 0 61 0 (by decide)),⟨(endpointC h 55 0 7 1 (by decide)),(endpointC h 55 0 11 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 55 0 19 1 (by decide)),(endpointC h 55 0 22 1 (by decide))⟩,⟨(endpointC h 55 0 25 1 (by decide)),⟨(endpointC h 55 0 38 1 (by decide)),(endpointC h 55 0 41 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 55 0 42 1 (by decide)),(endpointC h 55 0 47 1 (by decide))⟩,⟨(endpointC h 55 0 55 1 (by decide)),⟨(endpointC h 55 0 59 1 (by decide)),(endpointC h 55 0 62 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 72020360470531) (leaf 72022507954179)) (.fork (leaf 638797008801739530532833755139) (leaf 4210947))) (.fork (.fork (leaf 4243715) (leaf 4268551)) (.fork (leaf 4276483) (.fork (leaf 4309251) (leaf 4334095))))) (.fork (.fork (.fork (leaf 4342019) (leaf 4366867)) (.fork (leaf 4374787) (.fork (leaf 4399639) (leaf 11545476112387)))) (.fork (.fork (leaf 11545744547843) (leaf 643768717489364360317315907589)) (.fork (leaf 4243717) (.fork (leaf 4276485) (leaf 4342021)))))) (.fork (.fork (.fork (.fork (leaf 4374789) (leaf 21441080778755)) (.fork (leaf 39033266823171) (.fork (leaf 21441483431939) (leaf 39033669476355)))) (.fork (.fork (leaf 39035280089091) (leaf 648721082183211673325238550535)) (.fork (leaf 4342023) (.fork (leaf 22541129293831) (leaf 40133315338247))))) (.fork (.fork (.fork (leaf 40134925950983) (leaf 22541129293829)) (.fork (leaf 40133315338245) (.fork (leaf 40134925950981) (leaf 40134926016521)))) (.fork (.fork (leaf 653673445696395303623195672580) (leaf 44535120011273)) (.fork (leaf 57729259741193) (.fork (leaf 4227337) (leaf 14844279480323))))))) (.fork (.fork (.fork (.fork (.fork (leaf 14844413698051) (leaf 23641312026627)) (.fork (leaf 41233498071043) (.fork (leaf 24740152582149) (leaf 24740957921293)))) (.fork (.fork (leaf 42334217707533) (leaf 42334217674757)) (.fork (leaf 42334217805837) (.fork (leaf 25839664226311) (leaf 43431850270727))))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 43432789811215)) (.fork (leaf 43433863553039) (.fork (leaf 43433863536647) (leaf 668530540958600925356459376646)))) (.fork (.fork (leaf 668530539777937239348428750854) (leaf 44535522664463)) (.fork (leaf 61028197326863) (.fork (leaf 4210959) (leaf 4260111)))))) (.fork (.fork (.fork (.fork (leaf 18143082831881) (leaf 79716807745551)) (.fork (leaf 79716807745545) (.fork (leaf 673482905652448238364382035976) (leaf 673482905652448238364382052360)))) (.fork (.fork (leaf 673482905652448238364382052364) (leaf 673482905652448230117843501064)) (.fork (leaf 673482905652376172523805573128) (.fork (leaf 673482904471784551806394269704) (leaf 673463561658670717739598970888))))) (.fork (.fork (.fork (leaf 4227345) (leaf 4260113)) (.fork (leaf 4292881) (.fork (leaf 4342033) (leaf 4374801)))) (.fork (.fork (leaf 29139004465157) (leaf 46732801122309)) (.fork (leaf 683387635040142859982382211090) (.fork (leaf 683387635040034771392100712452) (leaf 64327134912533)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4227349) (leaf 4325653)) (.fork (leaf 4342037) (leaf 47830836371463))) (.fork (.fork (leaf 47832446984199) (leaf 688339999733882083300511727622)) (.fork (leaf 688339998553290462583100424198) (.fork (leaf 65426780774423) (leaf 4210967))))) (.fork (.fork (.fork (leaf 4260119) (leaf 85216110813211)) (.fork (leaf 85216110829595) (.fork (leaf 698225385127853240133640929290) (leaf 4210971)))) (.fork (.fork (leaf 4292891) (leaf 4325659)) (.fork (leaf 4342043) (.fork (leaf 4374811) (leaf 18143888236565)))))) (.fork (.fork (.fork (.fork (leaf 18143888236557) (leaf 51129505521691)) (.fork (leaf 18144022454287) (.fork (leaf 34636831121435) (leaf 52229017165851)))) (.fork (.fork (leaf 34636696870927) (leaf 35736342749201)) (.fork (leaf 53330676293663) (.fork (leaf 35736342732817) (leaf 53330676293661))))) (.fork (.fork (.fork (leaf 713101823203087120943374598160) (leaf 4227361)) (.fork (leaf 4292897) (.fork (leaf 4342049) (leaf 4374817)))) (.fork (.fork (leaf 54428308889603) (leaf 54428443107331)) (.fork (leaf 54428711542787) (.fork (leaf 54429248413699) (leaf 29140078370853))))))) (.fork (.fork (.fork (.fork (.fork (leaf 24741763391493) (leaf 55528357437477)) (.fork (leaf 29140078338053) (.fork (leaf 55528894341157) (leaf 30239724216359)))) (.fork (.fork (leaf 25841275035655) (leaf 30239321546759)) (.fork (leaf 56628540153895) (.fork (leaf 30239724199943) (leaf 727958917284696619459446849542))))) (.fork (.fork (.fork (leaf 31339772715047) (leaf 4210983)) (.fork (leaf 4260135) (.fork (leaf 732911281978543932467369508872) (leaf 732911281978543932467369525256)))) (.fork (.fork (leaf 732911281978543928618877485064) (leaf 732911281978507899821858521096)) (.fork (leaf 732911281978543932467369525284) (.fork (leaf 732911280207620468745741565960) (leaf 4227369)))))) (.fork (.fork (.fork (.fork (leaf 4260137) (leaf 4276521)) (.fork (leaf 4358441) (.fork (leaf 32438747504683) (leaf 58827026571307)))) (.fork (.fork (leaf 737863646672391243276268879882) (leaf 4292907)) (.fork (leaf 4309291) (.fork (leaf 4358443) (leaf 4374827))))) (.fork (.fork (.fork (leaf 95111044505643) (leaf 95110776053797)) (.fork (leaf 95110776053773) (.fork (leaf 95115071037483) (leaf 95111044505637)))) (.fork (.fork (leaf 95111044505613) (leaf 95111849812005)) (.fork (leaf 95110776004621) (.fork (leaf 95115071037477) (leaf 95111849811981))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 95115071168557) (leaf 95115071037453)) (.fork (leaf 742796666782183246296282071052) (leaf 4227373))) (.fork (.fork (leaf 4243757) (leaf 4292909)) (.fork (leaf 4309293) (.fork (leaf 4358445) (leaf 4374829))))) (.fork (.fork (.fork (leaf 61026049810471) (leaf 96210421899303)) (.fork (leaf 96214716899371) (.fork (leaf 747768376060085867642511212558) (leaf 747768376060085868192602570766)))) (.fork (.fork (leaf 747768376060085868192602603534) (leaf 747768376060085868192602603558)) (.fork (leaf 747768374289135386171611070478) (.fork (leaf 4210991) (leaf 4292911)))))) (.fork (.fork (.fork (.fork (leaf 4358447) (leaf 26941189365801)) (.fork (leaf 35737416622125) (.fork (leaf 26941189365777) (leaf 62125695688749)))) (.fork (.fork (leaf 35737416605737) (leaf 26941055115281)) (.fork (leaf 62125695672361) (.fork (leaf 35737416605713) (leaf 62126769446957))))) (.fork (.fork (.fork (leaf 62125695672337) (leaf 32439284441139)) (.fork (leaf 63225610018867) (.fork (leaf 31339772813363) (leaf 64324987412501)))) (.fork (.fork (leaf 64325255864341) (leaf 762625470141591779518863147028)) (.fork (leaf 762625470141591777869394378772) (.fork (leaf 762625470141573763470884896788) (leaf 762625470141591779518863261716))))))) (.fork (.fork (.fork (.fork (.fork (leaf 762625470141591779518863261732) (leaf 762625468075538427215415115796)) (.fork (leaf 4227381) (.fork (leaf 4243765) (leaf 4374837)))) (.fork (.fork (leaf 34638307680295) (leaf 767577834835439090877182820374)) (.fork (leaf 767577834835439091427274178582) (.fork (leaf 767577834835439091427274276902) (leaf 767577832769376733023948816406))))) (.fork (.fork (.fork (leaf 35738356228151) (leaf 4210999)) (.fork (leaf 4358455) (.fork (leaf 35737953558581) (leaf 31339772813353)))) (.fork (.fork (leaf 35737953558569) (leaf 35737953542185)) (.fork (leaf 34638576050203) (.fork (leaf 67624193450011) (leaf 32439015923739)))))) (.fork (.fork (.fork (.fork (leaf 67623924949019) (leaf 67623924883483)) (.fork (leaf 35738222026797) (.fork (leaf 33539064504365) (leaf 35738221977645)))) (.fork (.fork (leaf 68723839311917) (leaf 68723570810925)) (.fork (leaf 68723570745373) (.fork (leaf 35738356244535) (leaf 35738356244527))))) (.fork (.fork (.fork (leaf 35738356211759) (leaf 35738356211743)) (.fork (leaf 69823350956087) (.fork (leaf 35738356146207) (leaf 787387293610796814962434359326)))) (.fork (.fork (leaf 4211007) (leaf 35738356260897)) (.fork (leaf 35738356228129) (.fork (leaf 70922862534689) (leaf 792339658304644127970357018656)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644129070137081888) (leaf 792339658304644129070137147440)) (.fork (leaf 792339655980340863884071403552) (.fork (leaf 4227393) (leaf 4260161)))) (.fork (.fork (leaf 4292929) (leaf 4325697)) (.fork (leaf 4358465) (.fork (leaf 4399639) (leaf 54430456635395))))) (.fork (.fork (.fork (leaf 54430590853123) (leaf 54430859288579)) (.fork (leaf 54431396159491) (.fork (leaf 46734412161093) (leaf 55530505183301)))) (.fork (.fork (leaf 42336097181701) (leaf 55531042054213)) (.fork (leaf 46734143692805) (.fork (leaf 46734412128261) (leaf 44535388905541)))))) (.fork (.fork (.fork (.fork (leaf 48933972287557) (leaf 51132995575877)) (.fork (leaf 47834058006599) (.fork (leaf 56630151028807) (leaf 43435608825863)))) (.fork (.fork (leaf 807196751205662006868798095366) (leaf 44535523123271)) (.fork (leaf 48934106505287) (.fork (leaf 52232641437767) (leaf 4211015))))) (.fork (.fork (.fork (leaf 40136939708425) (leaf 48933166964745)) (.fork (leaf 57729259986953) (.fork (leaf 57730333745221) (leaf 48933166948361)))) (.fork (.fork (leaf 57729259970569) (leaf 48933703852041)) (.fork (leaf 57730333745161) (.fork (leaf 812149115899509319876720754696) (leaf 812149115899509319876720771080))))))) (.fork (.fork (.fork (.fork (.fork (leaf 812149115899509316028228730888) (leaf 812149115899473287231209766920)) (.fork (leaf 812149115309177476872504115208) (.fork (leaf 812149115899509319876720771140) (leaf 62129454063689)))) (.fork (.fork (leaf 4227401) (leaf 4260169)) (.fork (leaf 4276553) (.fork (leaf 4309321) (leaf 4342089))))) (.fork (.fork (.fork (leaf 4391241) (leaf 50033081294923)) (.fork (leaf 58829174317131) (.fork (leaf 817101480593356630685620125706) (leaf 44535523156043)))) (.fork (.fork (leaf 4211019) (leaf 4292939)) (.fork (leaf 42336231399437) (.fork (leaf 822053845287203943693542785036) (leaf 822053845287203942044074016780)))))) (.fork (.fork (.fork (.fork (leaf 822053845287203943693542834188) (leaf 822053845287149898848545570828)) (.fork (leaf 822053844696854088489839919116) (.fork (leaf 822053845287203943693542834244) (leaf 4227405)))) (.fork (.fork (leaf 4243789) (leaf 4292941)) (.fork (leaf 4309325) (.fork (leaf 4342093) (leaf 4391245))))) (.fork (.fork (.fork (leaf 43435743043599) (leaf 61029271330891)) (.fork (leaf 52232104534031) (.fork (leaf 61028197556239) (leaf 61028197523471)))) (.fork (.fork (leaf 827006209981051255051862458382) (leaf 827006209981051255601953816590)) (.fork (leaf 827006209981051255601953849358) (.fork (leaf 827006209980988204657079271438) (leaf 827006209390692394298373619726)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 827006209981051255601953849414) (leaf 62129856716879)) (.fork (leaf 4211023) (leaf 4292943))) (.fork (.fork (leaf 44535523156041) (leaf 62127843434573)) (.fork (leaf 44535523155985) (.fork (leaf 62127843434569) (leaf 44535523123217))))) (.fork (.fork (.fork (leaf 62127843418185) (leaf 44535388905489)) (.fork (leaf 62127843418129) (.fork (leaf 62127843385361) (leaf 836910939368709853920291733522)))) (.fork (.fork (leaf 836910939368709852820780105746) (leaf 4211027)) (.fork (leaf 4325715) (.fork (leaf 4342099) (leaf 4391251)))))) (.fork (.fork (.fork (.fork (leaf 117103961743381) (leaf 841863304062557166928214392852)) (.fork (leaf 841863304062557165278745624596) (.fork (leaf 841863303177095435342177665044) (leaf 841863304062557166928214507588)))) (.fork (.fork (leaf 4342101) (leaf 52232775720983)) (.fork (leaf 846815668756404478286534066198) (.fork (leaf 846815668756404478836625424406) (leaf 846815668756377456688769843222))))) (.fork (.fork (.fork (leaf 846815668756404478836625522710) (leaf 846815667870933741150711365654)) (.fork (leaf 846815668756404478836625522758) (.fork (leaf 846786653651262990050518417430) (leaf 4211031)))) (.fork (.fork (leaf 4260183) (leaf 4342103)) (.fork (leaf 48934106603593) (.fork (leaf 851768033450251791294591041560) (leaf 4342105))))))) (.fork (.fork (.fork (.fork (.fork (leaf 51133398212635) (leaf 67626206978075)) (.fork (leaf 52232909905947) (.fork (leaf 52232909840411) (leaf 67626072694811)))) (.fork (.fork (leaf 67626072629275) (leaf 68725987057755)) (.fork (leaf 51133398294605) (.fork (leaf 68725718605909) (leaf 68725718605901))))) (.fork (.fork (.fork (leaf 68725987057741) (leaf 68725718556749)) (.fork (leaf 51132995575837) (.fork (leaf 68725718556701) (leaf 68725718491165)))) (.fork (.fork (leaf 52232909938767) (leaf 4366867)) (.fork (leaf 124801751244899) (.fork (leaf 876496006111077417330701516834) (leaf 4211043)))))) (.fork (.fork (.fork (.fork (leaf 4243811) (leaf 4276579)) (.fork (leaf 4309347) (.fork (leaf 4358499) (leaf 4391267)))) (.fork (.fork (leaf 59930430972003) (leaf 64328477483107)) (.fork (leaf 57731139264549) (.fork (leaf 881482221023039860632889884708) (leaf 4358501))))) (.fork (.fork (.fork (leaf 61029942616163) (leaf 57731273482279)) (.fork (leaf 61029808365639) (.fork (leaf 61029808365607) (leaf 886434585716887172541300916262)))) (.fork (.fork (leaf 4358503) (leaf 62129454243913)) (.fork (leaf 62129454243881) (.fork (leaf 57731273269289) (leaf 62129454227529)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 62129454227497) (leaf 57731139051561)) (.fork (leaf 62129453998121) (leaf 67627415068771))) (.fork (.fork (leaf 61030076801099) (leaf 67627146567755)) (.fork (leaf 67627146567723) (.fork (leaf 58830516477995) (leaf 62129722712109))))) (.fork (.fork (.fork (leaf 59930564993069) (leaf 68727060930605)) (.fork (leaf 62129722466349) (.fork (leaf 68726792429613) (leaf 68726792233005)))) (.fork (.fork (leaf 62129856929871) (leaf 62129856929839)) (.fork (leaf 62129856897103) (.fork (leaf 62129856897071) (leaf 62129856700463)))))) (.fork (.fork (.fork (.fork (leaf 61029808201775) (leaf 906244044492244896076461097006)) (.fork (leaf 906244044492249402425136169006) (.fork (leaf 4211055) (leaf 4260207)))) (.fork (.fork (leaf 4309359) (leaf 4358511)) (.fork (leaf 4391279) (.fork (leaf 911196409186092209084383756336) (leaf 911196409186092210184163819568))))) (.fork (.fork (.fork (leaf 911196408632676376074215096368) (leaf 911196409186092210184164016176)) (.fork (leaf 4227441) (.fork (leaf 4260209) (leaf 4292977)))) (.fork (.fork (leaf 4309361) (leaf 4334095)) (.fork (leaf 4358513) (.fork (leaf 67627817787491) (leaf 64329148555315))))))) (.fork (.fork (.fork (.fork (.fork (leaf 67627952005219) (leaf 67627683438675)) (.fork (leaf 67627683438643) (.fork (leaf 68727329415221) (leaf 68727329300565)))) (.fork (.fork (leaf 68727329300533) (leaf 68727329169461)) (.fork (leaf 921101138131064978430174593076) (.fork (leaf 4325749) (leaf 4301323))))) (.fork (.fork (.fork (leaf 137997233135739) (leaf 68727732068443)) (.fork (leaf 68727732068411) (.fork (leaf 137997098901619) (leaf 68727732002907)))) (.fork (.fork (leaf 68727732002875) (leaf 137997098901611)) (.fork (leaf 137997098901595) (.fork (leaf 137997098901563) (leaf 70926889607285)))))) (.fork (.fork (.fork (.fork (leaf 70926889607261) (leaf 70926889558109)) (.fork (leaf 940910596906454227163330347068) (.fork (leaf 4227453) (leaf 4243837)))) (.fork (.fork (leaf 4268551) (leaf 4325757)) (.fork (leaf 4358525) (.fork (leaf 4391293) (leaf 4235779))))) (.fork (.fork (.fork (leaf 70927023841345) (leaf 70927023743041)) (.fork (leaf 70926889525313) (.fork (leaf 70926889394241) (leaf 74225961426947)))) (.fork (.fork (leaf 955748349207967563039883952259) (leaf 4407683)) (.fork (leaf 4432411) (.fork (leaf 4440451) (leaf 4473219))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4497955) (leaf 4505987)) (.fork (leaf 4538755) (leaf 4571523))) (.fork (.fork (leaf 108311090339971) (leaf 108311895646339)) (.fork (leaf 960700713901814876047806603268) (.fork (leaf 4424069) (leaf 4440453))))) (.fork (.fork (.fork (leaf 4473221) (leaf 4505989)) (.fork (leaf 78624276406403) (.fork (leaf 83022322917507) (leaf 91818415939715)))) (.fork (.fork (leaf 83022725570691) (leaf 91818818592899)) (.fork (leaf 91819355463811) (.fork (leaf 109411541508227) (leaf 109412615250051)))))) (.fork (.fork (.fork (.fork (leaf 84122371432583) (leaf 92918464454791)) (.fork (leaf 92919001325703) (.fork (leaf 110511187370119) (leaf 84122371432581)))) (.fork (.fork (leaf 92918464454789) (leaf 92919001325701)) (.fork (leaf 110511187370117) (.fork (leaf 92919001391241) (leaf 110511187435657))))) (.fork (.fork (.fork (leaf 110512261243017) (leaf 970605443289473469417939566600)) (.fork (leaf 101716168220809) (.fork (leaf 4456841) (leaf 85221614641283)))) (.fork (.fork (leaf 85221748859011) (leaf 111610833232003)) (.fork (leaf 95117487743109) (.fork (leaf 95118293082253) (leaf 96216999387271))))))) (.fork (.fork (.fork (.fork (.fork (leaf 113809185431687) (leaf 96217938927759)) (.fork (leaf 113811198713999) (.fork (leaf 113811198697607) (leaf 985462537371051437238592258062)))) (.fork (.fork (leaf 985462536780692576485103419406) (leaf 114912857825423)) (.fork (leaf 131405532487823) (.fork (leaf 4407695) (leaf 4456847))))) (.fork (.fork (.fork (leaf 4489615) (leaf 4505999)) (.fork (leaf 4538767) (.fork (leaf 990414902064898750246514917392) (leaf 990414902064898750246649135120)))) (.fork (.fork (leaf 990414902064898750246649167888) (leaf 990414902064831194602836918288)) (.fork (leaf 990414901474535384244131266576) (.fork (leaf 990405230067978467210733617168) (leaf 990414902064898750246649168008)))))) (.fork (.fork (.fork (.fork (leaf 4424081) (leaf 4456849)) (.fork (leaf 4489617) (.fork (leaf 4506001) (leaf 4538769)))) (.fork (.fork (leaf 4571537) (leaf 85222151577731)) (.fork (leaf 85222285795459) (.fork (leaf 116008879808643) (leaf 86321931657349))))) (.fork (.fork (.fork (leaf 99516339658901) (leaf 117108525703317)) (.fork (leaf 99516071190661) (.fork (leaf 117108257235077) (leaf 117110136316053)))) (.fork (.fork (leaf 117110136283269) (leaf 1000319631452557347465475424276)) (.fork (leaf 101716973527189) (.fork (leaf 119311307055253) (leaf 134704470073493)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4473237) (leaf 87421443301511)) (.fork (leaf 118208171548823) (.fork (leaf 118207768879239) (leaf 1005271996146404660473263865878)))) (.fork (.fork (leaf 119311441272983) (leaf 4407703)) (.fork (leaf 4456855) (.fork (leaf 4522391) (leaf 1010224360840251973481186525208))))) (.fork (.fork (.fork (leaf 1010224360840251973481320742936) (leaf 1010224360840220446634527490072)) (.fork (leaf 1010224360840251973481320841240) (.fork (leaf 1010224359954776731096469012504) (leaf 1010214688548219814063071363096)))) (.fork (.fork (leaf 1010224360840251973481320841352) (leaf 4424089)) (.fork (leaf 4456857) (.fork (leaf 4473241) (leaf 4522393)))))) (.fork (.fork (.fork (.fork (leaf 4538777) (leaf 4571545)) (.fork (leaf 87421711769627) (.fork (leaf 120407060602907) (leaf 120407194820635)))) (.fork (.fork (leaf 1015176725534081272640691126410) (leaf 4407707)) (.fork (leaf 4489627) (.fork (leaf 4522395) (leaf 4538779))))) (.fork (.fork (.fork (leaf 4571547) (leaf 121506572230805)) (.fork (leaf 1020129090227928585098253926428) (.fork (leaf 4440477) (leaf 87421577519247)))) (.fork (.fork (leaf 105014032031895) (leaf 122606218076311)) (.fork (leaf 122606218076303) (.fork (leaf 124805644050563) (leaf 124805778268291))))))) (.fork (.fork (.fork (.fork (.fork (leaf 124806583574659) (leaf 99517413531813)) (.fork (leaf 95119098552453) (.fork (leaf 125905692598437) (leaf 99517413499013)))) (.fork (.fork (leaf 96218610196615) (leaf 127005338443943)) (.fork (leaf 1044890913106887354177939357734) (.fork (leaf 1044890913106860332580175134758) (leaf 4407719))))) (.fork (.fork (.fork (leaf 4456871) (leaf 4473255)) (.fork (leaf 4506023) (.fork (leaf 4555175) (leaf 4571559)))) (.fork (.fork (leaf 128104447402121) (leaf 1049843277800734667185862017064)) (.fork (leaf 1049843277800734667185996234792) (.fork (leaf 1049843277800703140339202981928) (leaf 1049843277505555235159850156072)))))) (.fork (.fork (.fork (.fork (leaf 1049843277800734667185996464168) (leaf 1049828770395719859609753681960)) (.fork (leaf 136904835539113) (.fork (leaf 4424105) (leaf 4456873)))) (.fork (.fork (leaf 4473257) (leaf 4506025)) (.fork (leaf 4555177) (.fork (leaf 4571561) (leaf 102816082665643))))) (.fork (.fork (.fork (leaf 129204361732267) (leaf 97318390292525)) (.fork (leaf 95119232770093) (.fork (leaf 103915460059181) (leaf 95119232573485)))) (.fork (.fork (leaf 130303739125805) (leaf 97318390243373)) (.fork (leaf 103915728511021) (.fork (leaf 97318390046765) (leaf 130304007577645))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 103915460010029) (leaf 95118829920301)) (.fork (leaf 130303739076653) (leaf 103915459813421))) (.fork (.fork (leaf 130304812884013) (leaf 130303738880045)) (.fork (leaf 105015105871919) (.fork (leaf 131403384938543) (leaf 1064700371882245078263190896686))))) (.fork (.fork (.fork (leaf 1064700371882249584611597336622) (leaf 1064700371882249584611865772078)) (.fork (leaf 1064700371365736244199323451438) (.fork (leaf 1064700371882249584611865968686) (leaf 1064685864255900868649226977326)))) (.fork (.fork (leaf 140203773124783) (leaf 4407727)) (.fork (leaf 4489647) (.fork (leaf 97318524526761) (leaf 97318524526737)))))) (.fork (.fork (.fork (.fork (leaf 132503030849709) (leaf 97318390276241)) (.fork (leaf 132503030833321) (.fork (leaf 132503030833297) (leaf 1074605100974805312646807699506)))) (.fork (.fork (leaf 4407731) (leaf 4555187)) (.fork (leaf 134702322327605) (.fork (leaf 1079557465668652625654730358836) (leaf 1079557465521065160616904392756))))) (.fork (.fork (.fork (leaf 1079557465668652625655669882932) (leaf 1079557465668652625655670014004)) (.fork (leaf 1079540540559590555808458506292) (.fork (leaf 136905640845493) (leaf 4424117)))) (.fork (.fork (leaf 4440501) (leaf 4473269)) (.fork (leaf 4555189) (.fork (leaf 4571573) (leaf 101716973658265))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136901614280873) (leaf 136901614280857)) (.fork (leaf 136901614182553) (.fork (leaf 103916399665325) (leaf 103915996946589)))) (.fork (.fork (leaf 139100905971885) (leaf 140200551866543)) (.fork (leaf 140200551768223) (.fork (leaf 4596271) (leaf 124807791796355))))) (.fork (.fork (.fork (leaf 124807926014083) (leaf 124808194449539)) (.fork (leaf 124808731320451) (.fork (leaf 1119166712108022117865006071876) (leaf 1119166711812874212685653246020)))) (.fork (.fork (leaf 4440517) (leaf 4473285)) (.fork (leaf 4587973) (.fork (leaf 1124119076801860423673539772486) (leaf 1124119076506712518494186946630)))))) (.fork (.fork (.fork (.fork (leaf 4407751) (leaf 4456903)) (.fork (leaf 4587975) (.fork (leaf 131406606491791) (leaf 1143928535577245169356555534414)))) (.fork (.fork (leaf 1143928535577249675704961974350) (leaf 1143928535577249675705230409806)) (.fork (leaf 1143928535577249675705230868558) (.fork (leaf 123710025113807) (leaf 132507191877839))))) (.fork (.fork (.fork (leaf 4407759) (leaf 132506252353743)) (.fork (leaf 123709085573265) (.fork (leaf 132505178595473) (leaf 132505178546321)))) (.fork (.fork (leaf 132506252353681) (leaf 1148880899717676649354309533776)) (.fork (leaf 141303419248849) (.fork (leaf 4456913) (leaf 4489681)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4587985) (leaf 1153833264669805403740172337234)) (.fork (leaf 1153833264669796396540917596242) (leaf 4407763))) (.fork (.fork (leaf 4522451) (leaf 4587987)) (.fork (leaf 134705007206611) (.fork (leaf 121510330785877) (leaf 134705007206597))))) (.fork (.fork (.fork (leaf 134705007206549) (leaf 1158785629363652716748094996564)) (.fork (leaf 1158785629216065251710269030484) (.fork (leaf 1158785629363652716749034520660) (leaf 1158778375661147563935220793428)))) (.fork (.fork (leaf 123709890961621) (leaf 4440533)) (.fork (leaf 4473301) (.fork (leaf 135804653068439) (leaf 135804653068375)))))) (.fork (.fork (.fork (.fork (leaf 1163737994057491022557568221270) (leaf 1163737994057491022557568614486)) (.fork (leaf 4407767) (.fork (leaf 123709622509781) (leaf 136903762043093)))) (.fork (.fork (leaf 119311441764505) (leaf 136904298930391)) (.fork (leaf 123709622509721) (.fork (leaf 136903762043033) (leaf 136904298930389))))) (.fork (.fork (.fork (leaf 123709622493337) (leaf 136903762026649)) (.fork (leaf 136904298930377) (.fork (leaf 136904298930329) (leaf 122610379350171)))) (.fork (.fork (leaf 121510733439131) (leaf 123709890978005)) (.fork (leaf 123709890928797) (.fork (leaf 1178595087880760525202285363292) (leaf 4424157))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4440541) (leaf 4489693)) (.fork (leaf 140202833862875) (.fork (leaf 123710025162959) (leaf 140202833862871)))) (.fork (.fork (leaf 140202833862863) (leaf 140202833862815)) (.fork (leaf 140202699579551) (.fork (leaf 141304358772959) (leaf 123710025212113))))) (.fork (.fork (.fork (leaf 1188499817268446144018875940960) (leaf 1188499817268455151218130681952)) (.fork (leaf 1188499817268455153417153937504) (.fork (leaf 1188499817268455153417690808416) (leaf 1188490447982663666200514658400)))) (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 4424161)) (.fork (leaf 4489697) (.fork (leaf 4522465) (leaf 4538849)))))) (.fork (.fork (.fork (.fork (leaf 4563499) (leaf 4588001)) (.fork (leaf 127008962797667) (.fork (leaf 129208120270947) (leaf 1193447346517305449837751713954)))) (.fork (.fork (leaf 4407779) (leaf 4440547)) (.fork (leaf 4473315) (.fork (leaf 4506083) (leaf 4555235))))) (.fork (.fork (.fork (leaf 4588003) (leaf 128108474425541)) (.fork (leaf 135805726941411) (.fork (leaf 131407143526567) (leaf 135805190037671)))) (.fork (.fork (leaf 127008828350631) (leaf 136905372803303)) (.fork (leaf 132506789404873) (.fork (leaf 132506789404841) (leaf 136904835915945))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136905372803301) (leaf 132506789388489)) (.fork (leaf 132506789388457) (leaf 136904835899561))) (.fork (.fork (leaf 136905372803273) (leaf 136905372803241)) (.fork (leaf 136904835670185) (.fork (leaf 141303956250857) (leaf 138004750229731))))) (.fork (.fork (.fork (leaf 132507057873069) (leaf 132507057823917)) (.fork (leaf 139104396091565) (.fork (leaf 140203907735787) (leaf 132507192090831)))) (.fork (.fork (leaf 132507192090799) (leaf 140203907735783)) (.fork (leaf 132507192058063) (.fork (leaf 132507192058031) (leaf 140203907735759)))))) (.fork (.fork (.fork (.fork (leaf 140203907735727) (leaf 132507191861423)) (.fork (leaf 140203773485231) (.fork (leaf 140203773452495) (leaf 140203773255855)))) (.fork (.fork (leaf 141304358904047) (leaf 132507192107241)) (.fork (leaf 141303419363565) (.fork (leaf 132507192074449) (leaf 1228113899115946189564484649072))))) (.fork (.fork (.fork (leaf 1228113899115955196763739390064) (leaf 1228113899115955198962762645616)) (.fork (leaf 1228109365533442170262822191216) (.fork (leaf 1228113899115955198964373258352) (leaf 1228113899115955198964373520496)))) (.fork (.fork (leaf 4424177) (leaf 4456945)) (.fork (leaf 4489713) (.fork (leaf 4506097) (leaf 4530727))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4555249) (leaf 4588017)) (.fork (leaf 135806129692899) (.fork (leaf 138005152948451) (leaf 134706483716307)))) (.fork (.fork (leaf 138005287166179) (leaf 135805995344083)) (.fork (leaf 138005018599635) (.fork (leaf 138005018599603) (leaf 133605898215603))))) (.fork (.fork (.fork (leaf 136905641320661) (leaf 136905641320629)) (.fork (leaf 139104664576181) (.fork (leaf 139104933028021) (leaf 136905641205973)))) (.fork (.fork (leaf 136905641205941) (leaf 136905641074869)) (.fork (leaf 140204444672243) (.fork (leaf 136905775538391) (leaf 140204444672231)))))) (.fork (.fork (.fork (.fork (leaf 140204444672215) (leaf 141304358969591)) (.fork (leaf 136905641238713) (.fork (leaf 1247920940039696207939779362936) (leaf 1247920940039705215139034103928)))) (.fork (.fork (leaf 1247918824308831417896466317432) (leaf 1247920940039705221736103870584)) (.fork (leaf 1247920940039705221737177874552) (.fork (leaf 4424185) (leaf 4456953))))) (.fork (.fork (.fork (leaf 4473337) (leaf 4497955)) (.fork (leaf 4522489) (.fork (leaf 4555257) (leaf 4588025)))) (.fork (.fork (leaf 140204578857179) (leaf 140204578857147)) (.fork (leaf 140204578857083) (.fork (leaf 140204578791643) (leaf 140204578791611)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 140204578791547) (leaf 140204578660475)) (.fork (leaf 140204578398331) (.fork (leaf 4465183) (leaf 140204578889967)))) (.fork (.fork (leaf 140204578889951) (leaf 140204578889919)) (.fork (leaf 140204578824415) (.fork (leaf 140204578693311) (leaf 140204310388959))))) (.fork (.fork (.fork (leaf 140204310257855) (leaf 1262776220732490710621275799678)) (.fork (leaf 4407807) (.fork (leaf 4432411) (leaf 4489727)))) (.fork (.fork (leaf 4555263) (leaf 141304358969585)) (.fork (leaf 141304358969569) (.fork (leaf 141304358904033) (leaf 141303956250849)))))) (.fork (.fork (.fork (.fork (leaf 1089541) (leaf 1105927)) (.fork (leaf 1122313) (.fork (leaf 1155085) (leaf 1171471)))) (.fork (.fork (leaf 1220629) (leaf 1237015)) (.fork (leaf 1286173) (.fork (leaf 1351717) (leaf 1368103))))) (.fork (.fork (.fork (leaf 1384489) (leaf 1400875)) (.fork (leaf 1515577) (.fork (leaf 1531963) (leaf 1564735)))) (.fork (.fork (leaf 1613893) (leaf 1630279)) (.fork (leaf 1646665) (.fork (leaf 1663051) (leaf 1679437))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1695823) (leaf 1712209)) (.fork (leaf 1728595) (.fork (leaf 1777753) (leaf 1810525)))) (.fork (.fork (leaf 1826911) (leaf 1843297)) (.fork (leaf 1876069) (.fork (leaf 1892455) (leaf 1908841))))) (.fork (.fork (.fork (leaf 1941613) (leaf 1957999)) (.fork (leaf 1974385) (.fork (leaf 1990771) (leaf 2007157)))) (.fork (.fork (leaf 2023543) (leaf 2072701)) (.fork (leaf 2089087) (.fork (leaf 2105473) (leaf 96216998600721)))))) (.fork (.fork (.fork (.fork (leaf 98416021889041) (leaf 99515533533201)) (.fork (leaf 118207231483921) (.fork (leaf 137998441078801) (leaf 98418035154991)))) (.fork (.fork (leaf 138000454344751) (leaf 138003004481621)) (.fork (leaf 9663807499) (.fork (leaf 9664815120) (leaf 11274616843))))) (.fork (.fork (.fork (leaf 11275427880) (leaf 11678081070)) (.fork (leaf 12080021515) (.fork (leaf 12080734260) (leaf 12214951990)))) (.fork (.fork (leaf 13825064971) (leaf 13825564750)) (.fork (leaf 14227767307) (.fork (leaf 16107044875) (leaf 16107266160)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 9866182672) (leaf 9663963152)) (.fork (leaf 10939924496) (leaf 92368640737296))) (.fork (.fork (leaf 95667175669776) (leaf 98965710602256)) (.fork (leaf 100065222246416) (.fork (leaf 9664225296) (leaf 13087408144))))) (.fork (.fork (.fork (leaf 113259361976336) (leaf 116557896908816)) (.fork (leaf 117657408552976) (.fork (leaf 131951059927056) (leaf 11275493416)))) (.fork (.fork (leaf 11678146606) (leaf 12080799796)) (.fork (leaf 12215017526) (.fork (leaf 13825630286) (leaf 14362501206)))))) (.fork (.fork (.fork (.fork (leaf 16107331696) (leaf 11274616867)) (.fork (leaf 11275624488) (.fork (leaf 11678277678) (leaf 12080021539)))) (.fork (.fork (leaf 12080930868) (leaf 12215148598)) (.fork (leaf 13825064995) (.fork (leaf 13825761358) (leaf 14227767331))))) (.fork (.fork (.fork (leaf 14228414548) (leaf 16107044899)) (.fork (leaf 16107462768) (.fork (leaf 95668786282536) (leaf 98967321215016)))) (.fork (.fork (leaf 100066832859176) (leaf 11274838056)) (.fork (leaf 13087604776) (.fork (leaf 113260972589096) (leaf 116559507521576))))))) (.fork (.fork (.fork (.fork (.fork (leaf 117659019165736) (leaf 131952670539816)) (.fork (leaf 98967723868206) (.fork (leaf 100067235512366) (leaf 11677491246)))) (.fork (.fork (leaf 13087653934) (leaf 113261375242286)) (.fork (leaf 116559910174766) (.fork (leaf 117659421818926) (leaf 131953073193006))))) (.fork (.fork (.fork (leaf 100067638165556) (leaf 13087703092)) (.fork (leaf 113261777895476) (.fork (leaf 116560312827956) (leaf 117659824472116)))) (.fork (.fork (leaf 131953475846196) (leaf 12214362166)) (.fork (leaf 13087719478) (.fork (leaf 113261912113206) (leaf 116560447045686)))))) (.fork (.fork (.fork (.fork (leaf 117659958689846) (leaf 131953610063926)) (.fork (leaf 13825065027) (.fork (leaf 13826023502) (leaf 14227767363)))) (.fork (.fork (leaf 14228676692) (leaf 16107044931)) (.fork (leaf 16107724912) (.fork (leaf 116562057658446) (leaf 131955220676686))))) (.fork (.fork (.fork (leaf 117661971955796) (leaf 131955623329876)) (.fork (leaf 131955757547606) (.fork (leaf 2236427) (leaf 2236555)))) (.fork (.fork (leaf 2433035) (leaf 2433163)) (.fork (leaf 2465803) (.fork (leaf 2482187) (leaf 2531339)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2629643) (leaf 2629771)) (.fork (leaf 2695179) (leaf 2695307))) (.fork (.fork (leaf 2727947) (leaf 2728075)) (.fork (leaf 3022859) (.fork (leaf 3022987) (leaf 3121163))))) (.fork (.fork (.fork (leaf 3285003) (leaf 3285131)) (.fork (leaf 3350667) (.fork (leaf 3481611) (leaf 3481739)))) (.fork (.fork (leaf 3530891) (leaf 3580043)) (.fork (leaf 3793035) (.fork (leaf 3842059) (leaf 3940363)))))) (.fork (.fork (.fork (.fork (leaf 3940491) (leaf 4071435)) (.fork (leaf 4071563) (.fork (leaf 4137099) (leaf 19932512272)))) (.fork (.fork (leaf 20200947728) (leaf 20335165456)) (.fork (leaf 20737818640) (.fork (leaf 21543125008) (leaf 22079995920))))) (.fork (.fork (.fork (leaf 22348431376) (leaf 22482649104)) (.fork (leaf 22885302288) (.fork (leaf 24764350480) (leaf 25569656848)))) (.fork (.fork (leaf 27448705040) (leaf 28522446864)) (.fork (leaf 28925100048) (.fork (leaf 29327753232) (leaf 32280543248))))))) (.fork (.fork (.fork (.fork (.fork (leaf 33354285072) (leaf 33891155984)) (.fork (leaf 34293809168) (.fork (leaf 2236563) (leaf 2433171)))) (.fork (.fork (leaf 2744467) (leaf 3285139)) (.fork (leaf 3350675) (.fork (leaf 3481747) (leaf 3530899))))) (.fork (.fork (.fork (leaf 3858579) (leaf 3940499)) (.fork (leaf 4071571) (.fork (leaf 2236451) (leaf 2236579)))) (.fork (.fork (leaf 2433059) (leaf 2433187)) (.fork (leaf 2465827) (.fork (leaf 2482211) (leaf 2531363)))))) (.fork (.fork (.fork (.fork (leaf 2629667) (leaf 2629795)) (.fork (leaf 2695203) (.fork (leaf 2695331) (leaf 2727971)))) (.fork (.fork (leaf 3022883) (leaf 3023011)) (.fork (leaf 3121187) (.fork (leaf 3285027) (leaf 3285155))))) (.fork (.fork (.fork (leaf 3350691) (leaf 3481635)) (.fork (leaf 3481763) (.fork (leaf 3530915) (leaf 3580067)))) (.fork (.fork (leaf 3940387) (leaf 3940515)) (.fork (leaf 4071459) (.fork (leaf 4071587) (leaf 4136995))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4137123) (leaf 18322096168)) (.fork (leaf 19932708904) (leaf 20335362088))) (.fork (.fork (leaf 20738015272) (leaf 21543321640)) (.fork (leaf 22080192552) (.fork (leaf 22348628008) (leaf 22482845736))))) (.fork (.fork (.fork (leaf 23019716648) (leaf 24764547112)) (.fork (leaf 25569853480) (.fork (leaf 26912030760) (leaf 27448901672)))) (.fork (.fork (leaf 28925296680) (leaf 29327949864)) (.fork (leaf 31475433512) (.fork (leaf 32280739880) (leaf 33354481704)))))) (.fork (.fork (.fork (.fork (leaf 33891352616) (leaf 34294005800)) (.fork (leaf 18322145326) (.fork (leaf 19932758062) (leaf 20738064430)))) (.fork (.fork (leaf 21543370798) (leaf 22080241710)) (.fork (leaf 22348677166) (.fork (leaf 22482894894) (leaf 24764596270))))) (.fork (.fork (.fork (leaf 25569902638) (leaf 26912079918)) (.fork (leaf 27448950830) (.fork (leaf 28522692654) (leaf 32280789038)))) (.fork (.fork (leaf 33354530862) (leaf 33891401774)) (.fork (leaf 18322194484) (.fork (leaf 19932807220) (leaf 21543419956))))))) (.fork (.fork (.fork (.fork (.fork (leaf 22080290868) (leaf 22348726324)) (.fork (leaf 22482944052) (.fork (leaf 24764645428) (leaf 25569951796)))) (.fork (.fork (leaf 26912129076) (leaf 27448999988)) (.fork (leaf 28522741812) (.fork (leaf 28925394996) (leaf 32280838196))))) (.fork (.fork (.fork (leaf 33354580020) (leaf 33891450932)) (.fork (leaf 18322210870) (.fork (leaf 19932823606) (leaf 21543436342)))) (.fork (.fork (leaf 22080307254) (leaf 22348742710)) (.fork (leaf 24764661814) (.fork (leaf 25569968182) (leaf 26912145462)))))) (.fork (.fork (.fork (.fork (leaf 27449016374) (leaf 28522758198)) (.fork (leaf 28925411382) (.fork (leaf 29328064566) (leaf 32280854582)))) (.fork (.fork (leaf 33354596406) (leaf 33891467318)) (.fork (leaf 2236483) (.fork (leaf 2236611) (leaf 2433091))))) (.fork (.fork (.fork (leaf 2433219) (leaf 2482243)) (.fork (leaf 2531395) (.fork (leaf 2531523) (leaf 2629699)))) (.fork (.fork (leaf 2629827) (leaf 2695235)) (.fork (leaf 2695363) (.fork (leaf 2728003) (leaf 2728131)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2744387) (leaf 3022915)) (.fork (leaf 3023043) (.fork (leaf 3121219) (leaf 3285059)))) (.fork (.fork (leaf 3285187) (leaf 3350723)) (.fork (leaf 3481795) (.fork (leaf 3530947) (leaf 3580099))))) (.fork (.fork (.fork (leaf 3793091) (leaf 3940419)) (.fork (leaf 3940547) (.fork (leaf 4071491) (leaf 4071619)))) (.fork (.fork (leaf 4137155) (leaf 18322407502)) (.fork (leaf 19933020238) (.fork (leaf 20335673422) (leaf 20738326606)))))) (.fork (.fork (.fork (.fork (leaf 21543632974) (leaf 22080503886)) (.fork (leaf 22348939342) (.fork (leaf 24764858446) (leaf 25570164814)))) (.fork (.fork (leaf 26912342094) (leaf 27449213006)) (.fork (leaf 28522954830) (.fork (leaf 28925608014) (leaf 33354793038))))) (.fork (.fork (.fork (leaf 33891663950) (leaf 18322456660)) (.fork (leaf 19933069396) (.fork (leaf 20738375764) (leaf 21543682132)))) (.fork (.fork (leaf 22080553044) (leaf 22348988500)) (.fork (leaf 22483206228) (.fork (leaf 24764907604) (leaf 25570213972))))))) (.fork (.fork (.fork (.fork (.fork (leaf 26912391252) (leaf 27449262164)) (.fork (leaf 28523003988) (.fork (leaf 28925657172) (leaf 32281100372)))) (.fork (.fork (leaf 33354842196) (leaf 33891713108)) (.fork (leaf 34294366292) (.fork (leaf 19933085782) (leaf 21543698518))))) (.fork (.fork (.fork (leaf 22080569430) (leaf 22349004886)) (.fork (leaf 24764923990) (.fork (leaf 26912407638) (leaf 28523020374)))) (.fork (.fork (leaf 33354858582) (leaf 33891729494)) (.fork (leaf 18322686064) (.fork (leaf 19933298800) (leaf 20335951984)))))) (.fork (.fork (.fork (.fork (leaf 20738605168) (leaf 20872822896)) (.fork (leaf 21543911536) (.fork (leaf 22080782448) (leaf 22349217904)))) (.fork (.fork (leaf 22483435632) (leaf 22886088816)) (.fork (leaf 25570443376) (.fork (leaf 26912620656) (leaf 27449491568))))) (.fork (.fork (.fork (leaf 28523233392) (leaf 28925886576)) (.fork (leaf 29328539760) (.fork (leaf 31073370224) (leaf 31476023408)))) (.fork (.fork (leaf 31610241136) (leaf 32281329776)) (.fork (leaf 33355071600) (.fork (leaf 33891942512) (leaf 34294595696))))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h sub fit,bLLLLLR h sub fit⟩,⟨bLLLLRL h sub fit,bLLLLRR h sub fit⟩⟩,⟨⟨bLLLRLL h sub fit,bLLLRLR h sub fit⟩,⟨bLLLRRL h sub fit,bLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h sub fit,bLLRLLR h sub fit⟩,⟨bLLRLRL h sub fit,bLLRLRR h sub fit⟩⟩,⟨⟨bLLRRLL h sub fit,bLLRRLR h sub fit⟩,⟨bLLRRRL h sub fit,bLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h sub fit,bLRLLLR h sub fit⟩,⟨bLRLLRL h sub fit,bLRLLRR h sub fit⟩⟩,⟨⟨bLRLRLL h sub fit,bLRLRLR h sub fit⟩,⟨bLRLRRL h sub fit,bLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h sub fit,bLRRLLR h sub fit⟩,⟨bLRRLRL h sub fit,bLRRLRR h sub fit⟩⟩,⟨⟨bLRRRLL h sub fit,bLRRRLR h sub fit⟩,⟨bLRRRRL h sub fit,bLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h sub fit,bRLLLLR h sub fit⟩,⟨bRLLLRL h sub fit,bRLLLRR h sub fit⟩⟩,⟨⟨bRLLRLL h sub fit,bRLLRLR h sub fit⟩,⟨bRLLRRL h sub fit,bRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h sub fit,bRLRLLR h sub fit⟩,⟨bRLRLRL h sub fit,bRLRLRR h sub fit⟩⟩,⟨⟨bRLRRLL h sub fit,bRLRRLR h sub fit⟩,⟨bRLRRRL h sub fit,bRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h sub fit,bRRLLLR h sub fit⟩,⟨bRRLLRL h sub fit,bRRLLRR h sub fit⟩⟩,⟨⟨bRRLRLL h sub fit,bRRLRLR h sub fit⟩,⟨bRRLRRL h sub fit,bRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h sub fit,bRRRLLR h sub fit⟩,⟨bRRRLRL h sub fit,bRRRLRR h sub fit⟩⟩,⟨⟨bRRRRLL h sub fit,bRRRRLR h sub fit⟩,⟨bRRRRRL h sub fit,bRRRRRR h sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [43893531317140859200334999466348545,513829190448619188720340996,62721974620447916003341,29856974738307892275596510602104847,26611551472501694385986224773140506,4476666847251496850742612987933,180786690887054981592196098807461842974,2795589178279578608743152335584827031729545696354209435682,43567507215594198805125342282715172,42512821916204311943080085215842341,38944762048520955777485351886524456,180786690887057399296261342489443831850,225985959915699185630443369616426799147,32886730854116157514563312765433374896712696565808,4496476306026850073976747790385,29856974738307891843248747082846261,25151990491887668129870123727786039,22068687851214777970012097658523709,204715716399240931661029344854877540415,180781498580256658232740009300354928705,43567269502090665129625028923592771,196739373710084838569004015051107209285,4753999269073820604872522731590,145237708872,281815159004971260743622292214492958794,3644650234838908665822849798219,24989711405599679413259709092335693,147387617358,129130860625,42269670743487100654289191162679379,29856974738307892383682901658996820,139865002072,133428187226,3347527697054309484932488564827,146311647327,146312695904,142013272161,25963385923326578785330459764068451,3644632100508856551023087980644,1287211731688800043706501192404475069912759643485245542,42918648374063510722972253082226792,3288099320137791868688260272233,3288099321908733349556975439978,1484759985806680735895459857299617038740705919328587884,3268289863133344097525284802669,2341300881777161219535163002824500014649464,196739374274607258476056057037340283071,3624840776063483376198047174849,1644360053834124851057981014944967000494274,196739374185455023761037313553412001988,24016036828635119678110564402598086,25963385847162776283964542435725514,2177964678688214697677821434983189379027147,26936109646286007343011323707789516,43162096766047774152942870219264205,24989711368122979023220606944547027,220668398816222833402478697478090789093,24990355211791360284353322327609574,24990355211806855621439434022064359,220668398865760987745790957904384790761,43242750948432238402841872903016683,180786690857339584946068513693184037100,40242836255903469238386607994999030,271180037251692689122488069898568995063,285804709538530755002259443106014761208,4199373111202938668743448072441,34401432955729768821830085427597563,24528084716522830260036491399421165059469726926310634896859386830407671261930577334524,3008972353794792279532336795576015747071426431692477961788429541766630337615171837,3216471777708292079379400601441468423758362136156636185848503109194733422702760190,28292005695212057785248174208203184443874812096343284272788663466308650244975094403329,28292005695212057785248173806468673379127243210852761187498012835757901799276885577986,25802961177047400701320338487714152089453247660840131506856325682381577211211753984259,265862476172014914599720371986606067974,212692057454219458830693445273608261896,571202995511803371749347236760395098788864502386244934957930054220349858094689254908370393676288357044490,334986226650931677965451236856615932172,265862475835286759219624245176182509838,2911758290802637286683556647183,2341300877963929563555027474510490168103184,289791500535351403257753963260164870420,8511587910530021365722227644330150609560106087177062852539227130903085805066176673836784639807766,4912455596463784758257670164760,180786691213871151963536491380830638361,40891863459700451058728490971697435,334986145461866095073265998020944335132,289791500822561956476607493682885169437,311059148824479106845913790120268009758,34887794776707811614253449079099680,1644360053833649465157786344317810989502753,22068687848796335998934887491473699,41657524977320113908159717963498964063937754140967,32453915510862602248077773164220713,42594189297145527381072347183255851,35374632025900666463176820036079917,24015016763624158979734246875468080,212692057483966287548203083734434746674,4912455596463820795857493037363,329669314529129430118844100839923421493,29856974723800339286011030179057974,212692057454238801643915383324452229432,2177964678688214697677821434996383518560569,4127987104184215959195635648281841886923369947518657705295102299444981898834350394,8511587910530021365722227644330190108098165826235892500392554796270104901006193541236870825644349,44542568424457712653901311507501375,196739374274643526250824648695112405314,113278777098418822272698911679437475072252835991878,478950532729006328413018994343735838682428207727448396,41945152189828673927506035142103373,220668399459952862018772237913366630735,220668399459952862018772237907192353105,24016036850396227171037260188619091,2733473160643470340087429075284,204715715923870748239973569215937515862,30830530399281991810323858977591641,4912454387537965143628763894108,4068701554494710067138767303957393678102495715369849736506900016432930376458703198,2373977959347879584934389398718513078210913,3941850149484205748954369036642,4476666848432088471460024291683,29856974723799453788243500499112292,24502874109260193320881697697501542,1039012195381054185345734523185581987928997395746165224020184418025021249563571386602115305834,220668398984582678007402633110841856365,220668398984575424452448907742681633134,22392612138036380899976930207601007,40242836263157024156072184019194226,26936099741556029352577140663914870,265862475865002157194043504385235358072,180786690877146625427060612515202601337,8511587902073826244648564976523509745948495844147220002980285566574058249420115925089047647031677,180786690887057403723516010550748516734,32453915510862602248077773164024192,42837340469862738669863241236418950,5268800961895575607762986799497,5189572799381311270169442849162,43486615319706200879726026239840653,4061290860783521870124571826360194752564524799361871393469496356674354588261552530,4090933635628274816153005998522418856974961915436275377863597498180380349449376147,45110475893359959425771834543509910,45434994447018386152554990564086167,138791063960,138791326105,138792374682,138790015387,138790277532,138790801821,138791588254,138791850399,138791981472,138792112545,138792243618,138793161123,41944676733798531495709248820711844,41944914447302065171209562179834277,139867361702,139865788840,42269195287456958222492404841288105,145238495658,145237447083,145239019948,145240330669,145236660654,145236922799,145237840304,145238757809,145238888882,4009416004805204175081898959632945469281621483221041767718697733420878854083056051,4009416004805204214574812025076302569846259846231664420779819359038809506182861236,146310074805,146310861238,146312171959,146312958392,4039058779649957121110333131795169573692058599295445752112798874926904615270879673,44218049870799285927118155486925242,140938351036,140939399613,42593713841115384949275560861864382,142013141439,142014386624,142014452161,42918232394773811676058716882440642,5239090400952726481165407818179,42918707850803954107855503203832260,143087342021,143086883270,143085048263,143085179338,143085572555,143087014348,143087210957,143087276494,143087407567,43242988661935772078342186262139344,144159969745,144158790098,144159314388,5318318563466990818758951768534,147384930775,147384472024,147385389529,147386438106,147384996315,147385913820,147383816669,147384340958,148458672607,148457951712,148461097441,148458738146,148457558499,148457886180,4098344329339463013167201476119617782512932831444253720901001157938956137646526949,149531955686,149531693543,149534314984,149531628009,4127987104184215998688548713725198987488008310529280358356223925062912550934155754,150606156267,150605697516,150606615021,150605435374,150606221807,4157629879028968905224069820444065991333807063593061689689203440951007660022174192,4157629879028968944716982885887423091898445426603684342750325066568938312121979377,42269848960903835281478738002481650,42594367514562262008261894023057907,43243404621879115461828206064210420,43567923175537542188611362084786677,43243424431337890851080237217976822,41863963074673623860926996015354359,43162037289307330768059620097659384,42513000181990477314493308056506873,8762595218031459531729805416698362,8762595218031459531729811590746619,42269611266746657269405941041074684,43567685481380364176538565123379709,95713178291731974308605838146675282430,43163225779453746131677400647471615]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 935267539445030793998337507301396626840790798413984732311339795920605863641936914326469324946889570190007979999511266895653900422234734696248160955136347551252213975748279417614824022116820721724957338018998556608455849932740028421317756413779563182474045234959375358380256461737626965727669203188658451692549932458339860749437689061914786869349210869968050384581376625976824016000795862911686653746686613331417689309919031539559639881437807043100403541621926437861472613012305328006157020950189842746959813526089388694508844498519993752342960506121288799842346436862412581474135104002355803192049589944643247181225117144395954815702897028860868904145295140161869610067451018933266790187663646118333597827529930831052795217598969673481357421739241835291876502921520396893221491947795163557283140908395689307482669024246653452408283671613297953701044205061869764844534453511360677068594632264771699739036185797298475332350206607197451464676960204825287283472101405975176158285543893492115849837823903705925357974694285304638071427866820473530341806241217879259295343343534288088119736717286214456332141883164770163782573498184565662157521252806093299222703816534763348469878987780160926284674142423928703111028726238310309184502774744251628042528069038396133725055039320727632177183359447444188444980996396638828280056797651093483330397698528918712745609747926017928121801771116659709401337060538056893982299254365572694621761811820049887314435633034206726697217863175638175276364698236214315897423338593947086724394641750840998588727288229526797050015160898371599020369607219699017245550358339274365020149575316452841312290521909631617464859280133212425428032416791496479770898604359150120565888629538054969860644016305260137219001510900938549227286637812231219070209777437350590181503060054334233618979696486710861419094789394836834466095693474928630693308238109073711469456751990760116063476544153190097097530715144243381530311768022032211446536920896845020774604897758108617761645557605105069319752255198803725552621894656538812397502477555641987361589572897383503218438479570504524783425243642733499595563709812939328761345241649256582699310664528551945234844803548390095031642421424961055257358423022828521280178818133423286913675969873451707620158345708659807299022030159185214398912778184966971031098384451431694378306658821841732878450814039303339438707454505219780156599549572505716387390875992970058053870365085077901424963190244421224491635197120422161464562019624840727856103613674206896849393816381968637252773791294390536141988669866771477508188127028847614169406634346870906918830033378184412734665591022846214309088532790893404414232935594754034781023002107705030178391517022008578912120572415273272282828892418226225919578088922931154774206156744559780170743173937971102584454602577080708126507443898158316709762877696193454227476507859240701578825631992438342827018683403085338252162260937896682714012787953154876939561685535751679706874805857827458739344758892363830182334448628500421943549682663195925182164832126420764348585280013118576767729465382740888761926855017319040399708599869273828503925704144947812410440951034101195824132222695927035597856168926562447458980143168434565092809959266500210715078051150865782723581408947774803178101979835980781538706744838411185229485464900477324344498118760895442579047420866303515196418489132700454163718821405370907640164113747780652567066696527161262888431021972125848357672902063678511960740623836238941383979580870572241081131107874764658682212390551380640685632788097883929311958530760268450898995675104378456384553088830333118460092222539243438562155910226668292286031586082979661128707437686640141308818017890868561884236578288428833900395648838316671044308208368819254776084310078414227911954392592828047332028210024656771618831911790021347101735568685913884347880228443574501199174988139732196781484650318858852061070494806568191112374372839796511232954098066681634022)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [43163245588912521484900635319144960,43811946032154885476094455557788161,44217594224227918884573400583508482,44542112777886345611356556604084739,44866631331544772338139712624660996,44217831937731452542039522345357829,34401264526974030852492955592593926,40242836246231619887554211526119943,2994150966372415803227110766530903937923550650184403673933030618946248933341139464,367306195531590854435099706491212859749929984337460688694876653047684367389193,26936753373896771997326899487871499,28292005695212057812219640210797705479934617716539063407336338991933466495330791723532,36672854840490146402280107889758734,2931508511770125558515583160847,2931520601028285667213412930064,26936753373896771997326893313593873,32291636424574613711617968346075666,3763492480381300689683561189907,2614577723545570838075144278548,3644650234838872628229737812501,3624840776211147409582806471190,2674044787859293618926168248855,4753961791930654664802058637849,4753999269073784576075503768090,4912455596463784758257938600475,3941850147122770305940413682204,3307908780684068547398021354013,3307889435804919377075756274206,2931567749578026538715247284769,2931509719957967308410813944354,3248480404358026903089242706467,3248480404358026903088705835556,2753243933792595895187973280293,3347527697054273456135469601318,3684254645279851767947855532583,3882421773157893877671758271016,5051104882929962842485103202857,4575714142308998702820923478570,3288099321908733349558586053163,3288099321908679299764377227820,4753999269073820613670764810797,4753999269073820613670763237934,4575714142308998702820921643567,4575714142308998702819847901744,4575714142308980677426222142001,4753999269073820613668615754290,4199315081582879438439014732339,4199373110022220940639400628788,4199373111202938668743985861173,4912455596463820795851050586678,4912437462133768681051288769079,4714380351523042100809141457465,4595523598870706597417238139450,3406956073380423191238183490107,2733473164185317266431576445500,3307908780684086572791647113790,3307908780684086572792722690623,3149471793893482829642153792064,2674006099871630507778622296641,2931567748397308810611199840837,3248480404358026903089244672582,3248461060364195340917863092807,3248480403177309174984658391624,3248480404357900795702069695049,4496476307207441694694159094346,24014927634359034497631122274652748,24015492156778941549673108507726413,26936159182022499016046890506031694,34401432955729768767786889899151951,2931530272877618485211369181776,24015403004544226530929624579445329,24015492193046716318264766279848530,26936277996459205673996728802873939,26936278003712760627722096963097172,26936109643868155703786464212030037,40891863459700451058748290502496854,1039012196109621748745389116739525159679951878700529710942017019077483195169944565268500714071,181245115454917082018488752111769658049384592708185,157130338340917974085266258838436898182709917422170,58465641185927091345972810622146091599188801688155,4549711394572603867728902718383357571207631453,26936753373896771997313703469290079,354244615838900883189965544579389297249,281815565128545608079776399151200637539,8511596062154946510101258727719293485866671510262437636030878204023071471264978128231249843327592,24015403025096113002293316307948138,34238985495089327314007140776120939,26936753373896771997313699174060654,252563705030931376126233574522846286448,2341300881777022569041541946560336660697713,147926982216576352917457321237696071960637770310592555370118840877782452553391625837349211580018725493,4061290861004701284099603886743686109165126491273549326139725186140464605918138999,30830530399283615249872336041448057,265863855375867962913309200399693517434,372203474579307724337596985681841820284,3479275619725248328983523385117586881175982718,38944762012251852933385782236811905,2874788520043643710325391624171279861748355,212692057483963869696599885472127685254,212692057483963869696599885471321461383,2341268975356205881830385713793776831861384,329669314667782341296265610299314705033,220661827315512460072524664324437185163,3763633938869511260075741549197,829430722490879618731146630074117024735892011835123750618359796368,3644650234838800511252675728019,41378641290188386404914592797889173,30830530399283615249887734573470358,126832543359244260403323504853462339432463474564908946943212285093565696795596488943866521,126832543381476340984586733787302488760863939910420559572776418215944976753365647778124442,3288235946022119234327491777179,38944762048524497642419495325667997,26611551471292768566371595600466591,1742373334908651885624056963307226669683361,41378651200962698327502338215842468,26936109645077081523396694264648357,26611383109028836191610010159289000,334986226650931676194744017943636218538,38944762048524497642430492320993964,8141604095638547892120304075643675190909192072249525736114,34059303969005313271595579969249434089721199855788351263354401367121010721195232596660,5620408538847735341439116704470729969573630646,61873882743110768079272927116355900239228074247995471080002232,3763633925145079588652616389305,2945653665003042088581688901435088437088954,3644650234838314113696827478716,200727544564406592507241439458740343486,24015403015424558907461287151801023,22068687921332918247471179847045824,4728248030571272513877362856824835262816522946,204715715834672574343773432228915319491,24015403003335005581424214561460934,34238985495089327314007143192040138,204715715923870747649659740058528387787,174443973988401363246565036099699655027577094983116954663274222285,3288099320875715681430851162830,24989711445502495691966087917867727,34238985495089327422093531833012944,33573636745948881003865714492543554363060598146025316383041448264686284649893930472146,34401264526974473646414915732411091,829430722490882611886499883763293505882429414782748005968207811284,3453613976466383050772385675769128449756298813302643981451917306840617853343503066,27748455804794756830026510030836445,751327671079381300143742187551609514912241527158018782,29856974723799896564089489206973152,212692057454238801643789262742871118565,341258444614200906683808091031364788934652587824747239,2931567749430452586125570872041,29856826164950110498593756398719724,38944762048520955777469957113123565,212692057483891333261871203593506689775,29856974723799896564157659196330737,2931567749430542671314674815732,2931530272730134617810258924279,107672989922924603427946649144337168615704443799778809363174138,3049099504547007381474554782094345973371643,2931567750906282192812317610748,265862475864986437616253205729169937150,3248480404210543035688134415103,24015403015424558925480083706876673,180786690857339584945564070951157764866,927979741990246994051872657329476851238452351249617667,22068687851214777970012093631697668,200727545010072261828227523482348884742,3248480403915305045320213467912,348928272010818129802198241841128772362,40242836263157024156074383580238603,212692056859965926241804784798297756429,341258444614200919313745958197302217302307576102359823,26349336802986328741300171875437276036878841630776353339987506794572783154528145642256,40242836246231324307301269463536401,334986226591506929154738201590283113234,3049094187148236516265884678856758157972243,334985658654310537019091836544430641940,862311080207371770828475226045567417779263266879826537581291836183,265862476172014912385984982352971141913,2814859607345103689718300023759741516878618,3216471777708359482544911513737826027419005508733888648235358402382650329822663451,4068701554494710067138767303978346496549108556047259102015454063578696189091779357,446096283949101959950209824,271182714529760371142984030935738749730,353583896776798888393265819896591225636,1030085803425866628615685378855,11683460271360928952060639893885738,24015403025094932410672598896251692,4009548080819881708529845178516380877690199957578556775513294670533989212611154733,138253991962742876746046859520825103151,4068701554494710067138767303957393678102495720022472289825365569738249239425454897,18458499774588672290824700975030883223023900849202218438968375792528212704843013580491420315685683,271182714559505990934601981783142306616,354245183993966258135752028319805182778,289791500535351403848500148974770361148,2814898825899734948486219871193763530478397,26449272401930184010181749831209790,4098344329339463013167201476119617782512932836096876274219466711244275000613278528,289791500574969112473386972039515607875,446104400660633770826765124,289791500535351403996074101564446774086,54886124752657674243347372772046658277702641771095163711901535954000417612,54886124752654459607141063598431530342906901639983677676943446550042645327,3971604240612295381216374362961,14274088631969260427988173972460105244508951379,180786690877151461277913056608269046613,3307889435804919377075757355863,285803329829580036330057194135986017113,29856945013239396436858044321010522,200727545634048443732645679314963469149,3644650234838908665820970750816,25963385847163809301628271050363748,7780118508433834399276146725006631335979864578993356238985420798983236570137295137883245010372553554906583913,29856945013238510993142506262532970,40242836263157024156074392170271595,329669314667782341296247521126498341741,27098388731365660535821866189132654,1644360053833817841928238240636792017687407,904041075565377901303083763644125965554756691874288497,24016086405474498940258565040116595,24015403015424706445376282910921590,30830530399283615249872344632398714,212692057483891332376283350875260326781,26936109645077081469344695127151486,265862475865004573717246933364547752831,34401432907372293315395946845311874,3644650234838872628229469377414,13046170502201543743410023302569245081415803335084165370761,40242836263157024156127160138371979,24015095995414188626730668753359756,4152127990820226573958276153550868164364326363594021326639509989856142,252563705030939839788697532302248219535,334986226650931677965451300636611842961,1484759985806680734566151157740959291026104797602681748,40242836263157024156133766066606997,3453613976466315650905717799163655471512073885872997595516055060160904394621850518,3288119872614595078127415235483,115932800001405188537873546639661948827197440686525183664521693117606178617367825166483958874971575199,25963385922126507492943202916537250,26936099727048771907200412662764452,24014927634358739277657348667315109,24014927634359919941346655232824230,180789044280397931634582743388680098728,41378651200962255605622568215614377,57868744179562830861597193530148325863003932300853175597429772981887112107,212692057483949362586764518720271717292,180786690887050145888953636101090939822,29856826167367962083766625080087472,4157629879028968905224069820465018809780419904270471055197757488096773472655250354,279024077878664471927121126543634908295173433092819025132430196011554441169543372896736180,348267877318712142683245419468543038390,47489407342369670171249490091539455781507423507083182270669448663978742715,3307908780684068547398826660797,29856826167367962137818616701555646,29856826167367962137818615895331775,351586159847331051444157930458828608448,367306195531590854435320412792245696553042403246343711693047380186755242922945,281815159004973679185611412434631168963,334986226650931677965451300632585311175,8511596062154946510101258727719293485866671510262437636030878204023071471264978128231249843327944,34401432944848993723449451261203401,1742373334908632020553660800057733929145290,1742373334908037798454323831012733081785291,4199393661761154389335370634189,354245183993957793293813470082250150863,4157629879028968944717987222171076021496690837492966516993556539698970585144759249,359053624936848659371365332,212692056859962299464381969707792602071,2703702151933648721566110946264,48260448259735518076937611707086139241178959959330664585879044958475523035,5810288160454543939617172169596399875322670711121993432958526735258591,384494083777754973175940913931695122238640761035730952084265230907339401073633,24989711445502495691963888894612450,281815159004974888111431000675795244003,37971087502988172222401559665480676,22068687851210498055109441380160486,329669314608361220295884897078341964775,2912633335549345172029834589630653606095448188468094345136955497697925690133582824,285803330275256584802972368088396665833,24015403025095965428340726094664684,334986226591506927531406708697816896493,271179956122054274515806374113321948143,25151990531790484444603100012155888,269412849394183482057630422354510742272736904391791602,126832543344412921545976717743501291643022446137626217356841286488887562007067646283748339,126832543344405684540399387129001464634366271557617485567309054222426682256074620038550516,40242836246230734389795478748697591,329669314529129429971270148265547830265,13732644744760477662855890700261011295910196827287830565884,334986226591490001536878406972133348349,34400789154372610601545474997752830,34401264523347696187571032771793919]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 97959907203349109181365641146646903426636363302511640422008613736809226625069378253959928044431481155213462404383937841193595504764111397495292978060577239514193849350828796575654361247473091466831407167055347516775956911586434138751603795432643402766449471470303008997882352185519300041180599567580715109580692938598738005821700820143653072484516490333148305401265645907035933759958387608434487297139355591186494608587992305471690805180288444576595745632303169962783125998964100595659823707661690012894830113822951811599221193485983042838072886941586450370734259218630178186678843327529424991798612502520419530174954272763016861343556266664040990507749411569922527592174537474412221830180921972851798010369831890184629528018784480000999723906321482949772523276707458961802198870024992609848872796243155806420072106509986811815326425759772729148432727761792632880619088222015526340810274867834864042456016598319961762119944957904884291813106801064588519393051359622131838270067899347183639630050264447271527711263922521639402822645386865831002585919621605175279432855307392765395449468741111068846703756242091218058266871419504083482863882218484106649523743618961678662761818412228875554168206396320406128079742964187877053547177391009294755012372861973929674002695219977548820361662123513089761321568879338860329950880441175605121115197762099839039198252008779564769049891873524517592852622818253782088960089444066559914598688471305969796444160088757771649526054548601298371613351580541604035763665599852258932456799325833080809684547666486841066920389270124849163494566320391642359762376067307800038436430045236451666283456588846979670745994821933080336123995677836443630034079252188347815649630129308615043944021855126247098841407717926401039427049767163619387568813080850420472692736694088050371796721519556896779943567444519953748412142561197574974535797474635132917943327243879525131446574847886852622084131245105397278036409964944448094641992860496855598489870592202308008378472757809828204385166134182591152241353492760578454348340232979349386225516411791146163419118471276153397062861674891923989598042007463775693229151942666883319501125860961872275182023293466746542025311188083948175108168190964003089617998194622482096864573589560196533626275551582640193920483980747656647489286480374873397932567301443661736822404507681081856189161726419562650078444908316418337161208641659361598681618842604175650971586173965902416927712527214238637090523892689808364438049952465751043117864500502593690018620012289929541521396008699780996758624114497515927728715958517682610714169891461671915536591113910609232580611548500564570336292342276560223846283020013868681449002423715505801416802810420138563225997296182532235020535685080700482836311763475941282676658881438737179417527405657970552945148908938645075947782007920608085270403817569034499389202456224763883113964518284977983532290861353159735240041411477022837826204441227718716719767116022250540271377312801645441849307701645847353222931122171003238480619712148284235566311668729145608104792957735484919173038321842112784922641684483864086098052636053763332529813645753787923513919131661919038557976982039715143210972581093489627473432606627412874783093831460496925143769455567250033332622867396029226573906629729216420765993446867864313855662869086033674347779986550602761903064637122175555304344970738243002107392185244825368057723401569457185636743573397326228671521228138744301028221994065056148491055010681622465338573041913302236894500954785900930437068815465062371555585399285724421285991888164079596241356858458938894032787729954057822344789393687536489766599691584944564964713786705701610086176538993573760003543865071206063540664501672095675662730999808621563776312001283692837960123455244065355960221798015596917801013275869967145465362787948092018349749679495733542425322456350643903383283969830863849714262489952064703252416218194706898393687755335630168782070502337729319204944291644002714484884830992459869359665805843385318996352342147114700680047921724415492302894930728642401202769675703528128018616387419256352153034)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [1269210415754186373403932306962741882112201501805515777,29856974723800044570442618959860740,157130338079581116289985518898565199675111931024395,34888270128757788061640817137619981,34400759437766595860423767918646287,4199373110760162767775937893393,24015403025097441311990608369849362,40242836246231324739686415571915796,2896650335486922270927977336381814061732885,329669314667782341886867595063940650009,271180767418438420582623331999615292442,3644646608061341673967591003163,334986226650931677817895292068379235356,3050580465614582504431130121248,1508662845040669714879603694980540945149434010251957281,40242826342710420034693485685019683,4753998062509238274873430643748,8511587910530446376419067252276402857165518333423652792473270937550098471074968365210191633585189,24015492156780269859370401106793510,30830530399281401352353118770598954,4912447133983083493446827643948,22124517209599111930889837118966118070140539953,265862394705648344612942549387177366581,38944752137747086360564989118157880,55661182876506036890938361972925225726295194144375898094568521934838699067,69726928163061935027996488862352593793516389237808967799687337569666842531878813922921209015583904830,34887487749443295939819111531877439,265862475835275876673440246468148991042,33103002145452433817909320525550660,372204529363633854591404245344308794437,2931723702337012479975854707785,4753998060147964961446329062475,334986226650931677965631449019753174093,1039012195381054203440236506498005153598045962201765468946207850768915017171430183723655238740,1287211000938231860638403124289886978999019771121833046,281816538129596146542946794053580526679,4753999269073820598275452965979,334986226591506929155026502343768937564,37484418617267437644061476641084511,11419206704401200025327748303118594524987528295,61070655648136663842296094351585887287908493643338554260068603592046285940,251166266672550398110318018640083550383970068251523337621113348259733576114054326429422714,271182714648602611815201425556213863547,2177924133907869592566920800272141586535548,22068687892318255800852101250421886,359086538053597608091554947,271182714549567408672370972777689912457,54455112777958980424842,6699966400470515052841183667468047688445172017228077238699620895036555,27422946905149826026989546490664077,3453613976466315650905717799169641782218581264225959888590860955409415094317880462,484814970777868088527393935,1426203646406363384273394832528,32291636405231357677767748917236882,23853123972658047252902510973785235,21905457970150020451226353882207380,36835133924361464071286379633546389,36835133924360283479665662222242966,3288105366537777359709937374361,25963385919706884966298264565879962,3644650234838854561045811729569,3644646608061449760358647895202,25963385923326578659207678086091939,2931508511770089520916028691620,3644632100508784434046025897125,32453915507237153225034192329905320,5268813058533514346204580943017,5199430377267353556949168985258,5268815476680301485040866628779,5397655544949697129464526443692,5348137943378281918468561474733,5278660957928441062175480714414,5476883707463961467058070394032,5397684562711358952885683885233,5159816296010221388152397010098,5318272621038750063339484910771,5278658539781617894542712935604,4753998063689829893392087127221,40891863459698680045194426265113782,5051103673118555368540612793528,4753998063689829904389082453177,24015403015424558907461287150884026,24502874092334789106400322591855803,24502874146737336648951355551454396,212692057483963869696491796881779102909,4912454387537965128235332670655,197398795728060430382278419822793561280,265863855375866753692341680591165985985,126832543381478153659409027705215997423630021354702563120145716216703634036708642845889730,265862475855098635551324661907005347011,180786690887050145741343654714395563204,180786690877146625427060645501893743813,38944752137747086576750978258146502,22124647882680307863585052748018757086106522823,34059303969007080536559279557005189136595299786647620655264296371158029483184021574858,181245115454917081856219623747675640653334575486155,204621648525601571337586618223614160771671452456140,13471261792859105785240637401434445707944924365,18057492946359418080744301908898446284056624013752394671207456839488593739482600616563274957984975,993848156205877428237179536917616913653569662451258576,41657524977319448158416254658033963592196535981265,32887310717063413337113088666322112093838343509202,181245383025747839290583665398798318501103398196435,2285681197990637796286987856117162356214999749671426145550780569369847439908747251710295545044,6794604315927633450776279633827625209982678424247710827861520495023320,5891168000455995859001173214857458767343582144389615150401837566006489,5729408320453092020233171124335340983301759277854371715515215904511194,43829788191502278694107,27422946905149825990960749471700189,26773830569670458164952863059580126,8762595218031459423623622881809631,8762981469831269181649889574098144,42512980422099431470921939364713697,43162017529416284924488251405866210,42918628614172464879400884390434019,43567665721489318332967196431586532,1889952173221770829009439528125851789533916010140121939500282126397654089104889061,25963385923326578695254068902139110,4728297049178066305686955455784187424462181607,3683345481512921791808597496130027050733327944665877815538952520357881136684733672,105262583033126436868710354741890553928132723007791325388051689,1604372926958157698836743419768482128931013011853153514,13046170502201543743410023302569245081415803335084165141739,862311481966456641026256861575338835238032302225819112693119128812,707647313808942886758588106803519180170626963419207819733783549165,108521135589657365812252031733120960210839166620921,38944762041267400859782169448191226,16855482831515917199931190013973217237539695646954786340304584355982386406823725757606909623145725,44542112798440445962242664922518782,21905774932368840270103697900541183,114098214145,135573312770,24989711405600417246976269611570437,26936159162678652884555691091957002,212692056859965926094230832208621344011,36835133924361464071286388491916556,33103021952493062383989320865027342,34401264581377316174745946485429519,18725465645551156080896296750309093834432991084643588195682174222575371412721293342352423621760273,271180036964461581656322210144965104915,180786690887057399443330880924664698133,38944762048520955777485337659217176,2703749302401941072917420938522,18057427761208175325306546028421974335370779948683208738929145325317155615623804594871176117622045,65887010150625506511631089732596156705984235308453672570164512,107070094150657060350528996536728050064334949978764607647716641,4714380351523042100796253967650,4595523598870706588606110536995,36672854840489556052283616873846052,40242766921589124758391021220959525,2177945402042579981707936028535229224817959,40242836263158204837828681222591785,34401264526974473574346326309705003,34400759436557670040780546878182701,180791964947377231140621025841147811118,40242826342711010330506043954992431,3288119873500074831258585699633,194751516268134061732313154670074722448657325593912,350923493198474048044319940170211464506,271179955834848555524960163888471217467,329669233399483760924227053562556224829,1287202231928277182200142455520274339261030427176408388,29856974723799896546138862640338246,38944762048520955777467745472910663,359576863403677153798818078271645521224,202932529956715236937776898751553370465225405711563656516144616863998799266532465448850761,1595404420867097256681728889255074673556724579534214483,271180036964486970131641859677476361556,271180037251692689122488069902330762581,40242836263157024156133772509058390,334986226650931673685770582966497187159,40242836263157024138059985339192664,38944752137747086342447234636354905,334986145461851585602031137876040488282,1045430517099301034991974004354265128539485,40891863459698679882996652778886494,2297756038223365491286214885218909495072096,6423050231115446754555903141303506442773599586,1644360053834124854685791491456983064057188,334986226591504511303081021705903936870,33103358707245695955364507380618599,319035490404373224449834328975607698792,40242766921588976751985115715245418,1617090934604280949211939098245918508553583,38944762012251852897356972601283952,301056916409315745814025586,73348740552325189604726,4009416005026383628549844085459793926446861538143342353450048188504919523839448440,147921341859513336332200564367557187664601818006220755558972400811803204566431445575998921800871056762,449627133973745337922611832433085622721124459156887270880710695531258695128444,68704889768535201986064597818635665707381624148831894268646781,3453613976466356090825718525123347472034704415319008051232688871019626050037224830,1220808805828762808090381091907990173921708788176144323765338058449004785188320252117762380063057612903808,2357306247030429951114795390339,2357312293725581489278889858438,2744207168724452118982367041917144436315528,40288013329350044784009,1048327955205518894002722295125946914418216195784621176836547125222736007159330765820593171478381968758154,44715231907040337171853,4068701554494710078659709832984507783148216137395120876592522659099884415615767951,190364379786527528689797573576860951731489330009488,196742457884339277362333386737383150994,5051103673118429267748898936212,13247208934284346372990160887819479571677418901,1353055303008051119527581020855715185626376378377835927,38944762048520955687397951949018520,904041075565377921906117698301859367216473538402981273,221990000348683698123086472102755636634,1039013191181023743908845059516298705483199030411845461204893282355842777303886422533045228957,290172598959535248812578206,2297891166231496493352251135391,45600675622578395649443,26449361533613012557561542568154533,850780496270947030184693009000118460968403774504092543313112044968,341258444614200906684619427034428554374291904668997033,271180037251692689122488069902327092650,38944762041267400769710189517477291,46826947555903717698211684189505632834005738922311070418511864343105901998,18324491325849531841043679622169640298582829334579350051893582302008996723479827493454595937277360,289791500822561956476607513468725761457,22068687843956943137421666868925875,127969721094423691901257819261995418163335794709370639579370910866038191807301095252920138353208989110,107677697782156332955455546982673157297491663838976164132885944,334986226591490001536878400367547389369,33270094733350513054214454111488269725425482391624538246543632830861316947205996418490,1662422290758938401420984016848283656448360313802579921144325053200700749092235444453144008123,47371563053654512604606,3773350051625434138254670108096,311059554472671179879322269065293731266,370207522650437814187655836135850776003,134836729026904040369932700325647078015339486877128,117293223019939310667490138593108784160217434789325,212692056859963508242501528757627524558,127620654972387416671989722652525729234,285803330275239659693887766500092614099,114098476504,370020072623090448747994540804878159919965571235754206105917398922138548442586,1104537906381506617713100182263364248012994331827312101,127620654972331790884080276376581576167,33103031852386599208192030580413929,3773490297352181487535102891499,1132574708316795968929658889488231364564461,329669314667782341296679943664056047086,343615416985061271416071563395457947119,310730685608763657932772848,47375869029320257705457,435153122819080808673753219872265108087429937610177023378112289926589683865075,17201523623840541539299230637102580,2009110840776696811857920514226550019823097,205712778838913311648423129355998101982504283548446366685403911674,26123742508572972946940,1742373334665223356298979768036661687850493,126832543344405684540399387129001464634366271557617490884951204107821634006564962206225918,3179084428597937832759425865215]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 765925143503899619296695218906829477134476676978704407258910941860661920210598212096803771955553011297624038051602594240706896803300104481250235339934782838718422979709355745047392104260823711027138767483088292457405008908961883248795475670789568702135466808085433587530604794069628683401674548556927621453063729758751031002937161564275422039649374274525740804164213620208471991707283478637059838974664891046159044878138889433871006359556765756015023797273797200150032224034668579932743001325327233949399864555107532035665869315928412443259095413975341649299883465407690202221023513790238270655421311300363885157154704578416761386181541620083922621759692691990902948493741232772912873276493814583900772449871649995856673483590281261974870792629410382779876812369805265984637900711242381882999746194132699389001148798983941761739480497645273146593923241686373063993507724083303925562872994572483578167015403753492062745620322107718747417240671555589602541789258455519685099907398447541712870009285313700025902224861886312315055886469675404478479359306643137209590913912781227703020948484005870377875329038777069471353218527023798590810691600040615122424883782222870927979269460375333392361263464273226521428682889062010932182761184534223117505977155330055640591483051603142703790403110788850844180879635209909173288207506362451356229603179585827824499652883343031498731201817985223787364476023130606145464501469907941148687018466056509185220306714328207288397582407340651332395250628718504933152940804455975231521528259246072258134289923377905353535387070730278074712329710292762255487603580183331604258730919569490064997481990507969298272344544405379883548023256864075049540098080840051329974957377687465102464718373563560511045754023017544287436907006377097753139437898507273036605544354236014366641983488809387075745881157745750413668035061179575983098826310065900519947730952233100487402319245323027248452179108038807004482105081819185171399921280657296251814255224727177266507338171714725716419616368027815443601340382505770760636358076473173125343179473298892863757653837268911189117094674302751128084304680958900968087363176911518939956428375258889222771345135103698979282372605346699726142797082747712856887081822679392317702559929327785855372003092279496114836953687256380154152023593829473427737904538125384380195840629877525618845130914821708109799669175585917185019946608785921943224724187880918588090842777767599317888905052127881463346429045285987743837351802897391051241960120794020404369811663128706605885568009858336472099349081190063568634534706147528686770470092920315014831582867197012183883420920414721749224311447632381861116209404270006347999314976621870284192612781667231651392411367476870110025520564714721692199305383010979916002054318867044172799527651554880008848585413446501473157044087355735611309987635132193794623701541815234321696864147058067360758912015869462469311676064254630542486890170484065967885451171202730494146834700922905397082747443576196310875390946966383583493052127915417722610261094172004584881449290018271529773011846814637136556120475125363465022007506436685362246230075870543952893883726096440767641563468285346424456211776731338564082543298250846990692245894479450824005502379371154787979158935730117667559073752284159762019826316162792600049729045857800626928071708947639232742002518307821624403788163184181516965630395925635828299515865234023823954629308001632559474616784546246836669488415502427177544501654368254411010533426475423970726389900657942622867582035465538474070104325877639915890953465730964696069513988799642225325205352576267349928785627225748710902005736705444790929215206517557372155622783102545432509265405854396094745183998008085531825223274165087994560919132757400505279856078846294504255976615892571531554618032245595380070520391402444482422862360921585903212351134321822743278752782245068991112372629474040790626829997372560687760563683841449674408211064210596189321380759610133387546220873027663874152660356879001500325156961607555361525801458435471787573558)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [2703769857682865580741826778625,25111423198109535113332885581654124277511383157483258131879436,460617562613519507898078735,330047521977629370054972944,2248356640289046589891889731092,446118420186129790085994005,4199311454657918706149969073686,14318020388176185384215104365935133688061859351,30659944662176562269325930009775821027594438694789582170186557159372520165945677452826,4912454388718646845140989646363,40242826342711010330433475649771036,29856974723800044570442618154554909,212692056859963508242483509961071531551,1481069051069654847481852208435033685628448,279013818114091527867063947279927045436401336629812761907891959862191835589223666206381601,23773378450699958707557758138436855767389804066,4549891071638355204385110300131858758770988579,12848960464113831284714535611809212740503681601742701696549,110356576607101797107680383093341082296983585297958,1592550110132024382740481360176909799977499658362656296,115932800001405188537888396071585243848034323378303787216041192702220078480354451674160223900014482985,105258708695825956097131514980273238888610954925605628286408234,6484286827133309934483847546771890642163599321685507744986116991489579,5513728747115886901875835003639183937912662122474047135666387022517804,2060145019929749903983484868141,54886124752654459950420065483721299879709121673658185166699932356593587758,4549891071638355204385111628441567045143860783,2236792334558662022263835151377509270044281457575627294328628295621016303503061513560243574320,204715715834671364975213941032007898673,220665883629064880959728941110247462451,37484418636612759533123763828102709,350926333013140101358080030046031255094,38944762048520955651366955906537017,980554908393378670689491457596,140912772126152476445967750501308438078,21294430418506025786934206514259845263562551551954648928949823,43811946043038317049765481429505603,140912934385429305659331146477365237317,271179956122050645967460099145922778696,10397671041395047409311445174357693595856829372241460074057,18323802804704559286385339989634073036031351823835135986065320526572877026675089878117915569165900,239227959201308596494498567694443792432624008832049509090517627409190477919951135445882455,329669233399483760923632574006180615771,18824175867664487706209633519146589,4575734694490635975088954447455,1959755441777120027008711049957472019691919531438977255776791624700593478892770866174423209568,33055370909110169816359898245293539228656839281903550324473393122904563257638438203679952404733072849077709371314125407000166,341258444614200913996833975057638725687079334980982375,26936109643867417779956117622101609,140911798570491501165787385638741743211,8762912169371864912962428359251565,388070943804739122054141550,1263277701442455108068966326880870704354927,12947516102489722038195878557497791462689294171859293902448,244588093548420867688758888981250676345,2297891165050778758643886167674,1595473112737511371499730637653739298322164417909036667,353583409474011698723818395144558909052,43243335325048703648575686997055101,1069699889406013868998261839488,22068044119972070678404813124015746,367306195531590856243689670942648403637625628836142953310097444189360748238467,41657524977320113908159746981851300024278524728966,319700023431096891877448496178315826824,1287202962679106736687261877935975113250463131167528585,3308064732114816859955184211594,169496124072596100183526168575541024397,364888988044835015278616128166884972174,19473411045387626820619936936367761,271180037271496099874524291627716712082,2853009120549484081333202616233846848755347,25802961177047400701320338487714152089453247660842125348850003056190932921802174502550,449627133973745333101699592998351096569088685693382093883044487927578825070231,44542310872472918786137769783334552,3564774382133910020861709407622244431105386665232782455619210123110021929355712154,11770583520216274019855775431572852430914105835360180901532,24015393153007870083274670648596126,33103031856013376667005101714085535,41657524960963959850114272443703956408225908233888,40891863459698680045194425459807906,110356576607101796621070923332704526101786609882790,14318020388172696730525442357800960131483145899,177735384003760520365056612203318711447033788479850412985051879088,169496124003323447108306287448609429169,3288099321908715335158465959615,763345604306798911896135555036467487947530932526257871,21905626349338176376777806958401232,8141604095638547892123627145633143525220549663046100129489,212692057454238801643879352328409585362,2221506862812938601570791544826171772114643,334986226650931676194563805780498978516,34059303969007080536559279557005189135864459737777455275004931998312284330477251991253,69726928163065416533499791189333162755751650636719647388699502755351424183045643542484667444664997591,27748455833808976500777612638623449,169496042319021393059511304889044276957,289791906777763158809924318839562704608,45434875596309772331040014178817761,3307908780684068553995091121890,354246563187936337726579457820912326371,3248459852176353591022632310501,2177945404801116462586411520497713007826664,218012864462206306034400147268075525869,220665883787529668468994918701558306542,1039012195077326903592684636453536490664550252701892376303532273699885999452860871795301684975,7486550685586537772371300914621799830026075577004434856593179397076810647999109154508324947404718816487020273,356905019179506169472387071941473015539,2373975297808347677849115158994580443404024,33270094733350513121614313547922951777001659849689208703264321990369117126711910864633,30830530399282434243902862874023675,4753999269073784576075235333884,2613538739339776390724860315835911124063997,3387302585072822131430645241600,4061290860783521875066509012329844734775091801882462513230310697894558216896648961,27423036036831769076487460338374403,3763492480381030438511077398278,1807694919987443050142783082077496894985991,69726994941178294860728987536620055856490996111623004753401162080493052211385248640331379357371176915,571203542558132591499091865899991497576374240146415654941690178113638157670238282229416904101028660615148,1388517565396245857983774184662461925595124,3248480404210452950499029424118,571203542558132591499091865899991497576374240146415654941690178064634837728396391099364890384972495558654,419653683948991497168228883189055486498393688630231034518279821311]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 3356378254623262976805511542632122312301443610212305576758151839983075148063576181638597428387596517984175911047602422372912472890934026709091088433709116285392322653657901136456336951720960331700125164532155871258334656375885627917001493270218667110603348643925917024564380402608650164755782979536827368472338404461910746504691992023068795762561226937599060006086768313304167098923577710846572380160846672190516147044403415186771905669311020389993832752515882867405090434008206102095643510416647167077957175083047800002161480539254117545115896455171178418229094526950971607064414261965392855255580303221492409018316397819306530677914802966378602045892246813863137063062040149958308024527466377332459252593097952660243475814196148386181383992557382290690013379892879178568225168389666843750003365040201554658434498595115936729625897803108419084410732648682325793541086742685162700447398183792781515764563953665025704366540072405727385201017327774542818888582153149902974735755566047758031957282544283820771375691216343572752193447581109060410164951397486375979280417424239642555119433463579558062431270660667994973039518898800140511519687292706762561232737656752081844574196896232327203722071786987057483969762447786609400491534710345626439102357450937000329210107489433519174731884258669896227040436534623388853629613118385323132514821085815753094696074563766321642716872933991442106341992032531778786845613974652344222368853074323599305906405471943893078555307263049383043565356883225157138769981682667591959201979699308508067108913846791943113164298202065758501106055503623540376538340054015231009649697450292713033686452961479252254355832744394604417475200300726113799023317081739753470696270565557789159641608809245028991563958692106745832393599556275256947709367726531945798373912167274057487401787058217065329899917263121478195890767164897512477213151650785543695060867590664910534183865075354895432261564114615442144675450080086761152315905235346247826537420776833740349641116387973175449636099126399177714995039212988096206496575260017968384566767924342505248747705847708181794506820588651025826482975561810053966752663744529446431399589622634560058041171646037122980639129535284145815418095461220982693176695920553481464253827524108070228705947449254631121713213768754694796572002067428812574301808528372267108891226890359482556515106886776991990073886620270969072607325199031320580492750986339509971650477350640746903063608126312715958260568374259700125961032753515316337319716138489387258170103647848158567982711770873358891722540054516044072343680159055491718039042677970307092508085333462548862216444652452829557113938566719331101494105863056986352725401130455390724603102357453447374114837422691653627042159227666528455963983463713696694078154308965769878513456748972792087454100632955446025198988143391011116539377923524200449785265237354155895977170837261297432204254969107475905516152039900360117346556668231957558205385116114110840923805642916212330042981520565344008041388640972271200505272747451861117991233736686846190856895643956519979186930876314430658301225370350694734924832023313745954871990273160379174517157692506200058606095781991317637014016994519756128890067001070918316506035395772885816204070495891136017585629155477567582762941585038539765711910588252262449603576784307141839546575717678916223004722838)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [40891873363221060489675868712212576,571203542558132591499091865899991497603380262548231965338352551218458601342533101605433715821552557201603,334986226650931677818183599426451019972,8511587910530021365721322797359202058281892099128867848641755700456166948083566002153835486517445,68704889768535201986064597818635665702545920870373377569822918,180786690857339584946068513693184006343,134470283023916752339606839867814281903061489424587,157130338433474777887761520900474791404150870939853,10005052872147934813984145704727426662165357037036040362191,40242826352383154955397185897142480,40242766921589124632175881371556049,334986145461851586930232706987282143442,26936109630568790988305223232166099,334986226650931673685770576361911228628,265859879706664532434231938141869578454,334986226591490001536878400371842357463,38944762048520955651369154930251992,3307948677597569298570248657113,329669314667782341148691644515498760411,175401428183101427229613827673078337083423846734046,105260302682750399229780314955974853603950566366635089505622239,260627489143925995523301118577795140751302390798411811553857026619715567356134797978441953,24015016766041863045010915011598562,4061290861004701300563286972661908238566177018083512278705824668674877398744570083,221991055301402318554586568375545567460,6794577987854716311479605154320693656927712817333442678467390161557734,334986226591503298392764623382986365159,4157629879028968905224069820444065991333807068245684243007668994256326522988927209,26611551471292030642556638146500842,112498021908509621475820009055347863115289884623480265897679085,289791906777793382988576456890967005422,367306195531590854435099706491212725934568427535218916417012672346326427244783,289791906708468739755433353964437281012,8511587910530021365722227644330150609560106087177062852539231783525639123531729979155647606561013,40891804034950016671849786357061879,289791500535351403258168309819045746937,101247101805274691656423060614903650910999014858016184626583807,29856826167367962137818615896119552,121319354978374359577964099074269142554329829447938,26611640619901001400292555427682564,40242826342709386692691415841282310,1436888499675966891864996436651135483107625590678001928,7549614500735505621528542875798604100841877822919458419154095506364682,927979741990263327605484862375723093219609076123769102,271180036964486970131713954655714941199,34401432941222658986463332766325008,8511587904561717532918477262624884884892455613752920010313755388292465972519417641891929529260306,1039012195381054203440236506498005153598045962201765468954848157260070628772031712771498055955,334986226650931676047007867593627015445,271180767418438420582623332003373390102,22124647882680956930410182475853566505924335896,180786690857339584946068480707029899545,285804709479109633116561196501484116250,22124647882016342932441562212765941337777674523,5716005690453829319751669583890992020991286682318737621145256043419936,9101552230019821928023925694345078867914912366333611631158824084808758659002586628336991345696657329732983074,7171536714892235045580014709345341901808195542800452347035116464347428,181245115454917081531463333616715285807625999391013,9101552230019821928023925694389543030182041785376262913922088895278636066847745039333089995855521926452353320,343615579333458902830439810956124035369,44285042363984153335375191599440735564125404419685048514471446793855703339,27098388727738292781167619959363884,435153122819080812892725736773132009919677149650972705303793004750152407980339,2989209807806712457513357347456443642616116,96624408354770820980381246882466292652283737649144669916993849,2814902813746090523622507485805807757531453,91204278293473875996579984984403817572757013207816773668608320,18457990515594588721193368478778275713573790406225931679959070215041690412166215225809383916837193,252563705030939839641123597313348868428,11107034378591728606936492443453446292455037340,3742669026144599874871985734098228137307041000963407380017864848755549614925158856,367306195531590856243689670942648403637625628836142953310097444189360748239305,2814891513441976299990415978244922873551306,9913353851761654337772266399255051857759981191233338939623560560630082528924621483129313520327115,2814891514334511269740126776995143782308300,42269215107799165185404467014703565,29856826164950110480574959574227406,271180036964461582246708094695778294223,1655299685651887890159782656728240904864029639753341396,1629755613610985166744709842131775327613051885371911063837471338492491413968705224731817155032,3453613976466315650905717872723441433074739087073654898730895873860382259434756569,877158584423468342096732004425427544475277394082983953800508840410,3268310416200443119517873314268,197409261451415914644217227184676379106,365738353211261847308926270941797699298534125922283692456338036575864294505819994357232839164236499000816617174669803,180786690857339584503274565343962733036,197412426061908803462214283334290512365,51686370081478388410876398639530480073942852722820879454838177604808382969,197402040834368852134777561208724888062,2548201201415496824414240465040190275721727]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 367062924685329500889329258359048374787378343050474684476206997213674626802055682941986014368229758085629701971444770640559883242935566841960516808762589490701035730491219897418593292859128879466854894089965609647734244694347387437882000642884527803753109826405470934480177098819401155579609104408267752025904498970798209962997822591841009090997486620279809885166999336826181530337985661976247670616312091115011481943649465474171028955724272852854611562888955914994539641796658820053993351509210959400976184524028561105933975839557604378336132093787837592848422922225977519349155700686899002504532166598760440374998740172588201127247731277815541577692158633377717352968014470545372765692189339903315823672154439626197649177546593780408959008702647948338833775970487325365240012056918651059616962553071918921628949324715429652524898898367680855652009672228467265165592097737489803754545692626613766018764306880893219431836172165339034813084965526928778117793534731655950994552894291124033531796066999184741134409118212573968796560928148256822555184818842294282904630930076931518033375843622904125527108024864434861111382605692331732135301800633738658851978179446455515932889065019006959071100786026089341337643175545666615086596015071116045385077191326755080393016217196898358083830475207419703480303862716108913127827955012820733188254698079859812052390329998962266968995443696759238350933536752364814320131166234186534240193930362713180533982104243317166359386969914315408809919735313456690796893736455229804022833246709898858960758157372269082099213733176093793034189056787390509298264757126330747450348647966712649968334979226675357856918626663083345130836116925019946281859146093652168826289738960755527228639332970163682081117521359692408820714354067400278495541176046059054689182343541264949433414758355437510268047837905711039563364958937560772746022521174469083610529303729821798814824325370213255195705716173880514054510362699571792211058724733624834752689254967150843109610946873376463049068214327913082904081420608150531494549681143134737291275378873016550138403652471305619552631936827886216604204759312888542366587335147731009186260306036981185071841356798948689974514792894215204372953828207409792384537509433790628270674845427697191549690841133884487985867672586295463697728199601849294658680938156790265667496118113890023651831324383669223643127677213639837714118269101875259250382047411568316369664596120642718605430663784935250309850155645545600662689540870047046465359515075348016724759866719269091889773827473706734356577498113045404015115599531960066579588267145237582197637438899763029650822492750985817043893936133375436275583373804164414935022726977039051399348911561899433801556478193699835781052998877545652339654539832544737285278403169650849493447202798361496828145585660828218769731041967899120220152591274176157614033693830320469072254142310806205131971173530900044211885879871966811856804214825717340150997127409207978136960454165460058039980141961335590450908836338949060582869912958187556078091304338734691282393948749817921226773896087674410657335865991900560344888393749326967317584331165838988721558986397212492)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [271180037251692686023308927341597301255,18324426140698289085605923520581149303612617323560590879393348151973027117195497931026863814875656,364890610667298150696040607894729398793,13247426716993504584752901622648199924745869840,26936109645076196025629157068282647,889037300023886466774216350941935831461652384352607109,9101267782164025507094102531571670119303407896294139224576034212831724067233467322088132885525934897706933208,74557585671487696954135259295048546341572634097336830453622294707588979439292995593364339575245702049309321698295,2941496661614688601155660454905,74557585673728535321712124145879883427541664326825595563856172704983488998435218256665141167940070471237624404991]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 271282697030305694448209845487922380970337347652785972039289638601182623958612015038935421355759452246010072876077204442917422834055335309707855445981811133682958465198342967713404247128912898193697180786454613628279415730633625945285539771152434798985796031901713578342717032337773428030756438136495625237847232452638334389893387026752657276172900117067679159645533864235104351480649920083998236525919897223323951531336094205317468488422161126416808433800463573894542353463654691842375040673342687743742152190209112591180702555982531653954140380209696330926640235610773438030100751557521843918995335181037329860867614841262287713622820200666933269030038603175207812292721322487596380115741373671747622231582613693326440741185366045258086536070608051211691175737852675561366057009347328906393037049811105425902285468329793572545216309599250642128881578227086848347950763429860118668154691053422470547672633541264474032935374635612259305328123818652882687738464520402818551938547316228490002087804218825285730809998302593400350062291849919617373471122357289265433044712714735567517998372696522081078210574308248619637609688822964928301415111235838191199971188628161293392013030659030789771888651016920086601969422715373665701437576753806622672307594816478494774511533162512245997202597957973635839811930628054059484000092630557990887744512848029464683095322769410632399447552210948519455720686717465778737868751303699825209733682938149097205774943476004775046884175590522633160555799640726493168463574691848475023306823626369410535400699221768631447717273109325731876779084479955756041065219087069831653691798087790823457053903446788827823327259503971914068657397355233925174494035238594526425595652695977874528821488227057206982302588761763533345944279839275913414038938775765797821170504516731688903236918651297255946577959296022020160770228181945203408724113857751958700470492350809116993592695463006478593747666525963614723565495747302177474549236011013216817248406712957856547954074934679765800926750888681311953962787941652096268282735530719746463463295493004841329708540804564766680625437346579980038604332295838551378276153161640399570984714292110254603012565546750802937688185291555220177827698974074396186479450339086567159057053081082124107932709194730275230986050720574391266788481159663650095239342512490190357395509974649627262588136856868503151492032208731688107583785135418117677083456625473965510036909069389396329129992795548877860750788758000697620691098416937448067198081227898221773219202403917652921275723341255041328891860662607948859086586157361189607761041627277334477768716704218065870043883609898649770317393602058639028708836865375089946997476420312084272008173469318017207086909181203955600654872248132043988)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [789901851366847289519849342457599397476584627113161855265732140087,367306195531627057745905927898208069840736015604452868652133229825647065177285,1110994602314944519908948062935994887610279284215593167062504176371060066800960366464655617991188336975139,665273915421749022365219012989138222638019274399725585281698144414094914359603656625203842836135680253299,334986226591504509679785460852628135284,24544275313399396510758601781926784117241277634927947244576395535304284663013420253875227367000865059816263772336703703981544,365738202831140108566859391062360765296842197926218259600231186566651116501956052264861138921504959303196156348177918,108525997473341187545450165285039327522871350238719]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 1174770139674619613202579728536890776024232666039752939760215714291800155119058842855265351777556270282796095393378132689783486602964701778963813160686873065652410515880087851712211628167236267623739160880834630000137948442697468177478445622874073870905640133745578467243614874835281147871346299496357101406014244666599586162673504720420057247939279330723814140379134276521344729748623431005639664536649344499615381283181251935713992448046276012143611710765422231301050012060324212106026228080430378002081625735685119793912836186092490330014712564659378612216652556523273297543306246421725767355603665135596608889197614697668426936817317352124790036030922256037455712628254110521837626652228927746018184966466505421368242635289789627021945896067937299847078758935537211866517944414703958682509011637583598769162955243494366369880387629795411448301077579731760493127301018977338349596620304340023475908021140192569222863301492150308097404116638457342668826518172047354839449357478847528930662002542074764670549722959688084278427610916688184817445208453259104579909127636124759006729180852121952266732682277797009131061998568796887062976277182667835818161190405085449578223583106407872076922729423941842647100839354578210336410156229205638813617211395183150468141065349142126994318706705710817346407387387532047095001786097169887847045664894949682861748781019670683731566433340104858687661449608186073415929100228753984637962280393854716756148645640212108602435448092023635114200014890661590682637246469711706937461247749305309076427589616597980324470005421535034245111537380853923352778648065174251844201763890504726158778971524529643814569076234185853643875384436914191776369313065978541102184064008514218920965316819581145882691302415260897518844081903508617846255567459071038279075058148824234402976133846332318821248131675380515967755768292769847653154852478110099243792818226339975746756371667743343685297929453150991603440777137903209260771219736627799848585076581963387488670871838493574002495113063466444706205286936889644598760476488970795068255616804601849673095234020646435850330778099901031706790223479517429129616588880825364744351082492771546282606488689087380185299181224858774608406942616394230093021889301687747382175099237975982181014306427731374973740571815881740472375761816365800562356497935728869997824022127037323038218591851559370509257803669245239196780344219500644967304297640492241103773796083660366444195126559625057975492828663162566165362692940900533767328991469774704889858960130004210793747241237524069691752812294912730866516930823774843114767899344601304067755762979272428697913566436629586221868232991184633960104294211757829210466435090207850755624016836242501038564476484809994045728614929400284)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [334986145461862468295626939762938224307,353595011656118440685056017081438379702,153394308033395411962022888466120220088136766432455994431368910906169551955378683267881998790160817850,279013818114091527867063947279927045436401336629812761908054219139021048952615244216671931,181244044981035926398163225265158865411997170147006,329669233478722805689761647648499474113,289791906470745565996116862691509182148,2572472061417274668739408423288775742485126577205598679601476120517033851107836091541532320749222908569128601849639837381,314022468434725911711353567295993132627578927881542807568539565492801983777812022893010028589754691725462705528741574,2572472061417274668739408423288775742485126577205598679601476120517033851107836047983395188327157992078247230239288696519,314022468434725911711353567295993132627578927881542807568539442827307834876618491090867413855760244508826383128043208,314022468434725911711353567295993132627578927881542807568539786172159868465807626494981938231859281184667041618042569,38332820853848377894452339757811661697702505844914893502018974954505350937085888273648329286280600650649320922826,314022468434725911711353567295993132627578927881542807568539442827307834876623932285505860514350056508253077852233419,2572472061417274668739408423288775742485126577205598679601477928420479207966943042605760967626825478354300450395895471820,2572472061417274668739408423288775742485126577205598679601476120517033851107836086100337763432205154167037264780503129805,314022468434725911711353567295993132627578927881542807568539565492801983777812022228558329591835331447593137135001294,314022468434725911711353567295993132627578927881542807568539565492801983777812022228558329591834003227963437694951119,38332820853848377894452339757811661697702505844914893502018974954505350937087218150740651105439482972268845440720,38332820853848377894452339757811661697702505844914893502018989928320554660377443957417973010141876895022588206801,314022468434725911711353567295993132627578927881542807568539565492801983777812022229045127234200041252073734632742610,2572472061417274668739408423288775742485126577205598679601475115641305783309303291394489104458845649409792683704477392595,2572472061417274668739408423288775742485126577205598679601476120517033851107836086097014450014207493155134882941348454100,314022468434725911711353567295993132627578927881542807568539565492801983777812017576098045450091200110234463602056917,3228126370077070462981610318571060836044759819964410933845892735241302329504829305309285249929764124036030747744363716310,314022468434725911711353567295993132627578927881542807568539565492801983777812022893010028589756019945092404968791767,314022468434725911711353567295993132627578927881542807568539442827307834876623935608819278509591888551775959217446616,314022468434725911711353567295993132627578927881542807568539442827307834876618491090705114947924369708714840522071769,314022468434725911711353567295993132627578927881542807568539565492801983777812022893010028589754691725462707944660698,314022468434725911711353567295993132627578927881542807568539565492801983777812022228396030694878903634329919455076059,10740034541021947967890535400626279930878794270899060238149621535035665430393426403979000102052963712075572939237551625016774990230508269479896653532,24957435293893301885103542286660399609802220207633920632062521621911604487909271123358469206424831332103821950162782436564701,38332820853848377894452339757811661697702505844914893502019016866718733943580032287736809636670495193173636259550,38332820853848377894452339757811661697702505844914893502018989928320554660377443957417973010141876895025004125919,1674865130926685626718357245233741771599870262812156541483877803021943390168368564070530438997500063615547662557489680401677733175008,2572472061417274668739408423288775742485126577205598679601475919649778318734051648796270778103897593293754379000535424738,314022468434725911711353567295993132627578927881542807568539442827307834876618487103021127604057526203771681631215331,592299738460408364037463773845041506669302533415028660121099804249437051970062262788472078149288485841823616727097061,2221528797427796945896215346076442461740775,265859879706664532434231938141869580009,1287211731688925273599216377685691809871133207988444907,334985658654325047818636385176176565996,221990000487332983556174780021484920557,4679299420635788317193889130592243859582825420521837585695675653626141471812242220904337071079174884112309999,11585384217219849898358202930993264410337462416604609817667415135493111823756315095648489500403074884966202308467033670121449547798519578,1414231471828594958295679068724763721965022267651929909383229386832123532305036914671964354747699658580363462398911826867093900468053,3644632099622890358545768161110,2572472061417274668739408423288775742485126577205598679601476120615179416602883057898407083818897639547712815054515707735,24957435293893301885103542286660399609802220207633920632062521621911727147416378388809111233268937046697496113384716780019589,777481973821214365019174702541247628557403333891475892459944193910992555256055423315239028922216297781139611285311093361098780693300634351411174,56691916022510277361964608162827496543131411445618816750723456598015725623458881686992440104529458735347742364277558885961656054624162109645004951754941057724424191]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 1226000324376386837170301434216788654723588174934089358774608093661564047900675635547572707984496880425644972248531735510180998050389817257414483720510179866017263098707734985092012409741906102848049234419466467264594840150258512918554563277225449173014377422044578916223223382398924651050912312334248422076312913697379779545494577667955002319937308208691478103631739322934901975172425205331313894759418657971542763810953227928806190401197145230124247971034926421967388907613067325564954562896961491707671507858942595916801476435681754026537084975880965467318362616926906050075991129356368644515111959124399504228775570737428669038459028671241774660654341763439444165366843543868529383617793054060221393572108946441966131208568296322141268962225209458797921207783250902074697647978408287280768997092701305191706001885245552829478895065148482001916258564871589760372049802617605653627534038303009194636030302596207103832194279900369746720191316129441961258472743907905265909738662215877542128104016605219358952514390399612297277671095402641948455189472339980629175591504560454197168756114009535767783583577844336754920098597151876274745557824241421551989142596810937299925908086235865638935314963575047132858557919622455317655776563637289452628917571315185453302673569730898782180370360164249341907322558156162211530309316184429522400815644977311209664811520362375690507239539237107058547392557530650678966256187294633371156966485994225523746055381256026369935589770597961434779993477054309422394954419090735284998940028959781313160547746707199305495657029175615035527499458546920270151499462301462330543150855436370504737275306106188343851672824802311164261786035063982283582110813573442570831713809271353344415746651460605396013975008069907274189530384495068367789471894242139250858555827211866510959810576001029116787737568177208848843002722160049137431004192796142783973725818644486662078300287647258001028828065808304815528462661132550780674823949913312900936999478172145136702571839465236251496703985106145719532795110849493618944381738146288948486759677476251807283290635546691801435481556082806794947240846690865755176313200442386114421510290086028927448471840015394161396160965347918354419075505972392485369070434011141333262952008264172442604134361945461857897102543310975527909839657516813716391499927932624983155049247620289280229917559388163946968856334292124070125390122203386584484100693082521836319473963415105736148022916656578496685878414461322246156671366116915113530126902077710945428014105053761777339796518241355120164667002641740085016617688854485444738582280725978218679935029674575463198808812572218868379427521142880824217303266732013109784251034537498262120972935776249094968354657125797977880845531844942234043257082869831283847948149729010638086520109983572613230685344220449727081132115668334424078041100862305567182096571067148437966133609962314347826805893918779660765548681822907935805756908297569380750472665582)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [2923872924840597328651607569360796778831885,29856974723795764439373782738968591,172635677713451532995078011318940884028933381492476021827955169982282526105292880400526120093217834249169505709725422116487143493,220665883797433188340466011341791076422,40242826342709977006577748664557640,329669314667782341148691582941773865142,25963385919706884966282868449878205,61873882743110768079272929775055310440910392639517419519942846,33270094731538611160108212837394770787361250145876008531199077246871081257602294489279,576292673406411452702450429850400881069405177055540364939570924476694836752100937102131575258858847154190819466682565,29856945013238510939116907483537606,4753998062509238268276360880329,40891863459700450932625502382072010,571203542558079628563707169261748518015481621327466074640306749509332569700761649471705866676539838537984,5003631253858688590414989690745968813338407178886570057360302387105972833895107276001030799383538870299716990289222312198,1456011563397275867646853891304893520698164874041179688449942082396426,38332820853848377894452339757811661697702505844914893502019016866718733943580032531125724880490540280537430466828,74125583746306014296586458856075011195848450563143961476702494,334955385490206921682266293190978529004875486304976461097828144130659738923877109131252214200288643892074001215889696,314022468434725911711353567295993132627578927881542807568539565492801983777812022893010028576456064879746629404565795,15482488201221397038622972061645686600874655193136672065441182814477091262229654544677,5405888960447284342697166943291105415218113544783884845741972581523750,1069691426925276478632840241447,492563410275784838531382518781678005764816550479865423666206852274673062232203640631176081814291536741491817480036648,40888108580347524619417272118039371216415464636837946911355974625324675161606092423248561304484096169445813231913,334955385490206921682266293190978529004875486304976461097828144130659739013101873315392282178931791487956578111430955,334955385490206921682266293190978529004875486304976461097828144130659739013101873315392282178932529411775918845829420,3763492480380742175149576855853,4035079456979229397249085593859506223407598733718814588148909372474000281769755937095639400150181407410526799751442178351,4035079456979229397249085593859506223407598733718814588152201185057664823349203646441800271741448140243290850874557047088,22478475410929869639033859881537504129908244347374527851015439619836842658698903187721579612490701690102519822649891385090353,4035079456979229397249085059822003539531748402330409162230444461724609211401233135507024183264674426040997902071026000178,334955385490206921682266293190978529004875486304976461097828144130659738923877109131495642735658792997356267055980851,492563410275784838531382514707606053110677526051580370578227706848854871673101109086532689150512752333568627733274932,2743954517935775102421125473820496109607939983810367169313408156718364581995330546199693656739453695547950022976923083061,2743954517935775102421125473820496109607939983810367169313408156718364581995330546199693575609809235869340296686208131382,2743954517935775102421125473820496109607939983810367169313408156718364582360705955532419305160730444048411051599922831671,22478475410929869639033859881537504129908244347374527851015439619836842655705747834467890436009604673928806588222557122568504,492563410275784838531382514707606053095852520126415231433707103196590793108533117408480476987097050027946896271712569,2743954517935775102421125473820496109607939983810367169313408156718364581995330546199693575609815280941268327187381068090,4035079456979229397249085059822003539531748402330409162230444461724609211401233135507024183264674426040997902071026000187,2743954517935775102421125473820496109607939983810367169313408156718364581264401278005212305290516832234342552919081066812,4575734696852143495494330949949,289791906470745566143690815281185595710,334955385490206921682266293190978529004875486304976461097828144130659738923877109131495642735658792997356266787545407,4035079456979229397249085593859506223407598733718814588152201185057664823349203646441800271741448140243290850874557047104,212692057474045842272445438927698305345,334955385490206921682266293190978529004875486304976461097828144130659738923877109131495642729613721069330165003297090,5003601702203661177300702533861849011566731156267058344478552863132690006547438506590969488502877220179091450316919513411,1039012196109621748745278661787011970005113781631852645850187897755718620984887218396040274244,33103031852387927499872723498967366,3479275619725248328994404160306048305324990792,46359122283477600276171804759123382497277809132687093800975273967977836344526852406869826138991908020966951904335183724257609,270789598507612957196361219788195265229997857159407867043578340195428425287113147065232336834597836148538578366531299830728335690,22124647882680307804133707716830138161580908875,41657524977319447509379147341180510025884494831950,360820133009094493633250073035625753020907086881457787946410856985922204424523001790629021639281893939622215482119906424915075408,157130338340933260937404342979210191782872882782545,1676260545301552901382340618968583327043327390255227219,1311039372683343257799137622146762686874852816271857939227248722538533376187500494266767936847526375154372821870030215446848452594924263387013460,7602010046388251346548968652300633465540619957452421669205,1111029324953591543948233116990911014426518772628938335003702118479719308489640517105212455724469174673751,4035079456979229397249085059822003042208578693310517190972227942026836967564268622866018525613247254308740946805343232346,4035079456979229397249085059822003042208578693310517190972227942026836967564268622866018525613247254308740946805343232347,126832543381478153659678655147071916332325440095935219789185467791500267550649212103041372,249129521306577889909887183216486713984747301735143394953323790260464720309171220894149294553716888632363904428303879194533798238,1676351158135453029134208657396451941024630504339284319,21294430418506025786934206514259845258726553107556761010807136,279013818114091528640059538121675393183241054358108920176621137939928016764888107472134497,135623696889671911450064628701352877377217477488289289088281913311176881690715676521924776222184448354,10589891855841636857638360566493509456114467316641768491574592918527228145523076514881369262268384532057389932903511970824631828866081038995491496291,1269252068551100783196661989536552886299556817265598820,109421937163313611166342910954178711349032660609694565037006851418878728353315236003134428507230454325861252837407205106057801100769972298089,149024512430268897471940703549092979545949986565224567904534300389819732286112059165428004138232062315,4035079456979229397249085593859506223407598733718814588148909171606744749395971494350377857504856092135152576902337765741,2009098880077712182611919666799948358328690,40891873363220617461566728757322099,3722385135804642810220438597587262327615680069374565140971900178532594344294220011905857198488912667390751527626002768246,139213606577682076026877718164925830325994923630968,314022468434725911711353567295993132627578927881542807568539565492801983777812022893821364591608793133433279607841145,2297756038223365491286214885218904931672442,29856945013234526370321794627576188,281816538684193284142797183596667249021,150114232941359364841844672896736988346827621541476935151072345175563868720312386762659085001700417919,334986226591503298244632217834930053504,343611360027686931152521571837562429826,3735373236793222212769271627035681732929409514817678123586867235688317171924738437,81961393128635881996087342879671699260567886218752391474061702,2743954517935775102421125473820496109607939983810367169313408156718364581995330546199693656739447650476021983678851817865,26527443219770142307614341143238226748857223030518989522476134386506049407208100587327258601214325016537391304623492163543436,30830530399283614961624373072929165,271180036964461581656088014139526128014,4852200724706709028252535048931661956259511230190882039103299774907116140689488882357133711342743881386042894171238408597,18724300373939304827194765976604622284057519633525781636145158216275658020113575716788765419118998,18458467182013050990937555295096325100034317155298384894655175997820408863290615340481827264274843,388075961733464935182213535,3564834088092814195487822464512960827480215301599967077628619701502434833446216100,3179123118947108444514965103013,5405888960447284342697166943291105415055844299151772500148687059788198,325625678535043976064479787825211753164910853330171583231778471351983978261223211836934277772383959556443994983605357178903437740,33330803134420664870000781754141574642422588847680319521953998965640418172518280208813,26936109630568790988305232090538414,395289707478435967976068573344323437703193910101845625278940762806666539218364952992196267427337552846803910852190648,395289707478435967976068634460376506514561009176756493437625054781188092780608355975018222678414270256948860034326974,1780226579303276591382337351246956050910898738797047153701583945574133529464782820788261597588323399047425559924412329254151862198769,2379063388343792179724141653877747880903459276995080434529849187494779627854635509,1612819647808751104273120123501202966801563780184019784300575211510905526986422134845569045232886628322448477343862324471006892012401530444554751]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 7814617405954618707451977079279629745558393931750937130953944927631843624782856953241145317037658697573221307893729308507318489997037861090654407278212764882369329484132631355942413186210888084027227036919261893255644658332968108574792370200113527161749929453458980852559663713908369468434375454893472862883978270569084189311803645670635261868533443429125603059827196069689824018612879318348366447818192429846584902363848310284507553934088301406652164331408707159727851639685878238223405031391030640006547925117300624911263452336599953527079599792002110688934050060907693750560113927874733460367091386724252280676218672418312721502973154542352696144702993454150886875195022328483546644341681131093681316895596569036898413164940299466305050624478042232014889073750247595099363521624611619351764350747715977951210953800156597177065639255567910869511161350630262957152667544344115559607736655276828874460725644441604376392168206165600507633846204427246189816987732378347942716027033858025126073013316013545776513280396007093035615629051568710512845670685276044428019436147559242324707912214746680320394211536617598893471262355664092213760167804681090743521721461219297167431246961450993013498731167668368217400681728846178196805731685734099139464759172077867395535187682648442744435082444839878518114078236295615616241965411960361524941000292212581260909259929198723214129033075294278812972064474870262840245742330669401734301663822088121078782626922560705924119209446264348223979458752413311942903480073071169143556077787695042640588125568090777705151839193734279933453995939589919799744425544659362196401233870887935132532206902154632702017764918091369567467753461162977789861827669452304882456838441553764346337874292792863848710473417597416440957057467413154246145445035011184672478444961600793529037684200532757649060335482308620443247380991916225566238387069147655708220681640082752377907452794321439820533627178224424461146233410929802308638729568344375778550348084781255441433906706335640973051003403849407662967513706440177089359387579238020003613020174352271792017822347425954796025640910007276103407407459735222223660539930212144194913162294652134417735768223006233552301023010980513866355710349791138390383755542326531822200764624816620210749615069252588108312466847322052097121974271343465819494426612067274371052885681715853243057235571492682579384640894557857569284837585381423883093181948193141129247640013751062151703133988110362266291314676967280254637379019860247121043217904966758017729288574114640181142480344893995987923706188324471235689085721400477313217027124053058587041152146865248575388163855863345811110221206358883234511236411016736269153775999930361763026412725584058850850420908152079636822899516226209335475078579026109915586614959445737633972206706017362029515835523238955798582680723092511446785533346518321372477893563376995823109743606401937828529019846407306668077923179818554633467192666509959517802174450103955047065278615568973736380156537139076418800880813735088144715098472777848676892301957338133876214156647365130255307630511913953568940334089586693210093505700718816374717682244622437756134699702671346791196046146119143846750196180680051103337967465505671724058357709233429426673812112)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [719027789234016323418597627722780885312938766333357174119297882913463791290769175206856525233370853122974,2253088622369337909141307894599092900347921583544651188077946688756524468206914137422450926495,3307948675236133855555487998880,456871427876139145895870033098796573566254128433952046080542270738833712358312,48253138119926265622078683269570732134265605110193045261396281394811328353426328104739136558264399875093123146666,48253138119926265622078683269692215648033800101122896534355275122600106760911728433008262069940303207172826833894,449627133973745337520828281511030345375830920944542389671471774358218736411624,395289707478435967976068573345318630588692890428398770054942971125546116740358061880554187859686829506739661233562623]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 10000244195959150406434438726512382443969768575747402585787702608665177746062161101173937073027685023302026109200241542654234253816296354123742158477790287783919682836487849896366582006107046327259464832619268881158592583495035411004215688774090048634418495710301507811682342993934477653050788902845322518321964307589060212246021103395085363100998285207054815851964562804682538600552403005740058853136797195262785172004915217566676518753635647615190282272229376616875607760134919722179954345841007141146946117394129707569795331201679354072202969524922031409290265574194441887327198116989127471337817026747338948169539964727355299673105465772462818990586847196437375382489411996336536428160521458154506520573901415061606799274022900900869878227105689146927373805460509850923753721562558869454837350925372320247514537076016811264900784039970963151828058281076379182566520615412555186563740179206789806525181341367523064485072410260532173297126213310555590490238324144185309595880340954524796106772853250641482881800089887086978344836099633986459803653805336600380489800461337164707818013428864979485406877682077514085036621583712061175241966250759533325690948842362790523892024921555054244698935933709062281355012536762087939287908233069079657018380156485321345089061851981600166387114127273045541994777162357122137816344970750298271559458364446885244600654432387083705240089824643835666916625159713040747765115261834762871572123097188001637821779127344382748487398910683053442950698972624957127461863510382476130626419221487727394768327836163179070407271167993288298500899071617025170559092085184975769408961916935253445611205871174868115774329805397105372797019269293191227458559235173762300619428049299081508288773727941400696279515824053442512833987798330259342689876330488772738518920126622555060454981236837230677740283350648709084526077178652635854048008596552804189287795147069209765658904739398810353187857527617465880954003967501265213007883574368834134194041236697854885398012348490852521958328072347078134516520558794812087081662408702024738729210084106744975484458855115149415224936263179970357864997577817530917973029334783714955559493463729448945511256434307363801806791306828410490059285044004451302857357687610552621553585983654882358312255264342587733820835960434962284576136861286287396394912355210742404223832149263727047166176452805918700958533393589444006924514340583236782419589563095544400487934238513224239388451923352479051472296501874109128329506402704999340914564987067524072337668962513083533643838448938105979272502388368906352740862680022218186099936523449053560021442032122468346404935126276876989862083534962105771984930696852742745217832021290684016565435762821389735018230270621973911309758985276636967466755012048469892604469091931400142588465)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [87771946927980508229809280727878526039177095499677389418859604838528554598135683510051868002276713743,38332820853848377894452339757811661697702505844914893502018989928320554660377444119677249839355240286600330061072,34401264526974473646414918148334866,287712631308643321329530251673834203849605017043293466257265349354453213542762717518357180621854547440636913394371897803317290266,397747367876048603838522656,27188499188560390906566256451270997788685627713495031538418562286166983921258352455994247218225171552734155205630653750158634,153399415575183299868912543379033954138300100629279958248592658546623930924798435271262425483655521632,4852210575208258126870971020169850974320630457026579072636579197616714714336296996582869948410168722067466549902518101351,6037059560828426298188244303604355482755902342936942194728413847651432361761447553772473945952847503147771295,2572472061417274668739408423288775742485126577205598679601476120517033851107836091540867706751319569857470200506340189600,1791329466201621371401597604937887108212145,12677940559850497288863320495535815722891737430904427062707,913926871133784842463363852476903067410659322464943726324270199847666181222279428505760600743836801312182,397747368290381968579864020,4912447133983029388669789578732,40242836255903469112285819234067949,329669314608361219262993334145736156655,204621336309722945621448038459299403909772506572272,6037059560828426355226248290894194753457256465924215161195725561601628467087193918100989521429409358445389301,2040907623058272423372019430306640641591298484282761611466011650652771881518192496763170673554239997676643840197871000337929262441983]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 1895998385785730066540653594468583301194458009236164446103918988533461813143916780083570358449891788091724980397096437276537236857659987819014772194226522058427348397821712039187021482951642945010167875877365822723616280511758258611096276715975831737536323310387610048893922925030320553879483117823375396123873056719934665938515788096864755823584548229615163099236775359174513226821154508370506411848284045791228724377836701650887301609055100846843146116709387370725350093852581249983735952413563935651628572556662009826901247157112802514419786125118083561325953955033783161827787797006340896932874948985446640321618756960659501206526018131046770595462323309482411592039354174782574542750411497146017690678441014223717083377201724712526823946071358040882984848645104517360599116565324339604717906522115151349435330604457777256916971910268456290083814676922263327626240394292553275286761276691668293524299950987574445525327375785630439337124599006771376256001645468954164130313558098336182129031972669904734995856049911954055188725059339140668117359179435814925673452604724829403070352674048702311454116313030107119370847515910662721007107165070793990335562465297299949720133932174203593923906036153819729093594739444596020835574907147166964978245189049078808759612580446751240107854772868461756552034889974650291958312618106023077662500018453790164556005138199139402955439137226738187761173846810415510433139127036780497277554423435269400679883864625801268446059016123040304241931496484592823863639992800579843004193028920897867083731252056868245565902082067265250461593714665343906942668347971993707134156092971542501351080959164802929697483274771517389797709059029139625519496558187602321389873988411358109493782241470999888695853155233849660457166535621517990585531450537586847616938563343848968384597084915983108589746163835225134787063648956650925243382633851039751986957660358583946920860488404376670806290906289103114053462772218840229234446384635713736190839026065132337374655757451991498391650468144480779139598126644804455430904274092629538338346886004871872899063935145342961811674355372596328354809250789596564415604118046825565566108731317082360227219835564720027355317609999681673121503929870854830659087948655320926523783534439654066128873324709333728876258265203887276191630486902435756707345766076692710709916069324502068264599859393653828138080259563496995078323638669965333347412321472734432989262688585372725539064433119391245011263735310440753734292916691968466342225508071708653965781869426151264326823411070674661204168027785461555515345167756785057018665517148045259677602952386292710444015112995542722993606214691676530882594020043471685908922122179165130541121700861651098291317918613881910084289537658390711045715386137824218325735192366205752619433503095463974700220525321628718336895281723434227449)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [273045939277180422639628314376735480426334727707157387352113721761875128770989768017978946,89959197652763520154181782954996147404530264930570601855285375444938507597335059433275381179299768058,11374692334266168799627486669565117960050616059,2572472061417366413172560787627846225867225348761861480450368689127256274613265446899076787901386711993419579836353062655,43567457720965612307584063237170945,3288105365504759702577319159555,3654602106282225358136403928839,402582038136814802204469004,3722406068721698291230409510313157313012057365931552930502165416282798526278096492770091646030883377177510438190880761615,1069676919372557115727129192208,271180767418434792034277057038390142741,384494083777754977595020559593180736951847403522530888087901534533370625402648,1633829685563654140728375524184202120484936232407882868110691749062705694713621719778776065818,492563410275784838531382518781678005787060392299659983904092571992347685107582889377414583957800637236748479591720850,69726994941171829658655660310272035890561721034673416401381427848728619115687068884570914454627264490,3564774382133910007697472081806044647642588857944797413729049481822930480138823664,492563410275784838531382453591553166446746631143848769749016288853266781498080273152065313042123926399298819833571314,1414231471828594958295679068724763721965022261186363570814607648121056822139931052987791825520135460829544890339536861801938293991412,30831689114788491701978873265039349,12359480894966119806932607741258271276365461969278984923127,314022468434725911711353567295993132627578927881542807568539442827307834876656607368990740672002541814850008207435768,4714342874379803979978128140281,314022468434725911711353567295993132627578927881542807568539565492803080082489548107871736479885374604633359792580602,38332820853848377894452339757811661697702505844914893502018974954505350937087218150740651104111317398961757726715,314022468434725911711353567295993132627578927881583250780152400180361651631256895634455738014040297638217063877158908,4679299420635788317193889130592243859582825420521837585695680769863126702097171999269103872960329880124368893,5215248346573636838615266868901503567462541230852524340203861068449442817646581282712795533001436833644590160659766945790,5406899704712899585503792119948602105010449082664068272796761567567694008343143715126714524065197063321473599204619298815]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 41390437666345318495240458072798690360003051382563051709909748779490577687826259521058824228346485730876347626116666209836636946109802974904449957805271191642015333018794158149114770345698528079242362935822307066654006302172333511057810592206013446365584881810715120349118688383115565841285787272669093831358925583092317371810602545606017265864167592864403499902518328265113193708079445825546010903153780141181055391691294407280479107379433188382657661066314942417637031403245257017222910642259006673285351772840362901478816361820287282010544718079259447791233476658259731084422496550559432583590443897399218477097554674148304336118216698646930340244953134552140220441246271503652790232923909517666636207145262660312768331081956671599638378012796371823784882769768013740524699956188516865071359321643396367892545275427968764597801266120269406441515266667198933740197895427793005869012424298192012334944916694363410663206940624803975577487238862144541286724304185558928590255484224580590284070833439304869249282687930607616335114843817515577674081907113659002988767252133798459542680652832557218239194017875469140791850277938936647637856889602704218010555025233321891799163611153563120495605682256112122847112025102905908421185916070256460571972239790121763919405591903245757653053189541217600482134585059065699749908486256274328109900417197200129424443273828909461373464229829930382509596711252858637205670843076924230536554817173446430878411843630257350835324618170377921818156516192928011508223750529629421475439891107413304320905090890266183372531543786819224145503007376167857258370984472102692003704593763149289070586106469898972248717484085664971104343057934044736492338400142235663423433386807725360436263118853944383890894641839458846407399998308721603784990841235006172884013929885370253344507735761576784342684641500438872161569553580149868308492683621080693786779428127710235272365631374490687520907493163765547067348609116822406527087394214155011376396162181103563978600037853303915107725406903639673971703587388969326088231634958537317788734728160294675620481834426816286816918666817781000112225335773411234741982308744353314257077068226585643101030726791307921784676300542975406259756269637082223998891985631634899172518891077463834133547156235517147654402092778990833812179069245341390113434253652176593094681371646269143689156406036487384502704758363520669712640170703299732491280698079026415854694874826752515539538108924533778189132553093451851453876748381351767214416825261436943599622004245666664742817228144431696365923802328051590918702923365015085986207307500365406304014982347096022137195218066180618897868673790206516981955039010345782216663144014264869673397699015422780964336785841407218953486339701809589729308412273536257242391796519786286036759209046350901109895311189794900629739973766627825015403927012057478874566337656175278609771498517655072585569337716599877011420)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [5366552050367791638790418382886055044474047429651111655408782515121746389249130571460626315420194909705287612142545119232,5336291309608960678755388080089144749071746189891394192367798225787285674928620713711060158936443294493148121845989484545,5295943655263852732042014343026597688535344536878437574979819173341338055834607570044971950291441140876962134783915304962,661253249304098702658952094020292830828192077138343191790009317664953023828874646143264756090638916229058082384226307,651402747755000082855882333995256927376922142320726830123022244313891593386000343490411189526917687318856425386649604,646477496980450772954347453982738975651287174911918649289528707638360878164563192163984406245057072863755596887861253,656327998529549392757417214007774879102557109729535010956515780989422308607437494816837972808778301773957253885437958,636626995431352153151277693957703072200017240094302287622541634287299447721688889511130839681335843953553939890284551,641552246205901463052812573970221023925652207503110468456035170962830162943126040837557622963196458408654768389072904,38332820853848377894452339757811661697702505844914893502018989928321000740624935562060132656821922973194414827529,38332820853848377894452339757811661697702505844914893502019016866718733943580032450015898344281792520312137558028,2572472061417274668739408423288775742485126577205598679601475718807108565893751507199370883377239903392077717924214843405,314022468434725911711353567295993132627578927881583250780152400180361651631256894969922939088267863769532270410573838,314022468434725911711353567295993132627578927881542807568539565492804907093362462993190422951005258288275900340480015,656327998529549392757417214007774879102557109729535010956515780989422308607437494817405949605950411573806582366054416,314022468434725911711353567295993132627578927881542807568539565492801983777812022228558329591834741151782778429351953,314022468434725911711353567295993132627578927881583250780152400222273865014263385126090790846606364970377378525194259,38332820853848377894452339757811661697702505844919830417499072287641803177643663693359342839439392043913745377300,38332820853848377894452339757811661697702505844919830417499072287641803177643664180147078056319584875476143941653,38332820853848377894452339757811661697702505844919830417499072287641803177643663612209897384204144263726354245654,172635677713451532995078011318940884028933381492476021827954967756349427337516408449256303505389515238481114249881024963631228951,5336291309608960678755388080089144749071746189891394192367798225419399933018114813878101330526943617996563638670759929880,43053842439526357281412223844057502744567340104626020004592354267361514631452861351622654736413135442800876417874858673809433,314022468434725911711353567295993132627578927881542807568539442827307834876645715009449084717753925305047325599705114,21073691127130314086313233803581650882438156920468264383295289088266426665863308862755997826850313092413164203710877995739164,2572472061417274668739408423288775742485126577205598679601475718782522786360267195160644265972938609913716344455379920925,1414231471828594958295679068724763721965022261186424294041592768671797898087784806407877155742350839218500475626660908378006042552350,172635677713451532995078011318940884028933381492476021827954967756349025504901681285236756969923433903043685138090448157308725279,11585384217219849898358202930993264410337462363638690372113267662990537435629016606527783731660740473769997025161470757896719016378083360,172635677713451532995078011318940884028933381492476021827955008212728490981798808346437601498123053372112082249606502142923876385,38332820853848377894452339757811661697702505844914893502018974958159640324537113502220141590591227307181738141730,21073691127130314086313233803581650882438156920468264383295284147534542336065332567733424656558397469829117072069824329394212,175401428183083481921464366653289968014589962922021,314022468434725911711353567295993132627578927881542807568539565492805637844181128444487265516592403066394150296463398,44045426392711730179840096806106659304309947129084202630177106565664331594790405492014687761991407089769285543274965769496615,79967857157704109531498229248613939351946822250650996795427538675479431232416751752466155931186975006985872844841,646477496980450772954347453982738975651287174911918649289528707638360878164563192163984406245057072989865183889434666,636626995431352153151277693957703072200017240094302287622541634296287318575568712882102450743890012100676394443450411,21073691127130314086313233803581650882438156920468264383295308835727847424962509814511897479369580202221817661009258795345964,4679299420635788317193889130592243859582825420521837585695680769863126702097171929931161570501889899058276397,6770979117945249181903706990101022398632966265194770304681341426898805542241918774264341514774938792977606702,6110451516540108586559790572254021358800064612763016958264096784783699326747356779797835223809317700336986159,33138002907672628554009827727482362317040801251035749502956925516069729195293345323151502609881880713172027610525932082801019,7358117004477141868297245796008580738082615520352270338514402675020484784914088045551267785156194806521768374,15128745180874147004516097430737819134957125841565993675319362127323780414502350418852210182797348680365701514799112117528224273812007361,2009098880077761702631933017050561378363846,314022468434725911711353567295993132627578929317186935769505874023821124196734502597293450963855221199902541424470476,314022468434725911711353567295993132627578927881542807568539565492801983777812022893253457122706546361562756034963918,2971919790527439461809593091675639042428377928833551542523400230175624759155108320,108675438570199583424655025989298521476757013758676887536052712,33138012999511766365780322446636128550114134511744149520073849148326731420887150308853018702682662215792056815688500037921277,1052807444689874501926574651680179656631712824492058386311834408249430097049408030903655778483345411549695]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 129747800743202216788044791335877658400750506626130243932112287654416909895307063624812734962477337026330401485551809187920505027574119776148353643466467187771418354126546523763581432987239367549874407411963488229948170129694310964632617774785077732280727078345158622294071405232049371742326591758761878486617009199259911064164725936072950362219257685031517541817307668423539617493353808177452089335538343250735603746678801570275487302646445045155982843843184796945306482405991593167358397450327381465910396552762961304789667580871071961647993351662770742355420033984272046945625073524792848937375677370111761582006510765937715893828947146864661558036936054758325100477978147672252409343962210509569549402652864585937963420893235663742822531470730596804685009031104239007789903498447065763205239157045340742952513889729059332927384752503051062636177571465762030679621039712404946559388317845495431024576404710087333741559841091051828679861861558846827447303450318401361247813920996241877027532364104137679352049659494911332404256592950639250436340702076434728483689331982363444427943062598036549790977086764100711051220150787738707208921934320669386804176153287175425061431165728069189363121905105526033308527873734863162565218140741072951443322254510770105194354432385081447499016934683105083019258515756090199581838861608521016429549660506053038329971293751242005936279237813163100635775322110479818995837762782390535759349583395507267491875109331021144393510439277112413151755566466282222942587964666864421437226448270939344948424606462871672545268401392854191811539145269613423152191507876565049043214312919355964288094663384060057234661761540283041629038233023183590418397934165536168209475276181382151532809695477921994011176523476085914870937190411576849857661174473258850434123366171275367269717749673462324644761640897150439498609000780022359346379379829242102967792736006242877259413028180198119149297671878192832502122032332864313261935764074308156229397516787660520149964607859248172467881793294963536023110420998113975304905976629353931535931688904439528963109158957622525391703912022008704549157111028669268995842191040562112715887851456033892392573059745603200816375790490934580547728607043581765383198829975675471595100209468152490226605388293052165746021260460430174127220479839062069699754785802074547013773279645262260717343260805041305862096480671848972435023559546824443682476056642416963674041246095966142668933898562329155243800594642197595591855238815838676732729288873683475917301665634329340805297561684015257047355841298387177001818493649165372785989556159116234325238966847857174056009539501126318632827540847149548047206644974405229499572639444851417249089938478660130154783820111850742603920748562242958484637208724404369037711598295515265992426405194359986731786184002236904395359375925502535483985742593096929178171757132207343475369963343835917549735361997503616662748421987901509739976142824998044859585777932990342998209903205264222437262134)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [200601493106978071275697255293291165884733757074242,109644454175810627473534302999054739692708789808609513783117310902628084590129442742286999772507253571,40242836263158204837813273027324741,281816538773324966971344563389404195654,454392716773027686794487133494538858351523445968399596783280777334575197911520789895401883476522174023331966712130375,314022468434725911711353567295993132627578927881542807568539565492801983777812022893659105314779579770041701597555530,172635677713451532995078011318940884028933381492476021827955089090921581879183015812919650318560147335862995522718970113045932879,6471170542245556477278925146763990822935513468871272183986123375913822,40891863459698679828946869039147872,38332820853848377894452339757811661697702505844914893502018989928320554660377443957417973010141876895022319774567,314022468434757268685658212001411883777192035128866334932312340566244797004368980402229044224478433870482020799458154,33184419046412777216490850787339116,611520041609481721311840398255495559963099782466093996444098405990963909451279793938128872390262784109426,9119562017218133811892898367090457888985557972537428622152743226105720331770515737599783125115583643452025741,5009572180864874318024600529798859803980462758871418154934257435234873734322875896099667951383543075943066619,12358861266501177834513904937170364012747894292643075107839]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 1882813197307505247970629237966271143450506964737173461509263664133389494743025622949136897696682618028130571641171075649344396449745529419834687236633533947226987689019353264966639470139440832465067812797819894538828350079509441280567531196165970986499720009806759781304427868669316578244712643335960158474575805537168534137611528469925032323950255486120294875439667842349769892920150150081522319276828440050945163287676728464307709637042795587768475599309686811460224022430738676612714503730542698314995820882003996997373068541346931635755774638902198914529236277278181454313298956790996066628727918596261884820202018054081497837535890067774458041562507651754405871676451071111289019836469175718129472395199664620746150894590633586653217405586135169811635286860362367529275638899932801887146300311465449586711631126740205336287230105994583601264707335384755135635759918157297610240912048338647174318467417723693079057618937228395344818939148496427337678252853390186781023911439960693073903008906954502632939055848654054932990973608259290830725657656841433199292737900431269891568944342944902553631655542573555914203765343132687201469492794642753617502175439616256538399715107813577091117647798733686265726652120236364055077332305492691676041590214182105002913041831705001142254309111450949174322950299546470338503940148015970912496061343513751538134228424686152057482581027478885300658375184599518769639028270182366302760416903618672129830793781538262668181296843363494192462477334213166666223219516453505691098824909389656427474786502081267126767897733372955403540848312631135316922365791936141732805674112715786312169532577991274119489581193194901881868866228560973112066196760202987149627868381776064683888634369699275224209990500940707956180636419153378835433151417447858233997853025178958534550367064711835051523477190052743453555115953899669852266775056572730309145426581582812471737413920426281239606511176322636590186331425635604022923361989780464018436412288935885380971808379109146461270754887237150639184663115272480488459304081669582266315930206735464177287333819601257396170283987992241867615143766115324967242864128358054274360582029446633163952099437956748806066160121644108601046173808249322797254864921979432711518538356792536732290062784270891434541395869453807293207241791368173189128244091730503738017974204831183652502388678356705804397066607753947651341623174002758366562865865821395817861988497662621877923224150417943727257498632807612592026223264295061288273802378196653263585190538777629102723072301270559332859191018063113230098826589120819514734676537573169294085345922509322486218174866443294891308250744043879099059973031050930172120497677843136623382056893879982556513615454025882616550315735197140454650339515349931513663254471221916756856292168085300990828912749987784954600731712927641915992)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [38332820853848377894452339757811661697702505844914893502019016866718733943580032450075321884609425813124350585922,30831689114788491575878083698666567,22533414684635642353310744233349552504078048767962717498773289416431245044990675277240307729702478231304680279656528328325048484910705739,75762369668461198533326754585736669369217110017845302348947833104961992304865079071354823296011932023270872460374,334986226591504509679947590439213476951,175401428183083482408301623105602656685133379578968,314022468434725911711887604800169767433432423152849351004127879238372368441570486818535649966045791928093544024223036,38332820853848377894517529882833201319809599047340316853184721601540088488507988497753628230091231408967601204541,314022468434725911711887604800169767433432423152849354295940462902913947889279832979407241232778624692144667139091774,2572472061417274668739408423288775742485126588966395337380580507045756664317429665146457540382005284418613799097202748736,314022468434725911711353567297485891583101034747423432539217129847301999918768898203318764459064422399195863608044865,38332820853848377894452339757811661697702506020164420267650194571103866150818934474379569137010050499929138376002,4679299420635788317193889130592243859582825441914602083453392891980452410988639432489140602042587065889172803,2572472061417274668743783258522990734814678410468141950832264272826630753109503022296750130634656052693212388226949557572,314022468434725911711353567295993132627578929317186930832590393926483602436776905695468879307249647302902755878874437,314022468434725911711353567295993132627578929317186930832590393926483602436776905695387749662789968693176465163922758,314022468434725911711353567295993132627578929317186930832590393926483967812186238421117300583998147763931378878623047,38332820853848377894452339757811661697702506020164420267650194571103955375583118371019012410008541100240193826120,2572472061417274668739408423288775742485126588966395337380580507045753671162076411457281059284989110705379371762940226889,160032398925138033782310530899589327725877513765913942969594822807392669759649797413562769700545985859385590365165971667068774204143476780362,38332820853848377894513455810880532355779245597148084353435643519270964817984765802148801035604517864046392880459,2572472061417274668743783759185695982426308704434333177419786723019933024838954456968989721740708480173983963364305513804,314022468434725911711353567295993132627578929317186930832590393926483602436776905695387749668835040621206966336859469,38332820853848377894452339757811661697702506020164420267650194571103955375583118371019012410746464919580928224590,2572472061417274668743783258522989242055722888362822169241927395897412857204726684995214335837048889982080015808814230863,2572472061417531545072912106090363588166977189197887026360363639836882823881255656951899454496567957347614070092058438992,314022468434725911711353567297485891583101034747423432539217129847301999918768898203318764459064422399195863608044881,314022468434725911711353567295993132627578929317186930832590393926482871507508711214117430370386333695432698036858194,314022468434725911711353567295993132627578927881542807568539442833295607441629564714098855639858166281007089850625363,38332820853848377894452339757811661697702506020164420267650194571103866150818934474379569137010050499928869940564,314022468434725911711353567296988568413392014855452174322697432075058162954256257197661113031892690142240597925277013,1292711407411505234446549980158862629367893469708591846058246648799533415871320493417708811624603694791813308478674171451691402504071457942908246,38332820853848377894452339757811661697702506020164420267650194571103866150818934474379563091938122473827085692247,38332820853848377894452339757811661697702506020164420267650194571103866150818934230951033766860945217663298284888,314022468434725911711353567296988568413392014855452174322697432075058162954256257197661113031892690142240597925277017,314022468434725911711353567295993132627578929317186930832590393926483602436776905695468879301204575374863457807609178,314022468434725911711887604800169767433432423152849351003927011982839994657127741556993004640730516553870694919810395,454392716773027686794487133494538858351523445968574846310046408512284699503840493120248024019825984889326805633314141,38332820853848377894517529882833223563651418841900554738904439276162963867756734736255771739191726665629712887134,38332820853848377894452339757993883249890263030686399662621300195259354365140509386984856062480889215969954737503,314022468434725911711353567297485891583101034747423425956194417159256631481861582344190396580477255315947527214312809,455978178319485133394686477909628760960975170625864377493421039091520841198971,571203542558079628564557161017177453271516043909915932724982458377057432586245819078859524434310270659975,54886124752654459312874976603898246659090307800938762263201084001611427208,54886124752657674243347369848864928650324491316644948625927086362894019980,449627133973745337520779238660567283678674277115019284887056908857201681771918,4922357909033037969332389391762,38332820853848377894452339757811661697702505844914893502018974958159640324537113502220141592657316699829560257940,38332820853848377894509381738927863375464525264589969345171754918849917651284928910638057335392969208607621098905,30173966184554628570257375210673929660849900844973918906524639421379695202650716646814,449627134000744778105110863241617282462408845376505192671174278901389838790048,12187326517589652968379257552046252548031547401762989813156,314022468434725911711353567295993132627578927881542807568539540972873329923590289160268930186661855233607324938644901,4922357909327879616542669647272,74707121772290723101025792711805824417862851085132514716783676607946871335784670967707360227934195604446284721580,41070684624994749553203306142595508661383738083214371233027315093500976285872272784848038358678566113326856632235684431769053,3683346386801510154969663790105534879803443399536465621460656961322613164059930088,207305353591623259592051007499854260565218063569813754119927124457796927515869850240302417710822167706184873492757477828257797311947838959103]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 53984775586400200102889043090919989045060047740627899275159050545620465684582034520436914387211132226352860601708107584990467169752062158365865040836803941477052440005066948522888137606485717717343534545723553107168688850606444121347675104480017608479272588129611594462741356411271116065855624733362973597329178102588766356336972241535337674065459889335469681427082513370504351264183245569273209577532035585443121226356353652605718630162989025909786554411506076919468988393655714308647747202932918422841877477817819164493354781733213316598911398904781952468567766735150123404687372942281485831611595891860650967023841947914983173148933111508639229453300329647051866097847222532776692536450675924071264502602066331175984491630913920261474652539589353704385538196372380697673506222430426290076791808961085265967013586581819307498710485751477916868024350561021117298480521720598596191307059998430527643170287600079578100658174301152105892035563556221111684501312647011707984533355491050483851788704564827648862594834219377282347513339252837393580491213253728181653208585915548090413718357083897777336503135301080438435463780424861493970161417170593662144405959534816344757552825433110389475366137312086160862246640033183152507274389358901598449000495784676906323430062793125649688131151162827205965141379163364332070811854770501238464244671014375684914900389509544629325809255501721008465044786698793229972191516925838127298021770007416925871211887816380711286615987520630343234768262827124586909575243886107217105129368913341043278635387816001139969155142082406612972704110415088348787861012771395435282361746167313346996698979898708985766557553394734057427754559858093422643605598352622835854056329993400880353849107793745794025571390911823270599523855052242457711114667565804685972313387172845151613711063614845633158239102124125296894473802660285663421665412416877908642547305268745854094662974361943309986998078803090504038091188218418000711980442264373560272963340527519824728927199486587775609716034713865527580129683954234906532226966031337828391117285266001132603553211071016514585637845160574571633224233498592837503810005768600985380020232813405225174888747846879791414193517104068235733304930163982501643244335529781085236171542528372705897327653404868060510841711836461065623029935400631111607078109510253791837387762097632510026530651986884862809009360770608775054832536829169595144437739303702166579176322164383649058968080485056688806085325482603274033665474045929432659887196515504692861338725147377415541671674207972749966834871514949629096373343614175990185176212358008512164785346912587648426942627322877628168127620654305863826838402345424573007678337659993116573594178500002232092243906873025541549140261524492904457692099847752626490178918118143020196521434648464752991762828497782404293962646451578563997755660846459707915664635437212288146310911177195701954751777035816596229428630128593474618053062373238419916191700064319932326131494422082519324145081974345703364390302571768318556807654955926686573491846651348)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [135891462873206770566004329724466196076946822979328063020226558179547520580521953820969157896783900631,314022468434725911711887604800169767433432423152849351003123395835151168624539901188809302018402087379164661561798616,10397712951781954973112995359402818712173626983854420111322,55769548285043651477666626085243542933445766521052045157895871313969164253,38332820853852205816986905987835756350035562608940462406747015909495778349452520118192681560729473674804767862751,379097008434207289001495295962789440049010817333854807313371368952906847453260525927622273785310468653625872190249312344864829412,4679299420636255572522553919663130210462629866233708600658195764432584312381236396096139085994929665538633702,1414231471828594958295679068724763721965022261186363570814607427265155622885394234067165837844227535788433047738609680759786620170215,38332820853848377894452339757811661697702506020164420267650194571103955375583118371019012410303743061811898986474,1058253625160900728835834441220030739009957283116520028140961296026362474242272197239608855719646397322692943619406314433785157622423886039372210306104677707587664843534438991856250879]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 199193656866440996178722731260666951946356898807610308684705865060983424835193002716045305909579564292136446825031262556138660659091765021225061025152578449037011727990841143831630384995077432957895841254274135398972474361584198387571023470137123580150739054551151062566528852889004645824812734761514994349313110396555892984597504452088247268845695167396041240059820488432951990091178433192441733578027111932313044064443250708809970897461763067276188386437014208404384733630675903279938650314003510333718719852979224609369934601673109029798742199801355974807445045871090262491898488793232274838433291870561137906055374388118521070213358913023450725825154768226633509256099777572675613289507802047248569708521300647077933442286770357285341419247345986416737000908314495567020330320715767709544734897386994122820092835418969291645275004340045201631481031624963946061652711257430939004978277311414537526354532890294614375302053715229792364587206272374441852480475792021593914709872856977698662725811075343603100215235954994351604278468707695832401659966106477119444194263725230864629542329670333213400452069896608106879185625561891380682777593985827748413917208651027918383489713251201459548328203586458549065923755099824031567613585401651183663163986417024979027432101806848633611812698818956798562619345026493019401897871089183115289702811283262349622508956065939161225006622778139985706909150207195200375512116568803181109523273824995596693323953278302751626818400533997094852442848062097138785884472268422575372032878721297433082760164474479172005644025723142546109113258898985076814996384220245786634309832423526296442571814363192267485668238932303821039292446759332294582485772991678517344419238860970931914059142616377211008058934895391044339253225588137127796494322927475281572587391020995738819256052839302680056320449092354061873463785276395339597840155493111173185653482454653734146255687678351871643451127410748540162993910398995570667272997688451632486622077808878504406579945341741906191348258742508204449063438013541003202653823562030740708188639406073410221099510343674211646265157867825627390031681733221179809353188644597674949447583609674156370750797876833719134651075181478825765536528427814177336512438725062218924018051680824997932352997860722942749903604009914874875557321056641590059679581733687757482630290089503983928062577127814097375345015187746719934850340450566935510002103085227368067216665780513895024983637082567320406817310932535332509617665801474081894597881646443199569153029546493746240604974677757048024515570996062910096422517631414882355326202796955609413533636276500760554842646816117622036835954314286658409891753424449224368132370766560955226751553575089067474543464154580258839691493375369979625095194961901391188192577828292989524559528021)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [571203542558136666567694459101925280818742421226481970952744044008212206972349563592512535990783728267489,8807608129782800216255224328858857473260475621053381592989992555141631841262755549709194429056826180979405032,2057617216632556904223279077048104641063550136709811705091826896373113471783060814551373852906,30660885820277883175362332794741971642909470084117303470578199665681758548294965670124,37971137020589300609477045115302125,315254382392009685904249576863109834204724942582666121364741475181010631790325908132695346442649492840082017012003054,2582563900555343346927065720981400008824013604080752919951151080926644811140371628787401460759640717709328972601981251823,2582563900555343346927612667161785506861986879326388960889496535953400761540276193129104437898173422980169227331367448816,315254382392009685904249556491753967266795190687085111917629568389051210696227350286005421105105163607139005409374450,314022468434757271693495158773632532281086497165448058837179412753139523434998499459084618035591544266055358619955443,38332820853852205950486095732892636499724750703609996777674280614592741339265115896244321232469991932230560231668,4679299420636255592893909422343231976322700513786677539844203973227394407416876432666544489115695140168642805,38332820853852205950506467088395205432037360614578256967256472826621891275311245373207056501814269103796413116662,38332820853852205950502393016442536459865155182273965419192601947640724270932468381471254549665226311374708257015,38332820853852205816986905987896464752917837673537674150572883977040721998888155549651152782799415714320511774968,38332820853852205950486095731981936343224116980013171277935580266374302211821041910131423756192794977714237976825,315254382392009685904149432099445599565503098754301750321757942491384376789000247861448191296234276950550058362843386,4679299420636255572522553919663130210462575946340374299378606430402410273119889121807294004849967458318135548,315254382392009685904015932909700542752058700217899596498233750900681687435757549081226731947523247224084529602998525,314022468434757269232537712059218914065953799362035414060447081542476970906436808125217535428682187174383774668534014,38332820853852205950506467088395205432037581645709235526494105928334259711026501444626408586079870384399494263039,315254382392009685903949183314828014245278565469348354811013938942413440591817712710714858196942341898985405667193088,38483200975587119861321921791360723002529197116893468231485506434343087477308673680296254618069136555442557792516,44045426392711730179840096806106659304309947129072441833519327461277802874970351251694772013252782181003545538636242934149384,620642928425700929539869467440025783895218863472791598292366104657938531226997677844748884670455598605287963715121420,38332820853848377894452339757811728398469256177343316174758351058499556230907401503001924371493944319659963691277,35038538817944593019120250734160166116324732746596641273845529559498696967074980703687564147278153125463653351085691868655887,1852315991350417777731376046609121610121635904669697314923867334542274481534614399525854164445494888689629699282248087780596220277008,12359181533758600569914420111623316561777223609857573564689,314022468434757268685658216075483836446164207665757715040269824886242973691378280113314043478610432691410501502087446,591068576146892775303579659960068249012291571905888493873112635618649286974715021908221372764604425895878467034132761,15186571845695297414287925282182668718314652172863968101694692823947721054127340917344150173266204,115937906369865823295988895504292539850460640013992970688350815248523971178613902647191690496883568930,101246415124550455868738919587236481847579268416709897796104485,38332820853848377894452339758236716861418479164559558919277442867601237575996794972163378569670994733868075036984,21073691127130314086313233803581650882438157016812710603821715514723640756382448534355643299792310692029982389826651427025259,4679299420635788317193889130644130476247372944892524282138359725048902958416648419602984015213554141763842426,58310455945757426944013970358583719408008338852659521965915374314116690300,224758949288810366002571056675088686519265521415017570268367303347362906849100455347460637987715778690431144620520415733198467460,38332820853852205983860893168246156385169459624745086951992783069281909778868457426566850863550038866000871535047,119640661944667789560287842440599482834,127620654972328171190261228785267388885,38332820853848377894513455810880584234253726703469763412271095342280849942433518251838589354378280600910065414615,38332820853848377894452339758236716861418479164538166154779685155478495796755237422703725059197748688620699628012,38332820853848377894452339758236716861418479164538166154779685155478495709640292385786047034751785951655176024574,18198763916503880466358399893352037390205334015]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 9538387270708165340807062944085272065759302261156037054080689483850506995958622491941703577573216991802567101605696892007875424510366369975959516595880051666314607598201810164261014457005626667418374404173636260726262594310587397765962075380740772875042873025547602360367180925443024316737164920921827991769074251852703434777435409918856489604996813432740368802674078588725466902057909012858653340622102408259311895386846391945685274817573659522282562825113943152769142204739936243210272942417986482177853089735458551507969835646664442483574206897213438851882898686380542076494713573246068411751498206500188603925984786424746333126625255785223835531018756950590662198927394047125795734711944139235942517821275454784873863960614183974543393174370140850986048396816166886260863543901831609505436636700595256222010133804057513857676353072087713614951486457979045538051689773992408233682317903845945688209175364319229697446457156870954613799323719811413284200007348948724693322034061483325210562645965722357463018720696220780197669665960587053138564533544742178476380602537173658040821061199144312279335175305851565321681948225207244103503764169653440310683843000241713743063416601074907289664929279610811084011464971498701054001403913842175765260800698909702008889395971792480548791735754264524093506288999510891929818969669444314917251707416467817754699968884245343311270461089120519036943092762473624162548826968346838911127527416173940035311710342429925474392360471464497871427144682532662631180546942691147827932254829432366520789337062930854863187564108411317128357669141062345449444356816933989701218472808139411410740327145831129325694876687808124956384843141750903330879833170048272260835238732263652509458043235167916592358988132191428125901263253594951092488821566233777577137057089652942862793182026856128452106982823322917077016376348933545463881628769792445028075129215986181789746528912947321798951798097557016779549345993849460901544061419332186363275885748771406394414479277672965484844313830153056558004178686998031035995680328649262430818390094488351945878266595202646183293677133620728483608021170888930232898081799788141354396230605952485639449136776615546401394662574037484160055527147042118955794545898370640891562591964008353336065942287655228097782065349775068617701401263118384883388220949521364347438405482322114345684261855994767930386294062330741502584648050605013946446815762261029218088089378653223371618422722902936874369485165310905176105034805052582349955427043720100676961507586446507933554150279989253628662740561053057052323512312965866543297303958150474537811277459482236924206728455842550810559017461975092816617860479633846614596383830462076094436357331143943119476245952281918375991115814940277166422829260012128949053421699243688043624561531046539241878772541118745418125782158383809244043574615292133717802053526122426953274590827636900647561430003377008340677983473553845466182923060016)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [571203542558079628563707169268082333526290642686756941002304630731973927086740842088715365980547403854376,920766843205231736374861845903817316445509680207505579123932476830655882508953091495362569372961748416863836320099726692646684901542108195828268,26936109645076196025618161952797229,3238703858841627614544112699728949016493059983944864608402667907583952549185335859,111558298551835682697898749346163913970261789697936104984372604005300569469276647468873825906674381367,55769548285043652237811359695616323802645003238362545394346145012846965311,4679299420635788317193889130592243859582825441914602083453392891980452410988639432489139864118767726765388377,27098388731363889594259614822675038,224758949288810366002571056675088686519265521414921225822146776930811486681356444636760076233189213069855367266346529513757848161,16020945858659252219246324707014686637120847150263375201908370602687816368136833040972545677603430,763342680589802393109670327047021828078689175720047208,2572472061417274668745424364103270422508526006101024146335785379843884119225505833363097420761554028952381074990082142826,8511587913016637547771160855107061850294210287679343606525965718105405689531974158899451517481583,571203542558136666567694459101925280697414433299243518391736335247457222301903269164941268292031773520855,24831626730933873598217898060363286122280157121794550515730574585997756124074152309724,38332820853848377894452339757811661697702506020164420267650194571103955375583118371028915930913174009190444807135,38332820853848377894509381738927863375464525264591614849729076124892652559624700318722008117697108087940627674111]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 1152484707578921761084045714471907359783571160372099567852084696751917448694696237768835258990661874100810213023870109087787423040982699920214056510289705620671287412812090095921341575148249791662156030945325914201100406333143716090101564308016346308510612812852200844203216351087440544002756083600880323135585196419743848413139720794044826926873201254974312501529877121391631468117092930219001494304109838373432704363903397761135483901171949035872893644842939894542379276710393658611815390327034047327343221637922845121310174559023738267000986934031897204749244290506566385173796408104493845348980938165564067942687830434377590477702737165344642896873404521421152863470296500249704926462263856111628060285368280484244578516025896020461954214013052443328838547965518679382646566289774459082507115617732272849003316374825015305743767984018415298908770206181064858702704765505739847965188515108087932114343565630028005999877928145534586793725549900324558306802348733871671485049870861275041364334350242507861157328776088699219918463758007292854972714889012636027542704419038679285767691685423492424484714619080458324785652633581330431440166093585383787395981255376833686166241055341598154795589590701899240578374468913632581080245490433975511654379032771321312358775756106841018225470754117220881417694291655800387343888821924035481257957112522511719654061068862886552435184178343831418937741823607236649714367825952776707638089142737325228465801849259424946460248003439963243807361712372394034623886744472787734223671968012758602643568741777876690636613434855431110645566597584445401352954767265256038178725464249832510050139443622790561292154774896927070969270160992765731420662326727345190613577256720978544542964847709692146882461543180839413291574130266873606036584112425323254284806878369470118901990460852740325937689777231106286506325349125425326769177633035792338292042911812302277952895379890955655370236867502195525055110970442135061594064741028723398441021356867399718739604659304601024578246911592598487425036449945575338046871575414629263478237984818385620690175236185510038982334806375997875730269550810452642304904147625093418442502198793016351241322360016281300729886334805791267934667108707698818994758698967042715673363389741527987161499250158348760334303898810510286164353592254799669163892387880763814476224726665507785649448626102763313026001509485148312182716874804174695382135542349484922426540935099933528942665053609653005415359499143370591715299473179181070014142959925840609444646327813583286595168760040751050358616356548702991148582486663543901497590953195771305302821836442050348398769604487094298986795568351473279578940368592530451072800092541248187540991903415665171489713209377427388008073490184707781160388366264586497105287522670266551055304276555390375253493674847716451355449807549029694206506827079925055047730244)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [571203542558079628563707169261748518015481618716044627160117236875942061690849896154710902179954717471865,55467860934207481298155167662907575482363701900439403904209079264474511463808690172768646708753365154008322389170,3712298222218365823542095964357510224240869053096041175822329360404168215034813507490590739530596863503303178528137262270,1388517560609032682396715171534870023550144,3031204434928451366967949537699569294838419901339269356822193189590837187056514241,29858014607940891508623277511062722,4679299420635788317193889130592243859582825420521837585695680769863170260899242937766835886619424251602646226,824295792116373121314797414909497766384656104703385702259597370582524137213395092212383267363828388705572,69726994941171829658655660310272035890561721034673416401381427848728619095864312220349839876970100152,6807806187139117612019851727816126210247245054755994614759360314488249,4679299420636255580671693564225146006014235579555469817251156759374809830928942587010228533086124967335146938,3107083407041746622841489107383423136487456022178975435531526993518769329541925196631546192970179745025434757060666439100,4199373111202884625542819263933,3107083407041746622841489107383423136487456022178975435531526993518766336386571942942369711873159944977445338005492577726,592299738460408364037463839042626983905810980080542603770895385183685459631082486167076613370453070395437171051967935,3742783913608140036054972264983150835316097421047966857500181516901760511884670400,27436395176856734131173224691783286928621279469594876198992526480811949057782403656064154583439492387104675575259576641107395,94907467507465010367350398410847367309837351234790491642045378641951724217527748944167883533452234961753118278632830903238949252008427763141,115937906369865823296003726844806305755862014672817996879865091299817185797511953704810962426880865734,410065459802083897680673213381877292820808739289125969281838947254798761587674128098842316491994623106802460771071431,30660885820277883175362334803463587776773424993600286169158107142946948945222874969544,225435870600851580567897817950514244064049807810276652504792245139535969711854222796273923080453558552025946036072881379262707145,6369132329542888365501107927289269176151056022458756442687560037054842912155092184703331573326325100032053666696055391784194449753203566319369303502,314022468434757268685658216075483836446164207665757693647505327128525735337067340936430034234515902121183629145126353,3288119871729151351594240882131,38332820853852205650104762704526835503682154256073937212830240127993864176888103141654056915459143850799046702554,49146720414010925594075,592299738460408364037463839035166528208924640508231078961428257266124677029398639132190085318663234240089341462427103,235901335573332340110538931567478034572604980989409447711083291152263901181133563918328589712915239936307392561919024226465232999209436647800932266937197885450189125119]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 195258419505535345315696732891378146829602138071079853164707588580641660088008380258556719571416311299800109302199998395942979234622107443689280247645397947746946493019741261233886072388935825381628572469674022024506170199849568284606261992400388919185924964506231333494680186338762021414383764360986419366355047789249761654282139121323463227634147734555742120754125732474537943805855712738771347687770147144425718467187017270006302081903685864211146465417335731093172412213339052537617670788683842658976751588796045709830801604099710472951695661127902952301254273187555057370092299903172200172497684705344342071945348058218445775716527676624064857130949551286799142135729423641949532822039010261236676082272796898378765855773432975521851925915742124314636305259414719200739934210874676380342058550711866700129181305569930172150260423821624931483013983210017942755847598998687152528907411554909511570205891216530615241850387688592055220547208143080278091259383863897102383465594016851400653516162935728187029187143809304742701385472057045358606108790450488416738013368768399437581970212245851862848394387593509952729065808515217984647445255961171971678875243642581360000322740092939985025248675849651391494128751362921702608404955098733552786261425011194619487277176260711786530358003065747043599647327670521210615941193805049161366619932125196429997901170182209498682333546661515847114446362848756024168998872274324446819160534778533882697131611993961152968974102898806334670320058151179890473735271658270115275696829663375676761354149318677172270927174356981497514666557729286310975987974259634591106294138452664364199900197085255077709265932514690778161940490602558595545937504600869456265323266328651536792675465662773881982210780272309603763537301219678265156818542539371412509177082443367921556086705242051886838704288662943830358833633433218298887575714077909636613896194262547378174980123439309088824597289096173767144409358243453275546688487687273231875812482984075605243808696007540716775341786925348223170453164781402489611741278117635324530138137994414029057735452435053900135880518777761844817348081269541351055341502944260741745544731668572845068688276371520475404713713371144283714529001390004772965552428493747937761351900161837549763466576783838674546968924860659047161387854037135496896649845546991292800793131115630639932863180024110079321470434722704069139398136020851371723959799778875643793572727971006916019761388261541036494088310029134269289390635891281764082657393422962413922265850659897072311604296974530198863630433519160050092404415213862189304554367304810890558622923341482829681175217624487670833614399226330118426450196241386056184441863262406907221055188713109045219417066621135150195382121685935642079493289427069466267884485028658836948986694605505252906379561972148594874127848563430396029128088806179295007053815179525887519460240155104614)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [41650641809783245099837935937831100104734762461022779264111529043179669027773300628979162897226314660108620709543034200274662,94907467507465010367350398410696822049484492116824963626331464789958909492562441369428820276290653132939969813779527009765245133044624504708,314022468434725911711353567295993132627578929317186930832590393926483602436776905695468879301204575374883249016911749,571203542558079628563707169261749401506417170004427407979173028680005382863727482123843622687576458115033,435153122819080806665080664551815865362322845305416148449906779169561911244768,18324426140698289085605923520581149303612617323560590879393348151973037020715812214069063007877089,196504666430851346624780033708192506626757788088536855338262029654895016611844200979039676864679045020664350820978393104511354368230546323433,571203542558136666567694459101925280697414433299243518391736335318250576454009901176901774626431481001962,101248867491562453458353804344990464157038286200878296024889325,591068576146888293353538371513698033544417256370742325968849071850537959614041998221089899083803295657707460830705663]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 1425301370336418645326710279923188473134806644200394135436531116444324635901376890181365887550250888965230083504674079364385900817216644382702604878779120095766515930465506364468211120552315078893777201956183164698195465045849288884072924146305004020672869658531516585999034073116561059238477094705807376957438002721176221803954703795651121010520735585593869813033079928962954128469814366048618611337662253255365724350071298130040414248117824278211191312329332835480755225937424630771333799537118470918605668754919679557463154043589197019562963549510562184774438126797769144185005243501387374022728633512754228515644221152391200857434211024886826504419204015407538645794956622476791725046904982270350913297148610338563047546889596343835571079236976583852630334825701524700559946897414338232440476128508580419948287821292854708333721106471383072906153359742781766850029472105353990378363090567697411730090074729538581494071779530666477771461100616545892974876931446142154702688319138603400237496312341418098432696961330252515974734173492007752234159538774336939147827577281250579352383176507577663405994245093448668848692987657505341852230306448684054412358377835198710184380208804093273144836384964939421065339649592063734964393127566092517538381479509040433057118204705700117499591801533520127012256463757194157573391915798859486575940149958810026281167227392466680542542527495936932115560444594070361113954603859734373065119837079831901918056383948827168070979566370985495045113115296162234451055898563642242719686937293580805469612256936391902166238200830544914774971894320976355040911378945197800721704392817579369725970669545516923354687802497292580614265421892033129850260745652501782217188984644541294207820596984584377110104405713110374500908172696365432182765604922159640676127157367347224014843278259857376284159960472773967586372726797319602618593250241208070661837812169518926647976014767602652127857955859651103172642446564148312469250522766490286943052702357537740673737447900437792496686633579827256740527253693813275129565480071706010044137710328260047548100298280327011924479124729434702493018614632874339110325609159700314209152224551985484420325594473391810616515898628671595281169670836741831480204419575832177360506084352780006419758389532581149530135384997695601330235296419388122209511052154343788704900089185050294527137338514965834464892100294840260946586027145191524405387524881079357941824743786073713855612915793766017590510661770213154309367918118220042597924288782249985536603348406458728373502665796848350985040135557236524781027875659383670644169096224277093597271433346640361467456671550153950447134578782453864310559607453154054189353605462556700978040499676467283476531794014885075185928550064324196710448461655938306607025242393)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [15482488201222280462155361052673497513921173002661126396324231335347175733258516969500,69726994941171829658655660310272035890561721034673416401381498642082771202496324180856174276677581150,4679299420635788317202344232761947057126725578457284072106370231354256377370419931613906529295606524449765727,4595523598869589429798723434850,17200751131121402225923731735722339,3773395998924552176818978306404,8807605888944432684214115945129275601176825040027727848482513823779735922675963665662118275404301892891818341,44706482361501978778792018129412740741949306926632061785318109932666492898997999927355607720638655198339299048698655033899367,13804921733678120276565635070790551017437952116352938521178308113659443564,3742631031202522071652378391215068706324142778192256918127810645547554182980712816,2572472061417274668739408423288775742485126577205598679601477526661451215759355267188145865490638512612397066153755785587,3742631031202522074949614341736133914890109089771194056545326074653463064550848889,3564774382134004395479764636619603174226287990679271272437588724382846890720115068,76335810429491423258881132080875139124629309452603290749385090,1161604866130000668288090538436689446952013079881469698955842385938428743482980430484723088846965031461717967629674729619361211121242751084116359,38332820853848377894452339757811720987775544989115036589001916532684228462093992678668011758380650391201976007132,52175932043615341490185076140353693091029450935982132778496516274948485987092235441637890531907466844734665731200678656455489692642851745172619025037796,149084274042109421331772323304530032762679777311206,83477829633681160800850052739397892950191555883607330715234226554197151688997451844229838918267454463038669468756794596464202832865259801368961482865151]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 59610078303531746250347643339539523288875907394171759842030602441787911954187827141338976503763849048416890952803803591625893694251781532465608763548050275882057943493824167204077075123736675598934031601088403311851949766547306375302279782626638054924251689691499443179553665006105512169126851134324952461124369663116155332084678518012242913982494851688710913815823898163461810382375437698940118587454354418944543154146086473724825021613482063543584265950636188395850214030255548581303800627878083765596463597959095964570999555897284519691342958370981214553306619939030954399166581476095090668488362963181498559903380328092486480476287131607715588227736039351056993382847054357944254852184516068769179621068650610395906708500238718778131489249531822091783612117356600671573802597811892080982266629995584590764861940588168437295085435903318419966972980426118604107883692200213735363884901549951139660538548521444904740873774723903744359414034025519250117017800840201368277888199101824813033620414454365783669618221048449667610394084575817288548672443802774925881626004960841810440862661499711535199932257129543970502486217405972659425028672530896605252295212371825815210547679668498431183345986352301501043414981985553758610377115425052034372443475786170871639352373352047105003655004480784203497412634522466823311173124498728836890292422581098480297284791604359851693619440468929350243142811854994824523160375585311295786641480944426295718725839930941291242680499395473952282607510014414659072921324985309044827386017573557079393171514234466229636464760355695437488397427911085995907227239432904128785948418993154490269628166225534483989869985108796221729237034778242727425918270521026044070323932770641023554620427905963980717606510320733181966901976908122484730892895893850790068758559569995821718382154923883762592261222240521039423247870877698978527286654609753810515470677153840240198470236402822872639364148411883851336452129193069027476704544472839008096830392189855162471548318917498448304689760279695395524132311803418556021474437019633698007739728144532086020378632829471044868273107009493650199501912203012180040633980779582020069131659461907710922612887821224326519612965779116299891637585198459421900635396939403972241106490288125376939168455111265114157498195596220741037659271026996220727766315125816063424199142229195357748496915263366136566989822345803492403933949959779397903708524613152354478184617374302280475238681542854276574189635430773213164715227894033003997302926821832376231858086571407089348217464844268164771157940597582553966964091185245655085593405429252113751658012184980576804522876587273213924821237573223941319125488843382609985261585034591033411041906238332449613848564681953247365099549040479094807353841969115495181197198677051215161563355007207505822015828309283860893489078949381836)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [8511596062154764362628864783968754381172085087240407275559256329190505260724590708401774226684902]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 487 s21 14848 (Replay.Compact.unpack 487 14848 11104747624701780825344229663061663579887598242803796684215887337331453295515897286520486235446907554164827403040947404926307541800041374749475073480240008304011914105575438260402634833510475838679066155454701064454041214270532253481484974787887721145599550416737895705353700563272632366656262046991388526697550638605250666208916643341600197510351775979803024050566327438996135585485211320463887435045107823626414550065597570118793531327337006735365830505359362689580436887615305598843648237860816487877794594378491603495561296415748422442952908738550793285481478145359125289129737175180889332681951213181895857208063643888326513381946789518015902940132178448905302029537267281865932375898300816554438241185898967706223513896556902012811286967006745390927739506097878742889937306844843194491929222730993077906354647005655811894879800886070138917325116147841990790956041442875698929920419406947730467467144895604304288976025950845368693293440001826899942050012426217744647878380637225394100801650745324980715471049740703293443346698684867953204348262975609121710389459016231201065395679058439931783836816764640311212901410014458876932682297108078327391979948609321264078107246859085413971900378103695086194536704408166861714564029296834256296962379668207562290195711853042923407143695714128857357271421715192109168922347783652081561968580708260281607118414565669584527946228133604765208650694980247758470244799736305444343366585661678735595614376390622235982493633607695268016021778442278559880057858514152354818305419391996268127356084352258500460000698358247775276908521135570633542180041052653955234345199622035097639136767211845932799379586619875481701953377601666808944299535731026705041052357085757638980621792551154423603384667532886092549958699130163059840926584127116268554784297947787732880148323470543310118342728003216033837740733287570572158308916469972865039365370196207379074985285641005044188632189742962977263632804765594193544651677786543744979104318614943267494685831927445923592462412619150675067962079074672748182223327478323561420427599117034711647247245232414240001393348849659664978188547692378022649634348414154255671315760880498791451951783658410535532785966122449775283105569402676437538702894506255399892648402712286839222785648618945688095801631630864806047065462439913673729652512465994414629162372702865452361479252393705861244303219968258405164578931743365438888949133544302183917456212718146274244368833853323818088948992847919937410666680824866003102759851894526794814055807043050777285374259563286537296120707272273782965146742734778070714718306876727077965020231475422984937093183844437494484962324879776811066768447341694761122997151378917949338545623649014532)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 62419173374090228273308375744606125079191485178370259033254940528339048464392 := by
  have h := step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c)))))))))))))))))))))) 15334
  rw [show get s22 15334 = 62419173374090228273308375744606125079191485178370259033254940528339048464392 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 62419173374090228273308375744606125079191485178370259033254940528339048464392)
    (b1 : f 1 = true)
    (b9 : f 9 = false)
    (b12 : f 12 = false)
    (b13 : f 13 = true)
    (b22 : f 22 = true)
    (b32 : f 32 = true)
    (b36 : f 36 = true)
    (b38 : f 38 = true)
    (b49 : f 49 = true)
    (b60 : f 60 = false)
    (b61 : f 61 = true)
    (b62 : f 62 = true)
    (b65 : f 65 = true)
    (b76 : f 76 = true)
    (b77 : f 77 = true)
    (b80 : f 80 = false)
    (b86 : f 86 = true)
    (b91 : f 91 = false)
    (b96 : f 96 = false)
    (b112 : f 112 = true)
    (b113 : f 113 = true)
    (b124 : f 124 = true)
    (b125 : f 125 = true)
    (b127 : f 127 = true) : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 256 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 62419173374090228273308375744606125079191485178370259033254940528339048464392 < 2^256 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 256, (62419173374090228273308375744606125079191485178370259033254940528339048464392 : Nat).testBit z.val → z.val=3 ∨ z.val=18 ∨ z.val=24 ∨ z.val=27 ∨ z.val=45 ∨ z.val=65 ∨ z.val=73 ∨ z.val=77 ∨ z.val=99 ∨ z.val=120 ∨ z.val=123 ∨ z.val=125 ∨ z.val=131 ∨ z.val=153 ∨ z.val=155 ∨ z.val=160 ∨ z.val=173 ∨ z.val=182 ∨ z.val=192 ∨ z.val=225 ∨ z.val=227 ∨ z.val=249 ∨ z.val=251 ∨ z.val=255 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b9,b12,b13,b22,b32,b36,b38,b49,b60,b61,b62,b65,b76,b77,b80,b86,b91,b96,b112,b113,b124,b125,b127] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1.H3 := by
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
  have b12 : total t p u 12 = false := by
    have eq : total t p u 12 = true ↔ (∃ i, q i = (fun h : Fin 6 => (11 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 11 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 11 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j13.mp (eq.mp z))
  have b13 : total t p u 13 = true := by
    exact unit27 (f:=total t p u) (x:=slot 12 0) (portPin (p:=p) (d:=u) (t:=t) hp 12 0 (incl (by decide)) (by decide))
  have b22 : total t p u 22 = true := by
    exact unit27 (f:=total t p u) (x:=slot 21 0) (portPin (p:=p) (d:=u) (t:=t) hp 21 0 (incl (by decide)) (by decide))
  have b32 : total t p u 32 = true := by
    have eq : total t p u 32 = true ↔ (∃ i, q i = (fun h : Fin 6 => (31 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 31 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 31 (by decide)]
    exact eq.mpr (j12.mpr trivial)
  have b36 : total t p u 36 = true := by
    have eq : total t p u 36 = true ↔ (∃ i, q i = (fun h : Fin 6 => (35 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 35 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 35 (by decide)]
    exact eq.mpr (j10.mpr trivial)
  have b38 : total t p u 38 = true := by
    have eq : total t p u 38 = true ↔ (∃ i, q i = (fun h : Fin 6 => (37 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 37 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 37 (by decide)]
    exact eq.mpr (j4.mpr trivial)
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
  have b91 : total t p u 91 = false := by
    have eq : total t p u 91 = true ↔ (∃ i, q i = (fun h : Fin 6 => (26 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 26 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 26 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j8.mp (eq.mp z))
  have b96 : total t p u 96 = false := by
    have eq : total t p u 96 = true ↔ (∃ i, q i = (fun h : Fin 6 => (31 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 31 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 31 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j11.mp (eq.mp z))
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
  exact block27 (total t p u) result b1 b9 b12 b13 b22 b32 b36 b38 b49 b60 b61 b62 b65 b76 b77 b80 b86 b91 b96 b112 b113 b124 b125 b127
